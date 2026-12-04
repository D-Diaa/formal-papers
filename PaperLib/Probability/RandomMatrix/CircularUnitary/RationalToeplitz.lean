/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.CircularUnitary.SoshnikovCumulants
public import PaperLib.Probability.RandomMatrix.CircularUnitary.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Rational Toeplitz Factorization and Wiener--Hopf Symbols for CUE Ratios

This module develops the rational-symbol partial-fraction algebra, circle Fourier integrals,
absolutely convergent scalar Fourier series API, and Wiener--Hopf Fourier factorization in
`ProbabilityTheory.SubsetAlgebra` for CUE logarithmic-derivative ratios under standard Lean
axioms.

## Main declarations

* **Partial fractions and circle Fourier integrals**:
  `PaperLib.ProbabilityTheory.ratShift`, `PaperLib.ProbabilityTheory.ratShift_def`,
  `PaperLib.ProbabilityTheory.prod_ratShift_eq_sum`,
  `PaperLib.ProbabilityTheory.prod_ratShift_inv_mul_prod_ratShift`,
  `PaperLib.ProbabilityTheory.ScalarAbsFourier`,
  `PaperLib.ProbabilityTheory.integral_ratShift_exp_I_mul_zeroTwoPi`,
  `PaperLib.ProbabilityTheory.integral_ratShift_exp_neg_I_mul_zeroTwoPi`.
* **Rational Wiener--Hopf symbols, convolutions, and Toeplitz identification**:
  `PaperLib.ProbabilityTheory.cueShiftFun`, `PaperLib.ProbabilityTheory.cueShiftFourierCoeff`,
  `PaperLib.ProbabilityTheory.continuous_cueShiftFun`,
  `PaperLib.ProbabilityTheory.subsetFourierCoeff`,
  `PaperLib.ProbabilityTheory.cueSymMinus`, `PaperLib.ProbabilityTheory.cueSymMinusInv`,
  `PaperLib.ProbabilityTheory.cueSymPlus`, `PaperLib.ProbabilityTheory.cueSymPlusInv`,
  `PaperLib.ProbabilityTheory.cueSym`, `PaperLib.ProbabilityTheory.cueSymB`,
  `PaperLib.ProbabilityTheory.cueSymBInv`, `PaperLib.ProbabilityTheory.cueCoeffA`,
  `PaperLib.ProbabilityTheory.cueCoeffB`,
  `PaperLib.ProbabilityTheory.tsum_subsetFourierCoeff_cueSymPlusInv_mul_cueSymPlus`,
  `PaperLib.ProbabilityTheory.tsum_subsetFourierCoeff_cueSym_mul_cueSymPlusInv`,
  `PaperLib.ProbabilityTheory.tsum_subsetFourierCoeff_cueSymMinusInv_mul_cueSymB`,
  `PaperLib.ProbabilityTheory.tsum_subsetFourierCoeff_cueSymMinus_mul_cueSymBInv`,
  `PaperLib.ProbabilityTheory.tsum_subsetFourierCoeff_cueSymB_mul_cueSymBInv`,
  `PaperLib.ProbabilityTheory.matrix_subsetFourierCoeff_cueSym_eq_transpose_toeplitzSubsetMatrix`.

## Formalization notes

None.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Matrix Topology

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### Part 1: Algebraic partial fractions and circle Fourier integrals -/

section PartialFractions

/-- The rational shift kernel $c w / (1 - c w)$ on $\mathbb{C}$. -/
noncomputable def ratShift (c w : ℂ) : ℂ :=
  c * w / (1 - c * w)

/-- Definitional unfolding of `ProbabilityTheory.ratShift`. -/
theorem ratShift_def (c w : ℂ) : ratShift c w = c * w / (1 - c * w) := (rfl)

@[simp, grind =]
theorem ratShift_zero_left (w : ℂ) : ratShift 0 w = 0 := by
  simp [ratShift_def]

@[simp, grind =]
theorem ratShift_zero_right (c : ℂ) : ratShift c 0 = 0 := by
  simp [ratShift_def]

private theorem ratShift_mul_ratShift {u₁ u₂ w : ℂ}
    (h₁ : 1 - u₁ * w ≠ 0) (h₂ : 1 - u₂ * w ≠ 0) (hne : u₁ ≠ u₂) :
    ratShift u₁ w * ratShift u₂ w =
      (u₂ / (u₁ - u₂)) * ratShift u₁ w + (u₁ / (u₂ - u₁)) * ratShift u₂ w := by
  have h12 : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
  have h21 : u₂ - u₁ = -(u₁ - u₂) := by ring
  rw [ratShift_def, ratShift_def, h21, div_neg]
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero h₁ h₂) h12)
  have c1 : u₁ * w / (1 - u₁ * w) * (1 - u₁ * w) = u₁ * w := div_mul_cancel₀ _ h₁
  have c2 : u₂ * w / (1 - u₂ * w) * (1 - u₂ * w) = u₂ * w := div_mul_cancel₀ _ h₂
  have c3 : u₂ / (u₁ - u₂) * (u₁ - u₂) = u₂ := div_mul_cancel₀ _ h12
  have c4 : u₁ / (u₁ - u₂) * (u₁ - u₂) = u₁ := div_mul_cancel₀ _ h12
  calc u₁ * w / (1 - u₁ * w) * (u₂ * w / (1 - u₂ * w)) * ((1 - u₁ * w) * (1 - u₂ * w) * (u₁ - u₂))
      = (u₁ * w / (1 - u₁ * w) * (1 - u₁ * w)) * (u₂ * w / (1 - u₂ * w) * (1 - u₂ * w)) *
          (u₁ - u₂) := by ring
    _ = (u₁ * w) * (u₂ * w) * (u₁ - u₂) := by rw [c1, c2]
    _ = u₂ * (u₁ * w) * (1 - u₂ * w) - u₁ * (u₂ * w) * (1 - u₁ * w) := by ring
    _ = (u₂ / (u₁ - u₂) * (u₁ - u₂)) * (u₁ * w / (1 - u₁ * w) * (1 - u₁ * w)) * (1 - u₂ * w) -
        (u₁ / (u₁ - u₂) * (u₁ - u₂)) * (u₂ * w / (1 - u₂ * w) * (1 - u₂ * w)) * (1 - u₁ * w) := by
          rw [c1, c2, c3, c4]
    _ = (u₂ / (u₁ - u₂) * (u₁ * w / (1 - u₁ * w)) + -(u₁ / (u₁ - u₂)) * (u₂ * w / (1 - u₂ * w))) *
          ((1 - u₁ * w) * (1 - u₂ * w) * (u₁ - u₂)) := by ring

private theorem ratShift_inv_mul_ratShift {u v w : ℂ} (hw : w ≠ 0)
    (hu : 1 - u * w⁻¹ ≠ 0) (hv : 1 - v * w ≠ 0) (huv : 1 - u * v ≠ 0) :
    ratShift u w⁻¹ * ratShift v w =
      ratShift u v * (ratShift u w⁻¹ + ratShift v w + 1) := by
  rw [ratShift_def, ratShift_def, ratShift_def]
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hu hv) huv)
  have cu : u * w⁻¹ / (1 - u * w⁻¹) * (1 - u * w⁻¹) = u * w⁻¹ := div_mul_cancel₀ _ hu
  have cv : v * w / (1 - v * w) * (1 - v * w) = v * w := div_mul_cancel₀ _ hv
  have cuv : u * v / (1 - u * v) * (1 - u * v) = u * v := div_mul_cancel₀ _ huv
  have hww : w⁻¹ * w = 1 := inv_mul_cancel₀ hw
  calc u * w⁻¹ / (1 - u * w⁻¹) * (v * w / (1 - v * w)) * ((1 - u * w⁻¹) * (1 - v * w) * (1 - u * v))
      = (u * w⁻¹ / (1 - u * w⁻¹) * (1 - u * w⁻¹)) * (v * w / (1 - v * w) * (1 - v * w)) *
          (1 - u * v) := by ring
    _ = u * v * (w⁻¹ * w) * (1 - u * v) := by rw [cu, cv]; ring
    _ = u * v * (1 - u * v * (w⁻¹ * w)) := by rw [hww]; ring
    _ = (u * v / (1 - u * v) * (1 - u * v)) *
        ((u * w⁻¹ / (1 - u * w⁻¹) * (1 - u * w⁻¹)) * (1 - v * w) +
          (v * w / (1 - v * w) * (1 - v * w)) * (1 - u * w⁻¹) +
          (1 - u * w⁻¹) * (1 - v * w)) := by rw [cu, cv, cuv]; ring
    _ = u * v / (1 - u * v) * (u * w⁻¹ / (1 - u * w⁻¹) + v * w / (1 - v * w) + 1) *
          ((1 - u * w⁻¹) * (1 - v * w) * (1 - u * v)) := by ring

/-- Single-sided partial-fraction expansion for a nonempty finite product of rational shifts
$\prod_{a \in J} u_a w / (1 - u_a w)$ with pairwise distinct parameters $u_a$. -/
theorem prod_ratShift_eq_sum {α : Type*} [DecidableEq α] {J : Finset α} (hJ : J.Nonempty)
    {u : α → ℂ} {w : ℂ} (hw : ∀ a ∈ J, 1 - u a * w ≠ 0)
    (hu : ∀ a₁ ∈ J, ∀ a₂ ∈ J, a₁ ≠ a₂ → u a₁ ≠ u a₂) :
    ∏ a ∈ J, ratShift (u a) w =
      ∑ a ∈ J, (∏ a' ∈ J.erase a, u a' / (u a - u a')) * ratShift (u a) w := by
  induction J using Finset.induction_on generalizing w with
  | empty => exact (Finset.not_nonempty_empty hJ).elim
  | insert a₀ J' ha₀ ih =>
    rcases J'.eq_empty_or_nonempty with rfl | hJ'
    · simp
    · have hw' : ∀ a ∈ J', 1 - u a * w ≠ 0 := fun a ha ↦ hw a (mem_insert_of_mem ha)
      have hu' : ∀ a₁ ∈ J', ∀ a₂ ∈ J', a₁ ≠ a₂ → u a₁ ≠ u a₂ :=
        fun a₁ h₁ a₂ h₂ hne ↦ hu a₁ (mem_insert_of_mem h₁) a₂ (mem_insert_of_mem h₂) hne
      have hw₀ : 1 - u a₀ * w ≠ 0 := hw a₀ (mem_insert_self a₀ J')
      rw [prod_insert ha₀, ih hJ' hw' hu', mul_sum]
      have hsplit :
          ∑ a ∈ J', ratShift (u a₀) w *
            ((∏ a' ∈ J'.erase a, u a' / (u a - u a')) * ratShift (u a) w) =
          (∑ a ∈ J', (∏ a' ∈ J'.erase a, u a' / (u a - u a')) * (u a / (u a₀ - u a))) *
            ratShift (u a₀) w +
          ∑ a ∈ J', (∏ a' ∈ (insert a₀ J').erase a, u a' / (u a - u a')) *
            ratShift (u a) w := by
        rw [sum_mul, ← sum_add_distrib]
        refine sum_congr rfl fun a ha ↦ ?_
        have hne : a₀ ≠ a := fun h ↦ ha₀ (h ▸ ha)
        have hune : u a₀ ≠ u a :=
          hu a₀ (mem_insert_self a₀ J') a (mem_insert_of_mem ha) hne
        have hpair := ratShift_mul_ratShift hw₀ (hw' a ha) hune
        have herase : (insert a₀ J').erase a = insert a₀ (J'.erase a) :=
          erase_insert_of_ne hne
        have ha₀_not : a₀ ∉ J'.erase a := fun h ↦ ha₀ (mem_of_mem_erase h)
        rw [herase, prod_insert ha₀_not]
        calc ratShift (u a₀) w *
              ((∏ a' ∈ J'.erase a, u a' / (u a - u a')) * ratShift (u a) w)
            = (∏ a' ∈ J'.erase a, u a' / (u a - u a')) *
                (ratShift (u a₀) w * ratShift (u a) w) := by ring
          _ = (∏ a' ∈ J'.erase a, u a' / (u a - u a')) *
                ((u a / (u a₀ - u a)) * ratShift (u a₀) w +
                  (u a₀ / (u a - u a₀)) * ratShift (u a) w) := by rw [hpair]
          _ = (∏ a' ∈ J'.erase a, u a' / (u a - u a')) * (u a / (u a₀ - u a)) *
                ratShift (u a₀) w +
              u a₀ / (u a - u a₀) * (∏ a' ∈ J'.erase a, u a' / (u a - u a')) *
                ratShift (u a) w := by ring
      rw [hsplit, sum_insert ha₀, erase_insert ha₀]
      congr 1
      by_cases hu₀ : u a₀ = 0
      · simp [hu₀]
      · congr 1
        have hw_inv : ∀ a ∈ J', 1 - u a * (u a₀)⁻¹ ≠ 0 := fun a ha hzero ↦ by
          have hne : u a₀ ≠ u a :=
            hu a₀ (mem_insert_self a₀ J') a (mem_insert_of_mem ha) (fun h ↦ ha₀ (h ▸ ha))
          apply hne
          have h1 : u a * (u a₀)⁻¹ = 1 := (sub_eq_zero.mp hzero).symm
          calc u a₀ = 1 * u a₀ := (one_mul _).symm
            _ = (u a * (u a₀)⁻¹) * u a₀ := by rw [h1]
            _ = u a := by field_simp
        have hterm : ∀ a ∈ J', u a / (u a₀ - u a) = ratShift (u a) (u a₀)⁻¹ := fun a ha ↦ by
          have hne : u a₀ - u a ≠ 0 :=
            sub_ne_zero.mpr (hu a₀ (mem_insert_self a₀ J') a (mem_insert_of_mem ha)
              (fun h ↦ ha₀ (h ▸ ha)))
          have hw_i := hw_inv a ha
          rw [ratShift_def]
          field_simp
        calc ∑ a ∈ J', (∏ a' ∈ J'.erase a, u a' / (u a - u a')) * (u a / (u a₀ - u a))
            = ∑ a ∈ J', (∏ a' ∈ J'.erase a, u a' / (u a - u a')) *
                ratShift (u a) (u a₀)⁻¹ := sum_congr rfl fun a ha ↦ by rw [hterm a ha]
          _ = ∏ a ∈ J', ratShift (u a) (u a₀)⁻¹ := (ih hJ' hw_inv hu').symm
          _ = ∏ a ∈ J', u a / (u a₀ - u a) := prod_congr rfl fun a ha ↦ (hterm a ha).symm

/-- Two-sided partial-fraction expansion for a product of negative-mode and positive-mode
rational shifts on the circle. The constant term `C` is independent of `w`. -/
theorem prod_ratShift_inv_mul_prod_ratShift {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (J : Finset β) {u : α → ℂ} {v : β → ℂ}
    (hu : ∀ a₁ ∈ I, ∀ a₂ ∈ I, a₁ ≠ a₂ → u a₁ ≠ u a₂)
    (hv : ∀ b₁ ∈ J, ∀ b₂ ∈ J, b₁ ≠ b₂ → v b₁ ≠ v b₂)
    (huv : ∀ a ∈ I, ∀ b ∈ J, 1 - u a * v b ≠ 0) :
    ∃ C : ℂ, ∀ {w : ℂ}, w ≠ 0 →
      (∀ a ∈ I, 1 - u a * w⁻¹ ≠ 0) → (∀ b ∈ J, 1 - v b * w ≠ 0) →
      (∏ a ∈ I, ratShift (u a) w⁻¹) * (∏ b ∈ J, ratShift (v b) w) =
        C +
          (∑ a ∈ I, ((∏ b ∈ J, ratShift (u a) (v b)) *
            (∏ a' ∈ I.erase a, u a' / (u a - u a'))) * ratShift (u a) w⁻¹) +
          (∑ b ∈ J, ((∏ a ∈ I, ratShift (u a) (v b)) *
            (∏ b' ∈ J.erase b, v b' / (v b - v b'))) * ratShift (v b) w) := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · rcases J.eq_empty_or_nonempty with rfl | hJ
    · exact ⟨1, fun {_} _ _ _ ↦ by simp⟩
    · refine ⟨0, fun {_} _ _ hbw ↦ ?_⟩
      simp only [prod_empty, one_mul, sum_empty, add_zero, zero_add]
      exact prod_ratShift_eq_sum hJ hbw hv
  · rcases J.eq_empty_or_nonempty with rfl | hJ
    · refine ⟨0, fun {_} _ haw _ ↦ ?_⟩
      simp only [prod_empty, mul_one, sum_empty, add_zero, zero_add, one_mul]
      exact prod_ratShift_eq_sum hI haw hu
    · let αc : α → ℂ := fun a ↦ ∏ a' ∈ I.erase a, u a' / (u a - u a')
      let βc : β → ℂ := fun b ↦ ∏ b' ∈ J.erase b, v b' / (v b - v b')
      refine ⟨∑ a ∈ I, ∑ b ∈ J, αc a * βc b * ratShift (u a) (v b), fun {w} hw haw hbw ↦ ?_⟩
      rw [prod_ratShift_eq_sum hI haw hu, prod_ratShift_eq_sum hJ hbw hv, sum_mul_sum]
      have hpair :
          ∑ a ∈ I, ∑ b ∈ J, (αc a * ratShift (u a) w⁻¹) * (βc b * ratShift (v b) w) =
          (∑ a ∈ I, ∑ b ∈ J, αc a * βc b * ratShift (u a) (v b)) +
          (∑ a ∈ I, (αc a * ∑ b ∈ J, βc b * ratShift (v b) (u a)) * ratShift (u a) w⁻¹) +
          (∑ b ∈ J, (βc b * ∑ a ∈ I, αc a * ratShift (u a) (v b)) * ratShift (v b) w) := by
        have hswap :
            ∑ b ∈ J, (βc b * ∑ a ∈ I, αc a * ratShift (u a) (v b)) * ratShift (v b) w =
            ∑ a ∈ I, ∑ b ∈ J, αc a * βc b * ratShift (u a) (v b) * ratShift (v b) w := by
          rw [sum_comm]
          refine sum_congr rfl fun a _ ↦ ?_
          simp_rw [mul_sum, sum_mul]
          refine sum_congr rfl fun b _ ↦ by ring
        rw [hswap]
        simp_rw [mul_sum, sum_mul, ← sum_add_distrib]
        refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ ?_
        have hrel := ratShift_inv_mul_ratShift hw (haw a ha) (hbw b hb) (huv a ha b hb)
        have hcomm : ratShift (v b) (u a) = ratShift (u a) (v b) := by
          simp only [ratShift_def, mul_comm (v b) (u a)]
        rw [hcomm]
        calc (αc a * ratShift (u a) w⁻¹) * (βc b * ratShift (v b) w)
            = αc a * βc b * (ratShift (u a) w⁻¹ * ratShift (v b) w) := by ring
          _ = αc a * βc b * (ratShift (u a) (v b) *
                (ratShift (u a) w⁻¹ + ratShift (v b) w + 1)) := by rw [hrel]
          _ = αc a * βc b * ratShift (u a) (v b) +
              αc a * (βc b * ratShift (u a) (v b)) * ratShift (u a) w⁻¹ +
              αc a * βc b * ratShift (u a) (v b) * ratShift (v b) w := by ring
      rw [hpair]
      congr 1
      · congr 1
        refine sum_congr rfl fun a ha ↦ ?_
        have huv' : ∀ b ∈ J, 1 - v b * u a ≠ 0 := fun b hb ↦ by
          simpa [mul_comm] using huv a ha b hb
        have hJsum := prod_ratShift_eq_sum hJ huv' hv
        have hcomm : (∏ b ∈ J, ratShift (v b) (u a)) = ∏ b ∈ J, ratShift (u a) (v b) :=
          prod_congr rfl fun b _ ↦ by simp only [ratShift_def, mul_comm]
        rw [← hJsum, hcomm, mul_comm (αc a)]
      · refine sum_congr rfl fun b hb ↦ ?_
        have hIsum := prod_ratShift_eq_sum hI (fun a ha ↦ huv a ha b hb) hu
        rw [← hIsum, mul_comm (βc b)]

/-- Predicate asserting that `f : ℝ → ℂ` admits an absolutely summable Fourier series with
coefficients `c : ℤ → ℂ`, converging pointwise at every `t : ℝ`. -/
def ScalarAbsFourier (f : ℝ → ℂ) (c : ℤ → ℂ) : Prop :=
  Summable c ∧
    ∀ t : ℝ, HasSum (fun k : ℤ ↦ c k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) (f t)

/-- Definitional characterization of `ProbabilityTheory.ScalarAbsFourier`. -/
theorem scalarAbsFourier_iff {f : ℝ → ℂ} {c : ℤ → ℂ} :
    ScalarAbsFourier f c ↔
      Summable c ∧
        ∀ t : ℝ, HasSum (fun k : ℤ ↦ c k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) (f t) :=
  Iff.rfl

/-- Summability of the Fourier coefficients of a `ScalarAbsFourier` function. -/
theorem ScalarAbsFourier.summable {f : ℝ → ℂ} {c : ℤ → ℂ} (h : ScalarAbsFourier f c) :
    Summable c := h.1

/-- Pointwise Fourier series convergence of a `ScalarAbsFourier` function. -/
theorem ScalarAbsFourier.hasSum {f : ℝ → ℂ} {c : ℤ → ℂ} (h : ScalarAbsFourier f c) (t : ℝ) :
    HasSum (fun k : ℤ ↦ c k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) (f t) := h.2 t

private theorem norm_exp_I_int_mul_real (k : ℤ) (t : ℝ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))‖ = 1 := by
  have : Complex.I * (k : ℂ) * (t : ℂ) = (((k : ℝ) * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-- Extracting the `n`-th Fourier coefficient of a `ScalarAbsFourier` function via circle
integration against `zeroTwoPiProbMeasure`. -/
theorem ScalarAbsFourier.integral_eq {f : ℝ → ℂ} {c : ℤ → ℂ}
    (h : ScalarAbsFourier f c) (n : ℤ) :
    ∫ t : ℝ, f t * Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) ∂zeroTwoPiProbMeasure =
      c n := by
  let g : ℤ → ℝ → ℂ := fun k t ↦
    c k * Complex.exp (Complex.I * ((k - n : ℤ) : ℂ) * (t : ℂ))
  have hsum_pt : ∀ t : ℝ, HasSum (fun k ↦ g k t)
      (f t * Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ))) := fun t ↦ by
    refine ((h.2 t).mul_right (Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)))).congr_fun fun k ↦ ?_
    simp only [g, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hmeas : ∀ k : ℤ, AEStronglyMeasurable (g k) zeroTwoPiProbMeasure := fun k ↦
    Continuous.aestronglyMeasurable <|
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))
  have hbound : ∑' k : ℤ, ∫⁻ t : ℝ, ‖g k t‖ₑ ∂zeroTwoPiProbMeasure ≠ ⊤ := by
    have hnorm_k : ∀ k : ℤ, ∫⁻ t : ℝ, ‖g k t‖ₑ ∂zeroTwoPiProbMeasure =
        ENNReal.ofReal ‖c k‖ := fun k ↦ by
      have hconst : ∀ t : ℝ, ‖g k t‖ₑ = ENNReal.ofReal ‖c k‖ := fun t ↦ by
        rw [← ofReal_norm]
        congr 1
        simp only [g, norm_mul, norm_exp_I_int_mul_real, mul_one]
      simp_rw [hconst, lintegral_const, measure_univ, mul_one]
    simp_rw [hnorm_k]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ norm_nonneg _) h.1.norm]
    exact ENNReal.ofReal_ne_top
  have heq : (fun t : ℝ ↦ f t * Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ))) =
      fun t ↦ ∑' k : ℤ, g k t := funext fun t ↦ (hsum_pt t).tsum_eq.symm
  rw [heq, integral_tsum hmeas hbound]
  have hterm : ∀ k : ℤ, ∫ t : ℝ, g k t ∂zeroTwoPiProbMeasure =
      if k = n then c n else 0 := fun k ↦ by
    simp only [g, integral_const_mul, integral_exp_I_mul_zeroTwoPi, sub_eq_zero]
    split_ifs with hkn
    · subst hkn; simp
    · simp
  simp_rw [hterm]
  rw [tsum_ite_eq]

/-- The zero function has vanishing `ScalarAbsFourier` representation. -/
theorem ScalarAbsFourier.zero : ScalarAbsFourier (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨summable_zero, fun _ ↦ by simp⟩

/-- A constant function has `ScalarAbsFourier` representation supported at mode `0`. -/
theorem ScalarAbsFourier.const (a : ℂ) :
    ScalarAbsFourier (fun _ ↦ a) (fun k ↦ if k = 0 then a else 0) := by
  refine ⟨summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_, fun t ↦ ?_⟩
  · simp only [mem_singleton] at hk; simp [hk]
  · refine (hasSum_ite_eq (0 : ℤ) a).congr_fun fun k ↦ ?_
    by_cases hk : k = 0 <;> simp [hk]

/-- Sum of two `ScalarAbsFourier` functions. -/
theorem ScalarAbsFourier.add {f₁ f₂ : ℝ → ℂ} {c₁ c₂ : ℤ → ℂ}
    (h₁ : ScalarAbsFourier f₁ c₁) (h₂ : ScalarAbsFourier f₂ c₂) :
    ScalarAbsFourier (fun t ↦ f₁ t + f₂ t) (fun k ↦ c₁ k + c₂ k) :=
  ⟨h₁.1.add h₂.1, fun t ↦ by
    simpa [add_mul] using (h₁.2 t).add (h₂.2 t)⟩

/-- Scalar multiple of a `ScalarAbsFourier` function. -/
theorem ScalarAbsFourier.smul (a : ℂ) {f : ℝ → ℂ} {c : ℤ → ℂ}
    (h : ScalarAbsFourier f c) :
    ScalarAbsFourier (fun t ↦ a * f t) (fun k ↦ a * c k) :=
  ⟨h.1.mul_left a, fun t ↦ by
    simpa [mul_assoc] using (h.2 t).mul_left a⟩

/-- Finite sum of `ScalarAbsFourier` functions. -/
theorem ScalarAbsFourier.finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℂ} {c : ι → ℤ → ℂ} (h : ∀ i ∈ s, ScalarAbsFourier (f i) (c i)) :
    ScalarAbsFourier (fun t ↦ ∑ i ∈ s, f i t) (fun k ↦ ∑ i ∈ s, c i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ScalarAbsFourier.zero
  | insert i s hi ih =>
    have h1 := h i (mem_insert_self i s)
    have h2 := ih fun j hj ↦ h j (mem_insert_of_mem hj)
    simpa [sum_insert hi] using h1.add h2

/-- Pointwise product of two `ScalarAbsFourier` functions has Fourier coefficients given by
discrete convolution. -/
theorem ScalarAbsFourier.mul {f₁ f₂ : ℝ → ℂ} {c₁ c₂ : ℤ → ℂ}
    (h₁ : ScalarAbsFourier f₁ c₁) (h₂ : ScalarAbsFourier f₂ c₂) :
    ScalarAbsFourier (fun t ↦ f₁ t * f₂ t) (fun n ↦ ∑' k : ℤ, c₁ (n - k) * c₂ k) := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1 - p.2, p.2)
      invFun := fun q ↦ (q.1 + q.2, q.2)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by ring) rfl
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by ring) rfl }
  have hprod_norm : Summable fun p : ℤ × ℤ ↦ ‖c₁ p.1‖ * ‖c₂ p.2‖ :=
    h₁.1.norm.mul_of_nonneg h₂.1.norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hshift_norm : Summable fun p : ℤ × ℤ ↦ ‖c₁ (p.1 - p.2) * c₂ p.2‖ :=
    (hprod_norm.comp_injective e.injective).congr fun p ↦ by simp [e]
  have hshift : Summable fun p : ℤ × ℤ ↦ c₁ (p.1 - p.2) * c₂ p.2 := hshift_norm.of_norm
  have hconv_summ : Summable fun n : ℤ ↦ ∑' k : ℤ, c₁ (n - k) * c₂ k := by
    have hmaj : Summable fun n : ℤ ↦ ∑' k : ℤ, ‖c₁ (n - k) * c₂ k‖ :=
      (hshift_norm.hasSum.prod_fiberwise fun n ↦ (hshift_norm.prod_factor n).hasSum).summable
    refine Summable.of_norm_bounded hmaj fun n ↦ ?_
    exact norm_tsum_le_tsum_norm (hshift_norm.comp_injective (Prod.mk_right_injective n))
  refine ⟨hconv_summ, fun t ↦ ?_⟩
  have hmul_prod : HasSum
      (fun p : ℤ × ℤ ↦ (c₁ p.1 * Complex.exp (Complex.I * (p.1 : ℂ) * (t : ℂ))) *
        (c₂ p.2 * Complex.exp (Complex.I * (p.2 : ℂ) * (t : ℂ))))
      (f₁ t * f₂ t) := by
    have hprod_t : Summable fun p : ℤ × ℤ ↦
        (c₁ p.1 * Complex.exp (Complex.I * (p.1 : ℂ) * (t : ℂ))) *
          (c₂ p.2 * Complex.exp (Complex.I * (p.2 : ℂ) * (t : ℂ))) :=
      Summable.of_norm_bounded hprod_norm fun p ↦ by
        simp [norm_exp_I_int_mul_real]
    exact (h₁.2 t).mul (h₂.2 t) hprod_t
  have hcomp : HasSum
      (fun p : ℤ × ℤ ↦ (c₁ (p.1 - p.2) * c₂ p.2) *
        Complex.exp (Complex.I * (p.1 : ℂ) * (t : ℂ)))
      (f₁ t * f₂ t) := by
    refine (e.hasSum_iff.mpr hmul_prod).congr_fun fun ⟨n, k⟩ ↦ ?_
    simp only [e, Equiv.coe_fn_mk, Function.comp_apply]
    symm
    calc (c₁ (n - k) * Complex.exp (Complex.I * ((n - k : ℤ) : ℂ) * (t : ℂ))) *
          (c₂ k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)))
        = (c₁ (n - k) * c₂ k) *
          (Complex.exp (Complex.I * ((n - k : ℤ) : ℂ) * (t : ℂ)) *
            Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) := by ring
      _ = (c₁ (n - k) * c₂ k) * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  have hfib : HasSum
      (fun n : ℤ ↦ ∑' k : ℤ, (c₁ (n - k) * c₂ k) *
        Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)))
      (f₁ t * f₂ t) :=
    hcomp.prod_fiberwise fun n ↦
      ((hshift.comp_injective (Prod.mk_right_injective n)).mul_right _).hasSum
  exact hfib.congr_fun fun n ↦ tsum_mul_right.symm

private theorem scalarAbsFourier_ratShift_exp_I {c : ℂ} (hc : ‖c‖ < 1) :
    ScalarAbsFourier (fun t : ℝ ↦ ratShift c (Complex.exp (Complex.I * (t : ℂ))))
      (fun n : ℤ ↦ if 0 < n then c ^ n.toNat else 0) := by
  have hgeom : Summable fun k : ℕ ↦ c ^ (k + 1) :=
    ((summable_geometric_of_lt_one (norm_nonneg c) hc).mul_left ‖c‖).of_norm_bounded fun k ↦ by
      rw [norm_pow, pow_succ']
  let e : ℕ ↪ ℤ := ⟨fun k ↦ (k + 1 : ℤ), fun a b h ↦ by
    have : (a : ℤ) = (b : ℤ) := add_right_cancel h
    exact_mod_cast this⟩
  have he_apply : ∀ k : ℕ, e k = (k : ℤ) + 1 := fun _ ↦ rfl
  have hsumm : Summable fun n : ℤ ↦ if 0 < n then c ^ n.toNat else 0 := by
    have hind : (fun n : ℤ ↦ if 0 < n then c ^ n.toNat else 0) =
        (Set.range e).indicator fun n ↦ c ^ n.toNat := by
      funext n
      by_cases hn : 0 < n
      · have hmem : n ∈ Set.range e := ⟨n.toNat - 1, by rw [he_apply]; omega⟩
        simp [hn, hmem]
      · have hmem : n ∉ Set.range e := by
          rintro ⟨k, hk⟩
          rw [he_apply] at hk
          omega
        simp [hn, hmem]
    rw [hind, ← summable_subtype_iff_indicator]
    have h1 : Summable fun k : ℕ ↦ c ^ (e k).toNat :=
      hgeom.congr fun k ↦ by rw [he_apply]; congr 1
    exact (Equiv.ofInjective e e.injective).summable_iff.mp h1
  refine ⟨hsumm, fun t ↦ ?_⟩
  have hnorm : ‖c * Complex.exp (Complex.I * (t : ℂ))‖ < 1 := by
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]; exact hc
  have hg : HasSum
      (fun k : ℕ ↦ c ^ (k + 1) * Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * (t : ℂ)))
      (ratShift c (Complex.exp (Complex.I * (t : ℂ)))) := by
    have h0 := (hasSum_geometric_of_norm_lt_one hnorm).mul_left
      (c * Complex.exp (Complex.I * (t : ℂ)))
    rw [show c * Complex.exp (Complex.I * (t : ℂ)) *
        (1 - c * Complex.exp (Complex.I * (t : ℂ)))⁻¹ =
        ratShift c (Complex.exp (Complex.I * (t : ℂ))) by rw [ratShift_def, div_eq_mul_inv]] at h0
    refine h0.congr_fun fun k ↦ ?_
    rw [← pow_succ', mul_pow, ← Complex.exp_nat_mul]; congr 2; ring
  have hsub : HasSum (fun x : Set.range e ↦
      (if 0 < (x : ℤ) then c ^ (x : ℤ).toNat else 0) *
        Complex.exp (Complex.I * ((x : ℤ) : ℂ) * (t : ℂ)))
      (ratShift c (Complex.exp (Complex.I * (t : ℂ)))) := by
    rw [← (Equiv.ofInjective e e.injective).hasSum_iff]
    refine hg.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, Equiv.ofInjective_apply, he_apply]
    have hpos : (0 : ℤ) < (k : ℤ) + 1 := by omega
    have htoNat : ((k : ℤ) + 1).toNat = k + 1 := by omega
    simp [hpos, htoNat]
  refine hasSum_subtype_iff_of_support_subset ?_ |>.mp hsub
  intro n hn
  simp only [Function.mem_support, ne_eq] at hn
  have hpos : 0 < n := by
    by_contra hle; simp [hle] at hn
  exact ⟨n.toNat - 1, by rw [he_apply]; omega⟩

private theorem scalarAbsFourier_ratShift_exp_neg_I {c : ℂ} (hc : ‖c‖ < 1) :
    ScalarAbsFourier (fun t : ℝ ↦ ratShift c (Complex.exp (-Complex.I * (t : ℂ))))
      (fun n : ℤ ↦ if n < 0 then c ^ (-n).toNat else 0) := by
  have hpos := scalarAbsFourier_ratShift_exp_I hc
  refine ⟨?_, fun t ↦ ?_⟩
  · have h := hpos.1.comp_injective neg_injective
    refine h.congr fun n ↦ ?_
    simp only [Function.comp_apply, Left.neg_pos_iff]
  · have ht := (Equiv.neg ℤ).hasSum_iff.mpr (hpos.2 (-t))
    have hval : ratShift c (Complex.exp (Complex.I * ((-t : ℝ) : ℂ))) =
        ratShift c (Complex.exp (-Complex.I * (t : ℂ))) := by
      congr 2; push_cast; ring
    dsimp only at ht
    rw [hval] at ht
    refine ht.congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, Equiv.neg_apply, Left.neg_pos_iff]
    split_ifs with hn
    · congr 2; push_cast; ring
    · simp

/-- Fourier coefficients of $c e^{it} / (1 - c e^{it})$ on $[0, 2\pi]$ for $\|c\| < 1$:
positive modes $n > 0$ evaluate to $c^n$, while nonpositive modes vanish. -/
theorem integral_ratShift_exp_I_mul_zeroTwoPi {c : ℂ} (hc : ‖c‖ < 1) (n : ℤ) :
    ∫ t : ℝ, ratShift c (Complex.exp (Complex.I * (t : ℂ))) *
        Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) ∂zeroTwoPiProbMeasure =
      if 0 < n then c ^ n.toNat else 0 :=
  (scalarAbsFourier_ratShift_exp_I hc).integral_eq n

/-- Fourier coefficients of $c e^{-it} / (1 - c e^{-it})$ on $[0, 2\pi]$ for $\|c\| < 1$:
negative modes $n < 0$ evaluate to $c^{-n}$, while nonnegative modes vanish. -/
theorem integral_ratShift_exp_neg_I_mul_zeroTwoPi {c : ℂ} (hc : ‖c‖ < 1) (n : ℤ) :
    ∫ t : ℝ, ratShift c (Complex.exp (-Complex.I * (t : ℂ))) *
        Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) ∂zeroTwoPiProbMeasure =
      if n < 0 then c ^ (-n).toNat else 0 :=
  (scalarAbsFourier_ratShift_exp_neg_I hc).integral_eq n

end PartialFractions

/-! ### Part 2: Rational Wiener--Hopf symbols in `SubsetAlgebra` -/

section RationalSymbols

/-- Test functions for CUE logarithmic-derivative ratios indexed by $\mathbb{C} \sqcup \mathbb{C}$:
`Sum.inl α` carries the negative-mode shift $e^{-\alpha} e^{-it} / (1 - e^{-\alpha} e^{-it})$ and
`Sum.inr β` carries the positive-mode shift $e^{-\beta} e^{it} / (1 - e^{-\beta} e^{it})$. -/
noncomputable def cueShiftFun : ℂ ⊕ ℂ → ℝ → ℂ
  | Sum.inl α, t => ratShift (Complex.exp (-α)) (Complex.exp (-Complex.I * (t : ℂ)))
  | Sum.inr β, t => ratShift (Complex.exp (-β)) (Complex.exp (Complex.I * (t : ℂ)))

@[simp, grind =]
theorem cueShiftFun_inl (α : ℂ) (t : ℝ) :
    cueShiftFun (Sum.inl α) t =
      Complex.exp (-α) * Complex.exp (-Complex.I * (t : ℂ)) /
        (1 - Complex.exp (-α) * Complex.exp (-Complex.I * (t : ℂ))) := (rfl)

@[simp, grind =]
theorem cueShiftFun_inr (β : ℂ) (t : ℝ) :
    cueShiftFun (Sum.inr β) t =
      Complex.exp (-β) * Complex.exp (Complex.I * (t : ℂ)) /
        (1 - Complex.exp (-β) * Complex.exp (Complex.I * (t : ℂ))) := (rfl)

/-- Fourier coefficients of `ProbabilityTheory.cueShiftFun`. -/
noncomputable def cueShiftFourierCoeff : ℂ ⊕ ℂ → ℤ → ℂ
  | Sum.inl α, k => if k < 0 then Complex.exp (-α) ^ (-k).toNat else 0
  | Sum.inr β, k => if 0 < k then Complex.exp (-β) ^ k.toNat else 0

@[simp, grind =]
theorem cueShiftFourierCoeff_inl (α : ℂ) (k : ℤ) :
    cueShiftFourierCoeff (Sum.inl α) k =
      if k < 0 then Complex.exp (-α) ^ (-k).toNat else 0 := (rfl)

@[simp, grind =]
theorem cueShiftFourierCoeff_inr (β : ℂ) (k : ℤ) :
    cueShiftFourierCoeff (Sum.inr β) k =
      if 0 < k then Complex.exp (-β) ^ k.toNat else 0 := (rfl)

@[simp, grind =]
theorem cueShiftFourierCoeff_zero (x : ℂ ⊕ ℂ) : cueShiftFourierCoeff x 0 = 0 := by
  cases x <;> simp

/-- For $\mathrm{Re}(z) > 0$, $\|e^{-z}\| < 1$. -/
theorem norm_exp_neg_lt_one {z : ℂ} (hz : 0 < z.re) : ‖Complex.exp (-z)‖ < 1 := by
  rw [Complex.norm_exp, Complex.neg_re]
  exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)

/-- The negative-mode shift function `cueShiftFun (Sum.inl α)` has an absolutely convergent
Fourier series for $\mathrm{Re}(\alpha) > 0$. -/
theorem scalarAbsFourier_cueShiftFun_inl {α : ℂ} (hα : 0 < α.re) :
    ScalarAbsFourier (cueShiftFun (Sum.inl α)) (cueShiftFourierCoeff (Sum.inl α)) :=
  scalarAbsFourier_ratShift_exp_neg_I (norm_exp_neg_lt_one hα)

/-- The positive-mode shift function `cueShiftFun (Sum.inr β)` has an absolutely convergent
Fourier series for $\mathrm{Re}(\beta) > 0$. -/
theorem scalarAbsFourier_cueShiftFun_inr {β : ℂ} (hβ : 0 < β.re) :
    ScalarAbsFourier (cueShiftFun (Sum.inr β)) (cueShiftFourierCoeff (Sum.inr β)) :=
  scalarAbsFourier_ratShift_exp_I (norm_exp_neg_lt_one hβ)

/-- Continuity of `cueShiftFun x` on $\mathbb{R}$ when all shift parameters have positive real
part. -/
theorem continuous_cueShiftFun {A B : Finset ℂ}
    (hA : ∀ α ∈ A, 0 < α.re) (hB : ∀ β ∈ B, 0 < β.re)
    {x : ℂ ⊕ ℂ} (hx : x ∈ A.image Sum.inl ∪ B.image Sum.inr) :
    Continuous (cueShiftFun x) := by
  rcases mem_union.mp hx with h | h
  · rcases mem_image.mp h with ⟨α, hα, rfl⟩
    have hnorm := norm_exp_neg_lt_one (hA α hα)
    have hnum : Continuous fun t : ℝ ↦
        Complex.exp (-α) * Complex.exp (-Complex.I * (t : ℂ)) :=
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))
    refine hnum.div (continuous_const.sub hnum) fun t h0 ↦ ?_
    have heq : Complex.exp (-α) * Complex.exp (-Complex.I * (t : ℂ)) = 1 :=
      (sub_eq_zero.mp h0).symm
    have hn := congrArg norm heq
    rw [norm_mul, show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, norm_one] at hn
    exact hnorm.ne hn
  · rcases mem_image.mp h with ⟨β, hβ, rfl⟩
    have hnorm := norm_exp_neg_lt_one (hB β hβ)
    have hnum : Continuous fun t : ℝ ↦
        Complex.exp (-β) * Complex.exp (Complex.I * (t : ℂ)) :=
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))
    refine hnum.div (continuous_const.sub hnum) fun t h0 ↦ ?_
    have heq : Complex.exp (-β) * Complex.exp (Complex.I * (t : ℂ)) = 1 :=
      (sub_eq_zero.mp h0).symm
    have hn := congrArg norm heq
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, norm_one] at hn
    exact hnorm.ne hn

/-- Componentwise Fourier coefficient of a `ProbabilityTheory.SubsetAlgebra`-valued function on
$[0, 2\pi]$ with respect to `ProbabilityTheory.zeroTwoPiProbMeasure`. -/
noncomputable def subsetFourierCoeff {α : Type*} (S : Finset α)
    (g : ℝ → SubsetAlgebra S) (n : ℤ) : SubsetAlgebra S :=
  SubsetAlgebra.ofFun S fun J ↦
    ∫ t : ℝ, (g t).eval J * Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ))
      ∂zeroTwoPiProbMeasure

/-- Definitional unfolding of `ProbabilityTheory.subsetFourierCoeff`. -/
theorem subsetFourierCoeff_def {α : Type*} (S : Finset α)
    (g : ℝ → SubsetAlgebra S) (n : ℤ) :
    subsetFourierCoeff S g n = SubsetAlgebra.ofFun S fun J ↦
      ∫ t : ℝ, (g t).eval J * Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ))
        ∂zeroTwoPiProbMeasure := (rfl)

@[simp]
theorem eval_subsetFourierCoeff {α : Type*} {S : Finset α} (g : ℝ → SubsetAlgebra S)
    (n : ℤ) {J : Finset α} (hJ : J ⊆ S) :
    (subsetFourierCoeff S g n).eval J =
      ∫ t : ℝ, (g t).eval J * Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ))
        ∂zeroTwoPiProbMeasure := by
  rw [subsetFourierCoeff_def, SubsetAlgebra.eval_ofFun _ hJ]

/-- The negative-mode Wiener--Hopf factor $\varphi_-(t)$ in `SubsetAlgebra`. -/
noncomputable def cueSymMinus (A B : Finset ℂ) (t : ℝ) :
    SubsetAlgebra (A.image Sum.inl ∪ B.image Sum.inr) :=
  ∏ α ∈ A, (1 + cueShiftFun (Sum.inl α) t •
    SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inl α))

/-- Definitional unfolding of `ProbabilityTheory.cueSymMinus`. -/
theorem cueSymMinus_def (A B : Finset ℂ) (t : ℝ) :
    cueSymMinus A B t = ∏ α ∈ A, (1 + cueShiftFun (Sum.inl α) t •
      SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inl α)) := (rfl)

/-- The inverse negative-mode Wiener--Hopf factor $\varphi_-^{-1}(t)$ in `SubsetAlgebra`. -/
noncomputable def cueSymMinusInv (A B : Finset ℂ) (t : ℝ) :
    SubsetAlgebra (A.image Sum.inl ∪ B.image Sum.inr) :=
  ∏ α ∈ A, (1 - cueShiftFun (Sum.inl α) t •
    SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inl α))

/-- Definitional unfolding of `ProbabilityTheory.cueSymMinusInv`. -/
theorem cueSymMinusInv_def (A B : Finset ℂ) (t : ℝ) :
    cueSymMinusInv A B t = ∏ α ∈ A, (1 - cueShiftFun (Sum.inl α) t •
      SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inl α)) := (rfl)

/-- The positive-mode Wiener--Hopf factor $\varphi_+(t)$ in `SubsetAlgebra`. -/
noncomputable def cueSymPlus (A B : Finset ℂ) (t : ℝ) :
    SubsetAlgebra (A.image Sum.inl ∪ B.image Sum.inr) :=
  ∏ β ∈ B, (1 + cueShiftFun (Sum.inr β) t •
    SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inr β))

/-- Definitional unfolding of `ProbabilityTheory.cueSymPlus`. -/
theorem cueSymPlus_def (A B : Finset ℂ) (t : ℝ) :
    cueSymPlus A B t = ∏ β ∈ B, (1 + cueShiftFun (Sum.inr β) t •
      SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inr β)) := (rfl)

/-- The inverse positive-mode Wiener--Hopf factor $\varphi_+^{-1}(t)$ in `SubsetAlgebra`. -/
noncomputable def cueSymPlusInv (A B : Finset ℂ) (t : ℝ) :
    SubsetAlgebra (A.image Sum.inl ∪ B.image Sum.inr) :=
  ∏ β ∈ B, (1 - cueShiftFun (Sum.inr β) t •
    SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inr β))

/-- Definitional unfolding of `ProbabilityTheory.cueSymPlusInv`. -/
theorem cueSymPlusInv_def (A B : Finset ℂ) (t : ℝ) :
    cueSymPlusInv A B t = ∏ β ∈ B, (1 - cueShiftFun (Sum.inr β) t •
      SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inr β)) := (rfl)

/-- The full rational Toeplitz symbol $\varphi(t) = \varphi_-(t) \varphi_+(t)$. -/
noncomputable def cueSym (A B : Finset ℂ) (t : ℝ) :
    SubsetAlgebra (A.image Sum.inl ∪ B.image Sum.inr) :=
  cueSymMinus A B t * cueSymPlus A B t

/-- Definitional unfolding of `ProbabilityTheory.cueSym`. -/
theorem cueSym_def (A B : Finset ℂ) (t : ℝ) :
    cueSym A B t = cueSymMinus A B t * cueSymPlus A B t := (rfl)

/-- The Hankel symbol $\psi_b(t) = \varphi_-(t) \varphi_+^{-1}(t)$. -/
noncomputable def cueSymB (A B : Finset ℂ) (t : ℝ) :
    SubsetAlgebra (A.image Sum.inl ∪ B.image Sum.inr) :=
  cueSymMinus A B t * cueSymPlusInv A B t

/-- Definitional unfolding of `ProbabilityTheory.cueSymB`. -/
theorem cueSymB_def (A B : Finset ℂ) (t : ℝ) :
    cueSymB A B t = cueSymMinus A B t * cueSymPlusInv A B t := (rfl)

/-- The conjugate Hankel symbol $\psi_b^{-1}(t) = \varphi_-^{-1}(t) \varphi_+(t)$. -/
noncomputable def cueSymBInv (A B : Finset ℂ) (t : ℝ) :
    SubsetAlgebra (A.image Sum.inl ∪ B.image Sum.inr) :=
  cueSymMinusInv A B t * cueSymPlus A B t

/-- Definitional unfolding of `ProbabilityTheory.cueSymBInv`. -/
theorem cueSymBInv_def (A B : Finset ℂ) (t : ℝ) :
    cueSymBInv A B t = cueSymMinusInv A B t * cueSymPlus A B t := (rfl)

/-- Finite-rank negative-mode Hankel coefficient associated with $\alpha \in A$. -/
noncomputable def cueCoeffA (A B : Finset ℂ) (α : ℂ) :
    SubsetAlgebra (A.image Sum.inl ∪ B.image Sum.inr) :=
  (-SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inl α)) *
    (∏ β ∈ B, (1 - (-Complex.exp (-(α + β)) / (1 - Complex.exp (-(α + β)))) •
      SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inr β))) *
    (∏ α' ∈ A.erase α, (1 + (-Complex.exp (-(α' - α)) / (1 - Complex.exp (-(α' - α)))) •
      SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inl α')))

/-- Definitional unfolding of `ProbabilityTheory.cueCoeffA`. -/
theorem cueCoeffA_def (A B : Finset ℂ) (α : ℂ) :
    cueCoeffA A B α =
      (-SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inl α)) *
        (∏ β ∈ B, (1 - (-Complex.exp (-(α + β)) / (1 - Complex.exp (-(α + β)))) •
          SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inr β))) *
        (∏ α' ∈ A.erase α, (1 + (-Complex.exp (-(α' - α)) / (1 - Complex.exp (-(α' - α)))) •
          SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inl α'))) := (rfl)

/-- Finite-rank positive-mode Hankel coefficient associated with $\beta \in B$. -/
noncomputable def cueCoeffB (A B : Finset ℂ) (β : ℂ) :
    SubsetAlgebra (A.image Sum.inl ∪ B.image Sum.inr) :=
  (-SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inr β)) *
    (∏ α ∈ A, (1 - (-Complex.exp (-(α + β)) / (1 - Complex.exp (-(α + β)))) •
      SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inl α))) *
    (∏ β' ∈ B.erase β, (1 + (-Complex.exp (-(β' - β)) / (1 - Complex.exp (-(β' - β)))) •
      SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inr β')))

/-- Definitional unfolding of `ProbabilityTheory.cueCoeffB`. -/
theorem cueCoeffB_def (A B : Finset ℂ) (β : ℂ) :
    cueCoeffB A B β =
      (-SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inr β)) *
        (∏ α ∈ A, (1 - (-Complex.exp (-(α + β)) / (1 - Complex.exp (-(α + β)))) •
          SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inl α))) *
        (∏ β' ∈ B.erase β, (1 + (-Complex.exp (-(β' - β)) / (1 - Complex.exp (-(β' - β)))) •
          SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inr β'))) := (rfl)

@[simp, grind =]
theorem eval_empty_cueCoeffA (A B : Finset ℂ) (α : ℂ) :
    (cueCoeffA A B α).eval ∅ = 0 := by
  rw [cueCoeffA_def, ← SubsetAlgebra.evalEmptyHom_apply, map_mul, map_mul, map_neg,
    SubsetAlgebra.evalEmptyHom_apply, SubsetAlgebra.eval_single_empty]
  ring

@[simp, grind =]
theorem eval_empty_cueCoeffB (A B : Finset ℂ) (β : ℂ) :
    (cueCoeffB A B β).eval ∅ = 0 := by
  rw [cueCoeffB_def, ← SubsetAlgebra.evalEmptyHom_apply, map_mul, map_mul, map_neg,
    SubsetAlgebra.evalEmptyHom_apply, SubsetAlgebra.eval_single_empty]
  ring

private theorem one_sub_smul_single_mul_one_add {α : Type*} (S : Finset α) (x : α) (c : ℂ) :
    (1 - c • SubsetAlgebra.single S x) * (1 + c • SubsetAlgebra.single S x) = 1 := by
  have hsq : (c • SubsetAlgebra.single S x) * (c • SubsetAlgebra.single S x) = 0 := by
    rw [smul_mul_smul_comm, SubsetAlgebra.single_mul_single, smul_zero]
  calc (1 - c • SubsetAlgebra.single S x) * (1 + c • SubsetAlgebra.single S x)
      = 1 - (c • SubsetAlgebra.single S x) * (c • SubsetAlgebra.single S x) := by ring
    _ = 1 := by rw [hsq, sub_zero]

private theorem cueSymMinusInv_mul_cueSymMinus (A B : Finset ℂ) (t : ℝ) :
    cueSymMinusInv A B t * cueSymMinus A B t = 1 := by
  rw [cueSymMinusInv_def, cueSymMinus_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun α _ ↦ one_sub_smul_single_mul_one_add _ _ _

private theorem cueSymPlusInv_mul_cueSymPlus (A B : Finset ℂ) (t : ℝ) :
    cueSymPlusInv A B t * cueSymPlus A B t = 1 := by
  rw [cueSymPlusInv_def, cueSymPlus_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun β _ ↦ one_sub_smul_single_mul_one_add _ _ _

private theorem cueSym_mul_cueSymPlusInv (A B : Finset ℂ) (t : ℝ) :
    cueSym A B t * cueSymPlusInv A B t = cueSymMinus A B t := by
  rw [cueSym_def, mul_assoc, mul_comm (cueSymPlus A B t), cueSymPlusInv_mul_cueSymPlus, mul_one]

private theorem cueSymMinusInv_mul_cueSymB (A B : Finset ℂ) (t : ℝ) :
    cueSymMinusInv A B t * cueSymB A B t = cueSymPlusInv A B t := by
  rw [cueSymB_def, ← mul_assoc, cueSymMinusInv_mul_cueSymMinus, one_mul]

private theorem cueSymMinus_mul_cueSymBInv (A B : Finset ℂ) (t : ℝ) :
    cueSymMinus A B t * cueSymBInv A B t = cueSymPlus A B t := by
  rw [cueSymBInv_def, ← mul_assoc, mul_comm (cueSymMinus A B t),
    cueSymMinusInv_mul_cueSymMinus, one_mul]

private theorem cueSymB_mul_cueSymBInv (A B : Finset ℂ) (t : ℝ) :
    cueSymB A B t * cueSymBInv A B t = 1 := by
  rw [cueSymB_def, cueSymBInv_def]
  calc (cueSymMinus A B t * cueSymPlusInv A B t) *
        (cueSymMinusInv A B t * cueSymPlus A B t)
      = (cueSymMinusInv A B t * cueSymMinus A B t) *
        (cueSymPlusInv A B t * cueSymPlus A B t) := by ring
    _ = 1 := by rw [cueSymMinusInv_mul_cueSymMinus, cueSymPlusInv_mul_cueSymPlus, mul_one]

private def SubsetAbsFourier {α : Type*} (S : Finset α) (g : ℝ → SubsetAlgebra S) : Prop :=
  ∀ J ⊆ S, ScalarAbsFourier (fun t ↦ (g t).eval J)
    (fun n ↦ (subsetFourierCoeff S g n).eval J)

private theorem SubsetAbsFourier.of_exists {α : Type*} {S : Finset α} {g : ℝ → SubsetAlgebra S}
    (h : ∀ J ⊆ S, ∃ c : ℤ → ℂ, ScalarAbsFourier (fun t ↦ (g t).eval J) c) :
    SubsetAbsFourier S g := fun J hJ ↦ by
  obtain ⟨c, hc⟩ := h J hJ
  have heq : (fun n ↦ (subsetFourierCoeff S g n).eval J) = c :=
    funext fun n ↦ by rw [eval_subsetFourierCoeff _ _ hJ, hc.integral_eq n]
  rwa [heq]

private theorem SubsetAbsFourier.one {α : Type*} (S : Finset α) :
    SubsetAbsFourier S (fun _ ↦ (1 : SubsetAlgebra S)) :=
  SubsetAbsFourier.of_exists fun J _ ↦ by
    classical
    by_cases hJ : J = ∅
    · subst hJ
      refine ⟨fun k ↦ if k = 0 then 1 else 0, ?_⟩
      simpa only [SubsetAlgebra.eval_one_empty] using ScalarAbsFourier.const 1
    · refine ⟨fun _ ↦ 0, ?_⟩
      simpa only [SubsetAlgebra.eval_one_of_ne_empty hJ] using ScalarAbsFourier.zero

private theorem SubsetAbsFourier.one_add_smul_single {α : Type*} (S : Finset α)
    {x : α} (hx : x ∈ S) {f : ℝ → ℂ} {c : ℤ → ℂ} (hf : ScalarAbsFourier f c) :
    SubsetAbsFourier S (fun t ↦ 1 + f t • SubsetAlgebra.single S x) :=
  SubsetAbsFourier.of_exists fun J _ ↦ by
    classical
    by_cases hJ0 : J = ∅
    · subst hJ0
      refine ⟨fun k ↦ if k = 0 then 1 else 0, ?_⟩
      simpa only [SubsetAlgebra.eval_add, SubsetAlgebra.eval_one_empty, SubsetAlgebra.eval_smul,
        SubsetAlgebra.eval_single_empty, mul_zero, add_zero] using ScalarAbsFourier.const 1
    · by_cases hJx : J = {x}
      · subst hJx
        refine ⟨c, ?_⟩
        simpa only [SubsetAlgebra.eval_add, SubsetAlgebra.eval_one_of_ne_empty hJ0, zero_add,
          SubsetAlgebra.eval_smul, SubsetAlgebra.eval_single_self hx, mul_one] using hf
      · refine ⟨fun _ ↦ 0, ?_⟩
        have hzero : ∀ t, (1 + f t • SubsetAlgebra.single S x).eval J = 0 := fun t ↦ by
          rw [SubsetAlgebra.eval_add, SubsetAlgebra.eval_one_of_ne_empty hJ0,
            SubsetAlgebra.eval_smul, SubsetAlgebra.eval_single_of_mem hx,
            ite_eq_right_iff.mpr fun h ↦ (hJx h).elim, mul_zero, add_zero]
        simpa only [hzero] using ScalarAbsFourier.zero

private theorem SubsetAbsFourier.mul {α : Type*} {S : Finset α}
    {g₁ g₂ : ℝ → SubsetAlgebra S} (h₁ : SubsetAbsFourier S g₁) (h₂ : SubsetAbsFourier S g₂) :
    SubsetAbsFourier S (fun t ↦ g₁ t * g₂ t) :=
  SubsetAbsFourier.of_exists fun J hJ ↦ by
    classical
    have hK : ∀ K ∈ J.powerset, ScalarAbsFourier
        (fun t ↦ (g₁ t).eval K * (g₂ t).eval (J \ K))
        (fun n ↦ ∑' k : ℤ, (subsetFourierCoeff S g₁ (n - k)).eval K *
          (subsetFourierCoeff S g₂ k).eval (J \ K)) := fun K hK ↦
      (h₁ K ((mem_powerset.mp hK).trans hJ)).mul
        (h₂ (J \ K) (sdiff_subset.trans hJ))
    have hsum := ScalarAbsFourier.finset_sum J.powerset hK
    exact ⟨_, by simpa only [SubsetAlgebra.eval_mul] using hsum⟩

private theorem SubsetAbsFourier.mul_coeff_eq {α : Type*} {S : Finset α}
    {g₁ g₂ : ℝ → SubsetAlgebra S} (h₁ : SubsetAbsFourier S g₁) (h₂ : SubsetAbsFourier S g₂)
    {J : Finset α} (hJ : J ⊆ S) (n : ℤ) :
    (subsetFourierCoeff S (fun t ↦ g₁ t * g₂ t) n).eval J =
      ∑' k : ℤ, (subsetFourierCoeff S g₁ (n - k) * subsetFourierCoeff S g₂ k).eval J := by
  classical
  have hK : ∀ K ∈ J.powerset, ScalarAbsFourier
      (fun t ↦ (g₁ t).eval K * (g₂ t).eval (J \ K))
      (fun m ↦ ∑' k : ℤ, (subsetFourierCoeff S g₁ (m - k)).eval K *
        (subsetFourierCoeff S g₂ k).eval (J \ K)) := fun K hK ↦
    (h₁ K ((mem_powerset.mp hK).trans hJ)).mul (h₂ (J \ K) (sdiff_subset.trans hJ))
  have hsum := ScalarAbsFourier.finset_sum J.powerset hK
  have heq : (subsetFourierCoeff S (fun t ↦ g₁ t * g₂ t) n).eval J =
      ∑ K ∈ J.powerset, ∑' k : ℤ, (subsetFourierCoeff S g₁ (n - k)).eval K *
        (subsetFourierCoeff S g₂ k).eval (J \ K) := by
    rw [eval_subsetFourierCoeff _ _ hJ]
    simpa only [SubsetAlgebra.eval_mul] using hsum.integral_eq n
  rw [heq]
  have hs : ∀ K ∈ J.powerset, Summable fun k : ℤ ↦
      (subsetFourierCoeff S g₁ (n - k)).eval K * (subsetFourierCoeff S g₂ k).eval (J \ K) := by
    intro K hK
    have hs1 := (h₁ K ((mem_powerset.mp hK).trans hJ)).1.norm
    have hs2 := (h₂ (J \ K) (sdiff_subset.trans hJ)).1.norm
    have h1' : Summable fun k : ℤ ↦ ‖(subsetFourierCoeff S g₁ (n - k)).eval K‖ :=
      hs1.comp_injective (fun a b h ↦ by omega)
    have hbdd : ∀ k : ℤ, ‖(subsetFourierCoeff S g₁ (n - k)).eval K *
        (subsetFourierCoeff S g₂ k).eval (J \ K)‖ ≤
        (∑' m : ℤ, ‖(subsetFourierCoeff S g₁ (n - m)).eval K‖) *
          ‖(subsetFourierCoeff S g₂ k).eval (J \ K)‖ := fun k ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h1'.le_tsum k fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
    exact Summable.of_norm_bounded (hs2.mul_left _) hbdd
  rw [← Summable.tsum_finsetSum hs]
  congr 1; ext k
  exact (SubsetAlgebra.eval_mul _ _ J).symm

private theorem SubsetAbsFourier.finset_prod {α ι : Type*} {S : Finset α}
    (s : Finset ι) {g : ι → ℝ → SubsetAlgebra S}
    (h : ∀ i ∈ s, SubsetAbsFourier S (g i)) :
    SubsetAbsFourier S (fun t ↦ ∏ i ∈ s, g i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SubsetAbsFourier.one S
  | insert i s hi ih =>
    have h1 := h i (mem_insert_self i s)
    have h2 := ih fun j hj ↦ h j (mem_insert_of_mem hj)
    simpa only [prod_insert hi] using h1.mul h2

private theorem subsetAbsFourier_cueSymMinus {A B : Finset ℂ} (hA : ∀ α ∈ A, 0 < α.re) :
    SubsetAbsFourier (A.image Sum.inl ∪ B.image Sum.inr) (cueSymMinus A B) := by
  refine SubsetAbsFourier.finset_prod A fun α hα ↦ ?_
  exact SubsetAbsFourier.one_add_smul_single _
    (mem_union_left _ (mem_image_of_mem _ hα))
    (scalarAbsFourier_cueShiftFun_inl (hA α hα))

private theorem subsetAbsFourier_cueSymMinusInv {A B : Finset ℂ} (hA : ∀ α ∈ A, 0 < α.re) :
    SubsetAbsFourier (A.image Sum.inl ∪ B.image Sum.inr) (cueSymMinusInv A B) := by
  refine SubsetAbsFourier.finset_prod A fun α hα ↦ ?_
  have hneg : ScalarAbsFourier (fun t ↦ -cueShiftFun (Sum.inl α) t)
      (fun k ↦ -cueShiftFourierCoeff (Sum.inl α) k) := by
    simpa only [neg_one_mul] using (scalarAbsFourier_cueShiftFun_inl (hA α hα)).smul (-1)
  have h1 := SubsetAbsFourier.one_add_smul_single
    (A.image Sum.inl ∪ B.image Sum.inr) (mem_union_left _ (mem_image_of_mem _ hα)) hneg
  simpa only [neg_smul, ← sub_eq_add_neg] using h1

private theorem subsetAbsFourier_cueSymPlus {A B : Finset ℂ} (hB : ∀ β ∈ B, 0 < β.re) :
    SubsetAbsFourier (A.image Sum.inl ∪ B.image Sum.inr) (cueSymPlus A B) := by
  refine SubsetAbsFourier.finset_prod B fun β hβ ↦ ?_
  exact SubsetAbsFourier.one_add_smul_single _
    (mem_union_right _ (mem_image_of_mem _ hβ))
    (scalarAbsFourier_cueShiftFun_inr (hB β hβ))

private theorem subsetAbsFourier_cueSymPlusInv {A B : Finset ℂ} (hB : ∀ β ∈ B, 0 < β.re) :
    SubsetAbsFourier (A.image Sum.inl ∪ B.image Sum.inr) (cueSymPlusInv A B) := by
  refine SubsetAbsFourier.finset_prod B fun β hβ ↦ ?_
  have hneg : ScalarAbsFourier (fun t ↦ -cueShiftFun (Sum.inr β) t)
      (fun k ↦ -cueShiftFourierCoeff (Sum.inr β) k) := by
    simpa only [neg_one_mul] using (scalarAbsFourier_cueShiftFun_inr (hB β hβ)).smul (-1)
  have h1 := SubsetAbsFourier.one_add_smul_single
    (A.image Sum.inl ∪ B.image Sum.inr) (mem_union_right _ (mem_image_of_mem _ hβ)) hneg
  simpa only [neg_smul, ← sub_eq_add_neg] using h1

private theorem subsetAbsFourier_cueSym {A B : Finset ℂ}
    (hA : ∀ α ∈ A, 0 < α.re) (hB : ∀ β ∈ B, 0 < β.re) :
    SubsetAbsFourier (A.image Sum.inl ∪ B.image Sum.inr) (cueSym A B) :=
  (subsetAbsFourier_cueSymMinus hA).mul (subsetAbsFourier_cueSymPlus hB)

private theorem subsetAbsFourier_cueSymB {A B : Finset ℂ}
    (hA : ∀ α ∈ A, 0 < α.re) (hB : ∀ β ∈ B, 0 < β.re) :
    SubsetAbsFourier (A.image Sum.inl ∪ B.image Sum.inr) (cueSymB A B) :=
  (subsetAbsFourier_cueSymMinus hA).mul (subsetAbsFourier_cueSymPlusInv hB)

private theorem subsetAbsFourier_cueSymBInv {A B : Finset ℂ}
    (hA : ∀ α ∈ A, 0 < α.re) (hB : ∀ β ∈ B, 0 < β.re) :
    SubsetAbsFourier (A.image Sum.inl ∪ B.image Sum.inr) (cueSymBInv A B) :=
  (subsetAbsFourier_cueSymMinusInv hA).mul (subsetAbsFourier_cueSymPlus hB)

/-- Componentwise $\ell^1$-summability of the Fourier coefficients of `cueSymMinus`. -/
theorem summable_norm_eval_subsetFourierCoeff_cueSymMinus {A B : Finset ℂ}
    (hA : ∀ α ∈ A, 0 < α.re) {J : Finset (ℂ ⊕ ℂ)} (hJ : J ⊆ A.image Sum.inl ∪ B.image Sum.inr) :
    Summable fun n : ℤ ↦ ‖(subsetFourierCoeff _ (cueSymMinus A B) n).eval J‖ :=
  (subsetAbsFourier_cueSymMinus hA J hJ).1.norm

/-- Componentwise $\ell^1$-summability of the Fourier coefficients of `cueSymMinusInv`. -/
theorem summable_norm_eval_subsetFourierCoeff_cueSymMinusInv {A B : Finset ℂ}
    (hA : ∀ α ∈ A, 0 < α.re) {J : Finset (ℂ ⊕ ℂ)} (hJ : J ⊆ A.image Sum.inl ∪ B.image Sum.inr) :
    Summable fun n : ℤ ↦ ‖(subsetFourierCoeff _ (cueSymMinusInv A B) n).eval J‖ :=
  (subsetAbsFourier_cueSymMinusInv hA J hJ).1.norm

/-- Componentwise $\ell^1$-summability of the Fourier coefficients of `cueSymPlus`. -/
theorem summable_norm_eval_subsetFourierCoeff_cueSymPlus {A B : Finset ℂ}
    (hB : ∀ β ∈ B, 0 < β.re) {J : Finset (ℂ ⊕ ℂ)} (hJ : J ⊆ A.image Sum.inl ∪ B.image Sum.inr) :
    Summable fun n : ℤ ↦ ‖(subsetFourierCoeff _ (cueSymPlus A B) n).eval J‖ :=
  (subsetAbsFourier_cueSymPlus hB J hJ).1.norm

/-- Componentwise $\ell^1$-summability of the Fourier coefficients of `cueSymPlusInv`. -/
theorem summable_norm_eval_subsetFourierCoeff_cueSymPlusInv {A B : Finset ℂ}
    (hB : ∀ β ∈ B, 0 < β.re) {J : Finset (ℂ ⊕ ℂ)} (hJ : J ⊆ A.image Sum.inl ∪ B.image Sum.inr) :
    Summable fun n : ℤ ↦ ‖(subsetFourierCoeff _ (cueSymPlusInv A B) n).eval J‖ :=
  (subsetAbsFourier_cueSymPlusInv hB J hJ).1.norm

/-- Componentwise $\ell^1$-summability of the Fourier coefficients of `cueSym`. -/
theorem summable_norm_eval_subsetFourierCoeff_cueSym {A B : Finset ℂ}
    (hA : ∀ α ∈ A, 0 < α.re) (hB : ∀ β ∈ B, 0 < β.re)
    {J : Finset (ℂ ⊕ ℂ)} (hJ : J ⊆ A.image Sum.inl ∪ B.image Sum.inr) :
    Summable fun n : ℤ ↦ ‖(subsetFourierCoeff _ (cueSym A B) n).eval J‖ :=
  (subsetAbsFourier_cueSym hA hB J hJ).1.norm

/-- Componentwise $\ell^1$-summability of the Fourier coefficients of `cueSymB`. -/
theorem summable_norm_eval_subsetFourierCoeff_cueSymB {A B : Finset ℂ}
    (hA : ∀ α ∈ A, 0 < α.re) (hB : ∀ β ∈ B, 0 < β.re)
    {J : Finset (ℂ ⊕ ℂ)} (hJ : J ⊆ A.image Sum.inl ∪ B.image Sum.inr) :
    Summable fun n : ℤ ↦ ‖(subsetFourierCoeff _ (cueSymB A B) n).eval J‖ :=
  (subsetAbsFourier_cueSymB hA hB J hJ).1.norm

/-- Componentwise $\ell^1$-summability of the Fourier coefficients of `cueSymBInv`. -/
theorem summable_norm_eval_subsetFourierCoeff_cueSymBInv {A B : Finset ℂ}
    (hA : ∀ α ∈ A, 0 < α.re) (hB : ∀ β ∈ B, 0 < β.re)
    {J : Finset (ℂ ⊕ ℂ)} (hJ : J ⊆ A.image Sum.inl ∪ B.image Sum.inr) :
    Summable fun n : ℤ ↦ ‖(subsetFourierCoeff _ (cueSymBInv A B) n).eval J‖ :=
  (subsetAbsFourier_cueSymBInv hA hB J hJ).1.norm

private theorem subsetFourierCoeff_one {α : Type*} (S : Finset α) (n : ℤ) :
    subsetFourierCoeff S (fun _ ↦ (1 : SubsetAlgebra S)) n = if n = 0 then 1 else 0 := by
  classical
  refine SubsetAlgebra.ext_eval fun J hJ ↦ ?_
  rw [eval_subsetFourierCoeff _ _ hJ]
  by_cases hJ0 : J = ∅
  · subst hJ0
    simp only [SubsetAlgebra.eval_one_empty, one_mul]
    have hexp : (fun t : ℝ ↦ Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ))) =
        fun t : ℝ ↦ Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * (t : ℂ)) :=
      funext fun t ↦ by congr 1; push_cast; ring
    rw [hexp, integral_exp_I_mul_zeroTwoPi]
    by_cases hn : n = 0 <;> simp [hn]
  · simp only [SubsetAlgebra.eval_one_of_ne_empty hJ0, zero_mul, integral_zero]
    split_ifs
    · exact (SubsetAlgebra.eval_one_of_ne_empty hJ0).symm
    · exact (SubsetAlgebra.eval_zero J).symm

/-- Convolution identity $\widehat{\varphi_+^{-1}} * \widehat{\varphi_+} = \delta_0$. -/
theorem tsum_subsetFourierCoeff_cueSymPlusInv_mul_cueSymPlus {A B : Finset ℂ}
    (hB : ∀ β ∈ B, 0 < β.re) {J : Finset (ℂ ⊕ ℂ)} (hJ : J ⊆ A.image Sum.inl ∪ B.image Sum.inr)
    (n : ℤ) :
    ∑' k : ℤ, (subsetFourierCoeff _ (cueSymPlusInv A B) (n - k) *
        subsetFourierCoeff _ (cueSymPlus A B) k).eval J =
      (if n = 0 then (1 : SubsetAlgebra (A.image Sum.inl ∪ B.image Sum.inr)) else 0).eval J := by
  rw [← (subsetAbsFourier_cueSymPlusInv hB).mul_coeff_eq (subsetAbsFourier_cueSymPlus hB) hJ n]
  have hpt : (fun t ↦ cueSymPlusInv A B t * cueSymPlus A B t) = fun _ ↦ 1 :=
    funext (cueSymPlusInv_mul_cueSymPlus A B)
  rw [hpt, subsetFourierCoeff_one]

/-- Convolution identity $\widehat{\varphi} * \widehat{\varphi_+^{-1}} = \widehat{\varphi_-}$. -/
theorem tsum_subsetFourierCoeff_cueSym_mul_cueSymPlusInv {A B : Finset ℂ}
    (hA : ∀ α ∈ A, 0 < α.re) (hB : ∀ β ∈ B, 0 < β.re)
    {J : Finset (ℂ ⊕ ℂ)} (hJ : J ⊆ A.image Sum.inl ∪ B.image Sum.inr) (n : ℤ) :
    ∑' k : ℤ, (subsetFourierCoeff _ (cueSym A B) (n - k) *
        subsetFourierCoeff _ (cueSymPlusInv A B) k).eval J =
      (subsetFourierCoeff _ (cueSymMinus A B) n).eval J := by
  rw [← (subsetAbsFourier_cueSym hA hB).mul_coeff_eq (subsetAbsFourier_cueSymPlusInv hB) hJ n]
  have hpt : (fun t ↦ cueSym A B t * cueSymPlusInv A B t) = cueSymMinus A B :=
    funext (cueSym_mul_cueSymPlusInv A B)
  rw [hpt]

/-- Convolution identity
$\widehat{\varphi_-^{-1}} * \widehat{\psi_b} = \widehat{\varphi_+^{-1}}$. -/
theorem tsum_subsetFourierCoeff_cueSymMinusInv_mul_cueSymB {A B : Finset ℂ}
    (hA : ∀ α ∈ A, 0 < α.re) (hB : ∀ β ∈ B, 0 < β.re)
    {J : Finset (ℂ ⊕ ℂ)} (hJ : J ⊆ A.image Sum.inl ∪ B.image Sum.inr) (n : ℤ) :
    ∑' k : ℤ, (subsetFourierCoeff _ (cueSymMinusInv A B) (n - k) *
        subsetFourierCoeff _ (cueSymB A B) k).eval J =
      (subsetFourierCoeff _ (cueSymPlusInv A B) n).eval J := by
  rw [← (subsetAbsFourier_cueSymMinusInv hA).mul_coeff_eq (subsetAbsFourier_cueSymB hA hB) hJ n]
  have hpt : (fun t ↦ cueSymMinusInv A B t * cueSymB A B t) = cueSymPlusInv A B :=
    funext (cueSymMinusInv_mul_cueSymB A B)
  rw [hpt]

/-- Convolution identity $\widehat{\varphi_-} * \widehat{\psi_b^{-1}} = \widehat{\varphi_+}$. -/
theorem tsum_subsetFourierCoeff_cueSymMinus_mul_cueSymBInv {A B : Finset ℂ}
    (hA : ∀ α ∈ A, 0 < α.re) (hB : ∀ β ∈ B, 0 < β.re)
    {J : Finset (ℂ ⊕ ℂ)} (hJ : J ⊆ A.image Sum.inl ∪ B.image Sum.inr) (n : ℤ) :
    ∑' k : ℤ, (subsetFourierCoeff _ (cueSymMinus A B) (n - k) *
        subsetFourierCoeff _ (cueSymBInv A B) k).eval J =
      (subsetFourierCoeff _ (cueSymPlus A B) n).eval J := by
  rw [← (subsetAbsFourier_cueSymMinus hA).mul_coeff_eq (subsetAbsFourier_cueSymBInv hA hB) hJ n]
  have hpt : (fun t ↦ cueSymMinus A B t * cueSymBInv A B t) = cueSymPlus A B :=
    funext (cueSymMinus_mul_cueSymBInv A B)
  rw [hpt]

/-- Convolution identity $\widehat{\psi_b} * \widehat{\psi_b^{-1}} = \delta_0$. -/
theorem tsum_subsetFourierCoeff_cueSymB_mul_cueSymBInv {A B : Finset ℂ}
    (hA : ∀ α ∈ A, 0 < α.re) (hB : ∀ β ∈ B, 0 < β.re)
    {J : Finset (ℂ ⊕ ℂ)} (hJ : J ⊆ A.image Sum.inl ∪ B.image Sum.inr) (n : ℤ) :
    ∑' k : ℤ, (subsetFourierCoeff _ (cueSymB A B) (n - k) *
        subsetFourierCoeff _ (cueSymBInv A B) k).eval J =
      (if n = 0 then (1 : SubsetAlgebra (A.image Sum.inl ∪ B.image Sum.inr)) else 0).eval J := by
  rw [← (subsetAbsFourier_cueSymB hA hB).mul_coeff_eq (subsetAbsFourier_cueSymBInv hA hB) hJ n]
  have hpt : (fun t ↦ cueSymB A B t * cueSymBInv A B t) = fun _ ↦ 1 :=
    funext (cueSymB_mul_cueSymBInv A B)
  rw [hpt, subsetFourierCoeff_one]

/-- Decomposition of a subset `J ⊆ A.image Sum.inl ∪ B.image Sum.inr` into its left and right
summand projections. -/
theorem subset_support_decomp {A B : Finset ℂ} {J : Finset (ℂ ⊕ ℂ)}
    (hJ : J ⊆ A.image Sum.inl ∪ B.image Sum.inr) :
    J = (A.filter fun α ↦ Sum.inl α ∈ J).image Sum.inl ∪
        (B.filter fun β ↦ Sum.inr β ∈ J).image Sum.inr := by
  ext x
  simp only [mem_union, mem_image, mem_filter]
  constructor
  · intro hx
    rcases mem_union.mp (hJ hx) with h | h
    · rcases mem_image.mp h with ⟨α, hα, rfl⟩
      exact Or.inl ⟨α, ⟨hα, hx⟩, rfl⟩
    · rcases mem_image.mp h with ⟨β, hβ, rfl⟩
      exact Or.inr ⟨β, ⟨hβ, hx⟩, rfl⟩
  · rintro (⟨α, ⟨_, h⟩, rfl⟩ | ⟨β, ⟨_, h⟩, rfl⟩) <;> exact h

/-- Evaluating a product of left-indexed and right-indexed linear factors in `SubsetAlgebra`
at a subset `J ⊆ A.image Sum.inl ∪ B.image Sum.inr`. -/
theorem eval_prod_inl_mul_prod_inr {A B : Finset ℂ}
    (fA fB : ℂ → ℂ) {J : Finset (ℂ ⊕ ℂ)} (hJ : J ⊆ A.image Sum.inl ∪ B.image Sum.inr) :
    ((∏ α ∈ A, (1 + fA α • SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inl α))) *
      (∏ β ∈ B, (1 + fB β • SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr)
        (Sum.inr β)))).eval J =
      (∏ α ∈ A.filter (fun α ↦ Sum.inl α ∈ J), fA α) *
        (∏ β ∈ B.filter (fun β ↦ Sum.inr β ∈ J), fB β) := by
  let S := A.image Sum.inl ∪ B.image Sum.inr
  let h : ℂ ⊕ ℂ → ℂ := Sum.elim fA fB
  have hdisj : Disjoint (A.image Sum.inl) (B.image Sum.inr) :=
    disjoint_left.mpr fun x hx hy ↦ by
      rcases mem_image.mp hx with ⟨_, _, rfl⟩
      rcases mem_image.mp hy with ⟨_, _, h2⟩
      exact Sum.inl_ne_inr h2.symm
  have hprod : (∏ α ∈ A, (1 + fA α • SubsetAlgebra.single S (Sum.inl α))) *
      (∏ β ∈ B, (1 + fB β • SubsetAlgebra.single S (Sum.inr β))) =
      ∏ x ∈ S, (1 + h x • SubsetAlgebra.single S x) := by
    rw [Finset.prod_union hdisj, Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
      Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
    rfl
  rw [hprod, SubsetAlgebra.eval_prod_one_add_smul_single_of_subset Subset.rfl h hJ]
  have hJdec := subset_support_decomp hJ
  have hdisjJ : Disjoint ((A.filter fun α ↦ Sum.inl α ∈ J).image Sum.inl)
      ((B.filter fun β ↦ Sum.inr β ∈ J).image Sum.inr) :=
    disjoint_left.mpr fun x hx hy ↦ by
      rcases mem_image.mp hx with ⟨_, _, rfl⟩
      rcases mem_image.mp hy with ⟨_, _, h2⟩
      exact Sum.inl_ne_inr h2.symm
  conv_lhs => rw [hJdec]
  rw [Finset.prod_union hdisjJ, Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
    Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
  rfl

/-- Evaluating a product of a singleton generator `SubsetAlgebra.single S x` with an element
`a : SubsetAlgebra S` at a subset `J`. -/
theorem eval_single_mul {α : Type*} [DecidableEq α] {S : Finset α}
    {x : α} (hx : x ∈ S) (a : SubsetAlgebra S) (J : Finset α) :
    (SubsetAlgebra.single S x * a).eval J = if x ∈ J then a.eval (J.erase x) else 0 := by
  rw [SubsetAlgebra.eval_mul]
  have hterm : ∀ K ∈ J.powerset, (SubsetAlgebra.single S x).eval K * a.eval (J \ K) =
      if K = {x} then a.eval (J.erase x) else 0 := fun K _ ↦ by
    rw [SubsetAlgebra.eval_single_of_mem hx]
    split_ifs with hK
    · subst hK; simp [Finset.sdiff_singleton_eq_erase]
    · simp
  rw [sum_congr rfl hterm, sum_ite_eq']
  simp [Finset.singleton_subset_iff]

private theorem subsetFourierCoeff_prod_support {α : Type*}
    {S : Finset α} (P : ℤ → Prop) (hP_split : ∀ n k, P n → P k ∨ P (n - k))
    (hP_zero : ∀ k : ℤ, k ≠ 0 → P k ∨ P (0 - k))
    {g : ℝ → SubsetAlgebra S} (hg : SubsetAbsFourier S g)
    (hsupp : ∀ n : ℤ, P n → subsetFourierCoeff S g n = 0)
    (h0 : subsetFourierCoeff S g 0 = 1)
    {g' : ℝ → SubsetAlgebra S} (hg' : SubsetAbsFourier S g')
    (hsupp' : ∀ n : ℤ, P n → subsetFourierCoeff S g' n = 0)
    (h0' : subsetFourierCoeff S g' 0 = 1) :
    (∀ n : ℤ, P n → subsetFourierCoeff S (fun t ↦ g t * g' t) n = 0) ∧
      subsetFourierCoeff S (fun t ↦ g t * g' t) 0 = 1 := by
  constructor
  · intro n hn
    refine SubsetAlgebra.ext_eval fun J hJ ↦ ?_
    rw [hg.mul_coeff_eq hg' hJ n, SubsetAlgebra.eval_zero]
    have hzero : ∀ k : ℤ, (subsetFourierCoeff S g (n - k) *
        subsetFourierCoeff S g' k).eval J = 0 := fun k ↦ by
      rcases hP_split n k hn with hk | hnk
      · rw [hsupp' k hk, mul_zero, SubsetAlgebra.eval_zero]
      · rw [hsupp (n - k) hnk, zero_mul, SubsetAlgebra.eval_zero]
    simp [hzero]
  · refine SubsetAlgebra.ext_eval fun J hJ ↦ ?_
    rw [hg.mul_coeff_eq hg' hJ 0, tsum_eq_single (0 : ℤ)]
    · rw [sub_zero, h0, h0', mul_one]
    · intro k hk
      rcases hP_zero k hk with hkP | hnkP
      · rw [hsupp' k hkP, mul_zero, SubsetAlgebra.eval_zero]
      · rw [hsupp (0 - k) hnkP, zero_mul, SubsetAlgebra.eval_zero]

private theorem subsetFourierCoeff_one_add_support {α : Type*} {S : Finset α}
    {x : α} (hx : x ∈ S) {f : ℝ → ℂ} {c : ℤ → ℂ} (hf : ScalarAbsFourier f c)
    (P : ℤ → Prop) (hP0 : ∀ n, P n → n ≠ 0) (hPc : ∀ n, P n → c n = 0) (hc0 : c 0 = 0) :
    (∀ n : ℤ, P n → subsetFourierCoeff S (fun t ↦ 1 + f t • SubsetAlgebra.single S x) n = 0) ∧
    subsetFourierCoeff S (fun t ↦ 1 + f t • SubsetAlgebra.single S x) 0 = 1 := by
  classical
  have hev : ∀ (n : ℤ) {J : Finset α}, J ⊆ S →
      (subsetFourierCoeff S (fun t ↦ 1 + f t • SubsetAlgebra.single S x) n).eval J =
      (if J = ∅ then (if n = 0 then 1 else 0) else if J = {x} then c n else 0) := by
    intro n J hJ
    rw [eval_subsetFourierCoeff _ _ hJ]
    by_cases hJ0 : J = ∅
    · subst hJ0
      simp only [SubsetAlgebra.eval_add, SubsetAlgebra.eval_one_empty, SubsetAlgebra.eval_smul,
        SubsetAlgebra.eval_single_empty, mul_zero, add_zero, one_mul, ↓reduceIte]
      simpa using (ScalarAbsFourier.const 1).integral_eq n
    · by_cases hJx : J = {x}
      · subst hJx
        simp only [SubsetAlgebra.eval_add, SubsetAlgebra.eval_one_of_ne_empty hJ0, zero_add,
          SubsetAlgebra.eval_smul, SubsetAlgebra.eval_single_self hx, mul_one,
          ite_eq_right_iff.mpr fun h ↦ (hJ0 h).elim, ↓reduceIte]
        exact hf.integral_eq n
      · have hzero : ∀ t, (1 + f t • SubsetAlgebra.single S x).eval J = 0 := fun t ↦ by
          rw [SubsetAlgebra.eval_add, SubsetAlgebra.eval_one_of_ne_empty hJ0,
            SubsetAlgebra.eval_smul, SubsetAlgebra.eval_single_of_mem hx,
            ite_eq_right_iff.mpr fun h ↦ (hJx h).elim, mul_zero, add_zero]
        simp only [hzero, zero_mul, integral_zero,
          ite_eq_right_iff.mpr fun h ↦ (hJ0 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hJx h).elim]
  constructor
  · intro n hn
    refine SubsetAlgebra.ext_eval fun J hJ ↦ ?_
    rw [hev n hJ, SubsetAlgebra.eval_zero]
    by_cases hJ0 : J = ∅
    · simp [hJ0, hP0 n hn]
    · by_cases hJx : J = {x}
      · simp [hJx, hPc n hn]
      · simp [hJ0, hJx]
  · refine SubsetAlgebra.ext_eval fun J hJ ↦ ?_
    rw [hev 0 hJ, SubsetAlgebra.eval_one]
    by_cases hJ0 : J = ∅
    · simp [hJ0]
    · by_cases hJx : J = {x}
      · simp [hJx, hc0]
      · simp [hJ0, hJx]

private theorem subsetFourierCoeff_finset_prod_support {α ι : Type*} {S : Finset α}
    (P : ℤ → Prop) (hP0 : ∀ n, P n → n ≠ 0) (hP_split : ∀ n k, P n → P k ∨ P (n - k))
    (hP_zero : ∀ k : ℤ, k ≠ 0 → P k ∨ P (0 - k))
    (T : Finset ι) {ιx : ι → α} {f : ι → ℝ → ℂ} {c : ι → ℤ → ℂ}
    (hmem : ∀ i ∈ T, ιx i ∈ S)
    (hf : ∀ i ∈ T, ScalarAbsFourier (f i) (c i))
    (hPc : ∀ i ∈ T, ∀ n, P n → c i n = 0)
    (hc0 : ∀ i ∈ T, c i 0 = 0) :
    (∀ n : ℤ, P n → subsetFourierCoeff S
      (fun t ↦ ∏ i ∈ T, (1 + f i t • SubsetAlgebra.single S (ιx i))) n = 0) ∧
    subsetFourierCoeff S
      (fun t ↦ ∏ i ∈ T, (1 + f i t • SubsetAlgebra.single S (ιx i))) 0 = 1 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact ⟨fun n hn ↦ by
        rw [subsetFourierCoeff_one, ite_eq_right_iff.mpr (fun h ↦ (hP0 n hn h).elim)],
      by rw [subsetFourierCoeff_one, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]⟩
  | insert i T' hi ih =>
    have hiT : i ∈ insert i T' := mem_insert_self i T'
    have hT' : ∀ j ∈ T', j ∈ insert i T' := fun j hj ↦ mem_insert_of_mem hj
    have h1 := subsetFourierCoeff_one_add_support (hmem i hiT) (hf i hiT) P hP0
      (hPc i hiT) (hc0 i hiT)
    have h2 := ih (fun j hj ↦ hmem j (hT' j hj)) (fun j hj ↦ hf j (hT' j hj))
      (fun j hj ↦ hPc j (hT' j hj)) (fun j hj ↦ hc0 j (hT' j hj))
    have hf1 : SubsetAbsFourier S (fun t ↦ 1 + f i t • SubsetAlgebra.single S (ιx i)) :=
      SubsetAbsFourier.one_add_smul_single S (hmem i hiT) (hf i hiT)
    have hf2 : SubsetAbsFourier S
        (fun t ↦ ∏ j ∈ T', (1 + f j t • SubsetAlgebra.single S (ιx j))) :=
      SubsetAbsFourier.finset_prod T' fun j hj ↦
        SubsetAbsFourier.one_add_smul_single S (hmem j (hT' j hj)) (hf j (hT' j hj))
    simpa only [prod_insert hi] using
      subsetFourierCoeff_prod_support P hP_split hP_zero hf1 h1.1 h1.2 hf2 h2.1 h2.2

private theorem subsetFourierCoeff_prod_inl_support {A B : Finset ℂ} (s : ℂ)
    (hA : ∀ α ∈ A, 0 < α.re) :
    (∀ n : ℤ, 0 < n → subsetFourierCoeff (A.image Sum.inl ∪ B.image Sum.inr)
      (fun t ↦ ∏ α ∈ A, (1 + (s * cueShiftFun (Sum.inl α) t) •
        SubsetAlgebra.single _ (Sum.inl α))) n = 0) ∧
    subsetFourierCoeff (A.image Sum.inl ∪ B.image Sum.inr)
      (fun t ↦ ∏ α ∈ A, (1 + (s * cueShiftFun (Sum.inl α) t) •
        SubsetAlgebra.single _ (Sum.inl α))) 0 = 1 :=
  subsetFourierCoeff_finset_prod_support (fun n : ℤ ↦ 0 < n) (fun _ hn ↦ by omega)
    (fun _ _ _ ↦ by omega) (fun _ _ ↦ by omega) A
    (fun _ hα ↦ mem_union_left _ (mem_image_of_mem _ hα))
    (fun α hα ↦ (scalarAbsFourier_cueShiftFun_inl (hA α hα)).smul s)
    (fun _ _ _ hn ↦ by simp [cueShiftFourierCoeff_inl, not_lt.mpr hn.le])
    (fun _ _ ↦ by simp)

private theorem subsetFourierCoeff_prod_inr_support {A B : Finset ℂ} (s : ℂ)
    (hB : ∀ β ∈ B, 0 < β.re) :
    (∀ n : ℤ, n < 0 → subsetFourierCoeff (A.image Sum.inl ∪ B.image Sum.inr)
      (fun t ↦ ∏ β ∈ B, (1 + (s * cueShiftFun (Sum.inr β) t) •
        SubsetAlgebra.single _ (Sum.inr β))) n = 0) ∧
    subsetFourierCoeff (A.image Sum.inl ∪ B.image Sum.inr)
      (fun t ↦ ∏ β ∈ B, (1 + (s * cueShiftFun (Sum.inr β) t) •
        SubsetAlgebra.single _ (Sum.inr β))) 0 = 1 :=
  subsetFourierCoeff_finset_prod_support (fun n : ℤ ↦ n < 0) (fun _ hn ↦ by omega)
    (fun _ _ _ ↦ by omega) (fun _ _ ↦ by omega) B
    (fun _ hβ ↦ mem_union_right _ (mem_image_of_mem _ hβ))
    (fun β hβ ↦ (scalarAbsFourier_cueShiftFun_inr (hB β hβ)).smul s)
    (fun _ _ _ hn ↦ by simp [cueShiftFourierCoeff_inr, not_lt.mpr hn.le])
    (fun _ _ ↦ by simp)

/-- Positive Fourier modes of `cueSymMinus` vanish. -/
theorem subsetFourierCoeff_cueSymMinus_eq_zero_of_pos {A B : Finset ℂ}
    (hA : ∀ α ∈ A, 0 < α.re) {n : ℤ} (hn : 0 < n) :
    subsetFourierCoeff _ (cueSymMinus A B) n = 0 := by
  have h := (subsetFourierCoeff_prod_inl_support (B := B) 1 hA).1 n hn
  have heq : cueSymMinus A B = fun t ↦ ∏ α ∈ A,
      (1 + (1 * cueShiftFun (Sum.inl α) t) • SubsetAlgebra.single _ (Sum.inl α)) :=
    funext fun t ↦ by simp only [cueSymMinus_def, one_mul]
  rwa [heq]

/-- Positive Fourier modes of `cueSymMinusInv` vanish. -/
theorem subsetFourierCoeff_cueSymMinusInv_eq_zero_of_pos {A B : Finset ℂ}
    (hA : ∀ α ∈ A, 0 < α.re) {n : ℤ} (hn : 0 < n) :
    subsetFourierCoeff _ (cueSymMinusInv A B) n = 0 := by
  have h := (subsetFourierCoeff_prod_inl_support (B := B) (-1) hA).1 n hn
  have heq : cueSymMinusInv A B = fun t ↦ ∏ α ∈ A,
      (1 + (-1 * cueShiftFun (Sum.inl α) t) • SubsetAlgebra.single _ (Sum.inl α)) :=
    funext fun t ↦ by simp only [cueSymMinusInv_def, neg_one_mul, neg_smul, ← sub_eq_add_neg]
  rwa [heq]

/-- Negative Fourier modes of `cueSymPlus` vanish. -/
theorem subsetFourierCoeff_cueSymPlus_eq_zero_of_neg {A B : Finset ℂ}
    (hB : ∀ β ∈ B, 0 < β.re) {n : ℤ} (hn : n < 0) :
    subsetFourierCoeff _ (cueSymPlus A B) n = 0 := by
  have h := (subsetFourierCoeff_prod_inr_support (A := A) 1 hB).1 n hn
  have heq : cueSymPlus A B = fun t ↦ ∏ β ∈ B,
      (1 + (1 * cueShiftFun (Sum.inr β) t) • SubsetAlgebra.single _ (Sum.inr β)) :=
    funext fun t ↦ by simp only [cueSymPlus_def, one_mul]
  rwa [heq]

/-- Negative Fourier modes of `cueSymPlusInv` vanish. -/
theorem subsetFourierCoeff_cueSymPlusInv_eq_zero_of_neg {A B : Finset ℂ}
    (hB : ∀ β ∈ B, 0 < β.re) {n : ℤ} (hn : n < 0) :
    subsetFourierCoeff _ (cueSymPlusInv A B) n = 0 := by
  have h := (subsetFourierCoeff_prod_inr_support (A := A) (-1) hB).1 n hn
  have heq : cueSymPlusInv A B = fun t ↦ ∏ β ∈ B,
      (1 + (-1 * cueShiftFun (Sum.inr β) t) • SubsetAlgebra.single _ (Sum.inr β)) :=
    funext fun t ↦ by simp only [cueSymPlusInv_def, neg_one_mul, neg_smul, ← sub_eq_add_neg]
  rwa [heq]

/-- Zeroth Fourier mode of `cueSymMinus` equals `1`. -/
theorem subsetFourierCoeff_cueSymMinus_zero {A B : Finset ℂ} (hA : ∀ α ∈ A, 0 < α.re) :
    subsetFourierCoeff _ (cueSymMinus A B) 0 = 1 := by
  have h := (subsetFourierCoeff_prod_inl_support (B := B) 1 hA).2
  have heq : cueSymMinus A B = fun t ↦ ∏ α ∈ A,
      (1 + (1 * cueShiftFun (Sum.inl α) t) • SubsetAlgebra.single _ (Sum.inl α)) :=
    funext fun t ↦ by simp only [cueSymMinus_def, one_mul]
  rwa [heq]

/-- Zeroth Fourier mode of `cueSymMinusInv` equals `1`. -/
theorem subsetFourierCoeff_cueSymMinusInv_zero {A B : Finset ℂ} (hA : ∀ α ∈ A, 0 < α.re) :
    subsetFourierCoeff _ (cueSymMinusInv A B) 0 = 1 := by
  have h := (subsetFourierCoeff_prod_inl_support (B := B) (-1) hA).2
  have heq : cueSymMinusInv A B = fun t ↦ ∏ α ∈ A,
      (1 + (-1 * cueShiftFun (Sum.inl α) t) • SubsetAlgebra.single _ (Sum.inl α)) :=
    funext fun t ↦ by simp only [cueSymMinusInv_def, neg_one_mul, neg_smul, ← sub_eq_add_neg]
  rwa [heq]

/-- Zeroth Fourier mode of `cueSymPlus` equals `1`. -/
theorem subsetFourierCoeff_cueSymPlus_zero {A B : Finset ℂ} (hB : ∀ β ∈ B, 0 < β.re) :
    subsetFourierCoeff _ (cueSymPlus A B) 0 = 1 := by
  have h := (subsetFourierCoeff_prod_inr_support (A := A) 1 hB).2
  have heq : cueSymPlus A B = fun t ↦ ∏ β ∈ B,
      (1 + (1 * cueShiftFun (Sum.inr β) t) • SubsetAlgebra.single _ (Sum.inr β)) :=
    funext fun t ↦ by simp only [cueSymPlus_def, one_mul]
  rwa [heq]

/-- Zeroth Fourier mode of `cueSymPlusInv` equals `1`. -/
theorem subsetFourierCoeff_cueSymPlusInv_zero {A B : Finset ℂ} (hB : ∀ β ∈ B, 0 < β.re) :
    subsetFourierCoeff _ (cueSymPlusInv A B) 0 = 1 := by
  have h := (subsetFourierCoeff_prod_inr_support (A := A) (-1) hB).2
  have heq : cueSymPlusInv A B = fun t ↦ ∏ β ∈ B,
      (1 + (-1 * cueShiftFun (Sum.inr β) t) • SubsetAlgebra.single _ (Sum.inr β)) :=
    funext fun t ↦ by simp only [cueSymPlusInv_def, neg_one_mul, neg_smul, ← sub_eq_add_neg]
  rwa [heq]

private theorem eval_empty_subsetFourierCoeff_of_eval_empty_one {α : Type*} {S : Finset α}
    {g : ℝ → SubsetAlgebra S} (hg : ∀ t, (g t).eval ∅ = 1) (n : ℤ) :
    (subsetFourierCoeff S g n).eval ∅ = if n = 0 then 1 else 0 := by
  rw [eval_subsetFourierCoeff _ _ (empty_subset S)]
  simp only [hg, one_mul]
  have hexp : (fun t : ℝ ↦ Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦ Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * (t : ℂ)) :=
    funext fun t ↦ by congr 1; push_cast; ring
  rw [hexp, integral_exp_I_mul_zeroTwoPi]
  by_cases hn : n = 0 <;> simp [hn]

/-- Empty-subset component of the Fourier coefficients of `cueSym`. -/
theorem eval_empty_subsetFourierCoeff_cueSym (A B : Finset ℂ) (n : ℤ) :
    (subsetFourierCoeff _ (cueSym A B) n).eval ∅ = if n = 0 then 1 else 0 :=
  eval_empty_subsetFourierCoeff_of_eval_empty_one (fun t ↦ by
    rw [cueSym_def, ← SubsetAlgebra.evalEmptyHom_apply, map_mul, cueSymMinus_def, cueSymPlus_def,
      map_prod, map_prod]
    simp [SubsetAlgebra.evalEmptyHom_apply]) n

/-- Empty-subset component of the Fourier coefficients of `cueSymMinusInv`. -/
theorem eval_empty_subsetFourierCoeff_cueSymMinusInv (A B : Finset ℂ) (n : ℤ) :
    (subsetFourierCoeff _ (cueSymMinusInv A B) n).eval ∅ = if n = 0 then 1 else 0 :=
  eval_empty_subsetFourierCoeff_of_eval_empty_one (fun t ↦ by
    rw [cueSymMinusInv_def, ← SubsetAlgebra.evalEmptyHom_apply, map_prod]
    simp [SubsetAlgebra.evalEmptyHom_apply]) n

/-- Empty-subset component of the Fourier coefficients of `cueSymPlusInv`. -/
theorem eval_empty_subsetFourierCoeff_cueSymPlusInv (A B : Finset ℂ) (n : ℤ) :
    (subsetFourierCoeff _ (cueSymPlusInv A B) n).eval ∅ = if n = 0 then 1 else 0 :=
  eval_empty_subsetFourierCoeff_of_eval_empty_one (fun t ↦ by
    rw [cueSymPlusInv_def, ← SubsetAlgebra.evalEmptyHom_apply, map_prod]
    simp [SubsetAlgebra.evalEmptyHom_apply]) n

/-- Identification of the Toeplitz matrix built from Fourier coefficients of `cueSym A B` with
the transpose of `ProbabilityTheory.toeplitzSubsetMatrix`. -/
theorem matrix_subsetFourierCoeff_cueSym_eq_transpose_toeplitzSubsetMatrix
    (N : ℕ) (A B : Finset ℂ) :
    (Matrix.of fun r s : Fin N ↦ subsetFourierCoeff _ (cueSym A B) ((r : ℤ) - (s : ℤ))) =
      (toeplitzSubsetMatrix N (A.image Sum.inl ∪ B.image Sum.inr) cueShiftFun)ᵀ := by
  refine Matrix.ext fun r s ↦ ?_
  refine SubsetAlgebra.ext_eval fun J hJ ↦ ?_
  rw [Matrix.of_apply, Matrix.transpose_apply, toeplitzSubsetMatrix_def, Matrix.of_apply,
    eval_subsetFourierCoeff _ _ hJ, SubsetAlgebra.eval_ofFun _ hJ]
  have heval : ∀ t : ℝ, (cueSym A B t).eval J = ∏ x ∈ J, cueShiftFun x t := fun t ↦ by
    rw [cueSym_def, cueSymMinus_def, cueSymPlus_def,
      eval_prod_inl_mul_prod_inr _ _ hJ]
    have hdisj : Disjoint ((A.filter fun α ↦ Sum.inl α ∈ J).image Sum.inl)
        ((B.filter fun β ↦ Sum.inr β ∈ J).image Sum.inr) :=
      disjoint_left.mpr fun x hx hy ↦ by
        rcases mem_image.mp hx with ⟨_, _, rfl⟩
        rcases mem_image.mp hy with ⟨_, _, h2⟩
        exact Sum.inl_ne_inr h2.symm
    conv_rhs => rw [subset_support_decomp hJ]
    rw [Finset.prod_union hdisj, Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
      Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
  congr 1; ext t
  rw [heval t]
  congr 2; push_cast; ring

/-- Nonvanishing of $1 - e^{-\alpha} e^{-\beta}$ when $\mathrm{Re}(\alpha) > 0$ and
$\mathrm{Re}(\beta) > 0$. -/
theorem one_sub_exp_neg_add_ne_zero {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) :
    1 - Complex.exp (-α) * Complex.exp (-β) ≠ 0 := by
  intro h
  have h1 : Complex.exp (-α) * Complex.exp (-β) = 1 := (sub_eq_zero.mp h).symm
  have hn := congrArg norm h1
  rw [norm_mul, norm_one] at hn
  have hlt : ‖Complex.exp (-α)‖ * ‖Complex.exp (-β)‖ < 1 :=
    calc ‖Complex.exp (-α)‖ * ‖Complex.exp (-β)‖
        ≤ ‖Complex.exp (-α)‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_exp_neg_lt_one hβ).le (norm_nonneg _)
      _ < 1 := by simpa only [mul_one] using norm_exp_neg_lt_one hα
  exact hlt.ne hn

end RationalSymbols

end PaperLib.ProbabilityTheory
