/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Group.StronglyGradedMonoid.Symmetrization
public import PaperLib.Analysis.SequenceSpace.KaluzaSequence.Basic
public import PaperLib.Analysis.ReproducingKernel.NevanlinnaPick
public import Mathlib.Data.Pi.Interval

/-!
# Multivariable Kaluza Theorems on the $\ell_1$-Unit Ball and Reproducing Kernel Criteria

This module develops multivariable analogues of Kaluza's power-series inversion lemma on the open
$\ell_1$-unit ball $\mathbb{B}_d^{\ell_1} \subset \mathbb{C}^d$, built directly on the strongly
graded monoid renewal theory (`PaperLib.Algebra.Group.StronglyGradedMonoid`) and connected to
normalized complete Nevanlinna--Pick and de Branges--Rovnyak reproducing kernels
(`PaperLib.Analysis.ReproducingKernel.NevanlinnaPick`).

## Main definitions

* `PaperLib.Complex.multiIndexLength`, `PaperLib.Complex.multiIndexFactorial`,
  `PaperLib.Complex.multiIndexMultinomial`, `PaperLib.Complex.multiIndexPow`,
  `PaperLib.Complex.l1UnitBall`: multi-index combinatorics, monomials, and the open
  $\ell_1$-unit ball.
* `PaperLib.Complex.finsetLengthEq`, `PaperLib.Complex.finsetLengthLe`,
  `PaperLib.Complex.finsetLengthIoc`, `PaperLib.Complex.multiIndexPreds`: finite multi-index
  slices and immediate predecessor sets.
* `PaperLib.Complex.multiIndexKaluzaRatio`, `PaperLib.Complex.multiIndexRenewalCoeff`,
  `PaperLib.Complex.multiIndexDeBrangesCoeff`: multivariable Kaluza ratios, discrete renewal
  coefficients, and de Branges--Rovnyak auxiliary coefficients.

## Main results

* **Multinomial series and renewal identities** (`PaperLib.Complex`):
  `PaperLib.Complex.sum_pow_eq_sum_finsetLengthEq`,
  `PaperLib.Complex.summable_multiIndexMultinomial_mul_norm`,
  `PaperLib.Complex.tsum_multiIndexMultinomial_mul_norm`,
  `PaperLib.Complex.summable_multiIndexMultinomial_mul_pow`,
  `PaperLib.Complex.tsum_multiIndexMultinomial_mul_pow`,
  `PaperLib.Complex.sum_multiIndexPreds_eq_tsum_immediatePreds`,
  `PaperLib.Complex.multiIndexKaluzaRatio_eq_kaluzaRatio`,
  `PaperLib.Complex.multiIndexRenewalCoeff_renewal_eq`,
  `PaperLib.Complex.multiIndexRenewalCoeff_unique`.
* **Partial-sum, de Branges--Rovnyak, and multivariable Kaluza theorems** (`PaperLib.Complex`):
  `PaperLib.Complex.sum_le_length_mul_one_sub_sum`,
  `PaperLib.Complex.summable_and_eq_div_of_kaluzaRatio_le_one`,
  `PaperLib.Complex.coeff_from_deBranges_coeff`,
  `PaperLib.Complex.tsum_multiIndexPow_eq_inv_of_renewal_nonneg`,
  `PaperLib.Complex.mvKaluza_of_ratio_monotone`,
  `PaperLib.Complex.exists_mvKaluza_of_ratio_monotone`, `PaperLib.Complex.mvKaluza_of_ratio_ineq`,
  `PaperLib.Complex.exists_mvKaluza_of_ratio_ineq`,
  `PaperLib.Complex.mvKaluza_prod_isKaluzaSeq_hyp`, `PaperLib.Complex.mvKaluza_prod_isKaluzaSeq`.
* **Reproducing kernel criteria** (`PaperLib.RKHS`):
  `PaperLib.RKHS.isNormalizedDeBrangesRovnyakKernel_of_mvKaluza_ratio_le_one`,
  `PaperLib.RKHS.isNormalizedCompleteNPKernel_of_mvKaluza_ratio_monotone`,
  `PaperLib.RKHS.isNormalizedCompleteNPKernel_of_mvKaluza_ratio_ineq`,
  `PaperLib.RKHS.isNormalizedCompleteNPKernel_of_prod_isKaluzaSeq`.

## References

* Theodor Kaluza, *Über die Koeffizienten reziproker Potenzreihen*,
  Math. Z. 28 (1928), 161–170, DOI: `10.1007/bf01181155`.
* Andrew T. Tomerlin, *Products of Nevanlinna--Pick kernels and operator colligations*,
  Integral Equations Operator Theory 38 (2000), 350–356, DOI: `10.1007/bf01291719`.
* Jim Agler and John E. McCarthy, *Pick Interpolation and Hilbert Function Spaces*,
  Graduate Studies in Mathematics, vol. 44, American Mathematical Society, 2002,
  DOI: `10.1090/gsm/044`.
-/

public section

open scoped BigOperators Nat InnerProductSpace
open Complex (norm_real ofReal_mul ofReal_sum norm_natCast ofReal_sub ofReal_one ofReal_zero
  ofReal_natCast)
open Real (norm_of_nonneg)
open PaperLib (StronglyGradedMonoid)

namespace PaperLib.Complex

/-! ### Section 1: Multi-Index Combinatorics, Monomials, and the $\ell_1$-Unit Ball -/

section MultiIndexBasics

/-- The total length $|\alpha| = \sum_{j=1}^d \alpha_j$ of $\alpha \in \mathbb{N}^d$. -/
def multiIndexLength {d : ℕ} (α : Fin d → ℕ) : ℕ := ∑ j : Fin d, α j

theorem multiIndexLength_def {d : ℕ} (α : Fin d → ℕ) :
    multiIndexLength α = ∑ j : Fin d, α j := by rfl

@[grind =]
theorem multiIndexLength_apply {d : ℕ} (α : Fin d → ℕ) :
    multiIndexLength α = ∑ j : Fin d, α j := by rfl

theorem multiIndexLength_zero (d : ℕ) : multiIndexLength (0 : Fin d → ℕ) = 0 := by
  simp [multiIndexLength_apply]

theorem multiIndexLength_add {d : ℕ} (α β : Fin d → ℕ) :
    multiIndexLength (α + β) = multiIndexLength α + multiIndexLength β := by
  simp [multiIndexLength_apply, Finset.sum_add_distrib]

theorem multiIndexLength_single {d : ℕ} (j : Fin d) (n : ℕ) :
    multiIndexLength (Pi.single j n) = n := by
  simp [multiIndexLength_apply]

theorem multiIndexLength_eq_zero_iff {d : ℕ} (α : Fin d → ℕ) :
    multiIndexLength α = 0 ↔ α = 0 := by
  simp [multiIndexLength_apply, Finset.sum_eq_zero_iff, funext_iff]

/-- The multi-index factorial $\alpha! = \prod_{j=1}^d \alpha_j!$. -/
def multiIndexFactorial {d : ℕ} (α : Fin d → ℕ) : ℕ := ∏ j : Fin d, (α j)!

theorem multiIndexFactorial_def {d : ℕ} (α : Fin d → ℕ) :
    multiIndexFactorial α = ∏ j : Fin d, (α j)! := by rfl

@[grind =]
theorem multiIndexFactorial_apply {d : ℕ} (α : Fin d → ℕ) :
    multiIndexFactorial α = ∏ j : Fin d, (α j)! := by rfl

theorem multiIndexFactorial_pos {d : ℕ} (α : Fin d → ℕ) : 0 < multiIndexFactorial α := by
  exact Finset.prod_pos fun j _ ↦ Nat.factorial_pos (α j)

/-- Incrementing coordinate `i` multiplies `multiIndexFactorial α` by `α i + 1`. -/
theorem multiIndexFactorial_add_single {d : ℕ} (α : Fin d → ℕ) (i : Fin d) :
    multiIndexFactorial (α + Pi.single i 1) = (α i + 1) * multiIndexFactorial α := by
  simp only [multiIndexFactorial_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j ↦ (α j)!) (Finset.mem_univ i)]
  have hrest : ∏ j ∈ Finset.univ.erase i, ((α + Pi.single i 1 : Fin d → ℕ) j)! =
      ∏ j ∈ Finset.univ.erase i, (α j)! :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Pi.add_apply, Pi.single_eq_same, Nat.factorial_succ, mul_assoc]

/-- The multinomial coefficient $|\alpha|! / \alpha!$ attached to $\alpha \in \mathbb{N}^d$. -/
def multiIndexMultinomial {d : ℕ} (α : Fin d → ℕ) : ℕ := Nat.multinomial Finset.univ α

theorem multiIndexMultinomial_def {d : ℕ} (α : Fin d → ℕ) :
    multiIndexMultinomial α = Nat.multinomial Finset.univ α := by rfl

@[grind =]
theorem multiIndexMultinomial_apply {d : ℕ} (α : Fin d → ℕ) :
    multiIndexMultinomial α = Nat.multinomial Finset.univ α := by rfl

theorem multiIndexMultinomial_pos {d : ℕ} (α : Fin d → ℕ) : 0 < multiIndexMultinomial α := by
  exact Nat.multinomial_pos Finset.univ α

theorem multiIndexMultinomial_zero (d : ℕ) : multiIndexMultinomial (0 : Fin d → ℕ) = 1 := by
  simpa [multiIndexMultinomial_apply] using Nat.multinomial_spec Finset.univ (0 : Fin d → ℕ)

/-- Natural-number factorial quotient formula for `multiIndexMultinomial`. -/
theorem multiIndexMultinomial_eq_div {d : ℕ} (α : Fin d → ℕ) :
    multiIndexMultinomial α = (multiIndexLength α)! / multiIndexFactorial α := by rfl

/-- Real-cast factorial quotient formula for `multiIndexMultinomial`. -/
theorem multiIndexMultinomial_cast_eq_div {d : ℕ} (α : Fin d → ℕ) :
    (multiIndexMultinomial α : ℝ) = ((multiIndexLength α)! : ℝ) / (multiIndexFactorial α : ℝ) := by
  rw [eq_div_iff (Nat.cast_pos.mpr (multiIndexFactorial_pos α)).ne']
  have hspec : multiIndexMultinomial α * multiIndexFactorial α = (multiIndexLength α)! := by
    rw [mul_comm]; exact Nat.multinomial_spec Finset.univ α
  exact_mod_cast hspec

/-- Step recurrence for multinomial coefficients under incrementing a single coordinate. -/
theorem multiIndexMultinomial_add_single_mul {d : ℕ} (α : Fin d → ℕ) (i : Fin d) :
    (α i + 1) * multiIndexMultinomial (α + Pi.single i 1) =
      (multiIndexLength α + 1) * multiIndexMultinomial α := by
  refine Nat.eq_of_mul_eq_mul_left (multiIndexFactorial_pos α) ?_
  have h1 : multiIndexFactorial α * ((α i + 1) * multiIndexMultinomial (α + Pi.single i 1)) =
      multiIndexFactorial (α + Pi.single i 1) * multiIndexMultinomial (α + Pi.single i 1) := by
    rw [multiIndexFactorial_add_single]; ring
  have hlen : ∑ j : Fin d, (α + Pi.single i 1 : Fin d → ℕ) j = multiIndexLength α + 1 := by
    rw [← multiIndexLength_apply, multiIndexLength_add, multiIndexLength_single]
  rw [h1, multiIndexFactorial_apply, multiIndexMultinomial_apply, Nat.multinomial_spec, hlen,
    Nat.factorial_succ, multiIndexLength_apply, ← Nat.multinomial_spec Finset.univ α]
  simp only [multiIndexFactorial_apply, multiIndexMultinomial_apply]; ring

/-- Real-valued single-step ratio for multinomial coefficients. -/
theorem multiIndexMultinomial_add_single_cast {d : ℕ} (α : Fin d → ℕ) (i : Fin d) :
    (multiIndexMultinomial (α + Pi.single i 1) : ℝ) =
      (((∑ k : Fin d, (α k : ℝ)) + 1) / ((α i : ℝ) + 1)) * (multiIndexMultinomial α : ℝ) := by
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity : ((α i : ℝ) + 1) ≠ 0),
    mul_comm _ ((α i : ℝ) + 1)]
  have hnat : ((α i + 1 : ℕ) : ℝ) * (multiIndexMultinomial (α + Pi.single i 1) : ℝ) =
      ((multiIndexLength α + 1 : ℕ) : ℝ) * (multiIndexMultinomial α : ℝ) := by
    exact_mod_cast multiIndexMultinomial_add_single_mul α i
  simpa [multiIndexLength_apply, Nat.cast_add, Nat.cast_sum] using hnat

/-- Four-point ratio identity for multinomial coefficients under single-coordinate increments. -/
theorem multiIndexMultinomial_four_point_ratio {d : ℕ} (α : Fin d → ℕ) (i j : Fin d) :
    ((multiIndexMultinomial (α + Pi.single i 1) : ℝ) *
        (multiIndexMultinomial (α + Pi.single j 1) : ℝ)) /
      ((multiIndexMultinomial α : ℝ) *
        (multiIndexMultinomial (α + Pi.single i 1 + Pi.single j 1) : ℝ)) =
      if i ≠ j then
        ((∑ k : Fin d, (α k : ℝ)) + 1) / ((∑ k : Fin d, (α k : ℝ)) + 2)
      else
        (((∑ k : Fin d, (α k : ℝ)) + 1) * ((α i : ℝ) + 2)) /
          (((∑ k : Fin d, (α k : ℝ)) + 2) * ((α i : ℝ) + 1)) := by
  have hsum_i : ∑ k : Fin d, ((α + Pi.single i 1 : Fin d → ℕ) k : ℝ) =
      (∑ k : Fin d, (α k : ℝ)) + 1 := by
    have hnat : ∑ k : Fin d, (α + Pi.single i 1 : Fin d → ℕ) k = (∑ k : Fin d, α k) + 1 := by
      rw [← multiIndexLength_apply, multiIndexLength_add, multiIndexLength_single,
        multiIndexLength_apply]
    exact_mod_cast hnat
  have : (multiIndexMultinomial α : ℝ) ≠ 0 := (Nat.cast_pos.mpr (multiIndexMultinomial_pos α)).ne'
  have : ((∑ k : Fin d, (α k : ℝ)) + 1) ≠ 0 := by positivity
  have : ((∑ k : Fin d, (α k : ℝ)) + 2) ≠ 0 := by positivity
  have : ((α i : ℝ) + 1) ≠ 0 := by positivity
  have : ((α j : ℝ) + 1) ≠ 0 := by positivity
  rw [multiIndexMultinomial_add_single_cast (α + Pi.single i 1) j, hsum_i,
    multiIndexMultinomial_add_single_cast α i, multiIndexMultinomial_add_single_cast α j]
  split_ifs with hij
  · have hcoord : ((α + Pi.single i 1 : Fin d → ℕ) j : ℝ) = (α j : ℝ) := by
      simp [Pi.single_eq_of_ne (Ne.symm hij)]
    rw [hcoord]; field_simp; ring
  · push Not at hij; subst hij
    have hcoord : ((α + Pi.single i 1 : Fin d → ℕ) i : ℝ) = (α i : ℝ) + 1 := by simp
    have : ((α i : ℝ) + 2) ≠ 0 := by positivity
    rw [hcoord]; field_simp; ring

/-- The complex multi-index monomial $z^\alpha = \prod_{j=1}^d z_j^{\alpha_j}$. -/
def multiIndexPow {d : ℕ} (z : Fin d → ℂ) (α : Fin d → ℕ) : ℂ := ∏ j : Fin d, z j ^ α j

theorem multiIndexPow_def {d : ℕ} (z : Fin d → ℂ) (α : Fin d → ℕ) :
    multiIndexPow z α = ∏ j : Fin d, z j ^ α j := by rfl

@[simp, grind =]
theorem multiIndexPow_zero {d : ℕ} (z : Fin d → ℂ) : multiIndexPow z 0 = 1 := by
  simp [multiIndexPow_def]

@[simp, grind =]
theorem multiIndexPow_add {d : ℕ} (z : Fin d → ℂ) (α β : Fin d → ℕ) :
    multiIndexPow z (α + β) = multiIndexPow z α * multiIndexPow z β := by
  simp only [multiIndexPow_def, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

@[simp, grind =]
theorem multiIndexPow_single {d : ℕ} (z : Fin d → ℂ) (j : Fin d) (n : ℕ) :
    multiIndexPow z (Pi.single j n) = z j ^ n := by
  rw [multiIndexPow_def, Finset.prod_eq_single j]
  · simp
  · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
  · intro h; exact absurd (Finset.mem_univ j) h

@[simp, grind =]
theorem norm_multiIndexPow {d : ℕ} (z : Fin d → ℂ) (α : Fin d → ℕ) :
    ‖multiIndexPow z α‖ = ∏ j : Fin d, ‖z j‖ ^ α j := by simp [multiIndexPow_def]

private theorem norm_ofReal_mul_multiIndexPow {d : ℕ} {f : (Fin d → ℕ) → ℝ}
    (hf : ∀ α, 0 ≤ f α) (z : Fin d → ℂ) (α : Fin d → ℕ) :
    ‖(f α : ℂ) * multiIndexPow z α‖ = f α * ∏ j : Fin d, ‖z j‖ ^ α j := by
  rw [norm_mul, norm_multiIndexPow, norm_real, norm_of_nonneg (hf α)]

/-- The open $\ell_1$-unit ball $\{z \in \mathbb{C}^d : \sum_j |z_j| < 1\}$. -/
def l1UnitBall (d : ℕ) : Set (Fin d → ℂ) := {z | ∑ j : Fin d, ‖z j‖ < 1}

theorem l1UnitBall_def (d : ℕ) : l1UnitBall d = {z | ∑ j : Fin d, ‖z j‖ < 1} := by rfl

@[simp, grind =]
theorem mem_l1UnitBall_iff {d : ℕ} {z : Fin d → ℂ} :
    z ∈ l1UnitBall d ↔ ∑ j : Fin d, ‖z j‖ < 1 := by rfl

theorem zero_mem_l1UnitBall (d : ℕ) : (0 : Fin d → ℂ) ∈ l1UnitBall d := by simp

theorem norm_sum_lt_one_of_mem_l1UnitBall {d : ℕ} {z : Fin d → ℂ} (hz : z ∈ l1UnitBall d) :
    ‖∑ j : Fin d, z j‖ < 1 := by exact (norm_sum_le Finset.univ z).trans_lt hz

theorem one_sub_sum_ne_zero_of_mem_l1UnitBall {d : ℕ} {z : Fin d → ℂ} (hz : z ∈ l1UnitBall d) :
    1 - ∑ j : Fin d, z j ≠ 0 := by
  refine sub_ne_zero.mpr fun h ↦ ?_
  have hlt := norm_sum_lt_one_of_mem_l1UnitBall hz
  rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt

/-- The finite set of multi-indices of exact length `n`. -/
def finsetLengthEq (d n : ℕ) : Finset (Fin d → ℕ) := Finset.piAntidiag Finset.univ n

theorem finsetLengthEq_def (d n : ℕ) :
    finsetLengthEq d n = Finset.piAntidiag Finset.univ n := by rfl

@[simp, grind =]
theorem mem_finsetLengthEq_iff {d n : ℕ} {α : Fin d → ℕ} :
    α ∈ finsetLengthEq d n ↔ ∑ j : Fin d, α j = n := by simp [finsetLengthEq_def]

/-- The finite set of multi-indices of length at most `n`. -/
def finsetLengthLe (d n : ℕ) : Finset (Fin d → ℕ) :=
  (Finset.range (n + 1)).biUnion (finsetLengthEq d)

theorem finsetLengthLe_def (d n : ℕ) :
    finsetLengthLe d n = (Finset.range (n + 1)).biUnion (finsetLengthEq d) := by rfl

@[simp, grind =]
theorem mem_finsetLengthLe_iff {d n : ℕ} {α : Fin d → ℕ} :
    α ∈ finsetLengthLe d n ↔ ∑ j : Fin d, α j ≤ n := by
  simp only [finsetLengthLe_def, Finset.mem_biUnion, Finset.mem_range, mem_finsetLengthEq_iff]
  exact ⟨fun ⟨_, hk, h⟩ ↦ Nat.le_of_lt_succ (h ▸ hk),
    fun h ↦ ⟨∑ j, α j, Nat.lt_succ_of_le h, rfl⟩⟩

/-- The finite set of nonzero multi-indices of length at most `n`. -/
def finsetLengthIoc (d n : ℕ) : Finset (Fin d → ℕ) := (finsetLengthLe d n).erase 0

theorem finsetLengthIoc_def (d n : ℕ) :
    finsetLengthIoc d n = (finsetLengthLe d n).erase 0 := by rfl

@[grind =]
theorem mem_finsetLengthIoc_iff {d n : ℕ} {α : Fin d → ℕ} :
    α ∈ finsetLengthIoc d n ↔ α ≠ 0 ∧ ∑ j : Fin d, α j ≤ n := by simp [finsetLengthIoc_def]

theorem mem_finsetLengthIoc_iff_length {d n : ℕ} {α : Fin d → ℕ} :
    α ∈ finsetLengthIoc d n ↔ 0 < ∑ j : Fin d, α j ∧ ∑ j : Fin d, α j ≤ n := by
  rw [mem_finsetLengthIoc_iff, Nat.pos_iff_ne_zero]
  exact and_congr_left fun _ ↦ (not_congr (multiIndexLength_eq_zero_iff α)).symm

private theorem sum_le_finsetLengthLe_sup {d : ℕ} {f : (Fin d → ℕ) → ℝ} (hf : ∀ α, 0 ≤ f α)
    (F : Finset (Fin d → ℕ)) :
    ∑ α ∈ F, f α ≤ ∑ α ∈ finsetLengthLe d (F.sup fun α ↦ ∑ j : Fin d, α j), f α :=
  Finset.sum_le_sum_of_subset_of_nonneg (fun _ hα ↦ mem_finsetLengthLe_iff.mpr
    (Finset.le_sup (f := fun β : Fin d → ℕ ↦ ∑ j : Fin d, β j) hα)) fun α _ _ ↦ hf α

private theorem tendsto_sum_finsetLengthLe_tsum {d : ℕ} {E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] {f : (Fin d → ℕ) → E} (hf : Summable f) :
    Filter.Tendsto (fun n ↦ ∑ α ∈ finsetLengthLe d n, f α) Filter.atTop (nhds (∑' α, f α)) :=
  hf.hasSum.comp (Filter.tendsto_atTop_atTop.mpr fun s ↦
    ⟨s.sup (fun α ↦ ∑ j : Fin d, α j), fun _ hn _ hα ↦ mem_finsetLengthLe_iff.mpr
      ((Finset.le_sup (f := fun β : Fin d → ℕ ↦ ∑ j : Fin d, β j) hα).trans hn)⟩)

/-- **Multinomial theorem** in complex multi-index notation. -/
theorem sum_pow_eq_sum_finsetLengthEq {d : ℕ} (z : Fin d → ℂ) (n : ℕ) :
    (∑ j : Fin d, z j) ^ n =
      ∑ α ∈ finsetLengthEq d n, (multiIndexMultinomial α : ℂ) * multiIndexPow z α := by
  simpa only [finsetLengthEq_def, multiIndexMultinomial_def, multiIndexPow_def] using
    Finset.sum_pow_eq_sum_piAntidiag Finset.univ z n

/-- Real-valued multinomial theorem on `finsetLengthEq d n`. -/
theorem sum_pow_eq_sum_finsetLengthEq_real {d : ℕ} (x : Fin d → ℝ) (n : ℕ) :
    (∑ j : Fin d, x j) ^ n =
      ∑ α ∈ finsetLengthEq d n, (multiIndexMultinomial α : ℝ) * ∏ j : Fin d, x j ^ α j := by
  simpa only [finsetLengthEq_def, multiIndexMultinomial_def] using
    Finset.sum_pow_eq_sum_piAntidiag Finset.univ x n

private def sigmaFinsetLengthEqEquiv (d : ℕ) :
    (Σ n : ℕ, {α : Fin d → ℕ // α ∈ finsetLengthEq d n}) ≃ (Fin d → ℕ) where
  toFun p := p.2.1
  invFun α := ⟨∑ j : Fin d, α j, ⟨α, mem_finsetLengthEq_iff.mpr rfl⟩⟩
  left_inv := fun ⟨n, ⟨α, hα⟩⟩ ↦ by
    have hn : ∑ j : Fin d, α j = n := mem_finsetLengthEq_iff.mp hα; subst hn; rfl
  right_inv _ := rfl

private theorem tsum_eq_tsum_sum_finsetLengthEq {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : (Fin d → ℕ) → E} (hf : Summable f) :
    ∑' α : Fin d → ℕ, f α = ∑' n : ℕ, ∑ α ∈ finsetLengthEq d n, f α := by
  rw [← (sigmaFinsetLengthEqEquiv d).tsum_eq]
  change (∑' p : Σ n : ℕ, {α : Fin d → ℕ // α ∈ finsetLengthEq d n}, f p.2.1) = _
  have hsig : Summable (fun p : Σ n : ℕ, {α : Fin d → ℕ // α ∈ finsetLengthEq d n} ↦ f p.2.1) :=
    (sigmaFinsetLengthEqEquiv d).summable_iff.mpr hf
  rw [hsig.tsum_sigma' fun _ ↦ Summable.of_finite]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype, Finset.univ_eq_attach]
  exact Finset.sum_attach (finsetLengthEq d n) f

/-- Absolute summability of the multinomial series
$\sum_\alpha \frac{|\alpha|!}{\alpha!} |z|^\alpha$ on $\mathbb{B}_d^{\ell_1}$. -/
theorem summable_multiIndexMultinomial_mul_norm {d : ℕ} {z : Fin d → ℂ} (hz : z ∈ l1UnitBall d) :
    Summable (fun α : Fin d → ℕ ↦ (multiIndexMultinomial α : ℝ) * ∏ j : Fin d, ‖z j‖ ^ α j) := by
  rw [← (sigmaFinsetLengthEqEquiv d).summable_iff]
  change Summable (fun p : Σ n : ℕ, {α : Fin d → ℕ // α ∈ finsetLengthEq d n} ↦
    (multiIndexMultinomial p.2.1 : ℝ) * ∏ j : Fin d, ‖z j‖ ^ p.2.1 j)
  refine (summable_sigma_of_nonneg (fun p ↦ mul_nonneg (Nat.cast_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _))).mpr
    ⟨fun _ ↦ Summable.of_finite, ?_⟩
  have hfiber : ∀ n : ℕ,
      (∑' α : {α : Fin d → ℕ // α ∈ finsetLengthEq d n},
        (multiIndexMultinomial α.1 : ℝ) * ∏ j : Fin d, ‖z j‖ ^ α.1 j) =
      (∑ j : Fin d, ‖z j‖) ^ n := fun n ↦ by
    rw [tsum_fintype, Finset.univ_eq_attach, Finset.sum_attach (finsetLengthEq d n)
      (fun α ↦ (multiIndexMultinomial α : ℝ) * ∏ j : Fin d, ‖z j‖ ^ α j)]
    exact (sum_pow_eq_sum_finsetLengthEq_real (fun j ↦ ‖z j‖) n).symm
  simp_rw [hfiber]
  exact summable_geometric_of_lt_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hz

/-- Exact geometric evaluation of $\sum_\alpha \frac{|\alpha|!}{\alpha!} |z|^\alpha$ on
$\mathbb{B}_d^{\ell_1}$. -/
theorem tsum_multiIndexMultinomial_mul_norm {d : ℕ} {z : Fin d → ℂ} (hz : z ∈ l1UnitBall d) :
    ∑' α : Fin d → ℕ, (multiIndexMultinomial α : ℝ) * ∏ j : Fin d, ‖z j‖ ^ α j =
      (1 - ∑ j : Fin d, ‖z j‖)⁻¹ := by
  rw [tsum_eq_tsum_sum_finsetLengthEq (summable_multiIndexMultinomial_mul_norm hz)]
  simp_rw [← sum_pow_eq_sum_finsetLengthEq_real (fun j ↦ ‖z j‖)]
  exact tsum_geometric_of_lt_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hz

/-- Summability of the complex multinomial series
$\sum_\alpha \frac{|\alpha|!}{\alpha!} z^\alpha$ on $\mathbb{B}_d^{\ell_1}$. -/
theorem summable_multiIndexMultinomial_mul_pow {d : ℕ} {z : Fin d → ℂ} (hz : z ∈ l1UnitBall d) :
    Summable (fun α : Fin d → ℕ ↦ (multiIndexMultinomial α : ℂ) * multiIndexPow z α) :=
  Summable.of_norm ((summable_multiIndexMultinomial_mul_norm hz).congr fun α ↦ by
    rw [norm_mul, norm_multiIndexPow, norm_natCast])

/-- Exact Cauchy--Szegő geometric evaluation
$\sum_\alpha \frac{|\alpha|!}{\alpha!} z^\alpha = (1 - \sum_j z_j)^{-1}$ on
$\mathbb{B}_d^{\ell_1}$. -/
theorem tsum_multiIndexMultinomial_mul_pow {d : ℕ} {z : Fin d → ℂ} (hz : z ∈ l1UnitBall d) :
    ∑' α : Fin d → ℕ, (multiIndexMultinomial α : ℂ) * multiIndexPow z α =
      (1 - ∑ j : Fin d, z j)⁻¹ := by
  rw [tsum_eq_tsum_sum_finsetLengthEq (summable_multiIndexMultinomial_mul_pow hz)]
  simp_rw [← sum_pow_eq_sum_finsetLengthEq z]
  exact tsum_geometric_of_norm_lt_one (norm_sum_lt_one_of_mem_l1UnitBall hz)

end MultiIndexBasics

/-! ### Section 2: Predecessors, Kaluza Ratios, and Multi-Index Renewal Coefficients -/

section PredecessorsAndRenewal

/-- The finite set of immediate predecessors
$P_\alpha = \{\alpha - e_k : 1 \le k \le d,\ \alpha_k > 0\}$ of a multi-index $\alpha$. -/
def multiIndexPreds {d : ℕ} (α : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  (Finset.univ.filter (fun k : Fin d ↦ 0 < α k)).image (fun k ↦ α - Pi.single k 1)

theorem multiIndexPreds_def {d : ℕ} (α : Fin d → ℕ) :
    multiIndexPreds α =
      (Finset.univ.filter (fun k : Fin d ↦ 0 < α k)).image (fun k ↦ α - Pi.single k 1) := by rfl

@[grind =]
theorem mem_multiIndexPreds_iff {d : ℕ} {α β : Fin d → ℕ} :
    β ∈ multiIndexPreds α ↔ ∃ k : Fin d, 0 < α k ∧ α - Pi.single k 1 = β := by
  simp [multiIndexPreds_def]

/-- Equivalent characterization of immediate predecessors via unit-vector addition:
$\beta \in P_\alpha \iff \exists k,\ \beta + e_k = \alpha$. -/
theorem mem_multiIndexPreds_iff_add_single {d : ℕ} {α β : Fin d → ℕ} :
    β ∈ multiIndexPreds α ↔ ∃ k : Fin d, β + Pi.single k 1 = α := by
  rw [mem_multiIndexPreds_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k, funext fun j ↦ ?_⟩
    by_cases hjk : j = k
    · subst hjk; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
    · simp [Pi.single_eq_of_ne hjk]
  · rintro ⟨k, rfl⟩
    refine ⟨k, by simp, funext fun j ↦ ?_⟩
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Pi.single_eq_of_ne hjk]

@[simp]
theorem multiIndexPreds_zero (d : ℕ) : multiIndexPreds (0 : Fin d → ℕ) = ∅ := by
  ext β; simp [mem_multiIndexPreds_iff]

theorem multiIndexPreds_nonempty_of_ne_zero {d : ℕ} {α : Fin d → ℕ} (hα : α ≠ 0) :
    (multiIndexPreds α).Nonempty := by
  obtain ⟨k, hk⟩ : ∃ k : Fin d, α k ≠ 0 := by
    by_contra hall; push Not at hall; exact hα (funext hall)
  exact ⟨α - Pi.single k 1, mem_multiIndexPreds_iff.mpr ⟨k, Nat.pos_of_ne_zero hk, rfl⟩⟩

/-- Summing over `multiIndexPreds α` equals summing over positive coordinates `k` with `0 < α k`. -/
theorem sum_multiIndexPreds_eq_sum_filter {d : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin d → ℕ) → M) (α : Fin d → ℕ) :
    ∑ β ∈ multiIndexPreds α, f β =
      ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ 0 < α k), f (α - Pi.single k 1) := by
  rw [multiIndexPreds_def, Finset.sum_image]
  intro k₁ hk₁ k₂ _ heq
  by_contra hne
  have h1 := congrFun heq k₁
  have hk₁_pos : 0 < α k₁ := (Finset.mem_filter.mp hk₁).2
  simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
  omega

/-- Bridge between `PaperLib.Complex.multiIndexPreds` and `StronglyGradedMonoid.immediatePreds` on
`Multiplicative (Fin d → ℕ)`. -/
theorem sum_multiIndexPreds_eq_tsum_immediatePreds {d : ℕ} (c : (Fin d → ℕ) → ℝ)
    (α : Fin d → ℕ) :
    ∑ β ∈ multiIndexPreds α, c β =
      ∑' v : StronglyGradedMonoid.immediatePreds (Multiplicative.ofAdd α),
        c (Multiplicative.toAdd v.1) := by
  rw [sum_multiIndexPreds_eq_sum_filter]
  have htsum := StronglyGradedMonoid.tsum_immediatePreds_multiplicative_fin
    (c ∘ Multiplicative.toAdd) (Multiplicative.ofAdd α)
  simp only [Function.comp_apply, toAdd_ofAdd] at htsum
  rw [htsum]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg c (funext fun j ↦ ?_)
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [Pi.single_eq_of_ne hjk, Function.update_of_ne hjk]

/-- The multi-index Kaluza ratio $r_0 = 0$ and
$r_\alpha = c_\alpha / \sum_{\beta \in P_\alpha} c_\beta$ for $\alpha \ne 0$. -/
noncomputable def multiIndexKaluzaRatio {d : ℕ} (c : (Fin d → ℕ) → ℝ) (α : Fin d → ℕ) : ℝ :=
  if α = 0 then 0 else c α / ∑ β ∈ multiIndexPreds α, c β

theorem multiIndexKaluzaRatio_def {d : ℕ} (c : (Fin d → ℕ) → ℝ) (α : Fin d → ℕ) :
    multiIndexKaluzaRatio c α =
      if α = 0 then 0 else c α / ∑ β ∈ multiIndexPreds α, c β := by rfl

@[simp, grind =]
theorem multiIndexKaluzaRatio_zero {d : ℕ} (c : (Fin d → ℕ) → ℝ) :
    multiIndexKaluzaRatio c 0 = 0 := by simp [multiIndexKaluzaRatio_def]

@[simp, grind =]
theorem multiIndexKaluzaRatio_of_ne_zero {d : ℕ} (c : (Fin d → ℕ) → ℝ) {α : Fin d → ℕ}
    (hα : α ≠ 0) :
    multiIndexKaluzaRatio c α = c α / ∑ β ∈ multiIndexPreds α, c β := by
  simp [multiIndexKaluzaRatio_def, hα]

/-- Bridge between `PaperLib.Complex.multiIndexKaluzaRatio` and
`StronglyGradedMonoid.kaluzaRatio`. -/
theorem multiIndexKaluzaRatio_eq_kaluzaRatio {d : ℕ} (c : (Fin d → ℕ) → ℝ) (α : Fin d → ℕ) :
    multiIndexKaluzaRatio c α =
      StronglyGradedMonoid.kaluzaRatio (c ∘ Multiplicative.toAdd) (Multiplicative.ofAdd α) := by
  by_cases hα : α = 0
  · subst hα
    rw [multiIndexKaluzaRatio_zero]
    exact (StronglyGradedMonoid.kaluzaRatio_one (c ∘ Multiplicative.toAdd)).symm
  · have hne : Multiplicative.ofAdd α ≠ 1 := fun h ↦ hα (Multiplicative.ofAdd.injective h)
    rw [multiIndexKaluzaRatio_of_ne_zero c hα,
      StronglyGradedMonoid.kaluzaRatio_of_ne_one (c ∘ Multiplicative.toAdd) hne,
      sum_multiIndexPreds_eq_tsum_immediatePreds c α]
    rfl

theorem sum_multiIndexPreds_pos {d : ℕ} {c : (Fin d → ℕ) → ℝ} (hc_pos : ∀ α, 0 < c α)
    {α : Fin d → ℕ} (hα : α ≠ 0) : 0 < ∑ β ∈ multiIndexPreds α, c β :=
  Finset.sum_pos (fun β _ ↦ hc_pos β) (multiIndexPreds_nonempty_of_ne_zero hα)

theorem eq_multiIndexKaluzaRatio_mul_sum_preds {d : ℕ} {c : (Fin d → ℕ) → ℝ}
    (hc_pos : ∀ α, 0 < c α) {α : Fin d → ℕ} (hα : α ≠ 0) :
    c α = multiIndexKaluzaRatio c α * ∑ β ∈ multiIndexPreds α, c β := by
  rw [multiIndexKaluzaRatio_of_ne_zero c hα,
    div_mul_cancel₀ _ (sum_multiIndexPreds_pos hc_pos hα).ne']

theorem multiIndexKaluzaRatio_pos {d : ℕ} {c : (Fin d → ℕ) → ℝ} (hc_pos : ∀ α, 0 < c α)
    {α : Fin d → ℕ} (hα : α ≠ 0) : 0 < multiIndexKaluzaRatio c α := by
  rw [multiIndexKaluzaRatio_of_ne_zero c hα]
  exact div_pos (hc_pos α) (sum_multiIndexPreds_pos hc_pos hα)

/-- The canonical multi-index discrete renewal coefficient sequence $q$ associated to $c$,
defined by transporting `StronglyGradedMonoid.renewalSolution` from
`Multiplicative (Fin d → ℕ)`. -/
noncomputable def multiIndexRenewalCoeff {d : ℕ} (c : (Fin d → ℕ) → ℝ) : (Fin d → ℕ) → ℝ :=
  fun α ↦ StronglyGradedMonoid.renewalSolution (c ∘ Multiplicative.toAdd) (Multiplicative.ofAdd α)

theorem multiIndexRenewalCoeff_def {d : ℕ} (c : (Fin d → ℕ) → ℝ) (α : Fin d → ℕ) :
    multiIndexRenewalCoeff c α =
      StronglyGradedMonoid.renewalSolution (c ∘ Multiplicative.toAdd)
        (Multiplicative.ofAdd α) := by rfl

@[simp, grind =]
theorem multiIndexRenewalCoeff_zero {d : ℕ} (c : (Fin d → ℕ) → ℝ) :
    multiIndexRenewalCoeff c 0 = 0 := by
  rw [multiIndexRenewalCoeff_def]
  exact StronglyGradedMonoid.renewalSolution_one (c ∘ Multiplicative.toAdd)

private def iicEquivDecompositions {d : ℕ} (α : Fin d → ℕ) :
    {β : Fin d → ℕ // β ∈ Finset.Iic α} ≃
      StronglyGradedMonoid.decompositions (Multiplicative.ofAdd α) where
  toFun β :=
    ⟨(Multiplicative.ofAdd (α - β.1), Multiplicative.ofAdd β.1), by
      rw [StronglyGradedMonoid.mem_decompositions_iff]
      apply Multiplicative.toAdd.injective; ext j
      exact Nat.sub_add_cancel (Finset.mem_Iic.mp β.2 j)⟩
  invFun p :=
    ⟨Multiplicative.toAdd p.1.2, Finset.mem_Iic.mpr fun j ↦ by
      have h : (Multiplicative.toAdd p.1.1) j + (Multiplicative.toAdd p.1.2) j = α j :=
        congrFun (congrArg Multiplicative.toAdd p.2) j
      exact Nat.le.intro (by rw [add_comm]; exact h)⟩
  left_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl
  right_inv := fun ⟨⟨u, v⟩, huv⟩ ↦ by
    apply Subtype.ext
    refine Prod.ext (Multiplicative.toAdd.injective (funext fun j ↦ ?_)) rfl
    have h : (Multiplicative.toAdd u) j + (Multiplicative.toAdd v) j = α j :=
      congrFun (congrArg Multiplicative.toAdd huv) j
    change α j - (Multiplicative.toAdd v) j = (Multiplicative.toAdd u) j
    omega

private theorem gradedConv_multiplicative_fin_eq_sum_Iic {d : ℕ} (f g : (Fin d → ℕ) → ℝ)
    (α : Fin d → ℕ) :
    StronglyGradedMonoid.gradedConv (f ∘ Multiplicative.toAdd) (g ∘ Multiplicative.toAdd)
      (Multiplicative.ofAdd α) =
      ∑ β ∈ Finset.Iic α, f (α - β) * g β := by
  rw [StronglyGradedMonoid.gradedConv_apply, ← (iicEquivDecompositions α).tsum_eq,
    tsum_fintype, Finset.univ_eq_attach]
  exact Finset.sum_attach (Finset.Iic α) (fun β ↦ f (α - β) * g β)

private theorem deltaOne_multiplicative_fin_eq_ite {d : ℕ} (w : Multiplicative (Fin d → ℕ)) :
    StronglyGradedMonoid.deltaOne (Multiplicative (Fin d → ℕ)) ℝ w =
      if Multiplicative.toAdd w = 0 then (1 : ℝ) else 0 := by
  by_cases h1 : w = 1
  · subst h1; simp only [toAdd_one, ↓reduceIte]
    exact StronglyGradedMonoid.deltaOne_one (Multiplicative (Fin d → ℕ)) ℝ
  · have h0 : Multiplicative.toAdd w ≠ 0 := fun h ↦
      h1 (Multiplicative.toAdd.injective (by simpa using h))
    simp only [h0, ↓reduceIte]
    exact StronglyGradedMonoid.deltaOne_of_ne_one ℝ h1

/-- The multi-index renewal coefficients satisfy the discrete renewal equation
$c_\alpha = \delta_{\alpha, 0} + \sum_{\beta \le \alpha} c_{\alpha - \beta} q_\beta$
whenever $c_0 = 1$. -/
theorem multiIndexRenewalCoeff_renewal_eq {d : ℕ} {c : (Fin d → ℕ) → ℝ} (hc0 : c 0 = 1)
    (α : Fin d → ℕ) :
    c α = (if α = 0 then (1 : ℝ) else 0) +
      ∑ β ∈ Finset.Iic α, c (α - β) * multiIndexRenewalCoeff c β := by
  have hren := StronglyGradedMonoid.eq_deltaOne_add_gradedConv_renewalSolution
    (StronglyGradedMonoid.isLocallySummable_multiplicative_fin (c ∘ Multiplicative.toAdd))
    (by simpa using hc0) (Multiplicative.ofAdd α)
  have hcomp : StronglyGradedMonoid.renewalSolution (c ∘ Multiplicative.toAdd) =
      multiIndexRenewalCoeff c ∘ Multiplicative.toAdd := funext fun _ ↦ rfl
  rw [hcomp, gradedConv_multiplicative_fin_eq_sum_Iic, deltaOne_multiplicative_fin_eq_ite] at hren
  simpa using hren

/-- Uniqueness of solutions to the multi-index discrete renewal equation when $c_0 = 1$. -/
theorem multiIndexRenewalCoeff_unique {d : ℕ} {c q : (Fin d → ℕ) → ℝ} (hc0 : c 0 = 1)
    (hq : ∀ α : Fin d → ℕ, c α = (if α = 0 then (1 : ℝ) else 0) +
      ∑ β ∈ Finset.Iic α, c (α - β) * q β) :
    q = multiIndexRenewalCoeff c := by
  have hsol : StronglyGradedMonoid.IsRenewalSolution (c ∘ Multiplicative.toAdd)
      (q ∘ Multiplicative.toAdd) :=
    ⟨StronglyGradedMonoid.isLocallySummable_multiplicative_fin _, fun w ↦ by
      rw [deltaOne_multiplicative_fin_eq_ite]
      have hconv := gradedConv_multiplicative_fin_eq_sum_Iic c q (Multiplicative.toAdd w)
      rw [ofAdd_toAdd] at hconv; rw [hconv]; exact hq (Multiplicative.toAdd w)⟩
  have huniq := StronglyGradedMonoid.renewalSolution_unique
    (StronglyGradedMonoid.isLocallySummable_multiplicative_fin (c ∘ Multiplicative.toAdd))
    (by simpa using hc0) hsol
  exact funext fun α ↦ congrFun huniq (Multiplicative.ofAdd α)

/-- Auxiliary de Branges--Rovnyak coefficients
$b_0 = 0$ and $b_\alpha = (1 - r_\alpha) \sum_{\beta \in P_\alpha} c_\beta$ ($\alpha \ne 0$). -/
noncomputable def multiIndexDeBrangesCoeff {d : ℕ} (c : (Fin d → ℕ) → ℝ) (α : Fin d → ℕ) : ℝ :=
  if α = 0 then 0 else (1 - multiIndexKaluzaRatio c α) * ∑ β ∈ multiIndexPreds α, c β

theorem multiIndexDeBrangesCoeff_def {d : ℕ} (c : (Fin d → ℕ) → ℝ) (α : Fin d → ℕ) :
    multiIndexDeBrangesCoeff c α =
      if α = 0 then 0 else
        (1 - multiIndexKaluzaRatio c α) * ∑ β ∈ multiIndexPreds α, c β := by rfl

@[simp, grind =]
theorem multiIndexDeBrangesCoeff_zero {d : ℕ} (c : (Fin d → ℕ) → ℝ) :
    multiIndexDeBrangesCoeff c 0 = 0 := by simp [multiIndexDeBrangesCoeff_def]

@[simp, grind =]
theorem multiIndexDeBrangesCoeff_of_ne_zero {d : ℕ} (c : (Fin d → ℕ) → ℝ) {α : Fin d → ℕ}
    (hα : α ≠ 0) :
    multiIndexDeBrangesCoeff c α =
      (1 - multiIndexKaluzaRatio c α) * ∑ β ∈ multiIndexPreds α, c β := by
  simp [multiIndexDeBrangesCoeff_def, hα]

/-- Alternative formula $b_\alpha = (c_\alpha / r_\alpha)(1 - r_\alpha)$ for $\alpha \ne 0$. -/
theorem multiIndexDeBrangesCoeff_eq_div_mul {d : ℕ} {c : (Fin d → ℕ) → ℝ}
    (hc_pos : ∀ α, 0 < c α) {α : Fin d → ℕ} (hα : α ≠ 0) :
    multiIndexDeBrangesCoeff c α =
      (c α / multiIndexKaluzaRatio c α) * (1 - multiIndexKaluzaRatio c α) := by
  rw [multiIndexDeBrangesCoeff_of_ne_zero c hα,
    eq_multiIndexKaluzaRatio_mul_sum_preds hc_pos hα,
    mul_div_cancel_left₀ _ (multiIndexKaluzaRatio_pos hc_pos hα).ne', mul_comm]

theorem multiIndexDeBrangesCoeff_nonneg {d : ℕ} {c : (Fin d → ℕ) → ℝ}
    (hc_pos : ∀ α, 0 < c α) (hle : ∀ α, multiIndexKaluzaRatio c α ≤ 1) (α : Fin d → ℕ) :
    0 ≤ multiIndexDeBrangesCoeff c α := by
  by_cases hα : α = 0
  · subst hα; simp
  · rw [multiIndexDeBrangesCoeff_of_ne_zero c hα]
    exact mul_nonneg (sub_nonneg.mpr (hle α)) (sum_multiIndexPreds_pos hc_pos hα).le

end PredecessorsAndRenewal

/-! ### Section 3: Multi-Index Cauchy Product and Absolute-Convergence Renewal Factorization -/

section CauchyProductAndRenewalBridge

private def sigmaIicEquivProd (d : ℕ) :
    (Σ α : Fin d → ℕ, {β : Fin d → ℕ // β ∈ Finset.Iic α}) ≃ (Fin d → ℕ) × (Fin d → ℕ) where
  toFun p := (p.1 - p.2.1, p.2.1)
  invFun q := ⟨q.1 + q.2, ⟨q.2, Finset.mem_Iic.mpr (fun _ ↦ Nat.le_add_left _ _)⟩⟩
  left_inv := fun ⟨α, ⟨β, hβ⟩⟩ ↦ by
    have hsum : α - β + β = α := funext fun j ↦ Nat.sub_add_cancel (Finset.mem_Iic.mp hβ j)
    refine Sigma.ext hsum ?_
    exact (Subtype.heq_iff_coe_eq (fun _ ↦ by simp [hsum])).mpr rfl
  right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ Nat.add_sub_cancel _ _) rfl

private theorem tsum_mul_tsum_conv_fin {d : ℕ} {𝕜 : Type*} [NormedRing 𝕜] [CompleteSpace 𝕜]
    {a b : (Fin d → ℕ) → 𝕜} (ha : Summable (fun α ↦ ‖a α‖)) (hb : Summable (fun β ↦ ‖b β‖)) :
    Summable (fun α : Fin d → ℕ ↦ ‖∑ β ∈ Finset.Iic α, a (α - β) * b β‖) ∧
      (∑' α : Fin d → ℕ, a α) * (∑' β : Fin d → ℕ, b β) =
        ∑' α : Fin d → ℕ, ∑ β ∈ Finset.Iic α, a (α - β) * b β := by
  have hsig_norm : Summable (fun p : Σ α : Fin d → ℕ, {β : Fin d → ℕ // β ∈ Finset.Iic α} ↦
      ‖a (p.1 - p.2.1) * b p.2.1‖) :=
    (sigmaIicEquivProd d).summable_iff.mpr (ha.mul_norm hb)
  have houter_norm : Summable (fun α : Fin d → ℕ ↦
      ∑ β ∈ Finset.Iic α, ‖a (α - β) * b β‖) := by
    refine (((summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mp hsig_norm).2).congr fun α ↦ ?_
    rw [tsum_fintype, Finset.univ_eq_attach]
    exact Finset.sum_attach (Finset.Iic α) (fun β ↦ ‖a (α - β) * b β‖)
  refine ⟨houter_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun α ↦ norm_sum_le _ _), ?_⟩
  rw [tsum_mul_tsum_of_summable_norm ha hb, ← (sigmaIicEquivProd d).tsum_eq]
  change (∑' p : Σ α : Fin d → ℕ, {β : Fin d → ℕ // β ∈ Finset.Iic α},
    a (p.1 - p.2.1) * b p.2.1) = _
  rw [hsig_norm.of_norm.tsum_sigma' fun _ ↦ Summable.of_finite]
  refine tsum_congr fun α ↦ ?_
  rw [tsum_fintype, Finset.univ_eq_attach]
  exact Finset.sum_attach (Finset.Iic α) (fun β ↦ a (α - β) * b β)

private theorem sum_Iic_mul_prod_pow {d : ℕ} {R : Type*} [CommRing R]
    (f g : (Fin d → ℕ) → R) (x : Fin d → R) (α : Fin d → ℕ) :
    ∑ β ∈ Finset.Iic α, (f (α - β) * ∏ j : Fin d, x j ^ (α - β) j) *
        (g β * ∏ j : Fin d, x j ^ β j) =
      (∑ β ∈ Finset.Iic α, f (α - β) * g β) * ∏ j : Fin d, x j ^ α j := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hpow : (∏ j : Fin d, x j ^ (α - β) j) * (∏ j : Fin d, x j ^ β j) =
      ∏ j : Fin d, x j ^ α j := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← pow_add, Pi.sub_apply, Nat.sub_add_cancel (Finset.mem_Iic.mp hβ j)]
  calc (f (α - β) * ∏ j : Fin d, x j ^ (α - β) j) * (g β * ∏ j : Fin d, x j ^ β j)
      = (f (α - β) * g β) * ((∏ j : Fin d, x j ^ (α - β) j) * ∏ j : Fin d, x j ^ β j) := by ring
    _ = (f (α - β) * g β) * ∏ j : Fin d, x j ^ α j := by rw [hpow]

private theorem summable_and_tsum_delta_zero {d : ℕ} {R : Type*} [AddCommMonoid R] [One R]
    [TopologicalSpace R] :
    Summable (fun α : Fin d → ℕ ↦ if α = 0 then (1 : R) else 0) ∧
      ∑' α : Fin d → ℕ, (if α = 0 then (1 : R) else 0) = 1 := by
  refine ⟨summable_of_ne_finset_zero (s := {0}) fun α hα ↦ by
      simp only [Finset.mem_singleton] at hα; simp [hα], ?_⟩
  rw [tsum_eq_single (0 : Fin d → ℕ)]
  · simp
  · intro α hα; simp [hα]

/-- **Absolute-convergence renewal factorization bridge**: if $c_0 = 1$, $c_\alpha \ge 0$, the
multi-index renewal coefficients $q = \mathrm{multiIndexRenewalCoeff}(c)$ are nonnegative, and
$\sum_\alpha c_\alpha \prod_j |z_j|^{\alpha_j}$ converges at $z \in \mathbb{C}^d$, then:
1. $\sum_\alpha c_\alpha z^\alpha$ and $\sum_\gamma q_\gamma z^\gamma$ converge absolutely;
2. $\sum_\gamma q_\gamma |z|^\gamma < 1$ and $1 - \sum_\gamma q_\gamma z^\gamma \ne 0$;
3. $\sum_\alpha c_\alpha z^\alpha = (1 - \sum_\gamma q_\gamma z^\gamma)^{-1}$. -/
theorem tsum_multiIndexPow_eq_inv_of_renewal_nonneg {d : ℕ} {c : (Fin d → ℕ) → ℝ}
    (hc0 : c 0 = 1) (hc_nonneg : ∀ α, 0 ≤ c α)
    (hq_nonneg : ∀ γ, 0 ≤ multiIndexRenewalCoeff c γ) {z : Fin d → ℂ}
    (hc_sum : Summable (fun α : Fin d → ℕ ↦ c α * ∏ j : Fin d, ‖z j‖ ^ α j)) :
    Summable (fun α : Fin d → ℕ ↦ (c α : ℂ) * multiIndexPow z α) ∧
    Summable (fun γ : Fin d → ℕ ↦ multiIndexRenewalCoeff c γ * ∏ j : Fin d, ‖z j‖ ^ γ j) ∧
    Summable (fun γ : Fin d → ℕ ↦ (multiIndexRenewalCoeff c γ : ℂ) * multiIndexPow z γ) ∧
    (∑' γ : Fin d → ℕ, multiIndexRenewalCoeff c γ * ∏ j : Fin d, ‖z j‖ ^ γ j) < 1 ∧
    1 - ∑' γ : Fin d → ℕ, (multiIndexRenewalCoeff c γ : ℂ) * multiIndexPow z γ ≠ 0 ∧
    ∑' α : Fin d → ℕ, (c α : ℂ) * multiIndexPow z α =
      (1 - ∑' γ : Fin d → ℕ, (multiIndexRenewalCoeff c γ : ℂ) * multiIndexPow z γ)⁻¹ := by
  let q := multiIndexRenewalCoeff c
  let x : Fin d → ℝ := fun j ↦ ‖z j‖
  have hpow_nn : ∀ α : Fin d → ℕ, 0 ≤ ∏ j : Fin d, x j ^ α j :=
    fun α ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg (norm_nonneg _) (α j)
  have hc_term_nn : ∀ α : Fin d → ℕ, 0 ≤ c α * ∏ j : Fin d, x j ^ α j :=
    fun α ↦ mul_nonneg (hc_nonneg α) (hpow_nn α)
  have hq_term_nn : ∀ γ : Fin d → ℕ, 0 ≤ q γ * ∏ j : Fin d, x j ^ γ j :=
    fun γ ↦ mul_nonneg (hq_nonneg γ) (hpow_nn γ)
  have hq_le_c : ∀ γ : Fin d → ℕ, q γ ≤ c γ := fun γ ↦ by
    have hren := multiIndexRenewalCoeff_renewal_eq hc0 γ
    have hterm_le : c (γ - γ) * q γ ≤ ∑ β ∈ Finset.Iic γ, c (γ - β) * q β :=
      Finset.single_le_sum (fun β _ ↦ mul_nonneg (hc_nonneg (γ - β)) (hq_nonneg β))
        (Finset.mem_Iic.mpr le_rfl)
    have hsub0 : γ - γ = 0 := funext fun j ↦ Nat.sub_self (γ j)
    rw [hsub0, hc0, one_mul] at hterm_le
    have hdelta_nn : (0 : ℝ) ≤ if γ = 0 then 1 else 0 := by split_ifs <;> norm_num
    linarith
  have hq_sum_real : Summable (fun γ : Fin d → ℕ ↦ q γ * ∏ j : Fin d, x j ^ γ j) :=
    hc_sum.of_nonneg_of_le hq_term_nn fun γ ↦ mul_le_mul_of_nonneg_right (hq_le_c γ) (hpow_nn γ)
  have hc_norm_real := hc_sum.congr fun α ↦ (norm_of_nonneg (hc_term_nn α)).symm
  have hq_norm_real := hq_sum_real.congr fun γ ↦ (norm_of_nonneg (hq_term_nn γ)).symm
  have hprod_real := (tsum_mul_tsum_conv_fin hc_norm_real hq_norm_real).2
  have hconv_real : ∀ α : Fin d → ℕ,
      ∑ β ∈ Finset.Iic α, (c (α - β) * ∏ j : Fin d, x j ^ (α - β) j) *
        (q β * ∏ j : Fin d, x j ^ β j) =
      c α * ∏ j : Fin d, x j ^ α j - if α = 0 then (1 : ℝ) else 0 := fun α ↦ by
    rw [sum_Iic_mul_prod_pow c q x α]
    have hsub : ∑ β ∈ Finset.Iic α, c (α - β) * q β = c α - if α = 0 then (1 : ℝ) else 0 := by
      linarith [multiIndexRenewalCoeff_renewal_eq hc0 α]
    rw [hsub, sub_mul]; by_cases hα : α = 0 <;> simp [hα]
  simp_rw [hconv_real] at hprod_real
  obtain ⟨hdR_sum, hdR_val⟩ := summable_and_tsum_delta_zero (d := d) (R := ℝ)
  rw [hc_sum.tsum_sub hdR_sum, hdR_val] at hprod_real
  have hS_ge_one : 1 ≤ ∑' α : Fin d → ℕ, c α * ∏ j : Fin d, x j ^ α j := by
    have h0 : (1 : ℝ) = c 0 * ∏ j : Fin d, x j ^ (0 : Fin d → ℕ) j := by simp [hc0]
    rw [h0]; exact hc_sum.le_tsum 0 fun α _ ↦ hc_term_nn α
  have hq_lt_one : ∑' γ : Fin d → ℕ, q γ * ∏ j : Fin d, x j ^ γ j < 1 := by nlinarith
  have hc_norm_C := hc_sum.congr fun α ↦ (norm_ofReal_mul_multiIndexPow hc_nonneg z α).symm
  have hq_norm_C := hq_sum_real.congr fun γ ↦ (norm_ofReal_mul_multiIndexPow hq_nonneg z γ).symm
  have hc_sum_C := hc_norm_C.of_norm
  have hq_sum_C := hq_norm_C.of_norm
  have hden_ne : 1 - ∑' γ : Fin d → ℕ, (q γ : ℂ) * multiIndexPow z γ ≠ 0 := by
    have hlt : ‖∑' γ : Fin d → ℕ, (q γ : ℂ) * multiIndexPow z γ‖ < 1 := by
      refine (norm_tsum_le_tsum_norm hq_norm_C).trans_lt ?_
      rwa [tsum_congr fun γ ↦ norm_ofReal_mul_multiIndexPow hq_nonneg z γ]
    intro h0
    have h1 : ∑' γ : Fin d → ℕ, (q γ : ℂ) * multiIndexPow z γ = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hprod_C := (tsum_mul_tsum_conv_fin hc_norm_C hq_norm_C).2
  have hconv_C : ∀ α : Fin d → ℕ,
      ∑ β ∈ Finset.Iic α, ((c (α - β) : ℂ) * multiIndexPow z (α - β)) *
        ((q β : ℂ) * multiIndexPow z β) =
      (c α : ℂ) * multiIndexPow z α - if α = 0 then (1 : ℂ) else 0 := fun α ↦ by
    simp only [multiIndexPow_def]
    rw [sum_Iic_mul_prod_pow (fun β ↦ (c β : ℂ)) (fun β ↦ (q β : ℂ)) z α]
    have hsub : ∑ β ∈ Finset.Iic α, (c (α - β) : ℂ) * (q β : ℂ) =
        (c α : ℂ) - if α = 0 then (1 : ℂ) else 0 := by
      have hR : ∑ β ∈ Finset.Iic α, c (α - β) * q β = c α - if α = 0 then (1 : ℝ) else 0 := by
        linarith [multiIndexRenewalCoeff_renewal_eq hc0 α]
      have hC := congrArg (fun t : ℝ ↦ (t : ℂ)) hR
      simpa only [ofReal_sum, ofReal_mul, ofReal_sub, ofReal_one,
        ofReal_zero, apply_ite] using hC
    rw [hsub, sub_mul]; by_cases hα : α = 0 <;> simp [hα]
  change (∑' α, (c α : ℂ) * multiIndexPow z α) * (∑' γ, (q γ : ℂ) * multiIndexPow z γ) =
      ∑' α, ∑ β ∈ Finset.Iic α, ((c (α - β) : ℂ) * multiIndexPow z (α - β)) *
        ((q β : ℂ) * multiIndexPow z β) at hprod_C
  rw [tsum_congr hconv_C] at hprod_C
  obtain ⟨hdC_sum, hdC_val⟩ := summable_and_tsum_delta_zero (d := d) (R := ℂ)
  rw [hc_sum_C.tsum_sub hdC_sum, hdC_val] at hprod_C
  have hmul_one : (1 - ∑' γ : Fin d → ℕ, (q γ : ℂ) * multiIndexPow z γ) *
      (∑' α : Fin d → ℕ, (c α : ℂ) * multiIndexPow z α) = 1 := by
    rw [sub_mul, one_mul, mul_comm (∑' γ, _) (∑' α, _), hprod_C]; ring
  exact ⟨hc_sum_C, hq_sum_real, hq_sum_C, hq_lt_one, hden_ne, eq_inv_of_mul_eq_one_right hmul_one⟩

end CauchyProductAndRenewalBridge

/-! ### Section 4: Partial-Sum Factorization and de Branges--Rovnyak Identity -/

section PartialSumAndDeBranges

private theorem sum_finsetLengthEq_succ_preds {d : ℕ} {R : Type*} [CommSemiring R]
    (c : (Fin d → ℕ) → R) (x : Fin d → R) (n : ℕ) :
    ∑ α ∈ finsetLengthEq d (n + 1), (∏ j : Fin d, x j ^ α j) * ∑ β ∈ multiIndexPreds α, c β =
      (∑ j : Fin d, x j) * ∑ β ∈ finsetLengthEq d n, c β * ∏ j : Fin d, x j ^ β j := by
  have hRHS : (∑ j : Fin d, x j) * ∑ β ∈ finsetLengthEq d n, c β * ∏ j : Fin d, x j ^ β j =
      ∑ p ∈ finsetLengthEq d n ×ˢ (Finset.univ : Finset (Fin d)),
        c p.1 * ∏ k : Fin d, x k ^ (p.1 + Pi.single p.2 1 : Fin d → ℕ) k := by
    rw [mul_comm, Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow : ∏ k : Fin d, x k ^ (β + Pi.single j 1 : Fin d → ℕ) k =
        (∏ k : Fin d, x k ^ β k) * x j := by
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hpow]; ring
  have hLHS : ∑ α ∈ finsetLengthEq d (n + 1),
        (∏ j : Fin d, x j ^ α j) * ∑ β ∈ multiIndexPreds α, c β =
      ∑ q ∈ (finsetLengthEq d (n + 1)).sigma (fun α ↦ multiIndexPreds α),
        (∏ j : Fin d, x j ^ q.1 j) * c q.2 := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.mul_sum _ _ _
  rw [hLHS, hRHS]
  symm
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + Pi.single p.2 1, p.1⟩) ?_ ?_ ?_ ?_
  · intro ⟨β, j⟩ hp
    simp only [Finset.mem_product, mem_finsetLengthEq_iff, Finset.mem_univ, and_true] at hp
    simp only [Finset.mem_sigma, mem_finsetLengthEq_iff, mem_multiIndexPreds_iff_add_single]
    have hlen : ∑ k : Fin d, (β + Pi.single j 1 : Fin d → ℕ) k = (∑ k : Fin d, β k) + 1 := by
      rw [← multiIndexLength_apply, multiIndexLength_add, multiIndexLength_single,
        multiIndexLength_apply]
    exact ⟨by omega, ⟨j, rfl⟩⟩
  · intro ⟨β₁, j₁⟩ _ ⟨β₂, j₂⟩ _ heq
    have h2 : β₁ = β₂ := by
      simpa only [Sigma.mk.inj_iff, heq_eq_eq] using (Sigma.mk.inj_iff.mp heq).2
    subst h2
    have h1 : β₁ + (Pi.single j₁ 1 : Fin d → ℕ) = β₁ + (Pi.single j₂ 1 : Fin d → ℕ) :=
      (Sigma.mk.inj_iff.mp heq).1
    have hsingle : (Pi.single j₁ 1 : Fin d → ℕ) = (Pi.single j₂ 1 : Fin d → ℕ) :=
      add_left_cancel h1
    have hj : j₁ = j₂ := by
      by_contra hne
      have hval := congrFun hsingle j₁
      simp [Pi.single_eq_of_ne hne] at hval
    subst hj; rfl
  · intro ⟨α, β⟩ hq
    simp only [Finset.mem_sigma, mem_finsetLengthEq_iff,
      mem_multiIndexPreds_iff_add_single] at hq
    obtain ⟨heq_len, ⟨j, hj⟩⟩ := hq
    refine ⟨(β, j), ?_, by simp [hj]⟩
    simp only [Finset.mem_product, mem_finsetLengthEq_iff, Finset.mem_univ, and_true]
    have hlen : ∑ k : Fin d, α k = (∑ k : Fin d, β k) + 1 := by
      rw [← hj, ← multiIndexLength_apply, multiIndexLength_add, multiIndexLength_single,
        multiIndexLength_apply]
    omega
  · intro ⟨β, j⟩ _; ring

private theorem sum_le_length_mul_one_sub_sum_aux {d : ℕ} {R : Type*} [CommRing R]
    {c r : (Fin d → ℕ) → R} (hc0 : c 0 = 1)
    (hfac : ∀ {α : Fin d → ℕ}, α ≠ 0 → c α = r α * ∑ β ∈ multiIndexPreds α, c β)
    (n : ℕ) (x : Fin d → R) :
    (1 - ∑ j : Fin d, x j) * ∑ α ∈ finsetLengthLe d n, c α * ∏ j : Fin d, x j ^ α j =
      1 - ∑ α ∈ finsetLengthIoc d n, (1 - r α) * (∏ j : Fin d, x j ^ α j) *
            ∑ β ∈ multiIndexPreds α, c β
        - ∑ α ∈ finsetLengthEq d (n + 1), (∏ j : Fin d, x j ^ α j) *
            ∑ β ∈ multiIndexPreds α, c β := by
  have h1 : ∑ α ∈ finsetLengthLe d n, c α * ∏ j : Fin d, x j ^ α j =
      1 + ∑ α ∈ finsetLengthIoc d n, r α * (∏ j : Fin d, x j ^ α j) *
        ∑ β ∈ multiIndexPreds α, c β := by
    rw [← Finset.add_sum_erase _ _ (by simp : (0 : Fin d → ℕ) ∈ finsetLengthLe d n),
      ← finsetLengthIoc_def]
    simp only [hc0, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    exact congrArg (1 + ·) (Finset.sum_congr rfl fun α hα ↦ by
      rw [hfac (mem_finsetLengthIoc_iff.mp hα).1]; ring)
  have hdisj_range : Set.PairwiseDisjoint (Finset.range (n + 1) : Set ℕ) (finsetLengthEq d) :=
    fun _ _ _ _ hab ↦ Finset.disjoint_left.mpr fun _ ha hb ↦
      hab ((mem_finsetLengthEq_iff.mp ha).symm.trans (mem_finsetLengthEq_iff.mp hb))
  have h2_full : (∑ j : Fin d, x j) * ∑ α ∈ finsetLengthLe d n, c α * ∏ j : Fin d, x j ^ α j =
      ∑ α ∈ finsetLengthIoc d (n + 1), (∏ j : Fin d, x j ^ α j) * ∑ β ∈ multiIndexPreds α, c β := by
    rw [finsetLengthLe_def, Finset.sum_biUnion hdisj_range, Finset.mul_sum]
    simp_rw [← sum_finsetLengthEq_succ_preds c x]
    have hioc_eq : finsetLengthIoc d (n + 1) =
        (Finset.range (n + 1)).biUnion (fun k ↦ finsetLengthEq d (k + 1)) := by
      ext α
      simp only [mem_finsetLengthIoc_iff_length, Finset.mem_biUnion, Finset.mem_range,
        mem_finsetLengthEq_iff]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨∑ j, α j - 1, by omega, by omega⟩,
        fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega⟩⟩
    rw [hioc_eq, Finset.sum_biUnion]
    intro _ _ _ _ hab
    exact Finset.disjoint_left.mpr fun _ ha hb ↦
      hab (Nat.succ.inj ((mem_finsetLengthEq_iff.mp ha).symm.trans (mem_finsetLengthEq_iff.mp hb)))
  have hsplit : finsetLengthIoc d (n + 1) = finsetLengthIoc d n ∪ finsetLengthEq d (n + 1) := by
    ext α
    simp only [Finset.mem_union, mem_finsetLengthIoc_iff_length, mem_finsetLengthEq_iff]
    omega
  have hdisj : Disjoint (finsetLengthIoc d n) (finsetLengthEq d (n + 1)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      have := (mem_finsetLengthIoc_iff_length.mp h1).2
      have := mem_finsetLengthEq_iff.mp h2; omega
  rw [hsplit, Finset.sum_union hdisj] at h2_full
  have hdiff : ∑ α ∈ finsetLengthIoc d n, r α * (∏ j : Fin d, x j ^ α j) *
        ∑ β ∈ multiIndexPreds α, c β -
      ∑ α ∈ finsetLengthIoc d n, (∏ j : Fin d, x j ^ α j) * ∑ β ∈ multiIndexPreds α, c β =
      -∑ α ∈ finsetLengthIoc d n, (1 - r α) * (∏ j : Fin d, x j ^ α j) *
        ∑ β ∈ multiIndexPreds α, c β := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [sub_mul, one_mul, h2_full, h1]
  linear_combination hdiff

/-- **Finite partial-sum factorization identity**: for every $c$ with $c_0 = 1$ and $c_\alpha > 0$,
every truncation degree $n \in \mathbb{N}$, and every $z \in \mathbb{C}^d$,
$$\left(1 - \sum_{j=1}^d z_j\right) \sum_{|\alpha| \le n} c_\alpha z^\alpha
  = 1 - \sum_{0 < |\alpha| \le n} (1 - r_\alpha) z^\alpha \sum_{\beta \in P_\alpha} c_\beta
    - \sum_{|\alpha| = n + 1} z^\alpha \sum_{\beta \in P_\alpha} c_\beta.$$ -/
theorem sum_le_length_mul_one_sub_sum {d : ℕ} {c : (Fin d → ℕ) → ℝ} (hc0 : c 0 = 1)
    (hc_pos : ∀ α, 0 < c α) (n : ℕ) (z : Fin d → ℂ) :
    (1 - ∑ j : Fin d, z j) * ∑ α ∈ finsetLengthLe d n, (c α : ℂ) * multiIndexPow z α =
      1 - ∑ α ∈ finsetLengthIoc d n,
            ((1 - multiIndexKaluzaRatio c α : ℝ) : ℂ) * multiIndexPow z α *
              ∑ β ∈ multiIndexPreds α, (c β : ℂ)
        - ∑ α ∈ finsetLengthEq d (n + 1),
            multiIndexPow z α * ∑ β ∈ multiIndexPreds α, (c β : ℂ) := by
  have hfac : ∀ {α : Fin d → ℕ}, α ≠ 0 →
      (c α : ℂ) = (multiIndexKaluzaRatio c α : ℂ) * ∑ β ∈ multiIndexPreds α, (c β : ℂ) :=
    fun hne ↦ by
      have hC := congrArg (fun t : ℝ ↦ (t : ℂ)) (eq_multiIndexKaluzaRatio_mul_sum_preds hc_pos hne)
      simpa only [ofReal_mul, ofReal_sum] using hC
  simpa only [multiIndexPow_def, ofReal_sub, ofReal_one] using
    sum_le_length_mul_one_sub_sum_aux (by simp [hc0]) hfac n z

/-- **Bounded-ratio convergence and de Branges--Rovnyak fractional identity**: if $c_0 = 1$,
$c_\alpha > 0$, and $r_\alpha \le 1$ for all $\alpha \in \mathbb{N}^d$, then for every
$z \in \mathbb{B}_d^{\ell_1}$, both $\sum_\alpha c_\alpha z^\alpha$ and
$\sum_\alpha b_\alpha z^\alpha$ converge absolutely (with $b = \mathrm{multiIndexDeBrangesCoeff}(c)$
nonnegative and $b_0 = 0$), $\sum_\alpha c_\alpha |z|^\alpha \le (1 - \|z\|_1)^{-1}$, and
$$\sum_{\alpha \in \mathbb{N}^d} c_\alpha z^\alpha
  = \frac{1 - \sum_{\alpha \in \mathbb{N}^d} b_\alpha z^\alpha}{1 - \sum_{j=1}^d z_j}
  = \frac{1 - \sum_{\alpha \ne 0} b_\alpha z^\alpha}{1 - \sum_{j=1}^d z_j}.$$ -/
theorem summable_and_eq_div_of_kaluzaRatio_le_one {d : ℕ} {c : (Fin d → ℕ) → ℝ} (hc0 : c 0 = 1)
    (hc_pos : ∀ α, 0 < c α) (hle : ∀ α, multiIndexKaluzaRatio c α ≤ 1)
    {z : Fin d → ℂ} (hz : z ∈ l1UnitBall d) :
    Summable (fun α : Fin d → ℕ ↦ c α * ∏ j : Fin d, ‖z j‖ ^ α j) ∧
    Summable (fun α : Fin d → ℕ ↦ (c α : ℂ) * multiIndexPow z α) ∧
    (∑' α : Fin d → ℕ, c α * ∏ j : Fin d, ‖z j‖ ^ α j) ≤ (1 - ∑ j : Fin d, ‖z j‖)⁻¹ ∧
    Summable (fun α : Fin d → ℕ ↦ multiIndexDeBrangesCoeff c α * ∏ j : Fin d, ‖z j‖ ^ α j) ∧
    Summable (fun α : Fin d → ℕ ↦ (multiIndexDeBrangesCoeff c α : ℂ) * multiIndexPow z α) ∧
    ∑' α : Fin d → ℕ, (c α : ℂ) * multiIndexPow z α =
      (1 - ∑' α : Fin d → ℕ, (multiIndexDeBrangesCoeff c α : ℂ) * multiIndexPow z α) /
        (1 - ∑ j : Fin d, z j) ∧
    ∑' α : {α : Fin d → ℕ // α ≠ 0},
        (multiIndexDeBrangesCoeff c α.1 : ℂ) * multiIndexPow z α.1 =
      ∑' α : Fin d → ℕ, (multiIndexDeBrangesCoeff c α : ℂ) * multiIndexPow z α := by
  let b := multiIndexDeBrangesCoeff c
  let x : Fin d → ℝ := fun j ↦ ‖z j‖
  have hpow_nn : ∀ α : Fin d → ℕ, 0 ≤ ∏ j : Fin d, x j ^ α j :=
    fun α ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg (norm_nonneg _) (α j)
  have hb_nn : ∀ α, 0 ≤ b α := multiIndexDeBrangesCoeff_nonneg hc_pos hle
  have h1mx_pos : 0 < 1 - ∑ j : Fin d, x j := sub_pos.mpr hz
  have hreal_id : ∀ n : ℕ,
      (1 - ∑ j : Fin d, x j) * ∑ α ∈ finsetLengthLe d n, c α * ∏ j : Fin d, x j ^ α j =
        1 - ∑ α ∈ finsetLengthIoc d n, b α * ∏ j : Fin d, x j ^ α j
          - ∑ α ∈ finsetLengthEq d (n + 1),
              (∏ j : Fin d, x j ^ α j) * ∑ β ∈ multiIndexPreds α, c β := fun n ↦ by
    have h := sum_le_length_mul_one_sub_sum_aux hc0
      (fun hne ↦ eq_multiIndexKaluzaRatio_mul_sum_preds hc_pos hne) n x
    have hmid : ∑ α ∈ finsetLengthIoc d n,
        (1 - multiIndexKaluzaRatio c α) * (∏ j : Fin d, x j ^ α j) *
          ∑ β ∈ multiIndexPreds α, c β =
        ∑ α ∈ finsetLengthIoc d n, b α * ∏ j : Fin d, x j ^ α j :=
      Finset.sum_congr rfl fun α hα ↦ by
        simp only [b, multiIndexDeBrangesCoeff_of_ne_zero c (mem_finsetLengthIoc_iff.mp hα).1]; ring
    rwa [hmid] at h
  have hbd_nn : ∀ N : ℕ, 0 ≤ ∑ α ∈ finsetLengthEq d (N + 1),
      (∏ j : Fin d, x j ^ α j) * ∑ β ∈ multiIndexPreds α, c β := fun _ ↦
    Finset.sum_nonneg fun α _ ↦ mul_nonneg (hpow_nn α) (Finset.sum_nonneg fun β _ ↦ (hc_pos β).le)
  have hc_le_bound : ∀ F : Finset (Fin d → ℕ),
      ∑ α ∈ F, c α * ∏ j : Fin d, x j ^ α j ≤ (1 - ∑ j : Fin d, x j)⁻¹ := fun F ↦ by
    let N := F.sup (fun α ↦ ∑ j : Fin d, α j)
    have h1 := sum_le_finsetLengthLe_sup (fun α ↦ mul_nonneg (hc_pos α).le (hpow_nn α)) F
    have hb_sum_nn : 0 ≤ ∑ α ∈ finsetLengthIoc d N, b α * ∏ j : Fin d, x j ^ α j :=
      Finset.sum_nonneg fun α _ ↦ mul_nonneg (hb_nn α) (hpow_nn α)
    have h2 : ∑ α ∈ finsetLengthLe d N, c α * ∏ j : Fin d, x j ^ α j ≤
        (1 - ∑ j : Fin d, x j)⁻¹ * 1 :=
      (le_inv_mul_iff₀ h1mx_pos).mpr (by linarith [hreal_id N, hbd_nn N])
    simpa only [mul_one] using h1.trans h2
  have hc_sum_real := summable_of_sum_le (fun α ↦ mul_nonneg (hc_pos α).le (hpow_nn α)) hc_le_bound
  have hc_tsum_le := hc_sum_real.tsum_le_of_sum_le hc_le_bound
  have hb_sum_real : Summable (fun α : Fin d → ℕ ↦ b α * ∏ j : Fin d, x j ^ α j) := by
    refine summable_of_sum_le (fun α ↦ mul_nonneg (hb_nn α) (hpow_nn α)) (c := 1) fun F ↦ ?_
    let N := F.sup (fun α ↦ ∑ j : Fin d, α j)
    have h1 := sum_le_finsetLengthLe_sup (fun α ↦ mul_nonneg (hb_nn α) (hpow_nn α)) F
    have heq_ioc : ∑ α ∈ finsetLengthLe d N, b α * ∏ j : Fin d, x j ^ α j =
        ∑ α ∈ finsetLengthIoc d N, b α * ∏ j : Fin d, x j ^ α j := by
      rw [← Finset.add_sum_erase _ _ (by simp : (0 : Fin d → ℕ) ∈ finsetLengthLe d N),
        ← finsetLengthIoc_def]; simp [b]
    have hL_nn : 0 ≤ (1 - ∑ j : Fin d, x j) *
        ∑ α ∈ finsetLengthLe d N, c α * ∏ j : Fin d, x j ^ α j :=
      mul_nonneg h1mx_pos.le (Finset.sum_nonneg fun α _ ↦ mul_nonneg (hc_pos α).le (hpow_nn α))
    linarith [hreal_id N, hbd_nn N]
  have hc_sum_C := Summable.of_norm (hc_sum_real.congr fun α ↦
    (norm_ofReal_mul_multiIndexPow (fun β ↦ (hc_pos β).le) z α).symm)
  have hb_sum_C := Summable.of_norm (hb_sum_real.congr fun α ↦
    (norm_ofReal_mul_multiIndexPow hb_nn z α).symm)
  have hb_partial_eq : ∀ n : ℕ,
      ∑ α ∈ finsetLengthIoc d n, ((1 - multiIndexKaluzaRatio c α : ℝ) : ℂ) *
        multiIndexPow z α * ∑ β ∈ multiIndexPreds α, (c β : ℂ) =
      ∑ α ∈ finsetLengthLe d n, (b α : ℂ) * multiIndexPow z α := fun n ↦ by
    rw [← Finset.add_sum_erase _ _ (by simp : (0 : Fin d → ℕ) ∈ finsetLengthLe d n),
      ← finsetLengthIoc_def]
    simp only [b, multiIndexDeBrangesCoeff_zero, ofReal_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [multiIndexDeBrangesCoeff_of_ne_zero c (mem_finsetLengthIoc_iff.mp hα).1,
      ofReal_mul, ofReal_sum]; ring
  have hslice_sum : Summable (fun n : ℕ ↦ ∑ α ∈ finsetLengthEq d n,
      c α * ∏ j : Fin d, x j ^ α j) := by
    have hsig : Summable (fun p : Σ n : ℕ, {α : Fin d → ℕ // α ∈ finsetLengthEq d n} ↦
        c p.2.1 * ∏ j : Fin d, x j ^ p.2.1 j) :=
      (sigmaFinsetLengthEqEquiv d).summable_iff.mpr hc_sum_real
    have h := ((summable_sigma_of_nonneg (fun p : Σ n : ℕ, {α : Fin d → ℕ //
        α ∈ finsetLengthEq d n} ↦ mul_nonneg (hc_pos p.2.1).le (hpow_nn p.2.1))).mp hsig).2
    refine h.congr fun n ↦ ?_
    rw [tsum_fintype, Finset.univ_eq_attach]
    exact Finset.sum_attach (finsetLengthEq d n) (fun α ↦ c α * ∏ j : Fin d, x j ^ α j)
  have hbd_lim : Filter.Tendsto (fun n ↦ ∑ α ∈ finsetLengthEq d (n + 1),
      multiIndexPow z α * ∑ β ∈ multiIndexPreds α, (c β : ℂ)) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa [mul_zero] using hslice_sum.tendsto_atTop_zero.const_mul (∑ j : Fin d, x j))
    rw [← sum_finsetLengthEq_succ_preds c x n]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
    rw [norm_mul, norm_multiIndexPow]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦ ?_))
      (hpow_nn α)
    rw [norm_real, norm_of_nonneg (hc_pos β).le]
  have hLHS_lim := (tendsto_sum_finsetLengthLe_tsum hc_sum_C).const_mul (1 - ∑ j : Fin d, z j)
  have hRHS_lim : Filter.Tendsto (fun n ↦
      1 - ∑ α ∈ finsetLengthIoc d n, ((1 - multiIndexKaluzaRatio c α : ℝ) : ℂ) *
            multiIndexPow z α * ∑ β ∈ multiIndexPreds α, (c β : ℂ)
        - ∑ α ∈ finsetLengthEq d (n + 1),
            multiIndexPow z α * ∑ β ∈ multiIndexPreds α, (c β : ℂ)) Filter.atTop
      (nhds (1 - ∑' α : Fin d → ℕ, (b α : ℂ) * multiIndexPow z α - 0)) := by
    simp_rw [hb_partial_eq]
    exact (tendsto_const_nhds.sub (tendsto_sum_finsetLengthLe_tsum hb_sum_C)).sub hbd_lim
  have hlim_eq : (1 - ∑ j : Fin d, z j) * ∑' α : Fin d → ℕ, (c α : ℂ) * multiIndexPow z α =
      1 - ∑' α : Fin d → ℕ, (b α : ℂ) * multiIndexPow z α := by
    have heq_fun : (fun n ↦ (1 - ∑ j : Fin d, z j) *
        ∑ α ∈ finsetLengthLe d n, (c α : ℂ) * multiIndexPow z α) = _ :=
      funext fun n ↦ sum_le_length_mul_one_sub_sum hc0 hc_pos n z
    rw [heq_fun] at hLHS_lim
    simpa [sub_zero] using tendsto_nhds_unique hLHS_lim hRHS_lim
  have hdiv := (eq_div_iff (one_sub_sum_ne_zero_of_mem_l1UnitBall hz)).mpr
    (by rw [mul_comm, hlim_eq])
  have hsub_tsum : ∑' α : {α : Fin d → ℕ // α ≠ 0}, (b α.1 : ℂ) * multiIndexPow z α.1 =
      ∑' α : Fin d → ℕ, (b α : ℂ) * multiIndexPow z α := by
    refine tsum_subtype_eq_of_support_subset
      (f := fun α : Fin d → ℕ ↦ (b α : ℂ) * multiIndexPow z α)
      (s := {α : Fin d → ℕ | α ≠ 0}) fun α hα h0 ↦ ?_
    subst h0; simp [b] at hα
  exact ⟨hc_sum_real, hc_sum_C, hc_tsum_le, hb_sum_real, hb_sum_C, hdiv, hsub_tsum⟩

/-- **Coefficient recovery from de Branges--Rovnyak coefficients**: given nonnegative $b_\alpha$
whose series $\sum_\alpha b_\alpha |z|^\alpha$ converges at $z \in \mathbb{B}_d^{\ell_1}$, the
multinomial convolution coefficients
$c_\alpha = \frac{|\alpha|!}{\alpha!} -
\sum_{\beta \le \alpha} \frac{|\alpha-\beta|!}{(\alpha-\beta)!} b_\beta$
yield a convergent power series satisfying
$\sum_\alpha c_\alpha z^\alpha = (1 - \sum_\alpha b_\alpha z^\alpha) / (1 - \sum_j z_j)$. -/
theorem coeff_from_deBranges_coeff {d : ℕ} {b : (Fin d → ℕ) → ℝ} (hb_nonneg : ∀ α, 0 ≤ b α)
    {z : Fin d → ℂ} (hz : z ∈ l1UnitBall d)
    (hb_sum : Summable (fun α : Fin d → ℕ ↦ b α * ∏ j : Fin d, ‖z j‖ ^ α j)) :
    let c : (Fin d → ℕ) → ℝ := fun α ↦
      (multiIndexMultinomial α : ℝ) -
        ∑ β ∈ Finset.Iic α, (multiIndexMultinomial (α - β) : ℝ) * b β
    Summable (fun α : Fin d → ℕ ↦ (c α : ℂ) * multiIndexPow z α) ∧
      ∑' α : Fin d → ℕ, (c α : ℂ) * multiIndexPow z α =
        (1 - ∑' α : Fin d → ℕ, (b α : ℂ) * multiIndexPow z α) / (1 - ∑ j : Fin d, z j) := by
  intro c
  have hD_norm := (summable_multiIndexMultinomial_mul_norm hz).congr fun α ↦
    (by rw [norm_mul, norm_multiIndexPow, norm_natCast] :
      ‖(multiIndexMultinomial α : ℂ) * multiIndexPow z α‖ = _).symm
  have hB_norm := hb_sum.congr fun α ↦ (norm_ofReal_mul_multiIndexPow hb_nonneg z α).symm
  have hconv := tsum_mul_tsum_conv_fin hD_norm hB_norm
  have hterm : ∀ α : Fin d → ℕ,
      ∑ β ∈ Finset.Iic α, ((multiIndexMultinomial (α - β) : ℂ) * multiIndexPow z (α - β)) *
        ((b β : ℂ) * multiIndexPow z β) =
      ((∑ β ∈ Finset.Iic α, (multiIndexMultinomial (α - β) : ℝ) * b β : ℝ) : ℂ) *
        multiIndexPow z α := fun α ↦ by
    simp only [multiIndexPow_def]
    rw [sum_Iic_mul_prod_pow (fun β ↦ (multiIndexMultinomial β : ℂ)) (fun β ↦ (b β : ℂ)) z α]
    simp only [ofReal_sum, ofReal_mul, ofReal_natCast]
  have hDB_sum := hconv.1.of_norm.congr hterm
  have hc_fun : (fun α : Fin d → ℕ ↦ (c α : ℂ) * multiIndexPow z α) =
      fun α ↦ (multiIndexMultinomial α : ℂ) * multiIndexPow z α -
        ((∑ β ∈ Finset.Iic α, (multiIndexMultinomial (α - β) : ℝ) * b β : ℝ) : ℂ) *
          multiIndexPow z α := funext fun α ↦ by
    simp only [c, ofReal_sub, ofReal_natCast, sub_mul]
  rw [hc_fun]
  have hD_sum := summable_multiIndexMultinomial_mul_pow hz
  refine ⟨hD_sum.sub hDB_sum, ?_⟩
  rw [hD_sum.tsum_sub hDB_sum, ← tsum_congr hterm, ← hconv.2,
    tsum_multiIndexMultinomial_mul_pow hz, div_eq_inv_mul]
  ring

end PartialSumAndDeBranges

/-! ### Section 5: First and Second Multivariable Kaluza Theorems and Product Criterion -/

section MultivariableKaluzaTheorems

/-- **First multivariable Kaluza theorem**: if $c_0 = 1$, $c_\alpha > 0$, and the predecessor ratio
$r_\alpha = c_\alpha / \sum_{\beta \in P_\alpha} c_\beta$ ($r_0 = 0$) is coordinatewise monotone
and bounded above by $1$, then $q = \mathrm{multiIndexRenewalCoeff}(c)$ satisfies $q_0 = 0$,
$q_\gamma \ge 0$, and on the entire $\ell_1$-unit ball $\mathbb{B}_d^{\ell_1}$ both series
converge absolutely with $\sum_\gamma q_\gamma |z|^\gamma < 1$ and
$$\sum_{\alpha \in \mathbb{N}^d} c_\alpha z^\alpha
  = \left(1 - \sum_{\gamma \in \mathbb{N}^d} q_\gamma z^\gamma\right)^{-1}.$$ -/
theorem mvKaluza_of_ratio_monotone {d : ℕ} {c : (Fin d → ℕ) → ℝ} (hc0 : c 0 = 1)
    (hc_pos : ∀ α, 0 < c α) (hmono : Monotone (multiIndexKaluzaRatio c))
    (hle : ∀ α, multiIndexKaluzaRatio c α ≤ 1) :
    multiIndexRenewalCoeff c 0 = 0 ∧
    (∀ γ : Fin d → ℕ, 0 ≤ multiIndexRenewalCoeff c γ) ∧
    ∀ z ∈ l1UnitBall d,
      Summable (fun α : Fin d → ℕ ↦ (c α : ℂ) * multiIndexPow z α) ∧
      Summable (fun γ : Fin d → ℕ ↦ multiIndexRenewalCoeff c γ * ∏ j : Fin d, ‖z j‖ ^ γ j) ∧
      Summable (fun γ : Fin d → ℕ ↦ (multiIndexRenewalCoeff c γ : ℂ) * multiIndexPow z γ) ∧
      (∑' γ : Fin d → ℕ, multiIndexRenewalCoeff c γ * ∏ j : Fin d, ‖z j‖ ^ γ j) < 1 ∧
      1 - ∑' γ : Fin d → ℕ, (multiIndexRenewalCoeff c γ : ℂ) * multiIndexPow z γ ≠ 0 ∧
      ∑' α : Fin d → ℕ, (c α : ℂ) * multiIndexPow z α =
        (1 - ∑' γ : Fin d → ℕ, (multiIndexRenewalCoeff c γ : ℂ) * multiIndexPow z γ)⁻¹ := by
  have hq_nn : ∀ γ : Fin d → ℕ, 0 ≤ multiIndexRenewalCoeff c γ := fun γ ↦ by
    rw [multiIndexRenewalCoeff_def]
    refine StronglyGradedMonoid.renewalSolution_nonneg_fin_pi hc0 hc_pos (fun α β hαβ ↦ ?_) γ
    rw [← multiIndexKaluzaRatio_eq_kaluzaRatio, ← multiIndexKaluzaRatio_eq_kaluzaRatio]
    exact hmono hαβ
  refine ⟨multiIndexRenewalCoeff_zero c, hq_nn, fun z hz ↦ ?_⟩
  exact tsum_multiIndexPow_eq_inv_of_renewal_nonneg hc0 (fun α ↦ (hc_pos α).le) hq_nn
    (summable_and_eq_div_of_kaluzaRatio_le_one hc0 hc_pos hle hz).1

/-- Existential formulation of the first multivariable Kaluza theorem. -/
theorem exists_mvKaluza_of_ratio_monotone {d : ℕ} {c : (Fin d → ℕ) → ℝ} (hc0 : c 0 = 1)
    (hc_pos : ∀ α, 0 < c α) (hmono : Monotone (multiIndexKaluzaRatio c))
    (hle : ∀ α, multiIndexKaluzaRatio c α ≤ 1) :
    ∃ q : (Fin d → ℕ) → ℝ, q 0 = 0 ∧ (∀ γ : Fin d → ℕ, 0 ≤ q γ) ∧
      ∀ z ∈ l1UnitBall d,
        Summable (fun α : Fin d → ℕ ↦ (c α : ℂ) * multiIndexPow z α) ∧
        Summable (fun γ : Fin d → ℕ ↦ (q γ : ℂ) * multiIndexPow z γ) ∧
        1 - ∑' γ : Fin d → ℕ, (q γ : ℂ) * multiIndexPow z γ ≠ 0 ∧
        ∑' α : Fin d → ℕ, (c α : ℂ) * multiIndexPow z α =
          (1 - ∑' γ : Fin d → ℕ, (q γ : ℂ) * multiIndexPow z γ)⁻¹ := by
  obtain ⟨hq0, hqnn, hball⟩ := mvKaluza_of_ratio_monotone hc0 hc_pos hmono hle
  refine ⟨multiIndexRenewalCoeff c, hq0, hqnn, fun z hz ↦ ?_⟩
  obtain ⟨h1, _, h3, _, h5, h6⟩ := hball z hz
  exact ⟨h1, h3, h5, h6⟩

/-- **Second multivariable Kaluza theorem**: if $c_0 = 1$, $0 < c_\alpha \le |\alpha|! / \alpha!$,
and $c$ satisfies the multinomial four-point ratio inequality for all $\alpha \in \mathbb{N}^d$ and
$i, j \in \mathrm{Fin}\,d$, then $q = \mathrm{multiIndexRenewalCoeff}(c)$ satisfies $q_0 = 0$,
$q_\gamma \ge 0$, and on the entire $\ell_1$-unit ball $\mathbb{B}_d^{\ell_1}$ both series
converge absolutely with $\sum_\gamma q_\gamma |z|^\gamma < 1$ and
$$\sum_{\alpha \in \mathbb{N}^d} c_\alpha z^\alpha
  = \left(1 - \sum_{\gamma \in \mathbb{N}^d} q_\gamma z^\gamma\right)^{-1}.$$ -/
theorem mvKaluza_of_ratio_ineq {d : ℕ} {c : (Fin d → ℕ) → ℝ} (hc0 : c 0 = 1)
    (hc_pos : ∀ α, 0 < c α) (hle : ∀ α, c α ≤ (multiIndexMultinomial α : ℝ))
    (hineq : ∀ (α : Fin d → ℕ) (i j : Fin d),
      (c (α + Pi.single i 1) * c (α + Pi.single j 1)) /
        (c α * c (α + Pi.single i 1 + Pi.single j 1)) ≤
      if i ≠ j then
        ((∑ k : Fin d, (α k : ℝ)) + 1) / ((∑ k : Fin d, (α k : ℝ)) + 2)
      else
        (((∑ k : Fin d, (α k : ℝ)) + 1) * ((α i : ℝ) + 2)) /
          (((∑ k : Fin d, (α k : ℝ)) + 2) * ((α i : ℝ) + 1))) :
    multiIndexRenewalCoeff c 0 = 0 ∧
    (∀ γ : Fin d → ℕ, 0 ≤ multiIndexRenewalCoeff c γ) ∧
    ∀ z ∈ l1UnitBall d,
      Summable (fun α : Fin d → ℕ ↦ (c α : ℂ) * multiIndexPow z α) ∧
      Summable (fun γ : Fin d → ℕ ↦ multiIndexRenewalCoeff c γ * ∏ j : Fin d, ‖z j‖ ^ γ j) ∧
      Summable (fun γ : Fin d → ℕ ↦ (multiIndexRenewalCoeff c γ : ℂ) * multiIndexPow z γ) ∧
      (∑' γ : Fin d → ℕ, multiIndexRenewalCoeff c γ * ∏ j : Fin d, ‖z j‖ ^ γ j) < 1 ∧
      1 - ∑' γ : Fin d → ℕ, (multiIndexRenewalCoeff c γ : ℂ) * multiIndexPow z γ ≠ 0 ∧
      ∑' α : Fin d → ℕ, (c α : ℂ) * multiIndexPow z α =
        (1 - ∑' γ : Fin d → ℕ, (multiIndexRenewalCoeff c γ : ℂ) * multiIndexPow z γ)⁻¹ := by
  have hq_nn : ∀ γ : Fin d → ℕ, 0 ≤ multiIndexRenewalCoeff c γ := fun γ ↦ by
    rw [multiIndexRenewalCoeff_def]
    refine StronglyGradedMonoid.renewalSolution_nonneg_of_fiberCard_ineq_of_finite_gradeOne
      (c := c ∘ Multiplicative.toAdd) (by simpa using hc0)
      (fun α ↦ hc_pos (Multiplicative.toAdd α)) (fun x β y hx hy ↦ ?_) (Multiplicative.ofAdd γ)
    obtain ⟨i, rfl⟩ := (StronglyGradedMonoid.length_multiplicative_fin_eq_one_iff x).mp hx
    obtain ⟨j, rfl⟩ := (StronglyGradedMonoid.length_multiplicative_fin_eq_one_iff y).mp hy
    let α := Multiplicative.toAdd β
    have hxβ : Multiplicative.toAdd (StronglyGradedMonoid.stdBasisFin i * β) =
        α + Pi.single i 1 := by simp [α, add_comm]
    have hβy : Multiplicative.toAdd (β * StronglyGradedMonoid.stdBasisFin j) =
        α + Pi.single j 1 := by simp [α]
    have hxβy : Multiplicative.toAdd
        (StronglyGradedMonoid.stdBasisFin i * β * StronglyGradedMonoid.stdBasisFin j) =
        α + Pi.single i 1 + Pi.single j 1 := by
      simp [α, add_comm]
    simp only [Function.comp_apply,
      StronglyGradedMonoid.fiberCard_multiplicative_fin_eq_multinomial, hxβ, hβy, hxβy]
    change (c (α + Pi.single i 1) * c (α + Pi.single j 1)) /
        (c α * c (α + Pi.single i 1 + Pi.single j 1)) ≤
      ((multiIndexMultinomial (α + Pi.single i 1) : ℝ) *
          (multiIndexMultinomial (α + Pi.single j 1) : ℝ)) /
        ((multiIndexMultinomial α : ℝ) *
          (multiIndexMultinomial (α + Pi.single i 1 + Pi.single j 1) : ℝ))
    rw [multiIndexMultinomial_four_point_ratio α i j]
    exact hineq α i j
  refine ⟨multiIndexRenewalCoeff_zero c, hq_nn, fun z hz ↦ ?_⟩
  have hcsum : Summable (fun α : Fin d → ℕ ↦ c α * ∏ j : Fin d, ‖z j‖ ^ α j) :=
    (summable_multiIndexMultinomial_mul_norm hz).of_nonneg_of_le
      (fun α ↦ mul_nonneg (hc_pos α).le (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _))
      (fun α ↦ mul_le_mul_of_nonneg_right (hle α)
        (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _))
  exact tsum_multiIndexPow_eq_inv_of_renewal_nonneg hc0 (fun α ↦ (hc_pos α).le) hq_nn hcsum

/-- Existential formulation of the second multivariable Kaluza theorem. -/
theorem exists_mvKaluza_of_ratio_ineq {d : ℕ} {c : (Fin d → ℕ) → ℝ} (hc0 : c 0 = 1)
    (hc_pos : ∀ α, 0 < c α) (hle : ∀ α, c α ≤ (multiIndexMultinomial α : ℝ))
    (hineq : ∀ (α : Fin d → ℕ) (i j : Fin d),
      (c (α + Pi.single i 1) * c (α + Pi.single j 1)) /
        (c α * c (α + Pi.single i 1 + Pi.single j 1)) ≤
      if i ≠ j then
        ((∑ k : Fin d, (α k : ℝ)) + 1) / ((∑ k : Fin d, (α k : ℝ)) + 2)
      else
        (((∑ k : Fin d, (α k : ℝ)) + 1) * ((α i : ℝ) + 2)) /
          (((∑ k : Fin d, (α k : ℝ)) + 2) * ((α i : ℝ) + 1))) :
    ∃ q : (Fin d → ℕ) → ℝ, q 0 = 0 ∧ (∀ γ : Fin d → ℕ, 0 ≤ q γ) ∧
      ∀ z ∈ l1UnitBall d,
        Summable (fun α : Fin d → ℕ ↦ (c α : ℂ) * multiIndexPow z α) ∧
        Summable (fun γ : Fin d → ℕ ↦ (q γ : ℂ) * multiIndexPow z γ) ∧
        1 - ∑' γ : Fin d → ℕ, (q γ : ℂ) * multiIndexPow z γ ≠ 0 ∧
        ∑' α : Fin d → ℕ, (c α : ℂ) * multiIndexPow z α =
          (1 - ∑' γ : Fin d → ℕ, (q γ : ℂ) * multiIndexPow z γ)⁻¹ := by
  obtain ⟨hq0, hqnn, hball⟩ := mvKaluza_of_ratio_ineq hc0 hc_pos hle hineq
  refine ⟨multiIndexRenewalCoeff c, hq0, hqnn, fun z hz ↦ ?_⟩
  obtain ⟨h1, _, h3, _, h5, h6⟩ := hball z hz
  exact ⟨h1, h3, h5, h6⟩

/-- **Product-of-Kaluza-sequences criterion (hypotheses)**: if $s_1, \dots, s_d$ are
one-dimensional Kaluza sequences with ratio bound $1$, then
$c_\alpha = \frac{|\alpha|!}{\alpha!} \prod_{i=1}^d s_{i, \alpha_i}$ satisfies all hypotheses of
the second multivariable Kaluza theorem (with equality in the off-diagonal case $i \ne j$). -/
theorem mvKaluza_prod_isKaluzaSeq_hyp {d : ℕ} {s : Fin d → ℕ → ℝ}
    (hs : ∀ i : Fin d, PaperLib.Real.IsKaluzaSeq 1 (s i)) :
    let c : (Fin d → ℕ) → ℝ := fun α ↦
      (multiIndexMultinomial α : ℝ) * ∏ i : Fin d, s i (α i)
    c 0 = 1 ∧ (∀ α : Fin d → ℕ, 0 < c α) ∧
      (∀ α : Fin d → ℕ, c α ≤ (multiIndexMultinomial α : ℝ)) ∧
      ∀ (α : Fin d → ℕ) (i j : Fin d),
        (c (α + Pi.single i 1) * c (α + Pi.single j 1)) /
          (c α * c (α + Pi.single i 1 + Pi.single j 1)) ≤
        if i ≠ j then
          ((∑ k : Fin d, (α k : ℝ)) + 1) / ((∑ k : Fin d, (α k : ℝ)) + 2)
        else
          (((∑ k : Fin d, (α k : ℝ)) + 1) * ((α i : ℝ) + 2)) /
            (((∑ k : Fin d, (α k : ℝ)) + 2) * ((α i : ℝ) + 1)) := by
  intro c
  have hP_pos : ∀ α : Fin d → ℕ, 0 < ∏ k : Fin d, s k (α k) :=
    fun α ↦ Finset.prod_pos fun k _ ↦ (hs k).pos (α k)
  have hP_step : ∀ (α : Fin d → ℕ) (i : Fin d),
      (∏ k : Fin d, s k ((α + Pi.single i 1 : Fin d → ℕ) k)) / (∏ k : Fin d, s k (α k)) =
        s i (α i + 1) / s i (α i) := fun α i ↦ by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun k ↦ s k (α k)) (Finset.mem_univ i)]
    have hrest : ∏ k ∈ Finset.univ.erase i, s k ((α + Pi.single i 1 : Fin d → ℕ) k) =
        ∏ k ∈ Finset.univ.erase i, s k (α k) :=
      Finset.prod_congr rfl fun k hk ↦ by simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk)]
    rw [hrest, Pi.add_apply, Pi.single_eq_same,
      mul_div_mul_right _ _ (Finset.prod_pos fun k _ ↦ (hs k).pos (α k)).ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [c, multiIndexMultinomial_zero, Nat.cast_one, one_mul, Pi.zero_apply]
    exact Finset.prod_eq_one fun i _ ↦ (hs i).zero_eq_one
  · exact fun α ↦ mul_pos (Nat.cast_pos.mpr (multiIndexMultinomial_pos α)) (hP_pos α)
  · intro α
    have hprod_le : ∏ k : Fin d, s k (α k) ≤ 1 :=
      Finset.prod_le_one₀ (fun k _ ↦ ((hs k).pos (α k)).le)
        (fun k _ ↦ by simpa using (hs k).le_pow (α k))
    simpa only [c, mul_one] using
      mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg (multiIndexMultinomial α))
  · intro α i j
    have hcomm : α + (Pi.single i 1 : Fin d → ℕ) + Pi.single j 1 =
        α + Pi.single j 1 + Pi.single i 1 := by
      rw [add_assoc, add_comm (Pi.single i 1 : Fin d → ℕ), ← add_assoc]
    have hfactor : (c (α + Pi.single i 1) * c (α + Pi.single j 1)) /
          (c α * c (α + Pi.single i 1 + Pi.single j 1)) =
        (((multiIndexMultinomial (α + Pi.single i 1) : ℝ) *
            (multiIndexMultinomial (α + Pi.single j 1) : ℝ)) /
          ((multiIndexMultinomial α : ℝ) *
            (multiIndexMultinomial (α + Pi.single i 1 + Pi.single j 1) : ℝ))) *
        (((∏ k : Fin d, s k ((α + Pi.single i 1 : Fin d → ℕ) k)) / (∏ k : Fin d, s k (α k))) /
          ((∏ k : Fin d, s k ((α + Pi.single j 1 + Pi.single i 1 : Fin d → ℕ) k)) /
            (∏ k : Fin d, s k ((α + Pi.single j 1 : Fin d → ℕ) k)))) := by
      have : (multiIndexMultinomial α : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (multiIndexMultinomial_pos α)).ne'
      have : (multiIndexMultinomial (α + Pi.single i 1 + Pi.single j 1) : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (multiIndexMultinomial_pos _)).ne'
      have := (hP_pos α).ne'
      have := (hP_pos (α + Pi.single j 1)).ne'
      have := (hP_pos (α + Pi.single i 1 + Pi.single j 1)).ne'
      simp only [c]; rw [← hcomm]; field_simp
    rw [hfactor, hP_step α i, hP_step (α + Pi.single j 1) i,
      multiIndexMultinomial_four_point_ratio α i j]
    have hN_nn : (0 : ℝ) ≤ if i ≠ j then
        ((∑ k : Fin d, (α k : ℝ)) + 1) / ((∑ k : Fin d, (α k : ℝ)) + 2)
      else
        (((∑ k : Fin d, (α k : ℝ)) + 1) * ((α i : ℝ) + 2)) /
          (((∑ k : Fin d, (α k : ℝ)) + 2) * ((α i : ℝ) + 1)) := by split_ifs <;> positivity
    suffices hratio_le :
        (s i (α i + 1) / s i (α i)) /
          (s i ((α + Pi.single j 1 : Fin d → ℕ) i + 1) /
            s i ((α + Pi.single j 1 : Fin d → ℕ) i)) ≤ 1 by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hratio_le hN_nn
    by_cases hij : i = j
    · subst hij
      have hcoord : (α + Pi.single i 1 : Fin d → ℕ) i = α i + 1 := by simp
      rw [hcoord, div_le_one (div_pos ((hs i).pos _) ((hs i).pos _)),
        div_le_div_iff₀ ((hs i).pos _) ((hs i).pos _)]
      simpa [sq, mul_comm] using (hs i).sq_le_mul (α i)
    · have hcoord : (α + Pi.single j 1 : Fin d → ℕ) i = α i := by simp [Pi.single_eq_of_ne hij]
      rw [hcoord, div_self (div_pos ((hs i).pos _) ((hs i).pos _)).ne']

/-- **Product-of-Kaluza-sequences criterion (full conclusion)**: for any $d$-tuple of
one-dimensional Kaluza sequences $s_i$ with ratio bound $1$, the multinomial-weighted product
$c_\alpha = \frac{|\alpha|!}{\alpha!} \prod_i s_{i, \alpha_i}$ has nonnegative renewal
coefficients $q = \mathrm{multiIndexRenewalCoeff}(c)$ and satisfies
$\sum_\alpha c_\alpha z^\alpha = (1 - \sum_\gamma q_\gamma z^\gamma)^{-1}$ on
$\mathbb{B}_d^{\ell_1}$. -/
theorem mvKaluza_prod_isKaluzaSeq {d : ℕ} {s : Fin d → ℕ → ℝ}
    (hs : ∀ i : Fin d, PaperLib.Real.IsKaluzaSeq 1 (s i)) :
    let c : (Fin d → ℕ) → ℝ := fun α ↦
      (multiIndexMultinomial α : ℝ) * ∏ i : Fin d, s i (α i)
    multiIndexRenewalCoeff c 0 = 0 ∧
    (∀ γ : Fin d → ℕ, 0 ≤ multiIndexRenewalCoeff c γ) ∧
    ∀ z ∈ l1UnitBall d,
      Summable (fun α : Fin d → ℕ ↦ (c α : ℂ) * multiIndexPow z α) ∧
      Summable (fun γ : Fin d → ℕ ↦ multiIndexRenewalCoeff c γ * ∏ j : Fin d, ‖z j‖ ^ γ j) ∧
      Summable (fun γ : Fin d → ℕ ↦ (multiIndexRenewalCoeff c γ : ℂ) * multiIndexPow z γ) ∧
      (∑' γ : Fin d → ℕ, multiIndexRenewalCoeff c γ * ∏ j : Fin d, ‖z j‖ ^ γ j) < 1 ∧
      1 - ∑' γ : Fin d → ℕ, (multiIndexRenewalCoeff c γ : ℂ) * multiIndexPow z γ ≠ 0 ∧
      ∑' α : Fin d → ℕ, (c α : ℂ) * multiIndexPow z α =
        (1 - ∑' γ : Fin d → ℕ, (multiIndexRenewalCoeff c γ : ℂ) * multiIndexPow z γ)⁻¹ := by
  obtain ⟨hc0, hcpos, hle, hineq⟩ := mvKaluza_prod_isKaluzaSeq_hyp hs
  exact mvKaluza_of_ratio_ineq hc0 hcpos hle hineq

end MultivariableKaluzaTheorems

end PaperLib.Complex

/-! ### Section 6: Reproducing Kernel Bridges on the Euclidean Unit Ball $\mathbb{B}_d$ -/

namespace PaperLib.RKHS

section MultivariableKaluzaKernels

private theorem hadamard_mem_l1UnitBall {d : ℕ} {z w : EuclideanSpace ℂ (Fin d)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1)
    (hw : w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    (fun j : Fin d ↦ z j * star (w j)) ∈ PaperLib.Complex.l1UnitBall d :=
  PaperLib.Complex.mem_l1UnitBall_iff.mpr (sum_norm_mul_star_lt_one hz hw)

private theorem prod_norm_mul_star_self_pow {d : ℕ} (z : EuclideanSpace ℂ (Fin d))
    (α : Fin d → ℕ) :
    ∏ j : Fin d, ‖z j * star (z j)‖ ^ α j = ∏ j : Fin d, ‖z j‖ ^ (2 * α j) :=
  Finset.prod_congr rfl fun j _ ↦ by rw [norm_mul, norm_star, ← sq, ← pow_mul]

private theorem isNormalizedCompleteNPKernel_of_l1UnitBall_inv {d : ℕ}
    {c q : (Fin d → ℕ) → ℝ} (hq0 : q 0 = 0) (hqnn : ∀ γ, 0 ≤ q γ)
    (hball : ∀ u ∈ PaperLib.Complex.l1UnitBall d,
      Summable (fun γ : Fin d → ℕ ↦ q γ * ∏ j : Fin d, ‖u j‖ ^ γ j) ∧
      (∑' γ : Fin d → ℕ, q γ * ∏ j : Fin d, ‖u j‖ ^ γ j) < 1 ∧
      ∑' α : Fin d → ℕ, (c α : ℂ) * PaperLib.Complex.multiIndexPow u α =
        (1 - ∑' γ : Fin d → ℕ, (q γ : ℂ) * PaperLib.Complex.multiIndexPow u γ)⁻¹) :
    IsNormalizedCompleteNPKernel ⟨0, Metric.mem_ball_self zero_lt_one⟩
      (diagonalMonomialKernel c) := by
  refine isNormalizedCompleteNPKernel_of_eq_inv_one_sub_tsum hq0 hqnn
    (fun z hz ↦ (hball _ (hadamard_mem_l1UnitBall hz hz)).1.congr fun γ ↦ by
      rw [prod_norm_mul_star_self_pow])
    (fun z hz ↦ ?_) (fun z w ↦ ?_)
  · have hlt := (hball _ (hadamard_mem_l1UnitBall hz hz)).2.1
    have heq : (∑' γ : Fin d → ℕ, q γ * ∏ j : Fin d, ‖z j * star (z j)‖ ^ γ j) =
        ∑' γ : Fin d → ℕ, q γ * ∏ j : Fin d, ‖z j‖ ^ (2 * γ j) :=
      tsum_congr fun γ ↦ by rw [prod_norm_mul_star_self_pow]
    rwa [← heq]
  · rw [diagonalMonomialKernel_apply]
    simpa only [PaperLib.Complex.multiIndexPow_def] using
      (hball _ (hadamard_mem_l1UnitBall z.2 w.2)).2.2

/-- **de Branges--Rovnyak criterion from bounded Kaluza ratios**: if $c_0 = 1$, $c_\alpha > 0$,
and `PaperLib.Complex.multiIndexKaluzaRatio c α ≤ 1` for all $\alpha$, then
`diagonalMonomialKernel c` is a normalized de Branges--Rovnyak kernel on $\mathbb{B}_d$. -/
theorem isNormalizedDeBrangesRovnyakKernel_of_mvKaluza_ratio_le_one {d : ℕ}
    {c : (Fin d → ℕ) → ℝ} (hc0 : c 0 = 1) (hc_pos : ∀ α, 0 < c α)
    (hle : ∀ α, PaperLib.Complex.multiIndexKaluzaRatio c α ≤ 1) :
    IsNormalizedDeBrangesRovnyakKernel d (diagonalMonomialKernel c) := by
  refine isNormalizedDeBrangesRovnyakKernel_of_eq_div_one_sub_inner
    (b := PaperLib.Complex.multiIndexDeBrangesCoeff c)
    (posSemidef_diagonalMonomialKernel (fun α ↦ (hc_pos α).le)
      (fun z hz ↦ (PaperLib.Complex.summable_and_eq_div_of_kaluzaRatio_le_one hc0 hc_pos hle
          (hadamard_mem_l1UnitBall hz hz)).1.congr fun α ↦ by
        rw [prod_norm_mul_star_self_pow]))
    (PaperLib.Complex.multiIndexDeBrangesCoeff_zero c)
    (PaperLib.Complex.multiIndexDeBrangesCoeff_nonneg hc_pos hle)
    (fun z hz ↦ (PaperLib.Complex.summable_and_eq_div_of_kaluzaRatio_le_one hc0 hc_pos hle
        (hadamard_mem_l1UnitBall hz hz)).2.2.2.1.congr fun α ↦ by
      rw [prod_norm_mul_star_self_pow])
    (fun z w ↦ ?_)
  have hid := (PaperLib.Complex.summable_and_eq_div_of_kaluzaRatio_le_one hc0 hc_pos hle
    (hadamard_mem_l1UnitBall z.2 w.2)).2.2.2.2.2.1
  rw [diagonalMonomialKernel_apply]
  have hinner : ∑ j : Fin d, z.1 j * star (w.1 j) = ⟪w.1, z.1⟫_ℂ := by
    simp [PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def]
  simpa only [PaperLib.Complex.multiIndexPow_def, hinner] using hid

/-- **First multivariable Kaluza kernel criterion**: if $c_0 = 1$, $c_\alpha > 0$, and
`PaperLib.Complex.multiIndexKaluzaRatio c` is monotone and bounded above by $1$, then
`diagonalMonomialKernel c` on $\mathbb{B}_d$ is both a normalized complete Nevanlinna--Pick kernel
and a normalized de Branges--Rovnyak kernel. -/
theorem isNormalizedCompleteNPKernel_of_mvKaluza_ratio_monotone {d : ℕ}
    {c : (Fin d → ℕ) → ℝ} (hc0 : c 0 = 1) (hc_pos : ∀ α, 0 < c α)
    (hmono : Monotone (PaperLib.Complex.multiIndexKaluzaRatio c))
    (hle : ∀ α, PaperLib.Complex.multiIndexKaluzaRatio c α ≤ 1) :
    IsNormalizedCompleteNPKernel ⟨0, Metric.mem_ball_self zero_lt_one⟩
      (diagonalMonomialKernel c) ∧
    IsNormalizedDeBrangesRovnyakKernel d (diagonalMonomialKernel c) := by
  obtain ⟨hq0, hqnn, hball⟩ := PaperLib.Complex.mvKaluza_of_ratio_monotone hc0 hc_pos hmono hle
  exact ⟨isNormalizedCompleteNPKernel_of_l1UnitBall_inv hq0 hqnn fun u hu ↦ by
      obtain ⟨_, h2, _, h4, _, h6⟩ := hball u hu; exact ⟨h2, h4, h6⟩,
    isNormalizedDeBrangesRovnyakKernel_of_mvKaluza_ratio_le_one hc0 hc_pos hle⟩

/-- **Second multivariable Kaluza kernel criterion**: if $c_0 = 1$,
$0 < c_\alpha \le |\alpha|! / \alpha!$, and $c$ satisfies the multinomial four-point ratio
inequality, then `diagonalMonomialKernel c` is a normalized complete Nevanlinna--Pick kernel on
$\mathbb{B}_d$. -/
theorem isNormalizedCompleteNPKernel_of_mvKaluza_ratio_ineq {d : ℕ}
    {c : (Fin d → ℕ) → ℝ} (hc0 : c 0 = 1) (hc_pos : ∀ α, 0 < c α)
    (hle : ∀ α, c α ≤ (PaperLib.Complex.multiIndexMultinomial α : ℝ))
    (hineq : ∀ (α : Fin d → ℕ) (i j : Fin d),
      (c (α + Pi.single i 1) * c (α + Pi.single j 1)) /
        (c α * c (α + Pi.single i 1 + Pi.single j 1)) ≤
      if i ≠ j then
        ((∑ k : Fin d, (α k : ℝ)) + 1) / ((∑ k : Fin d, (α k : ℝ)) + 2)
      else
        (((∑ k : Fin d, (α k : ℝ)) + 1) * ((α i : ℝ) + 2)) /
          (((∑ k : Fin d, (α k : ℝ)) + 2) * ((α i : ℝ) + 1))) :
    IsNormalizedCompleteNPKernel ⟨0, Metric.mem_ball_self zero_lt_one⟩
      (diagonalMonomialKernel c) := by
  obtain ⟨hq0, hqnn, hball⟩ := PaperLib.Complex.mvKaluza_of_ratio_ineq hc0 hc_pos hle hineq
  exact isNormalizedCompleteNPKernel_of_l1UnitBall_inv hq0 hqnn fun u hu ↦ by
    obtain ⟨_, h2, _, h4, _, h6⟩ := hball u hu; exact ⟨h2, h4, h6⟩

/-- **Product-of-Kaluza-sequences kernel criterion**: for any $d$-tuple of one-dimensional Kaluza
sequences $s_i$ with ratio bound $1$, the diagonal monomial kernel with coefficients
$c_\alpha = \frac{|\alpha|!}{\alpha!} \prod_{i=1}^d s_{i, \alpha_i}$ is a normalized complete
Nevanlinna--Pick kernel on $\mathbb{B}_d$. -/
theorem isNormalizedCompleteNPKernel_of_prod_isKaluzaSeq {d : ℕ} {s : Fin d → ℕ → ℝ}
    (hs : ∀ i : Fin d, PaperLib.Real.IsKaluzaSeq 1 (s i)) :
    IsNormalizedCompleteNPKernel ⟨0, Metric.mem_ball_self zero_lt_one⟩
      (diagonalMonomialKernel fun α ↦
        (PaperLib.Complex.multiIndexMultinomial α : ℝ) * ∏ i : Fin d, s i (α i)) := by
  obtain ⟨hc0, hcpos, hle, hineq⟩ := PaperLib.Complex.mvKaluza_prod_isKaluzaSeq_hyp hs
  exact isNormalizedCompleteNPKernel_of_mvKaluza_ratio_ineq hc0 hcpos hle hineq

end MultivariableKaluzaKernels

end PaperLib.RKHS
