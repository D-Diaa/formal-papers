/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.ContinuedFractions.MultiplierUnits
public import Mathlib.NumberTheory.Pell

import PaperLib.NumberTheory.Real.Irrational

/-!
# Galois Cycle Reversal, Pell-Cycle Composition, and Shanks Infrastructure

Establishes Galois's conjugate-reversal theorem for reduced quadratic irrationals, the palindromic
period structure of regular continued fractions of square roots `√d`, the continued-fraction
Pell-cycle classification of solutions to `x ^ 2 - d * y ^ 2 = ±1`, and Shanks infrastructure
distance additivity along reduced continued-fraction cycles, all proved unconditionally under
standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.Pell.IsPalindromicSqrtPeriod`: palindromic periodicity predicate for the
  partial quotients of `√d`.
* `PaperLib.NumberTheory.Pell.PellSolutionGroup`: the multiplicative group of integer solutions to
  `x ^ 2 - d * y ^ 2 = 1`, identified with `Pell.Solution₁ d`.
* `PaperLib.NumberTheory.Pell.pellRealVal`: the real embedding `u.x + u.y * √d` on
  `PellSolutionGroup d`.
* `PaperLib.NumberTheory.Pell.fundamentalPellSolution`: the unique minimal fundamental solution of
  `x ^ 2 - d * y ^ 2 = 1` for positive nonsquare `d : ℤ`.
* `PaperLib.NumberTheory.Pell.sqrtCFPeriod`: the primitive continued-fraction period of
  `√d + ⌊√d⌋` for positive nonsquare `d : ℤ`.
* `PaperLib.NumberTheory.Pell.shanksDistance`: the Shanks infrastructure distance
  `log (∏ i ∈ range k, cfIter ξ i)` along `k` Gauss-map steps.

## Main results

* `PaperLib.NumberTheory.Pell.galoisTheorem_negRecipConj_reversedPeriod`: Galois's theorem on
  pure periodicity and period reversal of `-1 / α'`.
* `PaperLib.NumberTheory.Pell.isPurelyPeriodic_sqrt_add_floor`: pure periodicity of `√d + ⌊√d⌋`
  for positive nonsquare `d`.
* `PaperLib.NumberTheory.Pell.convergent_sqrt_sq_sub_eq_neg_one_pow`: norm identity
  `p_{k L - 1} ^ 2 - d * q_{k L - 1} ^ 2 = (-1) ^ (k * L)` at period multiples.
* `PaperLib.NumberTheory.Pell.signedPell_pos_iff_convergent_period_multiple`: Pell-cycle
  classification of positive solutions to `x ^ 2 - d * y ^ 2 = ±1` as period-multiple convergents
  of `√d`.
* `PaperLib.NumberTheory.Pell.fundamentalPellSolution_eq_convergent_evenPeriod`,
  `PaperLib.NumberTheory.Pell.fundamentalPellSolution_eq_convergent_oddPeriod`: identification of
  the fundamental Pell solution at convergent index `L - 1` (even `L`) or `2 * L - 1` (odd `L`).
* `PaperLib.NumberTheory.Pell.sqrt_cfPeriod_palindromic`: Galois's palindromic theorem for `√d`.
* `PaperLib.NumberTheory.Pell.shanksDistance_add_cycleStep`,
  `PaperLib.NumberTheory.Pell.shanksDistance_period_eq_log_periodUnit`,
  `PaperLib.NumberTheory.Pell.shanksDistance_mul_period`: Shanks infrastructure additivity,
  period-unit logarithm formula, and period-multiple linearity.
* `PaperLib.NumberTheory.Pell.periodUnit_sqrt_add_floor_eq`,
  `PaperLib.NumberTheory.Pell.negativePell_fundamentalConvergent_of_oddCFPeriod`: evaluation of
  the period unit of `√d + ⌊√d⌋` and odd-period negative Pell square relation.

## References

* [K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*][IrelandRosen1990]
  (1990), 2nd ed., Graduate Texts in Mathematics 84, Springer-Verlag, New York, Ch. 17, §17.5,
  doi:10.1007/978-1-4757-2103-4, ISBN 0-387-97329-X.
* [G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman,
  *An Introduction to the Theory of Numbers*][hardy2008introduction] (2008), 6th ed., Oxford
  University Press, Ch. X, ISBN 978-0-19-921986-5.
* [H. S. Wall, *Analytic Theory of Continued Fractions*][wall2018analytic] (2018), Dover
  Publications, ISBN 9780486830445.
-/

public section

namespace PaperLib.NumberTheory.Pell

/-! ### Section 1: Palindromic Continued-Fraction Periods and Galois Reversal -/

/-- Predicate expressing that `a : ℕ → ℤ` is a palindromic periodic regular continued fraction
sequence of period `L ≥ 1` (as for `√d`): `a (i + L) = a i` for all `i ≥ 1`, `a L = 2 * a 0`,
and `a (L - i) = a i` for every `1 ≤ i < L`. -/
def IsPalindromicSqrtPeriod (a : ℕ → ℤ) (L : ℕ) : Prop :=
  1 ≤ L ∧ (∀ i : ℕ, 1 ≤ i → a (i + L) = a i) ∧ a L = 2 * a 0 ∧
    ∀ i : ℕ, 1 ≤ i → i < L → a (L - i) = a i

/-- Equivalence characterization of `IsPalindromicSqrtPeriod`. -/
theorem isPalindromicSqrtPeriod_iff (a : ℕ → ℤ) (L : ℕ) :
    IsPalindromicSqrtPeriod a L ↔
      1 ≤ L ∧ (∀ i : ℕ, 1 ≤ i → a (i + L) = a i) ∧ a L = 2 * a 0 ∧
        ∀ i : ℕ, 1 ≤ i → i < L → a (L - i) = a i :=
  Iff.rfl

private lemma continuantMatrix_range_entries {α : ℝ} (hα : Irrational α) :
    ∀ n : ℕ,
      let M := GenContFract.continuantMatrix
        ((List.range n).map fun i ↦ Dynamics.cfPartQuot α (i + 1))
      M 0 0 = (Dynamics.convDen α n : ℤ) ∧
      M 0 1 = (Dynamics.convDenPred α n : ℤ) ∧
      (GenContFract.simpStepMatrix (Dynamics.cfPartQuot α 0) * M) 0 0 =
        PaperLib.Dynamics.convNum α n ∧
      (GenContFract.simpStepMatrix (Dynamics.cfPartQuot α 0) * M) 0 1 =
        PaperLib.Dynamics.convNumPred α n := by
  intro n
  induction n with
  | zero =>
    refine ⟨by simp, by simp, ?_, ?_⟩
    · simp [PaperLib.Dynamics.convNum_zero]
    · simp [PaperLib.Dynamics.convNumPred_zero]
  | succ n ih =>
    obtain ⟨h00, h01, hp00, hp01⟩ := ih
    set M := GenContFract.continuantMatrix
      ((List.range n).map fun i ↦ Dynamics.cfPartQuot α (i + 1))
    set b := Dynamics.cfPartQuot α (n + 1)
    have hM_succ : GenContFract.continuantMatrix
        ((List.range (n + 1)).map fun i ↦ Dynamics.cfPartQuot α (i + 1)) =
        M * GenContFract.simpStepMatrix b := by
      rw [List.range_succ, List.map_append, List.map_singleton,
        GenContFract.continuantMatrix_append, GenContFract.continuantMatrix_singleton]
    have hb_nat : (Dynamics.cfPartQuotNat α (n + 1) : ℤ) = b := by
      have h1 := Dynamics.one_le_cfPartQuot_succ hα n
      rw [Dynamics.cfPartQuotNat_def]
      exact Int.toNat_of_nonneg (by omega)
    rw [hM_succ]
    have hq00 : (M * GenContFract.simpStepMatrix b) 0 0 = (Dynamics.convDen α (n + 1) : ℤ) := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [GenContFract.simpStepMatrix_zero_zero, GenContFract.simpStepMatrix_one_zero,
        h00, h01, Dynamics.convDen_succ_eq, Nat.cast_add, Nat.cast_mul, hb_nat]
      ring
    have hq01 : (M * GenContFract.simpStepMatrix b) 0 1 =
        (Dynamics.convDenPred α (n + 1) : ℤ) := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [GenContFract.simpStepMatrix_zero_one, GenContFract.simpStepMatrix_one_one,
        h00, mul_one, mul_zero, add_zero, Dynamics.convDenPred_succ]
    have hP00 : (GenContFract.simpStepMatrix (Dynamics.cfPartQuot α 0) *
        (M * GenContFract.simpStepMatrix b)) 0 0 = PaperLib.Dynamics.convNum α (n + 1) := by
      rw [← mul_assoc, Matrix.mul_apply, Fin.sum_univ_two, hp00, hp01]
      simp only [GenContFract.simpStepMatrix_zero_zero, GenContFract.simpStepMatrix_one_zero,
        PaperLib.Dynamics.convNum_succ_eq]
      dsimp only [b]
      ring
    have hP01 : (GenContFract.simpStepMatrix (Dynamics.cfPartQuot α 0) *
        (M * GenContFract.simpStepMatrix b)) 0 1 =
        PaperLib.Dynamics.convNumPred α (n + 1) := by
      rw [← mul_assoc, Matrix.mul_apply, Fin.sum_univ_two, hp00]
      simp only [GenContFract.simpStepMatrix_zero_one, GenContFract.simpStepMatrix_one_one,
        mul_one, mul_zero, add_zero, PaperLib.Dynamics.convNumPred_succ]
    exact ⟨hq00, hq01, hP00, hP01⟩

private lemma convDenPred_eq_convNum_sub_of_palindromic {α : ℝ} (hα : Irrational α) {L : ℕ}
    (hL : 1 ≤ L) (hpal : ∀ i : ℕ, 1 ≤ i → i < L → Dynamics.cfPartQuot α (L - i) =
      Dynamics.cfPartQuot α i) :
    (Dynamics.convDenPred α (L - 1) : ℤ) =
      PaperLib.Dynamics.convNum α (L - 1) -
        Dynamics.cfPartQuot α 0 * (Dynamics.convDen α (L - 1) : ℤ) := by
  set l := (List.range (L - 1)).map fun i ↦ Dynamics.cfPartQuot α (i + 1)
  have hrev : l.reverse = l := by
    refine List.ext_getElem (by simp [l]) fun i hi1 hi2 ↦ ?_
    have hi : i < L - 1 := by simpa [l] using hi2
    rw [List.getElem_reverse]
    simp only [l, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    have hsub : L - 1 - 1 - i + 1 = L - (i + 1) := by omega
    rw [hsub]
    exact hpal (i + 1) (by omega) (by omega)
  have hsym : (GenContFract.continuantMatrix l).transpose = GenContFract.continuantMatrix l := by
    rw [GenContFract.transpose_continuantMatrix, hrev]
  obtain ⟨h00, h01, hp00, _⟩ := continuantMatrix_range_entries hα (L - 1)
  have h10 : GenContFract.continuantMatrix l 1 0 = (Dynamics.convDenPred α (L - 1) : ℤ) := by
    have htr : (GenContFract.continuantMatrix l).transpose 0 1 =
        GenContFract.continuantMatrix l 1 0 := rfl
    rw [hsym] at htr
    rw [← htr]
    exact h01
  have hstep : (GenContFract.simpStepMatrix (Dynamics.cfPartQuot α 0) *
        GenContFract.continuantMatrix l) 0 0 =
      Dynamics.cfPartQuot α 0 * GenContFract.continuantMatrix l 0 0 +
        GenContFract.continuantMatrix l 1 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [GenContFract.simpStepMatrix_zero_zero, GenContFract.simpStepMatrix_zero_one,
      one_mul]
  rw [hp00, h00, h10] at hstep
  omega

private lemma isPurelyPeriodicWith_cfIter {α : ℝ} {N : ℕ}
    (hp : Real.IsPurelyPeriodicWith α N) (k : ℕ) :
    Real.IsPurelyPeriodicWith (Dynamics.cfIter α k) N := by
  rw [Real.isPurelyPeriodicWith_def]
  refine ⟨Dynamics.irrational_cfIter hp.irrational k, hp.period_pos, fun n ↦ ?_⟩
  rw [← Dynamics.cfPartQuot_add, ← Dynamics.cfPartQuot_add, ← add_assoc, hp.period_eq]

private lemma isQuadraticIrrational_neg_one_div_conj {α : ℝ}
    (hα : Real.IsQuadraticIrrational α) : Real.IsQuadraticIrrational (-1 / hα.conj) := by
  rw [show (-1 : ℝ) / hα.conj = -(hα.conj)⁻¹ by ring]
  exact hα.isQuadraticIrrational_conj.inv.neg

private lemma neg_one_div_conj_neg_one_div_conj {α : ℝ}
    (hα : Real.IsQuadraticIrrational α) :
    -1 / (isQuadraticIrrational_neg_one_div_conj hα).conj = α := by
  have hβ := isQuadraticIrrational_neg_one_div_conj hα
  have h1 := hα.isQuadraticIrrational_conj
  have h2 := h1.inv
  have h3 := h2.neg
  have hconj_eq : hβ.conj = -α⁻¹ := by
    rw [Real.IsQuadraticIrrational.conj_eq_of_eq hβ h3 (by ring),
      Real.IsQuadraticIrrational.conj_neg h2, Real.IsQuadraticIrrational.conj_inv h1,
      hα.conj_conj]
  rw [hconj_eq]
  field_simp [hα.ne_zero]

private lemma cfIter_neg_one_div_conj_eq {α : ℝ} {N : ℕ}
    (hα : Real.IsQuadraticIrrational α) (hp : Real.IsPurelyPeriodicWith α N) :
    let y : ℕ → ℝ := fun k ↦ -1 / (hα.cfIter k).conj
    (∀ k : ℕ, ⌊y (k + 1)⌋ = Dynamics.cfPartQuot α k) ∧
      (∀ j : ℕ, j ≤ N → Dynamics.cfIter (-1 / hα.conj) j = y (N - j)) := by
  intro y
  have hy_red : ∀ k : ℕ, -1 < (hα.cfIter k).conj ∧ (hα.cfIter k).conj < 0 := fun k ↦
    (Real.IsPurelyPeriodic.conj_mem_Ioo ⟨N, isPurelyPeriodicWith_cfIter hp k⟩ (hα.cfIter k)).2
  have hy_inv_mem : ∀ k : ℕ, 0 < 1 / y k ∧ 1 / y k < 1 := fun k ↦ by
    have hc := hy_red k
    have hinv : 1 / y k = -(hα.cfIter k).conj := by dsimp only [y]; field_simp [hc.2.ne]
    rw [hinv]
    exact ⟨by linarith, by linarith⟩
  have hy_step : ∀ k : ℕ, y (k + 1) = (Dynamics.cfPartQuot α k : ℝ) + 1 / y k := fun k ↦ by
    have hinv : 1 / y k = -(hα.cfIter k).conj := by
      dsimp only [y]
      field_simp [(hy_red k).2.ne]
    have ha_pos : (1 : ℝ) ≤ (Dynamics.cfPartQuot α k : ℝ) := by
      exact_mod_cast hp.one_le_cfPartQuot k
    have hden_ne : (hα.cfIter k).conj - (Dynamics.cfPartQuot α k : ℝ) ≠ 0 := by
      linarith [(hy_red k).2]
    dsimp only [y]
    rw [hα.conj_cfIter_step k, hinv]
    field_simp [hden_ne]
    ring
  have hy_floor : ∀ k : ℕ, ⌊y (k + 1)⌋ = Dynamics.cfPartQuot α k := fun k ↦ by
    rw [hy_step k, Int.floor_eq_iff]
    exact ⟨by linarith [(hy_inv_mem k).1], by linarith [(hy_inv_mem k).2]⟩
  have hy_cfIter_one : ∀ k : ℕ, Dynamics.cfIter (y (k + 1)) 1 = y k := fun k ↦ by
    have hfr : Int.fract (y (k + 1)) = 1 / y k := by rw [Int.fract, hy_floor k, hy_step k]; ring
    rw [Dynamics.cfIter_succ, Dynamics.cfIter_zero, hfr, one_div, inv_inv]
  have hyN_eq : y N = -1 / hα.conj := by
    dsimp only [y]
    rw [Real.IsQuadraticIrrational.conj_eq_of_eq (hα.cfIter N) hα hp.cfIter_eq_self]
  refine ⟨hy_floor, fun j hj ↦ ?_⟩
  induction j with
  | zero => simpa [Dynamics.cfIter_zero] using hyN_eq.symm
  | succ j ih =>
    have hdecomp : N - j = (N - (j + 1)) + 1 := by omega
    rw [Dynamics.cfIter_succ, ih (by omega), hdecomp]
    simpa [Dynamics.cfIter_succ, Dynamics.cfIter_zero] using hy_cfIter_one (N - (j + 1))

/-- **Galois reversal theorem**: if `α` is quadratic irrational and purely `N`-periodic, then
`-1 / hα.conj` is quadratic irrational and purely `N`-periodic with reversed partial quotients and
the same primitive period. -/
theorem galoisTheorem_negRecipConj_reversedPeriod {α : ℝ} {N : ℕ}
    (hα : Real.IsQuadraticIrrational α) (hp : Real.IsPurelyPeriodicWith α N) :
    Real.IsQuadraticIrrational (-1 / hα.conj) ∧ Real.IsPurelyPeriodicWith (-1 / hα.conj) N ∧
      (∀ j < N, Dynamics.cfPartQuot (-1 / hα.conj) j = Dynamics.cfPartQuot α (N - 1 - j)) ∧
      (∀ i : ℕ, Dynamics.cfPartQuot (-1 / hα.conj) i = Dynamics.cfPartQuot α (N - 1 - i % N)) ∧
      (Real.IsPrimitivePeriod α N → Real.IsPrimitivePeriod (-1 / hα.conj) N) := by
  obtain ⟨hy_floor, hy_iter⟩ := cfIter_neg_one_div_conj_eq hα hp
  have hβ := isQuadraticIrrational_neg_one_div_conj hα
  have hiterN : Dynamics.cfIter (-1 / hα.conj) N = -1 / hα.conj := by
    rw [hy_iter N le_rfl, Nat.sub_self]
    rfl
  have hpβ : Real.IsPurelyPeriodicWith (-1 / hα.conj) N :=
    (Real.isPurelyPeriodicWith_iff_cfIter_eq hβ.irrational hp.period_pos).mpr hiterN
  have hj_lt : ∀ j < N,
      Dynamics.cfPartQuot (-1 / hα.conj) j = Dynamics.cfPartQuot α (N - 1 - j) := fun j hj ↦ by
    have hdecomp : N - j = (N - 1 - j) + 1 := by omega
    rw [Dynamics.cfPartQuot_def, hy_iter j hj.le, hdecomp, hy_floor]
  have hi_all : ∀ i : ℕ,
      Dynamics.cfPartQuot (-1 / hα.conj) i = Dynamics.cfPartQuot α (N - 1 - i % N) := fun i ↦ by
    have hdiv : i = i % N + (i / N) * N := by
      have hm := Nat.div_add_mod i N
      rw [Nat.add_comm, Nat.mul_comm] at hm
      exact hm.symm
    conv_lhs => rw [hdiv, hpβ.add_mul]
    exact hj_lt (i % N) (Nat.mod_lt i hp.period_pos)
  refine ⟨hβ, hpβ, hj_lt, hi_all, fun hprim ↦ ?_⟩
  rw [Real.isPrimitivePeriod_def]
  refine ⟨hpβ, fun M hM ↦ ?_⟩
  have hM_per : Real.IsPurelyPeriodicWith (-1 / hβ.conj) M := by
    have hcf := (cfIter_neg_one_div_conj_eq hβ hM).2 M le_rfl
    rw [Nat.sub_self] at hcf
    exact (Real.isPurelyPeriodicWith_iff_cfIter_eq
      (isQuadraticIrrational_neg_one_div_conj hβ).irrational hM.period_pos).mpr hcf
  rw [neg_one_div_conj_neg_one_div_conj hα] at hM_per
  exact hprim.2 M hM_per

private lemma two_le_of_pos_not_isSquare {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) : 2 ≤ d := by
  by_contra hlt
  have hd1 : d = 1 := by omega
  rw [hd1] at hns
  exact hns ⟨1, (one_mul 1).symm⟩

private lemma one_lt_sqrt_of_pos_not_isSquare {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    (1 : ℝ) < Real.sqrt (d : ℝ) := by
  have hd2 := two_le_of_pos_not_isSquare hd hns
  rw [Real.lt_sqrt zero_le_one]
  exact_mod_cast (by omega : 1 < d)

private lemma cfPartQuot_sqrt_add_intCast_succ (d m : ℤ) (k : ℕ) :
    Dynamics.cfPartQuot (Real.sqrt d + (m : ℝ)) (k + 1) =
      Dynamics.cfPartQuot (Real.sqrt d) (k + 1) := by
  rw [Dynamics.cfPartQuot_def, Dynamics.cfPartQuot_def, Dynamics.cfIter_succ_eq_cfIter_inv_fract,
    Dynamics.cfIter_succ_eq_cfIter_inv_fract, Int.fract_add_intCast]

private lemma cfPartQuotNat_cast_sqrt {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) (n : ℕ) :
    (Dynamics.cfPartQuotNat (Real.sqrt d) n : ℤ) = Dynamics.cfPartQuot (Real.sqrt d) n := by
  have hirr := (irrational_sqrt_intCast_iff_of_nonneg hd.le).mpr hns
  cases n with
  | zero =>
    have h1 : (1 : ℤ) ≤ Dynamics.cfPartQuot (Real.sqrt d) 0 := by
      rw [Dynamics.cfPartQuot_zero]
      exact Int.le_floor.mpr (by exact_mod_cast (one_lt_sqrt_of_pos_not_isSquare hd hns).le)
    rw [Dynamics.cfPartQuotNat_def]
    exact Int.toNat_of_nonneg (by omega)
  | succ k =>
    have h1 := Dynamics.one_le_cfPartQuot_succ hirr k
    rw [Dynamics.cfPartQuotNat_def]
    exact Int.toNat_of_nonneg (by omega)

/-! ### Section 2: Continued-Fraction Pell-Cycle Composition and Negative Pell Criterion -/

/-- The multiplicative group of integer solutions `(x, y)` to Pell's equation
`x ^ 2 - d * y ^ 2 = 1`, identified with Mathlib's `Pell.Solution₁ d`. -/
abbrev PellSolutionGroup (d : ℤ) : Type := _root_.Pell.Solution₁ d

/-- Real embedding `u.x + u.y * √d` of a Pell solution `u : PellSolutionGroup d`. -/
noncomputable def pellRealVal (d : ℤ) (u : PellSolutionGroup d) : ℝ :=
  (u.x : ℝ) + (u.y : ℝ) * Real.sqrt d

/-- Definitional formula for `pellRealVal`. -/
theorem pellRealVal_def (d : ℤ) (u : PellSolutionGroup d) :
    pellRealVal d u = (u.x : ℝ) + (u.y : ℝ) * Real.sqrt d := by
  rw [pellRealVal]

/-- `pellRealVal` sends the identity `1` to `1`. -/
@[simp] theorem pellRealVal_one (d : ℤ) : pellRealVal d 1 = 1 := by
  simp [pellRealVal_def]

/-- `pellRealVal` is multiplicative for `0 ≤ d`. -/
theorem pellRealVal_mul {d : ℤ} (hd : 0 ≤ d) (u v : PellSolutionGroup d) :
    pellRealVal d (u * v) = pellRealVal d u * pellRealVal d v := by
  rw [pellRealVal_def, pellRealVal_def, pellRealVal_def, _root_.Pell.Solution₁.x_mul,
    _root_.Pell.Solution₁.y_mul]
  have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (by exact_mod_cast hd)
  push_cast
  linear_combination -((u.y : ℝ) * (v.y : ℝ)) * hsq

/-- Product of `u.x + u.y * √d` and its conjugate `u.x - u.y * √d` equals `1`. -/
theorem pellRealVal_mul_conj {d : ℤ} (hd : 0 ≤ d) (u : PellSolutionGroup d) :
    ((u.x : ℝ) + (u.y : ℝ) * Real.sqrt d) * ((u.x : ℝ) - (u.y : ℝ) * Real.sqrt d) = 1 := by
  have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (by exact_mod_cast hd)
  have hprop : ((u.x : ℝ) ^ 2 - (d : ℝ) * (u.y : ℝ) ^ 2) = 1 := by exact_mod_cast u.prop
  linear_combination hprop - (u.y : ℝ) ^ 2 * hsq

/-- Canonical fundamental solution of `x ^ 2 - d * y ^ 2 = 1` for positive nonsquare `d`. -/
noncomputable def fundamentalPellSolution {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    PellSolutionGroup d :=
  Classical.choose (_root_.Pell.IsFundamental.exists_of_not_isSquare hd hns)

/-- `fundamentalPellSolution hd hns` satisfies `Pell.IsFundamental`. -/
theorem isFundamental_fundamentalPellSolution {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    _root_.Pell.IsFundamental (fundamentalPellSolution hd hns) :=
  Classical.choose_spec (_root_.Pell.IsFundamental.exists_of_not_isSquare hd hns)

/-- `0 < (fundamentalPellSolution hd hns).y`. -/
theorem y_pos_fundamentalPellSolution {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    0 < (fundamentalPellSolution hd hns).y := by
  have hf := isFundamental_fundamentalPellSolution hd hns
  simpa using hf.y_strictMono (zero_lt_one : (0 : ℤ) < 1)

/-- `1 < (fundamentalPellSolution hd hns).x`. -/
theorem one_lt_x_fundamentalPellSolution {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    1 < (fundamentalPellSolution hd hns).x := by
  have hf := isFundamental_fundamentalPellSolution hd hns
  have hx := hf.x_pos
  have hy := y_pos_fundamentalPellSolution hd hns
  have hprop := (fundamentalPellSolution hd hns).prop
  have hsq : 1 < (fundamentalPellSolution hd hns).x ^ 2 := by nlinarith
  nlinarith

/-- `1 < pellRealVal d (fundamentalPellSolution hd hns)`. -/
theorem one_lt_pellRealVal_fundamentalPellSolution {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    1 < pellRealVal d (fundamentalPellSolution hd hns) := by
  rw [pellRealVal_def]
  have hx : (1 : ℝ) < (fundamentalPellSolution hd hns).x := by
    exact_mod_cast one_lt_x_fundamentalPellSolution hd hns
  have hy : (0 : ℝ) < (fundamentalPellSolution hd hns).y := by
    exact_mod_cast y_pos_fundamentalPellSolution hd hns
  have hs := Real.sqrt_nonneg (d : ℝ)
  nlinarith

/-- Real-value minimality of `fundamentalPellSolution` among positive Pell solutions. -/
theorem fundamentalPellSolution_minimal_real {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d)
    {u : PellSolutionGroup d} (hux : 0 < u.x) (huy : 0 < u.y) :
    pellRealVal d (fundamentalPellSolution hd hns) ≤ pellRealVal d u := by
  set f := fundamentalPellSolution hd hns
  have hf := isFundamental_fundamentalPellSolution hd hns
  have hfx := (one_lt_x_fundamentalPellSolution hd hns).le
  have hfy := y_pos_fundamentalPellSolution hd hns
  have hfx_le : f.x ≤ u.x := by
    by_cases h1 : 1 < u.x
    · exact hf.x_le_x h1
    · have hu1 : u.x = 1 := by omega
      have hup := u.prop
      rw [hu1] at hup
      nlinarith
  have hfy_le : f.y ≤ u.y := by
    by_cases h1 : 1 < u.x
    · exact hf.y_le_y h1 huy
    · have hu1 : u.x = 1 := by omega
      have hup := u.prop
      rw [hu1] at hup
      nlinarith
  rw [pellRealVal_def, pellRealVal_def]
  have hfxR : (f.x : ℝ) ≤ u.x := by exact_mod_cast hfx_le
  have hfyR : (f.y : ℝ) ≤ u.y := by exact_mod_cast hfy_le
  nlinarith [Real.sqrt_nonneg (d : ℝ)]

/-- Uniqueness of fundamental solutions of `Pell.IsFundamental`. -/
theorem fundamentalPellSolution_eq_of_isFundamental {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d)
    {u : PellSolutionGroup d} (hu : _root_.Pell.IsFundamental u) :
    u = fundamentalPellSolution hd hns :=
  hu.subsingleton (isFundamental_fundamentalPellSolution hd hns)

/-- Pure periodicity of `√d + ⌊√d⌋` for any positive nonsquare `d : ℤ`. -/
theorem isPurelyPeriodic_sqrt_add_floor {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    Real.IsPurelyPeriodic (Real.sqrt d + (⌊Real.sqrt d⌋ : ℝ)) := by
  set a₀ : ℤ := ⌊Real.sqrt (d : ℝ)⌋
  set ω : ℝ := Real.sqrt d + (a₀ : ℝ)
  have hirr := (irrational_sqrt_intCast_iff_of_nonneg hd.le).mpr hns
  have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (by exact_mod_cast hd.le)
  have hqi : Real.IsQuadraticIrrational ω := by
    refine ⟨hirr.add_intCast a₀, 1, -2 * a₀, a₀ ^ 2 - d, one_ne_zero, ?_⟩
    dsimp only [ω]
    push_cast
    linear_combination hsq
  have hconj : hqi.conj = (a₀ : ℝ) - Real.sqrt (d : ℝ) := by
    have hq : ((1 : ℤ) : ℝ) * ω ^ 2 + ((-2 * a₀ : ℤ) : ℝ) * ω + ((a₀ ^ 2 - d : ℤ) : ℝ) = 0 := by
      dsimp only [ω]
      push_cast
      linear_combination hsq
    rw [hqi.conj_eq_neg_div_sub one_ne_zero hq]
    dsimp only [ω]
    push_cast
    ring
  have h1 : 1 < ω := by
    have ha0 : (1 : ℝ) ≤ (a₀ : ℝ) := by
      exact_mod_cast Int.le_floor.mpr
        (by exact_mod_cast (one_lt_sqrt_of_pos_not_isSquare hd hns).le)
    linarith [one_lt_sqrt_of_pos_not_isSquare hd hns]
  have hfr0 : 0 < Int.fract (Real.sqrt (d : ℝ)) :=
    lt_of_le_of_ne (Int.fract_nonneg _) fun h0 ↦
      hirr ⟨(a₀ : ℚ), by push_cast; linarith [Int.floor_add_fract (Real.sqrt (d : ℝ))]⟩
  have hfr1 : Int.fract (Real.sqrt (d : ℝ)) < 1 := Int.fract_lt_one _
  have hc_mem : -1 < hqi.conj ∧ hqi.conj < 0 := by
    rw [hconj, show (a₀ : ℝ) - Real.sqrt d = -Int.fract (Real.sqrt d) by rw [Int.fract]; ring]
    exact ⟨by linarith, by linarith⟩
  exact (Real.isPurelyPeriodic_iff_gt_one_and_conj_mem_Ioo hqi).mpr ⟨h1, hc_mem⟩

/-- Primitive period of the regular continued fraction of `√d` (defined as the primitive period
of `√d + ⌊√d⌋`, and `0` outside `0 < d ∧ ¬ IsSquare d`). -/
noncomputable def sqrtCFPeriod (d : ℤ) : ℕ :=
  @dite ℕ (0 < d ∧ ¬ IsSquare d) (Classical.dec _)
    (fun h ↦ (isPurelyPeriodic_sqrt_add_floor h.1 h.2).minPeriod) (fun _ ↦ 0)

/-- Definitional unfolding of `sqrtCFPeriod`. -/
theorem sqrtCFPeriod_def (d : ℤ) :
    sqrtCFPeriod d = @dite ℕ (0 < d ∧ ¬ IsSquare d) (Classical.dec _)
      (fun h ↦ (isPurelyPeriodic_sqrt_add_floor h.1 h.2).minPeriod) (fun _ ↦ 0) := by
  rw [sqrtCFPeriod]

/-- Positivity of `sqrtCFPeriod d` for positive nonsquare `d`. -/
theorem sqrtCFPeriod_pos {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) : 1 ≤ sqrtCFPeriod d := by
  simp only [sqrtCFPeriod_def, hd, hns, and_self, not_false_eq_true, dite_true]
  exact (isPurelyPeriodic_sqrt_add_floor hd hns).minPeriod_pos

/-- `√d + ⌊√d⌋` is purely periodic of period `sqrtCFPeriod d`. -/
theorem isPurelyPeriodicWith_sqrt_add_floor {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    Real.IsPurelyPeriodicWith (Real.sqrt d + (⌊Real.sqrt d⌋ : ℝ)) (sqrtCFPeriod d) := by
  simp only [sqrtCFPeriod_def, hd, hns, and_self, not_false_eq_true, dite_true]
  exact (isPurelyPeriodic_sqrt_add_floor hd hns).isPurelyPeriodicWith_minPeriod

/-- `sqrtCFPeriod d` is the primitive period of `√d + ⌊√d⌋`. -/
theorem isPrimitivePeriod_sqrt_add_floor {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    Real.IsPrimitivePeriod (Real.sqrt d + (⌊Real.sqrt d⌋ : ℝ)) (sqrtCFPeriod d) := by
  simp only [sqrtCFPeriod_def, hd, hns, and_self, not_false_eq_true, dite_true]
  exact (isPurelyPeriodic_sqrt_add_floor hd hns).isPrimitivePeriod_minPeriod

private lemma cfIter_sqrt_eq_cfIter_add_floor {d : ℤ} (k : ℕ) (hk : 1 ≤ k) :
    Dynamics.cfIter (Real.sqrt d) k =
      Dynamics.cfIter (Real.sqrt d + (⌊Real.sqrt d⌋ : ℝ)) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Dynamics.cfIter_succ_eq_cfIter_inv_fract,
    Dynamics.cfIter_succ_eq_cfIter_inv_fract, Int.fract_add_intCast]

private lemma cfIter_sqrt_period_mul {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) {k : ℕ}
    (hk : 1 ≤ k) :
    Dynamics.cfIter (Real.sqrt d) (k * sqrtCFPeriod d) = Real.sqrt d + (⌊Real.sqrt d⌋ : ℝ) := by
  have hL := sqrtCFPeriod_pos hd hns
  have hkL : 1 ≤ k * sqrtCFPeriod d := Nat.mul_pos (by omega) (by omega)
  rw [cfIter_sqrt_eq_cfIter_add_floor (k * sqrtCFPeriod d) hkL]
  have hper := isPurelyPeriodicWith_sqrt_add_floor hd hns
  clear hkL
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simpa using hper.cfIter_eq_self
    · rw [Nat.succ_mul, Dynamics.cfIter_add, ih hkpos, hper.cfIter_eq_self]

/-- At every positive multiple `k * sqrtCFPeriod d` of the primitive period, the `(k * L - 1)`-th
convergent of `√d` satisfies `p ^ 2 - d * q ^ 2 = (-1) ^ (k * L)`. -/
theorem convergent_sqrt_sq_sub_eq_neg_one_pow {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d)
    {k : ℕ} (hk : 1 ≤ k) :
    PaperLib.Dynamics.convNum (Real.sqrt d) (k * sqrtCFPeriod d - 1) ^ 2 -
      d * (Dynamics.convDen (Real.sqrt d) (k * sqrtCFPeriod d - 1) : ℤ) ^ 2 =
        (-1 : ℤ) ^ (k * sqrtCFPeriod d) := by
  set L := sqrtCFPeriod d
  set a₀ := ⌊Real.sqrt (d : ℝ)⌋
  have hL := sqrtCFPeriod_pos hd hns
  have hkL : 1 ≤ k * L := Nat.mul_pos (by omega) (by omega)
  have hirr := (irrational_sqrt_intCast_iff_of_nonneg hd.le).mpr hns
  set n := k * L - 1
  have hn1 : n + 1 = k * L := Nat.sub_add_cancel hkL
  set p := PaperLib.Dynamics.convNum (Real.sqrt d) n
  set q := Dynamics.convDen (Real.sqrt d) n
  set p' := PaperLib.Dynamics.convNumPred (Real.sqrt d) n
  set q' := Dynamics.convDenPred (Real.sqrt d) n
  -- Step 1: Identify `cfIter (√d) (n + 1)` with `√d + a₀` and clear denominators.
  have hmob := Dynamics.self_eq_mobius_cfIter hirr n
  rw [hn1, cfIter_sqrt_period_mul hd hns hk] at hmob
  have hden_pos : 0 < (Real.sqrt d + (a₀ : ℝ)) * (q : ℝ) + (q' : ℝ) := by
    have hω1 := (isPurelyPeriodicWith_sqrt_add_floor hd hns).one_lt
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Dynamics.one_le_convDen hirr n
    have hq'0 : (0 : ℝ) ≤ (q' : ℝ) := Nat.cast_nonneg q'
    nlinarith
  have hcross : (Real.sqrt (d : ℝ)) * ((Real.sqrt d + (a₀ : ℝ)) * (q : ℝ) + (q' : ℝ)) =
      (Real.sqrt d + (a₀ : ℝ)) * (p : ℝ) + (p' : ℝ) :=
    ((div_eq_iff hden_pos.ne').mp hmob.symm).symm
  -- Step 2: Equate integer and `√d` coefficients, then substitute into the determinant identity.
  have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (by exact_mod_cast hd.le)
  have hlin : ((d * (q : ℤ) - a₀ * p - p' : ℤ) : ℝ) +
      ((a₀ * (q : ℤ) + (q' : ℤ) - p : ℤ) : ℝ) * Real.sqrt (d : ℝ) = 0 := by
    push_cast
    linear_combination hcross - (q : ℝ) * hsq
  have hcoeffs := hirr.ratCast_add_ratCast_mul_eq_zero_iff.mp hlin
  have h1 : d * (q : ℤ) - a₀ * p - p' = 0 := by exact_mod_cast hcoeffs.1
  have h2 : a₀ * (q : ℤ) + (q' : ℤ) - p = 0 := by exact_mod_cast hcoeffs.2
  have hp'_eq : p' = d * (q : ℤ) - a₀ * p := by omega
  have hq'_eq : (q' : ℤ) = p - a₀ * (q : ℤ) := by omega
  have heul := PaperLib.Dynamics.convNumPred_mul_convDen_sub hirr n
  change p' * (q : ℤ) - (q' : ℤ) * p = (-1 : ℤ) ^ n at heul
  rw [hp'_eq, hq'_eq] at heul
  have hres : p ^ 2 - d * (q : ℤ) ^ 2 = -((-1 : ℤ) ^ n) := by linear_combination -heul
  rw [hres, ← hn1, pow_succ]
  ring

private lemma signedPell_convergent_of_pos {d x y : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d)
    (hx : 0 < x) (hy : 0 < y) (hsol : x ^ 2 - d * y ^ 2 = 1 ∨ x ^ 2 - d * y ^ 2 = -1) :
    ∃ n : ℕ,
      x = PaperLib.Dynamics.convNum (Real.sqrt d) n ∧
      y = (Dynamics.convDen (Real.sqrt d) n : ℤ) := by
  have hirr := (irrational_sqrt_intCast_iff_of_nonneg hd.le).mpr hns
  have hsqrt_gt1 := one_lt_sqrt_of_pos_not_isSquare hd hns
  have hy_posR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hcop : Nat.Coprime x.natAbs y.natAbs := by
    apply Nat.isCoprime_iff_coprime.mp
    rcases hsol with h1 | hm1
    · refine ⟨x, -d * y, ?_⟩
      rw [Int.natAbs_of_nonneg hx.le, Int.natAbs_of_nonneg hy.le]
      linear_combination h1
    · refine ⟨-x, d * y, ?_⟩
      rw [Int.natAbs_of_nonneg hx.le, Int.natAbs_of_nonneg hy.le]
      linear_combination -hm1
  have hy0 : y.natAbs ≠ 0 := by omega
  let q : ℚ := Rat.mk' x y.natAbs hy0 hcop
  have hq_num : q.num = x := rfl
  have hq_den : q.den = y.natAbs := rfl
  have hy_nat : (y.natAbs : ℝ) = (y : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hy.le]
  have hq_val : (q : ℝ) = (x : ℝ) / (y : ℝ) := by
    rw [Rat.cast_def, hq_num, hq_den, hy_nat]
  have hden_eq : (q.den : ℝ) = (y : ℝ) := by rw [hq_den, hy_nat]
  have hsum_gt : 2 * (y : ℝ) < (x : ℝ) + (y : ℝ) * Real.sqrt (d : ℝ) := by
    rcases (by omega : y = 1 ∨ 2 ≤ y) with rfl | hy2
    · have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      push_cast
      linarith
    · have hd2 := two_le_of_pos_not_isSquare hd hns
      have hy_lt_x : y < x := by
        have hxsq : y ^ 2 < x ^ 2 := by rcases hsol with h1 | hm1 <;> nlinarith
        nlinarith
      have h1 : (y : ℝ) < (x : ℝ) := by exact_mod_cast hy_lt_x
      have h2 : (y : ℝ) < (y : ℝ) * Real.sqrt (d : ℝ) := lt_mul_of_one_lt_right hy_posR hsqrt_gt1
      linarith
  have hprod_abs : |(x : ℝ) - (y : ℝ) * Real.sqrt (d : ℝ)| *
      ((x : ℝ) + (y : ℝ) * Real.sqrt (d : ℝ)) = 1 := by
    have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (by exact_mod_cast hd.le)
    have hdiff : ((x : ℝ) - (y : ℝ) * Real.sqrt d) * ((x : ℝ) + (y : ℝ) * Real.sqrt d) =
        (x : ℝ) ^ 2 - (d : ℝ) * (y : ℝ) ^ 2 := by linear_combination -((y : ℝ) ^ 2) * hsq
    have habs1 : |(x : ℝ) ^ 2 - (d : ℝ) * (y : ℝ) ^ 2| = 1 := by
      rcases hsol with h1 | hm1
      · have hR : (x : ℝ) ^ 2 - (d : ℝ) * (y : ℝ) ^ 2 = 1 := by exact_mod_cast h1
        rw [hR, abs_one]
      · have hR : (x : ℝ) ^ 2 - (d : ℝ) * (y : ℝ) ^ 2 = -1 := by exact_mod_cast hm1
        rw [hR, abs_neg, abs_one]
    have hpos_sum : 0 < (x : ℝ) + (y : ℝ) * Real.sqrt (d : ℝ) := by linarith
    rw [← abs_of_pos hpos_sum, ← abs_mul, hdiff, habs1]
  have hbound : |Real.sqrt (d : ℝ) - (q : ℝ)| < 1 / (2 * (q.den : ℝ) ^ 2) := by
    have hsum_pos : 0 < (x : ℝ) + (y : ℝ) * Real.sqrt (d : ℝ) := by linarith
    have hdiv_eq : |Real.sqrt (d : ℝ) - (q : ℝ)| =
        1 / ((y : ℝ) * ((x : ℝ) + (y : ℝ) * Real.sqrt (d : ℝ))) := by
      rw [hq_val, show Real.sqrt (d : ℝ) - (x : ℝ) / (y : ℝ) =
          -((x : ℝ) - (y : ℝ) * Real.sqrt d) / (y : ℝ) by field_simp [hy_posR.ne']; ring]
      rw [abs_div, abs_neg, abs_of_pos hy_posR]
      have h1 : |(x : ℝ) - (y : ℝ) * Real.sqrt (d : ℝ)| =
          1 / ((x : ℝ) + (y : ℝ) * Real.sqrt (d : ℝ)) :=
        eq_one_div_of_mul_eq_one_left hprod_abs
      rw [h1]
      field_simp [hy_posR.ne', hsum_pos.ne']
    rw [hdiv_eq, hden_eq, one_div_lt_one_div (mul_pos hy_posR hsum_pos) (by positivity)]
    nlinarith
  obtain ⟨n, hn⟩ := Real.exists_rat_eq_convergent hbound
  refine ⟨n, ?_, ?_⟩
  · rw [PaperLib.Dynamics.convNum_eq_num_convergent hirr n, ← hn, hq_num]
  · rw [← Dynamics.den_convergent_eq_convDen hirr n, ← hn, hq_den]
    exact (Int.natAbs_of_nonneg hy.le).symm

/-- **Pell-cycle classification**: for nonsquare `d > 0` and positive integers `x, y > 0`,
`x ^ 2 - d * y ^ 2 = ±1` iff `(x, y)` is the `(k * sqrtCFPeriod d - 1)`-th convergent of `√d`
for some `k ≥ 1`. -/
theorem signedPell_pos_iff_convergent_period_multiple {d x y : ℤ} (hd : 0 < d)
    (hns : ¬ IsSquare d) (hx : 0 < x) (hy : 0 < y) :
    (x ^ 2 - d * y ^ 2 = 1 ∨ x ^ 2 - d * y ^ 2 = -1) ↔
      ∃ k : ℕ, 1 ≤ k ∧
        x = PaperLib.Dynamics.convNum (Real.sqrt d) (k * sqrtCFPeriod d - 1) ∧
        y = (Dynamics.convDen (Real.sqrt d) (k * sqrtCFPeriod d - 1) : ℤ) := by
  constructor
  · intro hsol
    have hirr := (irrational_sqrt_intCast_iff_of_nonneg hd.le).mpr hns
    -- Step 1: Realize `(x, y)` as the `n`-th convergent of `√d` via Legendre's theorem.
    obtain ⟨n, hx_eq, hy_eq⟩ := signedPell_convergent_of_pos hd hns hx hy hsol
    have hy_eqR : (y : ℝ) = (Dynamics.convDen (Real.sqrt d) n : ℝ) := by exact_mod_cast hy_eq
    set L := sqrtCFPeriod d
    set a₀ := ⌊Real.sqrt (d : ℝ)⌋
    set ω := Real.sqrt d + (a₀ : ℝ)
    set t := Dynamics.cfIter (Real.sqrt d) (n + 1)
    set p' := PaperLib.Dynamics.convNumPred (Real.sqrt d) n
    set q' := Dynamics.convDenPred (Real.sqrt d) n
    -- Step 2: Express the complete quotient `t = cfIter (√d) (n + 1)` as `m + ε * √d`.
    have hmob := Dynamics.self_eq_mobius_cfIter hirr n
    rw [← hx_eq, ← hy_eqR] at hmob
    have ht_pos : 0 < t := zero_lt_one.trans (Dynamics.one_lt_cfIter_succ hirr n)
    have hden_pos : 0 < t * (y : ℝ) + (q' : ℝ) := by
      have hq'0 : (0 : ℝ) ≤ (q' : ℝ) := Nat.cast_nonneg q'
      positivity
    have hcross : (Real.sqrt (d : ℝ)) * (t * (y : ℝ) + (q' : ℝ)) = t * (x : ℝ) + (p' : ℝ) :=
      ((div_eq_iff hden_pos.ne').mp hmob.symm).symm
    have hdiff_eq : t * ((x : ℝ) - (y : ℝ) * Real.sqrt (d : ℝ)) =
        (q' : ℝ) * Real.sqrt (d : ℝ) - (p' : ℝ) := by linarith
    set s : ℤ := x ^ 2 - d * y ^ 2
    have hs_sq : s ^ 2 = 1 := by
      rcases hsol with h1 | hm1
      · simp [s, h1]
      · simp [s, hm1]
    have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (by exact_mod_cast hd.le)
    have heul := PaperLib.Dynamics.convNumPred_mul_convDen_sub hirr n
    change p' * (Dynamics.convDen (Real.sqrt d) n : ℤ) - (q' : ℤ) *
      PaperLib.Dynamics.convNum (Real.sqrt d) n = (-1 : ℤ) ^ n at heul
    rw [← hx_eq, ← hy_eq] at heul
    have hts : t * (s : ℝ) = ((d * y * (q' : ℤ) - x * p' : ℤ) : ℝ) +
        (((-1 : ℤ) ^ (n + 1) : ℤ) : ℝ) * Real.sqrt (d : ℝ) := by
      have hmul := congrArg (· * ((x : ℝ) + (y : ℝ) * Real.sqrt (d : ℝ))) hdiff_eq
      have h1 : t * ((x : ℝ) - (y : ℝ) * Real.sqrt d) * ((x : ℝ) + (y : ℝ) * Real.sqrt d) =
          t * (s : ℝ) := by
        dsimp only [s]
        push_cast
        linear_combination -t * (y : ℝ) ^ 2 * hsq
      have h2 : ((q' : ℝ) * Real.sqrt d - (p' : ℝ)) * ((x : ℝ) + (y : ℝ) * Real.sqrt d) =
          ((d * y * (q' : ℤ) - x * p' : ℤ) : ℝ) + (((x * (q' : ℤ) - y * p' : ℤ) : ℝ) *
            Real.sqrt d) := by
        push_cast
        linear_combination (q' : ℝ) * (y : ℝ) * hsq
      have h3 : x * (q' : ℤ) - y * p' = (-1 : ℤ) ^ (n + 1) := by
        rw [pow_succ]
        linear_combination -heul
      rw [h1, h2, h3] at hmul
      exact hmul
    set m : ℤ := s * (d * y * (q' : ℤ) - x * p')
    set ε : ℤ := s * (-1 : ℤ) ^ (n + 1)
    have ht_form : t = (m : ℝ) + (ε : ℝ) * Real.sqrt (d : ℝ) := by
      have hmul := congrArg (· * (s : ℝ)) hts
      have hsR : (s : ℝ) * (s : ℝ) = 1 := by exact_mod_cast (by linarith [hs_sq] : s * s = 1)
      calc t = t * ((s : ℝ) * (s : ℝ)) := by rw [hsR, mul_one]
        _ = (t * (s : ℝ)) * (s : ℝ) := by ring
        _ = (m : ℝ) + (ε : ℝ) * Real.sqrt (d : ℝ) := by
            rw [hmul]; dsimp only [m, ε]; push_cast; ring
    -- Step 3: Galois reducedness of `t` forces `ε = 1`, `m = ⌊√d⌋`, and `L ∣ n + 1`.
    have hε_sq : ε ^ 2 = 1 := by
      have hpow : ((-1 : ℤ) ^ (n + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        simp
      dsimp only [ε]
      nlinarith [hs_sq, hpow]
    have ht_eq_ω : t = Dynamics.cfIter ω (n + 1) :=
      cfIter_sqrt_eq_cfIter_add_floor (n + 1) (by omega)
    have hω_per := isPurelyPeriodicWith_sqrt_add_floor hd hns
    have ht_per := isPurelyPeriodicWith_cfIter hω_per (n + 1)
    rw [← ht_eq_ω] at ht_per
    have ht_qi : Real.IsQuadraticIrrational t :=
      Real.IsPurelyPeriodic.isQuadraticIrrational ⟨L, ht_per⟩
    have ht_red := (Real.isPurelyPeriodic_iff_gt_one_and_conj_mem_Ioo ht_qi).mp ⟨L, ht_per⟩
    have hq_poly : ((1 : ℤ) : ℝ) * t ^ 2 + ((-2 * m : ℤ) : ℝ) * t + ((m ^ 2 - d : ℤ) : ℝ) = 0 := by
      have hεR : (ε : ℝ) ^ 2 = 1 := by exact_mod_cast hε_sq
      rw [ht_form]
      push_cast
      linear_combination (ε : ℝ) ^ 2 * hsq + (d : ℝ) * hεR
    have ht_conj : ht_qi.conj = (m : ℝ) - (ε : ℝ) * Real.sqrt (d : ℝ) := by
      rw [ht_qi.conj_eq_neg_div_sub one_ne_zero hq_poly, ht_form]
      push_cast
      ring
    have hdiff_pos : 0 < 2 * (ε : ℝ) * Real.sqrt (d : ℝ) := by
      have hsub : t - ht_qi.conj = 2 * (ε : ℝ) * Real.sqrt (d : ℝ) := by
        rw [ht_conj, ht_form]
        ring
      linarith [ht_red.1, ht_red.2.2]
    have hε_pos : ε = 1 := by
      have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
      have hεR_pos : 0 < (ε : ℝ) := by nlinarith
      have hε_gt0 : 0 < ε := by exact_mod_cast hεR_pos
      nlinarith [hε_sq]
    have hm_eq : m = a₀ := by
      rw [hε_pos, Int.cast_one, one_mul] at ht_conj ht_form
      exact (Int.floor_eq_iff.mpr ⟨by linarith [ht_red.2.2], by linarith [ht_red.2.1]⟩).symm
    have hcf_self : Dynamics.cfIter ω (n + 1) = ω := by
      rw [← ht_eq_ω, ht_form, hm_eq, hε_pos, Int.cast_one, one_mul, add_comm]
    have hper_n1 : Real.IsPurelyPeriodicWith ω (n + 1) :=
      (Real.isPurelyPeriodicWith_iff_cfIter_eq hω_per.irrational (by omega)).mpr hcf_self
    obtain ⟨k, hk_eq⟩ :=
      (isPrimitivePeriod_sqrt_add_floor hd hns).dvd_of_isPurelyPeriodicWith hper_n1
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk_zero : k = 0 := by omega
      rw [hk_zero, mul_zero] at hk_eq
      omega
    refine ⟨k, hk_pos, ?_, ?_⟩
    · rw [mul_comm, ← hk_eq, Nat.add_sub_cancel]; exact hx_eq
    · rw [mul_comm, ← hk_eq, Nat.add_sub_cancel]; exact hy_eq
  · rintro ⟨k, hk, rfl, rfl⟩
    have hsq := convergent_sqrt_sq_sub_eq_neg_one_pow hd hns hk
    rcases Nat.even_or_odd (k * sqrtCFPeriod d) with he | ho
    · left; simpa [he.neg_one_pow] using hsq
    · right; simpa [ho.neg_one_pow] using hsq

private lemma convNum_sqrt_pos {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    ∀ n : ℕ, 0 < PaperLib.Dynamics.convNum (Real.sqrt d) n := fun n ↦ by
  have hirr := (irrational_sqrt_intCast_iff_of_nonneg hd.le).mpr hns
  have hfl : 1 ≤ ⌊Real.sqrt (d : ℝ)⌋ :=
    Int.le_floor.mpr (by exact_mod_cast (one_lt_sqrt_of_pos_not_isSquare hd hns).le)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · rwa [PaperLib.Dynamics.convNum_zero, Dynamics.cfPartQuot_zero]
    · rw [PaperLib.Dynamics.convNum_one, Dynamics.cfPartQuot_zero]
      have ha1 := Dynamics.one_le_cfPartQuot_succ hirr 0
      nlinarith
    · rw [PaperLib.Dynamics.convNum_add_two]
      have ha := Dynamics.one_le_cfPartQuot_succ hirr (k + 1)
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      nlinarith

/-- When `sqrtCFPeriod d` is even, `(fundamentalPellSolution hd hns).x` and `.y` equal the
`(L - 1)`-th convergent of `√d`. -/
theorem fundamentalPellSolution_eq_convergent_evenPeriod {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d)
    (heven : Even (sqrtCFPeriod d)) :
    (fundamentalPellSolution hd hns).x =
      PaperLib.Dynamics.convNum (Real.sqrt d) (sqrtCFPeriod d - 1) ∧
      (fundamentalPellSolution hd hns).y =
        (Dynamics.convDen (Real.sqrt d) (sqrtCFPeriod d - 1) : ℤ) := by
  set L := sqrtCFPeriod d
  set f := fundamentalPellSolution hd hns
  have hL := sqrtCFPeriod_pos hd hns
  have hirr := (irrational_sqrt_intCast_iff_of_nonneg hd.le).mpr hns
  have hx_f : 1 < f.x := one_lt_x_fundamentalPellSolution hd hns
  have hy_f : 0 < f.y := y_pos_fundamentalPellSolution hd hns
  obtain ⟨k, hk, hfx, hfy⟩ := (signedPell_pos_iff_convergent_period_multiple hd hns
    (by omega) hy_f).mp (Or.inl f.prop)
  have hsol_L : PaperLib.Dynamics.convNum (Real.sqrt d) (L - 1) ^ 2 -
      d * (Dynamics.convDen (Real.sqrt d) (L - 1) : ℤ) ^ 2 = 1 := by
    have h := convergent_sqrt_sq_sub_eq_neg_one_pow hd hns (k := 1) le_rfl
    rw [one_mul] at h
    exact h.trans heven.neg_one_pow
  let uL : PellSolutionGroup d :=
    _root_.Pell.Solution₁.mk (PaperLib.Dynamics.convNum (Real.sqrt d) (L - 1))
      (Dynamics.convDen (Real.sqrt d) (L - 1) : ℤ) hsol_L
  have huL_x : 0 < uL.x := convNum_sqrt_pos hd hns (L - 1)
  have huL_y : 0 < uL.y := by
    have hden := Dynamics.one_le_convDen hirr (L - 1)
    dsimp only [uL]
    rw [_root_.Pell.Solution₁.y_mk]
    omega
  have hmono : Dynamics.convDen (Real.sqrt d) (L - 1) ≤
      Dynamics.convDen (Real.sqrt d) (k * L - 1) := by
    have hle : L - 1 ≤ k * L - 1 := Nat.sub_le_sub_right (Nat.le_mul_of_pos_left L hk) 1
    exact monotone_nat_of_le_succ (fun j ↦ PaperLib.Dynamics.convDen_le_succ hirr j) hle
  have hfy_le : f.y ≤ uL.y := by
    by_cases h1 : 1 < uL.x
    · exact (isFundamental_fundamentalPellSolution hd hns).y_le_y h1 huL_y
    · have hx1 : uL.x = 1 := by omega
      have hup := uL.prop
      rw [hx1] at hup
      nlinarith [huL_y]
  have hy_eq : f.y = (Dynamics.convDen (Real.sqrt d) (L - 1) : ℤ) := by
    have hmonoZ : (Dynamics.convDen (Real.sqrt d) (L - 1) : ℤ) ≤ f.y := by
      rw [hfy]
      exact_mod_cast hmono
    exact le_antisymm hfy_le hmonoZ
  have hx_eq : f.x = PaperLib.Dynamics.convNum (Real.sqrt d) (L - 1) := by
    have hp := f.prop
    rw [hy_eq] at hp
    have hsq_eq : f.x ^ 2 = PaperLib.Dynamics.convNum (Real.sqrt d) (L - 1) ^ 2 := by linarith
    have hux : 0 < PaperLib.Dynamics.convNum (Real.sqrt d) (L - 1) := huL_x
    nlinarith
  exact ⟨hx_eq, hy_eq⟩

private lemma convNum_sqrt_strictMono {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    StrictMono (PaperLib.Dynamics.convNum (Real.sqrt d)) := by
  have hirr := (irrational_sqrt_intCast_iff_of_nonneg hd.le).mpr hns
  have hfl : 1 ≤ ⌊Real.sqrt (d : ℝ)⌋ :=
    Int.le_floor.mpr (by exact_mod_cast (one_lt_sqrt_of_pos_not_isSquare hd hns).le)
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rcases n with _ | k
  · rw [PaperLib.Dynamics.convNum_zero, PaperLib.Dynamics.convNum_one, Dynamics.cfPartQuot_zero]
    have ha1 := Dynamics.one_le_cfPartQuot_succ hirr 0
    nlinarith
  · rw [PaperLib.Dynamics.convNum_add_two]
    have ha := Dynamics.one_le_cfPartQuot_succ hirr (k + 1)
    have h1 := convNum_sqrt_pos hd hns (k + 1)
    have h0 := convNum_sqrt_pos hd hns k
    nlinarith

private lemma convDen_sqrt_monotone {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    Monotone (Dynamics.convDen (Real.sqrt d)) :=
  monotone_nat_of_le_succ fun k ↦
    PaperLib.Dynamics.convDen_le_succ ((irrational_sqrt_intCast_iff_of_nonneg hd.le).mpr hns) k

private lemma pellRealVal_pow {d : ℤ} (hd : 0 ≤ d) (u : PellSolutionGroup d) :
    ∀ k : ℕ, pellRealVal d (u ^ k) = pellRealVal d u ^ k
  | 0 => by simp
  | k + 1 => by rw [pow_succ, pow_succ, pellRealVal_mul hd, pellRealVal_pow hd u k]

/-- When `sqrtCFPeriod d` is odd, `(fundamentalPellSolution hd hns).x` and `.y` equal the
`(2 * L - 1)`-th convergent of `√d`. -/
theorem fundamentalPellSolution_eq_convergent_oddPeriod {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d)
    (hodd : Odd (sqrtCFPeriod d)) :
    (fundamentalPellSolution hd hns).x =
        PaperLib.Dynamics.convNum (Real.sqrt d) (2 * sqrtCFPeriod d - 1) ∧
      (fundamentalPellSolution hd hns).y =
        (Dynamics.convDen (Real.sqrt d) (2 * sqrtCFPeriod d - 1) : ℤ) := by
  set L := sqrtCFPeriod d
  set f := fundamentalPellSolution hd hns
  have hL := sqrtCFPeriod_pos hd hns
  have hirr := (irrational_sqrt_intCast_iff_of_nonneg hd.le).mpr hns
  have hx_f : 1 < f.x := one_lt_x_fundamentalPellSolution hd hns
  have hy_f : 0 < f.y := y_pos_fundamentalPellSolution hd hns
  obtain ⟨k, hk, hfx, hfy⟩ := (signedPell_pos_iff_convergent_period_multiple hd hns
    (by omega) hy_f).mp (Or.inl f.prop)
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1
    have h1 := convergent_sqrt_sq_sub_eq_neg_one_pow hd hns (k := 1) le_rfl
    rw [one_mul] at h1
    have h1' : PaperLib.Dynamics.convNum (Real.sqrt d) (L - 1) ^ 2 -
        d * (Dynamics.convDen (Real.sqrt d) (L - 1) : ℤ) ^ 2 = -1 := h1.trans hodd.neg_one_pow
    have hf1 := f.prop
    rw [hfx, hfy, one_mul] at hf1
    change PaperLib.Dynamics.convNum (Real.sqrt d) (L - 1) ^ 2 -
      d * (Dynamics.convDen (Real.sqrt d) (L - 1) : ℤ) ^ 2 = 1 at hf1
    omega
  have hsol_2L : PaperLib.Dynamics.convNum (Real.sqrt d) (2 * L - 1) ^ 2 -
      d * (Dynamics.convDen (Real.sqrt d) (2 * L - 1) : ℤ) ^ 2 = 1 := by
    have hev : Even (2 * L) := even_two_mul L
    have h := convergent_sqrt_sq_sub_eq_neg_one_pow hd hns (k := 2) (by decide)
    exact h.trans hev.neg_one_pow
  let u2L : PellSolutionGroup d := _root_.Pell.Solution₁.mk _ _ hsol_2L
  have hu2L_x : 0 < u2L.x := convNum_sqrt_pos hd hns (2 * L - 1)
  have hu2L_y : 0 < u2L.y := by
    have hden := Dynamics.one_le_convDen hirr (2 * L - 1)
    dsimp only [u2L]
    rw [_root_.Pell.Solution₁.y_mk]
    omega
  have h1_lt : 1 < u2L.x := by
    by_contra hlt
    have hx1 : u2L.x = 1 := by omega
    have hup := u2L.prop
    rw [hx1] at hup
    nlinarith [hu2L_y]
  have hle1 : f.x ≤ u2L.x := (isFundamental_fundamentalPellSolution hd hns).x_le_x h1_lt
  have hle2 : u2L.x ≤ f.x := by
    rw [hfx]
    have hidx : 2 * L - 1 ≤ k * L - 1 := by
      have hmul : 2 * L ≤ k * L := Nat.mul_le_mul_right L hk2
      omega
    exact (convNum_sqrt_strictMono hd hns).monotone hidx
  have heq_idx :=
    (convNum_sqrt_strictMono hd hns).injective (hfx.symm.trans (le_antisymm hle1 hle2))
  exact ⟨by rw [hfx, heq_idx], by rw [hfy, heq_idx]⟩

/-- **Galois palindromic theorem for `√d`**: for any nonsquare `d > 0`, the partial quotients of
`√d` satisfy `IsPalindromicSqrtPeriod` of period `sqrtCFPeriod d`. -/
theorem sqrt_cfPeriod_palindromic {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    IsPalindromicSqrtPeriod (fun n ↦ (Dynamics.cfPartQuotNat (Real.sqrt d) n : ℤ))
      (sqrtCFPeriod d) := by
  set L : ℕ := sqrtCFPeriod d
  set a₀ : ℤ := ⌊Real.sqrt d⌋
  set ω : ℝ := Real.sqrt d + (a₀ : ℝ)
  have hL : 1 ≤ L := sqrtCFPeriod_pos hd hns
  have hω_per := isPurelyPeriodicWith_sqrt_add_floor hd hns
  have hω_qi := Real.IsPurelyPeriodic.isQuadraticIrrational ⟨L, hω_per⟩
  -- Step 1: Compute the Galois conjugate of `ω = √d + ⌊√d⌋` and match `-1 / ω'` to `cfIter (√d) 1`.
  have hsqrt_qi : Real.IsQuadraticIrrational (Real.sqrt d) := by
    have hadd := hω_qi.sub_intCast a₀
    rwa [show ω - (a₀ : ℝ) = Real.sqrt d by dsimp only [ω]; ring] at hadd
  have hsqrt_conj : hsqrt_qi.conj = -Real.sqrt d := by
    have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (by exact_mod_cast hd.le)
    have hq : ((1 : ℤ) : ℝ) * Real.sqrt d ^ 2 + ((0 : ℤ) : ℝ) * Real.sqrt d +
        ((-d : ℤ) : ℝ) = 0 := by
      push_cast
      linarith
    simpa using hsqrt_qi.conj_eq_neg_div_sub one_ne_zero hq
  have hω_conj : hω_qi.conj = -Int.fract (Real.sqrt d) := by
    rw [Real.IsQuadraticIrrational.conj_eq_of_eq hω_qi (hsqrt_qi.add_intCast a₀) rfl,
      hsqrt_qi.conj_add_intCast a₀, hsqrt_conj, Int.fract]
    ring
  have hrecip_eq : -1 / hω_qi.conj = Dynamics.cfIter (Real.sqrt d) 1 := by
    rw [hω_conj, Dynamics.cfIter_succ, Dynamics.cfIter_zero]
    have hfr0 : Int.fract (Real.sqrt (d : ℝ)) ≠ 0 := fun h0 ↦
      hsqrt_qi.irrational ⟨(a₀ : ℚ),
        by push_cast; linarith [Int.floor_add_fract (Real.sqrt (d : ℝ))]⟩
    field_simp [hfr0]
  -- Step 2: Apply Galois reversal to deduce periodicity, `a L = 2 * a 0`, and palindromicity.
  have hrev := (galoisTheorem_negRecipConj_reversedPeriod hω_qi hω_per).2.2.1
  rw [hrecip_eq] at hrev
  refine ⟨hL, fun i hi ↦ ?_, ?_, fun i hi1 hi2 ↦ ?_⟩
  · dsimp only
    rw [cfPartQuotNat_cast_sqrt hd hns, cfPartQuotNat_cast_sqrt hd hns]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [← cfPartQuot_sqrt_add_intCast_succ d a₀ m,
      show m + 1 + L = (m + L) + 1 by omega, ← cfPartQuot_sqrt_add_intCast_succ d a₀ (m + L),
      show m + L + 1 = (m + 1) + L by omega]
    exact hω_per.period_eq (m + 1)
  · dsimp only
    rw [cfPartQuotNat_cast_sqrt hd hns, cfPartQuotNat_cast_sqrt hd hns]
    have hrevL := hrev (L - 1) (by omega)
    rw [← Dynamics.cfPartQuot_add (Real.sqrt d) 1 (L - 1), show 1 + (L - 1) = L by omega,
      show L - 1 - (L - 1) = 0 by omega] at hrevL
    rw [hrevL, Dynamics.cfPartQuot_zero, Dynamics.cfPartQuot_zero, Int.floor_add_intCast]
    ring
  · dsimp only
    rw [cfPartQuotNat_cast_sqrt hd hns, cfPartQuotNat_cast_sqrt hd hns]
    have hrev_i := hrev (i - 1) (by omega)
    rw [← Dynamics.cfPartQuot_add (Real.sqrt d) 1 (i - 1), show 1 + (i - 1) = i by omega,
      show L - 1 - (i - 1) = L - i by omega] at hrev_i
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ L - i)
    rw [hrev_i, hm, cfPartQuot_sqrt_add_intCast_succ]

/-! ### Section 3: Shanks Distance and Infrastructure Additivity -/

/-- The **Shanks distance** along `k` continued-fraction steps from `ξ : ℝ`. -/
noncomputable def shanksDistance (ξ : ℝ) (k : ℕ) : ℝ :=
  Real.log (∏ i ∈ Finset.range k, Dynamics.cfIter ξ i)

/-- Definitional unfolding of `shanksDistance`. -/
theorem shanksDistance_def (ξ : ℝ) (k : ℕ) :
    shanksDistance ξ k = Real.log (∏ i ∈ Finset.range k, Dynamics.cfIter ξ i) := by
  rw [shanksDistance]

/-- At `k = 0`, the Shanks distance vanishes. -/
@[simp] theorem shanksDistance_zero (ξ : ℝ) : shanksDistance ξ 0 = 0 := by simp [shanksDistance_def]

private lemma cfIter_ne_zero_of_irrational {ξ : ℝ} (hξ : Irrational ξ) (h0 : ξ ≠ 0) :
    ∀ i : ℕ, Dynamics.cfIter ξ i ≠ 0
  | 0 => h0
  | k + 1 => (zero_lt_one.trans (Dynamics.one_lt_cfIter_succ hξ k)).ne'

/-- Step recurrence for `shanksDistance` along the Gauss trajectory of a nonzero irrational `ξ`. -/
@[simp] theorem shanksDistance_succ {ξ : ℝ} (hξ : Irrational ξ) (h0 : ξ ≠ 0) (k : ℕ) :
    shanksDistance ξ (k + 1) = shanksDistance ξ k + Real.log (Dynamics.cfIter ξ k) := by
  have hne := cfIter_ne_zero_of_irrational hξ h0
  have hprod : ∏ i ∈ Finset.range k, Dynamics.cfIter ξ i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne i
  rw [shanksDistance_def, Finset.prod_range_succ, Real.log_mul hprod (hne k), ← shanksDistance_def]

/-- **Shanks infrastructure additivity**:
`shanksDistance ξ (m + n) = shanksDistance ξ m + shanksDistance (Dynamics.cfIter ξ m) n`. -/
theorem shanksDistance_add_cycleStep {ξ : ℝ} (hξ : Irrational ξ) (h0 : ξ ≠ 0) (m n : ℕ) :
    shanksDistance ξ (m + n) = shanksDistance ξ m + shanksDistance (Dynamics.cfIter ξ m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm_irr := Dynamics.irrational_cfIter hξ m
    have hm0 := cfIter_ne_zero_of_irrational hξ h0 m
    rw [← Nat.add_assoc, shanksDistance_succ hξ h0 (m + n), ih,
      shanksDistance_succ hm_irr hm0 n, ← Dynamics.cfIter_add, add_assoc]

/-- Nonnegativity of `shanksDistance ξ k` when `ξ ≥ 1` is irrational. -/
theorem shanksDistance_nonneg {ξ : ℝ} (hξ : Irrational ξ) (h1 : 1 ≤ ξ) (k : ℕ) :
    0 ≤ shanksDistance ξ k := by
  have hge : ∀ i : ℕ, 1 ≤ Dynamics.cfIter ξ i := fun i ↦ by
    cases i with
    | zero => exact h1
    | succ i => exact (Dynamics.one_lt_cfIter_succ hξ i).le
  rw [shanksDistance_def]
  exact Real.log_nonneg (Finset.prod_induction _ (fun x ↦ 1 ≤ x)
    (fun _ _ ha hb ↦ by nlinarith) le_rfl (fun i _ ↦ hge i))

/-- Over a full period `N` of a purely `N`-periodic continued fraction `ξ`, `shanksDistance`
equals `Real.log (Real.periodUnit ξ N)`. -/
theorem shanksDistance_period_eq_log_periodUnit {ξ : ℝ} {N : ℕ}
    (hp : Real.IsPurelyPeriodicWith ξ N) : shanksDistance ξ N = Real.log (Real.periodUnit ξ N) := by
  rw [shanksDistance_def, Real.periodUnit_eq_prod_cfIter hp]

/-- Multiple-period linearity of `shanksDistance` for a purely `N`-periodic continued fraction. -/
theorem shanksDistance_mul_period {ξ : ℝ} {N : ℕ} (hp : Real.IsPurelyPeriodicWith ξ N) (m : ℕ) :
    shanksDistance ξ (m * N) = (m : ℝ) * shanksDistance ξ N := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, shanksDistance_add_cycleStep hp.irrational hp.irrational.ne_zero (m * N) N,
      ih]
    have hiter : ∀ r : ℕ, Dynamics.cfIter ξ (r * N) = ξ := fun r ↦ by
      induction r with
      | zero => simp [Dynamics.cfIter_zero]
      | succ k ihk => rw [Nat.succ_mul, Dynamics.cfIter_add, ihk, hp.cfIter_eq_self]
    rw [hiter m]
    push_cast
    ring

/-- Explicit formula for the period unit of `√d + ⌊√d⌋` in terms of the `(L - 1)`-th convergent
`(p_{L - 1}, q_{L - 1})` of `√d`. -/
theorem periodUnit_sqrt_add_floor_eq {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    Real.periodUnit (Real.sqrt d + (⌊Real.sqrt d⌋ : ℝ)) (sqrtCFPeriod d) =
      (PaperLib.Dynamics.convNum (Real.sqrt d) (sqrtCFPeriod d - 1) : ℝ) +
        (Dynamics.convDen (Real.sqrt d) (sqrtCFPeriod d - 1) : ℝ) * Real.sqrt d := by
  set L : ℕ := sqrtCFPeriod d
  set a₀ : ℤ := ⌊Real.sqrt d⌋
  set ω : ℝ := Real.sqrt d + (a₀ : ℝ)
  have hL : 1 ≤ L := sqrtCFPeriod_pos hd hns
  have hirr := (irrational_sqrt_intCast_iff_of_nonneg hd.le).mpr hns
  have hpal := sqrt_cfPeriod_palindromic hd hns
  have hpal_lt : ∀ i : ℕ, 1 ≤ i → i < L →
      Dynamics.cfPartQuot (Real.sqrt d) (L - i) = Dynamics.cfPartQuot (Real.sqrt d) i := by
    intro i hi1 hi2
    have h := hpal.2.2.2 i hi1 hi2
    dsimp only at h
    rwa [cfPartQuotNat_cast_sqrt hd hns, cfPartQuotNat_cast_sqrt hd hns] at h
  have hq_sub := convDenPred_eq_convNum_sub_of_palindromic hirr hL hpal_lt
  rw [Dynamics.cfPartQuot_zero] at hq_sub
  have hden_add : ∀ k : ℕ, Dynamics.convDen ω k = Dynamics.convDen (Real.sqrt d) k := fun k ↦ by
    rw [Dynamics.convDen_def, Dynamics.convDen_def]
    exact GenContFract.cfDen_congr fun j _ ↦ by
      rw [Dynamics.cfPartQuotNat_def, Dynamics.cfPartQuotNat_def, cfPartQuot_sqrt_add_intCast_succ]
  have hdenPred_add : ∀ k : ℕ,
      Dynamics.convDenPred ω k = Dynamics.convDenPred (Real.sqrt d) k := fun k ↦ by
    cases k with
    | zero => rfl
    | succ k => simp [Dynamics.convDenPred_succ, hden_add]
  have hL_eq : L = (L - 1) + 1 := (Nat.sub_add_cancel hL).symm
  rw [Real.periodUnit_def, hL_eq, Dynamics.convDenPred_succ, hden_add, ← hL_eq, hdenPred_add]
  have hq_subR : (Dynamics.convDenPred (Real.sqrt d) (L - 1) : ℝ) =
      (PaperLib.Dynamics.convNum (Real.sqrt d) (L - 1) : ℝ) -
        (a₀ : ℝ) * (Dynamics.convDen (Real.sqrt d) (L - 1) : ℝ) := by exact_mod_cast hq_sub
  rw [hq_subR]
  dsimp only [ω]
  ring

/-- When `sqrtCFPeriod d` is odd, the `(L - 1)`-th convergent `(p_{L - 1}, q_{L - 1})` of `√d`
solves `x ^ 2 - d * y ^ 2 = -1` and its square generates the fundamental Pell solution. -/
theorem negativePell_fundamentalConvergent_of_oddCFPeriod {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d)
    (hodd : Odd (sqrtCFPeriod d)) :
    PaperLib.Dynamics.convNum (Real.sqrt d) (sqrtCFPeriod d - 1) ^ 2 -
        d * (Dynamics.convDen (Real.sqrt d) (sqrtCFPeriod d - 1) : ℤ) ^ 2 = -1 ∧
      (fundamentalPellSolution hd hns).x =
        PaperLib.Dynamics.convNum (Real.sqrt d) (sqrtCFPeriod d - 1) ^ 2 +
          d * (Dynamics.convDen (Real.sqrt d) (sqrtCFPeriod d - 1) : ℤ) ^ 2 ∧
      (fundamentalPellSolution hd hns).y =
        2 * PaperLib.Dynamics.convNum (Real.sqrt d) (sqrtCFPeriod d - 1) *
          (Dynamics.convDen (Real.sqrt d) (sqrtCFPeriod d - 1) : ℤ) := by
  set L := sqrtCFPeriod d
  set f := fundamentalPellSolution hd hns
  have hL := sqrtCFPeriod_pos hd hns
  have hirr := (irrational_sqrt_intCast_iff_of_nonneg hd.le).mpr hns
  -- Step 1: The `(L - 1)`-th convergent solves negative Pell, so its square `u₂` solves `+1` Pell.
  have hneg : PaperLib.Dynamics.convNum (Real.sqrt d) (L - 1) ^ 2 -
      d * (Dynamics.convDen (Real.sqrt d) (L - 1) : ℤ) ^ 2 = -1 := by
    have h := convergent_sqrt_sq_sub_eq_neg_one_pow hd hns (k := 1) le_rfl
    rw [one_mul] at h
    exact h.trans hodd.neg_one_pow
  set p₀ := PaperLib.Dynamics.convNum (Real.sqrt d) (L - 1)
  set q₀ := (Dynamics.convDen (Real.sqrt d) (L - 1) : ℤ)
  have hsq_pell : (p₀ ^ 2 + d * q₀ ^ 2) ^ 2 - d * (2 * p₀ * q₀) ^ 2 = 1 := by
    linear_combination (p₀ ^ 2 - d * q₀ ^ 2 - 1) * hneg
  let u₂ : PellSolutionGroup d :=
    _root_.Pell.Solution₁.mk (p₀ ^ 2 + d * q₀ ^ 2) (2 * p₀ * q₀) hsq_pell
  have hp₀_pos : 0 < p₀ := convNum_sqrt_pos hd hns (L - 1)
  have hq₀_pos : 0 < q₀ := by
    have hden := Dynamics.one_le_convDen hirr (L - 1)
    dsimp only [q₀]
    omega
  have hu₂_x : 0 < u₂.x := by
    dsimp only [u₂]
    rw [_root_.Pell.Solution₁.x_mk]
    nlinarith [sq_nonneg p₀, sq_nonneg q₀]
  have hu₂_y : 0 < u₂.y := by
    dsimp only [u₂]
    rw [_root_.Pell.Solution₁.y_mk]
    nlinarith
  -- Step 2: Express `u₂ = f ^ m` (`m ≥ 1`) and force `m = 1` using `η < pellRealVal d f`.
  obtain ⟨m, hm⟩ := (isFundamental_fundamentalPellSolution hd hns).eq_pow_of_nonneg hu₂_x hu₂_y.le
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq0 : m = 0 := by omega
    rw [hm_eq0, pow_zero] at hm
    have hy0 : u₂.y = 0 := by rw [hm]; rfl
    omega
  have hf_eq := fundamentalPellSolution_eq_convergent_oddPeriod hd hns hodd
  have hidx_lt : L - 1 < 2 * L - 1 := by omega
  have hp_lt : p₀ < f.x := by rw [hf_eq.1]; exact convNum_sqrt_strictMono hd hns hidx_lt
  have hq_le : q₀ ≤ f.y := by
    rw [hf_eq.2]
    exact Int.ofNat_le.mpr (convDen_sqrt_monotone hd hns hidx_lt.le)
  set η : ℝ := (p₀ : ℝ) + (q₀ : ℝ) * Real.sqrt d
  have hη_pos : 0 < η := by
    have h1 : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Int.cast_pos.mpr hd)
    have h2 : (0 : ℝ) < (p₀ : ℝ) := Int.cast_pos.mpr hp₀_pos
    have h3 : (0 : ℝ) < (q₀ : ℝ) := Int.cast_pos.mpr hq₀_pos
    nlinarith
  have hη_lt_f : η < pellRealVal d f := by
    rw [pellRealVal_def]
    have h1 : (0 : ℝ) ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
    have h2 : (p₀ : ℝ) < (f.x : ℝ) := Int.cast_lt.mpr hp_lt
    have h3 : (q₀ : ℝ) ≤ (f.y : ℝ) := Int.cast_le.mpr hq_le
    nlinarith
  have hsqrt_sq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (by exact_mod_cast hd.le)
  have hu₂_val : pellRealVal d u₂ = η ^ 2 := by
    rw [pellRealVal_def]
    dsimp only [u₂, η]
    rw [_root_.Pell.Solution₁.x_mk, _root_.Pell.Solution₁.y_mk]
    push_cast
    linear_combination -(q₀ : ℝ) ^ 2 * hsqrt_sq
  have hf_pow : pellRealVal d u₂ = pellRealVal d f ^ m := by
    rw [hm, pellRealVal_pow hd.le]
  have hm_eq1 : m = 1 := by
    by_contra hm_ne
    have hm2 : 2 ≤ m := by omega
    have hf1 := one_lt_pellRealVal_fundamentalPellSolution hd hns
    have hle_pow := pow_le_pow_right₀ hf1.le hm2
    have hsq_lt : η ^ 2 < pellRealVal d f ^ 2 := by nlinarith
    linarith
  rw [hm_eq1, pow_one] at hm
  exact ⟨hneg, congrArg _root_.Pell.Solution₁.x hm.symm, congrArg _root_.Pell.Solution₁.y hm.symm⟩

-- Sanity check: `[2; 1, 1, 1, 4]` satisfies `IsPalindromicSqrtPeriod` of period `4`, and
-- `pellRealVal` / `shanksDistance` evaluate trivially at `1` and `0`.
example :
    IsPalindromicSqrtPeriod
      (fun n ↦ match n with
        | 0 => 2
        | k + 1 => [1, 1, 1, 4][k % 4]'(Nat.mod_lt k (by decide))) 4 ∧
      pellRealVal 2 1 = 1 ∧
      shanksDistance (Real.sqrt 2) 0 = 0 := by
  refine ⟨⟨by decide, fun i hi ↦ ?_, rfl, fun i hi1 hi2 ↦ ?_⟩, pellRealVal_one 2,
    shanksDistance_zero _⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [show m + 1 + 4 = (m + 4) + 1 by omega]
    simp
  · interval_cases i <;> rfl

end PaperLib.NumberTheory.Pell

end
