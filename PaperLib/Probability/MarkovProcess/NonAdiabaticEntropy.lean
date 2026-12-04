module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.MarkovProcess.ContinuousMixing
public import PaperLib.Probability.MarkovProcess.CycleFlux

import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Non-Adiabatic Entropy Production and Total Transition Rate

Total escape rate `Matrix.totalTransitionRate` of a continuous-time Markov generator, survival
diagonal lower bounds via uniformization, and non-adiabatic entropy production
`ProbabilityTheory.nonAdiabaticEntropyProd` as a relative-entropy drop against a stationary
reference distribution.

## Main declarations

* `Matrix.totalTransitionRate`, `Matrix.totalTransitionRate_def`,
  `Matrix.totalTransitionRate_eq_neg_trace`, `Matrix.totalTransitionRate_eq_sum_offDiag`,
  `Matrix.totalTransitionRate_nonneg`, `Matrix.departureRate_le_totalTransitionRate`,
  `Matrix.totalTransitionRate_pos_iff`,
  `Matrix.exp_smul_diag_ge_exp_neg_totalTransitionRate`.
* `ProbabilityTheory.nonAdiabaticEntropyProd`, `ProbabilityTheory.nonAdiabaticEntropyProd_def`,
  `ProbabilityTheory.nonAdiabaticEntropyProd_self`,
  `ProbabilityTheory.nonAdiabaticEntropyProd_add`.
-/

public section

open scoped BigOperators Matrix

/-! ### 1. Total transition rate and diagonal survival bound -/

namespace Matrix

section TotalTransitionRate

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Total transition (escape) rate of a finite-state rate matrix `Q`: the sum of departure
rates `∑ i, Q.departureRate i` over all states. -/
def totalTransitionRate (Q : Matrix S S ℝ) : ℝ :=
  ∑ i : S, Q.departureRate i

/-- Definitional expansion of `Matrix.totalTransitionRate`. -/
theorem totalTransitionRate_def (Q : Matrix S S ℝ) :
    Q.totalTransitionRate = ∑ i : S, Q.departureRate i := by
  rfl

/-- For a Markov generator `Q`, the total transition rate equals `-Matrix.trace Q`. -/
theorem totalTransitionRate_eq_neg_trace {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    Q.totalTransitionRate = -Matrix.trace Q := by
  rw [totalTransitionRate_def]
  simp_rw [hQ.departureRate_eq_neg_diag]
  simp [Matrix.trace, Finset.sum_neg_distrib]

/-- Expansion of `Matrix.totalTransitionRate` as a double sum of off-diagonal entries. -/
theorem totalTransitionRate_eq_sum_offDiag (Q : Matrix S S ℝ) :
    Q.totalTransitionRate = ∑ i : S, ∑ j ∈ Finset.univ.erase i, Q i j := by
  simp only [totalTransitionRate_def, departureRate_def]

/-- The total transition rate of any Metzler matrix is nonnegative. -/
theorem totalTransitionRate_nonneg {Q : Matrix S S ℝ} (hQ : Q.IsMetzler) :
    0 ≤ Q.totalTransitionRate :=
  Finset.sum_nonneg fun i _ ↦ departureRate_nonneg hQ i

/-- Each individual state's departure rate is bounded above by `Q.totalTransitionRate` when `Q`
is Metzler. -/
theorem departureRate_le_totalTransitionRate {Q : Matrix S S ℝ} (hQ : Q.IsMetzler) (i : S) :
    Q.departureRate i ≤ Q.totalTransitionRate :=
  Finset.single_le_sum (fun j _ ↦ departureRate_nonneg hQ j) (Finset.mem_univ i)

/-- For a Markov generator `Q`, `0 < Q.totalTransitionRate` if and only if `Q` has at least one
strictly positive off-diagonal transition rate. -/
theorem totalTransitionRate_pos_iff {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    0 < Q.totalTransitionRate ↔ ∃ i j : S, i ≠ j ∧ 0 < Q i j := by
  rw [totalTransitionRate_def,
    Finset.sum_pos_iff_of_nonneg (fun i _ ↦ departureRate_nonneg hQ.isMetzler i)]
  constructor
  · rintro ⟨i, -, hi⟩
    rw [departureRate_def, Finset.sum_pos_iff_of_nonneg
      (fun j hj ↦ hQ.offDiag (Finset.ne_of_mem_erase hj).symm)] at hi
    rcases hi with ⟨j, hj, hij⟩
    exact ⟨i, j, (Finset.ne_of_mem_erase hj).symm, hij⟩
  · rintro ⟨i, j, hij, hpos⟩
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rw [departureRate_def, Finset.sum_pos_iff_of_nonneg
      (fun k hk ↦ hQ.offDiag (Finset.ne_of_mem_erase hk).symm)]
    exact ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩, hpos⟩

/-- Diagonal survival lower bound: for any Markov generator `Q`, time `0 ≤ t`, and state `i`,
the diagonal transition probability satisfies
`exp (-(Q.totalTransitionRate * t)) ≤ exp (t • Q) i i`. -/
theorem exp_smul_diag_ge_exp_neg_totalTransitionRate {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) (i : S) :
    Real.exp (-(Q.totalTransitionRate * t)) ≤ NormedSpace.exp (t • Q) i i := by
  have h := exp_smul_ge_exp_neg_mul_one hQ (totalTransitionRate_nonneg hQ.isMetzler)
    (fun k ↦ departureRate_le_totalTransitionRate hQ.isMetzler k) ht i i
  simpa using h

end TotalTransitionRate

end Matrix

/-! ### 2. Non-adiabatic entropy production -/

namespace ProbabilityTheory

section NonAdiabaticEntropy

variable {S : Type*} [Fintype S]

/-- Non-adiabatic entropy production `D(pInit ‖ pSS) - D(pFinal ‖ pSS)` between initial and
final distributions `pInit` and `pFinal` relative to a reference distribution `pSS`. -/
noncomputable def nonAdiabaticEntropyProd (pInit pFinal pSS : S → ℝ) : ℝ :=
  InformationTheory.discreteKLDiv pInit pSS - InformationTheory.discreteKLDiv pFinal pSS

/-- Definitional expansion of `ProbabilityTheory.nonAdiabaticEntropyProd`. -/
theorem nonAdiabaticEntropyProd_def (pInit pFinal pSS : S → ℝ) :
    nonAdiabaticEntropyProd pInit pFinal pSS =
      InformationTheory.discreteKLDiv pInit pSS - InformationTheory.discreteKLDiv pFinal pSS := by
  rfl

/-- Non-adiabatic entropy production vanishes when initial and final distributions coincide. -/
@[simp, grind =]
theorem nonAdiabaticEntropyProd_self (p pSS : S → ℝ) :
    nonAdiabaticEntropyProd p p pSS = 0 :=
  sub_self _

/-- Additivity of non-adiabatic entropy production along consecutive time intervals. -/
theorem nonAdiabaticEntropyProd_add (p₀ p₁ p₂ pSS : S → ℝ) :
    nonAdiabaticEntropyProd p₀ p₂ pSS =
      nonAdiabaticEntropyProd p₀ p₁ pSS + nonAdiabaticEntropyProd p₁ p₂ pSS := by
  simp only [nonAdiabaticEntropyProd_def]
  ring

end NonAdiabaticEntropy

end ProbabilityTheory
