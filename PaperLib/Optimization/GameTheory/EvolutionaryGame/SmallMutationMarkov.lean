module

public import PaperLib.Optimization.GameTheory.EvolutionaryGame.FixationDynamics
public import PaperLib.Probability.MarkovChain.Unichain
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Mutation-Limit Monomorphic Markov Chains in Finite Populations

This module extends `PaperLib.Optimization.GameTheory.EvolutionaryGame.FixationDynamics` with
comparison laws for finite-population Moran–Fermi fixation probabilities and formalizes the
small-mutation-limit evolutionary Markov chain over monomorphic strategy states `S`
(`2 ≤ Fintype.card S`) under standard Lean axioms:

- **Moran–Fermi fixation comparison API**: payoff-restriction invariance
  (`moranFermiFixationProb_eq_of_payoff_eq`), neutral and constant-pair values
  (`moranFermiFixationProb_self`, `moranFermiFixationProb_of_const_pair`), exponential-sum form
  (`moranFermiFixationProb_eq_sum_exp`), strict `1 / N` bounds under expected-payoff dominance
  (`inv_lt_moranFermiFixationProb_of_payoff_gt`, `moranFermiFixationProb_lt_inv_of_payoff_gt`),
  resident/mutant self-payoff monotonicity (`moranFermiFixationProb_le_of_self_le_resident`,
  `moranFermiFixationProb_le_of_self_le_mutant`), and the `Filter.atTop` risk-dominance wrapper
  (`eventually_moranFermiFixationProb_gt_of_riskDominates`).
- **Transition matrix positivity, unichain structure, and stationary distribution**: strict
  positivity, row-stochasticity, `Matrix.IsUnichain`, unique stationary law
  `smallMutationStationary` via `PaperLib.Probability.MarkovChain.Unichain`, uniform neutral
  limit `1 / |S|`, off-diagonal order preservation, and equivalence transport
  (`smallMutationStationary_comp_equiv`).
- **Exact two-strategy and three-strategy formulas**: exact two-state stationary formula
  `π(sA) = ρ_{sB,sA} / (ρ_{sA,sB} + ρ_{sB,sA})` for arbitrary two-element `S`, general three-state
  Kirchhoff inward-tree stationary weights (`threeStateTreeWeight`, `threeStateStationary`),
  neutral-pair symmetry, and comparison criteria.

## Main definitions

- `PaperLib.GameTheory.smallMutationStationary`: unique stationary probability distribution of
  the small-mutation-limit Markov chain on monomorphic strategy states `S`.
- `PaperLib.GameTheory.threeStateTreeWeight`, `PaperLib.GameTheory.threeStateStationary`:
  Kirchhoff inward spanning-tree weights and normalized three-state stationary distribution.

## Main results

- `PaperLib.GameTheory.moranFermiFixationProb_eq_of_payoff_eq`,
  `PaperLib.GameTheory.moranFermiFixationProb_self`,
  `PaperLib.GameTheory.moranFermiFixationProb_of_const_pair`,
  `PaperLib.GameTheory.moranFermiFixationProb_eq_sum_exp`,
  `PaperLib.GameTheory.inv_lt_moranFermiFixationProb_of_payoff_gt`,
  `PaperLib.GameTheory.moranFermiFixationProb_lt_inv_of_payoff_gt`,
  `PaperLib.GameTheory.moranFermiFixationProb_le_of_self_le_resident`,
  `PaperLib.GameTheory.moranFermiFixationProb_le_of_self_le_mutant`,
  `PaperLib.GameTheory.eventually_moranFermiFixationProb_gt_of_riskDominates`,
  `PaperLib.GameTheory.moranFermiFixationProb_eventually_mul_lt_of_riskDominates`: fixation
  comparison identities, `1 / N` dominance bounds, self-payoff monotonicity, and asymptotic risk
  dominance.
- `PaperLib.GameTheory.isStochasticMatrix_smallMutationTransitionMatrix`,
  `PaperLib.GameTheory.isUnichain_smallMutationTransitionMatrix`,
  `PaperLib.GameTheory.smallMutationStationary_zero_beta`,
  `PaperLib.GameTheory.smallMutationStationary_comp_equiv`: unichain ergodicity, positivity,
  neutral uniformity, and bijection transport.
- `PaperLib.GameTheory.smallMutationStationary_eq_of_card_two`,
  `PaperLib.GameTheory.smallMutationStationary_gt_iff_of_card_two`,
  `PaperLib.GameTheory.smallMutationStationary_gt_iff_payoff_of_card_two`: exact two-strategy
  stationary distribution and dominance characterizations.
- `PaperLib.GameTheory.stationary_fin_three_eq`,
  `PaperLib.GameTheory.smallMutationStationary_fin_three_eq`,
  `PaperLib.GameTheory.stationary_fin_three_eq_of_symmetric_pair`,
  `PaperLib.GameTheory.threeStateTreeWeight_lt_of_row_dom`,
  `PaperLib.GameTheory.smallMutationStationary_fin_three_lt_of_neutral_pair_dom_both`,
  `PaperLib.GameTheory.smallMutationStationary_fin_three_gt_of_neutral_pair_dom_by_third`: exact
  three-strategy Kirchhoff matrix-tree formula, neutral-pair symmetry, and dominance criteria.

## References

- D. Fudenberg and L. A. Imhof, *Imitation processes with small mutations*, Journal of Economic
  Theory (2006), DOI: 10.1016/j.jet.2005.04.006.
- L. A. Imhof, D. Fudenberg, and M. A. Nowak, *Evolutionary cycles of cooperation and defection*,
  Proceedings of the National Academy of Sciences (2005), DOI: 10.1073/pnas.0502589102.
- K. Sigmund, *The Calculus of Selfishness*, Princeton University Press, 2010.
- A. Traulsen, M. A. Nowak, and J. M. Pacheco, *Stochastic dynamics of invasion and fixation*,
  Physical Review E (2006), DOI: 10.1103/physreve.74.011909.
-/

public section

open Filter Matrix ProbabilityTheory
open scoped BigOperators

namespace PaperLib.GameTheory

/-! ### 1. Moran–Fermi fixation identities and comparisons -/

section FixationComparisons

variable {S T : Type*}

/-- Fixation probability depends only on the `2 × 2` payoff restriction to the resident and mutant
strategies. -/
theorem moranFermiFixationProb_eq_of_payoff_eq (A : Matrix S S ℝ) (B : Matrix T T ℝ) (β : ℝ)
    {sB sA : S} {tB tA : T} (N : ℕ) (hAA : A sA sA = B tA tA) (hAB : A sA sB = B tA tB)
    (hBA : A sB sA = B tB tA) (hBB : A sB sB = B tB tB) :
    moranFermiFixationProb A β sB sA N = moranFermiFixationProb B β tB tA N := by
  simp only [moranFermiFixationProb_def, moranFermiStepMinus_def, moranFermiStepPlus_def,
    wellMixedPairPayoffA_def, wellMixedPairPayoffB_def, hAA, hAB, hBA, hBB]

/-- Neutral drift along any constant `2 × 2` payoff restriction: if
`A sA sB = A sB sA = A sB sB = A sA sA`, then `ρ_{sB, sA} = 1 / N` for every `2 ≤ N` and `β`. -/
theorem moranFermiFixationProb_of_const_pair (A : Matrix S S ℝ) (β : ℝ) {sB sA : S} {N : ℕ}
    (hN : 2 ≤ N) (h1 : A sA sB = A sA sA) (h2 : A sB sA = A sA sA) (h3 : A sB sB = A sA sA) :
    moranFermiFixationProb A β sB sA N = 1 / (N : ℝ) := by
  rw [moranFermiFixationProb_def]
  have hterm : ∀ i ∈ Finset.Icc 1 (N - 1),
      (∏ j ∈ Finset.Icc 1 i,
        moranFermiStepMinus A β sA sB N j / moranFermiStepPlus A β sA sB N j) = 1 := by
    intro i hi
    have hiN : i ≤ N - 1 := (Finset.mem_Icc.mp hi).2
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hji : j ≤ i := (Finset.mem_Icc.mp hj).2
    rw [moranFermiStepMinus_div_stepPlus A β sA sB hj1 (by omega)]
    have hdiff : wellMixedPairPayoffA A sA sB N j - wellMixedPairPayoffB A sA sB N j = 0 := by
      simp only [wellMixedPairPayoffA_def, wellMixedPairPayoffB_def, h1, h2, h3]
      ring
    rw [hdiff, mul_zero, Real.exp_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  have hsub : (N - 1 + 1 - 1 : ℕ) = N - 1 := by omega
  rw [hsub, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  ring

/-- Self-invasion fixation probability equals `1 / N` for every `2 ≤ N` and `β`. -/
theorem moranFermiFixationProb_self (A : Matrix S S ℝ) (β : ℝ) (s : S) {N : ℕ} (hN : 2 ≤ N) :
    moranFermiFixationProb A β s s N = 1 / (N : ℝ) :=
  moranFermiFixationProb_of_const_pair A β hN rfl rfl rfl

/-- Exponential-sum representation of `moranFermiFixationProb` for `2 ≤ N`. -/
theorem moranFermiFixationProb_eq_sum_exp (A : Matrix S S ℝ) (β : ℝ) (sB sA : S) {N : ℕ}
    (hN : 2 ≤ N) :
    moranFermiFixationProb A β sB sA N =
      (∑ i ∈ Finset.range N,
        Real.exp (-β * ∑ j ∈ Finset.Icc 1 i,
          (wellMixedPairPayoffA A sA sB N j - wellMixedPairPayoffB A sA sB N j)))⁻¹ := by
  rw [moranFermiFixationProb_def]
  congr 1
  have hrange : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, mul_zero,
    Real.exp_zero]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiN : i ≤ N - 1 := (Finset.mem_Icc.mp hi).2
  have hprod : ∀ j ∈ Finset.Icc 1 i,
      moranFermiStepMinus A β sA sB N j / moranFermiStepPlus A β sA sB N j =
        Real.exp (-β * (wellMixedPairPayoffA A sA sB N j - wellMixedPairPayoffB A sA sB N j)) := by
    intro j hj
    exact moranFermiStepMinus_div_stepPlus A β sA sB (Finset.mem_Icc.mp hj).1
      (by have := (Finset.mem_Icc.mp hj).2; omega)
  rw [Finset.prod_congr rfl hprod, ← Real.exp_sum, Finset.mul_sum]

/-- When `sA` always earns at least as much as `sB` in mixed populations (`1 ≤ k < N`) and
strictly more at some `k`, a single `sA` mutant fixates in `sB` with probability `> 1 / N`. -/
theorem inv_lt_moranFermiFixationProb_of_payoff_gt (A : Matrix S S ℝ) (sA sB : S) {N : ℕ}
    (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β)
    (hge : ∀ k, 1 ≤ k → k < N →
      wellMixedPairPayoffB A sA sB N k ≤ wellMixedPairPayoffA A sA sB N k)
    (hgt : ∃ k, 1 ≤ k ∧ k < N ∧
      wellMixedPairPayoffB A sA sB N k < wellMixedPairPayoffA A sA sB N k) :
    1 / (N : ℝ) < moranFermiFixationProb A β sB sA N := by
  obtain ⟨k₀, hk₀1, hk₀N, hstrict⟩ := hgt
  rw [moranFermiFixationProb_eq_sum_exp A β sB sA hN, one_div]
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hterm_pos : ∀ i ∈ Finset.range N, 0 < Real.exp (-β * ∑ j ∈ Finset.Icc 1 i,
      (wellMixedPairPayoffA A sA sB N j - wellMixedPairPayoffB A sA sB N j)) :=
    fun _ _ ↦ Real.exp_pos _
  have hsum_pos : 0 < ∑ i ∈ Finset.range N, Real.exp (-β * ∑ j ∈ Finset.Icc 1 i,
      (wellMixedPairPayoffA A sA sB N j - wellMixedPairPayoffB A sA sB N j)) :=
    Finset.sum_pos hterm_pos ⟨0, Finset.mem_range.mpr (by omega)⟩
  refine (inv_lt_inv₀ hNpos hsum_pos).mpr ?_
  have hle : ∀ i ∈ Finset.range N,
      Real.exp (-β * ∑ j ∈ Finset.Icc 1 i,
        (wellMixedPairPayoffA A sA sB N j - wellMixedPairPayoffB A sA sB N j)) ≤ 1 := by
    intro i hi
    rw [Real.exp_le_one_iff]
    have hnonneg : 0 ≤ ∑ j ∈ Finset.Icc 1 i,
        (wellMixedPairPayoffA A sA sB N j - wellMixedPairPayoffB A sA sB N j) := by
      refine Finset.sum_nonneg fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjN : j < N := by
        have h1 : j ≤ i := (Finset.mem_Icc.mp hj).2
        have h2 : i < N := Finset.mem_range.mp hi
        omega
      exact sub_nonneg.mpr (hge j hj1 hjN)
    nlinarith
  have hk₀_mem : k₀ ∈ Finset.range N := Finset.mem_range.mpr hk₀N
  have hlt : Real.exp (-β * ∑ j ∈ Finset.Icc 1 k₀,
      (wellMixedPairPayoffA A sA sB N j - wellMixedPairPayoffB A sA sB N j)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hrest : 0 ≤ ∑ j ∈ (Finset.Icc 1 k₀).erase k₀,
        (wellMixedPairPayoffA A sA sB N j - wellMixedPairPayoffB A sA sB N j) := by
      refine Finset.sum_nonneg fun j hj ↦ ?_
      have hj_mem : j ∈ Finset.Icc 1 k₀ := (Finset.mem_erase.mp hj).2
      exact sub_nonneg.mpr (hge j (Finset.mem_Icc.mp hj_mem).1
        (lt_of_le_of_lt (Finset.mem_Icc.mp hj_mem).2 hk₀N))
    have hsplit := Finset.add_sum_erase (Finset.Icc 1 k₀)
      (fun j ↦ wellMixedPairPayoffA A sA sB N j - wellMixedPairPayoffB A sA sB N j)
      (Finset.mem_Icc.mpr ⟨hk₀1, le_rfl⟩)
    have hpos_sum : 0 < ∑ j ∈ Finset.Icc 1 k₀,
        (wellMixedPairPayoffA A sA sB N j - wellMixedPairPayoffB A sA sB N j) := by
      linarith [sub_pos.mpr hstrict]
    nlinarith [hpos_sum]
  have hsum_lt : ∑ i ∈ Finset.range N, Real.exp (-β * ∑ j ∈ Finset.Icc 1 i,
      (wellMixedPairPayoffA A sA sB N j - wellMixedPairPayoffB A sA sB N j)) <
      ∑ _i ∈ Finset.range N, (1 : ℝ) :=
    Finset.sum_lt_sum hle ⟨k₀, hk₀_mem, hlt⟩
  simpa using hsum_lt

/-- Dual `1 / N` bound under the same hypotheses: when `sA` always earns at least as much as `sB`
in mixed populations (`1 ≤ k < N`) and strictly more at some `k`, a single `sB` mutant fixates in
`sA` with probability `< 1 / N`. -/
theorem moranFermiFixationProb_lt_inv_of_payoff_gt (A : Matrix S S ℝ) (sA sB : S) {N : ℕ}
    (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β)
    (hge : ∀ k, 1 ≤ k → k < N →
      wellMixedPairPayoffB A sA sB N k ≤ wellMixedPairPayoffA A sA sB N k)
    (hgt : ∃ k, 1 ≤ k ∧ k < N ∧
      wellMixedPairPayoffB A sA sB N k < wellMixedPairPayoffA A sA sB N k) :
    moranFermiFixationProb A β sA sB N < 1 / (N : ℝ) := by
  obtain ⟨k₀, hk₀1, hk₀N, hstrict⟩ := hgt
  rw [moranFermiFixationProb_eq_sum_exp A β sA sB hN, one_div]
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hswap_le : ∀ j, 1 ≤ j → j < N →
      wellMixedPairPayoffA A sB sA N j ≤ wellMixedPairPayoffB A sB sA N j := by
    intro j hj1 hjN
    have hNj_le : N - j ≤ N := Nat.sub_le N j
    have hsub : N - (N - j) = j := Nat.sub_sub_self (le_of_lt hjN)
    have hLHS : wellMixedPairPayoffA A sB sA N j = wellMixedPairPayoffB A sA sB N (N - j) := by
      rw [wellMixedPairPayoffB_eq_wellMixedPairPayoffA_sub A sA sB hNj_le, hsub]
    rw [hLHS, wellMixedPairPayoffB_eq_wellMixedPairPayoffA_sub A sB sA (le_of_lt hjN)]
    exact hge (N - j) (by omega) (by omega)
  have hswap_lt :
      wellMixedPairPayoffA A sB sA N (N - k₀) < wellMixedPairPayoffB A sB sA N (N - k₀) := by
    have hsub : N - (N - k₀) = k₀ := Nat.sub_sub_self (le_of_lt hk₀N)
    have hLHS : wellMixedPairPayoffA A sB sA N (N - k₀) = wellMixedPairPayoffB A sA sB N k₀ :=
      (wellMixedPairPayoffB_eq_wellMixedPairPayoffA_sub A sA sB (le_of_lt hk₀N)).symm
    rw [hLHS, wellMixedPairPayoffB_eq_wellMixedPairPayoffA_sub A sB sA (Nat.sub_le N k₀), hsub]
    exact hstrict
  have hge_one : ∀ i ∈ Finset.range N,
      (1 : ℝ) ≤ Real.exp (-β * ∑ j ∈ Finset.Icc 1 i,
        (wellMixedPairPayoffA A sB sA N j - wellMixedPairPayoffB A sB sA N j)) := by
    intro i hi
    rw [Real.one_le_exp_iff]
    have hnonpos : ∑ j ∈ Finset.Icc 1 i,
        (wellMixedPairPayoffA A sB sA N j - wellMixedPairPayoffB A sB sA N j) ≤ 0 := by
      refine Finset.sum_nonpos fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjN : j < N := lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (Finset.mem_range.mp hi)
      exact sub_nonpos.mpr (hswap_le j hj1 hjN)
    nlinarith
  have hk_mem : N - k₀ ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hgt_one : (1 : ℝ) < Real.exp (-β * ∑ j ∈ Finset.Icc 1 (N - k₀),
      (wellMixedPairPayoffA A sB sA N j - wellMixedPairPayoffB A sB sA N j)) := by
    rw [Real.one_lt_exp_iff]
    have hrest : ∑ j ∈ (Finset.Icc 1 (N - k₀)).erase (N - k₀),
        (wellMixedPairPayoffA A sB sA N j - wellMixedPairPayoffB A sB sA N j) ≤ 0 := by
      refine Finset.sum_nonpos fun j hj ↦ ?_
      have hj_mem : j ∈ Finset.Icc 1 (N - k₀) := (Finset.mem_erase.mp hj).2
      exact sub_nonpos.mpr (hswap_le j (Finset.mem_Icc.mp hj_mem).1
        (lt_of_le_of_lt (Finset.mem_Icc.mp hj_mem).2 (by omega)))
    have hsplit := Finset.add_sum_erase (Finset.Icc 1 (N - k₀))
      (fun j ↦ wellMixedPairPayoffA A sB sA N j - wellMixedPairPayoffB A sB sA N j)
      (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hneg_sum : ∑ j ∈ Finset.Icc 1 (N - k₀),
        (wellMixedPairPayoffA A sB sA N j - wellMixedPairPayoffB A sB sA N j) < 0 := by
      linarith [sub_neg.mpr hswap_lt]
    nlinarith [hneg_sum]
  have hsum_gt : (N : ℝ) < ∑ i ∈ Finset.range N, Real.exp (-β * ∑ j ∈ Finset.Icc 1 i,
      (wellMixedPairPayoffA A sB sA N j - wellMixedPairPayoffB A sB sA N j)) := by
    have hlt := Finset.sum_lt_sum hge_one ⟨N - k₀, hk_mem, hgt_one⟩
    simpa using hlt
  exact (inv_lt_inv₀ (hNpos.trans hsum_gt) hNpos).mpr hsum_gt

/-- Monotonicity in resident self-payoff: if `sB₁` and `sB₂` have equal cross payoffs with `sA`
and `A sB₁ sB₁ ≤ A sB₂ sB₂`, then `sB₂` resists invasion by `sA` at least as strongly as `sB₁`
(`ρ_{sB₂, sA} ≤ ρ_{sB₁, sA}`) when `0 ≤ β`. -/
theorem moranFermiFixationProb_le_of_self_le_resident (A : Matrix S S ℝ) (sA sB₁ sB₂ : S)
    (hAB : A sA sB₁ = A sA sB₂) (hBA : A sB₁ sA = A sB₂ sA) (hBB : A sB₁ sB₁ ≤ A sB₂ sB₂)
    {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) :
    moranFermiFixationProb A β sB₂ sA N ≤ moranFermiFixationProb A β sB₁ sA N := by
  rw [moranFermiFixationProb_eq_sum_exp A β sB₂ sA hN,
    moranFermiFixationProb_eq_sum_exp A β sB₁ sA hN]
  have hpos : 0 < ∑ i ∈ Finset.range N, Real.exp (-β * ∑ j ∈ Finset.Icc 1 i,
      (wellMixedPairPayoffA A sA sB₁ N j - wellMixedPairPayoffB A sA sB₁ N j)) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨0, Finset.mem_range.mpr (by omega)⟩
  refine inv_anti₀ hpos (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [Finset.mem_range] at hi
  rw [Real.exp_le_exp]
  have hsum : ∑ j ∈ Finset.Icc 1 i,
      (wellMixedPairPayoffA A sA sB₂ N j - wellMixedPairPayoffB A sA sB₂ N j) ≤
      ∑ j ∈ Finset.Icc 1 i,
        (wellMixedPairPayoffA A sA sB₁ N j - wellMixedPairPayoffB A sA sB₁ N j) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hrem : (0 : ℝ) ≤ (N : ℝ) - (j : ℝ) - 1 := by
      have : (j + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ N)
      linarith
    have hA : wellMixedPairPayoffA A sA sB₁ N j = wellMixedPairPayoffA A sA sB₂ N j := by
      simp only [wellMixedPairPayoffA_def, hAB]
    have hB : wellMixedPairPayoffB A sA sB₁ N j ≤ wellMixedPairPayoffB A sA sB₂ N j := by
      simp only [wellMixedPairPayoffB_def, hBA]
      refine div_le_div_of_nonneg_right ?_ hN1.le
      nlinarith
    linarith
  nlinarith

/-- Monotonicity in mutant self-payoff: if `sB₁` and `sB₂` have equal cross payoffs with `sA`
and `A sB₁ sB₁ ≤ A sB₂ sB₂`, then `sB₂` invades `sA` at least as strongly as `sB₁`
(`ρ_{sA, sB₁} ≤ ρ_{sA, sB₂}`) when `0 ≤ β`. -/
theorem moranFermiFixationProb_le_of_self_le_mutant (A : Matrix S S ℝ) (sA sB₁ sB₂ : S)
    (hAB : A sA sB₁ = A sA sB₂) (hBA : A sB₁ sA = A sB₂ sA) (hBB : A sB₁ sB₁ ≤ A sB₂ sB₂)
    {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) :
    moranFermiFixationProb A β sA sB₁ N ≤ moranFermiFixationProb A β sA sB₂ N := by
  rw [moranFermiFixationProb_eq_sum_exp A β sA sB₁ hN,
    moranFermiFixationProb_eq_sum_exp A β sA sB₂ hN]
  have hpos : 0 < ∑ i ∈ Finset.range N, Real.exp (-β * ∑ j ∈ Finset.Icc 1 i,
      (wellMixedPairPayoffA A sB₂ sA N j - wellMixedPairPayoffB A sB₂ sA N j)) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨0, Finset.mem_range.mpr (by omega)⟩
  refine inv_anti₀ hpos (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [Finset.mem_range] at hi
  rw [Real.exp_le_exp]
  have hsum : ∑ j ∈ Finset.Icc 1 i,
      (wellMixedPairPayoffA A sB₁ sA N j - wellMixedPairPayoffB A sB₁ sA N j) ≤
      ∑ j ∈ Finset.Icc 1 i,
        (wellMixedPairPayoffA A sB₂ sA N j - wellMixedPairPayoffB A sB₂ sA N j) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hj1 : (0 : ℝ) ≤ (j : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
      linarith
    have hA : wellMixedPairPayoffA A sB₁ sA N j ≤ wellMixedPairPayoffA A sB₂ sA N j := by
      simp only [wellMixedPairPayoffA_def, hBA]
      refine div_le_div_of_nonneg_right ?_ hN1.le
      nlinarith
    have hB : wellMixedPairPayoffB A sB₁ sA N j = wellMixedPairPayoffB A sB₂ sA N j := by
      simp only [wellMixedPairPayoffB_def, hAB]
    linarith
  nlinarith

/-- Filter version of `moranFermiFixationProb_eventually_gt_of_riskDominates`: if `sA`
risk-dominates `sB` and `0 < β`, then `ρ_{sA, sB} < ρ_{sB, sA}` holds eventually as `N → ∞`. -/
theorem eventually_moranFermiFixationProb_gt_of_riskDominates {A : Matrix S S ℝ} {sA sB : S}
    (hRD : RiskDominates A sA sB) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ N : ℕ in Filter.atTop,
      moranFermiFixationProb A β sA sB N < moranFermiFixationProb A β sB sA N :=
  Filter.eventually_atTop.mpr (moranFermiFixationProb_eventually_gt_of_riskDominates hRD hβ)

/-- Exponential ratio dominance under risk-dominance: if `sA` risk-dominates `sB` and `0 < β`,
then for any `c : ℝ`, `(c * N) * ρ_{sA, sB} < ρ_{sB, sA}` for all sufficiently large `N`. -/
theorem moranFermiFixationProb_eventually_mul_lt_of_riskDominates {A : Matrix S S ℝ} {sA sB : S}
    (hRD : RiskDominates A sA sB) {β : ℝ} (hβ : 0 < β) (c : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (c * (N : ℝ)) * moranFermiFixationProb A β sA sB N <
        moranFermiFixationProb A β sB sA N := by
  rw [riskDominates_iff] at hRD
  let Δ : ℝ := (A sA sA + A sA sB) - (A sB sA + A sB sB)
  have hΔ : 0 < Δ := sub_pos.mpr hRD
  let α : ℝ := β * Δ / 4
  have hα : 0 < α := div_pos (mul_pos hβ hΔ) (by norm_num)
  let γ : ℝ := β * (A sB sB - A sA sA) / 2
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((2 * |γ|) / α)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((4 * (|c| + 1)) / (α * α))
  rw [Filter.eventually_atTop]
  refine ⟨max 2 (max N₁ N₂), fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hNN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have h1 : (2 * |γ|) / α < (N : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast hNN₁)
  have h2 : (4 * (|c| + 1)) / (α * α) < (N : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast hNN₂)
  have hαN1 : 2 * |γ| < α * (N : ℝ) := by
    have hmul : ((2 * |γ|) / α) * α < (N : ℝ) * α := mul_lt_mul_of_pos_right h1 hα
    rw [div_mul_cancel₀ _ hα.ne', mul_comm (N : ℝ) α] at hmul
    exact hmul
  have hαN2 : 4 * (|c| + 1) < (α * α) * (N : ℝ) := by
    have hmul : ((4 * (|c| + 1)) / (α * α)) * (α * α) < (N : ℝ) * (α * α) :=
      mul_lt_mul_of_pos_right h2 (mul_pos hα hα)
    rw [div_mul_cancel₀ _ (mul_pos hα hα).ne', mul_comm (N : ℝ) (α * α)] at hmul
    exact hmul
  let y : ℝ := α * (N : ℝ) + γ
  have hy_lb : (α / 2) * (N : ℝ) ≤ y := by
    have hγ : -|γ| ≤ γ := neg_abs_le γ
    dsimp only [y]
    nlinarith
  have hy_nonneg : 0 ≤ y := le_trans (by positivity) hy_lb
  have hexp_ge : (y + 1) * (y + 1) ≤ Real.exp (2 * y) := by
    have hlin := Real.add_one_le_exp y
    have hmul := mul_self_le_mul_self (by linarith) hlin
    rw [← Real.exp_add] at hmul
    have h2y : y + y = 2 * y := by ring
    rwa [h2y] at hmul
  have hy_sq : c * (N : ℝ) < y * y := by
    have hsq1 : ((α / 2) * (N : ℝ)) * ((α / 2) * (N : ℝ)) ≤ y * y :=
      mul_self_le_mul_self (by positivity) hy_lb
    have hc_le : c ≤ |c| := le_abs_self c
    have hcN : c * (N : ℝ) < (|c| + 1) * (N : ℝ) := by nlinarith
    have hquad : (|c| + 1) * (N : ℝ) < ((α / 2) * (N : ℝ)) * ((α / 2) * (N : ℝ)) := by
      have hid : ((α / 2) * (N : ℝ)) * ((α / 2) * (N : ℝ)) =
          ((α * α) * (N : ℝ)) * (N : ℝ) / 4 := by ring
      rw [hid]
      nlinarith
    linarith
  have hexp_gt : c * (N : ℝ) < Real.exp (2 * y) := by nlinarith
  have hdiv := moranFermiFixationProb_div_symm A β hN2 sA sB
  have harg : (β / 2) * (((N : ℝ) - 2) * A sA sA + (N : ℝ) * A sA sB -
      ((N : ℝ) * A sB sA + ((N : ℝ) - 2) * A sB sB)) = 2 * y := by
    dsimp only [y, α, γ, Δ]
    ring
  rw [harg] at hdiv
  have hpos_f := moranFermiFixationProb_pos A β sA sB N
  have hmul : (c * (N : ℝ)) * moranFermiFixationProb A β sA sB N <
      Real.exp (2 * y) * moranFermiFixationProb A β sA sB N :=
    mul_lt_mul_of_pos_right hexp_gt hpos_f
  have hcancel : Real.exp (2 * y) * moranFermiFixationProb A β sA sB N =
      moranFermiFixationProb A β sB sA N := by
    rw [← hdiv, div_mul_cancel₀ _ hpos_f.ne']
  rwa [hcancel] at hmul

end FixationComparisons

/-! ### 2. Small-mutation transition matrix, unichain property, and stationary distribution -/

section SmallMutationChain

variable {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

/-- Every off-diagonal entry of `smallMutationTransitionMatrix` is strictly positive when `2 ≤ |S|`.
-/
theorem smallMutationTransitionMatrix_apply_pos_of_ne (A : Matrix S S ℝ)
    (hS : 2 ≤ Fintype.card S) (β : ℝ) (N : ℕ) {i j : S} (hji : j ≠ i) :
    0 < smallMutationTransitionMatrix A β N i j := by
  rw [smallMutationTransitionMatrix_apply_of_ne A β N hji]
  have hden : (0 : ℝ) < (Fintype.card S : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hS
    linarith
  exact div_pos (moranFermiFixationProb_pos A β i j N) hden

/-- Every diagonal entry of `smallMutationTransitionMatrix` is strictly positive when `2 ≤ |S|`
and `2 ≤ N`. -/
theorem smallMutationTransitionMatrix_apply_self_pos (A : Matrix S S ℝ)
    (hS : 2 ≤ Fintype.card S) (β : ℝ) {N : ℕ} (hN : 2 ≤ N) (i : S) :
    0 < smallMutationTransitionMatrix A β N i i := by
  rw [smallMutationTransitionMatrix_apply_self]
  have hden : (0 : ℝ) < (Fintype.card S : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hS
    linarith
  have hcard : (Finset.univ.erase i).card = Fintype.card S - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  have hne : (Finset.univ.erase i).Nonempty := by
    rw [← Finset.card_pos, hcard]
    omega
  have hlt : ∑ k ∈ Finset.univ.erase i,
      moranFermiFixationProb A β i k N / ((Fintype.card S : ℝ) - 1) < 1 := by
    calc
      ∑ k ∈ Finset.univ.erase i,
          moranFermiFixationProb A β i k N / ((Fintype.card S : ℝ) - 1)
        < ∑ _k ∈ Finset.univ.erase i, (1 : ℝ) / ((Fintype.card S : ℝ) - 1) := by
          refine Finset.sum_lt_sum_of_nonempty hne fun k _ ↦ ?_
          exact div_lt_div_of_pos_right (moranFermiFixationProb_lt_one A β i k hN) hden
      _ = 1 := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card S),
            Nat.cast_one, one_div, mul_inv_cancel₀ hden.ne']
  linarith

/-- Every entry of `smallMutationTransitionMatrix` is strictly positive when `2 ≤ |S|` and `2 ≤ N`.
-/
theorem smallMutationTransitionMatrix_pos (A : Matrix S S ℝ) (hS : 2 ≤ Fintype.card S) (β : ℝ)
    {N : ℕ} (hN : 2 ≤ N) (i j : S) :
    0 < smallMutationTransitionMatrix A β N i j := by
  by_cases hji : j = i
  · subst hji
    exact smallMutationTransitionMatrix_apply_self_pos A hS β hN j
  · exact smallMutationTransitionMatrix_apply_pos_of_ne A hS β N hji

/-- `smallMutationTransitionMatrix` is row-stochastic when `2 ≤ |S|` and `2 ≤ N`. -/
theorem isStochasticMatrix_smallMutationTransitionMatrix (A : Matrix S S ℝ)
    (hS : 2 ≤ Fintype.card S) (β : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    IsStochasticMatrix (smallMutationTransitionMatrix A β N) := by
  rw [isStochasticMatrix_iff]
  exact ⟨smallMutationTransitionMatrix_nonneg A β hN hS,
    smallMutationTransitionMatrix_sum_row A β N⟩

/-- `smallMutationTransitionMatrix` is unichain when `2 ≤ |S|` and `2 ≤ N`. -/
theorem isUnichain_smallMutationTransitionMatrix (A : Matrix S S ℝ) (hS : 2 ≤ Fintype.card S)
    (β : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    (smallMutationTransitionMatrix A β N).IsUnichain := by
  have hStoch := isStochasticMatrix_smallMutationTransitionMatrix A hS β hN
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hStoch]
  obtain ⟨y⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card S)
  refine ⟨y, fun x ↦ ⟨1, ?_⟩⟩
  rw [pow_one]
  exact smallMutationTransitionMatrix_pos A hS β hN x y

/-- The unique stationary probability distribution of the small-mutation-limit Markov chain on
monomorphic population states `S`. -/
noncomputable def smallMutationStationary (A : Matrix S S ℝ) (hS : 2 ≤ Fintype.card S) (β : ℝ)
    {N : ℕ} (hN : 2 ≤ N) : S → ℝ :=
  (isUnichain_smallMutationTransitionMatrix A hS β hN).stationary

/-- Definitional equality for `smallMutationStationary`. -/
theorem smallMutationStationary_def (A : Matrix S S ℝ) (hS : 2 ≤ Fintype.card S) (β : ℝ) {N : ℕ}
    (hN : 2 ≤ N) :
    smallMutationStationary A hS β hN =
      (isUnichain_smallMutationTransitionMatrix A hS β hN).stationary := by
  rfl

/-- `smallMutationStationary` is a probability distribution on `S`. -/
theorem isProbDist_smallMutationStationary (A : Matrix S S ℝ) (hS : 2 ≤ Fintype.card S)
    (β : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    IsProbDist (smallMutationStationary A hS β hN) := by
  rw [smallMutationStationary_def]
  exact (isUnichain_smallMutationTransitionMatrix A hS β hN).isProbDist_stationary

/-- `smallMutationStationary` is stationary for `smallMutationTransitionMatrix`. -/
theorem isStationaryMeasure_smallMutationStationary (A : Matrix S S ℝ)
    (hS : 2 ≤ Fintype.card S) (β : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    IsStationaryMeasure (smallMutationTransitionMatrix A β N)
      (smallMutationStationary A hS β hN) := by
  rw [smallMutationStationary_def]
  exact (isUnichain_smallMutationTransitionMatrix A hS β hN).isStationaryMeasure_stationary

/-- Any stationary probability distribution for `smallMutationTransitionMatrix` equals
`smallMutationStationary`. -/
theorem eq_smallMutationStationary (A : Matrix S S ℝ) (hS : 2 ≤ Fintype.card S) (β : ℝ) {N : ℕ}
    (hN : 2 ≤ N) {μ : S → ℝ} (hμ_prob : IsProbDist μ)
    (hμ_stat : IsStationaryMeasure (smallMutationTransitionMatrix A β N) μ) :
    μ = smallMutationStationary A hS β hN := by
  rw [smallMutationStationary_def]
  exact (isUnichain_smallMutationTransitionMatrix A hS β hN).eq_stationary hμ_prob hμ_stat

/-- Every strategy receives strictly positive weight under `smallMutationStationary`. -/
theorem smallMutationStationary_pos (A : Matrix S S ℝ) (hS : 2 ≤ Fintype.card S) (β : ℝ)
    {N : ℕ} (hN : 2 ≤ N) (s : S) :
    0 < smallMutationStationary A hS β hN s := by
  have hstat := congrFun (isStationaryMeasure_smallMutationStationary A hS β hN) s
  rw [Matrix.vecMul, dotProduct] at hstat
  have hprob := isProbDist_smallMutationStationary A hS β hN
  obtain ⟨x₀, hx₀⟩ := hprob.exists_pos
  have hx₀_mem : x₀ ∈ Finset.univ := Finset.mem_univ x₀
  have hterm :
      0 < smallMutationStationary A hS β hN x₀ * smallMutationTransitionMatrix A β N x₀ s :=
    mul_pos hx₀ (smallMutationTransitionMatrix_pos A hS β hN x₀ s)
  have hrest : 0 ≤ ∑ x ∈ Finset.univ.erase x₀,
      smallMutationStationary A hS β hN x * smallMutationTransitionMatrix A β N x s :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hprob.nonneg x)
      (smallMutationTransitionMatrix_pos A hS β hN x s).le
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun x ↦ smallMutationStationary A hS β hN x * smallMutationTransitionMatrix A β N x s)
    hx₀_mem
  linarith

/-- At neutral selection (`β = 0`), `smallMutationStationary` is the uniform distribution
`1 / |S|`. -/
theorem smallMutationStationary_zero_beta (A : Matrix S S ℝ) (hS : 2 ≤ Fintype.card S) {N : ℕ}
    (hN : 2 ≤ N) (s : S) :
    smallMutationStationary A hS 0 hN s = (Fintype.card S : ℝ)⁻¹ := by
  let u : S → ℝ := fun _ ↦ (Fintype.card S : ℝ)⁻¹
  have hcard_pos : (0 : ℝ) < Fintype.card S := by
    exact_mod_cast (by omega : 0 < Fintype.card S)
  have hu_prob : IsProbDist u := by
    rw [isProbDist_iff]
    refine ⟨fun _ ↦ by positivity, ?_⟩
    simp [u, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hden : (0 : ℝ) < (Fintype.card S : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hS
    linarith
  have hNpos : (0 : ℝ) < N := by positivity
  have hmat : ∀ i j : S, j ≠ i →
      smallMutationTransitionMatrix A 0 N i j = ((N : ℝ) * ((Fintype.card S : ℝ) - 1))⁻¹ := by
    intro i j hji
    rw [smallMutationTransitionMatrix_apply_of_ne A 0 N hji,
      moranFermiFixationProb_zero_beta A hN i j]
    field_simp
  have hdiag : ∀ i : S,
      smallMutationTransitionMatrix A 0 N i i = 1 - (N : ℝ)⁻¹ := by
    intro i
    rw [smallMutationTransitionMatrix_apply_self]
    have hcongr : ∑ k ∈ Finset.univ.erase i,
        moranFermiFixationProb A 0 i k N / ((Fintype.card S : ℝ) - 1) =
        ∑ _k ∈ Finset.univ.erase i, (1 / (N : ℝ)) / ((Fintype.card S : ℝ) - 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [moranFermiFixationProb_zero_beta A hN i k]
    have hcard : (Finset.univ.erase i).card = Fintype.card S - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card S), Nat.cast_one]
    field_simp [hden.ne', hNpos.ne']
  have hu_stat : IsStationaryMeasure (smallMutationTransitionMatrix A 0 N) u := by
    rw [isStationaryMeasure_iff]
    ext j
    rw [Matrix.vecMul, dotProduct]
    have hpull : ∑ i : S, u i * smallMutationTransitionMatrix A 0 N i j =
        (Fintype.card S : ℝ)⁻¹ * ∑ i : S, smallMutationTransitionMatrix A 0 N i j := by
      rw [← Finset.mul_sum]
    rw [hpull, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hdiag j]
    have hcongr : ∑ i ∈ Finset.univ.erase j, smallMutationTransitionMatrix A 0 N i j =
        ∑ _i ∈ Finset.univ.erase j, ((N : ℝ) * ((Fintype.card S : ℝ) - 1))⁻¹ := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact hmat i j (Finset.ne_of_mem_erase hi).symm
    have hcard : (Finset.univ.erase j).card = Fintype.card S - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
    rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card S), Nat.cast_one]
    have hsum1 : (1 - (N : ℝ)⁻¹) + ((Fintype.card S : ℝ) - 1) *
        ((N : ℝ) * ((Fintype.card S : ℝ) - 1))⁻¹ = 1 := by
      field_simp [hden.ne', hNpos.ne']
      ring
    rw [hsum1, mul_one]
  exact (congrFun (eq_smallMutationStationary A hS 0 hN hu_prob hu_stat) s).symm

/-- Off-diagonal transition ordering in `smallMutationTransitionMatrix` coincides with
fixation-probability ordering. -/
theorem smallMutationTransitionMatrix_lt_iff_moranFermiFixationProb (A : Matrix S S ℝ)
    (hS : 2 ≤ Fintype.card S) (β : ℝ) (N : ℕ) {i j k l : S} (hji : j ≠ i) (hlk : l ≠ k) :
    smallMutationTransitionMatrix A β N i j < smallMutationTransitionMatrix A β N k l ↔
      moranFermiFixationProb A β i j N < moranFermiFixationProb A β k l N := by
  have hden : (0 : ℝ) < (Fintype.card S : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hS
    linarith
  rw [smallMutationTransitionMatrix_apply_of_ne A β N hji,
    smallMutationTransitionMatrix_apply_of_ne A β N hlk, div_lt_div_iff_of_pos_right hden]

/-- Transport of `smallMutationStationary` along any bijection `e : S ≃ T` of strategy types. -/
theorem smallMutationStationary_comp_equiv (A : Matrix S S ℝ) (e : S ≃ T)
    (hS : 2 ≤ Fintype.card S) (hT : 2 ≤ Fintype.card T) (β : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (s : S) :
    smallMutationStationary A hS β hN s =
      smallMutationStationary (A.submatrix e.symm e.symm) hT β hN (e s) := by
  let A' : Matrix T T ℝ := A.submatrix e.symm e.symm
  have hcard : Fintype.card S = Fintype.card T := Fintype.card_congr e
  have hfix : ∀ x y : S,
      moranFermiFixationProb A' β (e x) (e y) N = moranFermiFixationProb A β x y N :=
    fun x y ↦ moranFermiFixationProb_eq_of_payoff_eq A' A β N
      (by simp [A']) (by simp [A']) (by simp [A']) (by simp [A'])
  have hmat : ∀ x y : S,
      smallMutationTransitionMatrix A' β N (e x) (e y) =
        smallMutationTransitionMatrix A β N x y := by
    intro x y
    by_cases hxy : y = x
    · subst hxy
      simp only [smallMutationTransitionMatrix_apply_self, hcard]
      congr 1
      have herase : Finset.univ.erase (e y) = (Finset.univ.erase y).map e.toEmbedding := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
          Equiv.coe_toEmbedding]
        exact ⟨fun hi ↦ ⟨e.symm i, fun h ↦ hi (by rw [← h, e.apply_symm_apply]),
          e.apply_symm_apply i⟩, by rintro ⟨a, ha, rfl⟩; exact e.injective.ne ha⟩
      rw [herase, Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Equiv.coe_toEmbedding, hfix]
    · rw [smallMutationTransitionMatrix_apply_of_ne A β N hxy,
        smallMutationTransitionMatrix_apply_of_ne A' β N (e.injective.ne hxy), hcard, hfix]
  let μ : S → ℝ := fun x ↦ smallMutationStationary A' hT β hN (e x)
  have hprob' := isProbDist_smallMutationStationary A' hT β hN
  have hstat' := isStationaryMeasure_smallMutationStationary A' hT β hN
  have hμ_prob : IsProbDist μ := by
    rw [isProbDist_iff]
    exact ⟨fun x ↦ hprob'.nonneg (e x),
      by rw [e.sum_comp (smallMutationStationary A' hT β hN), hprob'.sum_eq_one]⟩
  have hμ_stat : IsStationaryMeasure (smallMutationTransitionMatrix A β N) μ := by
    rw [isStationaryMeasure_iff]
    ext y
    rw [Matrix.vecMul, dotProduct]
    have hcongr : ∑ x : S, μ x * smallMutationTransitionMatrix A β N x y =
        ∑ x : S, smallMutationStationary A' hT β hN (e x) *
          smallMutationTransitionMatrix A' β N (e x) (e y) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [hmat x y]
    rw [hcongr, e.sum_comp (fun i ↦ smallMutationStationary A' hT β hN i *
      smallMutationTransitionMatrix A' β N i (e y))]
    exact congrFun hstat' (e y)
  exact congrFun (eq_smallMutationStationary A hS β hN hμ_prob hμ_stat).symm s

end SmallMutationChain

/-! ### 3. Exact two-strategy stationary distribution -/

section TwoStateStationary

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Exact closed-form stationary distribution for any two-strategy small-mutation Markov chain
with distinct strategies `sA ≠ sB`: `π(sA) = ρ_{sB, sA} / (ρ_{sA, sB} + ρ_{sB, sA})`. -/
theorem smallMutationStationary_eq_of_card_two (A : Matrix S S ℝ) (hS2 : Fintype.card S = 2)
    (β : ℝ) {N : ℕ} (hN : 2 ≤ N) {sA sB : S} (hne : sA ≠ sB) :
    smallMutationStationary A (by omega) β hN sA =
      moranFermiFixationProb A β sB sA N /
        (moranFermiFixationProb A β sA sB N + moranFermiFixationProb A β sB sA N) := by
  have huniv : (Finset.univ : Finset S) = {sA, sB} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_contra hx
    push Not at hx
    have h3 : ({x, sA, sB} : Finset S).card ≤ Fintype.card S := Finset.card_le_univ _
    have hxA : x ≠ sA := hx.1
    have hxB : x ≠ sB := hx.2
    have hcard3 : ({x, sA, sB} : Finset S).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
      simp [hxA, hxB]
    omega
  have heraseA : Finset.univ.erase sA = ({sB} : Finset S) := by
    rw [huniv]
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxA, rfl | rfl⟩ <;> [exact absurd rfl hxA; rfl]
    · rintro rfl; exact ⟨hne.symm, Or.inr rfl⟩
  have hS : 2 ≤ Fintype.card S := by omega
  have hstat := congrFun (isStationaryMeasure_smallMutationStationary A hS β hN) sA
  have hprob := (isProbDist_smallMutationStationary A hS β hN).sum_eq_one
  rw [huniv, Finset.sum_pair hne] at hprob
  rw [Matrix.vecMul, dotProduct, huniv, Finset.sum_pair hne] at hstat
  have hden1 : (Fintype.card S : ℝ) - 1 = 1 := by
    rw [hS2]; norm_num
  have hAA :
      smallMutationTransitionMatrix A β N sA sA = 1 - moranFermiFixationProb A β sA sB N := by
    rw [smallMutationTransitionMatrix_apply_self, heraseA, Finset.sum_singleton, hden1, div_one]
  have hBA : smallMutationTransitionMatrix A β N sB sA = moranFermiFixationProb A β sB sA N := by
    rw [smallMutationTransitionMatrix_apply_of_ne A β N hne, hden1, div_one]
  rw [hAA, hBA] at hstat
  have hρpos : 0 < moranFermiFixationProb A β sA sB N + moranFermiFixationProb A β sB sA N :=
    add_pos (moranFermiFixationProb_pos _ _ _ _ _) (moranFermiFixationProb_pos _ _ _ _ _)
  have hB : smallMutationStationary A hS β hN sB =
      1 - smallMutationStationary A hS β hN sA := by linarith
  rw [hB] at hstat
  rw [eq_div_iff hρpos.ne']
  linarith

/-- Two-strategy stationary dominance: `π(sA) > π(sB)` if and only if
`ρ_{sB, sA} > ρ_{sA, sB}`. -/
theorem smallMutationStationary_gt_iff_of_card_two (A : Matrix S S ℝ) (hS2 : Fintype.card S = 2)
    (β : ℝ) {N : ℕ} (hN : 2 ≤ N) {sA sB : S} (hne : sA ≠ sB) :
    smallMutationStationary A (by omega) β hN sB <
        smallMutationStationary A (by omega) β hN sA ↔
      moranFermiFixationProb A β sA sB N < moranFermiFixationProb A β sB sA N := by
  rw [smallMutationStationary_eq_of_card_two A hS2 β hN hne,
    smallMutationStationary_eq_of_card_two A hS2 β hN hne.symm,
    add_comm (moranFermiFixationProb A β sB sA N)]
  have hpos : 0 < moranFermiFixationProb A β sA sB N + moranFermiFixationProb A β sB sA N :=
    add_pos (moranFermiFixationProb_pos _ _ _ _ _) (moranFermiFixationProb_pos _ _ _ _ _)
  exact div_lt_div_iff_of_pos_right hpos

/-- Payoff characterization of two-strategy stationary dominance for `2 ≤ N` and `0 < β`:
`π(sA) > π(sB)` if and only if
`(N - 2) * A sA sA + N * A sA sB > N * A sB sA + (N - 2) * A sB sB`. -/
theorem smallMutationStationary_gt_iff_payoff_of_card_two (A : Matrix S S ℝ)
    (hS2 : Fintype.card S = 2) {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 2 ≤ N) {sA sB : S}
    (hne : sA ≠ sB) :
    smallMutationStationary A (by omega) β hN sB <
        smallMutationStationary A (by omega) β hN sA ↔
      (N : ℝ) * A sB sA + ((N : ℝ) - 2) * A sB sB <
        ((N : ℝ) - 2) * A sA sA + (N : ℝ) * A sA sB := by
  rw [smallMutationStationary_gt_iff_of_card_two A hS2 β hN hne,
    moranFermiFixationProb_gt_iff A hβ hN sA sB]

end TwoStateStationary

/-! ### 4. Three-strategy Kirchhoff inward-tree stationary distribution -/

section ThreeStateStationary

/-- Kirchhoff inward spanning-tree weight for vertex `k : Fin 3` of a `3 × 3` matrix `P`:
the sum of edge-weight products over the three spanning arborescences rooted toward `k`. -/
def threeStateTreeWeight (P : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) : ℝ :=
  match k with
  | 0 => P 1 2 * P 2 0 + P 2 1 * P 1 0 + P 1 0 * P 2 0
  | 1 => P 0 2 * P 2 1 + P 2 0 * P 0 1 + P 0 1 * P 2 1
  | 2 => P 0 1 * P 1 2 + P 1 0 * P 0 2 + P 0 2 * P 1 2

/-- Definitional equality for `threeStateTreeWeight`. -/
theorem threeStateTreeWeight_def (P : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) :
    threeStateTreeWeight P k =
      match k with
      | 0 => P 1 2 * P 2 0 + P 2 1 * P 1 0 + P 1 0 * P 2 0
      | 1 => P 0 2 * P 2 1 + P 2 0 * P 0 1 + P 0 1 * P 2 1
      | 2 => P 0 1 * P 1 2 + P 1 0 * P 0 2 + P 0 2 * P 1 2 := by
  rfl

/-- Kirchhoff tree weight for state `0` on `Fin 3`. -/
@[simp]
theorem threeStateTreeWeight_zero (P : Matrix (Fin 3) (Fin 3) ℝ) :
    threeStateTreeWeight P 0 = P 1 2 * P 2 0 + P 2 1 * P 1 0 + P 1 0 * P 2 0 := by
  rfl

/-- Kirchhoff tree weight for state `1` on `Fin 3`. -/
@[simp]
theorem threeStateTreeWeight_one (P : Matrix (Fin 3) (Fin 3) ℝ) :
    threeStateTreeWeight P 1 = P 0 2 * P 2 1 + P 2 0 * P 0 1 + P 0 1 * P 2 1 := by
  rfl

/-- Kirchhoff tree weight for state `2` on `Fin 3`. -/
@[simp]
theorem threeStateTreeWeight_two (P : Matrix (Fin 3) (Fin 3) ℝ) :
    threeStateTreeWeight P 2 = P 0 1 * P 1 2 + P 1 0 * P 0 2 + P 0 2 * P 1 2 := by
  rfl

/-- Normalized three-state stationary distribution candidate constructed from
`threeStateTreeWeight`. -/
noncomputable def threeStateStationary (P : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) : ℝ :=
  threeStateTreeWeight P k /
    (threeStateTreeWeight P 0 + threeStateTreeWeight P 1 + threeStateTreeWeight P 2)

/-- Definitional equality for `threeStateStationary`. -/
theorem threeStateStationary_def (P : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) :
    threeStateStationary P k =
      threeStateTreeWeight P k /
        (threeStateTreeWeight P 0 + threeStateTreeWeight P 1 + threeStateTreeWeight P 2) := by
  rfl

/-- Every `threeStateTreeWeight P k` is strictly positive when all off-diagonal entries of `P` are
strictly positive. -/
theorem threeStateTreeWeight_pos {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hoff : ∀ i j : Fin 3, i ≠ j → 0 < P i j) (k : Fin 3) :
    0 < threeStateTreeWeight P k := by
  rw [threeStateTreeWeight_def]
  fin_cases k <;> dsimp only
  · have h12 := hoff 1 2 (by decide)
    have h20 := hoff 2 0 (by decide)
    have h21 := hoff 2 1 (by decide)
    have h10 := hoff 1 0 (by decide)
    positivity
  · have h02 := hoff 0 2 (by decide)
    have h21 := hoff 2 1 (by decide)
    have h20 := hoff 2 0 (by decide)
    have h01 := hoff 0 1 (by decide)
    positivity
  · have h01 := hoff 0 1 (by decide)
    have h12 := hoff 1 2 (by decide)
    have h10 := hoff 1 0 (by decide)
    have h02 := hoff 0 2 (by decide)
    positivity

/-- `threeStateStationary P` is a probability distribution whenever all off-diagonal entries of
`P` are strictly positive. -/
theorem isProbDist_threeStateStationary {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hoff : ∀ i j : Fin 3, i ≠ j → 0 < P i j) :
    IsProbDist (threeStateStationary P) := by
  have h0 := threeStateTreeWeight_pos hoff 0
  have h1 := threeStateTreeWeight_pos hoff 1
  have h2 := threeStateTreeWeight_pos hoff 2
  have htot : 0 < threeStateTreeWeight P 0 + threeStateTreeWeight P 1 +
      threeStateTreeWeight P 2 := by linarith
  rw [isProbDist_iff]
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [threeStateStationary_def]
    exact div_nonneg (threeStateTreeWeight_pos hoff k).le htot.le
  · rw [Fin.sum_univ_three, threeStateStationary_def, threeStateStationary_def,
      threeStateStationary_def]
    field_simp

/-- `threeStateStationary P` satisfies `IsStationaryMeasure P` for any row-stochastic `3 × 3`
matrix `P` with positive off-diagonal entries. -/
theorem isStationaryMeasure_threeStateStationary {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hStoch : IsStochasticMatrix P) (hoff : ∀ i j : Fin 3, i ≠ j → 0 < P i j) :
    IsStationaryMeasure P (threeStateStationary P) := by
  have h0 := threeStateTreeWeight_pos hoff 0
  have h1 := threeStateTreeWeight_pos hoff 1
  have h2 := threeStateTreeWeight_pos hoff 2
  have htot : 0 < threeStateTreeWeight P 0 + threeStateTreeWeight P 1 +
      threeStateTreeWeight P 2 := by linarith
  have hr0 := hStoch.row_sum 0
  have hr1 := hStoch.row_sum 1
  have hr2 := hStoch.row_sum 2
  rw [Fin.sum_univ_three] at hr0 hr1 hr2
  have hP00 : P 0 0 = 1 - P 0 1 - P 0 2 := by linarith
  have hP11 : P 1 1 = 1 - P 1 0 - P 1 2 := by linarith
  have hP22 : P 2 2 = 1 - P 2 0 - P 2 1 := by linarith
  rw [isStationaryMeasure_iff]
  ext k
  rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  fin_cases k
  · change threeStateStationary P 0 * P 0 0 + threeStateStationary P 1 * P 1 0 +
        threeStateStationary P 2 * P 2 0 = threeStateStationary P 0
    rw [hP00, threeStateStationary_def, threeStateStationary_def, threeStateStationary_def]
    field_simp [htot.ne']
    rw [threeStateTreeWeight_def, threeStateTreeWeight_def, threeStateTreeWeight_def]
    ring
  · change threeStateStationary P 0 * P 0 1 + threeStateStationary P 1 * P 1 1 +
        threeStateStationary P 2 * P 2 1 = threeStateStationary P 1
    rw [hP11, threeStateStationary_def, threeStateStationary_def, threeStateStationary_def]
    field_simp [htot.ne']
    rw [threeStateTreeWeight_def, threeStateTreeWeight_def, threeStateTreeWeight_def]
    ring
  · change threeStateStationary P 0 * P 0 2 + threeStateStationary P 1 * P 1 2 +
        threeStateStationary P 2 * P 2 2 = threeStateStationary P 2
    rw [hP22, threeStateStationary_def, threeStateStationary_def, threeStateStationary_def]
    field_simp [htot.ne']
    rw [threeStateTreeWeight_def, threeStateTreeWeight_def, threeStateTreeWeight_def]
    ring

/-- Any row-stochastic `3 × 3` matrix with strictly positive off-diagonal entries is unichain. -/
theorem isUnichain_fin_three_of_offDiag_pos {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hStoch : IsStochasticMatrix P) (hoff : ∀ i j : Fin 3, i ≠ j → 0 < P i j) :
    P.IsUnichain := by
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hStoch]
  refine ⟨0, fun x ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    refine ⟨0, ?_⟩
    simp
  · refine ⟨1, ?_⟩
    rw [pow_one]
    exact hoff x 0 hx0

/-- Characterization of the unique stationary distribution of any unichain `3 × 3` matrix with
strictly positive off-diagonal entries via `threeStateStationary`. -/
theorem stationary_fin_three_eq {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hStoch : IsStochasticMatrix P) (hoff : ∀ i j : Fin 3, i ≠ j → 0 < P i j) :
    (isUnichain_fin_three_of_offDiag_pos hStoch hoff).stationary = threeStateStationary P :=
  ((isUnichain_fin_three_of_offDiag_pos hStoch hoff).eq_stationary
    (isProbDist_threeStateStationary hoff)
    (isStationaryMeasure_threeStateStationary hStoch hoff)).symm

/-- Exact Kirchhoff tree-weight formula for `smallMutationStationary` on `Fin 3`. -/
theorem smallMutationStationary_fin_three_eq (A : Matrix (Fin 3) (Fin 3) ℝ) (β : ℝ)
    {N : ℕ} (hN : 2 ≤ N) :
    smallMutationStationary A (by simp) β hN =
      threeStateStationary (smallMutationTransitionMatrix A β N) := by
  have hoff : ∀ i j : Fin 3, i ≠ j → 0 < smallMutationTransitionMatrix A β N i j :=
    fun i j hij ↦ smallMutationTransitionMatrix_apply_pos_of_ne A (by simp) β N hij.symm
  exact (eq_smallMutationStationary A (by simp) β hN
    (isProbDist_threeStateStationary hoff)
    (isStationaryMeasure_threeStateStationary
      (isStochasticMatrix_smallMutationTransitionMatrix A (by simp) β hN) hoff)).symm

/-- Stationary mass ratio on `Fin 3` equals the ratio of Kirchhoff inward-tree weights. -/
theorem smallMutationStationary_fin_three_ratio (A : Matrix (Fin 3) (Fin 3) ℝ) (β : ℝ)
    {N : ℕ} (hN : 2 ≤ N) (i j : Fin 3) :
    smallMutationStationary A (by simp) β hN i /
        smallMutationStationary A (by simp) β hN j =
      threeStateTreeWeight (smallMutationTransitionMatrix A β N) i /
        threeStateTreeWeight (smallMutationTransitionMatrix A β N) j := by
  rw [smallMutationStationary_fin_three_eq, threeStateStationary_def, threeStateStationary_def]
  have hoff : ∀ a b : Fin 3, a ≠ b → 0 < smallMutationTransitionMatrix A β N a b :=
    fun a b hab ↦ smallMutationTransitionMatrix_apply_pos_of_ne A (by simp) β N hab.symm
  have h0 := threeStateTreeWeight_pos hoff 0
  have h1 := threeStateTreeWeight_pos hoff 1
  have h2 := threeStateTreeWeight_pos hoff 2
  have htot : threeStateTreeWeight (smallMutationTransitionMatrix A β N) 0 +
      threeStateTreeWeight (smallMutationTransitionMatrix A β N) 1 +
      threeStateTreeWeight (smallMutationTransitionMatrix A β N) 2 ≠ 0 := by linarith
  exact div_div_div_cancel_right₀ htot _ _

/-- Two states `0` and `1` in a three-state matrix with symmetric mutual transitions and
matching transitions to/from state `2` receive equal `threeStateStationary` probability. -/
theorem stationary_fin_three_eq_of_symmetric_pair (P : Matrix (Fin 3) (Fin 3) ℝ)
    (h01 : P 0 1 = P 1 0) (h02 : P 0 2 = P 1 2) (h20 : P 2 0 = P 2 1) :
    threeStateStationary P 0 = threeStateStationary P 1 := by
  rw [threeStateStationary_def, threeStateStationary_def]
  congr 1
  simp only [threeStateTreeWeight_def]
  rw [h01, h02, h20]

/-- Exact Kirchhoff weight difference identity between states `1` and `0` on `Fin 3`:
`w(1) - w(0) = (P 0 2 * P 2 1 - P 1 2 * P 2 0) + (P 0 1 - P 1 0) * (P 2 0 + P 2 1)`. -/
theorem threeStateTreeWeight_sub_eq (P : Matrix (Fin 3) (Fin 3) ℝ) :
    threeStateTreeWeight P 1 - threeStateTreeWeight P 0 =
      (P 0 2 * P 2 1 - P 1 2 * P 2 0) + (P 0 1 - P 1 0) * (P 2 0 + P 2 1) := by
  rw [threeStateTreeWeight_def, threeStateTreeWeight_def]
  ring

/-- Three-state stationary dominance criterion: if `P 1 2 * P 2 0 ≤ P 0 2 * P 2 1`,
`P 1 0 < P 0 1`, and `0 < P 2 0 + P 2 1`, then `w(0) < w(1)`. -/
theorem threeStateTreeWeight_lt_of_row_dom {P : Matrix (Fin 3) (Fin 3) ℝ}
    (h02 : P 1 2 * P 2 0 ≤ P 0 2 * P 2 1) (h01 : P 1 0 < P 0 1) (h2 : 0 < P 2 0 + P 2 1) :
    threeStateTreeWeight P 0 < threeStateTreeWeight P 1 := by
  have hdiff : 0 < threeStateTreeWeight P 1 - threeStateTreeWeight P 0 := by
    rw [threeStateTreeWeight_sub_eq]
    have h1 : 0 ≤ P 0 2 * P 2 1 - P 1 2 * P 2 0 := sub_nonneg.mpr h02
    have h2' : 0 < (P 0 1 - P 1 0) * (P 2 0 + P 2 1) := mul_pos (sub_pos.mpr h01) h2
    linarith [h1, h2']
  linarith

/-- In a three-strategy evolutionary game on `Fin 3` where strategies `0` and `1` have equal
payoffs on `{0, 1}` (`A 0 1 = A 1 0 = A 1 1 = A 0 0`) and both `0` and `1` risk-dominate `2`,
for `0 < β` and all sufficiently large population sizes `N`, `smallMutationStationary` assigns
strictly lower stationary weight to `2` than to both `0` and `1`. -/
theorem smallMutationStationary_fin_three_lt_of_neutral_pair_dom_both
    (A : Matrix (Fin 3) (Fin 3) ℝ) (h01 : A 0 1 = A 0 0) (h10 : A 1 0 = A 0 0)
    (h11 : A 1 1 = A 0 0) {β : ℝ} (hβ : 0 < β)
    (hRD0 : RiskDominates A 0 2) (hRD1 : RiskDominates A 1 2) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (hN : 2 ≤ N),
      smallMutationStationary A (by simp) β hN 2 <
        smallMutationStationary A (by simp) β hN 0 ∧
      smallMutationStationary A (by simp) β hN 2 <
        smallMutationStationary A (by simp) β hN 1 := by
  filter_upwards [eventually_moranFermiFixationProb_gt_of_riskDominates hRD0 hβ,
    eventually_moranFermiFixationProb_gt_of_riskDominates hRD1 hβ]
    with N hgt0 hgt1 hN
  have hρ01 : moranFermiFixationProb A β 0 1 N = 1 / (N : ℝ) :=
    moranFermiFixationProb_of_const_pair A β hN (h10.trans h11.symm)
      (h01.trans h11.symm) h11.symm
  have hρ10 : moranFermiFixationProb A β 1 0 N = 1 / (N : ℝ) :=
    moranFermiFixationProb_of_const_pair A β hN h01 h10 h11
  let P := smallMutationTransitionMatrix A β N
  have hoff : ∀ i j : Fin 3, i ≠ j → 0 < P i j :=
    fun i j hij ↦ smallMutationTransitionMatrix_apply_pos_of_ne A (by simp) β N hij.symm
  have htot :
      0 < threeStateTreeWeight P 0 + threeStateTreeWeight P 1 + threeStateTreeWeight P 2 := by
    linarith [threeStateTreeWeight_pos hoff 0, threeStateTreeWeight_pos hoff 1,
      threeStateTreeWeight_pos hoff 2]
  have hP01_eq : P 0 1 = P 1 0 := by
    simp only [P, smallMutationTransitionMatrix_apply_of_ne A β N (by decide : (1 : Fin 3) ≠ 0),
      smallMutationTransitionMatrix_apply_of_ne A β N (by decide : (0 : Fin 3) ≠ 1), hρ01, hρ10]
  have h02_lt : P 0 2 < P 2 0 := by
    rw [smallMutationTransitionMatrix_lt_iff_moranFermiFixationProb A (by simp) β N
      (by decide : (2 : Fin 3) ≠ 0) (by decide : (0 : Fin 3) ≠ 2)]
    exact hgt0
  have h12_lt : P 1 2 < P 2 1 := by
    rw [smallMutationTransitionMatrix_lt_iff_moranFermiFixationProb A (by simp) β N
      (by decide : (2 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2)]
    exact hgt1
  have hP01_pos : 0 < P 0 1 := hoff 0 1 (by decide)
  have hP10_pos : 0 < P 1 0 := hoff 1 0 (by decide)
  have hP02_pos : 0 < P 0 2 := hoff 0 2 (by decide)
  have hP12_pos : 0 < P 1 2 := hoff 1 2 (by decide)
  have hlt0 : threeStateTreeWeight P 2 < threeStateTreeWeight P 0 := by
    rw [threeStateTreeWeight_two, threeStateTreeWeight_zero, hP01_eq]
    have h1 : P 1 0 * P 1 2 < P 2 1 * P 1 0 := by
      rw [mul_comm (P 2 1) (P 1 0)]
      exact mul_lt_mul_of_pos_left h12_lt hP10_pos
    have h2 : P 1 0 * P 0 2 < P 1 0 * P 2 0 := mul_lt_mul_of_pos_left h02_lt hP10_pos
    have h3 : P 0 2 * P 1 2 < P 1 2 * P 2 0 := by
      rw [mul_comm (P 1 2) (P 2 0)]
      exact mul_lt_mul_of_pos_right h02_lt hP12_pos
    linarith
  have hlt1 : threeStateTreeWeight P 2 < threeStateTreeWeight P 1 := by
    rw [threeStateTreeWeight_two, threeStateTreeWeight_one, ← hP01_eq]
    have h1 : P 0 1 * P 1 2 < P 0 1 * P 2 1 := mul_lt_mul_of_pos_left h12_lt hP01_pos
    have h2 : P 0 1 * P 0 2 < P 2 0 * P 0 1 := by
      rw [mul_comm (P 2 0) (P 0 1)]
      exact mul_lt_mul_of_pos_left h02_lt hP01_pos
    have h3 : P 0 2 * P 1 2 < P 0 2 * P 2 1 := mul_lt_mul_of_pos_left h12_lt hP02_pos
    linarith
  simp only [smallMutationStationary_fin_three_eq, threeStateStationary_def]
  exact ⟨div_lt_div_of_pos_right hlt0 htot, div_lt_div_of_pos_right hlt1 htot⟩

/-- In a three-strategy evolutionary game on `Fin 3` where strategies `0` and `1` have equal
payoffs on `{0, 1}` (`A 0 1 = A 1 0 = A 1 1 = A 0 0`) and `2` risk-dominates both `0` and `1`,
for `0 < β` and all sufficiently large population sizes `N`, `smallMutationStationary` assigns
strictly higher stationary weight to `2` than to both `0` and `1`. -/
theorem smallMutationStationary_fin_three_gt_of_neutral_pair_dom_by_third
    (A : Matrix (Fin 3) (Fin 3) ℝ) (h01 : A 0 1 = A 0 0) (h10 : A 1 0 = A 0 0)
    (h11 : A 1 1 = A 0 0) {β : ℝ} (hβ : 0 < β)
    (hRD0 : RiskDominates A 2 0) (hRD1 : RiskDominates A 2 1) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (hN : 2 ≤ N),
      smallMutationStationary A (by simp) β hN 0 <
        smallMutationStationary A (by simp) β hN 2 ∧
      smallMutationStationary A (by simp) β hN 1 <
        smallMutationStationary A (by simp) β hN 2 := by
  filter_upwards [eventually_moranFermiFixationProb_gt_of_riskDominates hRD0 hβ,
    eventually_moranFermiFixationProb_gt_of_riskDominates hRD1 hβ]
    with N hgt0 hgt1 hN
  have hρ01 : moranFermiFixationProb A β 0 1 N = 1 / (N : ℝ) :=
    moranFermiFixationProb_of_const_pair A β hN (h10.trans h11.symm)
      (h01.trans h11.symm) h11.symm
  have hρ10 : moranFermiFixationProb A β 1 0 N = 1 / (N : ℝ) :=
    moranFermiFixationProb_of_const_pair A β hN h01 h10 h11
  let P := smallMutationTransitionMatrix A β N
  have hoff : ∀ i j : Fin 3, i ≠ j → 0 < P i j :=
    fun i j hij ↦ smallMutationTransitionMatrix_apply_pos_of_ne A (by simp) β N hij.symm
  have htot :
      0 < threeStateTreeWeight P 0 + threeStateTreeWeight P 1 + threeStateTreeWeight P 2 := by
    linarith [threeStateTreeWeight_pos hoff 0, threeStateTreeWeight_pos hoff 1,
      threeStateTreeWeight_pos hoff 2]
  have hP01_eq : P 0 1 = P 1 0 := by
    simp only [P, smallMutationTransitionMatrix_apply_of_ne A β N (by decide : (1 : Fin 3) ≠ 0),
      smallMutationTransitionMatrix_apply_of_ne A β N (by decide : (0 : Fin 3) ≠ 1), hρ01, hρ10]
  have h20_lt : P 2 0 < P 0 2 := by
    rw [smallMutationTransitionMatrix_lt_iff_moranFermiFixationProb A (by simp) β N
      (by decide : (0 : Fin 3) ≠ 2) (by decide : (2 : Fin 3) ≠ 0)]
    exact hgt0
  have h21_lt : P 2 1 < P 1 2 := by
    rw [smallMutationTransitionMatrix_lt_iff_moranFermiFixationProb A (by simp) β N
      (by decide : (1 : Fin 3) ≠ 2) (by decide : (2 : Fin 3) ≠ 1)]
    exact hgt1
  have hP01_pos : 0 < P 0 1 := hoff 0 1 (by decide)
  have hP10_pos : 0 < P 1 0 := hoff 1 0 (by decide)
  have hP02_pos : 0 < P 0 2 := hoff 0 2 (by decide)
  have hP12_pos : 0 < P 1 2 := hoff 1 2 (by decide)
  have hlt0 : threeStateTreeWeight P 0 < threeStateTreeWeight P 2 := by
    rw [threeStateTreeWeight_zero, threeStateTreeWeight_two, hP01_eq]
    have h1 : P 1 2 * P 2 0 < P 0 2 * P 1 2 := by
      rw [mul_comm (P 1 2) (P 2 0)]
      exact mul_lt_mul_of_pos_right h20_lt hP12_pos
    have h2 : P 2 1 * P 1 0 < P 1 0 * P 1 2 := by
      rw [mul_comm (P 2 1) (P 1 0)]
      exact mul_lt_mul_of_pos_left h21_lt hP10_pos
    have h3 : P 1 0 * P 2 0 < P 1 0 * P 0 2 := mul_lt_mul_of_pos_left h20_lt hP10_pos
    linarith
  have hlt1 : threeStateTreeWeight P 1 < threeStateTreeWeight P 2 := by
    rw [threeStateTreeWeight_one, threeStateTreeWeight_two, ← hP01_eq]
    have h1 : P 0 2 * P 2 1 < P 0 2 * P 1 2 := mul_lt_mul_of_pos_left h21_lt hP02_pos
    have h2 : P 2 0 * P 0 1 < P 0 1 * P 0 2 := by
      rw [mul_comm (P 2 0) (P 0 1)]
      exact mul_lt_mul_of_pos_left h20_lt hP01_pos
    have h3 : P 0 1 * P 2 1 < P 0 1 * P 1 2 := mul_lt_mul_of_pos_left h21_lt hP01_pos
    linarith
  simp only [smallMutationStationary_fin_three_eq, threeStateStationary_def]
  exact ⟨div_lt_div_of_pos_right hlt0 htot, div_lt_div_of_pos_right hlt1 htot⟩

/-- Kirchhoff tree-weight dominance `w_1(P) < w_0(P)` when outgoing transitions from `0` into `1`
and `2` are bounded by `(1 / 2) * P 1 0` (`2 * P 0 1 ≤ P 1 0`, `2 * P 0 2 ≤ P 1 0`, `P 0 1 < P 1 0`)
and off-diagonal entries are positive. -/
theorem threeStateTreeWeight_one_lt_zero_of_inflow_dom {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hoff : ∀ i j : Fin 3, i ≠ j → 0 < P i j) (h01 : P 0 1 < P 1 0)
    (h01_half : 2 * P 0 1 ≤ P 1 0) (h02_half : 2 * P 0 2 ≤ P 1 0) :
    threeStateTreeWeight P 1 < threeStateTreeWeight P 0 := by
  rw [threeStateTreeWeight_one, threeStateTreeWeight_zero]
  have h12 : 0 < P 1 2 := hoff 1 2 (by decide)
  have h20 : 0 < P 2 0 := hoff 2 0 (by decide)
  have h21 : 0 < P 2 1 := hoff 2 1 (by decide)
  have h1 : P 0 2 * P 2 1 ≤ (P 1 0 / 2) * P 2 1 :=
    mul_le_mul_of_nonneg_right (by linarith) h21.le
  have h2 : P 0 1 * P 2 1 ≤ (P 1 0 / 2) * P 2 1 :=
    mul_le_mul_of_nonneg_right (by linarith) h21.le
  have h3 : P 2 0 * P 0 1 < P 2 0 * P 1 0 := mul_lt_mul_of_pos_left h01 h20
  have h4 : 0 < P 1 2 * P 2 0 := mul_pos h12 h20
  have hsum : (P 1 0 / 2) * P 2 1 + (P 1 0 / 2) * P 2 1 = P 2 1 * P 1 0 := by ring
  have hcomm : P 2 0 * P 1 0 = P 1 0 * P 2 0 := mul_comm _ _
  linarith [hsum, hcomm]

/-- Kirchhoff tree-weight dominance `w_2(P) < w_0(P)` when `P 0 1 < P 2 0`, `2 * P 0 2 < P 2 0`,
`4 * P 0 2 < P 1 0 * P 2 0`, and `P 1 2 < 1 / 2`. -/
theorem threeStateTreeWeight_two_lt_zero_of_inflow_dom {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hoff : ∀ i j : Fin 3, i ≠ j → 0 < P i j) (h01 : P 0 1 < P 2 0)
    (h02_half : 2 * P 0 2 < P 2 0) (h02_prod : 4 * P 0 2 < P 1 0 * P 2 0)
    (h12_half : P 1 2 < 1 / 2) :
    threeStateTreeWeight P 2 < threeStateTreeWeight P 0 := by
  rw [threeStateTreeWeight_two, threeStateTreeWeight_zero]
  have h10 : 0 < P 1 0 := hoff 1 0 (by decide)
  have h12 : 0 < P 1 2 := hoff 1 2 (by decide)
  have h21 : 0 < P 2 1 := hoff 2 1 (by decide)
  have h1 : P 0 1 * P 1 2 < P 1 2 * P 2 0 := by
    rw [mul_comm (P 1 2) (P 2 0)]
    exact mul_lt_mul_of_pos_right h01 h12
  have h2 : P 1 0 * P 0 2 < P 1 0 * (P 2 0 / 2) :=
    mul_lt_mul_of_pos_left (by linarith) h10
  have h3 : P 0 2 * P 1 2 < (P 1 0 * P 2 0 / 4) * (1 / 2) :=
    mul_lt_mul'' (by linarith) h12_half (hoff 0 2 (by decide)).le h12.le
  have h4 : 0 < P 2 1 * P 1 0 := mul_pos h21 h10
  have h5 : 0 < P 1 0 * P 2 0 := mul_pos h10 (hoff 2 0 (by decide))
  linarith

end ThreeStateStationary

end PaperLib.GameTheory
