module

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Asymptotics.Ring

/-!
# Off-Diagonal Exponential Improvement for Clique Ramsey Numbers

This module formulates the Gupta–Ndiaye–Norin–Wei off-diagonal exponential upper bound hypothesis
`SimpleGraph.GnnwOffDiagonalBoundHypothesis` for two-color clique Ramsey numbers
`SimpleGraph.cliqueRamsey`, derives its symmetric, logarithmic, and diagonal corollaries under that
hypothesis, and proves unconditional sublinear base regimes, asymptotic exponent bounds, and
hypothesis-sharpness counterexamples under standard Lean axioms.

1. **Unconditional binomial, sublinear, and diagonal exponent bounds**:
   `SimpleGraph.cliqueRamsey_le_choose_sum_top`, `SimpleGraph.cliqueRamsey_lt_choose_sum_top`,
   `SimpleGraph.cliqueRamsey_diag_le_four_pow`, `SimpleGraph.cliqueRamsey_le_gnnw_of_isLittleO`,
   and the classical diagonal exponent sandwich `[1 / 2, 2]` for
   `Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ)`
   (`SimpleGraph.half_le_liminf_logb_cliqueRamsey_diag`,
   `SimpleGraph.liminf_le_limsup_logb_cliqueRamsey_diag`,
   `SimpleGraph.limsup_logb_cliqueRamsey_diag_le_two`), together with exact base-2 evaluations of
   `4 * Real.exp (-(0.14 / Real.exp 1))` (`SimpleGraph.one_lt_four_mul_exp_neg_gnnw`,
   `SimpleGraph.four_mul_exp_neg_gnnw_lt_four`, `SimpleGraph.logb_two_four_mul_exp_neg_gnnw`).
2. **Off-diagonal exponential Ramsey hypothesis**: `SimpleGraph.GnnwOffDiagonalBoundHypothesis`,
   asserting the existence of `err : ℕ → ℝ` with `err =o[atTop] fun t : ℕ ↦ (t : ℝ)` such that for
   all `1 ≤ s ≤ t`, `(cliqueRamsey s t : ℝ) ≤
   Real.exp (-(0.14 / Real.exp 1 * (s : ℝ)) + err t) * ((s + t).choose s : ℝ)`.
3. **Symmetric, base-2 logarithmic, and diagonal corollaries**:
   `SimpleGraph.GnnwOffDiagonalBoundHypothesis.cliqueRamsey_le`,
   `SimpleGraph.GnnwOffDiagonalBoundHypothesis.cliqueRamsey_le_symm`,
   `SimpleGraph.GnnwOffDiagonalBoundHypothesis.logb_two_cliqueRamsey_le`,
   `SimpleGraph.GnnwOffDiagonalBoundHypothesis.cliqueRamsey_diag_le`,
   `SimpleGraph.GnnwOffDiagonalBoundHypothesis.cliqueRamsey_diag_le_rpow`,
   `SimpleGraph.GnnwOffDiagonalBoundHypothesis.limsup_logb_cliqueRamsey_diag_le`,
   `SimpleGraph.GnnwOffDiagonalBoundHypothesis.limsup_logb_cliqueRamsey_diag_le_sub`, and
   `SimpleGraph.GnnwOffDiagonalBoundHypothesis.limsup_logb_cliqueRamsey_diag_lt_two`.
4. **Hypothesis-sharpness counterexamples under standard Lean axioms**:
   `SimpleGraph.not_exists_cliqueRamsey_le_exp_neg_without_le` and
   `SimpleGraph.not_exists_cliqueRamsey_le_gnnw_without_le` (necessity of `s ≤ t` when the error
   depends only on `t`), and `SimpleGraph.not_exists_littleO_cliqueRamsey_le_of_gt` (Erdős diagonal
   lower-bound barrier refuting any saving constant `δ > 3 * Real.log 2 / 2`).

## Main declarations

- `SimpleGraph.cliqueRamsey_le_choose_sum_top`, `SimpleGraph.cliqueRamsey_lt_choose_sum_top`,
  `SimpleGraph.cliqueRamsey_diag_le_four_pow`: unconditional Erdős–Szekeres upper bounds in
  `(s + t).choose s` and `4 ^ k` form.
- `SimpleGraph.cliqueRamsey_le_gnnw_of_isLittleO`: unconditional proof of the GNNW upper bound
  across the sublinear off-diagonal regime `s(t) = o(t)` under standard Lean axioms.
- `SimpleGraph.half_le_liminf_logb_cliqueRamsey_diag`,
  `SimpleGraph.liminf_le_limsup_logb_cliqueRamsey_diag`,
  `SimpleGraph.limsup_logb_cliqueRamsey_diag_le_two`: unconditional `[1 / 2, 2]` sandwich for the
  logarithmic diagonal Ramsey growth rate.
- `SimpleGraph.GnnwOffDiagonalBoundHypothesis`,
  `SimpleGraph.gnnwOffDiagonalBoundHypothesis_def`,
  `SimpleGraph.gnnwOffDiagonalBoundHypothesis_iff`,
  `SimpleGraph.GnnwOffDiagonalBoundHypothesis.cliqueRamsey_le`: Gupta–Ndiaye–Norin–Wei
  off-diagonal clique Ramsey upper bound hypothesis.
- `SimpleGraph.GnnwOffDiagonalBoundHypothesis.cliqueRamsey_le_symm`,
  `SimpleGraph.GnnwOffDiagonalBoundHypothesis.logb_two_cliqueRamsey_le`,
  `SimpleGraph.GnnwOffDiagonalBoundHypothesis.cliqueRamsey_diag_le`,
  `SimpleGraph.GnnwOffDiagonalBoundHypothesis.cliqueRamsey_diag_le_rpow`,
  `SimpleGraph.GnnwOffDiagonalBoundHypothesis.limsup_logb_cliqueRamsey_diag_le`,
  `SimpleGraph.GnnwOffDiagonalBoundHypothesis.limsup_logb_cliqueRamsey_diag_le_sub`,
  `SimpleGraph.GnnwOffDiagonalBoundHypothesis.limsup_logb_cliqueRamsey_diag_lt_two`: conditional
  symmetric, base-2 logarithmic, and diagonal exponential corollaries.
- `SimpleGraph.not_exists_cliqueRamsey_le_exp_neg_without_le`,
  `SimpleGraph.not_exists_cliqueRamsey_le_gnnw_without_le`,
  `SimpleGraph.not_exists_littleO_cliqueRamsey_le_of_gt`: hypothesis-sharpness counterexamples under
  standard Lean axioms.
-/

public section

open Filter Asymptotics
open scoped Nat

namespace SimpleGraph

/-! ### 1. Unconditional Binomial, Sublinear, and Diagonal Exponent Bounds -/

section UnconditionalBounds

private lemma one_le_cliqueRamsey_of_le {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    1 ≤ cliqueRamsey s t := by
  calc 1 = cliqueRamsey 1 1 := (cliqueRamsey_one_left le_rfl).symm
    _ ≤ cliqueRamsey s t := cliqueRamsey_mono hs ht

private lemma centralBinom_le_four_pow_aux (k : ℕ) : (2 * k).choose k ≤ 4 ^ k := by
  calc (2 * k).choose k
      ≤ ∑ j ∈ Finset.range (2 * k + 1), (2 * k).choose j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    _ = 2 ^ (2 * k) := Nat.sum_range_choose (2 * k)
    _ = 4 ^ k := by rw [pow_mul]; norm_num

/-- **Unconditional Erdős–Szekeres upper bound in `(s + t).choose s` form.** For all `1 ≤ s` and
`1 ≤ t`, `cliqueRamsey s t ≤ (s + t).choose s`. -/
theorem cliqueRamsey_le_choose_sum_top {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    cliqueRamsey s t ≤ (s + t).choose s := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le ht
  have h1 : 1 + s' + (1 + t') - 2 = s' + t' := by omega
  have h2 : 1 + s' - 1 = s' := by omega
  have h3 : 1 + s' + (1 + t') = s' + t' + 2 := by ring
  have h4 : 1 + s' = s' + 1 := add_comm 1 s'
  calc cliqueRamsey (1 + s') (1 + t')
      ≤ (1 + s' + (1 + t') - 2).choose (1 + s' - 1) := cliqueRamsey_le_choose hs ht
    _ = (s' + t').choose s' := by rw [h1, h2]
    _ ≤ (s' + t' + 1).choose (s' + 1) := by
        rw [Nat.choose_succ_succ]; exact Nat.le_add_right _ _
    _ ≤ (s' + t' + 2).choose (s' + 1) := by
        rw [Nat.choose_succ_succ (s' + t' + 1) s']; exact Nat.le_add_left _ _
    _ = (1 + s' + (1 + t')).choose (1 + s') := by rw [h3, h4]

/-- **Strict Erdős–Szekeres inequality against `(s + t).choose s`.** For all `2 ≤ s` and `2 ≤ t`,
`cliqueRamsey s t < (s + t).choose s`. -/
theorem cliqueRamsey_lt_choose_sum_top {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) :
    cliqueRamsey s t < (s + t).choose s := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ s)
  obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ t)
  have h1 : 1 + s' + (1 + t') - 2 = s' + t' := by omega
  have h2 : 1 + s' - 1 = s' := by omega
  have h3 : 1 + s' + (1 + t') = s' + t' + 2 := by ring
  have h4 : 1 + s' = s' + 1 := add_comm 1 s'
  have hpos : 0 < (s' + t' + 1).choose s' := Nat.choose_pos (by omega)
  calc cliqueRamsey (1 + s') (1 + t')
      ≤ (1 + s' + (1 + t') - 2).choose (1 + s' - 1) :=
        cliqueRamsey_le_choose (by omega) (by omega)
    _ = (s' + t').choose s' := by rw [h1, h2]
    _ ≤ (s' + t' + 1).choose (s' + 1) := by
        rw [Nat.choose_succ_succ]; exact Nat.le_add_right _ _
    _ < (s' + t' + 1).choose s' + (s' + t' + 1).choose (s' + 1) :=
        Nat.lt_add_of_pos_left hpos
    _ = (s' + t' + 2).choose (s' + 1) := (Nat.choose_succ_succ (s' + t' + 1) s').symm
    _ = (1 + s' + (1 + t')).choose (1 + s') := by rw [h3, h4]

/-- **Unconditional power-of-four diagonal Ramsey upper bound.** For every natural number `k`,
`cliqueRamsey k k ≤ 4 ^ k`. -/
theorem cliqueRamsey_diag_le_four_pow (k : ℕ) : cliqueRamsey k k ≤ 4 ^ k := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · simp
  · calc cliqueRamsey k k
        ≤ (k + k).choose k := cliqueRamsey_le_choose_sum_top hk hk
      _ = (2 * k).choose k := by rw [two_mul]
      _ ≤ 4 ^ k := centralBinom_le_four_pow_aux k

/-- **Unconditional sublinear off-diagonal regime of the GNNW upper bound.** Along any target
sequence `s : ℕ → ℕ` satisfying `(fun t ↦ (s t : ℝ)) =o[atTop] fun t ↦ (t : ℝ)` (in particular any
bounded clique order `s`), the Gupta–Ndiaye–Norin–Wei exponential bound holds unconditionally under
standard Lean axioms. -/
theorem cliqueRamsey_le_gnnw_of_isLittleO {s : ℕ → ℕ}
    (hs : (fun t : ℕ ↦ (s t : ℝ)) =o[atTop] fun t : ℕ ↦ (t : ℝ)) :
    ∃ err : ℕ → ℝ, (err =o[atTop] fun t : ℕ ↦ (t : ℝ)) ∧
      ∀ ⦃t : ℕ⦄, 1 ≤ s t → 1 ≤ t →
        (cliqueRamsey (s t) t : ℝ) ≤
          Real.exp (-(0.14 / Real.exp 1 * (s t : ℝ)) + err t) *
            ((s t + t).choose (s t) : ℝ) := by
  refine ⟨fun t ↦ 0.14 / Real.exp 1 * (s t : ℝ), hs.const_mul_left (0.14 / Real.exp 1), ?_⟩
  intro t hst ht
  rw [neg_add_cancel, Real.exp_zero, one_mul]
  exact_mod_cast cliqueRamsey_le_choose_sum_top hst ht

private lemma isCoboundedUnder_le_logb_cliqueRamsey_diag :
    Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ)) := by
  refine Filter.isCoboundedUnder_le_of_eventually_le atTop (x := 0) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have h1 : (1 : ℝ) ≤ (cliqueRamsey k k : ℝ) := by
    exact_mod_cast one_le_cliqueRamsey_of_le hk hk
  exact div_nonneg (Real.logb_nonneg (by norm_num) h1) (by positivity)

private lemma logb_cliqueRamsey_diag_div_le_two (k : ℕ) :
    Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ) ≤ 2 := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · simp
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hR_pos : (0 : ℝ) < (cliqueRamsey k k : ℝ) := by
      exact_mod_cast one_le_cliqueRamsey_of_le hk hk
    have hle : (cliqueRamsey k k : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by
      calc (cliqueRamsey k k : ℝ)
          ≤ ((4 ^ k : ℕ) : ℝ) := by exact_mod_cast cliqueRamsey_diag_le_four_pow k
        _ = (2 : ℝ) ^ (2 * k) := by
            have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
            rw [Nat.cast_pow, Nat.cast_ofNat, h4, ← pow_mul]
    rw [div_le_iff₀ hk_pos]
    calc Real.logb 2 (cliqueRamsey k k : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ (2 * k)) := Real.logb_le_logb_of_le (by norm_num) hR_pos hle
      _ = (2 * k : ℕ) * Real.logb 2 2 := Real.logb_pow 2 2 (2 * k)
      _ = 2 * (k : ℝ) := by rw [Real.logb_self_eq_one (by norm_num)]; push_cast; ring

private lemma isBoundedUnder_le_logb_cliqueRamsey_diag :
    Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ)) :=
  Filter.isBoundedUnder_of ⟨2, logb_cliqueRamsey_diag_div_le_two⟩

private lemma isBoundedUnder_ge_logb_cliqueRamsey_diag :
    Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun k : ℕ ↦ Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ)) := by
  refine Filter.isBoundedUnder_of ⟨0, fun k ↦ ?_⟩
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · simp
  · have h1 : (1 : ℝ) ≤ (cliqueRamsey k k : ℝ) := by
      exact_mod_cast one_le_cliqueRamsey_of_le hk hk
    exact div_nonneg (Real.logb_nonneg (by norm_num) h1) (by positivity)

private lemma isCoboundedUnder_ge_logb_cliqueRamsey_diag :
    Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun k : ℕ ↦ Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ)) :=
  isBoundedUnder_le_logb_cliqueRamsey_diag.isCobounded_flip

/-- **Unconditional Erdős lower bound for the diagonal Ramsey logarithmic growth rate.** -/
theorem half_le_liminf_logb_cliqueRamsey_diag :
    (1 : ℝ) / 2 ≤
      Filter.liminf (fun k : ℕ ↦ Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ)) atTop := by
  by_contra! hlt
  set L := Filter.liminf (fun k : ℕ ↦ Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ)) atTop
  set ε : ℝ := ((1 : ℝ) / 2 - L) / 2
  have hε : 0 < ε := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (2 * ε))
  have hle : (1 : ℝ) / 2 - ε ≤ L := by
    refine Filter.le_liminf_of_le isCoboundedUnder_ge_logb_cliqueRamsey_diag ?_
    filter_upwards [eventually_ge_atTop (max 2 K)] with k hk
    have hk2 : 2 ≤ k := (le_max_left 2 K).trans hk
    have hkK : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_right 2 K).trans hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hpow : ((2 : ℝ) ^ (k / 2)) ≤ (cliqueRamsey k k : ℝ) := by
      exact_mod_cast two_pow_div_two_le_cliqueRamsey hk2
    have hlog : ((k / 2 : ℕ) : ℝ) ≤ Real.logb 2 (cliqueRamsey k k : ℝ) := by
      calc ((k / 2 : ℕ) : ℝ)
          = ((k / 2 : ℕ) : ℝ) * Real.logb 2 2 := by
            rw [Real.logb_self_eq_one (by norm_num), mul_one]
        _ = Real.logb 2 ((2 : ℝ) ^ (k / 2)) := (Real.logb_pow 2 2 (k / 2)).symm
        _ ≤ Real.logb 2 (cliqueRamsey k k : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
    have hdiv_nat : (k : ℝ) - 1 ≤ 2 * ((k / 2 : ℕ) : ℝ) := by
      have hnat : k ≤ 2 * (k / 2) + 1 := by omega
      have hcast : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
      linarith
    have hinv_lt : 1 / (2 * (k : ℝ)) < ε := by
      have h1 : 1 / (2 * ε) < (k : ℝ) := hK.trans_le hkK
      rw [div_lt_iff₀ (by positivity : 0 < 2 * ε)] at h1
      rw [div_lt_iff₀ (by positivity : 0 < 2 * (k : ℝ))]
      linarith
    calc (1 : ℝ) / 2 - ε
        ≤ (1 : ℝ) / 2 - 1 / (2 * (k : ℝ)) := by linarith
      _ = ((k : ℝ) - 1) / (2 * (k : ℝ)) := by field_simp [hk_pos.ne']
      _ ≤ (2 * ((k / 2 : ℕ) : ℝ)) / (2 * (k : ℝ)) := by gcongr
      _ = ((k / 2 : ℕ) : ℝ) / (k : ℝ) :=
          mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)
      _ ≤ Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ) := by gcongr
  linarith [show ε = ((1 : ℝ) / 2 - L) / 2 from rfl]

/-- **Ordering between `liminf` and `limsup` of the diagonal Ramsey logarithmic growth rate.** -/
theorem liminf_le_limsup_logb_cliqueRamsey_diag :
    Filter.liminf (fun k : ℕ ↦ Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ)) atTop ≤
      Filter.limsup (fun k : ℕ ↦ Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ)) atTop :=
  Filter.liminf_le_limsup isBoundedUnder_le_logb_cliqueRamsey_diag
    isBoundedUnder_ge_logb_cliqueRamsey_diag

/-- **Unconditional Erdős–Szekeres upper bound `≤ 2` for the diagonal Ramsey logarithmic growth
rate.** -/
theorem limsup_logb_cliqueRamsey_diag_le_two :
    Filter.limsup (fun k : ℕ ↦ Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ)) atTop ≤ 2 :=
  Filter.limsup_le_of_le isCoboundedUnder_le_logb_cliqueRamsey_diag
    (Eventually.of_forall logb_cliqueRamsey_diag_div_le_two)

/-- Strict lower bound `1 < 4 * Real.exp (-(0.14 / Real.exp 1))` on the GNNW diagonal base. -/
theorem one_lt_four_mul_exp_neg_gnnw : 1 < 4 * Real.exp (-(0.14 / Real.exp 1)) := by
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hdiv : 0.14 / Real.exp 1 ≤ 0.07 := by
    rw [div_le_iff₀ (Real.exp_pos 1)]
    linarith
  have hexp : 0.93 ≤ Real.exp (-(0.14 / Real.exp 1)) := by
    linarith [Real.add_one_le_exp (-(0.14 / Real.exp 1))]
  linarith

/-- Strict upper bound `4 * Real.exp (-(0.14 / Real.exp 1)) < 4` on the GNNW diagonal base. -/
theorem four_mul_exp_neg_gnnw_lt_four : 4 * Real.exp (-(0.14 / Real.exp 1)) < 4 := by
  have hneg : -(0.14 / Real.exp 1) < 0 := by
    rw [neg_lt_zero]
    positivity
  have hexp : Real.exp (-(0.14 / Real.exp 1)) < 1 := Real.exp_lt_one_iff.mpr hneg
  linarith

/-- Exact base-2 logarithm of the GNNW diagonal exponential base:
`Real.logb 2 (4 * Real.exp (-(0.14 / Real.exp 1))) = 2 - 0.14 / Real.exp 1 / Real.log 2`. -/
theorem logb_two_four_mul_exp_neg_gnnw :
    Real.logb 2 (4 * Real.exp (-(0.14 / Real.exp 1))) =
      2 - 0.14 / Real.exp 1 / Real.log 2 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [Real.logb_mul (by norm_num) (Real.exp_pos _).ne', h4, Real.logb_pow 2 2 2,
    Real.logb_self_eq_one (by norm_num), ← Real.log_div_log, Real.log_exp]
  push_cast
  ring

end UnconditionalBounds

/-! ### 2. Gupta–Ndiaye–Norin–Wei Off-Diagonal Hypothesis -/

section Hypothesis

/-- **Gupta–Ndiaye–Norin–Wei off-diagonal clique Ramsey upper bound hypothesis**
(P. Gupta, N. Ndiaye, S. Norin, and L. Wei, *Optimizing the CGMS upper bound on Ramsey numbers*,
`arXiv:2407.19026`, 2024, improving Campos–Griffiths–Morris–Sahasrabudhe): there exists an error
function `err : ℕ → ℝ` with `err =o[atTop] fun t : ℕ ↦ (t : ℝ)` such that for all integers
`1 ≤ s ≤ t`,
`(cliqueRamsey s t : ℝ) ≤ Real.exp (-(0.14 / Real.exp 1 * (s : ℝ)) + err t) *
  ((s + t).choose s : ℝ)`. -/
@[expose] def GnnwOffDiagonalBoundHypothesis : Prop :=
  ∃ err : ℕ → ℝ, (err =o[atTop] fun t : ℕ ↦ (t : ℝ)) ∧
    ∀ ⦃s t : ℕ⦄, 1 ≤ s → s ≤ t →
      (cliqueRamsey s t : ℝ) ≤
        Real.exp (-(0.14 / Real.exp 1 * (s : ℝ)) + err t) *
          ((s + t).choose s : ℝ)

/-- Definitional equality unfolding `SimpleGraph.GnnwOffDiagonalBoundHypothesis`. -/
lemma gnnwOffDiagonalBoundHypothesis_def :
    GnnwOffDiagonalBoundHypothesis =
      ∃ err : ℕ → ℝ, (err =o[atTop] fun t : ℕ ↦ (t : ℝ)) ∧
        ∀ ⦃s t : ℕ⦄, 1 ≤ s → s ≤ t →
          (cliqueRamsey s t : ℝ) ≤
            Real.exp (-(0.14 / Real.exp 1 * (s : ℝ)) + err t) *
              ((s + t).choose s : ℝ) :=
  rfl

/-- Logical equivalence unfolding `SimpleGraph.GnnwOffDiagonalBoundHypothesis`. -/
@[simp, grind =]
theorem gnnwOffDiagonalBoundHypothesis_iff :
    GnnwOffDiagonalBoundHypothesis ↔
      ∃ err : ℕ → ℝ, (err =o[atTop] fun t : ℕ ↦ (t : ℝ)) ∧
        ∀ ⦃s t : ℕ⦄, 1 ≤ s → s ≤ t →
          (cliqueRamsey s t : ℝ) ≤
            Real.exp (-(0.14 / Real.exp 1 * (s : ℝ)) + err t) *
              ((s + t).choose s : ℝ) :=
  Iff.rfl

/-- Elimination rule extracting the error function and off-diagonal bound from
`SimpleGraph.GnnwOffDiagonalBoundHypothesis`. -/
theorem GnnwOffDiagonalBoundHypothesis.cliqueRamsey_le
    (hgnnw : GnnwOffDiagonalBoundHypothesis) :
    ∃ err : ℕ → ℝ, (err =o[atTop] fun t : ℕ ↦ (t : ℝ)) ∧
      ∀ ⦃s t : ℕ⦄, 1 ≤ s → s ≤ t →
        (cliqueRamsey s t : ℝ) ≤
          Real.exp (-(0.14 / Real.exp 1 * (s : ℝ)) + err t) *
            ((s + t).choose s : ℝ) :=
  hgnnw

end Hypothesis

/-! ### 3. Symmetric, Logarithmic, and Diagonal Corollaries -/

section Corollaries

/-- **Symmetric two-parameter form of the GNNW off-diagonal clique Ramsey upper bound.** Under
`GnnwOffDiagonalBoundHypothesis`, there exists `err : ℕ → ℝ` with `err =o[atTop] fun m : ℕ ↦
(m : ℝ)` such that for all `1 ≤ s` and `1 ≤ t`,
`(cliqueRamsey s t : ℝ) ≤ Real.exp (-(0.14 / Real.exp 1 * min (s : ℝ) (t : ℝ)) + err (max s t)) *
  ((s + t).choose s : ℝ)`. -/
theorem GnnwOffDiagonalBoundHypothesis.cliqueRamsey_le_symm
    (hgnnw : GnnwOffDiagonalBoundHypothesis) :
    ∃ err : ℕ → ℝ, (err =o[atTop] fun m : ℕ ↦ (m : ℝ)) ∧
      ∀ ⦃s t : ℕ⦄, 1 ≤ s → 1 ≤ t →
        (cliqueRamsey s t : ℝ) ≤
          Real.exp (-(0.14 / Real.exp 1 * min (s : ℝ) (t : ℝ)) + err (max s t)) *
            ((s + t).choose s : ℝ) := by
  obtain ⟨err, herr, hbound⟩ := hgnnw.cliqueRamsey_le
  refine ⟨err, herr, fun {s t} hs ht ↦ ?_⟩
  rcases le_total s t with hst | hts
  · rw [min_eq_left (Nat.cast_le.mpr hst), max_eq_right hst]
    exact hbound hs hst
  · rw [min_eq_right (Nat.cast_le.mpr hts), max_eq_left hts, cliqueRamsey_comm]
    have hch : (s + t).choose s = (t + s).choose t := by
      rw [Nat.choose_symm_add, add_comm]
    rw [hch]
    exact hbound ht hts

/-- **Base-2 logarithmic form of the GNNW off-diagonal clique Ramsey upper bound.** -/
theorem GnnwOffDiagonalBoundHypothesis.logb_two_cliqueRamsey_le
    (hgnnw : GnnwOffDiagonalBoundHypothesis) :
    ∃ err : ℕ → ℝ, (err =o[atTop] fun t : ℕ ↦ (t : ℝ)) ∧
      ∀ ⦃s t : ℕ⦄, 1 ≤ s → s ≤ t →
        Real.logb 2 (cliqueRamsey s t : ℝ) ≤
          Real.logb 2 ((s + t).choose s : ℝ) -
            0.14 / Real.exp 1 / Real.log 2 * (s : ℝ) + err t := by
  obtain ⟨err₀, herr₀, hbound⟩ := hgnnw.cliqueRamsey_le
  refine ⟨fun t ↦ (Real.log 2)⁻¹ * err₀ t, herr₀.const_mul_left (Real.log 2)⁻¹, ?_⟩
  intro s t hs hst
  have ht : 1 ≤ t := hs.trans hst
  have hR_pos : (0 : ℝ) < (cliqueRamsey s t : ℝ) := by
    exact_mod_cast one_le_cliqueRamsey_of_le hs ht
  have hch_pos : (0 : ℝ) < ((s + t).choose s : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right s t)
  calc Real.logb 2 (cliqueRamsey s t : ℝ)
      ≤ Real.logb 2 (Real.exp (-(0.14 / Real.exp 1 * (s : ℝ)) + err₀ t) *
          ((s + t).choose s : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) hR_pos (hbound hs hst)
    _ = Real.logb 2 (Real.exp (-(0.14 / Real.exp 1 * (s : ℝ)) + err₀ t)) +
          Real.logb 2 ((s + t).choose s : ℝ) :=
        Real.logb_mul (Real.exp_pos _).ne' hch_pos.ne'
    _ = (-(0.14 / Real.exp 1 * (s : ℝ)) + err₀ t) / Real.log 2 +
          Real.logb 2 ((s + t).choose s : ℝ) := by
        rw [← Real.log_div_log (b := 2) (x := Real.exp _), Real.log_exp]
    _ = Real.logb 2 ((s + t).choose s : ℝ) -
          0.14 / Real.exp 1 / Real.log 2 * (s : ℝ) + (Real.log 2)⁻¹ * err₀ t := by
        ring

/-- **Diagonal central-binomial specialization of the GNNW clique Ramsey upper bound.** -/
theorem GnnwOffDiagonalBoundHypothesis.cliqueRamsey_diag_le
    (hgnnw : GnnwOffDiagonalBoundHypothesis) :
    ∃ err : ℕ → ℝ, (err =o[atTop] fun k : ℕ ↦ (k : ℝ)) ∧
      ∀ ⦃k : ℕ⦄, 1 ≤ k →
        (cliqueRamsey k k : ℝ) ≤
          Real.exp (-(0.14 / Real.exp 1 * (k : ℝ)) + err k) *
            ((2 * k).choose k : ℝ) := by
  obtain ⟨err, herr, hbound⟩ := hgnnw.cliqueRamsey_le
  refine ⟨err, herr, fun {k} hk ↦ ?_⟩
  simpa [two_mul] using hbound hk le_rfl

/-- **Diagonal real-power specialization of the GNNW clique Ramsey upper bound:** under
`GnnwOffDiagonalBoundHypothesis`, there exists `err : ℕ → ℝ` with `err =o[atTop] fun k : ℕ ↦
(k : ℝ)` such that for every `k ≥ 1`,
`(cliqueRamsey k k : ℝ) ≤ (4 * Real.exp (-(0.14 / Real.exp 1))) ^ ((k : ℝ) + err k)`. -/
theorem GnnwOffDiagonalBoundHypothesis.cliqueRamsey_diag_le_rpow
    (hgnnw : GnnwOffDiagonalBoundHypothesis) :
    ∃ err : ℕ → ℝ, (err =o[atTop] fun k : ℕ ↦ (k : ℝ)) ∧
      ∀ ⦃k : ℕ⦄, 1 ≤ k →
        (cliqueRamsey k k : ℝ) ≤
          (4 * Real.exp (-(0.14 / Real.exp 1))) ^ ((k : ℝ) + err k) := by
  obtain ⟨err₀, herr₀, hbound⟩ := hgnnw.cliqueRamsey_diag_le
  set B : ℝ := 4 * Real.exp (-(0.14 / Real.exp 1))
  have hB1 : 1 < B := one_lt_four_mul_exp_neg_gnnw
  have hB_pos : 0 < B := zero_lt_one.trans hB1
  have hlogB_ne : Real.log B ≠ 0 := (Real.log_pos hB1).ne'
  refine ⟨fun k ↦ (Real.log B)⁻¹ * err₀ k, herr₀.const_mul_left (Real.log B)⁻¹, ?_⟩
  intro k hk
  have hch : ((2 * k).choose k : ℝ) ≤ (4 : ℝ) ^ k := by
    exact_mod_cast centralBinom_le_four_pow_aux k
  have hlogB : Real.log B = Real.log 4 - 0.14 / Real.exp 1 := by
    change Real.log (4 * Real.exp (-(0.14 / Real.exp 1))) = _
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have h4pow : (4 : ℝ) ^ k = Real.exp (Real.log 4 * (k : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc (cliqueRamsey k k : ℝ)
      ≤ Real.exp (-(0.14 / Real.exp 1 * (k : ℝ)) + err₀ k) * ((2 * k).choose k : ℝ) :=
        hbound hk
    _ ≤ Real.exp (-(0.14 / Real.exp 1 * (k : ℝ)) + err₀ k) * (4 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left hch (Real.exp_pos _).le
    _ = Real.exp (-(0.14 / Real.exp 1 * (k : ℝ)) + err₀ k + Real.log 4 * (k : ℝ)) := by
        rw [h4pow, ← Real.exp_add]
    _ = Real.exp (Real.log B * ((k : ℝ) + (Real.log B)⁻¹ * err₀ k)) := by
        congr 1
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hlogB_ne, one_mul, hlogB]
        ring
    _ = B ^ ((k : ℝ) + (Real.log B)⁻¹ * err₀ k) := (Real.rpow_def_of_pos hB_pos _).symm

/-- **Asymptotic base-2 logarithmic diagonal Ramsey upper bound from GNNW:** under
`GnnwOffDiagonalBoundHypothesis`,
`limsup_{k → ∞} (log₂ R(k, k) / k) ≤ log₂ (4 e^{-0.14 / e})`. -/
theorem GnnwOffDiagonalBoundHypothesis.limsup_logb_cliqueRamsey_diag_le
    (hgnnw : GnnwOffDiagonalBoundHypothesis) :
    Filter.limsup (fun k : ℕ ↦ Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ)) atTop ≤
      Real.logb 2 (4 * Real.exp (-(0.14 / Real.exp 1))) := by
  obtain ⟨err, herr, hbound⟩ := hgnnw.cliqueRamsey_diag_le_rpow
  set B : ℝ := 4 * Real.exp (-(0.14 / Real.exp 1))
  have hB1 : 1 < B := one_lt_four_mul_exp_neg_gnnw
  have hB_pos : 0 < B := zero_lt_one.trans hB1
  have hlogB_pos : 0 < Real.logb 2 B := Real.logb_pos (by norm_num) hB1
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hδ : 0 < ε / Real.logb 2 B := div_pos hε hlogB_pos
  refine Filter.limsup_le_of_le isCoboundedUnder_le_logb_cliqueRamsey_diag ?_
  filter_upwards [eventually_ge_atTop 1, herr.bound hδ] with k hk herr_k
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hR_pos : (0 : ℝ) < (cliqueRamsey k k : ℝ) := by
    exact_mod_cast one_le_cliqueRamsey_of_le hk hk
  have herr_le : err k ≤ ε / Real.logb 2 B * (k : ℝ) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hk_pos] at herr_k
    exact (le_abs_self _).trans herr_k
  have hlog_le :
      Real.logb 2 (cliqueRamsey k k : ℝ) ≤ ((k : ℝ) + err k) * Real.logb 2 B := by
    calc Real.logb 2 (cliqueRamsey k k : ℝ)
        ≤ Real.logb 2 (B ^ ((k : ℝ) + err k)) :=
          Real.logb_le_logb_of_le (by norm_num) hR_pos (hbound hk)
      _ = ((k : ℝ) + err k) * Real.logb 2 B := Real.logb_rpow_eq_mul_logb_of_pos hB_pos
  rw [div_le_iff₀ hk_pos]
  calc Real.logb 2 (cliqueRamsey k k : ℝ)
      ≤ ((k : ℝ) + err k) * Real.logb 2 B := hlog_le
    _ ≤ ((k : ℝ) + ε / Real.logb 2 B * (k : ℝ)) * Real.logb 2 B :=
        mul_le_mul_of_nonneg_right (by linarith) hlogB_pos.le
    _ = (Real.logb 2 B + ε) * (k : ℝ) := by
        field_simp [hlogB_pos.ne']

/-- **Explicit subtracted form of the GNNW asymptotic diagonal Ramsey exponent bound:** under
`GnnwOffDiagonalBoundHypothesis`,
`limsup_{k → ∞} (log₂ R(k, k) / k) ≤ 2 - (0.14 / e) / log 2`. -/
theorem GnnwOffDiagonalBoundHypothesis.limsup_logb_cliqueRamsey_diag_le_sub
    (hgnnw : GnnwOffDiagonalBoundHypothesis) :
    Filter.limsup (fun k : ℕ ↦ Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ)) atTop ≤
      2 - 0.14 / Real.exp 1 / Real.log 2 :=
  logb_two_four_mul_exp_neg_gnnw ▸ hgnnw.limsup_logb_cliqueRamsey_diag_le

/-- **Strict exponential improvement `limsup_{k → ∞} (log₂ R(k, k) / k) < 2` over Erdős–Szekeres**
under `GnnwOffDiagonalBoundHypothesis`. -/
theorem GnnwOffDiagonalBoundHypothesis.limsup_logb_cliqueRamsey_diag_lt_two
    (hgnnw : GnnwOffDiagonalBoundHypothesis) :
    Filter.limsup (fun k : ℕ ↦ Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ)) atTop < 2 := by
  have hpos : 0 < 0.14 / Real.exp 1 / Real.log 2 :=
    div_pos (by positivity) (Real.log_pos (by norm_num))
  linarith [hgnnw.limsup_logb_cliqueRamsey_diag_le_sub]

end Corollaries

/-! ### 4. Hypothesis-Sharpness Counterexamples Under Standard Lean Axioms -/

section Sharpness

/-- **Sharpness of `s ≤ t` for arbitrary positive saving `δ > 0`.** No function `err : ℕ → ℝ`
(depending only on `t`, even without assuming `err =o[atTop] id`) can satisfy
`(cliqueRamsey s t : ℝ) ≤ Real.exp (-(δ * (s : ℝ)) + err t) * ((s + t).choose s : ℝ)` for all
`2 ≤ s` and `2 ≤ t`: fixing `t = 2` gives `cliqueRamsey s 2 = s`, whereas
`Real.exp (-(δ * s) + err 2) * ((s + 2).choose s : ℝ)` is bounded uniformly in `s`. -/
theorem not_exists_cliqueRamsey_le_exp_neg_without_le {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ err : ℕ → ℝ, ∀ ⦃s t : ℕ⦄, 2 ≤ s → 2 ≤ t →
      (cliqueRamsey s t : ℝ) ≤
        Real.exp (-(δ * (s : ℝ)) + err t) * ((s + t).choose s : ℝ) := by
  rintro ⟨err, hbound⟩
  obtain ⟨S, hS⟩ := exists_nat_gt (4 * Real.exp (err 2) / δ ^ 2)
  set s : ℕ := max 2 S
  have hs2 : 2 ≤ s := le_max_left 2 S
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hS_lt : 4 * Real.exp (err 2) / δ ^ 2 < (s : ℝ) :=
    hS.trans_le (by exact_mod_cast le_max_right 2 S)
  have hR : (cliqueRamsey s 2 : ℝ) = (s : ℝ) := by
    exact_mod_cast cliqueRamsey_two_right (by omega)
  have hch_symm : (s + 2).choose s = (s + 2).choose 2 := by
    rw [add_comm s 2]
    exact (Nat.choose_symm_add (a := 2) (b := s)).symm
  have hch_le : ((s + 2).choose s : ℝ) ≤ 2 * (s : ℝ) ^ 2 := by
    rw [hch_symm]
    have h1 : ((s + 2).choose 2 : ℝ) ≤ ((s + 2 : ℕ) : ℝ) ^ 2 / (2 ! : ℝ) :=
      Nat.choose_le_pow_div 2 (s + 2)
    have h2 : (2 ! : ℝ) = 2 := by norm_num
    have hs_ge : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
    rw [h2, Nat.cast_add, Nat.cast_ofNat] at h1
    nlinarith
  have hexp_ge : (δ * (s : ℝ)) ^ 2 / 2 ≤ Real.exp (δ * (s : ℝ)) := by
    have h := Real.pow_div_factorial_le_exp (x := δ * (s : ℝ)) (by positivity) 2
    simpa [show (2 ! : ℝ) = 2 by norm_num] using h
  have hexp_neg_le : Real.exp (-(δ * (s : ℝ))) ≤ 2 / (δ ^ 2 * (s : ℝ) ^ 2) := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div, ← mul_pow]
    exact hexp_ge
  have hub :
      Real.exp (-(δ * (s : ℝ)) + err 2) * ((s + 2).choose s : ℝ) ≤
        4 * Real.exp (err 2) / δ ^ 2 := by
    calc Real.exp (-(δ * (s : ℝ)) + err 2) * ((s + 2).choose s : ℝ)
        = Real.exp (err 2) * (Real.exp (-(δ * (s : ℝ))) * ((s + 2).choose s : ℝ)) := by
          rw [Real.exp_add]; ring
      _ ≤ Real.exp (err 2) * ((2 / (δ ^ 2 * (s : ℝ) ^ 2)) * (2 * (s : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hexp_neg_le hch_le (by positivity) (by positivity))
            (Real.exp_pos _).le
      _ = 4 * Real.exp (err 2) / δ ^ 2 := by
          field_simp [hδ.ne', hs_pos.ne']
          ring
  have hle := hbound hs2 le_rfl
  rw [hR] at hle
  linarith

/-- **Sharpness of the ordering hypothesis `s ≤ t` in `cliqueRamsey_le_gnnw`.** Dropping `s ≤ t`
makes the Gupta–Ndiaye–Norin–Wei inequality false for every error function `err : ℕ → ℝ`. -/
theorem not_exists_cliqueRamsey_le_gnnw_without_le :
    ¬ ∃ err : ℕ → ℝ, ∀ ⦃s t : ℕ⦄, 1 ≤ s → 1 ≤ t →
      (cliqueRamsey s t : ℝ) ≤
        Real.exp (-(0.14 / Real.exp 1 * (s : ℝ)) + err t) * ((s + t).choose s : ℝ) := by
  intro ⟨err, h⟩
  exact not_exists_cliqueRamsey_le_exp_neg_without_le (δ := 0.14 / Real.exp 1) (by positivity)
    ⟨err, fun {s t} hs ht ↦ h (by omega) (by omega)⟩

/-- **Erdős probabilistic lower-bound barrier on the off-diagonal exponential saving constant.**
For every `δ > 3 * Real.log 2 / 2`, no error function `err : ℕ → ℝ` satisfying
`err =o[atTop] fun t : ℕ ↦ (t : ℝ)` can satisfy
`(cliqueRamsey s t : ℝ) ≤ Real.exp (-(δ * (s : ℝ)) + err t) * ((s + t).choose s : ℝ)` for all
`1 ≤ s ≤ t`. -/
theorem not_exists_littleO_cliqueRamsey_le_of_gt {δ : ℝ} (hδ : 3 * Real.log 2 / 2 < δ) :
    ¬ ∃ err : ℕ → ℝ, (err =o[atTop] fun t : ℕ ↦ (t : ℝ)) ∧
      ∀ ⦃s t : ℕ⦄, 1 ≤ s → s ≤ t →
        (cliqueRamsey s t : ℝ) ≤
          Real.exp (-(δ * (s : ℝ)) + err t) * ((s + t).choose s : ℝ) := by
  rintro ⟨err, herr, hbound⟩
  set ε : ℝ := (δ - 3 * Real.log 2 / 2) / 2
  have hε : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (herr.bound hε)
  set m : ℕ := max 2 N
  have hm2 : 2 ≤ m := le_max_left 2 N
  have h2mN : N ≤ 2 * m := by
    have hmN : N ≤ m := le_max_right 2 N
    omega
  have h2m_pos : (0 : ℝ) < (2 * m : ℕ) := by positivity
  have herr_2m : err (2 * m) ≤ ε * (2 * m : ℕ) := by
    have hb := hN (2 * m) h2mN
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h2m_pos] at hb
    exact (le_abs_self _).trans hb
  have hch : ((2 * m + 2 * m).choose (2 * m) : ℝ) ≤ Real.exp ((4 * m : ℝ) * Real.log 2) := by
    have h1 : (2 * m + 2 * m).choose (2 * m) ≤ 4 ^ (2 * m) := by
      simpa [two_mul] using centralBinom_le_four_pow_aux (2 * m)
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    calc ((2 * m + 2 * m).choose (2 * m) : ℝ)
        ≤ ((4 ^ (2 * m) : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (2 : ℝ) ^ (4 * m) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, h4, ← pow_mul,
            show 2 * (2 * m) = 4 * m by ring]
      _ = Real.exp ((4 * m : ℝ) * Real.log 2) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          push_cast
          ring_nf
  have hexp_lt :
      -(δ * ((2 * m : ℕ) : ℝ)) + err (2 * m) + (4 * m : ℝ) * Real.log 2 <
        (m : ℝ) * Real.log 2 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    rw [hcast] at herr_2m ⊢
    have hε_def : ε = (δ - 3 * Real.log 2 / 2) / 2 := rfl
    nlinarith
  have hub :
      (cliqueRamsey (2 * m) (2 * m) : ℝ) < ((2 ^ m : ℕ) : ℝ) := by
    calc (cliqueRamsey (2 * m) (2 * m) : ℝ)
        ≤ Real.exp (-(δ * ((2 * m : ℕ) : ℝ)) + err (2 * m)) *
            ((2 * m + 2 * m).choose (2 * m) : ℝ) :=
          hbound (by omega) le_rfl
      _ ≤ Real.exp (-(δ * ((2 * m : ℕ) : ℝ)) + err (2 * m)) *
            Real.exp ((4 * m : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hch (Real.exp_pos _).le
      _ = Real.exp (-(δ * ((2 * m : ℕ) : ℝ)) + err (2 * m) + (4 * m : ℝ) * Real.log 2) :=
          (Real.exp_add _ _).symm
      _ < Real.exp ((m : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr hexp_lt
      _ = ((2 ^ m : ℕ) : ℝ) := by
          rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
          push_cast
          rfl
  have hlb : ((2 ^ m : ℕ) : ℝ) < (cliqueRamsey (2 * m) (2 * m) : ℝ) := by
    have h := two_pow_div_two_lt_cliqueRamsey (k := 2 * m) (by omega)
    have hdiv : 2 * m / 2 = m := by omega
    rw [hdiv] at h
    exact_mod_cast h
  exact (hub.trans hlb).false

end Sharpness

end SimpleGraph
