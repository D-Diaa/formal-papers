module

public import PaperLib.NumberTheory.ArithmeticFunction.Carmichael
public import PaperLib.NumberTheory.ArithmeticFunction.NormalOrder
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import PaperLib.NumberTheory.ArithmeticFunction.CarmichaelNormalOrder
import PaperLib.NumberTheory.ArithmeticFunction.CarmichaelTwoTerm
import PaperLib.NumberTheory.ArithmeticFunction.IteratedCarmichael
import PaperLib.NumberTheory.ArithmeticFunction.IteratedTotient
import PaperLib.NumberTheory.ArithmeticFunction.IteratedTotientTails
import PaperLib.NumberTheory.EulerProduct.MertensProduct

/-!
# Iterated Totient and Carmichael Normal-Order Pillars

This module develops the Erdős–Pomerance–Schmutz (1991) prime-series constant and formalizes two
canonical analytic number theory pillars governing Euler's totient function $\varphi$, Carmichael's
$\lambda$-function, and their iterates, accompanied by unconditional base-case theorems (under
standard Lean axioms), constant-uniqueness and normal-order deduction principles,
hypothesis-sharpness counterexamples at $k = 0$, and asymptotic-density corollaries:

1. **Erdős–Pomerance–Schmutz constant and prime-series divergence (standard Lean axioms only)**:
   convergence and enclosure $0 < A < 1$ for $A = -1 + \sum_{q\text{ prime}} (\log q) / (q - 1)^2$,
   contrasted with the divergence of $\sum_{q\text{ prime}} q / (q - 1)^2$.
2. **Base cases (under standard Lean axioms), constant uniqueness, and sharpness**: positivity of
   $\varphi^{[k]}(n)$ for $n \ge 1$, unconditional proofs of the iterated Carmichael normal-order
   law at $k = 1$ (Erdős 1955) and $k = 2$ (Martin–Pomerance 2005), deduction of the normal order
   $(\log \log n)(\log \log \log n)$ and uniqueness of the second-order constant $A$ from an
   Erdős–Pomerance–Schmutz bound at $\varepsilon = 1 / 2$, and refutations at $k = 0$ for both
   iterated totient ratios and iterated Carmichael logarithmic quotients.
3. **Erdős–Granville–Pomerance–Spiro (1990) normal order (standard Lean axioms only)**:
   unconditional proof of Theorem 1 of EGPS for $\varphi^{[k]}(n) / \varphi^{[k + 1]}(n)$ and its
   specialization and density-one corollaries.
4. **Erdős–Pomerance–Schmutz (1991) two-term normal asymptotic (standard Lean axioms only)**:
   unconditional proof of the two-term normal asymptotic of $\log(n / \lambda(n))$ and the
   second-order normal orders of $\log(n / \lambda(n))$ and $\log(\varphi(n) / \lambda(n))$.

## Main definitions

- `PaperLib.ArithmeticFunction.erdosPomeranceSchmutzSummand`: prime-supported summand
  $(\log q)/(q-1)^2$.
- `PaperLib.ArithmeticFunction.erdosPomeranceSchmutzConstant`: the constant
  $A = -1 + \sum_{q\text{ prime}} (\log q)/(q-1)^2$.

## Main results

- Erdős–Pomerance–Schmutz constant API and bounds (standard Lean axioms):
  `PaperLib.ArithmeticFunction.erdosPomeranceSchmutzSummand_def`,
  `PaperLib.ArithmeticFunction.erdosPomeranceSchmutzSummand_apply`,
  `PaperLib.ArithmeticFunction.erdosPomeranceSchmutzSummand_nonneg`,
  `PaperLib.ArithmeticFunction.summable_erdosPomeranceSchmutzSummand`,
  `PaperLib.ArithmeticFunction.erdosPomeranceSchmutzConstant_def`,
  `PaperLib.ArithmeticFunction.erdosPomeranceSchmutzConstant_pos`,
  `PaperLib.ArithmeticFunction.erdosPomeranceSchmutzConstant_lt_one`,
  `PaperLib.ArithmeticFunction.not_summable_prime_div_sub_one_sq`.
- Base cases (under standard Lean axioms), uniqueness, and $k = 0$ sharpness:
  `PaperLib.Nat.iterate_totient_pos`,
  `PaperLib.ArithmeticFunction.hasNormalOrder_iterate_carmichael_one_zfc`,
  `PaperLib.ArithmeticFunction.hasNormalOrder_iterate_carmichael_two_zfc`,
  `PaperLib.ArithmeticFunction.hasNormalOrder_of_abs_log_div_sub_rpow`,
  `PaperLib.ArithmeticFunction.eq_of_hasAsymptoticDensity_abs_sub_rpow`,
  `PaperLib.Nat.not_hasNormalOrder_iterate_totient_div_zero`,
  `PaperLib.ArithmeticFunction.not_hasNormalOrder_log_div_iterate_carmichael_zero`.
- Erdős–Granville–Pomerance–Spiro theorem and corollaries (standard Lean axioms):
  `PaperLib.Nat.hasNormalOrder_iterate_totient_div`,
  `PaperLib.Nat.hasNormalOrder_totient_div_totient_totient`,
  `PaperLib.Nat.hasAsymptoticDensity_iterate_totient_div`.
- Erdős–Pomerance–Schmutz theorem and corollaries (standard Lean axioms):
  `PaperLib.ArithmeticFunction.hasAsymptoticDensity_abs_log_div_carmichael_sub`,
  `PaperLib.ArithmeticFunction.hasAsymptoticDensity_abs_log_div_carmichael_sub'`,
  `PaperLib.ArithmeticFunction.exists_const_hasAsymptoticDensity_abs_log_div_carmichael_sub`,
  `PaperLib.ArithmeticFunction.exists_const_hasAsymptoticDensity_abs_log_div_carmichael_sub'`,
  `PaperLib.ArithmeticFunction.eventually_densityOneFilter_abs_log_div_carmichael_sub`,
  `PaperLib.ArithmeticFunction.tendsto_card_Icc_abs_log_div_carmichael_sub_gt_div_zero`,
  `PaperLib.ArithmeticFunction.tendsto_card_Icc_abs_log_div_carmichael_sub_gt_div_zero'`,
  `PaperLib.ArithmeticFunction.hasNormalOrder_second_term_log_div_carmichael`,
  `PaperLib.ArithmeticFunction.hasNormalOrder_second_term_log_totient_div_carmichael`.

## References

- P. Erdős (1955), cited in Erdős–Pomerance–Schmutz (1991), and P. Erdős, A. Granville,
  C. Pomerance, and C. Spiro (1990), *On the normal behavior of the iterates of some arithmetic
  functions*, in *Analytic Number Theory* (Allerton Park, IL, 1989), *Progr. Math.* **85**,
  Birkhäuser Boston, pp. 165–204, Theorem 1, `doi:10.1007/978-1-4612-3464-7_13` (`MR1084181`).
- P. Erdős, C. Pomerance, and E. Schmutz (1991), *Carmichael's lambda function*, *Acta Arith.*
  **58**, no. 4, 363–385, `doi:10.4064/aa-58-4-363-385` (`MR1121092`).
- G. Martin and C. Pomerance (2005), *The iterated Carmichael $\lambda$-function and the number of
  cycles of the power generator*, *Acta Arith.* **118**, no. 4, 305–335,
  `doi:10.4064/aa118-4-1` (`arXiv:math/0406335`).
- G. Tenenbaum (2015), *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed.,
  *Grad. Stud. Math.* **163**, American Mathematical Society, `doi:10.1090/gsm/163`.
- P. D. T. A. Elliott (1979), *Probabilistic Number Theory I: Mean-Value Theorems*, Springer,
  New York, `doi:10.1007/978-1-4612-9989-9`.
-/

public section

open Filter Finset ProbabilityTheory
open scoped Asymptotics Topology

section PrivateHelpers

private lemma tendsto_log_log_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
  (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_log_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (Real.log (n : ℝ)))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_log_nat_atTop

private lemma log_scales_pos_of_exp_exp_lt {x : ℝ} (hx : Real.exp (Real.exp 1) < x) :
    1 < Real.log (Real.log x) ∧ 0 < Real.log (Real.log (Real.log x)) := by
  have hl1 : Real.exp 1 < Real.log x := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hx
  have hl2 : 1 < Real.log (Real.log x) := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hl1
  exact ⟨hl2, Real.log_pos hl2⟩

private lemma eventually_exp_exp_lt_densityOneFilter :
    ∀ᶠ n : ℕ in Nat.densityOneFilter, Real.exp (Real.exp 1) < (n : ℝ) :=
  ((eventually_gt_atTop ⌊Real.exp (Real.exp 1)⌋₊).filter_mono
    Nat.densityOneFilter_le_atTop).mono fun _ hn ↦
      (Nat.lt_floor_add_one (Real.exp (Real.exp 1))).trans_le (by exact_mod_cast hn)

private lemma hasAsymptoticDensity_one_of_superset {S T : Set ℕ} (hST : S ⊆ T)
    (hS : HasAsymptoticDensity S 1) : HasAsymptoticDensity T 1 := by
  rw [Nat.hasAsymptoticDensity_one_iff_compl_zero] at hS ⊢
  exact PaperLib.ProbabilityTheory.HasAsymptoticDensity.mono_zero
    (Set.compl_subset_compl.mpr hST) hS

private lemma tendsto_card_filter_Icc_floor_div_zero_of_eventually {p : ℕ → Prop}
    [DecidablePred p] (hp : ∀ᶠ n : ℕ in Nat.densityOneFilter, p n) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n : ℕ ↦ ¬ p n)).card : ℝ) / x) atTop (𝓝 0) := by
  have hnat := (Nat.tendsto_card_filter_Icc_div_zero_of_eventually hp).comp
    (tendsto_nat_floor_atTop (α := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnat
    (eventually_ge_atTop (1 : ℝ) |>.mono fun _ hx ↦ div_nonneg (Nat.cast_nonneg _) (by linarith)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hfl1 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
    exact_mod_cast (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ x)).mpr (by norm_num; linarith)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (Nat.floor_le (by linarith))

end PrivateHelpers

/-! ### Part 1: Erdős–Pomerance–Schmutz Constant (Standard Lean Axioms) -/

namespace PaperLib.ArithmeticFunction

open _root_.ArithmeticFunction

/-- Prime-supported summand $(\log q) / (q - 1)^2$ appearing in the Erdős–Pomerance–Schmutz
constant, taking value $0$ at non-prime $q \in \mathbb{N}$. -/
@[expose] noncomputable def erdosPomeranceSchmutzSummand (q : ℕ) : ℝ :=
  if q.Prime then Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2 else 0

lemma erdosPomeranceSchmutzSummand_def (q : ℕ) :
    erdosPomeranceSchmutzSummand q =
      if q.Prime then Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2 else 0 := rfl

@[simp, grind =]
lemma erdosPomeranceSchmutzSummand_apply (q : ℕ) :
    erdosPomeranceSchmutzSummand q =
      if q.Prime then Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2 else 0 := rfl

/-- Pointwise nonnegativity of `PaperLib.ArithmeticFunction.erdosPomeranceSchmutzSummand`. -/
theorem erdosPomeranceSchmutzSummand_nonneg (q : ℕ) : 0 ≤ erdosPomeranceSchmutzSummand q := by
  rw [erdosPomeranceSchmutzSummand_apply]
  split_ifs with hq
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hq.one_lt.le)) (sq_nonneg _)
  · exact le_rfl

/-- Summability of $\sum_{q\text{ prime}} (\log q) / (q - 1)^2$ over $\mathbb{N}$. -/
theorem summable_erdosPomeranceSchmutzSummand : Summable erdosPomeranceSchmutzSummand := by
  refine ((summable_prime_gt_log_div_sq 0).mul_left 4).of_nonneg_of_le
    erdosPomeranceSchmutzSummand_nonneg fun q ↦ ?_
  by_cases hqp : q.Prime
  · have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
    have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
    simp only [erdosPomeranceSchmutzSummand_apply, hqp, hq0, and_self, ↓reduceIte]
    have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
    rw [← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos hq0)]
    linarith [mul_le_mul_of_nonneg_left (show (q : ℝ) ^ 2 ≤ 4 * ((q : ℝ) - 1) ^ 2 by nlinarith)
      hlog_nn]
  · simp [erdosPomeranceSchmutzSummand_apply, hqp]

/-- The Erdős–Pomerance–Schmutz (1991) constant
$A = -1 + \sum_{q\text{ prime}} \frac{\log q}{(q - 1)^2} = 0.2269688\dots$ governing the
second-order normal behavior of $\log(n / \lambda(n))$. -/
@[expose] noncomputable def erdosPomeranceSchmutzConstant : ℝ :=
  -1 + ∑' q : ℕ, erdosPomeranceSchmutzSummand q

lemma erdosPomeranceSchmutzConstant_def :
    erdosPomeranceSchmutzConstant = -1 + ∑' q : ℕ, erdosPomeranceSchmutzSummand q := rfl

/-- Strict positivity $0 < A$ of `PaperLib.ArithmeticFunction.erdosPomeranceSchmutzConstant`. -/
theorem erdosPomeranceSchmutzConstant_pos : 0 < erdosPomeranceSchmutzConstant := by
  have hsum_le : ∑ q ∈ ({2, 3, 5} : Finset ℕ), erdosPomeranceSchmutzSummand q ≤
      ∑' q : ℕ, erdosPomeranceSchmutzSummand q :=
    summable_erdosPomeranceSchmutzSummand.sum_le_tsum ({2, 3, 5} : Finset ℕ)
      fun q _ ↦ erdosPomeranceSchmutzSummand_nonneg q
  have hp5 : Nat.Prime 5 := by decide
  have heval : ∑ q ∈ ({2, 3, 5} : Finset ℕ), erdosPomeranceSchmutzSummand q =
      Real.log 2 / 1 + Real.log 3 / 4 + Real.log 5 / 16 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [erdosPomeranceSchmutzSummand_apply, Nat.prime_two, Nat.prime_three, hp5, ↓reduceIte]
    norm_num; ring
  have hexp16 : Real.exp 16 < (2 : ℝ) ^ 16 * (3 : ℝ) ^ 4 * 5 := by
    have he1 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h16 : Real.exp 16 = (Real.exp 1) ^ 16 := by
      simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 16
    rw [h16]
    exact lt_trans (pow_lt_pow_left₀ he1 (Real.exp_nonneg 1) (by norm_num)) (by norm_num)
  have hlog16 : 16 < 16 * Real.log 2 + 4 * Real.log 3 + Real.log 5 := by
    have hlt := Real.log_lt_log (Real.exp_pos 16) hexp16
    rw [Real.log_exp, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlt
    push_cast at hlt; linarith
  rw [erdosPomeranceSchmutzConstant_def]; linarith

/-- Strict upper bound $A < 1$ on `PaperLib.ArithmeticFunction.erdosPomeranceSchmutzConstant`. -/
theorem erdosPomeranceSchmutzConstant_lt_one : erdosPomeranceSchmutzConstant < 1 := by
  let S : Finset ℕ := {2, 3, 5, 7, 11}
  have hS_sum : Summable (fun q : ℕ ↦ if q ∈ S then erdosPomeranceSchmutzSummand q else 0) :=
    summable_of_ne_finset_zero (s := S) fun q hq ↦ by simp [hq]
  have htail_sum := summable_prime_gt_log_div_sq 11
  let dom : ℕ → ℝ := fun q ↦ (if q ∈ S then erdosPomeranceSchmutzSummand q else 0) +
    (6 / 5 : ℝ) * (if q.Prime ∧ (11 : ℝ) < (q : ℝ) then Real.log (q : ℝ) / (q : ℝ) ^ 2 else 0)
  have hle_dom : ∀ q : ℕ, erdosPomeranceSchmutzSummand q ≤ dom q := fun q ↦ by
    dsimp only [dom]
    by_cases hqp : q.Prime
    · by_cases hq11 : q ≤ 11
      · have hmem : q ∈ S := by
          have := hqp.two_le
          interval_cases q <;> first | decide | exact absurd hqp (by decide)
        simp [hmem, show ¬ (11 : ℝ) < (q : ℝ) from not_lt.mpr (by exact_mod_cast hq11)]
      · have hgt11 : (11 : ℝ) < (q : ℝ) := by exact_mod_cast not_le.mp hq11
        have hnotS : q ∉ S := fun hm ↦ by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl <;> omega
        simp only [erdosPomeranceSchmutzSummand_apply, hnotS, hqp, hgt11, and_self, ↓reduceIte,
          zero_add]
        have hq12 : (12 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 12 ≤ q)
        have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
        rw [← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos (by linarith))
          (sq_pos_of_pos (by linarith))]
        nlinarith [show (q : ℝ) ^ 2 ≤ (6 / 5 : ℝ) * ((q : ℝ) - 1) ^ 2 by nlinarith]
    · simp only [erdosPomeranceSchmutzSummand_apply, hqp, false_and, ↓reduceIte, mul_zero, add_zero]
      split_ifs <;> exact le_rfl
  have htsum_le : ∑' q : ℕ, erdosPomeranceSchmutzSummand q ≤
      (∑ q ∈ S, erdosPomeranceSchmutzSummand q) + (6 / 5 : ℝ) * ∑' q : ℕ,
        (if q.Prime ∧ (11 : ℝ) < (q : ℝ) then Real.log (q : ℝ) / (q : ℝ) ^ 2 else 0) :=
    (summable_erdosPomeranceSchmutzSummand.tsum_le_tsum hle_dom
      (hS_sum.add (htail_sum.mul_left (6 / 5)))).trans_eq <|
      (hS_sum.tsum_add (htail_sum.mul_left (6 / 5))).trans <| by
        rw [tsum_eq_sum (s := S) fun q hq ↦ by simp [hq], Finset.sum_ite_mem, Finset.inter_self,
          htail_sum.tsum_mul_left]
  have htail_le := tsum_prime_gt_log_div_sq_le (by norm_num : (0 : ℝ) < 11)
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    simp only [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  have hl2 : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hl3 : Real.log 3 < 2 * Real.log 2 := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_lt_log (by norm_num) (by norm_num : (3 : ℝ) < 2 ^ 2)
  have hl5 : Real.log 5 < 3 * Real.log 2 := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_lt_log (by norm_num) (by norm_num : (5 : ℝ) < 2 ^ 3)
  have hl7 : Real.log 7 < 3 * Real.log 2 := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_lt_log (by norm_num) (by norm_num : (7 : ℝ) < 2 ^ 3)
  have hl11 : Real.log 11 < 4 * Real.log 2 := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_lt_log (by norm_num) (by norm_num : (11 : ℝ) < 2 ^ 4)
  have hp5 : Nat.Prime 5 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have hS_eval : ∑ q ∈ S, erdosPomeranceSchmutzSummand q =
      Real.log 2 / 1 + Real.log 3 / 4 + Real.log 5 / 16 +
        Real.log 7 / 36 + Real.log 11 / 100 := by
    dsimp only [S]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [erdosPomeranceSchmutzSummand_apply, Nat.prime_two, Nat.prime_three, hp5, hp7, hp11,
      ↓reduceIte]
    norm_num; ring
  rw [erdosPomeranceSchmutzConstant_def]; linarith

/-- Divergence of the prime series $\sum_{q\text{ prime}} q / (q - 1)^2$: omitting $\log q$ from the
Erdős–Pomerance–Schmutz summand produces a non-summable series over $\mathbb{N}$. -/
theorem not_summable_prime_div_sub_one_sq :
    ¬ Summable (fun q : ℕ ↦ if q.Prime then (q : ℝ) / ((q : ℝ) - 1) ^ 2 else 0) := by
  intro hs
  refine not_summable_one_div_on_primes <|
    hs.of_nonneg_of_le (fun q ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) q) fun q ↦ ?_
  by_cases hqp : q.Prime
  · have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
    simp only [Set.indicator_of_mem (s := {p : ℕ | p.Prime}) hqp, hqp, ↓reduceIte]
    rw [div_le_div_iff₀ (by linarith) (sq_pos_of_pos (by linarith))]; nlinarith
  · simp [hqp]

end PaperLib.ArithmeticFunction

/-! ### Part 2: Unconditional Iterated Positivity, Base Cases, Uniqueness, and Sharpness -/

namespace PaperLib.Nat

/-- Every iterate $\varphi^{[k]}(n)$ of Euler's totient function satisfies $1 \le \varphi^{[k]}(n)$
for all $k \in \mathbb{N}$ and $n \ge 1$. -/
theorem iterate_totient_pos {k n : ℕ} (hn : 1 ≤ n) : 1 ≤ _root_.Nat.totient^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [Function.iterate_succ_apply']; exact _root_.Nat.totient_pos.mpr ih

/-- Hypothesis-sharpness for Erdős–Granville–Pomerance–Spiro: the requirement $1 \le k$ cannot be
relaxed to $k = 0$, since $\varphi^{[0]}(n) / \varphi^{[1]}(n) = n / \varphi(n) \ge 1$ for every
$n \ge 1$ whereas the $k = 0$ scale vanishes identically. -/
theorem not_hasNormalOrder_iterate_totient_div_zero :
    ¬ _root_.Nat.HasNormalOrder
      (fun n : ℕ ↦ ((_root_.Nat.totient^[0] n : ℕ) : ℝ) / ((_root_.Nat.totient^[0 + 1] n : ℕ) : ℝ))
      (fun n : ℕ ↦ ((0 : ℕ) : ℝ) * Real.exp Real.eulerMascheroniConstant *
        Real.log (Real.log (Real.log (n : ℝ)))) := by
  intro h
  have hd1 := (_root_.Nat.hasNormalOrder_iff.mp h) 1 zero_lt_one
  refine zero_ne_one ((((Set.finite_singleton 0).subset fun n hn ↦
    ?_).hasAsymptoticDensity_zero).unique hd1)
  rw [Set.mem_ofPred_eq] at hn
  simp only [Function.iterate_zero_apply, zero_add, Function.iterate_one, _root_.Nat.cast_zero,
    zero_mul, sub_zero, abs_zero, mul_zero] at hn
  rw [Set.mem_singleton_iff]; by_contra hn0
  have hn_pos : (0 : ℝ) < (n : ℝ) := _root_.Nat.cast_pos.mpr (_root_.Nat.pos_of_ne_zero hn0)
  have hφ_pos : (0 : ℝ) < (n.totient : ℝ) :=
    _root_.Nat.cast_pos.mpr (_root_.Nat.totient_pos.mpr (_root_.Nat.pos_of_ne_zero hn0))
  linarith [_root_.div_pos hn_pos hφ_pos, le_abs_self ((n : ℝ) / (n.totient : ℝ))]

end PaperLib.Nat

namespace PaperLib.ArithmeticFunction

open _root_.ArithmeticFunction

/-- Unconditional base case (under standard Lean axioms) at $k = 1$ for the iterated Carmichael
normal-order law (Erdős 1955): $\log(n / \lambda^{[1]}(n))$ has Hardy–Ramanujan normal order
$\frac{1}{(1 - 1)!} (\log \log n)^1 \log \log \log n$. -/
theorem hasNormalOrder_iterate_carmichael_one_zfc :
    Nat.HasNormalOrder
      (fun n : ℕ ↦ Real.log ((n : ℝ) / ((carmichael^[1] n : ℕ) : ℝ)))
      (fun n : ℕ ↦ (1 / ((1 - 1).factorial : ℝ)) *
        (Real.log (Real.log (n : ℝ))) ^ 1 * Real.log (Real.log (Real.log (n : ℝ)))) := by
  simpa only [Function.iterate_one, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one,
    one_mul, pow_one] using hasNormalOrder_log_div_carmichael

/-- Unconditional base case (under standard Lean axioms) at $k = 2$ for the iterated Carmichael
normal-order law (Martin–Pomerance 2005): $\log(n / \lambda^{[2]}(n))$ has Hardy–Ramanujan
normal order $\frac{1}{(2 - 1)!} (\log \log n)^2 \log \log \log n$. -/
theorem hasNormalOrder_iterate_carmichael_two_zfc :
    Nat.HasNormalOrder
      (fun n : ℕ ↦ Real.log ((n : ℝ) / ((carmichael^[2] n : ℕ) : ℝ)))
      (fun n : ℕ ↦ (1 / ((2 - 1).factorial : ℝ)) *
        (Real.log (Real.log (n : ℝ))) ^ 2 * Real.log (Real.log (Real.log (n : ℝ)))) := by
  simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply, Nat.reduceSub,
    Nat.factorial_one, Nat.cast_one, div_one, one_mul] using
    hasNormalOrder_log_div_carmichael_carmichael

/-- Normal-order deduction (under standard Lean axioms): any sequence $u : \mathbb{N} \to
\mathbb{R}$ satisfying an Erdős–Pomerance–Schmutz two-term asymptotic bound with constant
$A \in \mathbb{R}$ at exponent $-1 + 1 / 2$ on a density-$1$ subset of $\{n : e^e < n\}$ has
$\log(n / u(n))$ of Hardy–Ramanujan normal order $(\log \log n)(\log \log \log n)$. -/
theorem hasNormalOrder_of_abs_log_div_sub_rpow {u : ℕ → ℝ} {A : ℝ}
    (hu : HasAsymptoticDensity
      {n : ℕ | Real.exp (Real.exp 1) < (n : ℝ) ∧
        |Real.log ((n : ℝ) / u n) -
          Real.log (Real.log (n : ℝ)) * (Real.log (Real.log (Real.log (n : ℝ))) + A)| ≤
          Real.log (Real.log (n : ℝ)) *
            (Real.log (Real.log (Real.log (n : ℝ)))) ^ (-1 + (1 / 2 : ℝ))} 1) :
    Nat.HasNormalOrder
      (fun n : ℕ ↦ Real.log ((n : ℝ) / u n))
      (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) * Real.log (Real.log (Real.log (n : ℝ)))) := by
  rw [Nat.hasNormalOrder_iff]; intro ε hε; rw [← Nat.eventually_densityOneFilter_iff_density_one]
  have hrpow : Tendsto
      (fun n : ℕ ↦ (Real.log (Real.log (Real.log (n : ℝ)))) ^ (-1 + (1 / 2 : ℝ))) atTop (𝓝 0) := by
    rw [show (-1 + (1 / 2 : ℝ)) = -(1 / 2 : ℝ) by norm_num]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_log_log_log_nat_atTop
  have hrat : Tendsto
      (fun n : ℕ ↦ (|A| + (Real.log (Real.log (Real.log (n : ℝ)))) ^ (-1 + (1 / 2 : ℝ))) /
        Real.log (Real.log (Real.log (n : ℝ)))) atTop (𝓝 0) := by
    have hnum : Tendsto
        (fun n : ℕ ↦ |A| + (Real.log (Real.log (Real.log (n : ℝ)))) ^ (-1 + (1 / 2 : ℝ)))
        atTop (𝓝 (|A| + 0)) := tendsto_const_nhds.add hrpow
    simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
      hnum.mul (tendsto_inv_atTop_zero.comp tendsto_log_log_log_nat_atTop)
  filter_upwards [Nat.eventually_densityOneFilter_iff_density_one.mpr hu,
    (hrat.eventually (gt_mem_nhds hε)).filter_mono Nat.densityOneFilter_le_atTop] with n hb hlt
  rcases hb with ⟨hn_ee, hbd⟩
  rcases log_scales_pos_of_exp_exp_lt hn_ee with ⟨hl2_gt1, hl3_pos⟩
  have hl2_pos : 0 < Real.log (Real.log (n : ℝ)) := zero_lt_one.trans hl2_gt1
  have htri : |Real.log ((n : ℝ) / u n) -
      Real.log (Real.log (n : ℝ)) * Real.log (Real.log (Real.log (n : ℝ)))| ≤
      |Real.log ((n : ℝ) / u n) -
        Real.log (Real.log (n : ℝ)) * (Real.log (Real.log (Real.log (n : ℝ))) + A)| +
        Real.log (Real.log (n : ℝ)) * |A| := by
    rw [show Real.log ((n : ℝ) / u n) -
        Real.log (Real.log (n : ℝ)) * Real.log (Real.log (Real.log (n : ℝ))) =
      (Real.log ((n : ℝ) / u n) -
        Real.log (Real.log (n : ℝ)) * (Real.log (Real.log (Real.log (n : ℝ))) + A)) +
        Real.log (Real.log (n : ℝ)) * A by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos hl2_pos])
  rw [abs_of_pos (mul_pos hl2_pos hl3_pos)]
  have hmul : |A| + (Real.log (Real.log (Real.log (n : ℝ)))) ^ (-1 + (1 / 2 : ℝ)) ≤
      ε * Real.log (Real.log (Real.log (n : ℝ))) := ((div_lt_iff₀ hl3_pos).mp hlt).le
  nlinarith [mul_le_mul_of_nonneg_left hmul hl2_pos.le]

/-- Uniqueness (under standard Lean axioms) of the second-order constant $A$ in an
Erdős–Pomerance–Schmutz asymptotic: if both $A_1$ and $A_2$ satisfy the two-term bound at
$\varepsilon = 1 / 2$ for the same sequence $F : \mathbb{N} \to \mathbb{R}$ on subsets of
$\{n : e^e < n\}$ of asymptotic natural density $1$, then $A_1 = A_2$. -/
theorem eq_of_hasAsymptoticDensity_abs_sub_rpow {F : ℕ → ℝ} {A₁ A₂ : ℝ}
    (h₁ : HasAsymptoticDensity
      {n : ℕ | Real.exp (Real.exp 1) < (n : ℝ) ∧
        |F n - Real.log (Real.log (n : ℝ)) * (Real.log (Real.log (Real.log (n : ℝ))) + A₁)| ≤
          Real.log (Real.log (n : ℝ)) *
            (Real.log (Real.log (Real.log (n : ℝ)))) ^ (-1 + (1 / 2 : ℝ))} 1)
    (h₂ : HasAsymptoticDensity
      {n : ℕ | Real.exp (Real.exp 1) < (n : ℝ) ∧
        |F n - Real.log (Real.log (n : ℝ)) * (Real.log (Real.log (Real.log (n : ℝ))) + A₂)| ≤
          Real.log (Real.log (n : ℝ)) *
            (Real.log (Real.log (Real.log (n : ℝ)))) ^ (-1 + (1 / 2 : ℝ))} 1) :
    A₁ = A₂ := by
  by_contra hne
  have hdiff_pos : 0 < |A₁ - A₂| := abs_sub_pos.mpr hne
  have hrpow : Tendsto
      (fun n : ℕ ↦ 2 * (Real.log (Real.log (Real.log (n : ℝ)))) ^ (-1 + (1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    rw [show (-1 + (1 / 2 : ℝ)) = -(1 / 2 : ℝ) by norm_num]
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_log_log_log_nat_atTop).const_mul 2
  have hev := (Nat.eventually_densityOneFilter_iff_density_one.mpr h₁).and
    ((Nat.eventually_densityOneFilter_iff_density_one.mpr h₂).and
      ((hrpow.eventually (gt_mem_nhds hdiff_pos)).filter_mono Nat.densityOneFilter_le_atTop))
  obtain ⟨n, ⟨hn_ee, hb₁⟩, ⟨_, hb₂⟩, hsmall⟩ := hev.exists
  let l₂ : ℝ := Real.log (Real.log (n : ℝ))
  let l₃ : ℝ := Real.log (Real.log (Real.log (n : ℝ)))
  have hl2_pos : 0 < l₂ := zero_lt_one.trans (log_scales_pos_of_exp_exp_lt hn_ee).1
  have htri : l₂ * |A₁ - A₂| ≤ |F n - l₂ * (l₃ + A₂)| + |F n - l₂ * (l₃ + A₁)| :=
    calc l₂ * |A₁ - A₂| = |l₂ * (A₁ - A₂)| := by rw [abs_mul, abs_of_pos hl2_pos]
      _ = |(F n - l₂ * (l₃ + A₂)) - (F n - l₂ * (l₃ + A₁))| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  change |F n - l₂ * (l₃ + A₁)| ≤ l₂ * l₃ ^ (-1 + (1 / 2 : ℝ)) at hb₁
  change |F n - l₂ * (l₃ + A₂)| ≤ l₂ * l₃ ^ (-1 + (1 / 2 : ℝ)) at hb₂
  change 2 * l₃ ^ (-1 + (1 / 2 : ℝ)) < |A₁ - A₂| at hsmall
  nlinarith [mul_lt_mul_of_pos_left hsmall hl2_pos]

/-- Counterexample at $k = 0$ for the iterated Carmichael normal-order scale: $\log(n /
\lambda^{[0]}(n)) = 0$ identically whereas the $k = 0$ scale $\frac{1}{(0 - 1)!} (\log \log
n)^0 \log \log \log n$ evaluates to $\log \log \log n \to +\infty$, so the formula requires
$1 \le k$. -/
theorem not_hasNormalOrder_log_div_iterate_carmichael_zero :
    ¬ Nat.HasNormalOrder
      (fun n : ℕ ↦ Real.log ((n : ℝ) / ((carmichael^[0] n : ℕ) : ℝ)))
      (fun n : ℕ ↦ (1 / ((0 - 1).factorial : ℝ)) *
        (Real.log (Real.log (n : ℝ))) ^ 0 * Real.log (Real.log (Real.log (n : ℝ)))) := by
  intro h
  have hd1 := (Nat.hasNormalOrder_iff.mp h) (1 / 2) (by norm_num)
  refine zero_ne_one ((((Set.finite_Iio (⌊Real.exp (Real.exp 1)⌋₊ + 1)).subset fun n hn ↦
    ?_).hasAsymptoticDensity_zero).unique hd1)
  rw [Set.mem_ofPred_eq] at hn
  have hlog0 : Real.log ((n : ℝ) / ((carmichael^[0] n : ℕ) : ℝ)) = 0 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp [div_self (Nat.cast_ne_zero (R := ℝ).mpr hn0)]
  simp only [hlog0, Nat.zero_sub, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, one_mul,
    zero_sub, abs_neg] at hn
  rw [Set.mem_Iio]; by_contra hge
  have hl3_pos : 0 < Real.log (Real.log (Real.log (n : ℝ))) :=
    (log_scales_pos_of_exp_exp_lt
      ((Nat.lt_floor_add_one _).trans_le (by exact_mod_cast not_lt.mp hge))).2
  rw [abs_of_pos hl3_pos] at hn; linarith

end PaperLib.ArithmeticFunction

/-! ### Part 3: Erdős–Granville–Pomerance–Spiro (1990) (Standard Lean Axioms) -/

section EGPSProof

private lemma egps_iterate_totient_div_eq_prod {k n : ℕ} (hn : 1 ≤ n) :
    ((Nat.totient^[k] n : ℕ) : ℝ) / ((Nat.totient^[k + 1] n : ℕ) : ℝ) =
      ∏ q ∈ (Nat.totient^[k] n).primeFactors, ((q : ℝ) / ((q : ℝ) - 1)) := by
  have hm_pos : 0 < Nat.totient^[k] n := Nat.totient_iterate_pos hn k
  have hm0 : ((Nat.totient^[k] n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  rw [Nat.cast_totient_iterate_succ_eq_mul_prod, div_mul_eq_div_div, div_self hm0,
    one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
  field_simp [(by linarith : (q : ℝ) ≠ 0), (by linarith : (q : ℝ) - 1 ≠ 0)]

private lemma egps_hasNormalOrder_const_mul_log_log_log_of_tendsto {f : ℕ → ℝ} {C : ℝ}
    (hC : 0 < C)
    (hexc : ∀ ε > 0, Tendsto (fun N : ℕ ↦
      (((Icc 1 N).filter (fun n ↦
        ε * (C * Real.log (Real.log (Real.log (N : ℝ)))) <
          |f n - C * Real.log (Real.log (Real.log (N : ℝ)))|)).card : ℝ) / (N : ℝ)) atTop (𝓝 0)) :
    Nat.HasNormalOrder f (fun n ↦ C * Real.log (Real.log (Real.log (n : ℝ)))) := by
  classical
  refine Nat.HasNormalOrder.of_tendsto_exceptional_div_zero fun ε hε ↦ ?_
  have hsqrt0 : Tendsto (fun N : ℕ ↦ 1 / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  let B₀ : ℝ := (Real.exp (Real.exp (Real.exp 1)) + 1) ^ 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hsqrt0.add (hexc (ε / 4) (by positivity)))
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop ⌈B₀⌉₊,
    tendsto_log_log_log_nat_atTop.eventually_gt_atTop (4 / ε)] with N hN1 hNB hNl3
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hNB_r : B₀ < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil B₀) (by exact_mod_cast hNB)
  have hsub : (Icc 1 N).filter (fun n : ℕ ↦
        ε * |C * Real.log (Real.log (Real.log (n : ℝ)))| <
          |f n - C * Real.log (Real.log (Real.log (n : ℝ)))|) ⊆
      Icc 1 ⌊Real.sqrt (N : ℝ)⌋₊ ∪
        (Icc 1 N).filter (fun n : ℕ ↦
          (ε / 4) * (C * Real.log (Real.log (Real.log (N : ℝ)))) <
            |f n - C * Real.log (Real.log (Real.log (N : ℝ)))|) := by
    intro n hn; rcases mem_filter.mp hn with ⟨hnI, hbad⟩
    by_cases hle : (n : ℝ) ≤ Real.sqrt (N : ℝ)
    · exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp hnI).1,
        (Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr hle⟩)
    · refine mem_union_right _ (mem_filter.mpr ⟨hnI, ?_⟩); by_contra hgood; push Not at hgood
      have hsqrt := not_le.mp hle
      have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (mem_Icc.mp hnI).2
      have hsqrt_gt : Real.exp (Real.exp (Real.exp 1)) < Real.sqrt (N : ℝ) := by
        have hlt := Real.sqrt_lt_sqrt (sq_nonneg _) hNB_r
        rw [Real.sqrt_sq (by positivity)] at hlt; linarith
      have hn_eee : Real.exp (Real.exp (Real.exp 1)) < (n : ℝ) := hsqrt_gt.trans hsqrt
      have hn1 : (1 : ℝ) < (n : ℝ) :=
        (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans
          ((Real.exp_lt_exp.mpr
            (Real.exp_lt_exp.mpr (Real.one_lt_exp_iff.mpr one_pos))).trans hn_eee)
      have hl1 : Real.exp (Real.exp 1) < Real.log (n : ℝ) := by
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hn_eee
      have hl2 : Real.exp 1 < Real.log (Real.log (n : ℝ)) := by
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hl1
      have hl3 : 1 < Real.log (Real.log (Real.log (n : ℝ))) := by
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hl2
      have hsq : (N : ℝ) < (n : ℝ) ^ 2 := by
        have hm := mul_lt_mul hsqrt hsqrt.le (Real.sqrt_pos.mpr hNR_pos) (by linarith)
        rwa [Real.mul_self_sqrt hNR_pos.le, ← sq] at hm
      have hlogN : Real.log (N : ℝ) < 2 * Real.log (n : ℝ) := by
        simpa [Real.log_pow] using Real.log_lt_log hNR_pos hsq
      have hll_n_pos : 0 < Real.log (Real.log (n : ℝ)) := (Real.exp_pos 1).trans hl2
      have hll_mono : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (N : ℝ)) :=
        Real.log_le_log (Real.log_pos hn1) (Real.log_le_log (by linarith) hnN)
      have hll_diff : Real.log (Real.log (N : ℝ)) - Real.log (Real.log (n : ℝ)) ≤ 1 := by
        have h := Real.log_lt_log (Real.log_pos (lt_of_lt_of_le hn1 hnN)) hlogN
        rw [Real.log_mul two_ne_zero (Real.log_pos hn1).ne'] at h; linarith [Real.log_two_lt_d9]
      have hl3_mono : Real.log (Real.log (Real.log (n : ℝ))) ≤
          Real.log (Real.log (Real.log (N : ℝ))) := Real.log_le_log hll_n_pos hll_mono
      have hl3_diff : Real.log (Real.log (Real.log (N : ℝ))) -
          Real.log (Real.log (Real.log (n : ℝ))) ≤ 1 := by
        have h1_lt_ll : 1 < Real.log (Real.log (n : ℝ)) :=
          lt_trans (Real.one_lt_exp_iff.mpr one_pos) hl2
        have h := Real.log_lt_log (lt_of_lt_of_le hll_n_pos hll_mono) (by linarith :
          Real.log (Real.log (N : ℝ)) < 2 * Real.log (Real.log (n : ℝ)))
        rw [Real.log_mul two_ne_zero hll_n_pos.ne'] at h; linarith [Real.log_two_lt_d9]
      have hl3_ratio : Real.log (Real.log (Real.log (N : ℝ))) ≤
          2 * Real.log (Real.log (Real.log (n : ℝ))) := by linarith
      rw [abs_of_pos (mul_pos hC (by linarith))] at hbad
      have htri : |f n - C * Real.log (Real.log (Real.log (n : ℝ)))| ≤
          |f n - C * Real.log (Real.log (Real.log (N : ℝ)))| +
            C * (Real.log (Real.log (Real.log (N : ℝ))) -
              Real.log (Real.log (Real.log (n : ℝ)))) := by
        rw [show f n - C * Real.log (Real.log (Real.log (n : ℝ))) =
          (f n - C * Real.log (Real.log (Real.log (N : ℝ)))) +
            C * (Real.log (Real.log (Real.log (N : ℝ))) -
              Real.log (Real.log (Real.log (n : ℝ)))) by ring]
        exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (mul_nonneg hC.le (by linarith))])
      have h4eps : 4 < ε * Real.log (Real.log (Real.log (N : ℝ))) := by
        have := (div_lt_iff₀ hε).mp hNl3; linarith
      have h2eps : 2 < ε * Real.log (Real.log (Real.log (n : ℝ))) := by nlinarith
      have hC1 : C < (ε / 2) * (C * Real.log (Real.log (Real.log (n : ℝ)))) := by
        have := mul_lt_mul_of_pos_left h2eps hC; linarith
      have hC2 : (ε / 4) * (C * Real.log (Real.log (Real.log (N : ℝ)))) ≤
          (ε / 2) * (C * Real.log (Real.log (Real.log (n : ℝ)))) := by
        have := mul_le_mul_of_nonneg_left hl3_ratio
          (mul_nonneg (show (0 : ℝ) ≤ ε / 4 by positivity) hC.le)
        linarith
      have hC3 : C * (Real.log (Real.log (Real.log (N : ℝ))) -
          Real.log (Real.log (Real.log (n : ℝ)))) ≤ C :=
        mul_le_of_le_one_right hC.le hl3_diff
      linarith
  have hcard : (((Icc 1 N).filter (fun n : ℕ ↦
        ε * |C * Real.log (Real.log (Real.log (n : ℝ)))| <
          |f n - C * Real.log (Real.log (Real.log (n : ℝ)))|)).card : ℝ) ≤
      Real.sqrt (N : ℝ) + (((Icc 1 N).filter (fun n : ℕ ↦
        (ε / 4) * (C * Real.log (Real.log (Real.log (N : ℝ)))) <
          |f n - C * Real.log (Real.log (Real.log (N : ℝ)))|)).card : ℝ) := by
    have hc1 := Nat.cast_le (α := ℝ).mpr ((card_le_card hsub).trans (card_union_le _ _))
    rw [Nat.cast_add] at hc1
    linarith [show ((Icc 1 ⌊Real.sqrt (N : ℝ)⌋₊).card : ℝ) ≤ Real.sqrt (N : ℝ) by
      simpa using Nat.floor_le (Real.sqrt_nonneg (N : ℝ))]
  have hsqrt_div : Real.sqrt (N : ℝ) / (N : ℝ) = 1 / Real.sqrt (N : ℝ) := by
    rw [div_eq_div_iff hNR_pos.ne' (Real.sqrt_pos.mpr hNR_pos).ne', one_mul,
      Real.mul_self_sqrt hNR_pos.le]
  exact (div_le_div_of_nonneg_right hcard hNR_pos.le).trans_eq (by rw [add_div, hsqrt_div])

private lemma egps_prod_upper_le {k n : ℕ} {y η B : ℝ} (hn1 : 1 ≤ n)
    (hhi_ok : (∑ q ∈ (Nat.totient^[k] n).primeFactors.filter (fun q : ℕ ↦ y < (q : ℝ)),
        (1 / (q : ℝ))) ≤ η)
    (hprod_hi_le : (∏ q ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, ((q : ℝ) / ((q : ℝ) - 1))) ≤ B) :
    ((Nat.totient^[k] n : ℕ) : ℝ) / ((Nat.totient^[k + 1] n : ℕ) : ℝ) ≤
      Real.exp (2 * η) * B := by
  have hfac_ge1 : ∀ q : ℕ, q.Prime → (1 : ℝ) ≤ (q : ℝ) / ((q : ℝ) - 1) := fun q hq ↦ by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
    rw [one_le_div (by linarith)]; linarith
  rw [egps_iterate_totient_div_eq_prod hn1,
    ← Finset.prod_filter_mul_prod_filter_not (Nat.totient^[k] n).primeFactors
      (fun q : ℕ ↦ (q : ℝ) ≤ y)]
  have h1 : (∏ q ∈ (Nat.totient^[k] n).primeFactors.filter (fun q : ℕ ↦ (q : ℝ) ≤ y),
        ((q : ℝ) / ((q : ℝ) - 1))) ≤
      ∏ q ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, ((q : ℝ) / ((q : ℝ) - 1)) := by
    refine Finset.prod_le_prod_of_subset_of_one_le₀ ?_
      (fun q hq ↦ by
        linarith [hfac_ge1 q (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)])
      (fun q hq _ ↦ hfac_ge1 q (mem_filter.mp hq).2)
    intro q hq; rcases mem_filter.mp hq with ⟨hqm, hqle⟩
    have hqpr := Nat.prime_of_mem_primeFactors hqm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hqpr.one_le, Nat.le_floor hqle⟩, hqpr⟩
  have h2 : (∏ q ∈ (Nat.totient^[k] n).primeFactors.filter (fun q : ℕ ↦ ¬ (q : ℝ) ≤ y),
        ((q : ℝ) / ((q : ℝ) - 1))) ≤ Real.exp (2 * η) := by
    have hflt : (Nat.totient^[k] n).primeFactors.filter (fun q : ℕ ↦ ¬ (q : ℝ) ≤ y) =
        (Nat.totient^[k] n).primeFactors.filter (fun q : ℕ ↦ y < (q : ℝ)) :=
      filter_congr fun _ _ ↦ not_le
    rw [hflt]
    calc _ ≤ ∏ q ∈ (Nat.totient^[k] n).primeFactors.filter (fun q : ℕ ↦ y < (q : ℝ)),
          Real.exp (2 * (1 / (q : ℝ))) :=
        Finset.prod_le_prod₀ (fun q hq ↦ by
          have := hfac_ge1 q (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1); linarith)
          fun q hq ↦ by
            have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).two_le
            have hq_le : (q : ℝ) / ((q : ℝ) - 1) ≤ 1 + 2 * (1 / (q : ℝ)) := by
              rw [show 1 + 2 * (1 / (q : ℝ)) = ((q : ℝ) + 2) / (q : ℝ) by
                field_simp [(by linarith : (q : ℝ) ≠ 0)],
                div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
            exact hq_le.trans (by linarith [Real.add_one_le_exp (2 * (1 / (q : ℝ)))])
      _ = Real.exp (2 * ∑ q ∈ (Nat.totient^[k] n).primeFactors.filter
            (fun q : ℕ ↦ y < (q : ℝ)), (1 / (q : ℝ))) := by
          rw [← Real.exp_sum, ← mul_sum]
      _ ≤ Real.exp (2 * η) := Real.exp_le_exp.mpr (by linarith)
  rw [mul_comm]
  exact mul_le_mul h2 (h1.trans hprod_hi_le)
    (Finset.prod_nonneg fun q hq ↦ by
      have := hfac_ge1 q (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1); linarith)
    (Real.exp_pos _).le

private lemma egps_prod_lower_ge {k n : ℕ} {y η B : ℝ} (hn1 : 1 ≤ n)
    (hlo_ok : (∑ q ∈ (Nat.primesLE ⌊y⌋₊).filter (fun q : ℕ ↦ ¬ (q ∣ Nat.totient^[k] n)),
        (1 / (q : ℝ))) ≤ η)
    (hprod_lo_ge : B ≤ ∏ q ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, ((q : ℝ) / ((q : ℝ) - 1))) :
    Real.exp (-2 * η) * B ≤
      ((Nat.totient^[k] n : ℕ) : ℝ) / ((Nat.totient^[k + 1] n : ℕ) : ℝ) := by
  have hfac_ge1 : ∀ q : ℕ, q.Prime → (1 : ℝ) ≤ (q : ℝ) / ((q : ℝ) - 1) := fun q hq ↦ by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
    rw [one_le_div (by linarith)]; linarith
  rw [egps_iterate_totient_div_eq_prod hn1]
  let P_lo := (Icc 1 ⌊y⌋₊).filter Nat.Prime
  have hP_lo_eq : P_lo = Nat.primesLE ⌊y⌋₊ := by
    ext q; simp only [P_lo, mem_filter, mem_Icc, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨_, hle⟩, hpr⟩ ↦ ⟨hle, hpr⟩, fun ⟨hle, hpr⟩ ↦ ⟨⟨hpr.one_le, hle⟩, hpr⟩⟩
  have hsub_lo : P_lo.filter (fun q : ℕ ↦ q ∣ Nat.totient^[k] n) ⊆
      (Nat.totient^[k] n).primeFactors := fun q hq ↦ by
    rcases mem_filter.mp hq with ⟨hqP, hdvd⟩
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hqP).2, hdvd,
      (Nat.totient_iterate_pos hn1 k).ne'⟩
  have hstep1 : (∏ q ∈ P_lo.filter (fun q : ℕ ↦ q ∣ Nat.totient^[k] n),
        ((q : ℝ) / ((q : ℝ) - 1))) ≤
      ∏ q ∈ (Nat.totient^[k] n).primeFactors, ((q : ℝ) / ((q : ℝ) - 1)) :=
    Finset.prod_le_prod_of_subset_of_one_le₀ hsub_lo
      (fun q hq ↦ by linarith [hfac_ge1 q (mem_filter.mp (mem_filter.mp hq).1).2])
      (fun q hq _ ↦ hfac_ge1 q (Nat.prime_of_mem_primeFactors hq))
  have hstep2 : (∏ q ∈ P_lo, ((q : ℝ) / ((q : ℝ) - 1))) *
        (∏ q ∈ P_lo.filter (fun q : ℕ ↦ ¬ (q ∣ Nat.totient^[k] n)), (1 - 1 / (q : ℝ))) =
      ∏ q ∈ P_lo.filter (fun q : ℕ ↦ q ∣ Nat.totient^[k] n), ((q : ℝ) / ((q : ℝ) - 1)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not P_lo (fun q : ℕ ↦ q ∣ Nat.totient^[k] n),
      mul_assoc]
    have h1 : (∏ q ∈ P_lo.filter (fun q : ℕ ↦ ¬ (q ∣ Nat.totient^[k] n)),
          ((q : ℝ) / ((q : ℝ) - 1))) *
        (∏ q ∈ P_lo.filter (fun q : ℕ ↦ ¬ (q ∣ Nat.totient^[k] n)), (1 - 1 / (q : ℝ))) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun q hq ↦ ?_
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (mem_filter.mp (mem_filter.mp hq).1).2.two_le
      field_simp [(by linarith : (q : ℝ) ≠ 0), (by linarith : (q : ℝ) - 1 ≠ 0)]
    rw [h1, mul_one]
  have hstep3 : Real.exp (-2 * η) ≤
      ∏ q ∈ P_lo.filter (fun q : ℕ ↦ ¬ (q ∣ Nat.totient^[k] n)), (1 - 1 / (q : ℝ)) := by
    calc Real.exp (-2 * η)
        ≤ Real.exp (-2 * ∑ q ∈ P_lo.filter (fun q : ℕ ↦ ¬ (q ∣ Nat.totient^[k] n)),
            (1 / (q : ℝ))) := Real.exp_le_exp.mpr (by rw [hP_lo_eq]; linarith)
      _ = ∏ q ∈ P_lo.filter (fun q : ℕ ↦ ¬ (q ∣ Nat.totient^[k] n)),
            Real.exp (-(2 * (1 / (q : ℝ)))) := by
          rw [show -2 * ∑ q ∈ P_lo.filter (fun q : ℕ ↦ ¬ (q ∣ Nat.totient^[k] n)),
              (1 / (q : ℝ)) =
            ∑ q ∈ P_lo.filter (fun q : ℕ ↦ ¬ (q ∣ Nat.totient^[k] n)),
              -(2 * (1 / (q : ℝ))) by
            rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring, Real.exp_sum]
      _ ≤ ∏ q ∈ P_lo.filter (fun q : ℕ ↦ ¬ (q ∣ Nat.totient^[k] n)), (1 - 1 / (q : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun q hq ↦ by
            have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
              exact_mod_cast (mem_filter.mp (mem_filter.mp hq).1).2.two_le
            have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
            rw [Real.exp_neg]
            have he1 : 1 + 2 * (1 / (q : ℝ)) ≤ Real.exp (2 * (1 / (q : ℝ))) := by
              linarith [Real.add_one_le_exp (2 * (1 / (q : ℝ)))]
            have h1q : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hq2
            have h1q_nn : (0 : ℝ) ≤ 1 / (q : ℝ) := one_div_nonneg.mpr hq_pos.le
            have hprod_ge1 : (1 - 1 / (q : ℝ)) * (1 + 2 * (1 / (q : ℝ))) ≥ 1 := by nlinarith
            have h1 : (Real.exp (2 * (1 / (q : ℝ))))⁻¹ ≤ (1 + 2 * (1 / (q : ℝ)))⁻¹ :=
              inv_anti₀ (by linarith) he1
            have h2 : (1 + 2 * (1 / (q : ℝ)))⁻¹ ≤ 1 - 1 / (q : ℝ) := by
              rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
            exact h1.trans h2
  rw [mul_comm]
  exact (mul_le_mul hprod_lo_ge hstep3 (Real.exp_pos _).le
    (Finset.prod_nonneg fun q hq ↦ by linarith [hfac_ge1 q (mem_filter.mp hq).2])).trans
    (hstep2.le.trans hstep1)

private lemma egps_abs_sub_le_of_bounds {k ε ε' δ η S v : ℝ}
    (hk1 : 1 ≤ k) (hε'_pos : 0 < ε') (hε'_le : ε' ≤ ε) (hε'_le1 : ε' ≤ 1)
    (hδ_eq : δ = ε' / 4) (hη_eq : η = δ / (4 * k)) (hS_pos : 0 < S)
    (hupper : v ≤ Real.exp (2 * η) * ((k + 3 / 2 * δ) * S))
    (hlower : Real.exp (-2 * η) * ((k - 3 / 2 * δ) * S) ≤ v) :
    |v - k * S| ≤ ε * (k * S) := by
  have hk_pos : 0 < k := by linarith
  have hδ0 : 0 < δ := by linarith
  have hδ_le : δ ≤ 1 / 4 := by linarith
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have h4ηk : 4 * η * k = δ := by rw [hη_eq]; field_simp [hk_pos.ne']
  have h4η_le : 4 * η ≤ 1 / 2 := by nlinarith
  have hexp_up : Real.exp (2 * η) ≤ 1 + 4 * η := by
    have h1 : 1 - 2 * η ≤ Real.exp (-(2 * η)) := by linarith [Real.add_one_le_exp (-(2 * η))]
    have h2 : (Real.exp (-(2 * η)))⁻¹ ≤ (1 - 2 * η)⁻¹ := inv_anti₀ (by linarith) h1
    rw [Real.exp_neg, inv_inv] at h2
    have h3 : (1 - 2 * η)⁻¹ ≤ 1 + 4 * η := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; nlinarith
    exact h2.trans h3
  have hexp_lo : 1 - 2 * η ≤ Real.exp (-2 * η) := by linarith [Real.add_one_le_exp (-2 * η)]
  have hcoeff_hi : Real.exp (2 * η) * (k + 3 / 2 * δ) ≤ (1 + ε) * k := by
    have h1 : (1 + 4 * η) * (k + 3 / 2 * δ) ≤ (1 + ε') * k := by nlinarith
    have h2 : (1 + ε') * k ≤ (1 + ε) * k := mul_le_mul_of_nonneg_right (by linarith) hk_pos.le
    exact (mul_le_mul_of_nonneg_right hexp_up (by linarith)).trans (h1.trans h2)
  have hcoeff_lo : (1 - ε) * k ≤ Real.exp (-2 * η) * (k - 3 / 2 * δ) := by
    have h1 : (1 - ε') * k ≤ (1 - 2 * η) * (k - 3 / 2 * δ) := by nlinarith
    have h2 : (1 - ε) * k ≤ (1 - ε') * k := mul_le_mul_of_nonneg_right (by linarith) hk_pos.le
    exact (h2.trans h1).trans (mul_le_mul_of_nonneg_right hexp_lo (by linarith))
  have hupper' : v ≤ (1 + ε) * (k * S) :=
    hupper.trans (by
      have := mul_le_mul_of_nonneg_right hcoeff_hi hS_pos.le; linarith)
  have hlower' : (1 - ε) * (k * S) ≤ v :=
    le_trans (by have := mul_le_mul_of_nonneg_right hcoeff_lo hS_pos.le; linarith) hlower
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end EGPSProof

namespace PaperLib.Nat

/-- **Erdős–Granville–Pomerance–Spiro iterated totient quotient normal order**: for every integer
$k \ge 1$, the successive totient iterate quotient $\varphi^{[k]}(n) / \varphi^{[k + 1]}(n)$ has
Hardy–Ramanujan normal order $k e^\gamma \log \log \log n$, where $\gamma$ is the Euler–Mascheroni
constant `Real.eulerMascheroniConstant`.

Reference: Paul Erdős, Andrew Granville, Carl Pomerance, and Claudia Spiro (1990), *On the normal
behavior of the iterates of some arithmetic functions*, in Analytic Number Theory (Allerton Park,
IL, 1989), Progress in Mathematics, vol. 85, Birkhäuser Boston, pp. 165–204, Theorem 1,
`doi:10.1007/978-1-4612-3464-7_13` (`MR1084181`). -/
theorem hasNormalOrder_iterate_totient_div {k : ℕ} (hk : 1 ≤ k) :
    _root_.Nat.HasNormalOrder
      (fun n : ℕ ↦ ((_root_.Nat.totient^[k] n : ℕ) : ℝ) /
        ((_root_.Nat.totient^[k + 1] n : ℕ) : ℝ))
      (fun n : ℕ ↦ (k : ℝ) * Real.exp Real.eulerMascheroniConstant *
        Real.log (Real.log (Real.log (n : ℝ)))) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hC_pos : 0 < (k : ℝ) * Real.exp Real.eulerMascheroniConstant :=
    mul_pos hk_pos (Real.exp_pos _)
  refine egps_hasNormalOrder_const_mul_log_log_log_of_tendsto hC_pos fun ε hε ↦ ?_
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le1 : ε' ≤ 1 := min_le_right _ _
  let δ : ℝ := ε' / 4
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  let η : ℝ := δ / (4 * (k : ℝ))
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have h4η_le : 4 * η ≤ 1 / 2 := by
    have h4η_eq : 4 * η = δ / (k : ℝ) := by dsimp [η]; ring
    rw [h4η_eq, div_le_iff₀ hk_pos]; dsimp [δ]; nlinarith
  obtain ⟨c_lo, hc_lo, C₁, hC₁, N₀, hlow_bd⟩ :=
    PaperLib.Nat.exists_card_not_prime_dvd_totient_iterate_le hk hδ0 hδ1
  let y_hi (N : ℕ) : ℝ := (Real.log (Real.log (N : ℝ))) ^ ((k : ℝ) + δ)
  let y_lo (N : ℕ) : ℝ := (Real.log (Real.log (N : ℝ))) ^ ((k : ℝ) - δ)
  have hy_hi_top : Tendsto y_hi atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < (k : ℝ) + δ)).comp tendsto_log_log_nat_atTop
  have hy_lo_top : Tendsto y_lo atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr (lt_of_lt_of_le hδ1 hk1))).comp tendsto_log_log_nat_atTop
  let g_hi (N : ℕ) : ℝ := (220 * Real.log (Real.log (N : ℝ))) ^ k *
    (4 * Real.log 4 / (y_hi N * Real.log (y_hi N))) / η
  have hg_hi_zero : Tendsto g_hi atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun N : ℕ ↦ (Real.log (Real.log (N : ℝ))) ^ (-δ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hδ0).comp tendsto_log_log_nat_atTop
    have hconst := hpow0.const_mul (220 ^ k * (4 * Real.log 4) / η)
    rw [mul_zero] at hconst
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconst ?_ ?_
    · filter_upwards [tendsto_log_log_nat_atTop.eventually_gt_atTop 1,
        hy_hi_top.eventually_gt_atTop 1] with N hll hy
      dsimp [g_hi]; have := Real.log_pos hy; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
      positivity
    · filter_upwards [tendsto_log_log_nat_atTop.eventually_gt_atTop 1,
        hy_hi_top.eventually_gt_atTop (Real.exp 1)] with N hll hy
      dsimp [g_hi, y_hi]
      have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
      have hlogy : 1 ≤ Real.log ((Real.log (Real.log (N : ℝ))) ^ ((k : ℝ) + δ)) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hy.le
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have h1 : 4 * Real.log 4 / ((Real.log (Real.log (N : ℝ))) ^ ((k : ℝ) + δ) *
          Real.log ((Real.log (Real.log (N : ℝ))) ^ ((k : ℝ) + δ))) ≤
          4 * Real.log 4 / (Real.log (Real.log (N : ℝ))) ^ ((k : ℝ) + δ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (le_mul_of_one_le_right (by positivity) hlogy)
      calc (220 * Real.log (Real.log (N : ℝ))) ^ k * (4 * Real.log 4 /
            ((Real.log (Real.log (N : ℝ))) ^ ((k : ℝ) + δ) *
              Real.log ((Real.log (Real.log (N : ℝ))) ^ ((k : ℝ) + δ)))) / η
          ≤ (220 * Real.log (Real.log (N : ℝ))) ^ k *
              (4 * Real.log 4 / (Real.log (Real.log (N : ℝ))) ^ ((k : ℝ) + δ)) / η :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hη_pos.le
        _ = 220 ^ k * (4 * Real.log 4) / η * (Real.log (Real.log (N : ℝ))) ^ (-δ) := by
            rw [mul_pow, ← Real.rpow_natCast (Real.log (Real.log (N : ℝ))) k,
              Real.rpow_add hll_pos, Real.rpow_neg hll_pos.le]
            field_simp [(Real.rpow_pos_of_pos hll_pos (k : ℝ)).ne',
              (Real.rpow_pos_of_pos hll_pos δ).ne', hη_pos.ne']
  let g_lo (N : ℕ) : ℝ :=
    ((1 / Real.sqrt (N : ℝ) + C₁ * Real.exp (-c_lo * (Real.log (Real.log (N : ℝ))) ^ δ)) *
      y_lo N) / η
  have hg_lo_zero : Tendsto g_lo atTop (𝓝 0) := by
    have hsqrt_ll : Tendsto (fun N : ℕ ↦ (1 / Real.sqrt (N : ℝ)) * y_lo N) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ k / (N : ℝ) ^ (1 / 2 : ℝ))
          atTop (𝓝 0) := by
        have ho := ((isLittleO_log_rpow_atTop
          (show (0 : ℝ) < 1 / (2 * (k : ℝ)) by positivity)).tendsto_div_nhds_zero.pow k).comp
          tendsto_natCast_atTop_atTop
        rw [zero_pow (by omega)] at ho
        refine ho.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN_nn : (0 : ℝ) ≤ (N : ℝ) := by positivity
        dsimp only [Function.comp_apply]
        rw [div_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_nn]
        congr 2; field_simp [hk_pos.ne']
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
      · filter_upwards [tendsto_log_log_nat_atTop.eventually_gt_atTop 1] with N hll
        have : 0 ≤ y_lo N := Real.rpow_nonneg (by linarith) _
        positivity
      · filter_upwards [eventually_ge_atTop 16,
          tendsto_log_log_nat_atTop.eventually_gt_atTop 1] with N hN hll
        have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
        have hlogN_pos : 0 < Real.log (N : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < N))
        have hll_le : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) :=
          (Real.log_le_sub_one_of_pos hlogN_pos).trans (by linarith)
        have hy_le : y_lo N ≤ (Real.log (N : ℝ)) ^ k := by
          calc y_lo N = (Real.log (Real.log (N : ℝ))) ^ ((k : ℝ) - δ) := rfl
            _ ≤ (Real.log (Real.log (N : ℝ))) ^ (k : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            _ ≤ (Real.log (N : ℝ)) ^ (k : ℝ) :=
                Real.rpow_le_rpow (by linarith) hll_le (by positivity)
            _ = (Real.log (N : ℝ)) ^ k := Real.rpow_natCast _ k
        rw [Real.sqrt_eq_rpow, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right hy_le (by positivity)
    have hexp_ll : Tendsto (fun N : ℕ ↦ C₁ *
        Real.exp (-c_lo * (Real.log (Real.log (N : ℝ))) ^ δ) * y_lo N) atTop (𝓝 0) := by
      let m : ℕ := ⌈((k : ℝ) - δ) / δ⌉₊
      have ht_top : Tendsto (fun N : ℕ ↦ c_lo * (Real.log (Real.log (N : ℝ))) ^ δ) atTop atTop :=
        Tendsto.const_mul_atTop hc_lo
          ((tendsto_rpow_atTop hδ0).comp tendsto_log_log_nat_atTop)
      have hdom : Tendsto (fun N : ℕ ↦ C₁ * c_lo⁻¹ ^ m *
          ((c_lo * (Real.log (Real.log (N : ℝ))) ^ δ) ^ m *
            Real.exp (-(c_lo * (Real.log (Real.log (N : ℝ))) ^ δ)))) atTop (𝓝 0) := by
        simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp ht_top).const_mul
          (C₁ * c_lo⁻¹ ^ m)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
      · filter_upwards [tendsto_log_log_nat_atTop.eventually_gt_atTop 1] with N hll
        have : 0 ≤ y_lo N := Real.rpow_nonneg (by linarith) _
        positivity
      · filter_upwards [tendsto_log_log_nat_atTop.eventually_gt_atTop 1] with N hll
        have hm_ge : (k : ℝ) - δ ≤ (m : ℝ) * δ :=
          (div_le_iff₀ hδ0).mp (Nat.le_ceil _)
        have hy_le : y_lo N ≤ c_lo⁻¹ ^ m * (c_lo * (Real.log (Real.log (N : ℝ))) ^ δ) ^ m := by
          have h1 : y_lo N ≤ (Real.log (Real.log (N : ℝ))) ^ ((m : ℝ) * δ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hm_ge
          have h2 : (Real.log (Real.log (N : ℝ))) ^ ((m : ℝ) * δ) =
              ((Real.log (Real.log (N : ℝ))) ^ δ) ^ m := by
            rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_natCast]
          rw [h2] at h1
          rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc_lo.ne', one_pow, one_mul]
          exact h1
        have hstep := mul_le_mul_of_nonneg_left hy_le
          (show 0 ≤ C₁ * Real.exp (-c_lo * (Real.log (Real.log (N : ℝ))) ^ δ) by positivity)
        refine hstep.trans_eq ?_
        rw [neg_mul]; ring
    have hsum0 := (hsqrt_ll.add hexp_ll).div_const η
    rw [zero_add, zero_div] at hsum0
    exact hsum0.congr fun N ↦ by dsimp [g_lo]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hg_hi_zero.add hg_lo_zero)
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  have hmert_hi := (EulerProduct.tendsto_prod_prime_div_sub_one_div_log.comp hy_hi_top).eventually
    (Iio_mem_nhds (show Real.exp Real.eulerMascheroniConstant <
      Real.exp Real.eulerMascheroniConstant * ((k + 3 / 2 * δ) / (k + δ)) by
      refine lt_mul_of_one_lt_right (Real.exp_pos _) ?_
      rw [one_lt_div (by positivity)]; linarith))
  have hmert_lo := (EulerProduct.tendsto_prod_prime_div_sub_one_div_log.comp hy_lo_top).eventually
    (Ioi_mem_nhds (show Real.exp Real.eulerMascheroniConstant * ((k - 3 / 2 * δ) / (k - δ)) <
      Real.exp Real.eulerMascheroniConstant by
      refine mul_lt_of_lt_one_right (Real.exp_pos _) ?_
      rw [div_lt_one (by linarith)]; linarith))
  filter_upwards [eventually_ge_atTop N₀, eventually_gt_atTop ⌈Real.exp (Real.exp (Real.exp 1))⌉₊,
    hy_hi_top.eventually_gt_atTop (Real.exp 1),
    hy_lo_top.eventually_gt_atTop (Real.exp (Real.exp 1)),
    hmert_hi, hmert_lo] with N hNN0 hN_eee hyhi_e hylo_ee hmh hml
  have hN_eee_r : Real.exp (Real.exp (Real.exp 1)) < (N : ℝ) :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast hN_eee)
  have hNee : Real.exp (Real.exp 1) ≤ (N : ℝ) :=
    ((Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (Real.one_lt_exp_iff.mpr one_pos).le)).trans
      hN_eee_r.le)
  have hN_pos : (0 : ℝ) < (N : ℝ) := (Real.exp_pos _).trans_le hNee
  have hl2_gt1 : 1 < Real.log (Real.log (N : ℝ)) := (log_scales_pos_of_exp_exp_lt
    (lt_of_le_of_lt (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (Real.one_lt_exp_iff.mpr one_pos).le))
      hN_eee_r)).1
  have hl3_pos : 0 < Real.log (Real.log (Real.log (N : ℝ))) := Real.log_pos hl2_gt1
  have hlogy_hi : Real.log (y_hi N) = ((k : ℝ) + δ) * Real.log (Real.log (Real.log (N : ℝ))) := by
    dsimp [y_hi]; rw [Real.log_rpow (by linarith)]
  have hlogy_lo : Real.log (y_lo N) = ((k : ℝ) - δ) * Real.log (Real.log (Real.log (N : ℝ))) := by
    dsimp [y_lo]; rw [Real.log_rpow (by linarith)]
  have hprod_hi_le : (∏ q ∈ (Icc 1 ⌊y_hi N⌋₊).filter Nat.Prime, ((q : ℝ) / ((q : ℝ) - 1))) ≤
      ((k : ℝ) + 3 / 2 * δ) * Real.exp Real.eulerMascheroniConstant *
        Real.log (Real.log (Real.log (N : ℝ))) := by
    have hlogp : 0 < Real.log (y_hi N) :=
      Real.log_pos ((Real.one_lt_exp_iff.mpr one_pos).trans hyhi_e)
    have h1 := ((div_lt_iff₀ hlogp).mp hmh).le
    rw [hlogy_hi] at h1
    refine h1.trans_eq ?_
    field_simp [(by positivity : (k : ℝ) + δ ≠ 0)]
  have hprod_lo_ge : ((k : ℝ) - 3 / 2 * δ) * Real.exp Real.eulerMascheroniConstant *
        Real.log (Real.log (Real.log (N : ℝ))) ≤
      ∏ q ∈ (Icc 1 ⌊y_lo N⌋₊).filter Nat.Prime, ((q : ℝ) / ((q : ℝ) - 1)) := by
    have hlogp : 0 < Real.log (y_lo N) :=
      Real.log_pos ((Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans hylo_ee)
    have h1 := ((lt_div_iff₀ hlogp).mp hml).le
    rw [hlogy_lo] at h1
    refine (le_of_eq ?_).trans h1
    field_simp [(by linarith : (k : ℝ) - δ ≠ 0)]
  let B_hi : Finset ℕ := (Icc 1 N).filter (fun n : ℕ ↦
    η < ∑ q ∈ (Nat.totient^[k] n).primeFactors.filter (fun q : ℕ ↦ y_hi N < (q : ℝ)),
      (1 / (q : ℝ)))
  let B_lo : Finset ℕ := (Icc 1 N).filter (fun n : ℕ ↦
    η < ∑ q ∈ (Nat.primesLE ⌊y_lo N⌋₊).filter (fun q : ℕ ↦ ¬ (q ∣ Nat.totient^[k] n)),
      (1 / (q : ℝ)))
  have hbad_sub : (Icc 1 N).filter (fun n : ℕ ↦
        ε * ((k : ℝ) * Real.exp Real.eulerMascheroniConstant *
          Real.log (Real.log (Real.log (N : ℝ)))) <
          |((Nat.totient^[k] n : ℕ) : ℝ) / ((Nat.totient^[k + 1] n : ℕ) : ℝ) -
            (k : ℝ) * Real.exp Real.eulerMascheroniConstant *
              Real.log (Real.log (Real.log (N : ℝ)))|) ⊆ B_hi ∪ B_lo := by
    intro n hn; rcases mem_filter.mp hn with ⟨hnI, hbad⟩
    by_contra hnot; rw [mem_union, not_or, mem_filter, mem_filter] at hnot
    have hhi_ok : (∑ q ∈ (Nat.totient^[k] n).primeFactors.filter (fun q : ℕ ↦ y_hi N < (q : ℝ)),
        (1 / (q : ℝ))) ≤ η := not_lt.mp fun h ↦ hnot.1 ⟨hnI, h⟩
    have hlo_ok : (∑ q ∈ (Nat.primesLE ⌊y_lo N⌋₊).filter (fun q : ℕ ↦ ¬ (q ∣ Nat.totient^[k] n)),
        (1 / (q : ℝ))) ≤ η := not_lt.mp fun h ↦ hnot.2 ⟨hnI, h⟩
    have hn1 : 1 ≤ n := (mem_Icc.mp hnI).1
    have hupper := egps_prod_upper_le (k := k) hn1 hhi_ok hprod_hi_le
    have hlower := egps_prod_lower_ge (k := k) hn1 hlo_ok hprod_lo_ge
    have hscale_pos : 0 < Real.exp Real.eulerMascheroniConstant *
        Real.log (Real.log (Real.log (N : ℝ))) := mul_pos (Real.exp_pos _) hl3_pos
    have hbound := egps_abs_sub_le_of_bounds hk1 hε'_pos (min_le_left ε 1) hε'_le1 rfl rfl
      hscale_pos (by simpa only [mul_assoc] using hupper) (by simpa only [mul_assoc] using hlower)
    have hbad' : ε * ((k : ℝ) * (Real.exp Real.eulerMascheroniConstant *
          Real.log (Real.log (Real.log (N : ℝ))))) <
        |((Nat.totient^[k] n : ℕ) : ℝ) / ((Nat.totient^[k + 1] n : ℕ) : ℝ) -
          (k : ℝ) * (Real.exp Real.eulerMascheroniConstant *
            Real.log (Real.log (Real.log (N : ℝ))))| := by
      simpa only [mul_assoc] using hbad
    linarith
  have hBhi_le : (B_hi.card : ℝ) ≤ (N : ℝ) * g_hi N := by
    have hsum := PaperLib.Nat.sum_inv_prime_gt_dvd_totient_iterate_le (k := k) hNee hyhi_e
    exact (Finset.card_filter_lt_le_of_sum_le (fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity)
      hη_pos hsum).trans_eq (by dsimp [g_hi]; ring)
  have hBlo_le : (B_lo.card : ℝ) ≤ (N : ℝ) * g_lo N := by
    have hsum_lo : (∑ n ∈ Icc 1 N, ∑ q ∈ (Nat.primesLE ⌊y_lo N⌋₊).filter
          (fun q ↦ ¬ (q ∣ Nat.totient^[k] n)), (1 / (q : ℝ))) ≤
        (N : ℝ) * (1 / Real.sqrt (N : ℝ) +
            C₁ * Real.exp (-c_lo * (Real.log (Real.log (N : ℝ))) ^ δ)) *
          y_lo N := by
      have hswap : (∑ n ∈ Icc 1 N, ∑ q ∈ (Nat.primesLE ⌊y_lo N⌋₊).filter
            (fun q ↦ ¬ (q ∣ Nat.totient^[k] n)), (1 / (q : ℝ))) =
          ∑ q ∈ Nat.primesLE ⌊y_lo N⌋₊, (1 / (q : ℝ)) *
            (((Icc 1 N).filter (fun n ↦ ¬ (q ∣ Nat.totient^[k] n))).card : ℝ) := by
        simp_rw [sum_filter]; rw [sum_comm]
        refine sum_congr rfl fun q _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      rw [hswap]
      have hq_sum : (∑ q ∈ Nat.primesLE ⌊y_lo N⌋₊, (1 / (q : ℝ))) ≤ y_lo N := by
        have h1 : (∑ q ∈ Nat.primesLE ⌊y_lo N⌋₊, (1 / (q : ℝ))) ≤
            ∑ _q ∈ Nat.primesLE ⌊y_lo N⌋₊, (1 : ℝ) :=
          sum_le_sum fun q hq ↦ by
            have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hq).2.one_le
            exact div_le_one_of_le₀ hq1 (by positivity)
        have hsub : Nat.primesLE ⌊y_lo N⌋₊ ⊆ Icc 1 ⌊y_lo N⌋₊ := fun q hq ↦
          mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hq).2.one_le, (Nat.mem_primesLE.mp hq).1⟩
        have hcard : ((Nat.primesLE ⌊y_lo N⌋₊).card : ℝ) ≤ y_lo N := by
          have hc : (Nat.primesLE ⌊y_lo N⌋₊).card ≤ ⌊y_lo N⌋₊ := by
            simpa [Nat.card_Icc] using card_le_card hsub
          exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
        simpa [sum_const, nsmul_eq_mul] using
          h1.trans (by simpa [sum_const, nsmul_eq_mul] using hcard)
      calc _ ≤ ∑ q ∈ Nat.primesLE ⌊y_lo N⌋₊, (1 / (q : ℝ)) *
            ((N : ℝ) * (1 / Real.sqrt (N : ℝ) +
              C₁ * Real.exp (-c_lo * (Real.log (Real.log (N : ℝ))) ^ δ))) :=
          sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left
            ((div_le_iff₀ hN_pos).mp (hlow_bd N hNN0 q (Nat.mem_primesLE.mp hq).2
              ((Nat.cast_le.mpr (Nat.mem_primesLE.mp hq).1).trans (Nat.floor_le (by positivity))))
              |>.trans_eq (mul_comm _ _)) (by positivity)
        _ = (N : ℝ) * (1 / Real.sqrt (N : ℝ) +
              C₁ * Real.exp (-c_lo * (Real.log (Real.log (N : ℝ))) ^ δ)) *
            ∑ q ∈ Nat.primesLE ⌊y_lo N⌋₊, (1 / (q : ℝ)) := by
            rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hq_sum (by positivity)
    exact (Finset.card_filter_lt_le_of_sum_le (fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity)
      hη_pos hsum_lo).trans_eq (by dsimp [g_lo]; ring)
  have hcard_tot : (((Icc 1 N).filter _).card : ℝ) ≤ (N : ℝ) * g_hi N + (N : ℝ) * g_lo N :=
    (by exact_mod_cast (card_le_card hbad_sub).trans (card_union_le _ _) :
      (((Icc 1 N).filter _).card : ℝ) ≤ (B_hi.card : ℝ) + (B_lo.card : ℝ)).trans
      (_root_.add_le_add hBhi_le hBlo_le)
  exact (div_le_div_of_nonneg_right hcard_tot hN_pos.le).trans_eq
    (by rw [add_div, mul_div_cancel_left₀ _ hN_pos.ne', mul_div_cancel_left₀ _ hN_pos.ne'])

/-- Specialization of Erdős–Granville–Pomerance–Spiro at $k = 1$: the quotient
$\varphi(n) / \varphi(\varphi(n))$ has Hardy–Ramanujan normal order $e^\gamma \log \log \log n$. -/
theorem hasNormalOrder_totient_div_totient_totient :
    _root_.Nat.HasNormalOrder
      (fun n : ℕ ↦ (n.totient : ℝ) / (n.totient.totient : ℝ))
      (fun n : ℕ ↦ Real.exp Real.eulerMascheroniConstant *
        Real.log (Real.log (Real.log (n : ℝ)))) := by
  simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply, _root_.Nat.cast_one,
    one_mul] using hasNormalOrder_iterate_totient_div le_rfl

/-- Explicit asymptotic-density-$1$ form of Erdős–Granville–Pomerance–Spiro: for every $k \ge 1$
and every $\varepsilon > 0$, the set of $n > e^e$ satisfying
$|\varphi^{[k]}(n) / \varphi^{[k + 1]}(n) - k e^\gamma \log \log \log n| \le
\varepsilon k e^\gamma \log \log \log n$ has asymptotic natural density $1$. -/
theorem hasAsymptoticDensity_iterate_totient_div {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    HasAsymptoticDensity
      {n : ℕ | Real.exp (Real.exp 1) < (n : ℝ) ∧
        |((_root_.Nat.totient^[k] n : ℕ) : ℝ) / ((_root_.Nat.totient^[k + 1] n : ℕ) : ℝ) -
          (k : ℝ) * Real.exp Real.eulerMascheroniConstant *
            Real.log (Real.log (Real.log (n : ℝ)))| ≤
          ε * ((k : ℝ) * Real.exp Real.eulerMascheroniConstant *
            Real.log (Real.log (Real.log (n : ℝ))))} 1 := by
  rw [← _root_.Nat.eventually_densityOneFilter_iff_density_one]
  have hd := _root_.Nat.eventually_densityOneFilter_iff_density_one.mpr
    ((_root_.Nat.hasNormalOrder_iff.mp (hasNormalOrder_iterate_totient_div hk)) ε hε)
  filter_upwards [eventually_exp_exp_lt_densityOneFilter, hd] with n hn_ee hbd
  refine ⟨hn_ee, ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hrhs_pos : 0 < (k : ℝ) * Real.exp Real.eulerMascheroniConstant *
      Real.log (Real.log (Real.log (n : ℝ))) :=
    mul_pos (mul_pos hk_pos (Real.exp_pos _)) (log_scales_pos_of_exp_exp_lt hn_ee).2
  rwa [abs_of_pos hrhs_pos] at hbd

end PaperLib.Nat

/-! ### Part 4: Pillar B — Erdős–Pomerance–Schmutz (1991) -/

namespace PaperLib.ArithmeticFunction

open _root_.ArithmeticFunction

/-- **Erdős–Pomerance–Schmutz two-term normal asymptotic for Carmichael's $\lambda$-function**:
for every $\varepsilon > 0$, the set of integers $n > e^e$ satisfying
$\bigl|\log(n / \lambda(n)) - (\log \log n)(\log \log \log n + A)\bigr| \le
(\log \log n)(\log \log \log n)^{-1 + \varepsilon}$, where $A$ is
`PaperLib.ArithmeticFunction.erdosPomeranceSchmutzConstant`, has asymptotic natural density $1$.
(Here the $O((\log \log \log n)^{-1 + \varepsilon})$ error term in Erdős–Pomerance–Schmutz is
absorbed into constant $1$ by replacing $\varepsilon$ with $\varepsilon / 2$ for sufficiently large
$n$.)

Reference: Paul Erdős, Carl Pomerance, and Eric Schmutz (1991), *Carmichael's lambda function*,
Acta Arith. **58** (1991), no. 4, 363–385, `doi:10.4064/aa-58-4-363-385` (`MR1121092`). -/
theorem hasAsymptoticDensity_abs_log_div_carmichael_sub {ε : ℝ} (hε : 0 < ε) :
    HasAsymptoticDensity
      {n : ℕ | Real.exp (Real.exp 1) < (n : ℝ) ∧
        |Real.log ((n : ℝ) / (carmichael n : ℝ)) -
          Real.log (Real.log (n : ℝ)) *
            (Real.log (Real.log (Real.log (n : ℝ))) + erdosPomeranceSchmutzConstant)| ≤
          Real.log (Real.log (n : ℝ)) *
            (Real.log (Real.log (Real.log (n : ℝ)))) ^ (-1 + ε)} 1 :=
  hasAsymptoticDensity_abs_log_div_carmichael_sub_eps hε

/-- Unrestricted-set form of Erdős–Pomerance–Schmutz over $\mathbb{N}$. -/
theorem hasAsymptoticDensity_abs_log_div_carmichael_sub' {ε : ℝ} (hε : 0 < ε) :
    HasAsymptoticDensity {n : ℕ |
      |Real.log ((n : ℝ) / (carmichael n : ℝ)) - Real.log (Real.log (n : ℝ)) *
        (Real.log (Real.log (Real.log (n : ℝ))) + erdosPomeranceSchmutzConstant)| ≤
      Real.log (Real.log (n : ℝ)) * (Real.log (Real.log (Real.log (n : ℝ)))) ^ (-1 + ε)} 1 :=
  hasAsymptoticDensity_one_of_superset (fun _ hn ↦ by rw [Set.mem_ofPred_eq] at hn ⊢; exact hn.2)
    (hasAsymptoticDensity_abs_log_div_carmichael_sub hε)

/-- Big-$O$ constant form of Erdős–Pomerance–Schmutz on $\{n : e^e < n\}$. -/
theorem exists_const_hasAsymptoticDensity_abs_log_div_carmichael_sub {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ HasAsymptoticDensity {n : ℕ | Real.exp (Real.exp 1) < (n : ℝ) ∧
      |Real.log ((n : ℝ) / (carmichael n : ℝ)) - Real.log (Real.log (n : ℝ)) *
        (Real.log (Real.log (Real.log (n : ℝ))) + erdosPomeranceSchmutzConstant)| ≤
      C * (Real.log (Real.log (n : ℝ)) *
        (Real.log (Real.log (Real.log (n : ℝ)))) ^ (-1 + ε))} 1 :=
  ⟨1, zero_lt_one, by simpa only [one_mul] using hasAsymptoticDensity_abs_log_div_carmichael_sub hε⟩

/-- Unrestricted big-$O$ constant form of Erdős–Pomerance–Schmutz over $\mathbb{N}$. -/
theorem exists_const_hasAsymptoticDensity_abs_log_div_carmichael_sub' {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ HasAsymptoticDensity {n : ℕ |
      |Real.log ((n : ℝ) / (carmichael n : ℝ)) - Real.log (Real.log (n : ℝ)) *
        (Real.log (Real.log (Real.log (n : ℝ))) + erdosPomeranceSchmutzConstant)| ≤
      C * (Real.log (Real.log (n : ℝ)) *
        (Real.log (Real.log (Real.log (n : ℝ)))) ^ (-1 + ε))} 1 :=
  ⟨1, zero_lt_one,
    by simpa only [one_mul] using hasAsymptoticDensity_abs_log_div_carmichael_sub' hε⟩

/-- Eventual form of Erdős–Pomerance–Schmutz along `Nat.densityOneFilter`. -/
theorem eventually_densityOneFilter_abs_log_div_carmichael_sub {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Nat.densityOneFilter, Real.exp (Real.exp 1) < (n : ℝ) ∧
      |Real.log ((n : ℝ) / (carmichael n : ℝ)) - Real.log (Real.log (n : ℝ)) *
        (Real.log (Real.log (Real.log (n : ℝ))) + erdosPomeranceSchmutzConstant)| ≤
      Real.log (Real.log (n : ℝ)) * (Real.log (Real.log (Real.log (n : ℝ)))) ^ (-1 + ε) :=
  Nat.eventually_densityOneFilter_iff_density_one.mpr
    (hasAsymptoticDensity_abs_log_div_carmichael_sub hε)

/-- Continuous-parameter "for almost all $n \le x$" exceptional-count form of
Erdős–Pomerance–Schmutz (including the domain guard $e^e < n$) as $x \to \infty$. -/
theorem tendsto_card_Icc_abs_log_div_carmichael_sub_gt_div_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ ↦ (((Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n : ℕ ↦
      ¬ (Real.exp (Real.exp 1) < (n : ℝ) ∧
        |Real.log ((n : ℝ) / (carmichael n : ℝ)) - Real.log (Real.log (n : ℝ)) *
          (Real.log (Real.log (Real.log (n : ℝ))) + erdosPomeranceSchmutzConstant)| ≤
        Real.log (Real.log (n : ℝ)) *
          (Real.log (Real.log (Real.log (n : ℝ)))) ^ (-1 + ε)))).card : ℝ) / x) atTop (𝓝 0) :=
  tendsto_card_filter_Icc_floor_div_zero_of_eventually
    (eventually_densityOneFilter_abs_log_div_carmichael_sub hε)

/-- Continuous-parameter "for almost all $n \le x$" exceptional-count form of
Erdős–Pomerance–Schmutz without the explicit $e^e < n$ guard inside the filter. -/
theorem tendsto_card_Icc_abs_log_div_carmichael_sub_gt_div_zero' {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ ↦ (((Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n : ℕ ↦
      Real.log (Real.log (n : ℝ)) * (Real.log (Real.log (Real.log (n : ℝ)))) ^ (-1 + ε) <
        |Real.log ((n : ℝ) / (carmichael n : ℝ)) - Real.log (Real.log (n : ℝ)) *
          (Real.log (Real.log (Real.log (n : ℝ))) + erdosPomeranceSchmutzConstant)|)).card :
      ℝ) / x) atTop (𝓝 0) := by
  have hev := Nat.eventually_densityOneFilter_iff_density_one.mpr
    (hasAsymptoticDensity_abs_log_div_carmichael_sub' hε)
  refine (tendsto_card_filter_Icc_floor_div_zero_of_eventually hev).congr fun x ↦ ?_
  have hflt : (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n : ℕ ↦
      ¬ (|Real.log ((n : ℝ) / (carmichael n : ℝ)) - Real.log (Real.log (n : ℝ)) *
          (Real.log (Real.log (Real.log (n : ℝ))) + erdosPomeranceSchmutzConstant)| ≤
        Real.log (Real.log (n : ℝ)) * (Real.log (Real.log (Real.log (n : ℝ)))) ^ (-1 + ε))) =
    (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n : ℕ ↦
      Real.log (Real.log (n : ℝ)) * (Real.log (Real.log (Real.log (n : ℝ)))) ^ (-1 + ε) <
        |Real.log ((n : ℝ) / (carmichael n : ℝ)) - Real.log (Real.log (n : ℝ)) *
          (Real.log (Real.log (Real.log (n : ℝ))) + erdosPomeranceSchmutzConstant)|) :=
    Finset.filter_congr fun n _ ↦ not_le
  rw [hflt]

/-- Second-order Hardy–Ramanujan normal order deduced from Erdős–Pomerance–Schmutz and $A > 0$:
$\log(n / \lambda(n)) - (\log \log n)(\log \log \log n)$ has normal order $A \log \log n$. -/
theorem hasNormalOrder_second_term_log_div_carmichael :
    Nat.HasNormalOrder
      (fun n : ℕ ↦ Real.log ((n : ℝ) / (carmichael n : ℝ)) -
        Real.log (Real.log (n : ℝ)) * Real.log (Real.log (Real.log (n : ℝ))))
      (fun n : ℕ ↦ erdosPomeranceSchmutzConstant * Real.log (Real.log (n : ℝ))) := by
  rw [Nat.hasNormalOrder_iff]; intro ε hε; rw [← Nat.eventually_densityOneFilter_iff_density_one]
  have hA_pos : 0 < erdosPomeranceSchmutzConstant := erdosPomeranceSchmutzConstant_pos
  have hrpow : Tendsto
      (fun n : ℕ ↦ (Real.log (Real.log (Real.log (n : ℝ)))) ^ (-1 + (1 / 2 : ℝ))) atTop (𝓝 0) := by
    rw [show (-1 + (1 / 2 : ℝ)) = -(1 / 2 : ℝ) by norm_num]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_log_log_log_nat_atTop
  filter_upwards [eventually_densityOneFilter_abs_log_div_carmichael_sub
    (by norm_num : (0 : ℝ) < 1 / 2),
    (hrpow.eventually (gt_mem_nhds (mul_pos hε hA_pos))).filter_mono
      Nat.densityOneFilter_le_atTop] with n hb hlt
  rcases hb with ⟨hn_ee, hbd⟩
  have hl2_pos : 0 < Real.log (Real.log (n : ℝ)) :=
    zero_lt_one.trans (log_scales_pos_of_exp_exp_lt hn_ee).1
  rw [abs_of_pos (mul_pos hA_pos hl2_pos),
    show Real.log ((n : ℝ) / (carmichael n : ℝ)) -
        Real.log (Real.log (n : ℝ)) * Real.log (Real.log (Real.log (n : ℝ))) -
        erdosPomeranceSchmutzConstant * Real.log (Real.log (n : ℝ)) =
      Real.log ((n : ℝ) / (carmichael n : ℝ)) - Real.log (Real.log (n : ℝ)) *
        (Real.log (Real.log (Real.log (n : ℝ))) + erdosPomeranceSchmutzConstant) by ring]
  exact hbd.trans (by nlinarith [mul_lt_mul_of_pos_left hlt hl2_pos])

/-- Second-order Hardy–Ramanujan normal order for $\varphi(n) / \lambda(n)$:
$\log(\varphi(n) / \lambda(n)) - (\log \log n)(\log \log \log n)$ has normal order $A \log \log n$,
where $A$ is `PaperLib.ArithmeticFunction.erdosPomeranceSchmutzConstant`. -/
theorem hasNormalOrder_second_term_log_totient_div_carmichael :
    Nat.HasNormalOrder
      (fun n : ℕ ↦ Real.log ((n.totient : ℝ) / (carmichael n : ℝ)) -
        Real.log (Real.log (n : ℝ)) * Real.log (Real.log (Real.log (n : ℝ))))
      (fun n : ℕ ↦ erdosPomeranceSchmutzConstant * Real.log (Real.log (n : ℝ))) := by
  have hl3_o : (fun n : ℕ ↦ Real.log (Real.log (Real.log (n : ℝ)))) =o[atTop]
      (fun n : ℕ ↦ erdosPomeranceSchmutzConstant * Real.log (Real.log (n : ℝ))) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_log_log_nat_atTop).const_mul_right
      erdosPomeranceSchmutzConstant_pos.ne'
  have hO : (fun n : ℕ ↦ -Real.log ((n : ℝ) / (n.totient : ℝ))) =O[atTop]
      (fun n : ℕ ↦ Real.log (Real.log (Real.log (n : ℝ)))) := by
    refine Asymptotics.IsBigO.of_bound 12 ?_
    filter_upwards [eventually_ge_atTop 8,
      tendsto_log_log_log_nat_atTop.eventually_gt_atTop 1] with n hn8 hl3
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (Nat.log_div_totient_nonneg n), abs_of_pos (zero_lt_one.trans hl3)]
    linarith [Nat.log_div_totient_le_log_log_log hn8]
  refine (hasNormalOrder_second_term_log_div_carmichael.add_isLittleO
    (Nat.IsLittleOAlmostAll.of_atTop (hO.trans_isLittleO hl3_o))).congr_eventually ?_
  filter_upwards [(eventually_gt_atTop 0).filter_mono Nat.densityOneFilter_le_atTop] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hφ0 : (n.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hn).ne'
  have hc0 : (carmichael n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (carmichael_ne_zero hn.ne')
  rw [Real.log_div hn0 hc0, Real.log_div hn0 hφ0, Real.log_div hφ0 hc0]; ring

end PaperLib.ArithmeticFunction
