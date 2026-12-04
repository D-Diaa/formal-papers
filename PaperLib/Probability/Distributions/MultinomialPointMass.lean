module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Multinomial.Basic

import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Multinomial.Marginal

/-!
# Multinomial Point-Mass Upper Bounds with Probability-Product Scaling

This module establishes a non-asymptotic upper bound on the singleton probabilities of a
multinomial distribution `multinomialMeasure n p` with arbitrary strictly positive cell
probabilities `p.weights i > 0` (`1 ≤ Fintype.card ι`, `1 ≤ n`), retaining the local-CLT
scaling `1 / √(n ^ (M - 1) * ∏ i, p.weights i)` in the denominator:

1. **Recursive point-mass constant (`ProbabilityTheory.multinomialProdConst`)**: defines
   `multinomialProdConst : ℕ → ℝ` by `C(0) = C(1) = 1` and
   `C(m + 2) = max (exp 1 / (√π) ^ (m + 2)) (8 * (√2) ^ m * C(m + 1))`, and establishes strict
   positivity `0 < multinomialProdConst M` for all `M : ℕ`.
2. **Probability-product point-mass upper bound
   (`ProbabilityTheory.multinomialMeasure_real_singleton_le_sqrt_prod`)**: proves by induction on
   `M = Fintype.card ι ≥ 1` that
   `(multinomialMeasure n p).real {k} ≤
     multinomialProdConst (Fintype.card ι) / √(n ^ (Fintype.card ι - 1) * ∏ i, p.weights i)`
   via Stirling's factorial bounds and Gibbs's inequality in the bulk regime, and via conditional
   binomial factorization and a one-sided Chernoff lower-tail bound in the tail regime, together
   with existential and `HasLaw` corollaries.
3. **Non-vacuity and sharpness witnesses**: verifies exact mass `1 / 2` and the bound on `Fin 2`
   at `n = 2`, `p = (1 / 2, 1 / 2)`, `k = ![1, 1]`, and proves that strict positivity
   `∀ i, 0 < p.weights i` is essential via the boundary simplex point `q = (1, 0)` on `Fin 2`.

## Main declarations

- `ProbabilityTheory.multinomialProdConst`,
  `ProbabilityTheory.multinomialProdConst_zero`,
  `ProbabilityTheory.multinomialProdConst_one`,
  `ProbabilityTheory.multinomialProdConst_succ_succ`,
  `ProbabilityTheory.le_multinomialProdConst_succ_succ`,
  `ProbabilityTheory.mul_multinomialProdConst_le`,
  `ProbabilityTheory.multinomialProdConst_pos`: recursive constant and positivity.
- `ProbabilityTheory.multinomialMeasure_real_singleton_le_sqrt_prod`,
  `ProbabilityTheory.exists_multinomialMeasure_real_singleton_le_sqrt_prod`,
  `ProbabilityTheory.measureReal_eq_le_sqrt_prod_of_hasLaw_multinomialMeasure`: main point-mass
  upper bound and existential / `HasLaw` corollaries.
- `ProbabilityTheory.multinomial_prod_bound_witness`,
  `ProbabilityTheory.exists_multinomial_zero_weight_sharpness_witness`: non-vacuity and
  boundary zero-weight sharpness witnesses.
-/

public section

open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Recursive Multinomial Point-Mass Constant -/

/-- Explicit positive recursive constant `C(M)` governing the multinomial point-mass upper
bound `C(M) / √(n ^ (M - 1) * ∏ i, p.weights i)` on `M` cells with arbitrary strictly positive
simplex weights `p.weights i > 0`. -/
noncomputable def multinomialProdConst : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | m + 2 =>
    max (Real.exp 1 / (Real.sqrt Real.pi) ^ (m + 2))
      (8 * (Real.sqrt 2) ^ m * multinomialProdConst (m + 1))

/-- Base value of `multinomialProdConst` at `0`. -/
@[simp]
theorem multinomialProdConst_zero : multinomialProdConst 0 = 1 := by rfl

/-- Base value of `multinomialProdConst` at `1`. -/
@[simp]
theorem multinomialProdConst_one : multinomialProdConst 1 = 1 := by rfl

/-- Recursive step of `multinomialProdConst` at `m + 2`. -/
@[simp]
theorem multinomialProdConst_succ_succ (m : ℕ) :
    multinomialProdConst (m + 2) =
      max (Real.exp 1 / (Real.sqrt Real.pi) ^ (m + 2))
        (8 * (Real.sqrt 2) ^ m * multinomialProdConst (m + 1)) := by rfl

/-- The Stirling bulk branch is bounded above by `multinomialProdConst (m + 2)`. -/
theorem le_multinomialProdConst_succ_succ (m : ℕ) :
    Real.exp 1 / (Real.sqrt Real.pi) ^ (m + 2) ≤ multinomialProdConst (m + 2) := by
  rw [multinomialProdConst_succ_succ]
  exact le_max_left _ _

/-- The recursive tail branch is bounded above by `multinomialProdConst (m + 2)`. -/
theorem mul_multinomialProdConst_le (m : ℕ) :
    8 * (Real.sqrt 2) ^ m * multinomialProdConst (m + 1) ≤ multinomialProdConst (m + 2) := by
  rw [multinomialProdConst_succ_succ]
  exact le_max_right _ _

/-- Positivity of `multinomialProdConst M` for every `M : ℕ`. -/
theorem multinomialProdConst_pos : ∀ M : ℕ, 0 < multinomialProdConst M
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    rw [multinomialProdConst_succ_succ]
    exact lt_max_of_lt_left (by positivity)

/-! ### Stirling, Gibbs, and Chernoff Helpers -/

private lemma factorial_le_exp_one_mul_sqrt_mul_pow {n : ℕ} (hn : 1 ≤ n) :
    (Nat.factorial n : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hant : Stirling.stirlingSeq (k + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at hant
  refine hant.trans_eq ?_
  rw [Real.sqrt_mul zero_le_two]
  field_simp [show (Real.sqrt 2 : ℝ) ≠ 0 by positivity]

private lemma pow_le_pow_mul_exp_sub {x : ℝ} (hx : 0 ≤ x) {r : ℕ} (hr : 1 ≤ r) :
    x ^ r ≤ (r : ℝ) ^ r * Real.exp (x - r) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hbase : x / r ≤ Real.exp (x / r - 1) := by linarith [Real.add_one_le_exp (x / r - 1)]
  have hpow : (x / r) ^ r ≤ Real.exp (x - r) :=
    calc (x / r) ^ r ≤ Real.exp (x / r - 1) ^ r := pow_le_pow_left₀ (by positivity) hbase r
      _ = Real.exp ((r : ℝ) * (x / r - 1)) := (Real.exp_nat_mul (x / r - 1) r).symm
      _ = Real.exp (x - r) := by congr 1; field_simp [hr_pos.ne']
  rw [div_pow, div_le_iff₀ (pow_pos hr_pos r)] at hpow
  linarith

private lemma prod_sqrt_eq_sqrt_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, Real.sqrt (f i) = Real.sqrt (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.sqrt_mul (hf a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma sqrt_pow_nat {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = (Real.sqrt x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih]

private lemma binomial_real_le_half_mean_le_exp (n : ℕ) (p : unitInterval) :
    Bin(n, p).real {k : ℕ | (k : ℝ) ≤ (1 / 2 : ℝ) * ((p : ℝ) * n)} ≤
      Real.exp (-((p : ℝ) * n) / 8) := by
  have hlog2_lt : Real.log 2 < 3 / 4 := by
    rw [Real.log_lt_iff_lt_exp two_pos]
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num) 3
    have hval : ∑ i ∈ Finset.range 3, (3 / 4 : ℝ) ^ i / (Nat.factorial i : ℝ) =
        1 + 3 / 4 + 9 / 32 := by
      simp [Finset.sum_range_succ]; norm_num
    linarith
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hev : Bin(n, p).real {k : ℕ | (k : ℝ) ≤ (1 / 2 : ℝ) * ((p : ℝ) * n)} =
      Bin(ℝ, n, p).real {x : ℝ | x ≤ (1 / 2 : ℝ) * ((p : ℝ) * n)} := by
    rw [hcast.measureReal_eq (p := fun x : ℝ ↦ x ≤ (1 / 2 : ℝ) * ((p : ℝ) * n))
      measurableSet_Iic]
  have ht_np : -Real.log 2 ≤ 0 := neg_nonpos.mpr (Real.log_nonneg one_le_two)
  have hint : Integrable (fun x : ℝ ↦ Real.exp ((-Real.log 2) * x)) Bin(ℝ, n, p) :=
    integrable_map_cast_binomial _
  have hle := measure_le_le_exp_mul_mgf ((1 / 2 : ℝ) * ((p : ℝ) * n)) ht_np hint
  have hmgf : mgf id Bin(ℝ, n, p) (-Real.log 2) = (1 - (p : ℝ) / 2) ^ n := by
    rw [TauCeti.Probability.mgf_id_map_cast_binomial, Real.exp_neg, Real.exp_log two_pos]
    congr 1; ring
  have hpow : (1 - (p : ℝ) / 2) ^ n ≤ Real.exp (-((p : ℝ) * n / 2)) := by
    have hbase : 1 - (p : ℝ) / 2 ≤ Real.exp (-((p : ℝ) / 2)) := by
      linarith [Real.add_one_le_exp (-((p : ℝ) / 2))]
    calc (1 - (p : ℝ) / 2) ^ n ≤ Real.exp (-((p : ℝ) / 2)) ^ n :=
          pow_le_pow_left₀ (by linarith [unitInterval.le_one p]) hbase n
      _ = Real.exp (-((p : ℝ) * n / 2)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hrate : -(-Real.log 2) * ((1 / 2 : ℝ) * ((p : ℝ) * n)) + -((p : ℝ) * n / 2) ≤
      -((p : ℝ) * n) / 8 := by
    have hpn_nn : 0 ≤ (p : ℝ) * n := mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg n)
    nlinarith
  calc Bin(n, p).real {k : ℕ | (k : ℝ) ≤ (1 / 2 : ℝ) * ((p : ℝ) * n)}
      = Bin(ℝ, n, p).real {x : ℝ | x ≤ (1 / 2 : ℝ) * ((p : ℝ) * n)} := hev
    _ ≤ Real.exp (-(-Real.log 2) * ((1 / 2 : ℝ) * ((p : ℝ) * n))) *
          mgf id Bin(ℝ, n, p) (-Real.log 2) := hle
    _ = Real.exp (-(-Real.log 2) * ((1 / 2 : ℝ) * ((p : ℝ) * n))) *
          (1 - (p : ℝ) / 2) ^ n := by rw [hmgf]
    _ ≤ Real.exp (-(-Real.log 2) * ((1 / 2 : ℝ) * ((p : ℝ) * n))) *
          Real.exp (-((p : ℝ) * n / 2)) := by gcongr
    _ = Real.exp (-(-Real.log 2) * ((1 / 2 : ℝ) * ((p : ℝ) * n)) + -((p : ℝ) * n / 2)) :=
          (Real.exp_add _ _).symm
    _ ≤ Real.exp (-((p : ℝ) * n) / 8) := Real.exp_le_exp.mpr hrate

private lemma sqrt_mul_exp_neg_div_eight_le {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt x * Real.exp (-x / 8) ≤ 8 := by
  have hsqrt : Real.sqrt x ≤ x + 8 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hexp_pos : 0 < Real.exp (-x / 8) := Real.exp_pos _
  have h1 : x / 8 + 1 ≤ Real.exp (x / 8) := Real.add_one_le_exp (x / 8)
  have h2 : (x + 8) * Real.exp (-x / 8) ≤ 8 := by
    have hmul := mul_le_mul_of_nonneg_right h1 hexp_pos.le
    rw [← Real.exp_add] at hmul
    have hzero : x / 8 + -x / 8 = 0 := by ring
    rw [hzero, Real.exp_zero] at hmul
    linarith
  exact (mul_le_mul_of_nonneg_right hsqrt hexp_pos.le).trans h2

/-! ### Bulk Regime Bound -/

private lemma multinomialMeasure_real_singleton_le_sqrt_prod_bulk {ι : Type*} [Fintype ι]
    (hcard : 1 ≤ Fintype.card ι) {p : Convexity.StdSimplex NNReal ι}
    (hp : ∀ i, 0 < (p.weights i : ℝ)) {n : ℕ} (hn : 1 ≤ n) {k : ι → ℕ}
    (hsum : ∑ i, k i = n)
    (hbulk : ∀ i, (1 / 2 : ℝ) * (n : ℝ) * (p.weights i : ℝ) ≤ k i) :
    (multinomialMeasure n p).real {k} ≤
      (Real.exp 1 / (Real.sqrt Real.pi) ^ Fintype.card ι) /
        Real.sqrt ((n : ℝ) ^ (Fintype.card ι - 1) * ∏ i, (p.weights i : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : ∀ i, 1 ≤ k i := fun i ↦ by
    have hi : (0 : ℝ) < (1 / 2 : ℝ) * (n : ℝ) * (p.weights i : ℝ) :=
      mul_pos (mul_pos (by norm_num) hn_pos) (hp i)
    exact_mod_cast hi.trans_le (hbulk i)
  have hfac_n :
      (Nat.factorial n : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) ^ n / Real.exp 1 ^ n) := by
    simpa [div_pow] using factorial_le_exp_one_mul_sqrt_mul_pow hn
  have hfac_k_single : ∀ i,
      Real.sqrt Real.pi * Real.sqrt n * Real.sqrt (p.weights i : ℝ) *
          ((k i : ℝ) ^ k i / Real.exp 1 ^ k i) ≤
        (Nat.factorial (k i) : ℝ) := fun i ↦ by
    have hst := Stirling.le_factorial_stirling (k i)
    have hsqrt_ge :
        Real.sqrt Real.pi * Real.sqrt n * Real.sqrt (p.weights i : ℝ) ≤
          Real.sqrt (2 * Real.pi * k i) := by
      rw [← Real.sqrt_mul Real.pi_pos.le, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos, hbulk i])
    rw [div_pow] at hst
    exact (mul_le_mul_of_nonneg_right hsqrt_ge (by positivity)).trans hst
  have hsqrt_n_pow : (Real.sqrt n) ^ Fintype.card ι =
      Real.sqrt n * Real.sqrt ((n : ℝ) ^ (Fintype.card ι - 1)) := by
    conv_lhs => rw [(Nat.add_sub_of_le hcard).symm, pow_add, pow_one]
    rw [sqrt_pow_nat hn_pos.le (Fintype.card ι - 1)]
  have hfac_k_prod :
      (Real.sqrt Real.pi) ^ Fintype.card ι * Real.sqrt n *
          Real.sqrt ((n : ℝ) ^ (Fintype.card ι - 1) * ∏ i, (p.weights i : ℝ)) *
          ((∏ i, (k i : ℝ) ^ k i) / Real.exp 1 ^ n) ≤
        ∏ i, (Nat.factorial (k i) : ℝ) := by
    have hprod : ∏ i : ι, (Real.sqrt Real.pi * Real.sqrt n * Real.sqrt (p.weights i : ℝ) *
          ((k i : ℝ) ^ k i / Real.exp 1 ^ k i)) ≤ ∏ i : ι, (Nat.factorial (k i) : ℝ) :=
      Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ ↦ by positivity)
        fun i _ ↦ hfac_k_single i
    have hLHS : ∏ i : ι, (Real.sqrt Real.pi * Real.sqrt n * Real.sqrt (p.weights i : ℝ) *
          ((k i : ℝ) ^ k i / Real.exp 1 ^ k i)) =
        (Real.sqrt Real.pi) ^ Fintype.card ι * Real.sqrt n *
          Real.sqrt ((n : ℝ) ^ (Fintype.card ι - 1) * ∏ i, (p.weights i : ℝ)) *
          ((∏ i, (k i : ℝ) ^ k i) / Real.exp 1 ^ n) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_const, Finset.card_univ,
        prod_sqrt_eq_sqrt_prod Finset.univ (fun i _ ↦ (p.weights i).coe_nonneg),
        Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hsum, hsqrt_n_pow,
        Real.sqrt_mul (by positivity)]
      ring
    exact hLHS ▸ hprod
  have hgibbs :
      (n : ℝ) ^ n * (∏ i, (p.weights i : ℝ) ^ k i) ≤ ∏ i, (k i : ℝ) ^ k i := by
    have hsplit : (n : ℝ) ^ n * (∏ i, (p.weights i : ℝ) ^ k i) =
        ∏ i : ι, ((n : ℝ) * (p.weights i : ℝ)) ^ k i := by
      rw [← hsum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ (mul_pow _ _ _).symm
    have hprod : ∏ i : ι, ((n : ℝ) * (p.weights i : ℝ)) ^ k i ≤
        ∏ i : ι, ((k i : ℝ) ^ k i * Real.exp ((n : ℝ) * (p.weights i : ℝ) - k i)) :=
      Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ ↦ by positivity) fun i _ ↦
        pow_le_pow_mul_exp_sub (mul_nonneg hn_pos.le (p.weights i).coe_nonneg) (hk_pos i)
    rw [hsplit]
    calc ∏ i : ι, ((n : ℝ) * (p.weights i : ℝ)) ^ k i
        ≤ ∏ i : ι,
            ((k i : ℝ) ^ k i * Real.exp ((n : ℝ) * (p.weights i : ℝ) - k i)) := hprod
      _ = (∏ i : ι, (k i : ℝ) ^ k i) *
            Real.exp (∑ i : ι, ((n : ℝ) * (p.weights i : ℝ) - k i)) := by
          rw [Finset.prod_mul_distrib, Real.exp_sum]
      _ = ∏ i : ι, (k i : ℝ) ^ k i := by
          have hp_sum : ∑ i : ι, (p.weights i : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
          have hzero : ∑ i : ι, ((n : ℝ) * (p.weights i : ℝ) - k i) = 0 := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum, mul_one, ← Nat.cast_sum, hsum,
              sub_self]
          rw [hzero, Real.exp_zero, mul_one]
  rw [multinomialMeasure_real_singleton, ite_eq_left_iff.mpr fun h ↦ absurd hsum h]
  set M_prod : ℝ := ∏ i : ι, (k i : ℝ) ^ k i
  have hM_pos : 0 < M_prod := Finset.prod_pos fun i _ ↦ pow_pos (Nat.cast_pos.mpr (hk_pos i)) _
  have hp_prod_pos : 0 < ∏ i : ι, (p.weights i : ℝ) := Finset.prod_pos fun i _ ↦ hp i
  have h1 : ((Nat.factorial n : ℝ) / ∏ i, (Nat.factorial (k i) : ℝ)) *
        ∏ i, (p.weights i : ℝ) ^ k i ≤
      (Real.exp 1 * Real.sqrt n * ((n : ℝ) ^ n / Real.exp 1 ^ n) *
          ∏ i, (p.weights i : ℝ) ^ k i) /
        ((Real.sqrt Real.pi) ^ Fintype.card ι * Real.sqrt n *
          Real.sqrt ((n : ℝ) ^ (Fintype.card ι - 1) * ∏ i, (p.weights i : ℝ)) *
          (M_prod / Real.exp 1 ^ n)) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hfac_n (by positivity))
      (by positivity) hfac_k_prod
  have hnum_le : Real.exp 1 * Real.sqrt n * ((n : ℝ) ^ n / Real.exp 1 ^ n) *
      ∏ i, (p.weights i : ℝ) ^ k i ≤
      Real.exp 1 * Real.sqrt n * (M_prod / Real.exp 1 ^ n) := by
    calc Real.exp 1 * Real.sqrt n * ((n : ℝ) ^ n / Real.exp 1 ^ n) *
            ∏ i, (p.weights i : ℝ) ^ k i
        = (Real.exp 1 * Real.sqrt n / Real.exp 1 ^ n) *
            ((n : ℝ) ^ n * ∏ i, (p.weights i : ℝ) ^ k i) := by ring
      _ ≤ (Real.exp 1 * Real.sqrt n / Real.exp 1 ^ n) * M_prod :=
            mul_le_mul_of_nonneg_left hgibbs (by positivity)
      _ = Real.exp 1 * Real.sqrt n * (M_prod / Real.exp 1 ^ n) := by ring
  refine h1.trans ((div_le_div_of_nonneg_right hnum_le (by positivity)).trans_eq ?_)
  field_simp [(Real.sqrt_pos.mpr hn_pos).ne',
    (Real.sqrt_pos.mpr (mul_pos (pow_pos hn_pos _) hp_prod_pos)).ne',
    (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _).ne', hM_pos.ne',
    (by positivity : (Real.exp 1 ^ n : ℝ) ≠ 0)]

/-! ### Conditional Factorization Helpers for the Tail Regime -/

private lemma sum_subtype_ne_eq_sum_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (f : ι → ℕ) :
    (∑ u : {i : ι // i ≠ i₀}, f u.1) = ∑ j ∈ Finset.univ.erase i₀, f j :=
  Finset.sum_bij (fun u _ ↦ u.1)
    (fun u _ ↦ Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma prod_subtype_ne_eq_prod_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (f : ι → ℝ) :
    (∏ u : {i : ι // i ≠ i₀}, f u.1) = ∏ j ∈ Finset.univ.erase i₀, f j :=
  Finset.prod_bij (fun u _ ↦ u.1)
    (fun u _ ↦ Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma weights_apply_lt_one_of_two_le_card {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {p : Convexity.StdSimplex NNReal ι}
    (hp : ∀ i, 0 < (p.weights i : ℝ)) (i₀ : ι) :
    (p.weights i₀ : ℝ) < 1 := by
  classical
  have herase_card : 0 < (Finset.univ.erase i₀).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp herase_card
  have hsum_erase : 0 < ∑ r ∈ Finset.univ.erase i₀, (p.weights r : ℝ) :=
    Finset.sum_pos (fun r _ ↦ hp r) ⟨j, hj⟩
  have htotal : (p.weights i₀ : ℝ) + ∑ r ∈ Finset.univ.erase i₀, (p.weights r : ℝ) = 1 := by
    have hnn : p.weights i₀ + ∑ r ∈ Finset.univ.erase i₀, p.weights r = 1 := by
      rw [← Finset.sum_insert (Finset.notMem_erase i₀ Finset.univ),
        Finset.insert_erase (Finset.mem_univ i₀)]
      exact p.total_of_fintype
    exact_mod_cast hnn
  linarith

private noncomputable def condSimplex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Convexity.StdSimplex NNReal ι) (i₀ : ι) (h1 : (p.weights i₀ : ℝ) < 1) :
    Convexity.StdSimplex NNReal {i : ι // i ≠ i₀} where
  weights := Finsupp.equivFunOnFinite.symm fun u ↦ p.weights u.1 / (1 - p.weights i₀)
  nonneg _ := bot_le
  total := by
    have hc_pos : (0 : ℝ) < 1 - (p.weights i₀ : ℝ) := sub_pos.mpr h1
    have hnn : p.weights i₀ + ∑ j ∈ Finset.univ.erase i₀, p.weights j = 1 := by
      rw [← Finset.sum_insert (Finset.notMem_erase i₀ Finset.univ),
        Finset.insert_erase (Finset.mem_univ i₀)]
      exact p.total_of_fintype
    have herase : ∑ j ∈ Finset.univ.erase i₀, p.weights j = 1 - p.weights i₀ :=
      eq_tsub_of_add_eq (by simpa [add_comm] using hnn)
    have hsum_sub :
        (∑ u : {i : ι // i ≠ i₀}, p.weights u.1) =
          ∑ j ∈ Finset.univ.erase i₀, p.weights j :=
      Finset.sum_bij (fun u _ ↦ u.1)
        (fun u _ ↦ Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hc_ne : (1 - p.weights i₀ : ℝ≥0) ≠ 0 := by
      intro h
      have hreal : ((1 - p.weights i₀ : ℝ≥0) : ℝ) = 0 := by simp [h]
      rw [NNReal.coe_sub (p.weights_apply_le_one i₀), NNReal.coe_one] at hreal
      linarith
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    rw [← Finset.sum_div, hsum_sub, herase, div_self hc_ne]

private lemma condSimplex_weights_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Convexity.StdSimplex NNReal ι) (i₀ : ι) (h1 : (p.weights i₀ : ℝ) < 1)
    (u : {i : ι // i ≠ i₀}) :
    ((condSimplex p i₀ h1).weights u : ℝ) =
      (p.weights u.1 : ℝ) / (1 - (p.weights i₀ : ℝ)) := by
  simp only [condSimplex, Finsupp.coe_equivFunOnFinite_symm, NNReal.coe_div,
    NNReal.coe_sub (p.weights_apply_le_one i₀), NNReal.coe_one]

private lemma multinomialMeasure_real_singleton_eq_binomial_mul_cond {ι : Type*} [Fintype ι]
    [DecidableEq ι] (p : Convexity.StdSimplex NNReal ι) (i₀ : ι) (h1 : (p.weights i₀ : ℝ) < 1)
    {n : ℕ} {k : ι → ℕ} (hsum : ∑ i, k i = n) :
    (multinomialMeasure n p).real {k} =
      Bin(n, p.multinomialCellProbability i₀).real {k i₀} *
        (multinomialMeasure (n - k i₀) (condSimplex p i₀ h1)).real {fun u ↦ k u.1} := by
  have hc_pos : (0 : ℝ) < 1 - (p.weights i₀ : ℝ) := sub_pos.mpr h1
  have hsum_split : k i₀ + ∑ j ∈ Finset.univ.erase i₀, k j = n := by
    rw [Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hsum]
  have hk_le : k i₀ ≤ n := by omega
  have hsum' : (∑ u : {i : ι // i ≠ i₀}, k u.1) = n - k i₀ := by
    rw [sum_subtype_ne_eq_sum_erase i₀ k]
    omega
  have hprod_fac :
      (∏ i : ι, ((k i).factorial : ℝ)) =
        ((k i₀).factorial : ℝ) * ∏ u : {i : ι // i ≠ i₀}, ((k u.1).factorial : ℝ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      prod_subtype_ne_eq_prod_erase i₀ (fun j ↦ ((k j).factorial : ℝ))]
  have hprod_pow :
      (∏ i : ι, (p.weights i : ℝ) ^ k i) =
        (p.weights i₀ : ℝ) ^ k i₀ * ∏ u : {i : ι // i ≠ i₀}, (p.weights u.1 : ℝ) ^ k u.1 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      prod_subtype_ne_eq_prod_erase i₀ (fun j ↦ (p.weights j : ℝ) ^ k j)]
  have hprod_cond :
      (∏ u : {i : ι // i ≠ i₀}, (p.weights u.1 : ℝ) ^ k u.1) =
        (1 - (p.weights i₀ : ℝ)) ^ (n - k i₀) *
          ∏ u : {i : ι // i ≠ i₀}, ((condSimplex p i₀ h1).weights u : ℝ) ^ k u.1 := by
    calc ∏ u : {i : ι // i ≠ i₀}, (p.weights u.1 : ℝ) ^ k u.1
        = ∏ u : {i : ι // i ≠ i₀},
            ((1 - (p.weights i₀ : ℝ)) * ((condSimplex p i₀ h1).weights u : ℝ)) ^ k u.1 := by
          refine Finset.prod_congr rfl fun u _ ↦ ?_
          rw [condSimplex_weights_apply, mul_div_cancel₀ _ hc_pos.ne']
      _ = ∏ u : {i : ι // i ≠ i₀},
            ((1 - (p.weights i₀ : ℝ)) ^ k u.1 *
              ((condSimplex p i₀ h1).weights u : ℝ) ^ k u.1) :=
          Finset.prod_congr rfl fun _ _ ↦ mul_pow _ _ _
      _ = (∏ u : {i : ι // i ≠ i₀}, (1 - (p.weights i₀ : ℝ)) ^ k u.1) *
            ∏ u : {i : ι // i ≠ i₀}, ((condSimplex p i₀ h1).weights u : ℝ) ^ k u.1 :=
          Finset.prod_mul_distrib
      _ = (1 - (p.weights i₀ : ℝ)) ^ (n - k i₀) *
            ∏ u : {i : ι // i ≠ i₀}, ((condSimplex p i₀ h1).weights u : ℝ) ^ k u.1 := by
          rw [Finset.prod_pow_eq_pow_sum, hsum']
  have hchoose :
      (Nat.factorial n : ℝ) / (∏ i : ι, ((k i).factorial : ℝ)) =
        (n.choose (k i₀) : ℝ) *
          ((Nat.factorial (n - k i₀) : ℝ) /
            ∏ u : {i : ι // i ≠ i₀}, ((k u.1).factorial : ℝ)) := by
    rw [hprod_fac]
    have hfac_eq :
        (n.choose (k i₀) : ℝ) * ((k i₀).factorial : ℝ) * ((n - k i₀).factorial : ℝ) =
          (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
    have h1_ne : ((k i₀).factorial : ℝ) ≠ 0 := by positivity
    have h2_ne : ((n - k i₀).factorial : ℝ) ≠ 0 := by positivity
    have h3_ne : (∏ u : {i : ι // i ≠ i₀}, ((k u.1).factorial : ℝ)) ≠ 0 := by positivity
    field_simp [h1_ne, h2_ne, h3_ne]
    linarith
  rw [multinomialMeasure_real_singleton, ite_eq_left_iff.mpr fun h ↦ absurd hsum h,
    binomial_real_singleton, Convexity.StdSimplex.coe_multinomialCellProbability,
    multinomialMeasure_real_singleton, ite_eq_left_iff.mpr fun h ↦ absurd hsum' h,
    hchoose, hprod_pow, hprod_cond]
  ring

/-! ### Main Multinomial Point-Mass Bound -/

private lemma multinomialMeasure_real_singleton_le_sqrt_prod_of_card (M : ℕ) (hM : 1 ≤ M) :
    ∀ {ι : Type*} [Fintype ι], Fintype.card ι = M →
    ∀ {p : Convexity.StdSimplex NNReal ι}, (∀ i, 0 < (p.weights i : ℝ)) →
    ∀ {n : ℕ}, 1 ≤ n → ∀ k : ι → ℕ,
      (multinomialMeasure n p).real {k} ≤
        multinomialProdConst M /
          Real.sqrt ((n : ℝ) ^ (M - 1) * ∏ i, (p.weights i : ℝ)) := by
  induction M with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro ι _ hcard p hp n hn k
      obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hcard
      have hp_eq : (p.weights i₀ : ℝ) = 1 := by
        have htotal : (∑ i : ι, (p.weights i : ℝ)) = 1 := by exact_mod_cast p.total_of_fintype
        rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (hi₀ j) hj)
          (fun h ↦ absurd (Finset.mem_univ i₀) h)] at htotal
        exact htotal
      have hprod_one : (∏ i : ι, (p.weights i : ℝ)) = 1 := by
        rw [Finset.prod_eq_single i₀ (fun j _ hj ↦ absurd (hi₀ j) hj)
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]
        exact hp_eq
      have hprob : IsProbabilityMeasure (multinomialMeasure n p) :=
        isProbabilityMeasure_multinomialMeasure n p
      have hle_one : (multinomialMeasure n p).real {k} ≤ 1 :=
        (measureReal_mono (Set.subset_univ {k}) (measure_ne_top _ _)).trans_eq probReal_univ
      simpa [hprod_one] using hle_one
    | succ m =>
      intro ι _ hcard p hp n hn k
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hp_prod_pos : 0 < ∏ i : ι, (p.weights i : ℝ) := Finset.prod_pos fun i _ ↦ hp i
      by_cases hsum : ∑ i, k i = n
      · by_cases hbulk : ∀ i, (1 / 2 : ℝ) * (n : ℝ) * (p.weights i : ℝ) ≤ k i
        · refine (multinomialMeasure_real_singleton_le_sqrt_prod_bulk
            (hcard ▸ by omega) hp hn hsum hbulk).trans ?_
          rw [hcard]
          exact div_le_div_of_nonneg_right (le_multinomialProdConst_succ_succ m) (by positivity)
        · push Not at hbulk
          obtain ⟨i₀, htail⟩ := hbulk
          classical
          have h1 : (p.weights i₀ : ℝ) < 1 :=
            weights_apply_lt_one_of_two_le_card (hcard ▸ by omega) hp i₀
          have hc_pos : (0 : ℝ) < 1 - (p.weights i₀ : ℝ) := sub_pos.mpr h1
          have hk_lt_half : (k i₀ : ℝ) < (n : ℝ) / 2 := by nlinarith
          have hsum_split : k i₀ + ∑ j ∈ Finset.univ.erase i₀, k j = n := by
            rw [Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hsum]
          have hk_le : k i₀ ≤ n := by
            have hk_lt_n : (k i₀ : ℝ) < (n : ℝ) := by linarith
            exact_mod_cast hk_lt_n.le
          have hn'_pos : 1 ≤ n - k i₀ := by
            have h2k_lt : 2 * k i₀ < n := by exact_mod_cast (by linarith : 2 * (k i₀ : ℝ) < n)
            omega
          have hsub_ge_half : (n : ℝ) / 2 ≤ ((n - k i₀ : ℕ) : ℝ) := by
            rw [Nat.cast_sub hk_le]
            linarith
          let ι' := {i : ι // i ≠ i₀}
          have hcard' : Fintype.card ι' = m + 1 := by
            have h1' : Fintype.card ι' = ∑ _u : ι', (1 : ℕ) := by simp
            rw [h1', sum_subtype_ne_eq_sum_erase i₀ (fun _ ↦ 1),
              Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
              Finset.card_univ, hcard]
            simp
          let p' := condSimplex p i₀ h1
          have hp' : ∀ u : ι', 0 < (p'.weights u : ℝ) := fun u ↦ by
            rw [condSimplex_weights_apply]
            exact div_pos (hp u.1) hc_pos
          let k' : ι' → ℕ := fun u ↦ k u.1
          have hfactor := multinomialMeasure_real_singleton_eq_binomial_mul_cond p i₀ h1 hsum
          let S : Set ℕ :=
            {a : ℕ | (a : ℝ) ≤ (1 / 2 : ℝ) * ((p.multinomialCellProbability i₀ : ℝ) * n)}
          have hmem : ({k i₀} : Set ℕ) ⊆ S := fun a ha ↦ by
            rw [Set.mem_singleton_iff.mp ha, Set.mem_ofPred_eq,
              Convexity.StdSimplex.coe_multinomialCellProbability]
            linarith
          have hbinom :
              Bin(n, p.multinomialCellProbability i₀).real {k i₀} ≤
                Real.exp (-((n : ℝ) * (p.weights i₀ : ℝ)) / 8) := by
            calc Bin(n, p.multinomialCellProbability i₀).real {k i₀}
                ≤ Bin(n, p.multinomialCellProbability i₀).real S :=
                  measureReal_mono hmem (measure_ne_top _ _)
              _ ≤ Real.exp (-((p.multinomialCellProbability i₀ : ℝ) * n) / 8) :=
                  binomial_real_le_half_mean_le_exp n (p.multinomialCellProbability i₀)
              _ = Real.exp (-((n : ℝ) * (p.weights i₀ : ℝ)) / 8) := by
                  rw [Convexity.StdSimplex.coe_multinomialCellProbability]
                  ring_nf
          have hih := ih (Nat.succ_pos m) hcard' hp' hn'_pos k'
          simp only [Nat.add_sub_cancel] at hih
          have hprod_p' :
              ∏ u : ι', (p'.weights u : ℝ) =
                (∏ u : ι', (p.weights u.1 : ℝ)) / (1 - (p.weights i₀ : ℝ)) ^ (m + 1) := by
            have hcongr :
                ∏ u : ι', (p'.weights u : ℝ) =
                  ∏ u : ι', ((p.weights u.1 : ℝ) / (1 - (p.weights i₀ : ℝ))) :=
              Finset.prod_congr rfl fun u _ ↦ condSimplex_weights_apply p i₀ h1 u
            rw [hcongr, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, hcard']
          have hp'_prod_pos : 0 < ∏ u : ι', (p.weights u.1 : ℝ) :=
            Finset.prod_pos fun u _ ↦ hp u.1
          have hprod_ge : ∏ u : ι', (p.weights u.1 : ℝ) ≤ ∏ u : ι', (p'.weights u : ℝ) := by
            rw [hprod_p', le_div_iff₀ (pow_pos hc_pos (m + 1))]
            have hpow_le : (1 - (p.weights i₀ : ℝ)) ^ (m + 1) ≤ 1 :=
              pow_le_one₀ hc_pos.le (by linarith [(p.weights i₀).coe_nonneg])
            nlinarith
          have hpow_n_ge : (n : ℝ) ^ m / (2 : ℝ) ^ m ≤ ((n - k i₀ : ℕ) : ℝ) ^ m := by
            rw [← div_pow]
            exact pow_le_pow_left₀ (by positivity) hsub_ge_half m
          have hrad_ge :
              ((n : ℝ) ^ m * ∏ u : ι', (p.weights u.1 : ℝ)) / (2 : ℝ) ^ m ≤
                ((n - k i₀ : ℕ) : ℝ) ^ m * ∏ u : ι', (p'.weights u : ℝ) := by
            rw [← div_mul_eq_mul_div]
            exact mul_le_mul hpow_n_ge hprod_ge (by positivity) (by positivity)
          have hsqrt_ge :
              Real.sqrt ((n : ℝ) ^ m * ∏ u : ι', (p.weights u.1 : ℝ)) / (Real.sqrt 2) ^ m ≤
                Real.sqrt (((n - k i₀ : ℕ) : ℝ) ^ m * ∏ u : ι', (p'.weights u : ℝ)) := by
            rw [← sqrt_pow_nat zero_le_two m, ← Real.sqrt_div (by positivity)]
            exact Real.sqrt_le_sqrt hrad_ge
          have hih_bound :
              (multinomialMeasure (n - k i₀) p').real {k'} ≤
                ((Real.sqrt 2) ^ m * multinomialProdConst (m + 1)) /
                  Real.sqrt ((n : ℝ) ^ m * ∏ u : ι', (p.weights u.1 : ℝ)) := by
            refine hih.trans ?_
            have hdiv := div_le_div_of_nonneg_left (multinomialProdConst_pos (m + 1)).le
              (by positivity) hsqrt_ge
            refine hdiv.trans_eq ?_
            rw [div_div_eq_mul_div, mul_comm]
          have hrad_full :
              (n : ℝ) ^ (m + 1) * ∏ i : ι, (p.weights i : ℝ) =
                ((n : ℝ) * (p.weights i₀ : ℝ)) *
                  ((n : ℝ) ^ m * ∏ u : ι', (p.weights u.1 : ℝ)) := by
            rw [pow_succ', ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
              ← prod_subtype_ne_eq_prod_erase i₀]
            ring
          have hsqrt_full :
              Real.sqrt ((n : ℝ) ^ (m + 1) * ∏ i : ι, (p.weights i : ℝ)) =
                Real.sqrt ((n : ℝ) * (p.weights i₀ : ℝ)) *
                  Real.sqrt ((n : ℝ) ^ m * ∏ u : ι', (p.weights u.1 : ℝ)) := by
            rw [hrad_full, Real.sqrt_mul (by positivity)]
          simp only [Nat.add_succ_sub_one, add_zero]
          calc (multinomialMeasure n p).real {k}
              = Bin(n, p.multinomialCellProbability i₀).real {k i₀} *
                  (multinomialMeasure (n - k i₀) p').real {k'} := hfactor
            _ ≤ Real.exp (-((n : ℝ) * (p.weights i₀ : ℝ)) / 8) *
                  (((Real.sqrt 2) ^ m * multinomialProdConst (m + 1)) /
                    Real.sqrt ((n : ℝ) ^ m * ∏ u : ι', (p.weights u.1 : ℝ))) :=
                  mul_le_mul hbinom hih_bound measureReal_nonneg (by positivity)
            _ = (Real.sqrt ((n : ℝ) * (p.weights i₀ : ℝ)) *
                    Real.exp (-((n : ℝ) * (p.weights i₀ : ℝ)) / 8) *
                    (Real.sqrt 2) ^ m * multinomialProdConst (m + 1)) /
                  Real.sqrt ((n : ℝ) ^ (m + 1) * ∏ i : ι, (p.weights i : ℝ)) := by
                  rw [hsqrt_full]
                  have h1_ne : Real.sqrt ((n : ℝ) * (p.weights i₀ : ℝ)) ≠ 0 :=
                    (Real.sqrt_pos.mpr (mul_pos hn_pos (hp i₀))).ne'
                  have h2_ne : Real.sqrt ((n : ℝ) ^ m * ∏ u : ι', (p.weights u.1 : ℝ)) ≠ 0 :=
                    (Real.sqrt_pos.mpr (mul_pos (pow_pos hn_pos m) hp'_prod_pos)).ne'
                  field_simp [h1_ne, h2_ne]
            _ ≤ (8 * (Real.sqrt 2) ^ m * multinomialProdConst (m + 1)) /
                  Real.sqrt ((n : ℝ) ^ (m + 1) * ∏ i : ι, (p.weights i : ℝ)) := by
                  refine div_le_div_of_nonneg_right ?_ (by positivity)
                  have h8 := sqrt_mul_exp_neg_div_eight_le (x := (n : ℝ) * (p.weights i₀ : ℝ))
                    (by positivity)
                  have hconst_nn : 0 ≤ (Real.sqrt 2) ^ m * multinomialProdConst (m + 1) :=
                    mul_nonneg (by positivity) (multinomialProdConst_pos (m + 1)).le
                  calc Real.sqrt ((n : ℝ) * (p.weights i₀ : ℝ)) *
                          Real.exp (-((n : ℝ) * (p.weights i₀ : ℝ)) / 8) *
                          (Real.sqrt 2) ^ m * multinomialProdConst (m + 1)
                      = (Real.sqrt ((n : ℝ) * (p.weights i₀ : ℝ)) *
                            Real.exp (-((n : ℝ) * (p.weights i₀ : ℝ)) / 8)) *
                          ((Real.sqrt 2) ^ m * multinomialProdConst (m + 1)) := by ring
                    _ ≤ 8 * ((Real.sqrt 2) ^ m * multinomialProdConst (m + 1)) :=
                          mul_le_mul_of_nonneg_right h8 hconst_nn
                    _ = 8 * (Real.sqrt 2) ^ m * multinomialProdConst (m + 1) := by ring
            _ ≤ multinomialProdConst (m + 2) /
                  Real.sqrt ((n : ℝ) ^ (m + 1) * ∏ i : ι, (p.weights i : ℝ)) :=
                  div_le_div_of_nonneg_right (mul_multinomialProdConst_le m) (by positivity)
      · rw [multinomialMeasure_real_singleton, ite_eq_right_iff.mpr fun h ↦ absurd h hsum]
        exact div_nonneg (multinomialProdConst_pos (m + 2)).le (by positivity)

/-- **Multinomial point-mass upper bound with exact probability-product denominator**: for any
nonempty finite index type `ι` (`1 ≤ Fintype.card ι`), simplex vector `p : StdSimplex NNReal ι`
with strictly positive cell probabilities `∀ i, 0 < (p.weights i : ℝ)`, sample size `n ≥ 1`, and
count vector `k : ι → ℕ`,
`(multinomialMeasure n p).real {k} ≤
  multinomialProdConst (Fintype.card ι) / √(n ^ (Fintype.card ι - 1) * ∏ i, p.weights i)`. -/
theorem multinomialMeasure_real_singleton_le_sqrt_prod
    {ι : Type*} [Fintype ι] (hcard : 1 ≤ Fintype.card ι)
    {p : Convexity.StdSimplex NNReal ι} (hp : ∀ i, 0 < (p.weights i : ℝ))
    {n : ℕ} (hn : 1 ≤ n) (k : ι → ℕ) :
    (multinomialMeasure n p).real {k} ≤
      multinomialProdConst (Fintype.card ι) /
        Real.sqrt ((n : ℝ) ^ (Fintype.card ι - 1) * ∏ i, (p.weights i : ℝ)) :=
  multinomialMeasure_real_singleton_le_sqrt_prod_of_card (Fintype.card ι) hcard rfl hp hn k

/-- **Existential multinomial point-mass upper bound**: for every `M ≥ 2`, there exists a
strictly positive constant `C > 0` depending only on `M` such that for every `M`-element type
`ι`, every strictly positive simplex vector `p : StdSimplex NNReal ι`, every `n ≥ 1`, and every
count vector `k : ι → ℕ`,
`(multinomialMeasure n p).real {k} ≤ C / √(n ^ (M - 1) * ∏ i, p.weights i)`. -/
theorem exists_multinomialMeasure_real_singleton_le_sqrt_prod (M : ℕ) (hM : 2 ≤ M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} [Fintype ι], Fintype.card ι = M →
      ∀ (p : Convexity.StdSimplex NNReal ι), (∀ i, 0 < (p.weights i : ℝ)) →
      ∀ {n : ℕ}, 1 ≤ n → ∀ k : ι → ℕ,
        (multinomialMeasure n p).real {k} ≤
          C / Real.sqrt ((n : ℝ) ^ (M - 1) * ∏ i, (p.weights i : ℝ)) :=
  ⟨multinomialProdConst M, multinomialProdConst_pos M,
    fun hcard _ hp _ hn k ↦
      hcard ▸ multinomialMeasure_real_singleton_le_sqrt_prod
        (hcard ▸ (by omega : 1 ≤ M)) hp hn k⟩

/-- **`HasLaw` wrapper for the multinomial point-mass upper bound with probability-product
denominator**: if `X` has law `multinomialMeasure n p` under `P`, `1 ≤ Fintype.card ι`,
`∀ i, 0 < p.weights i`, and `1 ≤ n`, then
`P.real {ω | X ω = k} ≤
  multinomialProdConst (Fintype.card ι) / √(n ^ (Fintype.card ι - 1) * ∏ i, p.weights i)`. -/
theorem measureReal_eq_le_sqrt_prod_of_hasLaw_multinomialMeasure
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ι → ℕ}
    [Fintype ι] (hcard : 1 ≤ Fintype.card ι)
    {p : Convexity.StdSimplex NNReal ι} (hp : ∀ i, 0 < (p.weights i : ℝ))
    {n : ℕ} (hn : 1 ≤ n)
    (hX : ProbabilityTheory.HasLaw X (multinomialMeasure n p) P) (k : ι → ℕ) :
    P.real {ω | X ω = k} ≤
      multinomialProdConst (Fintype.card ι) /
        Real.sqrt ((n : ℝ) ^ (Fintype.card ι - 1) * ∏ i, (p.weights i : ℝ)) := by
  rw [hX.measureReal_eq (p := fun m : ι → ℕ ↦ m = k) MeasurableSet.of_discrete]
  exact multinomialMeasure_real_singleton_le_sqrt_prod hcard hp hn k

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Concrete `[Nontrivial]` non-vacuity witness on `Fin 2` at `n = 2`, `p = (1 / 2, 1 / 2)`,
and `k = ![1, 1]`, verifying exact singleton mass `1 / 2` and the probability-product point-mass
upper bound. -/
theorem multinomial_prod_bound_witness :
    let p : Convexity.StdSimplex NNReal (Fin 2) :=
      ⟨Finsupp.equivFunOnFinite.symm fun _ ↦ (1 / 2 : ℝ≥0),
        fun _ ↦ by positivity,
        by simp [Finsupp.sum_fintype]⟩
    let k : Fin 2 → ℕ := ![1, 1]
    (multinomialMeasure 2 p).real {k} = 1 / 2 ∧
    (multinomialMeasure 2 p).real {k} ≤
      multinomialProdConst (Fintype.card (Fin 2)) /
        Real.sqrt ((2 : ℝ) ^ (Fintype.card (Fin 2) - 1) * ∏ i, (p.weights i : ℝ)) := by
  intro p k
  have hp : ∀ i : Fin 2, 0 < (p.weights i : ℝ) := fun i ↦ by simp [p]
  have hmass : (multinomialMeasure 2 p).real {k} = 1 / 2 := by
    have hsum : ∑ i : Fin 2, k i = 2 := by rw [Fin.sum_univ_two]; norm_num [k]
    rw [multinomialMeasure_real_singleton, ite_eq_left_iff.mpr fun h ↦ absurd hsum h,
      Fin.prod_univ_two, Fin.prod_univ_two,
      show (p.weights 0 : ℝ) = 1 / 2 by simp [p], show (p.weights 1 : ℝ) = 1 / 2 by simp [p]]
    norm_num [k]
  exact ⟨hmass, multinomialMeasure_real_singleton_le_sqrt_prod (by simp) hp (by omega) k⟩

/-- Boundary sharpness witness at `q = (1, 0)` on `Fin 2`: when a cell probability vanishes,
`∏ i, (q.weights i : ℝ) = 0` while `(multinomialMeasure 2 q).real {![2, 0]} = 1`, so no finite
upper bound `C / √(2 ^ (2 - 1) * ∏ i, q.weights i)` holds without strict positivity
`∀ i, 0 < p.weights i`. -/
theorem exists_multinomial_zero_weight_sharpness_witness :
    ∃ (q : Convexity.StdSimplex NNReal (Fin 2)) (k : Fin 2 → ℕ),
      (∏ i, (q.weights i : ℝ)) = 0 ∧
      (multinomialMeasure 2 q).real {k} = 1 ∧
      ∀ C : ℝ, ¬ ((multinomialMeasure 2 q).real {k} ≤
        C / Real.sqrt ((2 : ℝ) ^ (Fintype.card (Fin 2) - 1) * ∏ i, (q.weights i : ℝ))) := by
  let q : Convexity.StdSimplex NNReal (Fin 2) :=
    ⟨Finsupp.equivFunOnFinite.symm ![1, 0],
      fun _ ↦ bot_le,
      by simp [Finsupp.sum_fintype, Fin.sum_univ_two]⟩
  let k : Fin 2 → ℕ := ![2, 0]
  have hprod : (∏ i, (q.weights i : ℝ)) = 0 := by
    rw [Fin.prod_univ_two]
    simp [q]
  have hmass : (multinomialMeasure 2 q).real {k} = 1 := by
    have hsum : ∑ i : Fin 2, k i = 2 := by rw [Fin.sum_univ_two]; norm_num [k]
    rw [multinomialMeasure_real_singleton, ite_eq_left_iff.mpr fun h ↦ absurd hsum h,
      Fin.prod_univ_two, Fin.prod_univ_two,
      show (q.weights 0 : ℝ) = 1 by simp [q], show (q.weights 1 : ℝ) = 0 by simp [q]]
    norm_num [k]
  refine ⟨q, k, hprod, hmass, fun C hC ↦ ?_⟩
  rw [hprod, hmass, mul_zero, Real.sqrt_zero, div_zero] at hC
  linarith

end ProbabilityTheory
