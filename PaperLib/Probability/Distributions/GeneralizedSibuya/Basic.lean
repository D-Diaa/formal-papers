module

public import PaperLib.Probability.Renewal.DiscreteKernel
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Binomial
public import TauCeti.Probability.GeneratingFunction

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Generalized Sibuya Distribution: Polynomials, Generating Functions, and Tail Asymptotics

Formalizes the Kozubowski--Podgórski generalized Sibuya distribution (GSD) of integer order
$m \ge 1$ and tail index $\lambda \in (0, m]$ (with structural identities in $m - 1 < \lambda < m$),
built directly on `Polynomial.ascPochhammer`, `Ring.choose`, `Real.Gamma`,
`TauCeti.Probability.pgf`, and `PaperLib.Probability.Renewal.DiscreteKernel`.

## Main declarations

- **Truncated polynomial** $H_{m,\lambda}$: `genSibuyaTruncPoly`, `genSibuyaTruncPolyComplex`,
  `ofReal_genSibuyaTruncPoly`, `genSibuyaTruncPoly_eq_sum_choose`, `genSibuyaTruncPoly_at_one`,
  `genSibuyaTruncPoly_at_one_eq_choose`, `genSibuyaTruncPoly_at_one_eq_gamma`,
  `genSibuyaTruncPoly_at_one_eq_gamma_of_mem_Ioo`,
  `neg_one_pow_mul_genSibuyaTruncPoly_at_one_pos`, `genSibuyaTruncPoly_at_one_ne_zero`,
  `hasDerivAt_genSibuyaTruncPoly`, `iteratedDeriv_genSibuyaTruncPoly`,
  `deriv_genSibuyaTruncPoly_one_div`, `genSibuyaTruncPoly_eq_sum_one_sub`,
  `genSibuyaTruncPoly_eq_sum_one_sub_gamma`, `div_genSibuyaTruncPoly_at_one_eq_sum_one_sub`.
- **PMF, measure, renewal kernel, survival, hazard**: `genSibuyaPMF`, `genSibuyaMeasure`,
  `genSibuyaPMF_nonneg`, `genSibuyaPMF_pos`, `genSibuyaPMF_self`, `genSibuyaMeasure_self`,
  `genSibuyaPMF_one_left`, `genSibuyaPMF_eq_prod`, `genSibuyaPMF_eq_gamma`,
  `genSibuyaPMF_eq_choose`, `sum_Icc_genSibuyaPMF`, `hasSum_genSibuyaPMF`,
  `isProperDiscreteRenewalKernel_genSibuyaPMF`, `isProbabilityMeasure_genSibuyaMeasure`,
  `discreteRenewalSurvival_genSibuyaPMF`, `discreteRenewalHazard_genSibuyaPMF`.
- **Generating functions**: `summable_genSibuyaPMF_mul_pow`,
  `summable_genSibuyaPMF_mul_pow_complex`, `pow_mul_tsum_genSibuyaPMF_complex`,
  `pow_mul_tsum_genSibuyaPMF_real`, `pow_mul_tsum_genSibuyaPMF_real_gamma`,
  `pgf_id_genSibuyaMeasure_eq`, `pow_mul_pgf_id_genSibuyaMeasure`, `pgf_id_genSibuyaMeasure_self`.
- **Asymptotics and witnesses**: `isEquivalent_genSibuyaPMF`,
  `isEquivalent_discreteRenewalSurvival_genSibuyaPMF`, `genSibuyaPMF_one_half_one`,
  `genSibuyaPMF_two_three_halves_one`, `isProbabilityMeasure_genSibuyaMeasure_one_half`,
  `isProbabilityMeasure_genSibuyaMeasure_two_three_halves`, `exists_genSibuya_proper_kernel`,
  `not_isProperDiscreteRenewalKernel_genSibuyaPMF_one_zero`,
  `not_isProperDiscreteRenewalKernel_genSibuyaPMF_one_two`,
  `not_isProperDiscreteRenewalKernel_genSibuyaPMF_zero`.
-/

public section

open Asymptotics Filter MeasureTheory Polynomial Topology
open scoped BigOperators Nat Topology

namespace ProbabilityTheory

/-! ### Private algebraic and Gamma helpers -/

private lemma natCast_pos_of_one_le {m : ℕ} (hm : 1 ≤ m) : (0 : ℝ) < (m : ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero (by omega)

private lemma ascPochhammer_eval_add (S : Type*) [CommSemiring S] (a : S) (n k : ℕ) :
    (ascPochhammer S (n + k)).eval a =
      (ascPochhammer S n).eval a * (ascPochhammer S k).eval (a + (n : S)) := by
  rw [← ascPochhammer_mul, eval_mul, eval_comp, eval_add, eval_X, eval_natCast]

private lemma ascPochhammer_eval_succ_left (S : Type*) [CommSemiring S] (a : S) (n : ℕ) :
    (ascPochhammer S (n + 1)).eval a = a * (ascPochhammer S n).eval (a + 1) := by
  rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]

private lemma ascPochhammer_eval_succ_right (S : Type*) [CommSemiring S] (a : S) (n : ℕ) :
    (ascPochhammer S (n + 1)).eval a = (ascPochhammer S n).eval a * (a + (n : S)) := by
  rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast]

private lemma ascPochhammer_eval_ofReal (x : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (x : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_eval_succ_right, ascPochhammer_eval_succ_right]; push_cast [ih]; rfl

private lemma ascPochhammer_eval_div_fac_eq_multichoose {K : Type*} [Field K] [CharZero K]
    (a : K) (n : ℕ) : (ascPochhammer K n).eval a / (n ! : K) = Ring.multichoose a n := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
  rw [nsmul_eq_mul, ascPochhammer_smeval_eq_eval] at h
  rw [div_eq_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero), mul_comm, h]

private lemma ascPochhammer_eval_neg_div_fac_eq_choose {K : Type*} [Field K] [CharZero K]
    (a : K) (n : ℕ) :
    (ascPochhammer K n).eval (-a) / (n ! : K) = (-1 : K) ^ n * Ring.choose a n := by
  have hfac : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [Ring.choose_eq_smul, smul_eq_mul, ← mul_assoc, div_eq_iff hfac,
    ← ascPochhammer_smeval_eq_eval, ascPochhammer_smeval_neg_eq_descPochhammer,
    Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow_natCast]
  push_cast; field_simp [hfac]

private lemma ascPochhammer_eval_eq_prod_range (S : Type*) [CommSemiring S] (a : S) (n : ℕ) :
    (ascPochhammer S n).eval a = ∏ r ∈ Finset.range n, (a + (r : S)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_eval_succ_right, ih, Finset.prod_range_succ]

private lemma ascPochhammer_ratio_eq_Gamma_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a b : ℕ) :
    (ascPochhammer ℝ a).eval x / (ascPochhammer ℝ b).eval y =
      (Real.Gamma y / Real.Gamma x) * (Real.Gamma (x + (a : ℝ)) / Real.Gamma (y + (b : ℝ))) := by
  have hx' : ∀ j : ℕ, x ≠ -(j : ℝ) := fun j ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hy' : ∀ j : ℕ, y ≠ -(j : ℝ) := fun j ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [← Real.Gamma_add_nat_div_Gamma_eq x hx', ← Real.Gamma_add_nat_div_Gamma_eq y hy']
  have hGx : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  have hGy : Real.Gamma y ≠ 0 := (Real.Gamma_pos_of_pos hy).ne'
  have hGyb : Real.Gamma (y + (b : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) b])).ne'
  field_simp [hGx, hGy, hGyb]

private lemma prod_ratio_eq_one_sub_div {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) (k : ℕ) :
    (∏ r ∈ Finset.range k, ((m : ℝ) - lam + (r : ℝ))) /
        (∏ r ∈ Finset.range k, ((m : ℝ) + (r : ℝ))) =
      ∏ r ∈ Finset.range k, (1 - lam / ((m : ℝ) + (r : ℝ))) := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hmr : (m : ℝ) + (r : ℝ) ≠ 0 := by
    linarith [natCast_pos_of_one_le hm, Nat.cast_nonneg (α := ℝ) r]
  field_simp [hmr]; ring

private lemma one_sub_ne_neg_nat_of_mem_Ioo {m : ℕ} {lam : ℝ}
    (hlo : (m : ℝ) - 1 < lam) (hhi : lam < (m : ℝ)) (k : ℕ) : 1 - lam ≠ -(k : ℝ) := by
  intro hk
  have hlam : lam = ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hm1 : 1 ≤ m := Nat.cast_pos.mp hm_pos
  have h1 : m - 1 < k + 1 := by rw [← @Nat.cast_lt ℝ, Nat.cast_sub hm1, Nat.cast_one]; linarith
  have h2 : k + 1 < m := by rw [← @Nat.cast_lt ℝ]; linarith
  omega

private lemma isEquivalent_Gamma_natCast_add_div (a b : ℝ) :
    (fun n : ℕ ↦ Real.Gamma ((n : ℝ) + a) / Real.Gamma ((n : ℝ) + b)) ~[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (a - b) := by
  have heq := (Real.isEquivalent_Gamma_natCast_add_one_add (a - 1)).div
    (Real.isEquivalent_Gamma_natCast_add_one_add (b - 1))
  refine (heq.congr_left ?_).congr_right ?_
  · exact Eventually.of_forall fun n ↦ by
      simp only [Pi.div_apply, show (n : ℝ) + 1 + (a - 1) = (n : ℝ) + a by ring,
        show (n : ℝ) + 1 + (b - 1) = (n : ℝ) + b by ring]
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hfac : ((n ! : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Pi.div_apply]
    rw [mul_div_mul_right _ _ hfac, ← Real.rpow_sub hn_pos, show (a - 1) - (b - 1) = a - b by ring]

/-! ### Section 1: Truncated alternating binomial polynomial $H_{m,\lambda}(u)$ -/

/-- Truncated alternating binomial polynomial
$H_{m,\lambda}(u) = \sum_{r=0}^{m-1} \frac{(-\lambda)_r}{r!} u^r$. -/
noncomputable def genSibuyaTruncPoly (m : ℕ) (lam u : ℝ) : ℝ :=
  ∑ r ∈ Finset.range m, ((ascPochhammer ℝ r).eval (-lam) / (r ! : ℝ)) * u ^ r

/-- Defining expansion of `ProbabilityTheory.genSibuyaTruncPoly`. -/
lemma genSibuyaTruncPoly_def (m : ℕ) (lam u : ℝ) :
    genSibuyaTruncPoly m lam u =
      ∑ r ∈ Finset.range m, ((ascPochhammer ℝ r).eval (-lam) / (r ! : ℝ)) * u ^ r := (rfl)

/-- Complex truncated alternating binomial polynomial
$H_{m,\lambda}(z) = \sum_{r=0}^{m-1} \frac{(-\lambda)_r}{r!} z^r$. -/
noncomputable def genSibuyaTruncPolyComplex (m : ℕ) (lam : ℝ) (z : ℂ) : ℂ :=
  ∑ r ∈ Finset.range m, ((ascPochhammer ℂ r).eval (-(lam : ℂ)) / (r ! : ℂ)) * z ^ r

/-- Defining expansion of `ProbabilityTheory.genSibuyaTruncPolyComplex`. -/
lemma genSibuyaTruncPolyComplex_def (m : ℕ) (lam : ℝ) (z : ℂ) :
    genSibuyaTruncPolyComplex m lam z =
      ∑ r ∈ Finset.range m, ((ascPochhammer ℂ r).eval (-(lam : ℂ)) / (r ! : ℂ)) * z ^ r := (rfl)

/-- Real-to-complex coercion compatibility for `ProbabilityTheory.genSibuyaTruncPoly`. -/
@[simp, grind =] lemma ofReal_genSibuyaTruncPoly (m : ℕ) (lam u : ℝ) :
    ((genSibuyaTruncPoly m lam u : ℝ) : ℂ) = genSibuyaTruncPolyComplex m lam (u : ℂ) := by
  rw [genSibuyaTruncPoly_def, genSibuyaTruncPolyComplex_def]; push_cast
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [show (-(lam : ℂ)) = ((-lam : ℝ) : ℂ) by push_cast; rfl, ← ascPochhammer_eval_ofReal]

/-- Binomial form: $H_{m,\lambda}(u) = \sum_{r=0}^{m-1} (-1)^r \binom{\lambda}{r} u^r$. -/
theorem genSibuyaTruncPoly_eq_sum_choose (m : ℕ) (lam u : ℝ) :
    genSibuyaTruncPoly m lam u =
      ∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * Ring.choose lam r * u ^ r := by
  rw [genSibuyaTruncPoly_def]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [ascPochhammer_eval_neg_div_fac_eq_choose]

/-- Complex binomial form: $H_{m,\lambda}(z) = \sum_{r=0}^{m-1} (-1)^r \binom{\lambda}{r} z^r$. -/
theorem genSibuyaTruncPolyComplex_eq_sum_choose (m : ℕ) (lam : ℝ) (z : ℂ) :
    genSibuyaTruncPolyComplex m lam z =
      ∑ r ∈ Finset.range m, (-1 : ℂ) ^ r * Ring.choose (lam : ℂ) r * z ^ r := by
  rw [genSibuyaTruncPolyComplex_def]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [ascPochhammer_eval_neg_div_fac_eq_choose]

/-- For $m = 0$, $H_{0,\lambda}(u) = 0$. -/
@[simp, grind =] lemma genSibuyaTruncPoly_zero (lam u : ℝ) : genSibuyaTruncPoly 0 lam u = 0 := by
  simp [genSibuyaTruncPoly_def]

/-- For $m = 1$, $H_{1,\lambda}(u) = 1$. -/
@[simp, grind =] lemma genSibuyaTruncPoly_one_left (lam u : ℝ) :
    genSibuyaTruncPoly 1 lam u = 1 := by simp [genSibuyaTruncPoly_def]

/-- For $m = 0$, $H_{0,\lambda}(z) = 0$ on $\mathbb{C}$. -/
@[simp, grind =] lemma genSibuyaTruncPolyComplex_zero (lam : ℝ) (z : ℂ) :
    genSibuyaTruncPolyComplex 0 lam z = 0 := by simp [genSibuyaTruncPolyComplex_def]

/-- For $m = 1$, $H_{1,\lambda}(z) = 1$ on $\mathbb{C}$. -/
@[simp, grind =] lemma genSibuyaTruncPolyComplex_one_left (lam : ℝ) (z : ℂ) :
    genSibuyaTruncPolyComplex 1 lam z = 1 := by simp [genSibuyaTruncPolyComplex_def]

/-- Degree step recursion $H_{m+1,\lambda}(u) = H_{m,\lambda}(u) + \frac{(-\lambda)_m}{m!} u^m$. -/
lemma genSibuyaTruncPoly_succ (m : ℕ) (lam u : ℝ) :
    genSibuyaTruncPoly (m + 1) lam u =
      genSibuyaTruncPoly m lam u + ((ascPochhammer ℝ m).eval (-lam) / (m ! : ℝ)) * u ^ m := by
  rw [genSibuyaTruncPoly_def, Finset.sum_range_succ, genSibuyaTruncPoly_def]

/-- Origin value $H_{m,\lambda}(0) = 1$ for every $m \ge 1$ and $\lambda \in \mathbb{R}$. -/
@[simp, grind =] lemma genSibuyaTruncPoly_eval_zero {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) :
    genSibuyaTruncPoly m lam 0 = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hm; clear hm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, genSibuyaTruncPoly_succ, ih,
      zero_pow (Nat.succ_ne_zero k), mul_zero, add_zero]

/-- Continuity of $u \mapsto H_{m,\lambda}(u)$ on $\mathbb{R}$. -/
theorem continuous_genSibuyaTruncPoly (m : ℕ) (lam : ℝ) :
    Continuous (genSibuyaTruncPoly m lam) := by
  rw [show genSibuyaTruncPoly m lam = fun u ↦
      ∑ r ∈ Finset.range m, ((ascPochhammer ℝ r).eval (-lam) / (r ! : ℝ)) * u ^ r from
    funext (genSibuyaTruncPoly_def m lam)]
  fun_prop

/-- Continuity of $z \mapsto H_{m,\lambda}(z)$ on $\mathbb{C}$. -/
theorem continuous_genSibuyaTruncPolyComplex (m : ℕ) (lam : ℝ) :
    Continuous (genSibuyaTruncPolyComplex m lam) := by
  rw [show genSibuyaTruncPolyComplex m lam = fun z ↦
      ∑ r ∈ Finset.range m, ((ascPochhammer ℂ r).eval (-(lam : ℂ)) / (r ! : ℂ)) * z ^ r from
    funext (genSibuyaTruncPolyComplex_def m lam)]
  fun_prop

/-- Ascending Pochhammer evaluation at $u = 1$: for $m \ge 1$ and $\lambda \in \mathbb{R}$,
$H_{m,\lambda}(1) = (1 - \lambda)_{m-1} / (m - 1)!$. -/
theorem genSibuyaTruncPoly_at_one {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) :
    genSibuyaTruncPoly m lam 1 =
      (ascPochhammer ℝ (m - 1)).eval (1 - lam) / ((m - 1)! : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hm; clear hm; rw [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, genSibuyaTruncPoly_succ, ih, one_pow, mul_one,
      ascPochhammer_eval_succ_left, show -lam + 1 = 1 - lam by ring,
      ascPochhammer_eval_succ_right, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hfac : (k ! : ℝ) ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hfac, hk1]; ring

/-- Alternating binomial form at $u = 1$:
$H_{m,\lambda}(1) = (-1)^{m-1}\binom{\lambda - 1}{m - 1}$. -/
theorem genSibuyaTruncPoly_at_one_eq_choose {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) :
    genSibuyaTruncPoly m lam 1 = (-1 : ℝ) ^ (m - 1) * Ring.choose (lam - 1) (m - 1) := by
  rw [genSibuyaTruncPoly_at_one hm lam, show (1 - lam : ℝ) = -(lam - 1) by ring,
    ascPochhammer_eval_neg_div_fac_eq_choose]

/-- Gamma-ratio form at $u = 1$: for $m \ge 1$ and $1 - \lambda \notin -\mathbb{N}$,
$H_{m,\lambda}(1) = \frac{\Gamma(m - \lambda)}{\Gamma(1 - \lambda)\Gamma(m)}$. -/
theorem genSibuyaTruncPoly_at_one_eq_gamma {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (h : ∀ k : ℕ, 1 - lam ≠ -(k : ℝ)) :
    genSibuyaTruncPoly m lam 1 =
      Real.Gamma ((m : ℝ) - lam) / (Real.Gamma (1 - lam) * Real.Gamma (m : ℝ)) := by
  rw [genSibuyaTruncPoly_at_one hm lam, ← Real.Gamma_add_nat_div_Gamma_eq (1 - lam) h,
    Nat.cast_sub hm, Nat.cast_one, show (1 - lam) + ((m : ℝ) - 1) = (m : ℝ) - lam by ring, div_div]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hm
  rw [Nat.add_sub_cancel, Nat.cast_succ, Real.Gamma_nat_eq_factorial]

/-- Gamma-ratio form of $H_{m,\lambda}(1)$ in the window $m - 1 < \lambda < m$. -/
theorem genSibuyaTruncPoly_at_one_eq_gamma_of_mem_Ioo {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlo : (m : ℝ) - 1 < lam) (hhi : lam < (m : ℝ)) :
    genSibuyaTruncPoly m lam 1 =
      Real.Gamma ((m : ℝ) - lam) / (Real.Gamma (1 - lam) * Real.Gamma (m : ℝ)) :=
  genSibuyaTruncPoly_at_one_eq_gamma hm (one_sub_ne_neg_nat_of_mem_Ioo hlo hhi)

/-- Sign law at $u = 1$: for $m \ge 1$ and $\lambda > m - 1$, $(-1)^{m-1} H_{m,\lambda}(1) > 0$. -/
theorem neg_one_pow_mul_genSibuyaTruncPoly_at_one_pos {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlo : (m : ℝ) - 1 < lam) :
    0 < (-1 : ℝ) ^ (m - 1) * genSibuyaTruncPoly m lam 1 := by
  rw [genSibuyaTruncPoly_at_one hm lam, ascPochhammer_eval_eq_prod_range, ← mul_div_assoc]
  refine div_pos ?_ (by positivity)
  have hprod : (-1 : ℝ) ^ (m - 1) * ∏ r ∈ Finset.range (m - 1), (1 - lam + (r : ℝ)) =
      ∏ r ∈ Finset.range (m - 1), (lam - 1 - (r : ℝ)) := by
    rw [show (-1 : ℝ) ^ (m - 1) = ∏ _r ∈ Finset.range (m - 1), (-1 : ℝ) by
      simp [Finset.prod_const], ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦ by ring
  rw [hprod]
  refine Finset.prod_pos fun r hr ↦ ?_
  have hr_le : ((r + 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast Finset.mem_range.mp hr
  rw [Nat.cast_sub hm, Nat.cast_one] at hr_le; push_cast at hr_le; linarith

/-- Nonvanishing of $H_{m,\lambda}(1)$ for every $m \ge 1$ and $\lambda > m - 1$. -/
theorem genSibuyaTruncPoly_at_one_ne_zero {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlo : (m : ℝ) - 1 < lam) : genSibuyaTruncPoly m lam 1 ≠ 0 := by
  intro h0; have h := neg_one_pow_mul_genSibuyaTruncPoly_at_one_pos hm hlo
  rw [h0, mul_zero] at h; exact lt_irrefl 0 h

/-- First derivative $\frac{d}{du} H_{m,\lambda}(u) = -\lambda H_{m-1,\lambda-1}(u)$. -/
theorem hasDerivAt_genSibuyaTruncPoly (m : ℕ) (lam u : ℝ) :
    HasDerivAt (genSibuyaTruncPoly m lam)
      ((-lam) * genSibuyaTruncPoly (m - 1) (lam - 1) u) u := by
  rw [show genSibuyaTruncPoly m lam = fun w ↦
      ∑ r ∈ Finset.range m, ((ascPochhammer ℝ r).eval (-lam) / (r ! : ℝ)) * w ^ r from
    funext (genSibuyaTruncPoly_def m lam)]
  refine (HasDerivAt.fun_sum fun r _ ↦ (hasDerivAt_pow r u).const_mul _).congr_deriv ?_
  cases m with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel, Finset.sum_range_succ', Nat.cast_zero, zero_mul, mul_zero, add_zero,
      genSibuyaTruncPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Nat.add_sub_cancel, ascPochhammer_eval_succ_left, Nat.factorial_succ, Nat.cast_mul,
      show -lam + 1 = -(lam - 1) by ring]
    have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : (r ! : ℝ) ≠ 0 := by positivity
    field_simp [hr1, hfac]

/-- Derivative evaluation of `ProbabilityTheory.genSibuyaTruncPoly`. -/
@[simp, grind =] theorem deriv_genSibuyaTruncPoly (m : ℕ) (lam u : ℝ) :
    deriv (genSibuyaTruncPoly m lam) u = (-lam) * genSibuyaTruncPoly (m - 1) (lam - 1) u :=
  (hasDerivAt_genSibuyaTruncPoly m lam u).deriv

/-- Iterated derivative identity:
$\frac{d^\ell}{du^\ell} H_{m,\lambda}(u) = (-\lambda)_\ell H_{m-\ell,\lambda-\ell}(u)$. -/
theorem iteratedDeriv_genSibuyaTruncPoly (m l : ℕ) (lam u : ℝ) :
    iteratedDeriv l (genSibuyaTruncPoly m lam) u =
      (ascPochhammer ℝ l).eval (-lam) * genSibuyaTruncPoly (m - l) (lam - (l : ℝ)) u := by
  induction l generalizing u with
  | zero => simp
  | succ l ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv l (genSibuyaTruncPoly m lam) =
        fun w ↦ (ascPochhammer ℝ l).eval (-lam) *
          genSibuyaTruncPoly (m - l) (lam - (l : ℝ)) w from funext ih,
      ((hasDerivAt_genSibuyaTruncPoly (m - l) (lam - (l : ℝ)) u).const_mul _).deriv,
      Nat.sub_sub, ascPochhammer_eval_succ_right, Nat.cast_succ,
      show lam - (l : ℝ) - 1 = lam - ((l : ℝ) + 1) by ring]
    ring

/-- Higher-order vanishing: $\frac{d^\ell}{du^\ell} H_{m,\lambda}(u) = 0$ for all $\ell \ge m$. -/
theorem iteratedDeriv_genSibuyaTruncPoly_of_ge {m l : ℕ} (hl : m ≤ l) (lam u : ℝ) :
    iteratedDeriv l (genSibuyaTruncPoly m lam) u = 0 := by
  rw [iteratedDeriv_genSibuyaTruncPoly, Nat.sub_eq_zero_of_le hl, genSibuyaTruncPoly_zero,
    mul_zero]

/-- Normalized first derivative at $u = 1$: for $m \ge 1$, $\lambda > m - 1$, and $\lambda \ne 1$,
$H_{m,\lambda}'(1) / H_{m,\lambda}(1) = \lambda (m - 1) / (\lambda - 1)$. -/
theorem deriv_genSibuyaTruncPoly_one_div {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlo : (m : ℝ) - 1 < lam) (hlam1 : lam ≠ 1) :
    deriv (genSibuyaTruncPoly m lam) 1 / genSibuyaTruncPoly m lam 1 =
      lam * ((m : ℝ) - 1) / (lam - 1) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp [sub_self]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_one.mpr (by omega : 1 ≤ m - 1)
    rw [deriv_genSibuyaTruncPoly, genSibuyaTruncPoly_at_one (by omega) (lam - 1),
      genSibuyaTruncPoly_at_one hm lam, show (1 - (lam - 1) : ℝ) = (1 - lam) + 1 by ring,
      hk, Nat.add_sub_cancel, ascPochhammer_eval_succ_left, Nat.factorial_succ, Nat.cast_mul,
      show ((m : ℝ) - 1) = ((k + 1 : ℕ) : ℝ) by rw [← Nat.cast_one, ← Nat.cast_sub hm, hk]]
    have hne := genSibuyaTruncPoly_at_one_ne_zero hm hlo
    rw [genSibuyaTruncPoly_at_one hm lam, hk, ascPochhammer_eval_succ_left] at hne
    have hpoch_ne : (ascPochhammer ℝ k).eval (1 - lam + 1) ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hlam_sub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
    have h1_sub : 1 - lam ≠ 0 := fun h0 ↦ hlam1 (by linarith)
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : (k ! : ℝ) ≠ 0 := by positivity
    field_simp [hpoch_ne, hlam_sub, h1_sub, hk1, hfac]; ring

/-- Taylor expansion about $u = 1$:
$H_{m,\lambda}(u) = \sum_{\ell=0}^{m-1} \frac{(u - 1)^\ell}{\ell!} H_{m,\lambda}^{(\ell)}(1)$. -/
theorem genSibuyaTruncPoly_eq_sum_taylor_one (m : ℕ) (lam u : ℝ) :
    genSibuyaTruncPoly m lam u =
      ∑ l ∈ Finset.range m,
        ((u - 1) ^ l / (l ! : ℝ)) * iteratedDeriv l (genSibuyaTruncPoly m lam) 1 := by
  induction m generalizing lam u with
  | zero => simp
  | succ m ih =>
    let g : ℝ → ℝ := fun w ↦ ∑ l ∈ Finset.range (m + 1),
      ((w - 1) ^ l / (l ! : ℝ)) * iteratedDeriv l (genSibuyaTruncPoly (m + 1) lam) 1
    have hg_one : g 1 = genSibuyaTruncPoly (m + 1) lam 1 := by
      simp only [g, Finset.sum_range_succ', sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, iteratedDeriv_zero, one_mul]
      rw [Finset.sum_eq_zero fun l _ ↦ by
        rw [zero_pow (Nat.succ_ne_zero l), zero_div, zero_mul], zero_add]
    have hdiff : ∀ w : ℝ, HasDerivAt (fun x ↦ genSibuyaTruncPoly (m + 1) lam x - g x) 0 w := by
      intro w
      have hg_deriv : HasDerivAt g ((-lam) * genSibuyaTruncPoly m (lam - 1) w) w := by
        refine (HasDerivAt.fun_sum fun l _ ↦
          (((by simpa using ((hasDerivAt_id w).sub_const 1).fun_pow l :
            HasDerivAt (fun x : ℝ ↦ (x - 1) ^ l) _ w).div_const (l ! : ℝ)).mul_const _))
          |>.congr_deriv ?_
        rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, zero_div, zero_mul, add_zero,
          ih (lam - 1) w, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Nat.add_sub_cancel, iteratedDeriv_genSibuyaTruncPoly, iteratedDeriv_genSibuyaTruncPoly,
          ascPochhammer_eval_succ_left, Nat.factorial_succ, Nat.cast_mul,
          show -lam + 1 = -(lam - 1) by ring, show m + 1 - (l + 1) = m - l by omega,
          show lam - ((l + 1 : ℕ) : ℝ) = lam - 1 - (l : ℝ) by push_cast; ring]
        have hl1 : ((l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hfac : (l ! : ℝ) ≠ 0 := by positivity
        field_simp [hl1, hfac]
      have hH := hasDerivAt_genSibuyaTruncPoly (m + 1) lam w
      rw [Nat.add_sub_cancel] at hH
      simpa only [sub_self] using hH.fun_sub hg_deriv
    have hc := is_const_of_deriv_eq_zero (fun w ↦ (hdiff w).differentiableAt)
      (fun w ↦ (hdiff w).deriv) u 1
    rw [hg_one, sub_self, sub_eq_zero] at hc; exact hc

/-- $(1 - u)$-expansion of $H_{m,\lambda}(u)$ in binomial and ascending Pochhammer form:
$\sum_{\ell=0}^{m-1} \binom{\lambda}{\ell} \frac{(1 + \ell - \lambda)_{m-1-\ell}}{(m-1-\ell)!}
(1 - u)^\ell$. -/
theorem genSibuyaTruncPoly_eq_sum_one_sub (m : ℕ) (lam u : ℝ) :
    genSibuyaTruncPoly m lam u =
      ∑ l ∈ Finset.range m,
        Ring.choose lam l *
          ((ascPochhammer ℝ (m - 1 - l)).eval (1 + (l : ℝ) - lam) / ((m - 1 - l)! : ℝ)) *
          (1 - u) ^ l := by
  rw [genSibuyaTruncPoly_eq_sum_taylor_one m lam u]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlm : l < m := Finset.mem_range.mp hl
  have hpow : (-1 : ℝ) ^ l * (u - 1) ^ l = (1 - u) ^ l := by rw [← mul_pow]; congr 1; ring
  have hc := ascPochhammer_eval_neg_div_fac_eq_choose lam l
  have hfac : (l ! : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hfac] at hc
  rw [iteratedDeriv_genSibuyaTruncPoly, genSibuyaTruncPoly_at_one (by omega) (lam - (l : ℝ)),
    show m - l - 1 = m - 1 - l by omega, show (1 - (lam - (l : ℝ)) : ℝ) = 1 + (l : ℝ) - lam by ring,
    ← hpow]
  field_simp [hfac]; rw [hc]; ring

/-- Gamma form of the $(1 - u)$-expansion of $H_{m,\lambda}(u)$ when
$1 - \lambda \notin -\mathbb{N}$. -/
theorem genSibuyaTruncPoly_eq_sum_one_sub_gamma (m : ℕ) {lam : ℝ}
    (h : ∀ k : ℕ, 1 - lam ≠ -(k : ℝ)) (u : ℝ) :
    genSibuyaTruncPoly m lam u =
      Real.Gamma ((m : ℝ) - lam) *
        ∑ l ∈ Finset.range m,
          Ring.choose lam l *
            ((1 - u) ^ l / (Real.Gamma (1 + (l : ℝ) - lam) * Real.Gamma ((m - l : ℕ) : ℝ))) := by
  rw [genSibuyaTruncPoly_eq_sum_one_sub m lam u, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlm : l < m := Finset.mem_range.mp hl
  have hG := Real.Gamma_add_nat_div_Gamma_eq (n := m - 1 - l) (1 + (l : ℝ) - lam)
    fun k heq ↦ h (k + l) (by push_cast; linarith)
  rw [show 1 + (l : ℝ) - lam + ((m - 1 - l : ℕ) : ℝ) = (m : ℝ) - lam by
    rw [Nat.cast_sub (by omega : l ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring]
    at hG
  have hGfac : Real.Gamma ((m - l : ℕ) : ℝ) = ((m - 1 - l)! : ℝ) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_one.mpr (by omega : 1 ≤ m - l)
    rw [hk, Nat.cast_succ, Real.Gamma_nat_eq_factorial, show m - 1 - l = k by omega]
  rw [← hG, hGfac]; ring

/-- Normalized $(1 - u)$-expansion for $m \ge 1$ and $\lambda > m - 1$:
$H_{m,\lambda}(u) / H_{m,\lambda}(1) =
1 + \sum_{\ell=1}^{m-1} \binom{\lambda}{\ell} \frac{(m-\ell)_\ell}{(1-\lambda)_\ell} (1-u)^\ell$. -/
theorem div_genSibuyaTruncPoly_at_one_eq_sum_one_sub {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlo : (m : ℝ) - 1 < lam) (u : ℝ) :
    genSibuyaTruncPoly m lam u / genSibuyaTruncPoly m lam 1 =
      1 + ∑ l ∈ Finset.Ico 1 m,
        Ring.choose lam l *
          ((ascPochhammer ℝ l).eval ((m - l : ℕ) : ℝ) / (ascPochhammer ℝ l).eval (1 - lam)) *
          (1 - u) ^ l := by
  have hH_ne := genSibuyaTruncPoly_at_one_ne_zero hm hlo
  rw [genSibuyaTruncPoly_eq_sum_one_sub m lam u, Finset.sum_div]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hm
  rw [show Finset.range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) by
    ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp)]
  have hH1 := genSibuyaTruncPoly_at_one (Nat.le_add_left 1 k) lam; rw [Nat.add_sub_cancel] at hH1
  congr 1
  · rw [Ring.choose_zero_right, one_mul, Nat.add_sub_cancel, Nat.sub_zero, Nat.cast_zero, add_zero,
      pow_zero, mul_one, ← hH1, div_self hH_ne]
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlm : l ≤ k := by have := (Finset.mem_Ico.mp hl).2; omega
    have hsp : (ascPochhammer ℝ k).eval (1 - lam) =
        (ascPochhammer ℝ l).eval (1 - lam) *
          (ascPochhammer ℝ (k - l)).eval (1 + (l : ℝ) - lam) := by
      have h := ascPochhammer_eval_add ℝ (1 - lam) l (k - l)
      rwa [Nat.add_sub_of_le hlm, show (1 - lam : ℝ) + (l : ℝ) = 1 + (l : ℝ) - lam by ring] at h
    have hsf : ((k - l)! : ℝ) * (ascPochhammer ℝ l).eval ((k + 1 - l : ℕ) : ℝ) = (k ! : ℝ) := by
      have h := factorial_mul_ascPochhammer ℝ (k - l) l; rw [Nat.sub_add_cancel hlm] at h
      rwa [show ((k - l : ℕ) : ℝ) + 1 = ((k + 1 - l : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : l ≤ k + 1), Nat.cast_sub hlm, Nat.cast_add, Nat.cast_one]
        ring] at h
    have hp : (ascPochhammer ℝ k).eval (1 - lam) ≠ 0 :=
      fun h0 ↦ hH_ne (by rw [hH1, h0, zero_div])
    have hl_ne : (ascPochhammer ℝ l).eval (1 - lam) ≠ 0 :=
      fun h0 ↦ hp (by rw [hsp, h0, zero_mul])
    have hkl_ne : (ascPochhammer ℝ (k - l)).eval (1 + (l : ℝ) - lam) ≠ 0 :=
      fun h0 ↦ hp (by rw [hsp, h0, mul_zero])
    have hfac1 : ((k - l)! : ℝ) ≠ 0 := by positivity
    have hfac2 : (k ! : ℝ) ≠ 0 := by positivity
    rw [hH1, Nat.add_sub_cancel, hsp, ← hsf]; field_simp [hl_ne, hkl_ne, hfac1, hfac2]

/-! ### Section 2: Generalized Sibuya PMF, measure, renewal kernel, survival, and hazard -/

/-- Generalized Sibuya probability mass function: $\psi_{m,\lambda}(0) = 0$ and
$\psi_{m,\lambda}(t + 1) = \lambda (m - \lambda)_t / (m)_{t + 1}$. -/
noncomputable def genSibuyaPMF (m : ℕ) (lam : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 =>
    lam * (ascPochhammer ℝ t).eval ((m : ℝ) - lam) / (ascPochhammer ℝ (t + 1)).eval (m : ℝ)

/-- Evaluation of `ProbabilityTheory.genSibuyaPMF` at $0$. -/
@[simp, grind =] lemma genSibuyaPMF_zero (m : ℕ) (lam : ℝ) : genSibuyaPMF m lam 0 = 0 := (rfl)

/-- Evaluation of `ProbabilityTheory.genSibuyaPMF` at $t + 1$. -/
@[simp, grind =] lemma genSibuyaPMF_succ (m : ℕ) (lam : ℝ) (t : ℕ) :
    genSibuyaPMF m lam (t + 1) =
      lam * (ascPochhammer ℝ t).eval ((m : ℝ) - lam) /
        (ascPochhammer ℝ (t + 1)).eval (m : ℝ) := (rfl)

/-- Evaluation of `ProbabilityTheory.genSibuyaPMF` at $1$: $\psi_{m,\lambda}(1) = \lambda / m$. -/
@[grind =] lemma genSibuyaPMF_one (m : ℕ) (lam : ℝ) :
    genSibuyaPMF m lam 1 = lam / (m : ℝ) := by simp [genSibuyaPMF_succ]

/-- The generalized Sibuya atomic measure on $\mathbb{N}$. -/
noncomputable def genSibuyaMeasure (m : ℕ) (lam : ℝ) : Measure ℕ :=
  discreteRenewalMeasure (genSibuyaPMF m lam)

/-- Unfolding formula for `ProbabilityTheory.genSibuyaMeasure`. -/
lemma genSibuyaMeasure_def (m : ℕ) (lam : ℝ) :
    genSibuyaMeasure m lam = discreteRenewalMeasure (genSibuyaPMF m lam) := (rfl)

/-- Singleton mass of `ProbabilityTheory.genSibuyaMeasure` in $[0, \infty]$. -/
@[simp, grind =] lemma genSibuyaMeasure_singleton (m : ℕ) (lam : ℝ) (t : ℕ) :
    genSibuyaMeasure m lam {t} = ENNReal.ofReal (genSibuyaPMF m lam t) := by
  rw [genSibuyaMeasure_def, discreteRenewalMeasure_singleton]

/-- Nonnegativity of `ProbabilityTheory.genSibuyaPMF` for $m \ge 1$ and $0 \le \lambda \le m$. -/
theorem genSibuyaPMF_nonneg {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ (m : ℝ)) (t : ℕ) : 0 ≤ genSibuyaPMF m lam t := by
  cases t with
  | zero => simp
  | succ k =>
    rw [genSibuyaPMF_succ]
    refine div_nonneg (mul_nonneg hlam0 ?_)
      (ascPochhammer_pos (k + 1) _ (natCast_pos_of_one_le hm)).le
    rw [ascPochhammer_eval_eq_prod_range]
    exact Finset.prod_nonneg fun r _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) r]

/-- Strict positivity of `ProbabilityTheory.genSibuyaPMF` for $m \ge 1$, $0 < \lambda < m$, and
$t \ge 1$. -/
theorem genSibuyaPMF_pos {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : lam < (m : ℝ)) {t : ℕ} (ht : 1 ≤ t) : 0 < genSibuyaPMF m lam t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr ht
  rw [genSibuyaPMF_succ]
  exact div_pos (mul_pos hlam0 (ascPochhammer_pos k _ (sub_pos.mpr hlam)))
    (ascPochhammer_pos (k + 1) _ (natCast_pos_of_one_le hm))

/-- Degenerate boundary $\lambda = m$: for $m \ge 1$, $\psi_{m,m}(t) = \mathbf{1}_{\{t = 1\}}$. -/
theorem genSibuyaPMF_self {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    genSibuyaPMF m (m : ℝ) t = if t = 1 then 1 else 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := (natCast_pos_of_one_le hm).ne'
  rcases t with _ | _ | k
  · simp
  · simp [hm_ne]
  · simp [genSibuyaPMF_succ, sub_self, ascPochhammer_ne_zero_eval_zero ℝ (Nat.succ_ne_zero k)]

/-- At $\lambda = m$ ($m \ge 1$), `genSibuyaMeasure m m` is the Dirac mass $\delta_1$. -/
theorem genSibuyaMeasure_self {m : ℕ} (hm : 1 ≤ m) :
    genSibuyaMeasure m (m : ℝ) = Measure.dirac 1 := by
  refine Measure.ext_of_singleton fun t ↦ ?_
  rw [genSibuyaMeasure_singleton, genSibuyaPMF_self hm t,
    Measure.dirac_apply' _ (measurableSet_singleton t)]
  split_ifs with h
  · subst h; simp
  · simp [Set.mem_singleton_iff, Ne.symm h]

/-- Classical Sibuya specialization ($m = 1$):
$\psi_{1,\lambda}(t + 1) = \lambda (1 - \lambda)_t / (t + 1)!$. -/
theorem genSibuyaPMF_one_left (lam : ℝ) (t : ℕ) :
    genSibuyaPMF 1 lam (t + 1) =
      lam * (ascPochhammer ℝ t).eval (1 - lam) / ((t + 1)! : ℝ) := by
  rw [genSibuyaPMF_succ, Nat.cast_one, ascPochhammer_eval_one]

/-- Classical Sibuya ($m = 1$) in binomial form:
$\psi_{1,\lambda}(t + 1) = (-1)^t \binom{\lambda}{t + 1}$. -/
theorem genSibuyaPMF_one_left_eq_choose (lam : ℝ) (t : ℕ) :
    genSibuyaPMF 1 lam (t + 1) = (-1 : ℝ) ^ t * Ring.choose lam (t + 1) := by
  rw [genSibuyaPMF_one_left]
  have h := ascPochhammer_eval_neg_div_fac_eq_choose lam (t + 1)
  rw [ascPochhammer_eval_succ_left, show -lam + 1 = 1 - lam by ring,
    pow_succ, show (-1 : ℝ) ^ t * -1 = -((-1 : ℝ) ^ t) by ring, neg_mul, neg_mul, neg_div] at h
  linarith

/-- Product factorization for $m \ge 1$, $t \ge 1$:
$\psi_{m,\lambda}(t) = \frac{\lambda}{m + t - 1} \prod_{r=0}^{t-2} (1 - \lambda / (m + r))$. -/
theorem genSibuyaPMF_eq_prod {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) (lam : ℝ) :
    genSibuyaPMF m lam t =
      (lam / ((m : ℝ) + (t : ℝ) - 1)) *
        ∏ r ∈ Finset.range (t - 1), (1 - lam / ((m : ℝ) + (r : ℝ))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr ht
  rw [Nat.add_sub_cancel, genSibuyaPMF_succ, ascPochhammer_eval_succ_right,
    ascPochhammer_eval_eq_prod_range, ascPochhammer_eval_eq_prod_range,
    show (m : ℝ) + ((k + 1 : ℕ) : ℝ) - 1 = (m : ℝ) + (k : ℝ) by push_cast; ring,
    ← prod_ratio_eq_one_sub_div hm lam k]
  have h1 : (∏ r ∈ Finset.range k, ((m : ℝ) + (r : ℝ))) ≠ 0 :=
    (Finset.prod_pos fun r _ ↦ by
      linarith [natCast_pos_of_one_le hm, Nat.cast_nonneg (α := ℝ) r]).ne'
  have h2 : (m : ℝ) + (k : ℝ) ≠ 0 := by
    linarith [natCast_pos_of_one_le hm, Nat.cast_nonneg (α := ℝ) k]
  field_simp [h1, h2]

/-- Gamma-function representation for $m \ge 1$, $\lambda < m$, and $t \ge 1$:
$\psi_{m,\lambda}(t) = \frac{\lambda \Gamma(m)}{\Gamma(m - \lambda)}
\frac{\Gamma(m - \lambda + t - 1)}{\Gamma(m + t)}$. -/
theorem genSibuyaPMF_eq_gamma {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : lam < (m : ℝ))
    {t : ℕ} (ht : 1 ≤ t) :
    genSibuyaPMF m lam t =
      (lam * Real.Gamma (m : ℝ) / Real.Gamma ((m : ℝ) - lam)) *
        (Real.Gamma ((m : ℝ) - lam + (t : ℝ) - 1) / Real.Gamma ((m : ℝ) + (t : ℝ))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr ht
  rw [genSibuyaPMF_succ, mul_div_assoc,
    ascPochhammer_ratio_eq_Gamma_div (sub_pos.mpr hlam) (natCast_pos_of_one_le hm) k (k + 1),
    show (m : ℝ) - lam + ((k + 1 : ℕ) : ℝ) - 1 = (m : ℝ) - lam + (k : ℝ) by push_cast; ring]
  ring

/-- Unnormalized algebraic bridge between $H_{m,\lambda}(1)$, $\psi_{m,\lambda}(k + 1)$, and the
$(k + m)$-th binomial coefficient of $(1 - u)^\lambda$, valid for all $m \ge 1$ and
$\lambda \in \mathbb{R}$. -/
theorem genSibuyaTruncPoly_at_one_mul_genSibuyaPMF {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) (k : ℕ) :
    genSibuyaTruncPoly m lam 1 * genSibuyaPMF m lam (k + 1) =
      -((ascPochhammer ℝ (k + m)).eval (-lam) / ((k + m)! : ℝ)) := by
  rw [genSibuyaTruncPoly_at_one hm lam, genSibuyaPMF_succ]
  have hsp : (ascPochhammer ℝ (k + m)).eval (-lam) =
      (-lam) * (ascPochhammer ℝ (m - 1)).eval (1 - lam) *
        (ascPochhammer ℝ k).eval ((m : ℝ) - lam) := by
    rw [show k + m = 1 + (m - 1) + k by omega, ascPochhammer_eval_add, ascPochhammer_eval_add,
      ascPochhammer_one, eval_X, Nat.cast_one, show (-lam : ℝ) + 1 = 1 - lam by ring,
      Nat.cast_add, Nat.cast_one, Nat.cast_sub hm, Nat.cast_one,
      show -lam + (1 + ((m : ℝ) - 1)) = (m : ℝ) - lam by ring]
  have hsf : (((m - 1)! : ℕ) : ℝ) * (ascPochhammer ℝ (k + 1)).eval (m : ℝ) = ((k + m)! : ℝ) := by
    have h := factorial_mul_ascPochhammer ℝ (m - 1) (k + 1)
    rwa [show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by rw [Nat.cast_sub hm, Nat.cast_one]; ring,
      show m - 1 + (k + 1) = k + m by omega] at h
  have h1 : (((m - 1)! : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : (ascPochhammer ℝ (k + 1)).eval (m : ℝ) ≠ 0 :=
    (ascPochhammer_pos (k + 1) _ (natCast_pos_of_one_le hm)).ne'
  rw [hsp, ← hsf]; field_simp [h1, h2]

/-- Alternating binomial representation for $m \ge 1$, $\lambda > m - 1$, and $t \ge 1$:
$\psi_{m,\lambda}(t) = (H_{m,\lambda}(1))^{-1} (-1)^{t + m} \binom{\lambda}{t + m - 1}$. -/
theorem genSibuyaPMF_eq_choose {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlo : (m : ℝ) - 1 < lam)
    {t : ℕ} (ht : 1 ≤ t) :
    genSibuyaPMF m lam t =
      (genSibuyaTruncPoly m lam 1)⁻¹ * ((-1 : ℝ) ^ (t + m) * Ring.choose lam (t + m - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr ht
  have hmul := genSibuyaTruncPoly_at_one_mul_genSibuyaPMF hm lam k
  rw [ascPochhammer_eval_neg_div_fac_eq_choose] at hmul
  have hpow : (-1 : ℝ) ^ (k + 1 + m) = -((-1 : ℝ) ^ (k + m)) := by
    rw [show k + 1 + m = (k + m) + 1 by omega, pow_succ]; ring
  rw [show k + 1 + m - 1 = k + m by omega, hpow, neg_mul, ← hmul,
    inv_mul_cancel_left₀ (genSibuyaTruncPoly_at_one_ne_zero hm hlo)]

/-- Telescoping partial sum: for all $m \ge 1$, $\lambda \in \mathbb{R}$, and $N \in \mathbb{N}$,
$\sum_{r=1}^N \psi_{m,\lambda}(r) = 1 - (m - \lambda)_N / (m)_N$. -/
theorem sum_Icc_genSibuyaPMF {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) (N : ℕ) :
    ∑ r ∈ Finset.Icc 1 N, genSibuyaPMF m lam r =
      1 - (ascPochhammer ℝ N).eval ((m : ℝ) - lam) / (ascPochhammer ℝ N).eval (m : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), ih, genSibuyaPMF_succ,
      ascPochhammer_eval_succ_right ℝ ((m : ℝ) - lam) N,
      ascPochhammer_eval_succ_right ℝ (m : ℝ) N]
    have h1 : (ascPochhammer ℝ N).eval (m : ℝ) ≠ 0 :=
      (ascPochhammer_pos N _ (natCast_pos_of_one_le hm)).ne'
    have h2 : (m : ℝ) + (N : ℝ) ≠ 0 := by
      linarith [natCast_pos_of_one_le hm, Nat.cast_nonneg (α := ℝ) N]
    field_simp [h1, h2]; ring

private lemma tendsto_pochhammer_ratio_zero {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam ≤ (m : ℝ)) :
    Tendsto (fun N : ℕ ↦
        (ascPochhammer ℝ N).eval ((m : ℝ) - lam) / (ascPochhammer ℝ N).eval (m : ℝ))
      atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hlam with rfl | hlt
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [sub_self, ascPochhammer_ne_zero_eval_zero ℝ (Nat.ne_of_gt (by omega)), zero_div]
  · have hlim := (Real.tendsto_Gamma_natCast_add_div_Gamma_natCast_add_atTop (a := (m : ℝ) - lam)
      (b := (m : ℝ)) (by linarith)).const_mul (Real.Gamma (m : ℝ) / Real.Gamma ((m : ℝ) - lam))
    rw [mul_zero] at hlim
    refine hlim.congr fun N ↦ ?_
    rw [ascPochhammer_ratio_eq_Gamma_div (sub_pos.mpr hlt) (natCast_pos_of_one_le hm) N N,
      add_comm (N : ℝ) ((m : ℝ) - lam), add_comm (N : ℝ) (m : ℝ)]

/-- Total mass unity: for $m \ge 1$ and $0 < \lambda \le m$,
$\sum_{t=0}^\infty \psi_{m,\lambda}(t) = 1$. -/
theorem hasSum_genSibuyaPMF {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : lam ≤ (m : ℝ)) : HasSum (genSibuyaPMF m lam) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (genSibuyaPMF_nonneg hm hlam0.le hlam)]
  have hlim : Tendsto (fun N : ℕ ↦
      1 - (ascPochhammer ℝ N).eval ((m : ℝ) - lam) / (ascPochhammer ℝ N).eval (m : ℝ))
      atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub (tendsto_pochhammer_ratio_zero hm hlam0 hlam)
  rw [sub_zero] at hlim
  refine (hlim.comp (tendsto_sub_atTop_nat 1)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hN
  rw [Function.comp_apply, Nat.add_sub_cancel, ← sum_Icc_genSibuyaPMF hm lam k,
    show Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp), genSibuyaPMF_zero, zero_add]

/-- For $m \ge 1$ and $0 < \lambda \le m$, `genSibuyaPMF m lam` is a proper discrete renewal
kernel. -/
theorem isProperDiscreteRenewalKernel_genSibuyaPMF {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam ≤ (m : ℝ)) :
    IsProperDiscreteRenewalKernel (genSibuyaPMF m lam) := by
  have hsum := hasSum_genSibuyaPMF hm hlam0 hlam
  exact isProperDiscreteRenewalKernel_iff.mpr
    ⟨isDiscreteRenewalKernel_iff.mpr ⟨genSibuyaPMF_zero m lam,
      genSibuyaPMF_nonneg hm hlam0.le hlam, hsum.summable, hsum.tsum_eq.le⟩, hsum.tsum_eq⟩

/-- For $m \ge 1$ and $0 < \lambda \le m$, `genSibuyaMeasure m lam` is a probability measure. -/
theorem isProbabilityMeasure_genSibuyaMeasure {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam ≤ (m : ℝ)) :
    IsProbabilityMeasure (genSibuyaMeasure m lam) := by
  have hsum := hasSum_genSibuyaPMF hm hlam0 hlam
  refine ⟨?_⟩
  rw [genSibuyaMeasure_def, discreteRenewalMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (genSibuyaPMF_nonneg hm hlam0.le hlam) hsum.summable,
    hsum.tsum_eq, ENNReal.ofReal_one]

/-- Closed-form survival probability: $\Phi_{m,\lambda}^{(0)}(t) = (m - \lambda)_t / (m)_t$. -/
theorem discreteRenewalSurvival_genSibuyaPMF {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam ≤ (m : ℝ)) (t : ℕ) :
    discreteRenewalSurvival (genSibuyaPMF m lam) t =
      (ascPochhammer ℝ t).eval ((m : ℝ) - lam) / (ascPochhammer ℝ t).eval (m : ℝ) := by
  have hp := isProperDiscreteRenewalKernel_genSibuyaPMF hm hlam0 hlam
  rw [hp.discreteRenewalSurvival_eq_one_sub_sum t, sum_Icc_genSibuyaPMF hm lam t, sub_sub_cancel]

/-- Product form of survival probability:
$\Phi_{m,\lambda}^{(0)}(t) = \prod_{r=0}^{t-1} (1 - \lambda / (m + r))$. -/
theorem discreteRenewalSurvival_genSibuyaPMF_eq_prod {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam ≤ (m : ℝ)) (t : ℕ) :
    discreteRenewalSurvival (genSibuyaPMF m lam) t =
      ∏ r ∈ Finset.range t, (1 - lam / ((m : ℝ) + (r : ℝ))) := by
  rw [discreteRenewalSurvival_genSibuyaPMF hm hlam0 hlam t,
    ascPochhammer_eval_eq_prod_range, ascPochhammer_eval_eq_prod_range,
    prod_ratio_eq_one_sub_div hm lam t]

/-- Gamma-ratio form of survival probability for $m \ge 1$ and $0 < \lambda < m$:
$\Phi_{m,\lambda}^{(0)}(t) = \frac{\Gamma(m)}{\Gamma(m - \lambda)}
\frac{\Gamma(m - \lambda + t)}{\Gamma(m + t)}$. -/
theorem discreteRenewalSurvival_genSibuyaPMF_eq_gamma {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam < (m : ℝ)) (t : ℕ) :
    discreteRenewalSurvival (genSibuyaPMF m lam) t =
      (Real.Gamma (m : ℝ) / Real.Gamma ((m : ℝ) - lam)) *
        (Real.Gamma ((m : ℝ) - lam + (t : ℝ)) / Real.Gamma ((m : ℝ) + (t : ℝ))) := by
  rw [discreteRenewalSurvival_genSibuyaPMF hm hlam0 hlam.le t,
    ascPochhammer_ratio_eq_Gamma_div (sub_pos.mpr hlam) (natCast_pos_of_one_le hm) t t]

/-- Discrete renewal hazard rate for $m \ge 1$, $0 < \lambda < m$, and $k \ge 1$:
$\alpha_k = \lambda / (m + k - 1)$. -/
theorem discreteRenewalHazard_genSibuyaPMF {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam < (m : ℝ)) {k : ℕ} (hk : 1 ≤ k) :
    discreteRenewalHazard (genSibuyaPMF m lam) k = lam / ((m : ℝ) + (k : ℝ) - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one.mpr hk
  rw [discreteRenewalHazard_eq_div_survival (Nat.le_add_left 1 r), Nat.add_sub_cancel,
    genSibuyaPMF_succ, discreteRenewalSurvival_genSibuyaPMF hm hlam0 hlam.le r,
    ascPochhammer_eval_succ_right,
    show (m : ℝ) + ((r + 1 : ℕ) : ℝ) - 1 = (m : ℝ) + (r : ℝ) by push_cast; ring]
  have h1 : (ascPochhammer ℝ r).eval ((m : ℝ) - lam) ≠ 0 :=
    (ascPochhammer_pos r _ (sub_pos.mpr hlam)).ne'
  have h2 : (ascPochhammer ℝ r).eval (m : ℝ) ≠ 0 :=
    (ascPochhammer_pos r _ (natCast_pos_of_one_le hm)).ne'
  have h3 : (m : ℝ) + (r : ℝ) ≠ 0 := by
    linarith [natCast_pos_of_one_le hm, Nat.cast_nonneg (α := ℝ) r]
  field_simp [h1, h2, h3]

/-- Boundary hazard rate at $\lambda = m$ and $k = 1$: $\alpha_1 = 1$. -/
theorem discreteRenewalHazard_genSibuyaPMF_self_one {m : ℕ} (hm : 1 ≤ m) :
    discreteRenewalHazard (genSibuyaPMF m (m : ℝ)) 1 = 1 := by
  have hkern := isProperDiscreteRenewalKernel_genSibuyaPMF hm (natCast_pos_of_one_le hm) le_rfl
  rw [discreteRenewalHazard_eq_div_survival le_rfl, Nat.sub_self,
    hkern.discreteRenewalSurvival_zero, div_one, genSibuyaPMF_self hm 1]
  simp

/-! ### Section 3: Real and complex generating functions -/

/-- For $m \ge 1$, $0 < \lambda \le m$, and $|u| \le 1$, the real generating-function series
$t \mapsto \psi_{m,\lambda}(t) u^t$ is summable. -/
theorem summable_genSibuyaPMF_mul_pow {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam ≤ (m : ℝ)) {u : ℝ} (hu : |u| ≤ 1) :
    Summable (fun t : ℕ ↦ genSibuyaPMF m lam t * u ^ t) := by
  refine Summable.of_norm_bounded (hasSum_genSibuyaPMF hm hlam0 hlam).summable fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (genSibuyaPMF_nonneg hm hlam0.le hlam t), abs_pow]
  exact mul_le_of_le_one_right (genSibuyaPMF_nonneg hm hlam0.le hlam t)
    (pow_le_one₀ (abs_nonneg u) hu)

/-- For $m \ge 1$, $0 < \lambda \le m$, and $\|z\| \le 1$, the complex generating-function series
$t \mapsto \psi_{m,\lambda}(t) z^t$ is summable. -/
theorem summable_genSibuyaPMF_mul_pow_complex {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam ≤ (m : ℝ)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun t : ℕ ↦ (genSibuyaPMF m lam t : ℂ) * z ^ t) := by
  refine Summable.of_norm_bounded (hasSum_genSibuyaPMF hm hlam0 hlam).summable fun t ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (genSibuyaPMF_nonneg hm hlam0.le hlam t), norm_pow]
  exact mul_le_of_le_one_right (genSibuyaPMF_nonneg hm hlam0.le hlam t)
    (pow_le_one₀ (norm_nonneg z) hz)

private lemma pow_mul_truncPoly_at_one_mul_tsum_complex_of_norm_lt_one {m : ℕ} (hm : 1 ≤ m)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam : lam ≤ (m : ℝ)) {z : ℂ} (hz : ‖z‖ < 1) :
    z ^ (m - 1) * ((genSibuyaTruncPoly m lam 1 : ℂ) *
        ∑' t : ℕ, (genSibuyaPMF m lam t : ℂ) * z ^ t) =
      genSibuyaTruncPolyComplex m lam z - (1 - z) ^ (lam : ℂ) := by
  have hbin := TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one
    (r := -(lam : ℂ)) hz
  rw [Complex.cpow_neg, one_div, inv_inv] at hbin
  have htail := ((hasSum_nat_add_iff' m).mpr hbin).neg
  rw [show ∑ r ∈ Finset.range m, Ring.multichoose (-(lam : ℂ)) r * z ^ r =
      genSibuyaTruncPolyComplex m lam z by
    rw [genSibuyaTruncPolyComplex_def]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [ascPochhammer_eval_div_fac_eq_multichoose],
    neg_sub] at htail
  have hmatch : (fun k : ℕ ↦ -(Ring.multichoose (-(lam : ℂ)) (k + m) * z ^ (k + m))) =
      fun k : ℕ ↦ z ^ (m - 1) * ((genSibuyaTruncPoly m lam 1 : ℂ) *
        ((genSibuyaPMF m lam (k + 1) : ℂ) * z ^ (k + 1))) := by
    ext k
    have hc : -Ring.multichoose (-(lam : ℂ)) (k + m) =
        (genSibuyaTruncPoly m lam 1 : ℂ) * (genSibuyaPMF m lam (k + 1) : ℂ) := by
      rw [← ascPochhammer_eval_div_fac_eq_multichoose,
        show -(lam : ℂ) = ((-lam : ℝ) : ℂ) by push_cast; rfl, ← ascPochhammer_eval_ofReal]
      have hr := congrArg (fun x : ℝ ↦ (x : ℂ))
        (genSibuyaTruncPoly_at_one_mul_genSibuyaPMF hm lam k)
      push_cast at hr; exact hr.symm
    rw [← neg_mul, hc, show k + m = (m - 1) + (k + 1) by omega, pow_add]; ring
  rw [hmatch] at htail
  rw [(summable_genSibuyaPMF_mul_pow_complex hm hlam0 hlam hz.le).tsum_eq_zero_add,
    genSibuyaPMF_zero, Complex.ofReal_zero, zero_mul, zero_add, ← tsum_mul_left, ← tsum_mul_left]
  exact htail.tsum_eq

/-- Unnormalized closed-disk complex generating-function identity for $m \ge 1$,
$0 < \lambda \le m$, and $\|z\| \le 1$. -/
theorem pow_mul_genSibuyaTruncPoly_at_one_mul_tsum_complex {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam ≤ (m : ℝ)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    z ^ (m - 1) * ((genSibuyaTruncPoly m lam 1 : ℂ) *
        ∑' t : ℕ, (genSibuyaPMF m lam t : ℂ) * z ^ t) =
      genSibuyaTruncPolyComplex m lam z - (1 - z) ^ (lam : ℂ) := by
  have hrad : Tendsto (fun r : ℝ ↦ (r : ℂ) * z) (𝓝[<] (1 : ℝ)) (𝓝 z) := by
    simpa using ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul
      (tendsto_const_nhds (x := z))
  have hmem : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), ((r : ℂ) * z) ∈ Metric.closedBall (0 : ℂ) 1 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr.1]
    exact (mul_le_mul_of_nonneg_left hz hr.1.le).trans (by linarith [hr.2])
  have hcontS : ContinuousOn (fun w : ℂ ↦ ∑' t : ℕ, (genSibuyaPMF m lam t : ℂ) * w ^ t)
      (Metric.closedBall 0 1) :=
    continuousOn_tsum (fun t ↦ (continuous_const.mul (continuous_pow t)).continuousOn)
      (hasSum_genSibuyaPMF hm hlam0 hlam).summable fun t w hw ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hw
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (genSibuyaPMF_nonneg hm hlam0.le hlam t), norm_pow]
        exact mul_le_of_le_one_right (genSibuyaPMF_nonneg hm hlam0.le hlam t)
          (pow_le_one₀ (norm_nonneg w) hw)
  have hcontL : ContinuousOn
      (fun w : ℂ ↦ w ^ (m - 1) * ((genSibuyaTruncPoly m lam 1 : ℂ) *
        ∑' t : ℕ, (genSibuyaPMF m lam t : ℂ) * w ^ t))
      (Metric.closedBall 0 1) :=
    (continuousOn_pow (m - 1)).mul (continuousOn_const.mul hcontS)
  have hzm : z ∈ Metric.closedBall (0 : ℂ) 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have htendL := (hcontL z hzm).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hrad, hmem⟩)
  have hre : 0 ≤ (1 - z).re := by
    simp only [Complex.sub_re, Complex.one_re, sub_nonneg]; exact (Complex.re_le_norm z).trans hz
  have hc2 : ContinuousAt (fun w : ℂ ↦ (1 - w) ^ (lam : ℂ)) z :=
    (Complex.continuousAt_cpow_const_of_re_pos (Or.inl hre) (by simpa using hlam0)).comp
      (continuous_const.sub continuous_id).continuousAt
  have hrhs := ((continuous_genSibuyaTruncPolyComplex m lam).continuousAt.sub hc2).tendsto.comp hrad
  refine tendsto_nhds_unique (htendL.congr' ?_) hrhs
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  exact pow_mul_truncPoly_at_one_mul_tsum_complex_of_norm_lt_one hm hlam0 hlam (by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    exact (mul_le_mul_of_nonneg_left hz hr.1.le).trans_lt (by linarith [hr.2]))

/-- Closed-disk complex generating-function identity for $m \ge 1$, $m - 1 < \lambda \le m$, and
$\|z\| \le 1$:
$z^{m-1} \sum_{t=0}^\infty \psi_{m,\lambda}(t) z^t =
(H_{m,\lambda}(1))^{-1}(H_{m,\lambda}(z) - (1 - z)^\lambda)$. -/
theorem pow_mul_tsum_genSibuyaPMF_complex {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlo : (m : ℝ) - 1 < lam) (hhi : lam ≤ (m : ℝ)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    z ^ (m - 1) * ∑' t : ℕ, (genSibuyaPMF m lam t : ℂ) * z ^ t =
      ((genSibuyaTruncPoly m lam 1 : ℂ))⁻¹ *
        (genSibuyaTruncPolyComplex m lam z - (1 - z) ^ (lam : ℂ)) := by
  have hlam0 : 0 < lam := by linarith [Nat.one_le_cast (α := ℝ).mpr hm]
  have hne : (genSibuyaTruncPoly m lam 1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (genSibuyaTruncPoly_at_one_ne_zero hm hlo)
  rw [← pow_mul_genSibuyaTruncPoly_at_one_mul_tsum_complex hm hlam0 hhi hz]
  field_simp [hne]

/-- Unnormalized closed-interval real generating-function identity for $m \ge 1$,
$0 < \lambda \le m$, and $|u| \le 1$. -/
theorem pow_mul_genSibuyaTruncPoly_at_one_mul_tsum_real {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam ≤ (m : ℝ)) {u : ℝ} (hu : |u| ≤ 1) :
    u ^ (m - 1) * (genSibuyaTruncPoly m lam 1 * ∑' t : ℕ, genSibuyaPMF m lam t * u ^ t) =
      genSibuyaTruncPoly m lam u - (1 - u) ^ lam := by
  apply Complex.ofReal_injective
  have hc := pow_mul_genSibuyaTruncPoly_at_one_mul_tsum_complex hm hlam0 hlam (z := (u : ℂ))
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using hu)
  have h1u : 0 ≤ 1 - u := by linarith [(abs_le.mp hu).2]
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_tsum]
  simp_rw [Complex.ofReal_mul, Complex.ofReal_pow]
  rw [Complex.ofReal_sub, ofReal_genSibuyaTruncPoly m lam u, Complex.ofReal_cpow h1u,
    Complex.ofReal_sub, Complex.ofReal_one]
  exact hc

/-- Closed-interval real generating-function identity for $m \ge 1$, $m - 1 < \lambda \le m$, and
$|u| \le 1$:
$u^{m-1} \sum_{t=0}^\infty \psi_{m,\lambda}(t) u^t =
(H_{m,\lambda}(1))^{-1}(H_{m,\lambda}(u) - (1 - u)^\lambda)$. -/
theorem pow_mul_tsum_genSibuyaPMF_real {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlo : (m : ℝ) - 1 < lam) (hhi : lam ≤ (m : ℝ)) {u : ℝ} (hu : |u| ≤ 1) :
    u ^ (m - 1) * ∑' t : ℕ, genSibuyaPMF m lam t * u ^ t =
      (genSibuyaTruncPoly m lam 1)⁻¹ * (genSibuyaTruncPoly m lam u - (1 - u) ^ lam) := by
  have hlam0 : 0 < lam := by linarith [Nat.one_le_cast (α := ℝ).mpr hm]
  have hne := genSibuyaTruncPoly_at_one_ne_zero hm hlo
  rw [← pow_mul_genSibuyaTruncPoly_at_one_mul_tsum_real hm hlam0 hhi hu]
  field_simp [hne]

/-- Gamma-normalized closed-interval generating-function identity for $m \ge 1$,
$m - 1 < \lambda < m$, and $|u| \le 1$. -/
theorem pow_mul_tsum_genSibuyaPMF_real_gamma {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlo : (m : ℝ) - 1 < lam) (hhi : lam < (m : ℝ)) {u : ℝ} (hu : |u| ≤ 1) :
    u ^ (m - 1) * ∑' t : ℕ, genSibuyaPMF m lam t * u ^ t =
      (Real.Gamma (1 - lam) * Real.Gamma (m : ℝ) / Real.Gamma ((m : ℝ) - lam)) *
        (genSibuyaTruncPoly m lam u - (1 - u) ^ lam) := by
  rw [pow_mul_tsum_genSibuyaPMF_real hm hlo hhi.le hu,
    genSibuyaTruncPoly_at_one_eq_gamma_of_mem_Ioo hm hlo hhi, inv_div]

/-- Bridge to `TauCeti.Probability.pgf`: for $m \ge 1$, $0 < \lambda \le m$, and $|u| \le 1$,
`pgf id (genSibuyaMeasure m lam) u = ∑' t, genSibuyaPMF m lam t * u ^ t`. -/
theorem pgf_id_genSibuyaMeasure_eq {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam ≤ (m : ℝ)) {u : ℝ} (hu : |u| ≤ 1) :
    TauCeti.Probability.pgf id (genSibuyaMeasure m lam) u =
      ∑' t : ℕ, genSibuyaPMF m lam t * u ^ t := by
  have := isProbabilityMeasure_genSibuyaMeasure hm hlam0 hlam
  rw [TauCeti.Probability.pgf_eq_tsum (genSibuyaMeasure m lam) hu]
  exact tsum_congr fun t ↦ by
    rw [genSibuyaMeasure_def,
      discreteRenewalMeasure_real_singleton (genSibuyaPMF_nonneg hm hlam0.le hlam) t]

/-- Closed-form identity for `TauCeti.Probability.pgf` of `genSibuyaMeasure m lam` for $m \ge 1$,
$m - 1 < \lambda \le m$, and $|u| \le 1$. -/
theorem pow_mul_pgf_id_genSibuyaMeasure {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlo : (m : ℝ) - 1 < lam) (hhi : lam ≤ (m : ℝ)) {u : ℝ} (hu : |u| ≤ 1) :
    u ^ (m - 1) * TauCeti.Probability.pgf id (genSibuyaMeasure m lam) u =
      (genSibuyaTruncPoly m lam 1)⁻¹ * (genSibuyaTruncPoly m lam u - (1 - u) ^ lam) := by
  have hlam0 : 0 < lam := by linarith [Nat.one_le_cast (α := ℝ).mpr hm]
  rw [pgf_id_genSibuyaMeasure_eq hm hlam0 hhi hu, pow_mul_tsum_genSibuyaPMF_real hm hlo hhi hu]

/-- At the degenerate boundary $\lambda = m$ ($m \ge 1$), the PGF of `genSibuyaMeasure m m` is
$u \mapsto u$ on all of $\mathbb{R}$. -/
theorem pgf_id_genSibuyaMeasure_self {m : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    TauCeti.Probability.pgf id (genSibuyaMeasure m (m : ℝ)) u = u := by
  rw [genSibuyaMeasure_self hm, TauCeti.Probability.pgf_def]; simp

/-! ### Section 4: Large-$t$ tail asymptotics -/

/-- Large-$t$ asymptotic equivalence for the generalized Sibuya PMF: for $m \ge 1$ and
$\lambda < m$,
$\psi_{m,\lambda}(t) \sim \frac{\lambda \Gamma(m)}{\Gamma(m - \lambda)} t^{-\lambda - 1}$. -/
theorem isEquivalent_genSibuyaPMF {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : lam < (m : ℝ)) :
    (fun t : ℕ ↦ genSibuyaPMF m lam t) ~[atTop]
      fun t : ℕ ↦ (lam * Real.Gamma (m : ℝ) / Real.Gamma ((m : ℝ) - lam)) *
        (t : ℝ) ^ (-lam - 1) := by
  have hG := isEquivalent_Gamma_natCast_add_div ((m : ℝ) - lam - 1) (m : ℝ)
  have hmul := (IsEquivalent.refl (u := fun _ : ℕ ↦
      lam * Real.Gamma (m : ℝ) / Real.Gamma ((m : ℝ) - lam))).mul hG
  refine (hmul.congr_left ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop 1] with t ht
    simp only [Pi.mul_apply]
    rw [genSibuyaPMF_eq_gamma hm hlam ht,
      show (t : ℝ) + ((m : ℝ) - lam - 1) = (m : ℝ) - lam + (t : ℝ) - 1 by ring,
      show (t : ℝ) + (m : ℝ) = (m : ℝ) + (t : ℝ) by ring]
  · refine Eventually.of_forall fun t ↦ ?_
    simp only [Pi.mul_apply, show ((m : ℝ) - lam - 1) - (m : ℝ) = -lam - 1 by ring]

/-- Large-$t$ asymptotic equivalence for the generalized Sibuya survival probability: for
$m \ge 1$ and $0 < \lambda < m$,
$\Phi_{m,\lambda}^{(0)}(t) \sim \frac{\Gamma(m)}{\Gamma(m - \lambda)} t^{-\lambda}$. -/
theorem isEquivalent_discreteRenewalSurvival_genSibuyaPMF {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam < (m : ℝ)) :
    (fun t : ℕ ↦ discreteRenewalSurvival (genSibuyaPMF m lam) t) ~[atTop]
      fun t : ℕ ↦ (Real.Gamma (m : ℝ) / Real.Gamma ((m : ℝ) - lam)) * (t : ℝ) ^ (-lam) := by
  have hG := isEquivalent_Gamma_natCast_add_div ((m : ℝ) - lam) (m : ℝ)
  have hmul := (IsEquivalent.refl (u := fun _ : ℕ ↦
      Real.Gamma (m : ℝ) / Real.Gamma ((m : ℝ) - lam))).mul hG
  refine (hmul.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun t ↦ ?_
    simp only [Pi.mul_apply]
    rw [discreteRenewalSurvival_genSibuyaPMF_eq_gamma hm hlam0 hlam t,
      show (t : ℝ) + ((m : ℝ) - lam) = (m : ℝ) - lam + (t : ℝ) by ring,
      show (t : ℝ) + (m : ℝ) = (m : ℝ) + (t : ℝ) by ring]
  · refine Eventually.of_forall fun t ↦ ?_
    simp only [Pi.mul_apply, show ((m : ℝ) - lam) - (m : ℝ) = -lam by ring]

/-! ### Section 5: Non-vacuity and sharpness witnesses -/

/-- Concrete evaluation witness: for classical Sibuya $(1, 1/2)$, $\psi_{1, 1/2}(1) = 1/2$. -/
theorem genSibuyaPMF_one_half_one : genSibuyaPMF 1 (1 / 2) 1 = 1 / 2 := by simp

/-- Concrete evaluation witness: for $(2, 3/2)$, $\psi_{2, 3/2}(1) = 3/4$. -/
theorem genSibuyaPMF_two_three_halves_one : genSibuyaPMF 2 (3 / 2) 1 = 3 / 4 := by
  norm_num [genSibuyaPMF_one]

/-- Non-vacuity witness: `genSibuyaMeasure 1 (1 / 2)` is a probability measure on $\mathbb{N}$. -/
theorem isProbabilityMeasure_genSibuyaMeasure_one_half :
    IsProbabilityMeasure (genSibuyaMeasure 1 (1 / 2)) :=
  isProbabilityMeasure_genSibuyaMeasure le_rfl (by norm_num) (by norm_num)

/-- Non-vacuity witness: `genSibuyaMeasure 2 (3 / 2)` is a probability measure on $\mathbb{N}$. -/
theorem isProbabilityMeasure_genSibuyaMeasure_two_three_halves :
    IsProbabilityMeasure (genSibuyaMeasure 2 (3 / 2)) :=
  isProbabilityMeasure_genSibuyaMeasure (by omega) (by norm_num) (by norm_num)

/-- Non-vacuity witness: existence of $(m, \lambda)$ with $1 \le m$, $0 < \lambda < m$, and
`IsProperDiscreteRenewalKernel (genSibuyaPMF m lam)`. -/
theorem exists_genSibuya_proper_kernel :
    ∃ (m : ℕ) (lam : ℝ),
      1 ≤ m ∧ 0 < lam ∧ lam < (m : ℝ) ∧ IsProperDiscreteRenewalKernel (genSibuyaPMF m lam) :=
  ⟨2, 3 / 2, by omega, by norm_num, by norm_num,
    isProperDiscreteRenewalKernel_genSibuyaPMF (by omega) (by norm_num) (by norm_num)⟩

/-- Sharpness witness for $\lambda > 0$: `genSibuyaPMF 1 0` vanishes identically. -/
theorem not_isProperDiscreteRenewalKernel_genSibuyaPMF_one_zero :
    ¬ IsProperDiscreteRenewalKernel (genSibuyaPMF 1 0) := by
  intro hp
  have hzero : genSibuyaPMF 1 0 = 0 := by
    ext t; cases t with | zero => simp | succ k => simp [genSibuyaPMF_succ]
  have htsum := hp.tsum_eq_one; rw [hzero] at htsum; simp at htsum

/-- Sharpness witness for $\lambda \le m$: `genSibuyaPMF 1 2 2 = -1 < 0`. -/
theorem not_isProperDiscreteRenewalKernel_genSibuyaPMF_one_two :
    ¬ IsProperDiscreteRenewalKernel (genSibuyaPMF 1 2) := by
  intro hp
  have hnn := hp.nonneg 2
  have hval : genSibuyaPMF 1 2 2 = -1 := by rw [genSibuyaPMF_one_left]; norm_num [ascPochhammer_one]
  linarith

/-- Sharpness witness for $m \ge 1$: `genSibuyaPMF 0 (1 / 2)` vanishes identically. -/
theorem not_isProperDiscreteRenewalKernel_genSibuyaPMF_zero :
    ¬ IsProperDiscreteRenewalKernel (genSibuyaPMF 0 (1 / 2)) := by
  intro hp
  have hzero : genSibuyaPMF 0 (1 / 2) = 0 := by
    ext t; cases t with
    | zero => simp
    | succ k => simp [genSibuyaPMF_succ, ascPochhammer_ne_zero_eval_zero ℝ (Nat.succ_ne_zero k)]
  have htsum := hp.tsum_eq_one; rw [hzero] at htsum; simp at htsum

end ProbabilityTheory
end
