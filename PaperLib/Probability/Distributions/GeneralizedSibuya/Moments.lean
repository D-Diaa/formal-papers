module

public import PaperLib.Probability.Distributions.GeneralizedSibuya.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Probability.Moments.Variance

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Generalized Sibuya Distribution: Hypergeometric Survival, Moments, Variance, and Expansions

Extends `PaperLib.Probability.Distributions.GeneralizedSibuya.Basic` with:

1. **Hypergeometric survival GF & Gauss summation**: identification of
   `discreteRenewalSurvival (genSibuyaPMF m lam)` with `ordinaryHypergeometricCoefficient`,
   survival GF `₂F₁(1, m - λ; m; u)`, sharp summability threshold `1 < λ`, Gauss sum
   `(m - 1) / (λ - 1)`, and hypergeometric reconfirmation of the hazard rate
   `α_k = λ / (k + m - 1)`.
2. **Sharp moment finiteness/divergence threshold**: raw moments `genSibuyaMoment`, bridges to
   Lebesgue/Bochner integrals, sharp `iff` threshold `(r : ℝ) < λ` (finite iff `r ≤ m - 1` when
   `m - 1 < λ < m`), $L^2$-membership (`2 < λ`), and `evariance` divergence (`λ ≤ 2`).
3. **Closed-form mean, $B_2$, second moment, and variance**: `genSibuyaMean`, `genSibuyaB2`,
   second raw moment, `ProbabilityTheory.variance` (`genSibuyaVar`), five-link hypergeometric
   first-moment identity, narrowing limit `m → ∞`, and PGF left-limit derivative characterizations.
4. **Three-regime `u → 1⁻` PGF expansions**: exact classical Sibuya (`m = 1`), exact closed form
   and `O((1 - u)^2)` (`m = 2`), explicit `genSibuyaRegularTaylorPoly` evaluations (`m = 2, 3`),
   general degree-`(m - 1)` Taylor polynomial plus singular term (`O((1 - u)^m)` and
   `o((1 - u)^λ)`), linear `o(1 - u)` (`m ≥ 2`), and quadratic `o((1 - u)^2)` (`m ≥ 3`).
5. **Non-vacuity & sharpness witnesses**: concrete evaluations at `(2, 3/2)`, `(3, 5/2)`,
   `(1, 1/2)`, and `(3, 3)`.
-/

public section

open Asymptotics Filter MeasureTheory Polynomial Topology
open scoped BigOperators ENNReal Nat Topology

namespace ProbabilityTheory

/-! ### Private algebraic and analytic helpers -/

private lemma one_le_of_pos_le {m : ℕ} {lam : ℝ} (h0 : 0 < lam) (hm : lam ≤ m) : 1 ≤ m :=
  Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_of_lt_of_le h0 hm))

private lemma ascPochhammer_eval_succ_right_real (a : ℝ) (n : ℕ) :
    (ascPochhammer ℝ (n + 1)).eval a = (ascPochhammer ℝ n).eval a * (a + n) := by
  rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast]

private lemma gamma_gauss_ratio_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.Gamma (x + 1) * Real.Gamma y / (Real.Gamma x * Real.Gamma (y + 1)) = x / y := by
  rw [Real.Gamma_add_one hx.ne', Real.Gamma_add_one hy.ne']
  field_simp [(Real.Gamma_pos_of_pos hx).ne', (Real.Gamma_pos_of_pos hy).ne']

private lemma tsum_ofReal_ne_top_iff_summable {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    (∑' n : ℕ, ENNReal.ofReal (f n)) ≠ ⊤ ↔ Summable f := by
  change (∑' n : ℕ, ((f n).toNNReal : ℝ≥0∞)) ≠ ⊤ ↔ Summable f
  rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  exact iff_of_eq (congrArg Summable (funext fun n ↦ Real.coe_toNNReal (f n) (hf n)))

private lemma not_summable_of_isEquivalent_mul_rpow {f : ℕ → ℝ} {C α : ℝ} (hC : 0 < C)
    (hα : -1 ≤ α) (heq : f ~[atTop] fun n : ℕ ↦ C * (n : ℝ) ^ α) : ¬ Summable f := by
  intro hsum
  have hne : ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ α ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_ne_zero hC.ne' (Real.rpow_pos_of_pos (by positivity) _).ne'
  obtain ⟨N, hN⟩ := eventually_atTop.mp <| show ∀ᶠ n : ℕ in atTop, (C / 2) * (n : ℝ) ^ α ≤ f n by
    filter_upwards [((isEquivalent_iff_tendsto_one hne).mp heq).eventually
      (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)), eventually_ge_atTop 1] with n hgt hn
    linarith [(lt_div_iff₀ (mul_pos hC (Real.rpow_pos_of_pos (by positivity) α))).mp hgt]
  have hsub : Summable (fun n : ℕ ↦ ((n + N : ℕ) : ℝ) ^ α) :=
    ((Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ hN (n + N) (Nat.le_add_left N n))
      ((summable_nat_add_iff N).mpr hsum)).mul_left (2 / C)).congr fun n ↦ by field_simp [hC.ne']
  have hrp := (summable_nat_add_iff N (f := fun n : ℕ ↦ (n : ℝ) ^ α)).mp hsub
  rw [Real.summable_nat_rpow] at hrp; linarith

private lemma genSibuyaPMF_succ_recurrence {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    ((m : ℝ) + t) * genSibuyaPMF m lam (t + 1) =
      ((m : ℝ) - lam + t - 1) * genSibuyaPMF m lam t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr ht
  rw [genSibuyaPMF_succ, genSibuyaPMF_succ, ascPochhammer_eval_succ_right_real ((m : ℝ) - lam) k,
    ascPochhammer_eval_succ_right_real (m : ℝ) (k + 1)]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  push_cast
  field_simp [(ascPochhammer_pos (k + 1) _ hm_pos).ne', (by positivity : (m : ℝ) + (k + 1) ≠ 0)]
  ring

private lemma isBigO_one_sub_rpow_nhdsLT {α β : ℝ} (hαβ : α ≤ β) :
    (fun u : ℝ ↦ (1 - u) ^ β) =O[𝓝[<] 1] fun u : ℝ ↦ (1 - u) ^ α := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with u hu
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos h1u β),
    abs_of_pos (Real.rpow_pos_of_pos h1u α), one_mul]
  exact Real.rpow_le_rpow_of_exponent_ge h1u (by linarith [hu.1]) hαβ

private lemma isLittleO_one_sub_rpow_nhdsLT {α β : ℝ} (hαβ : α < β) :
    (fun u : ℝ ↦ (1 - u) ^ β) =o[𝓝[<] 1] fun u : ℝ ↦ (1 - u) ^ α := by
  rw [isLittleO_iff_tendsto']
  · have hsub : 0 < β - α := sub_pos.mpr hαβ
    have ht1 : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] 1) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [sub_self, id_eq] using (tendsto_const_nhds (x := (1 : ℝ))).sub
            (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Set.Iio 1))),
        eventually_nhdsWithin_of_forall fun _ hu ↦ sub_pos.mpr hu⟩
    have hpow := (Real.continuousAt_rpow_const (0 : ℝ) (β - α) (Or.inr hsub.le)).tendsto
    rw [Real.zero_rpow hsub.ne'] at hpow
    refine ((hpow.mono_left nhdsWithin_le_nhds).comp ht1).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with u hu
    exact Real.rpow_sub (sub_pos.mpr hu.2) β α
  · filter_upwards [self_mem_nhdsWithin] with u hu h0
    exact absurd h0 (Real.rpow_pos_of_pos (sub_pos.mpr hu) α).ne'

private lemma isLittleO_singular_part_nhdsLT {m k : ℕ} {lam : ℝ} (hlam : (k : ℝ) < lam) :
    (fun u : ℝ ↦ -((genSibuyaTruncPoly m lam 1)⁻¹ * ((1 - u) ^ lam / u ^ (m - 1))))
      =o[𝓝[<] 1] fun u : ℝ ↦ (1 - u) ^ k := by
  have hinv : (fun u : ℝ ↦ (genSibuyaTruncPoly m lam 1)⁻¹ / u ^ (m - 1)) =O[𝓝[<] 1]
      fun _ : ℝ ↦ (1 : ℝ) :=
    (tendsto_const_nhds.div
      ((continuous_pow (m - 1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (by simp : (1 : ℝ) ^ (m - 1) ≠ 0)).isBigO_one ℝ
  have hpow := (isLittleO_one_sub_rpow_nhdsLT hlam).congr' EventuallyEq.rfl
    (Eventually.of_forall fun u ↦ Real.rpow_natCast (1 - u) k)
  exact (hinv.mul_isLittleO hpow).neg_left.congr'
    (Eventually.of_forall fun u ↦ by ring) (Eventually.of_forall fun u ↦ by simp)

/-! ### Section 1: Hypergeometric survival generating function and Gauss summation -/

/-- Survival probabilities equal ordinary hypergeometric coefficients:
$\Phi_{m,\lambda}^{(0)}(r) = \frac{(1)_r (m - \lambda)_r}{(m)_r r!}$. -/
theorem discreteRenewalSurvival_genSibuyaPMF_eq_hypergeometricCoeff {m : ℕ} (hm : 1 ≤ m)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam : lam ≤ (m : ℝ)) (r : ℕ) :
    discreteRenewalSurvival (genSibuyaPMF m lam) r =
      ordinaryHypergeometricCoefficient (1 : ℝ) ((m : ℝ) - lam) (m : ℝ) r := by
  rw [discreteRenewalSurvival_genSibuyaPMF hm hlam0 hlam r, ordinaryHypergeometricCoefficient,
    ascPochhammer_eval_one, inv_mul_cancel₀ (by positivity : (r ! : ℝ) ≠ 0), one_mul,
    div_eq_mul_inv]

/-- For $m \ge 1$, $0 < \lambda \le m$, and $|u| < 1$, the survival GF series is summable. -/
theorem summable_discreteRenewalSurvival_genSibuyaPMF_mul_pow_of_abs_lt_one {m : ℕ} (hm : 1 ≤ m)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam : lam ≤ (m : ℝ)) {u : ℝ} (hu : |u| < 1) :
    Summable (fun r : ℕ ↦ discreteRenewalSurvival (genSibuyaPMF m lam) r * u ^ r) := by
  have hker := isProperDiscreteRenewalKernel_genSibuyaPMF hm hlam0 hlam
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg u) hu) fun r ↦ ?_
  have hnn := discreteRenewalSurvival_nonneg (genSibuyaPMF_nonneg hm hlam0.le hlam) r
  have hle1 : discreteRenewalSurvival (genSibuyaPMF m lam) r ≤ 1 := by
    rw [hker.discreteRenewalSurvival_eq_one_sub_sum r]
    linarith [Finset.sum_nonneg (s := Finset.Icc 1 r)
      fun t _ ↦ genSibuyaPMF_nonneg hm hlam0.le hlam t]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_pow]
  exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg u) r) hle1

/-- Sharp summability criterion for the survival sequence at $u = 1$: for $m \ge 1$ and
$0 < \lambda < m$, $\sum_{r=0}^\infty \Phi_{m,\lambda}^{(0)}(r)$ converges iff $1 < \lambda$. -/
theorem summable_discreteRenewalSurvival_genSibuyaPMF_iff {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam < (m : ℝ)) :
    Summable (discreteRenewalSurvival (genSibuyaPMF m lam)) ↔ 1 < lam := by
  refine ⟨fun hsum ↦ ?_, fun hlam1 ↦ (Real.summable_ordinaryHypergeometricCoefficient
    (a := (1 : ℝ)) (b := (m : ℝ) - lam) (c := (m : ℝ)) (fun n ↦ by positivity)
    (by linarith)).of_abs.congr fun r ↦
      (discreteRenewalSurvival_genSibuyaPMF_eq_hypergeometricCoeff hm hlam0 hlam.le r).symm⟩
  by_contra hle; push Not at hle
  have hC : 0 < Real.Gamma (m : ℝ) / Real.Gamma ((m : ℝ) - lam) :=
    div_pos (Real.Gamma_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (by omega)))
      (Real.Gamma_pos_of_pos (sub_pos.mpr hlam))
  exact not_summable_of_isEquivalent_mul_rpow hC (by linarith)
    (isEquivalent_discreteRenewalSurvival_genSibuyaPMF hm hlam0 hlam) hsum

/-- Summability of the survival sequence at $u = 1$ for $1 < \lambda \le m$. -/
theorem summable_discreteRenewalSurvival_genSibuyaPMF {m : ℕ} {lam : ℝ}
    (hlam1 : 1 < lam) (hlam : lam ≤ (m : ℝ)) :
    Summable (discreteRenewalSurvival (genSibuyaPMF m lam)) := by
  have hm := one_le_of_pos_le (by linarith) hlam
  exact (Real.summable_ordinaryHypergeometricCoefficient (a := (1 : ℝ)) (b := (m : ℝ) - lam)
    (c := (m : ℝ)) (fun n ↦ by positivity) (by linarith)).of_abs.congr fun r ↦
      (discreteRenewalSurvival_genSibuyaPMF_eq_hypergeometricCoeff hm (by linarith) hlam r).symm

/-- For $1 < \lambda \le m$ and $|u| \le 1$, the survival GF series is absolutely summable. -/
theorem summable_discreteRenewalSurvival_genSibuyaPMF_mul_pow_of_abs_le_one {m : ℕ} {lam : ℝ}
    (hlam1 : 1 < lam) (hlam : lam ≤ (m : ℝ)) {u : ℝ} (hu : |u| ≤ 1) :
    Summable (fun r : ℕ ↦ discreteRenewalSurvival (genSibuyaPMF m lam) r * u ^ r) := by
  refine Summable.of_norm_bounded (summable_discreteRenewalSurvival_genSibuyaPMF hlam1 hlam)
    fun r ↦ ?_
  have hnn := discreteRenewalSurvival_nonneg
    (genSibuyaPMF_nonneg (one_le_of_pos_le (by linarith) hlam) (by linarith) hlam) r
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_pow]
  exact mul_le_of_le_one_right hnn (pow_le_one₀ (abs_nonneg u) hu)

/-- Hypergeometric survival generating function:
$\sum_{r=0}^\infty \Phi_{m,\lambda}^{(0)}(r) u^r = {}_2F_1(1, m - \lambda; m; u)$. -/
theorem tsum_discreteRenewalSurvival_genSibuyaPMF_mul_pow {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam ≤ (m : ℝ)) (u : ℝ) :
    ∑' r : ℕ, discreteRenewalSurvival (genSibuyaPMF m lam) r * u ^ r =
      ordinaryHypergeometric (1 : ℝ) ((m : ℝ) - lam) (m : ℝ) u := by
  rw [ordinaryHypergeometric_eq_tsum]
  refine tsum_congr fun r ↦ ?_
  rw [discreteRenewalSurvival_genSibuyaPMF_eq_hypergeometricCoeff hm hlam0 hlam r]
  simp [ordinaryHypergeometricCoefficient]

/-- Survival GF identity against `TauCeti.Probability.pgf`: for $m \ge 1$, $0 < \lambda \le m$,
and $|u| < 1$, $(1 - u) \, {}_2F_1(1, m - \lambda; m; u) = 1 - \bar{\psi}_{m,\lambda}(u)$. -/
theorem one_sub_mul_ordinaryHypergeometric_genSibuya {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam ≤ (m : ℝ)) {u : ℝ} (hu : |u| < 1) :
    (1 - u) * ordinaryHypergeometric (1 : ℝ) ((m : ℝ) - lam) (m : ℝ) u =
      1 - TauCeti.Probability.pgf id (genSibuyaMeasure m lam) u := by
  have hker := isProperDiscreteRenewalKernel_genSibuyaPMF hm hlam0 hlam
  have hsumΦ := summable_discreteRenewalSurvival_genSibuyaPMF_mul_pow_of_abs_lt_one
    hm hlam0 hlam hu
  have hsumψ := summable_genSibuyaPMF_mul_pow hm hlam0 hlam hu.le
  rw [← tsum_discreteRenewalSurvival_genSibuyaPMF_mul_pow hm hlam0 hlam u,
    pgf_id_genSibuyaMeasure_eq hm hlam0 hlam hu.le, sub_mul, one_mul, ← tsum_mul_left,
    hsumΦ.tsum_eq_zero_add, hker.discreteRenewalSurvival_zero, pow_zero, mul_one, add_sub_assoc,
    ← ((summable_nat_add_iff 1).mpr hsumΦ).tsum_sub (hsumΦ.mul_left u),
    hsumψ.tsum_eq_zero_add, genSibuyaPMF_zero, zero_mul, zero_add, sub_eq_add_neg, ← tsum_neg]
  congr 1; refine tsum_congr fun r ↦ ?_
  have hdiff := discreteRenewalSurvival_sub_eq hker.summable (t := r + 1) (Nat.le_add_left 1 r)
  rw [Nat.add_sub_cancel] at hdiff; rw [pow_succ]; linear_combination -(u ^ r * u) * hdiff

/-- Gauss summation evaluation of the survival sequence (`HasSum` form): for $1 < \lambda \le m$,
$\sum_{r=0}^\infty \Phi_{m,\lambda}^{(0)}(r) = \frac{m - 1}{\lambda - 1}$. -/
theorem hasSum_discreteRenewalSurvival_genSibuyaPMF {m : ℕ} {lam : ℝ}
    (hlam1 : 1 < lam) (hlam : lam ≤ (m : ℝ)) :
    HasSum (discreteRenewalSurvival (genSibuyaPMF m lam)) (((m : ℝ) - 1) / (lam - 1)) := by
  have hm := one_le_of_pos_le (by linarith) hlam
  have hG := Real.hasSum_ordinaryHypergeometricCoefficient (a := (1 : ℝ)) (b := (m : ℝ) - lam)
    (c := (m : ℝ)) (fun n ↦ by positivity) (by linarith)
  have hratio : Real.Gamma (m : ℝ) * Real.Gamma ((m : ℝ) - 1 - ((m : ℝ) - lam)) /
      (Real.Gamma ((m : ℝ) - 1) * Real.Gamma ((m : ℝ) - ((m : ℝ) - lam))) =
      ((m : ℝ) - 1) / (lam - 1) := by
    simpa [sub_add_cancel, show (m : ℝ) - 1 - ((m : ℝ) - lam) = lam - 1 by ring,
      show (m : ℝ) - ((m : ℝ) - lam) = lam by ring] using
      gamma_gauss_ratio_one (by linarith : (0 : ℝ) < (m : ℝ) - 1) (sub_pos.mpr hlam1)
  rw [hratio] at hG
  exact hG.congr_fun fun r ↦
    discreteRenewalSurvival_genSibuyaPMF_eq_hypergeometricCoeff hm (by linarith) hlam r

/-- `tsum` form of Gauss summation: for $1 < \lambda \le m$,
$\sum_{r=0}^\infty \Phi_{m,\lambda}^{(0)}(r) = \frac{m - 1}{\lambda - 1}$. -/
theorem tsum_discreteRenewalSurvival_genSibuyaPMF {m : ℕ} {lam : ℝ}
    (hlam1 : 1 < lam) (hlam : lam ≤ (m : ℝ)) :
    ∑' r : ℕ, discreteRenewalSurvival (genSibuyaPMF m lam) r = ((m : ℝ) - 1) / (lam - 1) :=
  (hasSum_discreteRenewalSurvival_genSibuyaPMF hlam1 hlam).tsum_eq

/-- Evaluation ${}_2F_1(1, m - \lambda; m; 1) = \frac{m - 1}{\lambda - 1}$ for
$1 < \lambda \le m$. -/
theorem ordinaryHypergeometric_genSibuya_one {m : ℕ} {lam : ℝ}
    (hlam1 : 1 < lam) (hlam : lam ≤ (m : ℝ)) :
    ordinaryHypergeometric (1 : ℝ) ((m : ℝ) - lam) (m : ℝ) (1 : ℝ) = ((m : ℝ) - 1) / (lam - 1) := by
  rw [← tsum_discreteRenewalSurvival_genSibuyaPMF_mul_pow
    (one_le_of_pos_le (by linarith) hlam) (by linarith) hlam 1]
  simpa using tsum_discreteRenewalSurvival_genSibuyaPMF hlam1 hlam

/-- Shifted PMF factorization for $m, k \ge 1$, $\lambda \in \mathbb{R}$, $j \in \mathbb{N}$:
$\psi_{m,\lambda}(k + j) = \psi_{m,\lambda}(k)
\frac{(1)_j (k + m - 1 - \lambda)_j}{(k + m)_j j!}$. -/
theorem genSibuyaPMF_add_eq_mul_hypergeometricCoeff {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (lam : ℝ) (j : ℕ) :
    genSibuyaPMF m lam (k + j) =
      genSibuyaPMF m lam k *
        ordinaryHypergeometricCoefficient (1 : ℝ) ((k : ℝ) + m - 1 - lam) ((k : ℝ) + m) j := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one.mpr hk
  have hadd : ∀ (a : ℝ) (n : ℕ), (ascPochhammer ℝ (n + j)).eval a =
      (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ j).eval (a + n) := fun a n ↦ by
    rw [← ascPochhammer_mul, eval_mul, eval_comp, eval_add, eval_X, eval_natCast]
  rw [show r + 1 + j = (r + j) + 1 by omega, genSibuyaPMF_succ, genSibuyaPMF_succ,
    ordinaryHypergeometricCoefficient, ascPochhammer_eval_one,
    inv_mul_cancel₀ (by positivity : (j ! : ℝ) ≠ 0), one_mul, hadd ((m : ℝ) - lam) r,
    show r + j + 1 = (r + 1) + j by omega, hadd (m : ℝ) (r + 1),
    show (m : ℝ) - lam + r = ((r + 1 : ℕ) : ℝ) + m - 1 - lam by push_cast; ring,
    show (m : ℝ) + ((r + 1 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) + m by ring]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hkm_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) + m := by positivity
  field_simp [(ascPochhammer_pos (r + 1) _ hm_pos).ne', (ascPochhammer_pos j _ hkm_pos).ne']

/-- Gauss reconfirmation of the hazard rate (`tsum` form) for $m, k \ge 1$ and
$0 < \lambda < m$. -/
theorem discreteRenewalHazard_genSibuyaPMF_eq_inv_tsum {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam : lam < (m : ℝ)) :
    discreteRenewalHazard (genSibuyaPMF m lam) k =
      (∑' r : ℕ, ordinaryHypergeometricCoefficient (1 : ℝ)
        ((k : ℝ) + m - 1 - lam) ((k : ℝ) + m) r)⁻¹ := by
  have hm_r : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hk_r : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [Real.tsum_ordinaryHypergeometricCoefficient (fun n ↦ by positivity) (by linarith),
    show Real.Gamma ((k : ℝ) + m) * Real.Gamma (((k : ℝ) + m) - 1 - ((k : ℝ) + m - 1 - lam)) /
      (Real.Gamma (((k : ℝ) + m) - 1) * Real.Gamma (((k : ℝ) + m) - ((k : ℝ) + m - 1 - lam))) =
      ((k : ℝ) + m - 1) / lam by
      simpa [sub_add_cancel, show (k : ℝ) + m - 1 - ((k : ℝ) + m - 1 - lam) = lam by ring,
        show (k : ℝ) + m - ((k : ℝ) + m - 1 - lam) = lam + 1 by ring] using
        gamma_gauss_ratio_one (by linarith : (0 : ℝ) < (k : ℝ) + m - 1) hlam0,
    inv_div, discreteRenewalHazard_genSibuyaPMF hm hlam0 hlam hk, add_comm (m : ℝ) (k : ℝ)]

/-- Gauss reconfirmation of the hazard rate in hypergeometric form:
$\alpha_k = ({}_2F_1(1, k + m - 1 - \lambda; k + m; 1))^{-1}$. -/
theorem discreteRenewalHazard_genSibuyaPMF_eq_inv_hypergeometric {m k : ℕ} (hm : 1 ≤ m)
    (hk : 1 ≤ k) {lam : ℝ} (hlam0 : 0 < lam) (hlam : lam < (m : ℝ)) :
    discreteRenewalHazard (genSibuyaPMF m lam) k =
      (ordinaryHypergeometric (1 : ℝ) ((k : ℝ) + m - 1 - lam) ((k : ℝ) + m) (1 : ℝ))⁻¹ := by
  rw [ordinaryHypergeometric_eq_tsum]
  simpa [ordinaryHypergeometricCoefficient] using
    discreteRenewalHazard_genSibuyaPMF_eq_inv_tsum hm hk hlam0 hlam

/-! ### Section 2: Raw moments and the sharp finiteness/divergence threshold -/

/-- The `r`-th raw moment series $\sum_{t=0}^\infty t^r \psi_{m,\lambda}(t)$ (taking the
totalized value $0$ when the series diverges). -/
noncomputable def genSibuyaMoment (m : ℕ) (lam : ℝ) (r : ℕ) : ℝ :=
  ∑' t : ℕ, (t : ℝ) ^ r * genSibuyaPMF m lam t

/-- Unfolding formula for `ProbabilityTheory.genSibuyaMoment`. -/
lemma genSibuyaMoment_def (m : ℕ) (lam : ℝ) (r : ℕ) :
    genSibuyaMoment m lam r = ∑' t : ℕ, (t : ℝ) ^ r * genSibuyaPMF m lam t := (rfl)

/-- Zeroth raw moment equals $1$ for $m \ge 1$ and $0 < \lambda \le m$. -/
theorem genSibuyaMoment_zero {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : lam ≤ (m : ℝ)) : genSibuyaMoment m lam 0 = 1 := by
  simpa [genSibuyaMoment_def] using (hasSum_genSibuyaPMF hm hlam0 hlam).tsum_eq

/-- At the deterministic boundary $\lambda = m$ ($m \ge 1$), every raw moment equals $1$. -/
theorem genSibuyaMoment_self {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    genSibuyaMoment m (m : ℝ) r = 1 := by
  rw [genSibuyaMoment_def, show (fun t : ℕ ↦ (t : ℝ) ^ r * genSibuyaPMF m (m : ℝ) t) =
      fun t : ℕ ↦ if t = 1 then (1 : ℝ) else 0 from funext fun t ↦ by
        rw [genSibuyaPMF_self hm t]; split_ifs with h <;> simp [h], tsum_ite_eq]

/-- Extended-real Lebesgue integral of $k \mapsto k^r$ under `genSibuyaMeasure m lam`. -/
theorem lintegral_pow_genSibuyaMeasure (m : ℕ) (lam : ℝ) (r : ℕ) :
    ∫⁻ k : ℕ, (k : ℝ≥0∞) ^ r ∂(genSibuyaMeasure m lam) =
      ∑' t : ℕ, ENNReal.ofReal ((t : ℝ) ^ r * genSibuyaPMF m lam t) := by
  rw [lintegral_countable']
  exact tsum_congr fun t ↦ by
    rw [genSibuyaMeasure_singleton, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]

private lemma isEquivalent_pow_mul_genSibuyaPMF {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam : lam < (m : ℝ)) (r : ℕ) :
    (fun t : ℕ ↦ (t : ℝ) ^ r * genSibuyaPMF m lam t) ~[atTop]
      fun t : ℕ ↦ (lam * Real.Gamma (m : ℝ) / Real.Gamma ((m : ℝ) - lam)) *
        (t : ℝ) ^ ((r : ℝ) - lam - 1) := by
  refine ((IsEquivalent.refl (u := fun t : ℕ ↦ (t : ℝ) ^ r)).mul
    (isEquivalent_genSibuyaPMF hm hlam)).congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  simp only [Pi.mul_apply]; rw [← Real.rpow_natCast (t : ℝ) r, mul_left_comm,
    ← Real.rpow_add (by positivity), show (r : ℝ) + (-lam - 1) = (r : ℝ) - lam - 1 by ring]

/-- Sharp summability threshold for raw moments: for $m \ge 1$, $0 < \lambda < m$, and
$r \in \mathbb{N}$, $\sum_{t=0}^\infty t^r \psi_{m,\lambda}(t)$ converges iff $r < \lambda$. -/
theorem summable_pow_mul_genSibuyaPMF_iff {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam < (m : ℝ)) (r : ℕ) :
    Summable (fun t : ℕ ↦ (t : ℝ) ^ r * genSibuyaPMF m lam t) ↔ (r : ℝ) < lam := by
  have heq := isEquivalent_pow_mul_genSibuyaPMF hm hlam r
  have hC : 0 < lam * Real.Gamma (m : ℝ) / Real.Gamma ((m : ℝ) - lam) :=
    div_pos (mul_pos hlam0 (Real.Gamma_pos_of_pos
      (by exact_mod_cast Nat.pos_of_ne_zero (by omega))))
      (Real.Gamma_pos_of_pos (sub_pos.mpr hlam))
  constructor
  · intro hsum; by_contra hle; push Not at hle
    exact not_summable_of_isEquivalent_mul_rpow hC (by linarith) heq hsum
  · exact fun hr ↦ summable_of_isBigO_nat
      ((Real.summable_nat_rpow.mpr (by linarith : (r : ℝ) - lam - 1 < -1)).mul_left _) heq.isBigO

/-- Summability of $t \mapsto t^r \psi_{m,\lambda}(t)$ for $0 < \lambda \le m$ and
$r < \lambda$. -/
theorem summable_pow_mul_genSibuyaPMF_of_lt {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam ≤ (m : ℝ)) {r : ℕ} (hr : (r : ℝ) < lam) :
    Summable (fun t : ℕ ↦ (t : ℝ) ^ r * genSibuyaPMF m lam t) := by
  rcases eq_or_lt_of_le hlam with rfl | hlt
  · exact summable_of_ne_finset_zero (s := {1}) fun t ht ↦ by
      simp [genSibuyaPMF_self hm t, Finset.mem_singleton.not.mp ht]
  · exact (summable_pow_mul_genSibuyaPMF_iff hm hlam0 hlt r).mpr hr

private lemma integrable_pow_genSibuyaMeasure_iff_summable {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam ≤ (m : ℝ)) (r : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) (genSibuyaMeasure m lam) ↔
      Summable (fun t : ℕ ↦ (t : ℝ) ^ r * genSibuyaPMF m lam t) := by
  have hfin : HasFiniteIntegral (fun k : ℕ ↦ (k : ℝ) ^ r) (genSibuyaMeasure m lam) ↔
      (∑' t : ℕ, ENNReal.ofReal ((t : ℝ) ^ r * genSibuyaPMF m lam t)) ≠ ⊤ := by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ by positivity),
      lintegral_countable', lt_top_iff_ne_top]
    exact iff_of_eq (congrArg (· ≠ ⊤) (tsum_congr fun t ↦ by
      rw [genSibuyaMeasure_singleton, ENNReal.ofReal_mul (by positivity)]))
  rw [← tsum_ofReal_ne_top_iff_summable fun t ↦ mul_nonneg (by positivity)
    (genSibuyaPMF_nonneg hm hlam0.le hlam t), ← hfin]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by fun_prop, h⟩⟩

/-- Sharp integrability threshold under `genSibuyaMeasure`: for $m \ge 1$ and $0 < \lambda < m$,
$k \mapsto k^r$ is integrable iff $r < \lambda$. -/
theorem integrable_pow_genSibuyaMeasure_iff {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam < (m : ℝ)) (r : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) (genSibuyaMeasure m lam) ↔ (r : ℝ) < lam :=
  (integrable_pow_genSibuyaMeasure_iff_summable hm hlam0 hlam.le r).trans
    (summable_pow_mul_genSibuyaPMF_iff hm hlam0 hlam r)

/-- Integrability of $k \mapsto k^r$ under `genSibuyaMeasure m lam` for $0 < \lambda \le m$ and
$r < \lambda$. -/
theorem integrable_pow_genSibuyaMeasure_of_lt {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam ≤ (m : ℝ)) {r : ℕ} (hr : (r : ℝ) < lam) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) (genSibuyaMeasure m lam) :=
  (integrable_pow_genSibuyaMeasure_iff_summable hm hlam0 hlam r).mpr
    (summable_pow_mul_genSibuyaPMF_of_lt hm hlam0 hlam hr)

/-- Bochner integral equals raw moment series when integrable. -/
theorem integral_pow_genSibuyaMeasure_eq_genSibuyaMoment {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam ≤ (m : ℝ)) {r : ℕ}
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) (genSibuyaMeasure m lam)) :
    ∫ k : ℕ, (k : ℝ) ^ r ∂(genSibuyaMeasure m lam) = genSibuyaMoment m lam r := by
  rw [integral_countable hint, genSibuyaMoment_def]
  exact tsum_congr fun t ↦ by
    rw [smul_eq_mul, genSibuyaMeasure_def,
      discreteRenewalMeasure_real_singleton (genSibuyaPMF_nonneg hm hlam0.le hlam) t, mul_comm]

/-- Finiteness threshold for Lebesgue moments: for $m \ge 1$ and $0 < \lambda < m$,
$\int k^r \,\mathrm{d}\mu_{m,\lambda}(k) < \infty \iff r < \lambda$. -/
theorem lintegral_pow_genSibuyaMeasure_lt_top_iff {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam < (m : ℝ)) (r : ℕ) :
    (∫⁻ k : ℕ, (k : ℝ≥0∞) ^ r ∂(genSibuyaMeasure m lam)) < ⊤ ↔ (r : ℝ) < lam := by
  rw [lintegral_pow_genSibuyaMeasure, lt_top_iff_ne_top,
    tsum_ofReal_ne_top_iff_summable (fun t ↦ mul_nonneg (by positivity)
      (genSibuyaPMF_nonneg hm hlam0.le hlam.le t)),
    summable_pow_mul_genSibuyaPMF_iff hm hlam0 hlam r]

/-- Divergence threshold for Lebesgue moments: for $m \ge 1$ and $0 < \lambda < m$,
$\int k^r \,\mathrm{d}\mu_{m,\lambda}(k) = \infty \iff \lambda \le r$. -/
theorem lintegral_pow_genSibuyaMeasure_eq_top_iff {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam < (m : ℝ)) (r : ℕ) :
    (∫⁻ k : ℕ, (k : ℝ≥0∞) ^ r ∂(genSibuyaMeasure m lam)) = ⊤ ↔ lam ≤ (r : ℝ) := by
  rw [← not_iff_not, ← Ne.eq_def, ← lt_top_iff_ne_top, not_le,
    lintegral_pow_genSibuyaMeasure_lt_top_iff hm hlam0 hlam r]

/-- Bridge between Lebesgue moment and `ENNReal.ofReal (genSibuyaMoment m lam r)`. -/
theorem lintegral_pow_genSibuyaMeasure_eq_ofReal {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam ≤ (m : ℝ)) {r : ℕ} (hr : (r : ℝ) < lam) :
    ∫⁻ k : ℕ, (k : ℝ≥0∞) ^ r ∂(genSibuyaMeasure m lam) =
      ENNReal.ofReal (genSibuyaMoment m lam r) := by
  rw [lintegral_pow_genSibuyaMeasure, genSibuyaMoment_def,
    ENNReal.ofReal_tsum_of_nonneg (fun t ↦ mul_nonneg (by positivity)
      (genSibuyaPMF_nonneg hm hlam0.le hlam t))
      (summable_pow_mul_genSibuyaPMF_of_lt hm hlam0 hlam hr)]

/-- Window specialization ($m - 1 < \lambda < m$): integer moments are integrable iff
$r \le m - 1$. -/
theorem integrable_pow_genSibuyaMeasure_iff_le_sub_one {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlo : (m : ℝ) - 1 < lam) (hhi : lam < (m : ℝ)) (r : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) (genSibuyaMeasure m lam) ↔ r ≤ m - 1 := by
  rw [integrable_pow_genSibuyaMeasure_iff hm (by linarith [Nat.one_le_cast (α := ℝ).mpr hm]) hhi r]
  constructor
  · intro hr; have : r < m := by exact_mod_cast lt_trans hr hhi
    omega
  · intro hr
    have : (r : ℝ) ≤ (m : ℝ) - 1 := by rw [← Nat.cast_one, ← Nat.cast_sub hm]; exact_mod_cast hr
    linarith

/-- Window specialization ($m - 1 < \lambda < m$): Lebesgue moments equal $\infty$ iff
$m \le r$. -/
theorem lintegral_pow_genSibuyaMeasure_eq_top_iff_ge {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlo : (m : ℝ) - 1 < lam) (hhi : lam < (m : ℝ)) (r : ℕ) :
    (∫⁻ k : ℕ, (k : ℝ≥0∞) ^ r ∂(genSibuyaMeasure m lam)) = ⊤ ↔ m ≤ r := by
  rw [lintegral_pow_genSibuyaMeasure_eq_top_iff hm
    (by linarith [Nat.one_le_cast (α := ℝ).mpr hm]) hhi r]
  refine ⟨fun hle ↦ ?_, fun hmr ↦ by linarith [show (m : ℝ) ≤ r by exact_mod_cast hmr]⟩
  have hrm : (m : ℝ) - 1 < r := lt_of_lt_of_le hlo hle
  have : m - 1 < r := by rw [← Nat.cast_one, ← Nat.cast_sub hm] at hrm; exact_mod_cast hrm
  omega

/-- Sharp $L^2$-membership criterion: for $m \ge 1$ and $0 < \lambda < m$,
$k \mapsto (k : \mathbb{R})$ lies in $L^2(\mu_{m,\lambda})$ iff $2 < \lambda$. -/
theorem memLp_natCast_two_genSibuyaMeasure_iff {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam < (m : ℝ)) :
    MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (genSibuyaMeasure m lam) ↔ 2 < lam := by
  rw [memLp_two_iff_integrable_sq (by fun_prop : AEStronglyMeasurable _ _)]
  simpa using integrable_pow_genSibuyaMeasure_iff hm hlam0 hlam 2

/-- For $2 < \lambda \le m$, $k \mapsto (k : \mathbb{R})$ belongs to $L^2(\mu_{m,\lambda})$. -/
theorem memLp_natCast_two_genSibuyaMeasure {m : ℕ} {lam : ℝ}
    (hlam2 : 2 < lam) (hlam : lam ≤ (m : ℝ)) :
    MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (genSibuyaMeasure m lam) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop : AEStronglyMeasurable _ _)]
  exact integrable_pow_genSibuyaMeasure_of_lt (one_le_of_pos_le (by linarith) hlam) (by linarith)
    hlam (by norm_num; linarith)

/-- Extended-real variance divergence threshold: for $m \ge 1$ and $0 < \lambda < m$,
`evariance (fun k : ℕ ↦ (k : ℝ)) (genSibuyaMeasure m lam) = ⊤ ↔ lam ≤ 2`. -/
theorem evariance_natCast_genSibuyaMeasure_eq_top_iff {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam < (m : ℝ)) :
    evariance (fun k : ℕ ↦ (k : ℝ)) (genSibuyaMeasure m lam) = ⊤ ↔ lam ≤ 2 := by
  have := isProbabilityMeasure_genSibuyaMeasure hm hlam0 hlam.le
  rw [evariance_eq_top_iff (by fun_prop : AEStronglyMeasurable _ _),
    memLp_natCast_two_genSibuyaMeasure_iff hm hlam0 hlam, not_lt]

/-! ### Section 3: Exact mean, second factorial moment, second moment, and variance -/

/-- Closed-form mean $\langle T \rangle_\lambda = (m - 1) / (\lambda - 1)$. -/
noncomputable def genSibuyaMean (m : ℕ) (lam : ℝ) : ℝ := ((m : ℝ) - 1) / (lam - 1)

/-- Defining formula for `ProbabilityTheory.genSibuyaMean`. -/
lemma genSibuyaMean_def (m : ℕ) (lam : ℝ) :
    genSibuyaMean m lam = ((m : ℝ) - 1) / (lam - 1) := (rfl)

/-- At the deterministic boundary $\lambda = m$ ($m \ge 2$), `genSibuyaMean m m = 1`. -/
@[simp, grind =] lemma genSibuyaMean_self {m : ℕ} (hm : 2 ≤ m) :
    genSibuyaMean m (m : ℝ) = 1 :=
  div_self (by have : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm; linarith)

/-- For $1 < \lambda \le m$, `1 ≤ genSibuyaMean m lam`. -/
theorem one_le_genSibuyaMean {m : ℕ} {lam : ℝ} (hlam1 : 1 < lam) (hlam : lam ≤ (m : ℝ)) :
    1 ≤ genSibuyaMean m lam := by
  rw [genSibuyaMean_def, one_le_div (sub_pos.mpr hlam1)]; linarith

/-- Narrowing limit: for fixed $\mu \in \mathbb{R}$, $\langle T \rangle_{m - 1 + \mu} \to 1$ as
$m \to \infty$. -/
theorem tendsto_genSibuyaMean_atTop (μ : ℝ) :
    Tendsto (fun m : ℕ ↦ genSibuyaMean m ((m : ℝ) - 1 + μ)) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun m : ℕ ↦ (μ - 1) / ((m : ℝ) - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop)
  have hinv := ((tendsto_const_nhds (x := (1 : ℝ))).add hdiv).inv₀ (by norm_num)
  rw [add_zero, inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hm1 : (m : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm; linarith
  rw [genSibuyaMean_def]; field_simp [hm1]; ring

/-- Closed-form second factorial moment coefficient
$B_2^{(\lambda)} = \frac{(m - 1)(m - \lambda)}{(\lambda - 1)(\lambda - 2)}$. -/
noncomputable def genSibuyaB2 (m : ℕ) (lam : ℝ) : ℝ :=
  ((m : ℝ) - 1) * ((m : ℝ) - lam) / ((lam - 1) * (lam - 2))

/-- Defining formula for `ProbabilityTheory.genSibuyaB2`. -/
lemma genSibuyaB2_def (m : ℕ) (lam : ℝ) :
    genSibuyaB2 m lam = ((m : ℝ) - 1) * ((m : ℝ) - lam) / ((lam - 1) * (lam - 2)) := (rfl)

/-- Ratio formula: $B_2^{(\lambda)} = \langle T \rangle_\lambda (m - \lambda) / (\lambda - 2)$. -/
theorem genSibuyaB2_eq_mean_mul (m : ℕ) (lam : ℝ) :
    genSibuyaB2 m lam = genSibuyaMean m lam * (((m : ℝ) - lam) / (lam - 2)) := by
  rw [genSibuyaB2_def, genSibuyaMean_def, div_mul_div_comm]

/-- Nonnegativity of `genSibuyaB2 m lam` for $2 < \lambda \le m$. -/
theorem genSibuyaB2_nonneg {m : ℕ} {lam : ℝ} (hlam2 : 2 < lam) (hlam : lam ≤ (m : ℝ)) :
    0 ≤ genSibuyaB2 m lam :=
  div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hlam))
    (mul_nonneg (by linarith) (sub_nonneg.mpr hlam2.le))

/-- Vanishing of `genSibuyaB2` at the deterministic boundary $\lambda = m$. -/
@[simp, grind =] lemma genSibuyaB2_self (m : ℕ) : genSibuyaB2 m (m : ℝ) = 0 := by
  simp [genSibuyaB2_def]

/-- Closed-form variance
$\mathcal{V}_\lambda = \frac{\lambda (m - 1) (m - \lambda)}{(\lambda - 1)^2 (\lambda - 2)}$. -/
noncomputable def genSibuyaVar (m : ℕ) (lam : ℝ) : ℝ :=
  lam * ((m : ℝ) - 1) * ((m : ℝ) - lam) / ((lam - 1) ^ 2 * (lam - 2))

/-- Defining formula for `ProbabilityTheory.genSibuyaVar`. -/
lemma genSibuyaVar_def (m : ℕ) (lam : ℝ) :
    genSibuyaVar m lam =
      lam * ((m : ℝ) - 1) * ((m : ℝ) - lam) / ((lam - 1) ^ 2 * (lam - 2)) := (rfl)

/-- Ratio representation $\mathcal{V}_\lambda = \frac{\lambda}{\lambda - 1} B_2^{(\lambda)}$. -/
theorem genSibuyaVar_eq_mul_genSibuyaB2 (m : ℕ) (lam : ℝ) :
    genSibuyaVar m lam = (lam / (lam - 1)) * genSibuyaB2 m lam := by
  rw [genSibuyaVar_def, genSibuyaB2_def, div_mul_div_comm]; congr 1 <;> ring

/-- Nonnegativity of `genSibuyaVar m lam` for $2 < \lambda \le m$. -/
theorem genSibuyaVar_nonneg {m : ℕ} {lam : ℝ} (hlam2 : 2 < lam) (hlam : lam ≤ (m : ℝ)) :
    0 ≤ genSibuyaVar m lam :=
  div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sub_nonneg.mpr hlam))
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hlam2.le))

/-- Vanishing of `genSibuyaVar` at the deterministic boundary $\lambda = m$. -/
@[simp, grind =] lemma genSibuyaVar_self (m : ℕ) : genSibuyaVar m (m : ℝ) = 0 := by
  simp [genSibuyaVar_def]

/-- Exact first moment (`HasSum` form): for $1 < \lambda \le m$,
$\sum_{t=0}^\infty t \psi_{m,\lambda}(t) = \frac{m - 1}{\lambda - 1}$. -/
theorem hasSum_natCast_mul_genSibuyaPMF {m : ℕ} {lam : ℝ}
    (hlam1 : 1 < lam) (hlam : lam ≤ (m : ℝ)) :
    HasSum (fun t : ℕ ↦ (t : ℝ) * genSibuyaPMF m lam t) (genSibuyaMean m lam) := by
  have hm := one_le_of_pos_le (by linarith) hlam
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hψ := (hasSum_nat_add_iff' 1).mpr (hasSum_genSibuyaPMF hm (by linarith) hlam)
  simp only [Finset.sum_range_one, genSibuyaPMF_zero, sub_zero] at hψ
  have hsub := ((hasSum_discreteRenewalSurvival_genSibuyaPMF hlam1 hlam).mul_left lam).sub
    (hψ.mul_left ((m : ℝ) - 1))
  rw [show lam * (((m : ℝ) - 1) / (lam - 1)) - ((m : ℝ) - 1) * 1 = genSibuyaMean m lam by
    rw [genSibuyaMean_def]; field_simp [(by linarith : lam - 1 ≠ 0)]; ring] at hsub
  have hshift : HasSum (fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ) * genSibuyaPMF m lam (t + 1))
      (genSibuyaMean m lam) := hsub.congr_fun fun t ↦ by
    rw [discreteRenewalSurvival_genSibuyaPMF hm (by linarith) hlam t, genSibuyaPMF_succ,
      ascPochhammer_eval_succ_right_real (m : ℝ) t]
    push_cast; field_simp [(ascPochhammer_pos t _ hm_pos).ne', (by positivity : (m : ℝ) + t ≠ 0)]
    ring
  simpa using (hasSum_nat_add_iff' 1 (f := fun t : ℕ ↦ (t : ℝ) * genSibuyaPMF m lam t)).mp
    (by simpa [Finset.sum_range_one] using hshift)

/-- Exact first moment (`tsum` form): for $1 < \lambda \le m$,
$\sum_{t=0}^\infty t \psi_{m,\lambda}(t) = \frac{m - 1}{\lambda - 1}$. -/
theorem tsum_natCast_mul_genSibuyaPMF {m : ℕ} {lam : ℝ}
    (hlam1 : 1 < lam) (hlam : lam ≤ (m : ℝ)) :
    ∑' t : ℕ, (t : ℝ) * genSibuyaPMF m lam t = genSibuyaMean m lam :=
  (hasSum_natCast_mul_genSibuyaPMF hlam1 hlam).tsum_eq

/-- Hypergeometric five-link identity for the first moment: for $1 < \lambda \le m$,
$\sum_{t=0}^\infty t \psi_{m,\lambda}(t) = \lambda \, {}_2F_1(1, m - \lambda; m; 1) - (m - 1)$. -/
theorem tsum_natCast_mul_genSibuyaPMF_eq_hypergeometric_sub {m : ℕ} {lam : ℝ}
    (hlam1 : 1 < lam) (hlam : lam ≤ (m : ℝ)) :
    ∑' t : ℕ, (t : ℝ) * genSibuyaPMF m lam t =
      lam * ordinaryHypergeometric (1 : ℝ) ((m : ℝ) - lam) (m : ℝ) (1 : ℝ) - ((m : ℝ) - 1) := by
  rw [tsum_natCast_mul_genSibuyaPMF hlam1 hlam, ordinaryHypergeometric_genSibuya_one hlam1 hlam,
    genSibuyaMean_def]; field_simp [(by linarith : lam - 1 ≠ 0)]; ring

/-- Bochner expectation under `genSibuyaMeasure`: for $1 < \lambda \le m$,
$\int k \,\mathrm{d}\mu_{m,\lambda}(k) = \frac{m - 1}{\lambda - 1}$. -/
theorem integral_natCast_genSibuyaMeasure {m : ℕ} {lam : ℝ}
    (hlam1 : 1 < lam) (hlam : lam ≤ (m : ℝ)) :
    ∫ k : ℕ, (k : ℝ) ∂(genSibuyaMeasure m lam) = genSibuyaMean m lam := by
  have hm := one_le_of_pos_le (by linarith) hlam
  have h := integral_pow_genSibuyaMeasure_eq_genSibuyaMoment hm (by linarith) hlam
    (integrable_pow_genSibuyaMeasure_of_lt hm (by linarith) hlam (r := 1) (by simpa))
  rw [genSibuyaMoment_def] at h
  simpa [pow_one] using h.trans (by simpa [pow_one] using tsum_natCast_mul_genSibuyaPMF hlam1 hlam)

/-- Left-hand derivative of the PGF at $u = 1$: for $1 < \lambda \le m$,
$\lim_{u \to 1^-} \bar{\psi}_{m,\lambda}'(u) = \langle T \rangle_\lambda$. -/
theorem tendsto_deriv_pgf_id_genSibuyaMeasure_nhdsLT_one {m : ℕ} {lam : ℝ}
    (hlam1 : 1 < lam) (hlam : lam ≤ (m : ℝ)) :
    Tendsto (fun u : ℝ ↦ deriv (TauCeti.Probability.pgf id (genSibuyaMeasure m lam)) u)
      (𝓝[<] 1) (𝓝 (genSibuyaMean m lam)) := by
  have hm := one_le_of_pos_le (by linarith) hlam
  have := isProbabilityMeasure_genSibuyaMeasure hm (by linarith) hlam
  simpa [iteratedDeriv_one, Nat.descFactorial_one,
    integral_natCast_genSibuyaMeasure hlam1 hlam] using
    TauCeti.Probability.tendsto_iteratedDeriv_pgf_nhdsLT_one_of_integrable_pow_natCast
      (integrable_pow_genSibuyaMeasure_of_lt hm (by linarith) hlam (r := 1) (by simpa))

private lemma partial_sum_second_moment_identity {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) (N : ℕ) :
    ∑ t ∈ Finset.range N,
        ((lam - 2) * (t : ℝ) ^ 2 - (2 * (m : ℝ) - lam - 2) * t) * genSibuyaPMF m lam t +
      ((N : ℝ) - 1) * N * ((N : ℝ) + m - 1) * genSibuyaPMF m lam N = 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    rcases eq_or_ne N 0 with rfl | hN
    · simp at ih ⊢
    · have hrec := genSibuyaPMF_succ_recurrence hm lam (Nat.pos_of_ne_zero hN)
      push_cast; linear_combination ih + (N : ℝ) * ((N : ℝ) + 1) * hrec

private lemma tendsto_cubic_mul_genSibuyaPMF_zero {m : ℕ} {lam : ℝ}
    (hlam2 : 2 < lam) (hlam : lam ≤ (m : ℝ)) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) - 1) * N * ((N : ℝ) + m - 1) * genSibuyaPMF m lam N)
      atTop (𝓝 0) := by
  have hm := one_le_of_pos_le (by linarith) hlam
  rcases eq_or_lt_of_le hlam with rfl | hlt
  · exact tendsto_atTop_of_eventually_const (i₀ := 2) fun N hN ↦ by
      rw [genSibuyaPMF_self hm N, ite_eq_right (fun h ↦ by omega), mul_zero]
  · have hcube : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 3 * genSibuyaPMF m lam N) atTop (𝓝 0) := by
      have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr hlam2)).comp
        tendsto_natCast_atTop_atTop).const_mul (lam * Real.Gamma m / Real.Gamma ((m : ℝ) - lam))
      rw [mul_zero] at h
      exact (isEquivalent_pow_mul_genSibuyaPMF hm hlt 3).symm.tendsto_nhds
        (h.congr fun N ↦ by simp [show (3 : ℝ) - lam - 1 = -(lam - 2) by ring])
    have hprod : Tendsto (fun N : ℕ ↦ (1 - 1 / (N : ℝ)) * (1 + ((m : ℝ) - 1) / (N : ℝ)) *
        ((N : ℝ) ^ 3 * genSibuyaPMF m lam N)) atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (m : ℝ) - 1)).div_atTop
            tendsto_natCast_atTop_atTop))).mul hcube
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    field_simp [(by positivity : (N : ℝ) ≠ 0)]; ring

/-- Exact second raw moment (`tsum` form): for $2 < \lambda \le m$,
$\sum_{t=0}^\infty t^2 \psi_{m,\lambda}(t) =
\frac{(m - 1)(2 m - \lambda - 2)}{(\lambda - 1)(\lambda - 2)}$. -/
theorem tsum_sq_mul_genSibuyaPMF {m : ℕ} {lam : ℝ}
    (hlam2 : 2 < lam) (hlam : lam ≤ (m : ℝ)) :
    ∑' t : ℕ, (t : ℝ) ^ 2 * genSibuyaPMF m lam t =
      ((m : ℝ) - 1) * (2 * (m : ℝ) - lam - 2) / ((lam - 1) * (lam - 2)) := by
  have hm := one_le_of_pos_le (by linarith) hlam
  have hs2 := summable_pow_mul_genSibuyaPMF_of_lt hm (by linarith) hlam (r := 2)
    (by norm_num; linarith)
  have hcomb : HasSum (fun t : ℕ ↦ ((lam - 2) * (t : ℝ) ^ 2 - (2 * (m : ℝ) - lam - 2) * t) *
        genSibuyaPMF m lam t)
      ((lam - 2) * (∑' t : ℕ, (t : ℝ) ^ 2 * genSibuyaPMF m lam t) -
        (2 * (m : ℝ) - lam - 2) * genSibuyaMean m lam) :=
    ((hs2.hasSum.mul_left (lam - 2)).sub ((hasSum_natCast_mul_genSibuyaPMF (by linarith)
      hlam).mul_left (2 * (m : ℝ) - lam - 2))).congr_fun fun t ↦ by ring
  have hneg := (tendsto_cubic_mul_genSibuyaPMF_zero hlam2 hlam).neg; rw [neg_zero] at hneg
  have heq := tendsto_nhds_unique hcomb.tendsto_sum_nat
    (hneg.congr fun N ↦ by linarith [partial_sum_second_moment_identity hm lam N])
  rw [genSibuyaMean_def] at heq
  rw [show ∑' t : ℕ, (t : ℝ) ^ 2 * genSibuyaPMF m lam t =
      (2 * (m : ℝ) - lam - 2) * (((m : ℝ) - 1) / (lam - 1)) / (lam - 2) by
    rw [eq_div_iff (by linarith : lam - 2 ≠ 0)]; linarith]
  field_simp [(by linarith : lam - 1 ≠ 0), (by linarith : lam - 2 ≠ 0)]

/-- Bochner second raw moment under `genSibuyaMeasure`: for $2 < \lambda \le m$,
$\int k^2 \,\mathrm{d}\mu_{m,\lambda}(k) = 2 B_2^{(\lambda)} + \langle T \rangle_\lambda$. -/
theorem integral_sq_genSibuyaMeasure {m : ℕ} {lam : ℝ}
    (hlam2 : 2 < lam) (hlam : lam ≤ (m : ℝ)) :
    ∫ k : ℕ, (k : ℝ) ^ 2 ∂(genSibuyaMeasure m lam) =
      2 * genSibuyaB2 m lam + genSibuyaMean m lam := by
  have hm := one_le_of_pos_le (by linarith) hlam
  rw [integral_pow_genSibuyaMeasure_eq_genSibuyaMoment hm (by linarith) hlam
    (integrable_pow_genSibuyaMeasure_of_lt hm (by linarith) hlam (r := 2) (by norm_num; linarith)),
    genSibuyaMoment_def, tsum_sq_mul_genSibuyaPMF hlam2 hlam, genSibuyaB2_def, genSibuyaMean_def]
  field_simp [(by linarith : lam - 1 ≠ 0), (by linarith : lam - 2 ≠ 0)]; ring

/-- Second binomial (factorial) moment identity: for $2 < \lambda \le m$,
$\sum_{t=0}^\infty \frac{t (t - 1)}{2} \psi_{m,\lambda}(t) = B_2^{(\lambda)}$. -/
theorem tsum_choose_two_mul_genSibuyaPMF {m : ℕ} {lam : ℝ}
    (hlam2 : 2 < lam) (hlam : lam ≤ (m : ℝ)) :
    ∑' t : ℕ, ((t : ℝ) * ((t : ℝ) - 1) / 2) * genSibuyaPMF m lam t = genSibuyaB2 m lam := by
  have hs1 := (hasSum_natCast_mul_genSibuyaPMF (by linarith) hlam).summable
  have hs2 := summable_pow_mul_genSibuyaPMF_of_lt (one_le_of_pos_le (by linarith) hlam)
    (by linarith) hlam (r := 2) (by norm_num; linarith)
  have hsub := ((hs2.hasSum.mul_left (1 / 2 : ℝ)).sub (hs1.hasSum.mul_left (1 / 2 : ℝ))).tsum_eq
  rw [show (fun t : ℕ ↦ ((t : ℝ) * ((t : ℝ) - 1) / 2) * genSibuyaPMF m lam t) =
      fun t : ℕ ↦ (1 / 2 : ℝ) * ((t : ℝ) ^ 2 * genSibuyaPMF m lam t) -
        (1 / 2 : ℝ) * ((t : ℝ) * genSibuyaPMF m lam t) from funext fun t ↦ by ring,
    hsub, tsum_sq_mul_genSibuyaPMF hlam2 hlam, tsum_natCast_mul_genSibuyaPMF (by linarith) hlam,
    genSibuyaMean_def, genSibuyaB2_def]
  field_simp [(by linarith : lam - 1 ≠ 0), (by linarith : lam - 2 ≠ 0)]; ring

/-- Left-hand second derivative of the PGF at $u = 1$: for $2 < \lambda \le m$,
$\lim_{u \to 1^-} \frac{1}{2} \bar{\psi}_{m,\lambda}''(u) = B_2^{(\lambda)}$. -/
theorem tendsto_half_iteratedDeriv_two_pgf_genSibuyaMeasure {m : ℕ} {lam : ℝ}
    (hlam2 : 2 < lam) (hlam : lam ≤ (m : ℝ)) :
    Tendsto (fun u : ℝ ↦ (1 / 2 : ℝ) *
        iteratedDeriv 2 (TauCeti.Probability.pgf id (genSibuyaMeasure m lam)) u)
      (𝓝[<] 1) (𝓝 (genSibuyaB2 m lam)) := by
  have hm := one_le_of_pos_le (by linarith) hlam
  have := isProbabilityMeasure_genSibuyaMeasure hm (by linarith) hlam
  have hint := integrable_pow_genSibuyaMeasure_of_lt hm (by linarith) hlam (r := 2)
    (by norm_num; linarith)
  have h := (TauCeti.Probability.tendsto_iteratedDeriv_pgf_nhdsLT_one_of_integrable_pow_natCast
    hint).const_mul (1 / 2 : ℝ)
  have hdesc : (1 / 2 : ℝ) * ∫ k : ℕ, (k.descFactorial 2 : ℝ) ∂(genSibuyaMeasure m lam) =
      genSibuyaB2 m lam := by
    rw [integral_countable (TauCeti.Probability.integrable_descFactorial_of_integrable_pow_natCast
      hint), ← tsum_mul_left, ← tsum_choose_two_mul_genSibuyaPMF hlam2 hlam]
    refine tsum_congr fun k ↦ ?_
    rw [smul_eq_mul, genSibuyaMeasure_def,
      discreteRenewalMeasure_real_singleton (genSibuyaPMF_nonneg hm (by linarith) hlam) k]
    cases k with
    | zero => simp
    | succ k => simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.add_sub_cancel,
        mul_one]; push_cast; ring
  rwa [hdesc] at h

/-- Closed-form variance via `ProbabilityTheory.variance`: for $2 < \lambda \le m$,
$\mathrm{Var}[T] = \frac{\lambda (m - 1)(m - \lambda)}{(\lambda - 1)^2 (\lambda - 2)}$. -/
theorem variance_natCast_genSibuyaMeasure {m : ℕ} {lam : ℝ}
    (hlam2 : 2 < lam) (hlam : lam ≤ (m : ℝ)) :
    ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) (genSibuyaMeasure m lam) =
      genSibuyaVar m lam := by
  have := isProbabilityMeasure_genSibuyaMeasure (one_le_of_pos_le (by linarith) hlam)
    (by linarith) hlam
  rw [variance_eq_sub (memLp_natCast_two_genSibuyaMeasure hlam2 hlam),
    show ∫ k : ℕ, ((fun n : ℕ ↦ (n : ℝ)) ^ 2) k ∂(genSibuyaMeasure m lam) =
      2 * genSibuyaB2 m lam + genSibuyaMean m lam from integral_sq_genSibuyaMeasure hlam2 hlam,
    integral_natCast_genSibuyaMeasure (by linarith) hlam, genSibuyaB2_def,
    genSibuyaMean_def, genSibuyaVar_def]
  field_simp [(by linarith : lam - 1 ≠ 0), (by linarith : lam - 2 ≠ 0)]; ring

/-- At the deterministic boundary $\lambda = m$ ($m \ge 1$), the variance vanishes. -/
theorem variance_natCast_genSibuyaMeasure_self {m : ℕ} (hm : 1 ≤ m) :
    ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) (genSibuyaMeasure m (m : ℝ)) = 0 := by
  rw [genSibuyaMeasure_self hm, variance_eq_integral (by fun_prop : AEMeasurable _ _)]
  simp [integral_dirac]

/-! ### Section 4: Three-regime `u → 1⁻` asymptotic expansions of the PGF -/

/-- Smooth rational regular part
$R_{m,\lambda}(u) = H_{m,\lambda}(u) / (u^{m - 1} H_{m,\lambda}(1))$ of the PGF. -/
noncomputable def genSibuyaRegularPart (m : ℕ) (lam u : ℝ) : ℝ :=
  (genSibuyaTruncPoly m lam 1)⁻¹ * (genSibuyaTruncPoly m lam u / u ^ (m - 1))

/-- Defining formula for `ProbabilityTheory.genSibuyaRegularPart`. -/
lemma genSibuyaRegularPart_def (m : ℕ) (lam u : ℝ) :
    genSibuyaRegularPart m lam u =
      (genSibuyaTruncPoly m lam 1)⁻¹ * (genSibuyaTruncPoly m lam u / u ^ (m - 1)) := (rfl)

/-- Degree-$(m - 1)$ Taylor polynomial of `genSibuyaRegularPart m lam` about $u = 1$. -/
noncomputable def genSibuyaRegularTaylorPoly (m : ℕ) (lam u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m,
    ((j ! : ℝ)⁻¹ * iteratedDeriv j (genSibuyaRegularPart m lam) 1) * (u - 1) ^ j

/-- Defining formula for `ProbabilityTheory.genSibuyaRegularTaylorPoly`. -/
lemma genSibuyaRegularTaylorPoly_def (m : ℕ) (lam u : ℝ) :
    genSibuyaRegularTaylorPoly m lam u =
      ∑ j ∈ Finset.range m,
        ((j ! : ℝ)⁻¹ * iteratedDeriv j (genSibuyaRegularPart m lam) 1) * (u - 1) ^ j := (rfl)

/-- Exact splitting of the PGF into regular and singular parts for $m \ge 1$,
$m - 1 < \lambda \le m$, $|u| \le 1$, and $u \ne 0$. -/
theorem pgf_id_genSibuyaMeasure_eq_regularPart_sub {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlo : (m : ℝ) - 1 < lam) (hhi : lam ≤ (m : ℝ)) {u : ℝ} (hu : |u| ≤ 1) (hu0 : u ≠ 0) :
    TauCeti.Probability.pgf id (genSibuyaMeasure m lam) u =
      genSibuyaRegularPart m lam u -
        (genSibuyaTruncPoly m lam 1)⁻¹ * ((1 - u) ^ lam / u ^ (m - 1)) := by
  have hupow : u ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) hu0
  rw [genSibuyaRegularPart_def]; apply mul_left_cancel₀ hupow
  rw [pow_mul_pgf_id_genSibuyaMeasure hm hlo hhi hu]; field_simp [hupow]

/-- Smoothness of `genSibuyaRegularPart m lam` on $(1/2, 3/2)$. -/
theorem contDiffOn_genSibuyaRegularPart (m : ℕ) (lam : ℝ) :
    ContDiffOn ℝ ⊤ (genSibuyaRegularPart m lam) (Set.Ioo (1 / 2 : ℝ) (3 / 2)) := by
  have hpoly : ContDiff ℝ ⊤ (genSibuyaTruncPoly m lam) := by
    rw [show genSibuyaTruncPoly m lam = fun u ↦
        ∑ r ∈ Finset.range m, ((ascPochhammer ℝ r).eval (-lam) / (r ! : ℝ)) * u ^ r from
      funext (genSibuyaTruncPoly_def m lam)]
    fun_prop
  exact contDiffOn_const.mul (hpoly.contDiffOn.div
    (by fun_prop : ContDiff ℝ ⊤ (fun u : ℝ ↦ u ^ (m - 1))).contDiffOn
    fun u hu ↦ pow_ne_zero (m - 1) (by linarith [hu.1]))

/-- Value at $u = 1$: for $m \ge 1$ and $\lambda > m - 1$, $R_{m,\lambda}(1) = 1$. -/
@[simp, grind =] theorem genSibuyaRegularPart_one {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlo : (m : ℝ) - 1 < lam) : genSibuyaRegularPart m lam 1 = 1 := by
  rw [genSibuyaRegularPart_def, one_pow, div_one,
    inv_mul_cancel₀ (genSibuyaTruncPoly_at_one_ne_zero hm hlo)]

private lemma genSibuyaRegularPart_mul_pow_ev (m : ℕ) (lam : ℝ) :
    (fun u : ℝ ↦ genSibuyaRegularPart m lam u * u ^ (m - 1)) =ᶠ[𝓝 1]
      fun u : ℝ ↦ (genSibuyaTruncPoly m lam 1)⁻¹ * genSibuyaTruncPoly m lam u := by
  filter_upwards [isOpen_Ioo.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioo (1 / 2) (3 / 2))] with u hu
  rw [genSibuyaRegularPart_def, mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero (m - 1) (by linarith [hu.1]))]

/-- First derivative at $u = 1$: for $m \ge 2$ and $\lambda > m - 1$,
$R_{m,\lambda}'(1) = \langle T \rangle_\lambda = (m - 1) / (\lambda - 1)$. -/
theorem deriv_genSibuyaRegularPart_one {m : ℕ} (hm : 2 ≤ m) {lam : ℝ}
    (hlo : (m : ℝ) - 1 < lam) :
    deriv (genSibuyaRegularPart m lam) 1 = genSibuyaMean m lam := by
  have hm1 : 1 ≤ m := by omega
  have h1 := (genSibuyaRegularPart_mul_pow_ev m lam).iteratedDeriv_eq 1
  have hR : ContDiffAt ℝ 1 (genSibuyaRegularPart m lam) 1 :=
    ((contDiffOn_genSibuyaRegularPart m lam).contDiffAt (isOpen_Ioo.mem_nhds (by norm_num))).of_le
      (by simp)
  have hP : ContDiffAt ℝ 1 (fun u : ℝ ↦ u ^ (m - 1)) 1 :=
    (by fun_prop : ContDiff ℝ 1 _).contDiffAt
  rw [iteratedDeriv_fun_mul hR hP, iteratedDeriv_const_mul_field] at h1
  simp only [Finset.sum_range_succ, Finset.sum_range_one, Nat.choose_zero_right, Nat.choose_self,
    Nat.sub_zero, Nat.sub_self, iteratedDeriv_zero, iteratedDeriv_one, iteratedDeriv_pow,
    Nat.descFactorial_zero, Nat.descFactorial_one, Nat.cast_one, one_pow, mul_one, one_mul,
    genSibuyaRegularPart_one hm1 hlo, Nat.cast_sub hm1, ← div_eq_inv_mul] at h1
  have hlam1 : lam ≠ 1 := by have : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm; linarith
  rw [deriv_genSibuyaTruncPoly_one_div hm1 hlo hlam1] at h1
  rw [genSibuyaMean_def, show deriv (genSibuyaRegularPart m lam) 1 =
    lam * ((m : ℝ) - 1) / (lam - 1) - ((m : ℝ) - 1) by linarith]
  field_simp [sub_ne_zero.mpr hlam1]; ring

private lemma iteratedDeriv_two_genSibuyaTruncPoly_one_div {m : ℕ} (hm : 3 ≤ m) {lam : ℝ}
    (hlo : (m : ℝ) - 1 < lam) :
    iteratedDeriv 2 (genSibuyaTruncPoly m lam) 1 / genSibuyaTruncPoly m lam 1 =
      lam * ((m : ℝ) - 1) * ((m : ℝ) - 2) / (lam - 2) := by
  have hm1 : 1 ≤ m := by omega
  have hm_sub : 1 ≤ m - 1 := by omega
  have hm_r : (3 : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hlo' : ((m - 1 : ℕ) : ℝ) - 1 < lam - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]; linarith
  have h1 := deriv_genSibuyaTruncPoly_one_div hm1 hlo (by linarith)
  have h2 := deriv_genSibuyaTruncPoly_one_div hm_sub hlo' (by linarith)
  rw [deriv_genSibuyaTruncPoly] at h1 h2
  rw [iteratedDeriv_genSibuyaTruncPoly, show (2 : ℕ) = 1 + 1 from rfl,
    ascPochhammer_eval_succ_right_real, ascPochhammer_one, eval_X, Nat.cast_one,
    show ((1 + 1 : ℕ) : ℝ) = (2 : ℝ) by norm_num]
  have hprod : ((-lam) * genSibuyaTruncPoly (m - 1) (lam - 1) 1 / genSibuyaTruncPoly m lam 1) *
      ((-(lam - 1)) * genSibuyaTruncPoly (m - 1 - 1) (lam - 1 - 1) 1 /
        genSibuyaTruncPoly (m - 1) (lam - 1) 1) =
      (-lam) * (-lam + 1) * genSibuyaTruncPoly (m - 2) (lam - 2) 1 /
        genSibuyaTruncPoly m lam 1 := by
    rw [show m - 1 - 1 = m - 2 by omega, show lam - 1 - 1 = lam - 2 by ring]
    field_simp [genSibuyaTruncPoly_at_one_ne_zero hm1 hlo,
      genSibuyaTruncPoly_at_one_ne_zero hm_sub hlo']; ring
  rw [← hprod, h1, h2, Nat.cast_sub hm1, Nat.cast_one, show lam - 1 - 1 = lam - 2 by ring]
  field_simp [(by linarith : lam - 1 ≠ 0), (by linarith : lam - 2 ≠ 0)]; ring

/-- Second derivative at $u = 1$: for $m \ge 3$ and $\lambda > m - 1$,
$R_{m,\lambda}''(1) = 2 B_2^{(\lambda)}$. -/
theorem iteratedDeriv_two_genSibuyaRegularPart_one {m : ℕ} (hm : 3 ≤ m) {lam : ℝ}
    (hlo : (m : ℝ) - 1 < lam) :
    iteratedDeriv 2 (genSibuyaRegularPart m lam) 1 = 2 * genSibuyaB2 m lam := by
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm_r : (3 : ℝ) ≤ m := Nat.cast_le.mpr hm
  have h2 := (genSibuyaRegularPart_mul_pow_ev m lam).iteratedDeriv_eq 2
  have hR : ContDiffAt ℝ 2 (genSibuyaRegularPart m lam) 1 :=
    ((contDiffOn_genSibuyaRegularPart m lam).contDiffAt (isOpen_Ioo.mem_nhds (by norm_num))).of_le
      (by simp)
  have hP : ContDiffAt ℝ 2 (fun u : ℝ ↦ u ^ (m - 1)) 1 :=
    (by fun_prop : ContDiff ℝ 2 _).contDiffAt
  rw [iteratedDeriv_fun_mul hR hP, iteratedDeriv_const_mul_field] at h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_self, iteratedDeriv_zero, iteratedDeriv_one,
    iteratedDeriv_pow, Nat.descFactorial_zero, Nat.descFactorial_succ, Nat.sub_zero, Nat.sub_self,
    one_pow, mul_one, genSibuyaRegularPart_one hm1 hlo, deriv_genSibuyaRegularPart_one hm2 hlo,
    ← div_eq_inv_mul, iteratedDeriv_two_genSibuyaTruncPoly_one_div hm hlo, genSibuyaMean_def,
    Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at h2
  have hsub1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1]; norm_num
  have hsub2 : ((m - 1 - 1 : ℕ) : ℝ) = (m : ℝ) - 2 := by
    rw [show m - 1 - 1 = m - 2 by omega, Nat.cast_sub hm2]; norm_num
  rw [hsub2, hsub1] at h2
  rw [genSibuyaB2_def, show iteratedDeriv 2 (genSibuyaRegularPart m lam) 1 =
    lam * ((m : ℝ) - 1) * ((m : ℝ) - 2) / (lam - 2) -
      2 * (((m : ℝ) - 1) / (lam - 1)) * ((m : ℝ) - 1) - ((m : ℝ) - 1) * ((m : ℝ) - 2) by linarith]
  field_simp [(by linarith : lam - 1 ≠ 0), (by linarith : lam - 2 ≠ 0)]; ring

private lemma taylor_sum_two_eq {m : ℕ} (hm : 2 ≤ m) {lam : ℝ} (hlo : (m : ℝ) - 1 < lam) (u : ℝ) :
    ∑ j ∈ Finset.range 2,
      ((j ! : ℝ)⁻¹ * iteratedDeriv j (genSibuyaRegularPart m lam) 1) * (u - 1) ^ j =
      1 - genSibuyaMean m lam * (1 - u) := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, iteratedDeriv_zero,
    iteratedDeriv_one, pow_zero, pow_one, mul_one, one_mul,
    genSibuyaRegularPart_one (by omega) hlo, deriv_genSibuyaRegularPart_one hm hlo]; ring

private lemma taylor_sum_three_eq {m : ℕ} (hm : 3 ≤ m) {lam : ℝ} (hlo : (m : ℝ) - 1 < lam)
    (u : ℝ) :
    ∑ j ∈ Finset.range 3,
      ((j ! : ℝ)⁻¹ * iteratedDeriv j (genSibuyaRegularPart m lam) 1) * (u - 1) ^ j =
      1 - genSibuyaMean m lam * (1 - u) + genSibuyaB2 m lam * (1 - u) ^ 2 := by
  rw [Finset.sum_range_succ, taylor_sum_two_eq (by omega) hlo u,
    iteratedDeriv_two_genSibuyaRegularPart_one hm hlo]; norm_num [Nat.factorial_two]; ring

/-- Evaluation of `genSibuyaRegularTaylorPoly 2`: for $1 < \lambda$,
$P_{2,\lambda}(u) = 1 - \langle T \rangle_\lambda (1 - u)$. -/
theorem genSibuyaRegularTaylorPoly_two {lam : ℝ} (hlam1 : 1 < lam) (u : ℝ) :
    genSibuyaRegularTaylorPoly 2 lam u = 1 - genSibuyaMean 2 lam * (1 - u) :=
  taylor_sum_two_eq (m := 2) le_rfl (by norm_num; linarith) u

/-- Evaluation of `genSibuyaRegularTaylorPoly 3`: for $2 < \lambda$,
$P_{3,\lambda}(u) = 1 - \langle T \rangle_\lambda (1 - u) + B_2^{(\lambda)} (1 - u)^2$. -/
theorem genSibuyaRegularTaylorPoly_three {lam : ℝ} (hlam2 : 2 < lam) (u : ℝ) :
    genSibuyaRegularTaylorPoly 3 lam u =
      1 - genSibuyaMean 3 lam * (1 - u) + genSibuyaB2 3 lam * (1 - u) ^ 2 :=
  taylor_sum_three_eq (m := 3) le_rfl (by norm_num; linarith) u

private lemma isBigO_regularPart_sub_taylor_sum (m : ℕ) (lam : ℝ) (k : ℕ) :
    (fun u : ℝ ↦ genSibuyaRegularPart m lam u -
      ∑ j ∈ Finset.range (k + 1),
        ((j ! : ℝ)⁻¹ * iteratedDeriv j (genSibuyaRegularPart m lam) 1) * (u - 1) ^ j)
      =O[𝓝[<] 1] fun u : ℝ ↦ (1 - u) ^ (k + 1) := by
  have h1mem : (1 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) := by norm_num
  have hct := (contDiffOn_genSibuyaRegularPart m lam).contDiffAt (isOpen_Ioo.mem_nhds h1mem)
  have htay_eval : ∀ u : ℝ, taylorWithinEval (genSibuyaRegularPart m lam) (k + 1)
      (Set.Ioo (1 / 2 : ℝ) (3 / 2)) 1 u =
      ∑ j ∈ Finset.range (k + 2),
        ((j ! : ℝ)⁻¹ * iteratedDeriv j (genSibuyaRegularPart m lam) 1) * (u - 1) ^ j := fun u ↦ by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Ioo (1 / 2 : ℝ) (3 / 2)) (hct.of_le (by simp)) h1mem]; ring
  have htay := taylor_isLittleO (convex_Ioo (1 / 2 : ℝ) (3 / 2)) h1mem
    ((contDiffOn_genSibuyaRegularPart m lam).of_le (by simp : (↑(k + 1) : WithTop ℕ∞) ≤ ⊤))
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds h1mem)] at htay
  have h1 : (fun u : ℝ ↦ genSibuyaRegularPart m lam u -
      ∑ j ∈ Finset.range (k + 1),
        ((j ! : ℝ)⁻¹ * iteratedDeriv j (genSibuyaRegularPart m lam) 1) * (u - 1) ^ j)
      =O[𝓝[<] 1] fun u : ℝ ↦ (u - 1) ^ (k + 1) :=
    ((htay.mono nhdsWithin_le_nhds).isBigO.add (isBigO_const_mul_self
      (((k + 1)! : ℝ)⁻¹ * iteratedDeriv (k + 1) (genSibuyaRegularPart m lam) 1)
      (fun u : ℝ ↦ (u - 1) ^ (k + 1)) (𝓝[<] 1))).congr'
      (Eventually.of_forall fun u ↦ by dsimp only; rw [htay_eval u, Finset.sum_range_succ]; ring)
      EventuallyEq.rfl
  exact h1.trans (IsBigO.of_bound 1 (Eventually.of_forall fun u ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, abs_pow, abs_sub_comm]))

private lemma isBigO_inv_pow_sub_one_mul_rpow (m : ℕ) (lam : ℝ) :
    (fun u : ℝ ↦ ((1 - u) ^ lam / u ^ (m - 1)) - (1 - u) ^ lam) =O[𝓝[<] 1]
      fun u : ℝ ↦ (1 - u) ^ (lam + 1) := by
  have hlim : Tendsto ((fun u : ℝ ↦ ∑ j ∈ Finset.range (m - 1), u ^ j) / fun u : ℝ ↦ u ^ (m - 1))
      (𝓝[<] 1) (𝓝 ((∑ j ∈ Finset.range (m - 1), (1 : ℝ) ^ j) / (1 : ℝ) ^ (m - 1))) :=
    ((by fun_prop : Continuous fun u : ℝ ↦ ∑ j ∈ Finset.range (m - 1), u ^ j).continuousAt.tendsto
      |>.mono_left nhdsWithin_le_nhds).div
      ((continuous_pow (m - 1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (by simp)
  have hrat : (fun u : ℝ ↦ (1 - u ^ (m - 1)) / (u ^ (m - 1) * (1 - u))) =O[𝓝[<] 1]
      fun _ : ℝ ↦ (1 : ℝ) := by
    refine (hlim.isBigO_one ℝ).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with u hu
    have hgeom : (1 - u) * ∑ j ∈ Finset.range (m - 1), u ^ j = 1 - u ^ (m - 1) := by
      linarith [mul_geom_sum u (m - 1)]
    simp only [Pi.div_apply]
    field_simp [pow_ne_zero (m - 1) hu.1.ne', (sub_pos.mpr hu.2).ne']; linarith
  obtain ⟨C, hC⟩ := hrat.bound
  refine IsBigO.of_bound C ?_
  filter_upwards [hC, Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with u hCu hu
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  rw [show (1 - u) ^ lam / u ^ (m - 1) - (1 - u) ^ lam =
      ((1 - u ^ (m - 1)) / (u ^ (m - 1) * (1 - u))) * (1 - u) ^ (lam + 1) by
        rw [Real.rpow_add h1u, Real.rpow_one]; field_simp [pow_ne_zero (m - 1) hu.1.ne', h1u.ne'],
    norm_mul]
  simpa using mul_le_mul_of_nonneg_right hCu (norm_nonneg ((1 - u) ^ (lam + 1)))

/-- **Regime 1 ($m = 1, 0 < \lambda \le 1$)**: exact classical Sibuya PGF on $[-1, 1]$,
$\bar{\psi}_{1,\lambda}(u) = 1 - (1 - u)^\lambda$. -/
theorem pgf_id_genSibuyaMeasure_one_left {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {u : ℝ} (hu : |u| ≤ 1) :
    TauCeti.Probability.pgf id (genSibuyaMeasure 1 lam) u = 1 - (1 - u) ^ lam := by
  simpa using pow_mul_pgf_id_genSibuyaMeasure (m := 1) le_rfl (by simpa using hlam0)
    (by simpa using hlam1) hu

/-- **Regime 2 ($m = 2, 1 < \lambda \le 2$)**: exact closed-form identity on
$[-1, 1] \setminus \{0\}$,
$1 - \bar{\psi}_{2,\lambda}(u) = \frac{(1 - u)(1 - (1 - u)^{\lambda - 1})}{(\lambda - 1) u}$. -/
theorem one_sub_pgf_id_genSibuyaMeasure_two {lam : ℝ} (hlam1 : 1 < lam) (hlam2 : lam ≤ 2)
    {u : ℝ} (hu : |u| ≤ 1) (hu0 : u ≠ 0) :
    1 - TauCeti.Probability.pgf id (genSibuyaMeasure 2 lam) u =
      (1 - u) * (1 - (1 - u) ^ (lam - 1)) / ((lam - 1) * u) := by
  have h := pow_mul_pgf_id_genSibuyaMeasure (m := 2) (lam := lam) (by omega)
    (by norm_num; linarith) (by norm_num; linarith) hu
  have hH : genSibuyaTruncPoly 2 lam u = 1 - lam * u := by
    simp [genSibuyaTruncPoly_def, Finset.sum_range_succ, ascPochhammer_one]; ring
  have hH1 : genSibuyaTruncPoly 2 lam 1 = 1 - lam := by
    simpa [ascPochhammer_one] using genSibuyaTruncPoly_at_one (m := 2) (by omega) lam
  rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, hH, hH1] at h
  have hpow : (1 - u) * (1 - u) ^ (lam - 1) = (1 - u) ^ lam := by
    rcases eq_or_lt_of_le (show 0 ≤ 1 - u by linarith [(abs_le.mp hu).2]) with h0 | hpos
    · rw [← h0, zero_mul, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_one_add' hpos.le (by linarith), show 1 + (lam - 1) = lam by ring]
  apply mul_left_cancel₀ hu0
  rw [show u * (1 - TauCeti.Probability.pgf id (genSibuyaMeasure 2 lam) u) =
      u - (1 - lam)⁻¹ * (1 - lam * u - (1 - u) ^ lam) by linarith]
  field_simp [hu0, (by linarith : lam - 1 ≠ 0), (by linarith : 1 - lam ≠ 0)]
  linear_combination (1 - lam) * hpow

/-- **General regime ($m \ge 1, m - 1 < \lambda \le m$)**: the PGF minus its degree-$(m - 1)$
regular Taylor polynomial and singular term $(H_{m,\lambda}(1))^{-1} (1 - u)^\lambda$ is
$O((1 - u)^m)$ as $u \to 1^-$. -/
theorem isBigO_pgf_id_genSibuyaMeasure_sub_taylorPoly_nhdsLT_one {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlo : (m : ℝ) - 1 < lam) (hhi : lam ≤ (m : ℝ)) :
    (fun u : ℝ ↦ TauCeti.Probability.pgf id (genSibuyaMeasure m lam) u -
      (genSibuyaRegularTaylorPoly m lam u -
        (genSibuyaTruncPoly m lam 1)⁻¹ * (1 - u) ^ lam)) =O[𝓝[<] 1]
      fun u : ℝ ↦ (1 - u) ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hm
  have hsing := ((isBigO_inv_pow_sub_one_mul_rpow (k + 1) lam).const_mul_left
    (-(genSibuyaTruncPoly (k + 1) lam 1)⁻¹)).trans
    ((isBigO_one_sub_rpow_nhdsLT (α := ((k + 1 : ℕ) : ℝ)) (β := lam + 1)
      (by push_cast at hlo ⊢; linarith)).congr' EventuallyEq.rfl
      (Eventually.of_forall fun u ↦ Real.rpow_natCast (1 - u) (k + 1)))
  refine ((isBigO_regularPart_sub_taylor_sum (k + 1) lam k).add hsing).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with u hu
  rw [pgf_id_genSibuyaMeasure_eq_regularPart_sub (Nat.le_add_left 1 k) hlo hhi
    (abs_le.mpr ⟨by linarith [hu.1], hu.2.le⟩) hu.1.ne', genSibuyaRegularTaylorPoly_def]; ring

/-- **General regime ($m \ge 1, m - 1 < \lambda < m$)**: little-o expansion
$\bar{\psi}_{m,\lambda}(u) = P_{m,\lambda}(u) - (H_{m,\lambda}(1))^{-1}(1 - u)^\lambda +
o((1 - u)^\lambda)$ as $u \to 1^-$. -/
theorem isLittleO_pgf_id_genSibuyaMeasure_sub_taylorPoly_nhdsLT_one {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlo : (m : ℝ) - 1 < lam) (hhi : lam < (m : ℝ)) :
    (fun u : ℝ ↦ TauCeti.Probability.pgf id (genSibuyaMeasure m lam) u -
      (genSibuyaRegularTaylorPoly m lam u -
        (genSibuyaTruncPoly m lam 1)⁻¹ * (1 - u) ^ lam)) =o[𝓝[<] 1]
      fun u : ℝ ↦ (1 - u) ^ lam :=
  (isBigO_pgf_id_genSibuyaMeasure_sub_taylorPoly_nhdsLT_one hm hlo hhi.le).trans_isLittleO
    ((isLittleO_one_sub_rpow_nhdsLT hhi).congr'
      (Eventually.of_forall fun u ↦ Real.rpow_natCast (1 - u) m) EventuallyEq.rfl)

/-- **Regime 2 ($m = 2, 1 < \lambda \le 2$)** sharp $O((1 - u)^2)$ remainder as $u \to 1^-$. -/
theorem isBigO_pgf_id_genSibuyaMeasure_two_nhdsLT_one {lam : ℝ} (hlam1 : 1 < lam)
    (hlam2 : lam ≤ 2) :
    (fun u : ℝ ↦ TauCeti.Probability.pgf id (genSibuyaMeasure 2 lam) u -
      (1 - genSibuyaMean 2 lam * (1 - u) -
        (genSibuyaTruncPoly 2 lam 1)⁻¹ * (1 - u) ^ lam)) =O[𝓝[<] 1]
      fun u : ℝ ↦ (1 - u) ^ 2 :=
  (isBigO_pgf_id_genSibuyaMeasure_sub_taylorPoly_nhdsLT_one (m := 2) (by omega)
    (by norm_num; linarith) (by norm_num; linarith)).congr'
    (Eventually.of_forall fun u ↦ by dsimp only; rw [genSibuyaRegularTaylorPoly_two hlam1 u])
    EventuallyEq.rfl

private lemma isLittleO_pgf_sub_taylor_sum {m k : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlo : (m : ℝ) - 1 < lam) (hhi : lam ≤ (m : ℝ)) (hk : (k : ℝ) < lam) :
    (fun u : ℝ ↦ TauCeti.Probability.pgf id (genSibuyaMeasure m lam) u -
      ∑ j ∈ Finset.range (k + 1),
        ((j ! : ℝ)⁻¹ * iteratedDeriv j (genSibuyaRegularPart m lam) 1) * (u - 1) ^ j)
      =o[𝓝[<] 1] fun u : ℝ ↦ (1 - u) ^ k := by
  have htay := (isBigO_regularPart_sub_taylor_sum m lam k).trans_isLittleO
    ((isLittleO_one_sub_rpow_nhdsLT (α := (k : ℝ)) (β := ((k + 1 : ℕ) : ℝ))
      (by push_cast; linarith)).congr'
      (Eventually.of_forall fun u ↦ Real.rpow_natCast (1 - u) (k + 1))
      (Eventually.of_forall fun u ↦ Real.rpow_natCast (1 - u) k))
  refine (htay.add (isLittleO_singular_part_nhdsLT (m := m) hk)).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with u hu
  rw [pgf_id_genSibuyaMeasure_eq_regularPart_sub hm hlo hhi
    (abs_le.mpr ⟨by linarith [hu.1], hu.2.le⟩) hu.1.ne']; ring

/-- First-order expansion for $m \ge 2$ and $m - 1 < \lambda \le m$:
$\bar{\psi}_{m,\lambda}(u) = 1 - \langle T \rangle_\lambda (1 - u) + o(1 - u)$ as $u \to 1^-$. -/
theorem isLittleO_pgf_id_genSibuyaMeasure_linear_nhdsLT_one {m : ℕ} (hm : 2 ≤ m) {lam : ℝ}
    (hlo : (m : ℝ) - 1 < lam) (hhi : lam ≤ (m : ℝ)) :
    (fun u : ℝ ↦ TauCeti.Probability.pgf id (genSibuyaMeasure m lam) u -
      (1 - genSibuyaMean m lam * (1 - u))) =o[𝓝[<] 1] fun u : ℝ ↦ 1 - u :=
  (isLittleO_pgf_sub_taylor_sum (by omega) hlo hhi
    (by have : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm; norm_num; linarith)).congr'
    (Eventually.of_forall fun u ↦ by dsimp only; rw [taylor_sum_two_eq hm hlo u])
    (Eventually.of_forall fun u ↦ pow_one (1 - u))

/-- **Regime 3 ($m \ge 3, m - 1 < \lambda \le m$)**: quadratic expansion as $u \to 1^-$,
$\bar{\psi}_{m,\lambda}(u) = 1 - \langle T \rangle_\lambda (1 - u) + B_2^{(\lambda)} (1 - u)^2
+ o((1 - u)^2)$. -/
theorem isLittleO_pgf_id_genSibuyaMeasure_quad_nhdsLT_one {m : ℕ} (hm : 3 ≤ m) {lam : ℝ}
    (hlo : (m : ℝ) - 1 < lam) (hhi : lam ≤ (m : ℝ)) :
    (fun u : ℝ ↦ TauCeti.Probability.pgf id (genSibuyaMeasure m lam) u -
      (1 - genSibuyaMean m lam * (1 - u) + genSibuyaB2 m lam * (1 - u) ^ 2))
      =o[𝓝[<] 1] fun u : ℝ ↦ (1 - u) ^ 2 :=
  (isLittleO_pgf_sub_taylor_sum (by omega) hlo hhi
    (by have : (3 : ℝ) ≤ m := Nat.cast_le.mpr hm; norm_num; linarith)).congr'
    (Eventually.of_forall fun u ↦ by dsimp only; rw [taylor_sum_three_eq hm hlo u]) EventuallyEq.rfl

/-! ### Section 5: Non-vacuity and sharpness witnesses -/

/-- Witness at $(2, 3/2)$: mean and Gauss sum equal $2$, while second moment and `evariance`
diverge. -/
theorem genSibuya_moments_witness_two_three_halves :
    genSibuyaMean 2 (3 / 2) = 2 ∧ (∫ k : ℕ, (k : ℝ) ∂(genSibuyaMeasure 2 (3 / 2))) = 2 ∧
      ordinaryHypergeometric (1 : ℝ) ((2 : ℝ) - 3 / 2) (2 : ℝ) (1 : ℝ) = 2 ∧
      (∫⁻ k : ℕ, (k : ℝ≥0∞) ^ 2 ∂(genSibuyaMeasure 2 (3 / 2))) = ⊤ ∧
      evariance (fun k : ℕ ↦ (k : ℝ)) (genSibuyaMeasure 2 (3 / 2)) = ⊤ ∧
      ¬ Summable (fun t : ℕ ↦ (t : ℝ) ^ 2 * genSibuyaPMF 2 (3 / 2) t) := by
  refine ⟨by norm_num [genSibuyaMean_def], ?_, ?_,
    (lintegral_pow_genSibuyaMeasure_eq_top_iff (by omega) (by norm_num) (by norm_num) 2).mpr
      (by norm_num),
    (evariance_natCast_genSibuyaMeasure_eq_top_iff (by omega) (by norm_num) (by norm_num)).mpr
      (by norm_num),
    by rw [summable_pow_mul_genSibuyaPMF_iff (by omega) (by norm_num) (by norm_num) 2]; norm_num⟩
  · rw [integral_natCast_genSibuyaMeasure (by norm_num) (by norm_num)]; norm_num [genSibuyaMean_def]
  · have h := ordinaryHypergeometric_genSibuya_one (m := 2) (lam := 3 / 2) (by norm_num)
      (by norm_num)
    norm_num at h ⊢; exact h

/-- Witness at $(3, 5/2)$: mean $4/3$, $B_2 = 4/3$, second moment $4$, variance $20/9$, and
divergent third Lebesgue moment. -/
theorem genSibuya_moments_witness_three_five_halves :
    genSibuyaMean 3 (5 / 2) = 4 / 3 ∧ genSibuyaB2 3 (5 / 2) = 4 / 3 ∧
      (∫ k : ℕ, (k : ℝ) ^ 2 ∂(genSibuyaMeasure 3 (5 / 2))) = 4 ∧
      genSibuyaVar 3 (5 / 2) = 20 / 9 ∧
      ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) (genSibuyaMeasure 3 (5 / 2)) = 20 / 9 ∧
      (∫⁻ k : ℕ, (k : ℝ≥0∞) ^ 3 ∂(genSibuyaMeasure 3 (5 / 2))) = ⊤ :=
  ⟨by norm_num [genSibuyaMean_def], by norm_num [genSibuyaB2_def],
    by rw [integral_sq_genSibuyaMeasure (by norm_num) (by norm_num)]
       norm_num [genSibuyaB2_def, genSibuyaMean_def],
    by norm_num [genSibuyaVar_def],
    by rw [variance_natCast_genSibuyaMeasure (by norm_num) (by norm_num)]
       norm_num [genSibuyaVar_def],
    (lintegral_pow_genSibuyaMeasure_eq_top_iff (by omega) (by norm_num) (by norm_num) 3).mpr
      (by norm_num)⟩

/-- Sharpness witness at $(1, 1/2)$: survival sequence diverges at $u = 1$ and first Lebesgue
moment is $\infty$. -/
theorem genSibuya_moments_witness_one_half :
    ¬ Summable (discreteRenewalSurvival (genSibuyaPMF 1 (1 / 2))) ∧
      (∫⁻ k : ℕ, (k : ℝ≥0∞) ^ 1 ∂(genSibuyaMeasure 1 (1 / 2))) = ⊤ :=
  ⟨by rw [summable_discreteRenewalSurvival_genSibuyaPMF_iff le_rfl (by norm_num) (by norm_num)]
      norm_num,
   (lintegral_pow_genSibuyaMeasure_eq_top_iff le_rfl (by norm_num) (by norm_num) 1).mpr
     (by norm_num)⟩

/-- Deterministic boundary witness: for $(3, 3)$, the variance vanishes. -/
theorem variance_natCast_genSibuyaMeasure_three_three :
    ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) (genSibuyaMeasure 3 3) = 0 := by
  simpa using variance_natCast_genSibuyaMeasure_self (m := 3) (by omega)

end ProbabilityTheory
end
