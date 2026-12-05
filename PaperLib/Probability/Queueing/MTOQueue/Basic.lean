/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Queueing.ErlangLeadTime

/-!
# Observable M/M/1 Make-To-Order Queueing Systems with CARA Customers

Foundational types, system parameters, effective rates, CARA utility and provider profit
functionals, extended lead-time quotations, balking thresholds, threshold bounds, and
steady-state two-stage optimization objectives for observable $M/M/1$ Make-To-Order (MTO)
queueing systems with delay-averse customers under constant absolute risk aversion (CARA)
preferences, all formalized unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.ProbabilityTheory.MTOQueue`: standing parameters $(R, p, c, l, \lambda, \mu, r)$ of
  an observable $M/M/1$ Make-To-Order queueing system with CARA customers.
- `PaperLib.ProbabilityTheory.MTOQueue.rho`, `PaperLib.ProbabilityTheory.MTOQueue.v`,
  `PaperLib.ProbabilityTheory.MTOQueue.uncompRate`,
  `PaperLib.ProbabilityTheory.MTOQueue.steadyState`, `PaperLib.ProbabilityTheory.MTOQueue.withR`,
  `PaperLib.ProbabilityTheory.MTOQueue.withL`: traffic intensity, compensated and uncompensated
  effective rates, finite-buffer steady-state probabilities, and parameter substitutions.
- `PaperLib.ProbabilityTheory.MTOQueue.caraUtility`,
  `PaperLib.ProbabilityTheory.MTOQueue.customerUtility`,
  `PaperLib.ProbabilityTheory.MTOQueue.customerUtilityEReal`,
  `PaperLib.ProbabilityTheory.MTOQueue.erlangTiltK1`,
  `PaperLib.ProbabilityTheory.MTOQueue.erlangTiltK2`,
  `PaperLib.ProbabilityTheory.MTOQueue.customerUtilityInf`,
  `PaperLib.ProbabilityTheory.MTOQueue.expectedLateness`,
  `PaperLib.ProbabilityTheory.MTOQueue.joiningProfit`,
  `PaperLib.ProbabilityTheory.MTOQueue.providerProfit`: CARA utility, expected utility, exponential
  tilt factors, expected excess delay, and provider profit functionals for finite lead-time
  quotations.
- `PaperLib.ProbabilityTheory.MTOQueue.customerUtilityERealExt`,
  `PaperLib.ProbabilityTheory.MTOQueue.customerUtilityExt`,
  `PaperLib.ProbabilityTheory.MTOQueue.expectedLatenessExt`,
  `PaperLib.ProbabilityTheory.MTOQueue.joiningProfitExt`,
  `PaperLib.ProbabilityTheory.MTOQueue.customerJoins`,
  `PaperLib.ProbabilityTheory.MTOQueue.providerProfitExt`,
  `PaperLib.ProbabilityTheory.MTOQueue.balkThreshold`,
  `PaperLib.ProbabilityTheory.MTOQueue.singleBalkThreshold`,
  `PaperLib.ProbabilityTheory.MTOQueue.lowerThresholdBound`,
  `PaperLib.ProbabilityTheory.MTOQueue.upperThresholdBound`: extended lead-time quotations on
  $[0, \infty]$, customer joining predicates, balking thresholds, and analytic threshold bounds.
- `PaperLib.ProbabilityTheory.MTOQueue.dynamicProfit`,
  `PaperLib.ProbabilityTheory.MTOQueue.singleProfit`,
  `PaperLib.ProbabilityTheory.MTOQueue.dynamicSocial`,
  `PaperLib.ProbabilityTheory.MTOQueue.singleSocial`,
  `PaperLib.ProbabilityTheory.MTOQueue.providerProfitFixed`,
  `PaperLib.ProbabilityTheory.MTOQueue.singleProviderProfitFixed`,
  `PaperLib.ProbabilityTheory.MTOQueue.socialFixed`,
  `PaperLib.ProbabilityTheory.MTOQueue.singleSocialFixed`: dynamic and single-quote steady-state
  provider profit and social welfare objectives, together with their fixed-threshold counterparts.

## Main results

- `PaperLib.ProbabilityTheory.MTOQueue.c_nonneg`,
  `PaperLib.ProbabilityTheory.MTOQueue.netReward_nonneg`,
  `PaperLib.ProbabilityTheory.MTOQueue.rho_pos`, `PaperLib.ProbabilityTheory.MTOQueue.v_le_mu`,
  `PaperLib.ProbabilityTheory.MTOQueue.v_lt_mu`,
  `PaperLib.ProbabilityTheory.MTOQueue.uncompRate_le_v`,
  `PaperLib.ProbabilityTheory.MTOQueue.uncompRate_lt_v`,
  `PaperLib.ProbabilityTheory.MTOQueue.steadyState_nonneg`,
  `PaperLib.ProbabilityTheory.MTOQueue.steadyState_pos`,
  `PaperLib.ProbabilityTheory.MTOQueue.sum_steadyState_eq_one`,
  `PaperLib.ProbabilityTheory.MTOQueue.withR_rho`,
  `PaperLib.ProbabilityTheory.MTOQueue.withR_steadyState`,
  `PaperLib.ProbabilityTheory.MTOQueue.withR_expectedLateness`,
  `PaperLib.ProbabilityTheory.MTOQueue.withL_rho`,
  `PaperLib.ProbabilityTheory.MTOQueue.withL_uncompRate`,
  `PaperLib.ProbabilityTheory.MTOQueue.withL_steadyState`,
  `PaperLib.ProbabilityTheory.MTOQueue.withL_expectedLateness`: basic rate inequalities,
  finite-buffer steady-state normalization, and substitution invariances.
- `PaperLib.ProbabilityTheory.MTOQueue.customerUtilityEReal_eq_bot_of_le`,
  `PaperLib.ProbabilityTheory.MTOQueue.customerUtilityEReal_eq_coe`,
  `PaperLib.ProbabilityTheory.MTOQueue.expectedLateness_pos`,
  `PaperLib.ProbabilityTheory.MTOQueue.expectedLateness_zero`,
  `PaperLib.ProbabilityTheory.MTOQueue.providerProfit_of_nonneg`,
  `PaperLib.ProbabilityTheory.MTOQueue.providerProfit_of_neg`: finite-regime evaluation of
  extended utility, expected lateness, and piecewise provider profit.
- `PaperLib.ProbabilityTheory.MTOQueue.joiningProfitExt_top`,
  `PaperLib.ProbabilityTheory.MTOQueue.customerJoins_coe_iff`,
  `PaperLib.ProbabilityTheory.MTOQueue.customerJoins_top_iff`,
  `PaperLib.ProbabilityTheory.MTOQueue.providerProfitExt_of_joins`,
  `PaperLib.ProbabilityTheory.MTOQueue.providerProfitExt_of_not_joins`,
  `PaperLib.ProbabilityTheory.MTOQueue.lowerThresholdBound_eq_floor`,
  `PaperLib.ProbabilityTheory.MTOQueue.upperThresholdBound_eq_floor`: characterization of joining,
  extended provider profit, and analytic threshold floor formulas.

## References

- S. Asmussen, *Applied Probability and Queues*, 2nd ed., Applications of Mathematics **51**,
  Springer-Verlag, New York (2003), Ch. III.
- [O. Kallenberg, *Foundations of modern probability*][kallenberg2021] (2021), Third Edition,
  Probability Theory and Stochastic Modelling **99**, Springer Nature Switzerland, Ch. 1 & Ch. 8,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.

## Tags

queueing theory, M/M/1 queue, make-to-order, lead-time quotation, CARA utility, balking threshold
-/

public section

noncomputable section

open MeasureTheory
open _root_.ProbabilityTheory
open scoped Nat NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. M/M/1 Make-To-Order System Parameters -/

/-- Standing parameters of an observable $M/M/1$ Make-To-Order queueing system with delay-averse
CARA customers. -/
@[ext]
structure MTOQueue where
  /-- Customer service reward $R$. -/
  R : ℝ
  /-- Entrance fee $p$. -/
  p : ℝ
  /-- Waiting cost per unit sojourn time $c$. -/
  c : ℝ
  /-- Lateness compensation rate per unit excess delay $l$. -/
  l : ℝ
  /-- Poisson arrival rate $\lambda$. -/
  lam : ℝ
  /-- Exponential service rate $\mu$. -/
  mu : ℝ
  /-- CARA absolute risk-aversion coefficient $r$. -/
  r : ℝ
  /-- Strict positivity of the arrival rate $\lambda > 0$. -/
  lam_pos : 0 < lam
  /-- Strict positivity of the service rate $\mu > 0$. -/
  mu_pos : 0 < mu
  /-- Nonnegativity of the compensation rate $l \ge 0$. -/
  l_nonneg : 0 ≤ l
  /-- Standing assumption $l \le c$. -/
  l_le_c : l ≤ c
  /-- Standing assumption $p \le R$. -/
  p_le_R : p ≤ R
  /-- Strict positivity of the CARA risk-aversion parameter $r > 0$. -/
  r_pos : 0 < r

namespace MTOQueue

variable (P : MTOQueue)

/-- Nonnegativity of the waiting cost rate $c \ge 0$. -/
lemma c_nonneg : 0 ≤ P.c := P.l_nonneg.trans P.l_le_c

/-- Nonnegativity of the net service reward $R - p \ge 0$. -/
lemma netReward_nonneg : 0 ≤ P.R - P.p := sub_nonneg.mpr P.p_le_R

/-- Traffic intensity $\rho = \lambda / \mu$. -/
def rho : ℝ := P.lam / P.mu

/-- Definitional formula for `PaperLib.ProbabilityTheory.MTOQueue.rho`. -/
lemma rho_def : P.rho = P.lam / P.mu := by rfl

/-- Strict positivity of the traffic intensity $\rho > 0$. -/
lemma rho_pos : 0 < P.rho := div_pos P.lam_pos P.mu_pos

/-- Effective compensated service rate $v = \mu - r(c - l)$. -/
def v : ℝ := P.mu - P.r * (P.c - P.l)

/-- Definitional formula for `PaperLib.ProbabilityTheory.MTOQueue.v`. -/
lemma v_def : P.v = P.mu - P.r * (P.c - P.l) := by rfl

/-- The effective compensated service rate satisfies $v \le \mu$. -/
lemma v_le_mu : P.v ≤ P.mu := by
  rw [v_def]
  have h1 : 0 ≤ P.r * (P.c - P.l) := mul_nonneg P.r_pos.le (sub_nonneg.mpr P.l_le_c)
  linarith

/-- Strict inequality $v < \mu$ whenever $l < c$. -/
lemma v_lt_mu (hlc : P.l < P.c) : P.v < P.mu := by
  rw [v_def]
  have h1 : 0 < P.r * (P.c - P.l) := mul_pos P.r_pos (sub_pos.mpr hlc)
  linarith

/-- Uncompensated effective rate $a = \mu - r c$. -/
def uncompRate : ℝ := P.mu - P.r * P.c

/-- Definitional formula for `PaperLib.ProbabilityTheory.MTOQueue.uncompRate`. -/
lemma uncompRate_def : P.uncompRate = P.mu - P.r * P.c := by rfl

/-- The uncompensated effective rate satisfies $a \le v$. -/
lemma uncompRate_le_v : P.uncompRate ≤ P.v := by
  rw [uncompRate_def, v_def]
  have h1 : 0 ≤ P.r * P.l := mul_nonneg P.r_pos.le P.l_nonneg
  linarith

/-- Strict inequality $a < v$ whenever $l > 0$. -/
lemma uncompRate_lt_v (hl : 0 < P.l) : P.uncompRate < P.v := by
  rw [uncompRate_def, v_def]
  have h1 : 0 < P.r * P.l := mul_pos P.r_pos hl
  linarith

/-- Finite-buffer $M/M/1/n_0$ steady-state probability $q(n; n_0)$. -/
def steadyState (n₀ n : ℕ) : ℝ := mm1FinSteadyState P.rho n₀ n

/-- Definitional formula for `PaperLib.ProbabilityTheory.MTOQueue.steadyState`. -/
lemma steadyState_def (n₀ n : ℕ) : P.steadyState n₀ n = mm1FinSteadyState P.rho n₀ n := by rfl

/-- Nonnegativity of the finite-buffer steady-state probability $q(n; n_0) \ge 0$. -/
lemma steadyState_nonneg (n₀ n : ℕ) : 0 ≤ P.steadyState n₀ n := by
  rw [steadyState_def]
  exact mm1FinSteadyState_nonneg P.rho_pos.le n₀ n

/-- Strict positivity of $q(n; n_0)$ for every state $n \le n_0$. -/
lemma steadyState_pos {n₀ n : ℕ} (hn : n ≤ n₀) : 0 < P.steadyState n₀ n := by
  rw [steadyState_def]
  exact mm1FinSteadyState_pos P.rho_pos hn

/-- Normalization of the finite-buffer steady-state probabilities
$\sum_{n=0}^{n_0} q(n; n_0) = 1$. -/
lemma sum_steadyState_eq_one (n₀ : ℕ) :
    ∑ n ∈ Finset.range (n₀ + 1), P.steadyState n₀ n = 1 := by
  simp only [steadyState_def]
  exact sum_mm1FinSteadyState_eq_one P.rho_pos.le n₀

/-- Parameter substitution replacing the CARA risk-aversion coefficient $r$ by $r' > 0$. -/
def withR (r' : ℝ) (hr' : 0 < r') : MTOQueue where
  R := P.R
  p := P.p
  c := P.c
  l := P.l
  lam := P.lam
  mu := P.mu
  r := r'
  lam_pos := P.lam_pos
  mu_pos := P.mu_pos
  l_nonneg := P.l_nonneg
  l_le_c := P.l_le_c
  p_le_R := P.p_le_R
  r_pos := hr'

/-- Service reward is preserved by `withR`. -/
@[simp] lemma withR_R (r' : ℝ) (hr' : 0 < r') : (P.withR r' hr').R = P.R := by rfl

/-- Entrance fee is preserved by `withR`. -/
@[simp] lemma withR_p (r' : ℝ) (hr' : 0 < r') : (P.withR r' hr').p = P.p := by rfl

/-- Waiting cost rate is preserved by `withR`. -/
@[simp] lemma withR_c (r' : ℝ) (hr' : 0 < r') : (P.withR r' hr').c = P.c := by rfl

/-- Compensation rate is preserved by `withR`. -/
@[simp] lemma withR_l (r' : ℝ) (hr' : 0 < r') : (P.withR r' hr').l = P.l := by rfl

/-- Arrival rate is preserved by `withR`. -/
@[simp] lemma withR_lam (r' : ℝ) (hr' : 0 < r') : (P.withR r' hr').lam = P.lam := by rfl

/-- Service rate is preserved by `withR`. -/
@[simp] lemma withR_mu (r' : ℝ) (hr' : 0 < r') : (P.withR r' hr').mu = P.mu := by rfl

/-- Risk-aversion parameter after `withR` equals $r'$. -/
@[simp] lemma withR_r (r' : ℝ) (hr' : 0 < r') : (P.withR r' hr').r = r' := by rfl

/-- Traffic intensity is preserved by `withR`. -/
@[simp] lemma withR_rho (r' : ℝ) (hr' : 0 < r') : (P.withR r' hr').rho = P.rho := by rfl

/-- Finite-buffer steady-state distribution is preserved by `withR`. -/
@[simp] lemma withR_steadyState (r' : ℝ) (hr' : 0 < r') (n₀ n : ℕ) :
    (P.withR r' hr').steadyState n₀ n = P.steadyState n₀ n := by rfl

/-- Parameter substitution replacing the compensation rate $l$ by $l' \in [0, c]$. -/
def withL (l' : ℝ) (hl0 : 0 ≤ l') (hlc : l' ≤ P.c) : MTOQueue where
  R := P.R
  p := P.p
  c := P.c
  l := l'
  lam := P.lam
  mu := P.mu
  r := P.r
  lam_pos := P.lam_pos
  mu_pos := P.mu_pos
  l_nonneg := hl0
  l_le_c := hlc
  p_le_R := P.p_le_R
  r_pos := P.r_pos

/-- Service reward is preserved by `withL`. -/
@[simp] lemma withL_R (l' : ℝ) (hl0 : 0 ≤ l') (hlc : l' ≤ P.c) :
    (P.withL l' hl0 hlc).R = P.R := by rfl

/-- Entrance fee is preserved by `withL`. -/
@[simp] lemma withL_p (l' : ℝ) (hl0 : 0 ≤ l') (hlc : l' ≤ P.c) :
    (P.withL l' hl0 hlc).p = P.p := by rfl

/-- Waiting cost rate is preserved by `withL`. -/
@[simp] lemma withL_c (l' : ℝ) (hl0 : 0 ≤ l') (hlc : l' ≤ P.c) :
    (P.withL l' hl0 hlc).c = P.c := by rfl

/-- Compensation rate after `withL` equals $l'$. -/
@[simp] lemma withL_l (l' : ℝ) (hl0 : 0 ≤ l') (hlc : l' ≤ P.c) :
    (P.withL l' hl0 hlc).l = l' := by rfl

/-- Arrival rate is preserved by `withL`. -/
@[simp] lemma withL_lam (l' : ℝ) (hl0 : 0 ≤ l') (hlc : l' ≤ P.c) :
    (P.withL l' hl0 hlc).lam = P.lam := by rfl

/-- Service rate is preserved by `withL`. -/
@[simp] lemma withL_mu (l' : ℝ) (hl0 : 0 ≤ l') (hlc : l' ≤ P.c) :
    (P.withL l' hl0 hlc).mu = P.mu := by rfl

/-- Risk-aversion parameter is preserved by `withL`. -/
@[simp] lemma withL_r (l' : ℝ) (hl0 : 0 ≤ l') (hlc : l' ≤ P.c) :
    (P.withL l' hl0 hlc).r = P.r := by rfl

/-- Traffic intensity is preserved by `withL`. -/
@[simp] lemma withL_rho (l' : ℝ) (hl0 : 0 ≤ l') (hlc : l' ≤ P.c) :
    (P.withL l' hl0 hlc).rho = P.rho := by rfl

/-- Uncompensated effective rate is preserved by `withL`. -/
@[simp] lemma withL_uncompRate (l' : ℝ) (hl0 : 0 ≤ l') (hlc : l' ≤ P.c) :
    (P.withL l' hl0 hlc).uncompRate = P.uncompRate := by rfl

/-- Finite-buffer steady-state distribution is preserved by `withL`. -/
@[simp] lemma withL_steadyState (l' : ℝ) (hl0 : 0 ≤ l') (hlc : l' ≤ P.c) (n₀ n : ℕ) :
    (P.withL l' hl0 hlc).steadyState n₀ n = P.steadyState n₀ n := by rfl

/-! ### 2. CARA Utility, Expected Utility, Lateness, and Provider Profit -/

/-- Customer CARA utility $U(x) = (1 - e^{-r(R - p - c x + l \max(x - d, 0))}) / r$. -/
def caraUtility (d x : ℝ) : ℝ :=
  (1 - Real.exp (-(P.r * (P.R - P.p - P.c * x + P.l * max (x - d) 0)))) / P.r

/-- Definitional formula for `PaperLib.ProbabilityTheory.MTOQueue.caraUtility`. -/
lemma caraUtility_def (d x : ℝ) :
    P.caraUtility d x =
      (1 - Real.exp (-(P.r * (P.R - P.p - P.c * x + P.l * max (x - d) 0)))) / P.r := by rfl

/-- Expected CARA customer utility $B_n(d) = \mathbb{E}[U(X_n)]$ when $\mu > r(c - l)$. -/
def customerUtility (n : ℕ) (d : ℝ) : ℝ :=
  ∫ x, P.caraUtility d x ∂gammaMeasure ((n : ℝ) + 1) P.mu

/-- Definitional formula for `PaperLib.ProbabilityTheory.MTOQueue.customerUtility`. -/
lemma customerUtility_def (n : ℕ) (d : ℝ) :
    P.customerUtility n d = ∫ x, P.caraUtility d x ∂gammaMeasure ((n : ℝ) + 1) P.mu := by rfl

/-- Extended-real expected customer utility taking value $\bot$ ($-\infty$) when
$\mu \le r(c - l)$. -/
def customerUtilityEReal (n : ℕ) (d : ℝ) : EReal :=
  if P.mu ≤ P.r * (P.c - P.l) then ⊥ else (P.customerUtility n d : EReal)

/-- Definitional formula for `PaperLib.ProbabilityTheory.MTOQueue.customerUtilityEReal`. -/
lemma customerUtilityEReal_def (n : ℕ) (d : ℝ) :
    P.customerUtilityEReal n d =
      if P.mu ≤ P.r * (P.c - P.l) then ⊥ else (P.customerUtility n d : EReal) := by rfl

/-- Evaluation of `customerUtilityEReal` as $\bot$ in the divergent regime $\mu \le r(c - l)$. -/
@[simp] lemma customerUtilityEReal_eq_bot_of_le (n : ℕ) (d : ℝ)
    (h : P.mu ≤ P.r * (P.c - P.l)) : P.customerUtilityEReal n d = ⊥ := by
  rw [customerUtilityEReal_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

/-- Coercion of `customerUtilityEReal` to `customerUtility` when $v > 0$. -/
lemma customerUtilityEReal_eq_coe (n : ℕ) (d : ℝ)
    (hv : 0 < P.v) : P.customerUtilityEReal n d = (P.customerUtility n d : EReal) := by
  rw [customerUtilityEReal_def]
  exact ite_eq_right_iff.mpr fun hle ↦ by rw [v_def] at hv; linarith

/-- Auxiliary exponential-tilt polynomial factor
$K_1(n, d) = e^{-(\mu - r c) d} \sum_{k=0}^n \frac{((\mu - r c) d)^k}{k!}$. -/
def erlangTiltK1 (n : ℕ) (d : ℝ) : ℝ :=
  Real.exp (-(P.uncompRate * d)) * expTaylorSum n (P.uncompRate * d)

/-- Definitional formula for `PaperLib.ProbabilityTheory.MTOQueue.erlangTiltK1`. -/
lemma erlangTiltK1_def (n : ℕ) (d : ℝ) :
    P.erlangTiltK1 n d =
      Real.exp (-(P.uncompRate * d)) * expTaylorSum n (P.uncompRate * d) := by rfl

/-- Auxiliary exponential-tilt polynomial factor
$K_2(n, d) = e^{-(\mu - r c) d} \sum_{k=0}^n \frac{(v d)^k}{k!}$. -/
def erlangTiltK2 (n : ℕ) (d : ℝ) : ℝ :=
  Real.exp (-(P.uncompRate * d)) * expTaylorSum n (P.v * d)

/-- Definitional formula for `PaperLib.ProbabilityTheory.MTOQueue.erlangTiltK2`. -/
lemma erlangTiltK2_def (n : ℕ) (d : ℝ) :
    P.erlangTiltK2 n d = Real.exp (-(P.uncompRate * d)) * expTaylorSum n (P.v * d) := by rfl

/-- Limiting expected customer utility $\lim_{d \to \infty} B_n(d)$ when $\mu > r c$. -/
def customerUtilityInf (n : ℕ) : ℝ :=
  (1 - Real.exp (-(P.r * (P.R - P.p))) * (P.mu / P.uncompRate) ^ (n + 1)) / P.r

/-- Definitional formula for `PaperLib.ProbabilityTheory.MTOQueue.customerUtilityInf`. -/
lemma customerUtilityInf_def (n : ℕ) :
    P.customerUtilityInf n =
      (1 - Real.exp (-(P.r * (P.R - P.p))) * (P.mu / P.uncompRate) ^ (n + 1)) / P.r := by rfl

/-- Expected excess delay $L_n(d) = \mathbb{E}[\max(X_n - d, 0)]$ for
$X_n \sim \mathrm{Gamma}(n + 1, \mu)$. -/
def expectedLateness (n : ℕ) (d : ℝ) : ℝ :=
  erlangExpectedExcess n P.mu d

/-- Definitional formula for `PaperLib.ProbabilityTheory.MTOQueue.expectedLateness`. -/
lemma expectedLateness_def (n : ℕ) (d : ℝ) :
    P.expectedLateness n d = erlangExpectedExcess n P.mu d := by rfl

/-- Strict positivity of expected excess delay $L_n(d) > 0$. -/
lemma expectedLateness_pos (n : ℕ) (d : ℝ) : 0 < P.expectedLateness n d := by
  rw [expectedLateness_def]
  exact erlangExpectedExcess_pos n P.mu_pos d

/-- Closed form of expected excess delay at zero lead time: $L_n(0) = (n + 1) / \mu$. -/
@[simp] lemma expectedLateness_zero (n : ℕ) :
    P.expectedLateness n 0 = (n + 1 : ℝ) / P.mu := by
  rw [expectedLateness_def]
  exact erlangExpectedExcess_zero n P.mu_pos

/-- Expected lateness is preserved by `withR`. -/
@[simp] lemma withR_expectedLateness (r' : ℝ) (hr' : 0 < r') (n : ℕ) (d : ℝ) :
    (P.withR r' hr').expectedLateness n d = P.expectedLateness n d := by rfl

/-- Expected lateness is preserved by `withL`. -/
@[simp] lemma withL_expectedLateness (l' : ℝ) (hl0 : 0 ≤ l') (hlc : l' ≤ P.c) (n : ℕ) (d : ℝ) :
    (P.withL l' hl0 hlc).expectedLateness n d = P.expectedLateness n d := by rfl

/-- Expected provider profit $p - l L_n(d)$ from an entering customer in state $n$. -/
def joiningProfit (n : ℕ) (d : ℝ) : ℝ :=
  P.p - P.l * P.expectedLateness n d

/-- Definitional formula for `PaperLib.ProbabilityTheory.MTOQueue.joiningProfit`. -/
lemma joiningProfit_def (n : ℕ) (d : ℝ) :
    P.joiningProfit n d = P.p - P.l * P.expectedLateness n d := by rfl

/-- Piecewise expected provider profit $G_n(d)$ from an arriving customer in state $n$:
$p - l L_n(d)$ if $B_n(d) \ge 0$ and $0$ otherwise. -/
def providerProfit (n : ℕ) (d : ℝ) : ℝ :=
  if 0 ≤ P.customerUtilityEReal n d then P.joiningProfit n d else 0

/-- Definitional formula for `PaperLib.ProbabilityTheory.MTOQueue.providerProfit`. -/
lemma providerProfit_def (n : ℕ) (d : ℝ) :
    P.providerProfit n d =
      if 0 ≤ P.customerUtilityEReal n d then P.joiningProfit n d else 0 := by rfl

/-- Evaluation of `providerProfit` when $v > 0$ and $B_n(d) \ge 0$. -/
lemma providerProfit_of_nonneg (hv : 0 < P.v) (n : ℕ) (d : ℝ)
    (hB : 0 ≤ P.customerUtility n d) :
    P.providerProfit n d = P.joiningProfit n d := by
  rw [providerProfit_def, P.customerUtilityEReal_eq_coe n d hv]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd (by exact_mod_cast hB) hnot

/-- Evaluation of `providerProfit` when $v > 0$ and $B_n(d) < 0$. -/
lemma providerProfit_of_neg (hv : 0 < P.v) (n : ℕ) (d : ℝ)
    (hB : P.customerUtility n d < 0) :
    P.providerProfit n d = 0 := by
  rw [providerProfit_def, P.customerUtilityEReal_eq_coe n d hv]
  exact ite_eq_right_iff.mpr fun hle ↦
    absurd (by exact_mod_cast hle : 0 ≤ P.customerUtility n d) hB.not_ge

/-! ### 3. Extended Quotations, Threshold Bounds, and Objectives -/

/-- Extended customer utility on $q \in [0, \infty]$ (`WithTop NNReal`), where $\top$ represents
no lateness compensation ($d = \infty$). -/
def customerUtilityERealExt (n : ℕ) (q : WithTop NNReal) : EReal :=
  match q with
  | (d : NNReal) => P.customerUtilityEReal n (d : ℝ)
  | ⊤ => if P.mu ≤ P.r * P.c then ⊥ else (P.customerUtilityInf n : EReal)

/-- Value of `customerUtilityERealExt` on a finite quotation `d : NNReal`. -/
lemma customerUtilityERealExt_coe (n : ℕ) (d : NNReal) :
    P.customerUtilityERealExt n d = P.customerUtilityEReal n (d : ℝ) := by rfl

/-- Value of `customerUtilityERealExt` at infinite quotation `⊤`. -/
@[simp] lemma customerUtilityERealExt_top (n : ℕ) :
    P.customerUtilityERealExt n ⊤ =
      if P.mu ≤ P.r * P.c then ⊥ else (P.customerUtilityInf n : EReal) := by rfl

/-- Real-valued extended customer utility (taking $0$ only on divergent regimes). -/
def customerUtilityExt (n : ℕ) (q : WithTop NNReal) : ℝ :=
  match q with
  | (d : NNReal) => P.customerUtility n (d : ℝ)
  | ⊤ => P.customerUtilityInf n

/-- Value of `customerUtilityExt` on a finite quotation `d : NNReal`. -/
lemma customerUtilityExt_coe (n : ℕ) (d : NNReal) :
    P.customerUtilityExt n d = P.customerUtility n (d : ℝ) := by rfl

/-- Value of `customerUtilityExt` at infinite quotation `⊤`. -/
@[simp] lemma customerUtilityExt_top (n : ℕ) :
    P.customerUtilityExt n ⊤ = P.customerUtilityInf n := by rfl

/-- Extended expected lateness on $q \in [0, \infty]$ ($0$ at $q = \top$, i.e. no compensation). -/
def expectedLatenessExt (n : ℕ) (q : WithTop NNReal) : ℝ :=
  match q with
  | (d : NNReal) => P.expectedLateness n (d : ℝ)
  | ⊤ => 0

/-- Value of `expectedLatenessExt` on a finite quotation `d : NNReal`. -/
lemma expectedLatenessExt_coe (n : ℕ) (d : NNReal) :
    P.expectedLatenessExt n d = P.expectedLateness n (d : ℝ) := by rfl

/-- Value of `expectedLatenessExt` at infinite quotation `⊤`. -/
@[simp] lemma expectedLatenessExt_top (n : ℕ) :
    P.expectedLatenessExt n ⊤ = 0 := by rfl

/-- Extended joining profit $p - l L_n(q)$ on $q \in [0, \infty]$ ($p$ at $q = \top$). -/
def joiningProfitExt (n : ℕ) (q : WithTop NNReal) : ℝ :=
  P.p - P.l * P.expectedLatenessExt n q

/-- Definitional formula for `PaperLib.ProbabilityTheory.MTOQueue.joiningProfitExt`. -/
lemma joiningProfitExt_def (n : ℕ) (q : WithTop NNReal) :
    P.joiningProfitExt n q = P.p - P.l * P.expectedLatenessExt n q := by rfl

/-- Value of `joiningProfitExt` on a finite quotation `d : NNReal`. -/
lemma joiningProfitExt_coe (n : ℕ) (d : NNReal) :
    P.joiningProfitExt n d = P.joiningProfit n (d : ℝ) := by rfl

/-- Value of `joiningProfitExt` at infinite quotation `⊤`. -/
@[simp] lemma joiningProfitExt_top (n : ℕ) :
    P.joiningProfitExt n ⊤ = P.p := by simp [joiningProfitExt_def]

/-- Joining predicate: an arriving customer seeing $n$ customers under quote $q \in [0, \infty]$
joins iff $B_n(q) \ge 0$ in $[-\infty, \infty]$. -/
def customerJoins (n : ℕ) (q : WithTop NNReal) : Prop :=
  0 ≤ P.customerUtilityERealExt n q

/-- Definitional characterization of `PaperLib.ProbabilityTheory.MTOQueue.customerJoins`. -/
lemma customerJoins_def (n : ℕ) (q : WithTop NNReal) :
    P.customerJoins n q ↔ 0 ≤ P.customerUtilityERealExt n q := by rfl

/-- Characterization of `customerJoins` on finite quotations when $v > 0$. -/
lemma customerJoins_coe_iff (hv : 0 < P.v) (n : ℕ) (d : NNReal) :
    P.customerJoins n d ↔ 0 ≤ P.customerUtility n (d : ℝ) := by
  rw [customerJoins_def, customerUtilityERealExt_coe, P.customerUtilityEReal_eq_coe n _ hv]
  exact EReal.coe_nonneg

/-- Characterization of `customerJoins` at infinite quotation `⊤`. -/
lemma customerJoins_top_iff (n : ℕ) :
    P.customerJoins n ⊤ ↔ 0 < P.uncompRate ∧ 0 ≤ P.customerUtilityInf n := by
  rw [customerJoins_def, customerUtilityERealExt_top]
  by_cases h : P.mu ≤ P.r * P.c
  · have ha : ¬ 0 < P.uncompRate := by rw [uncompRate_def]; linarith
    simp [h, ha]
  · have ha : 0 < P.uncompRate := by rw [uncompRate_def]; linarith
    simp [h, ha]

/-- Extended piecewise provider profit $G_n(q)$ on $q \in [0, \infty]$. -/
def providerProfitExt (n : ℕ) (q : WithTop NNReal) : ℝ :=
  if 0 ≤ P.customerUtilityERealExt n q then P.joiningProfitExt n q else 0

/-- Definitional formula for `PaperLib.ProbabilityTheory.MTOQueue.providerProfitExt`. -/
lemma providerProfitExt_def (n : ℕ) (q : WithTop NNReal) :
    P.providerProfitExt n q =
      if 0 ≤ P.customerUtilityERealExt n q then P.joiningProfitExt n q else 0 := by rfl

/-- Value of `providerProfitExt` on a finite quotation `d : NNReal`. -/
lemma providerProfitExt_coe (n : ℕ) (d : NNReal) :
    P.providerProfitExt n d = P.providerProfit n (d : ℝ) := by rfl

/-- Evaluation of `providerProfitExt` when the customer joins. -/
lemma providerProfitExt_of_joins (n : ℕ) (q : WithTop NNReal)
    (h : P.customerJoins n q) : P.providerProfitExt n q = P.joiningProfitExt n q := by
  rw [providerProfitExt_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

/-- Evaluation of `providerProfitExt` when the customer balks. -/
lemma providerProfitExt_of_not_joins (n : ℕ) (q : WithTop NNReal)
    (h : ¬ P.customerJoins n q) : P.providerProfitExt n q = 0 := by
  rw [providerProfitExt_def]
  exact ite_eq_right_iff.mpr fun hle ↦ absurd hle h

/-- Balking threshold $n_0(D) = \min\{n \ge 0 : B_n(d_n) < 0\}$ induced by a quotation policy
$D : \mathbb{N} \to [0, \infty]$. -/
def balkThreshold (D : ℕ → WithTop NNReal) : ℕ :=
  sInf {n : ℕ | ¬ P.customerJoins n (D n)}

/-- Definitional formula for `PaperLib.ProbabilityTheory.MTOQueue.balkThreshold`. -/
lemma balkThreshold_def (D : ℕ → WithTop NNReal) :
    P.balkThreshold D = sInf {n : ℕ | ¬ P.customerJoins n (D n)} := by rfl

/-- Single-quote balking threshold $n_0(q)$ for a constant quotation policy $d_n \equiv q$. -/
def singleBalkThreshold (q : WithTop NNReal) : ℕ :=
  P.balkThreshold (fun _ ↦ q)

/-- Definitional formula for `PaperLib.ProbabilityTheory.MTOQueue.singleBalkThreshold`. -/
lemma singleBalkThreshold_def (q : WithTop NNReal) :
    P.singleBalkThreshold q = P.balkThreshold (fun _ ↦ q) := by rfl

/-- Lower threshold bound $\underline{n} = \lfloor r(R - p) / \ln(\mu / (\mu - r c)) \rfloor$ when
$\mu > r c$ (and $0$ when $\mu \le r c$). -/
def lowerThresholdBound : ℕ :=
  if P.r * P.c < P.mu then
    Nat.floor (P.r * (P.R - P.p) / Real.log (P.mu / P.uncompRate))
  else 0

/-- Definitional formula for `PaperLib.ProbabilityTheory.MTOQueue.lowerThresholdBound`. -/
lemma lowerThresholdBound_def :
    P.lowerThresholdBound =
      if P.r * P.c < P.mu then
        Nat.floor (P.r * (P.R - P.p) / Real.log (P.mu / P.uncompRate))
      else 0 := by rfl

/-- Floor formula for `lowerThresholdBound` when the uncompensated rate $a = \mu - rc > 0$. -/
lemma lowerThresholdBound_eq_floor (ha : 0 < P.uncompRate) :
    P.lowerThresholdBound =
      Nat.floor (P.r * (P.R - P.p) / Real.log (P.mu / P.uncompRate)) := by
  rw [lowerThresholdBound_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ by rw [uncompRate_def] at ha; linarith

/-- Upper threshold bound $\overline{n} = \lfloor r(R - p) / \ln(\mu / v) \rfloor$ when
$\mu > r(c - l)$ (and $0$ when $\mu \le r(c - l)$). -/
def upperThresholdBound : ℕ :=
  if P.r * (P.c - P.l) < P.mu then
    Nat.floor (P.r * (P.R - P.p) / Real.log (P.mu / P.v))
  else 0

/-- Definitional formula for `PaperLib.ProbabilityTheory.MTOQueue.upperThresholdBound`. -/
lemma upperThresholdBound_def :
    P.upperThresholdBound =
      if P.r * (P.c - P.l) < P.mu then
        Nat.floor (P.r * (P.R - P.p) / Real.log (P.mu / P.v))
      else 0 := by rfl

/-- Floor formula for `upperThresholdBound` when the compensated rate $v = \mu - r(c - l) > 0$. -/
lemma upperThresholdBound_eq_floor (hv : 0 < P.v) :
    P.upperThresholdBound = Nat.floor (P.r * (P.R - P.p) / Real.log (P.mu / P.v)) := by
  rw [upperThresholdBound_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ by rw [v_def] at hv; linarith

/-- Dynamic provider profit $P(D) = \lambda \sum_{n=0}^{n_0(D)-1} q(n; n_0(D)) G_n(d_n)$. -/
def dynamicProfit (D : ℕ → WithTop NNReal) : ℝ :=
  P.lam * ∑ n ∈ Finset.range (P.balkThreshold D),
    P.steadyState (P.balkThreshold D) n * P.providerProfitExt n (D n)

/-- Definitional formula for `PaperLib.ProbabilityTheory.MTOQueue.dynamicProfit`. -/
lemma dynamicProfit_def (D : ℕ → WithTop NNReal) :
    P.dynamicProfit D = P.lam * ∑ n ∈ Finset.range (P.balkThreshold D),
      P.steadyState (P.balkThreshold D) n * P.providerProfitExt n (D n) := by rfl

/-- Single-quote provider profit $P_c(q) = P(q, q, \dots)$. -/
def singleProfit (q : WithTop NNReal) : ℝ :=
  P.dynamicProfit (fun _ ↦ q)

/-- Definitional formula for `PaperLib.ProbabilityTheory.MTOQueue.singleProfit`. -/
lemma singleProfit_def (q : WithTop NNReal) :
    P.singleProfit q = P.dynamicProfit (fun _ ↦ q) := by rfl

/-- Dynamic social benefit $S(D) = \lambda \sum_{n=0}^{n_0(D)-1} q(n; n_0(D))
(G_n(d_n) + B_n(d_n))$. -/
def dynamicSocial (D : ℕ → WithTop NNReal) : ℝ :=
  P.lam * ∑ n ∈ Finset.range (P.balkThreshold D),
    P.steadyState (P.balkThreshold D) n *
      (P.providerProfitExt n (D n) + P.customerUtilityExt n (D n))

/-- Definitional formula for `PaperLib.ProbabilityTheory.MTOQueue.dynamicSocial`. -/
lemma dynamicSocial_def (D : ℕ → WithTop NNReal) :
    P.dynamicSocial D = P.lam * ∑ n ∈ Finset.range (P.balkThreshold D),
      P.steadyState (P.balkThreshold D) n *
        (P.providerProfitExt n (D n) + P.customerUtilityExt n (D n)) := by rfl

/-- Single-quote social benefit $S_c(q) = S(q, q, \dots)$. -/
def singleSocial (q : WithTop NNReal) : ℝ :=
  P.dynamicSocial (fun _ ↦ q)

/-- Definitional formula for `PaperLib.ProbabilityTheory.MTOQueue.singleSocial`. -/
lemma singleSocial_def (q : WithTop NNReal) :
    P.singleSocial q = P.dynamicSocial (fun _ ↦ q) := by rfl

/-- Fixed-threshold dynamic provider profit $P(n_0, D)$. -/
def providerProfitFixed (n₀ : ℕ) (D : ℕ → WithTop NNReal) : ℝ :=
  P.lam * ∑ n ∈ Finset.range n₀, P.steadyState n₀ n * P.joiningProfitExt n (D n)

/-- Definitional formula for `PaperLib.ProbabilityTheory.MTOQueue.providerProfitFixed`. -/
lemma providerProfitFixed_def (n₀ : ℕ) (D : ℕ → WithTop NNReal) :
    P.providerProfitFixed n₀ D =
      P.lam * ∑ n ∈ Finset.range n₀, P.steadyState n₀ n * P.joiningProfitExt n (D n) := by rfl

/-- Fixed-threshold single-quote provider profit $P_c(n_0, q)$. -/
def singleProviderProfitFixed (n₀ : ℕ) (q : WithTop NNReal) : ℝ :=
  P.providerProfitFixed n₀ (fun _ ↦ q)

/-- Definitional formula for
`PaperLib.ProbabilityTheory.MTOQueue.singleProviderProfitFixed`. -/
lemma singleProviderProfitFixed_def (n₀ : ℕ) (q : WithTop NNReal) :
    P.singleProviderProfitFixed n₀ q = P.providerProfitFixed n₀ (fun _ ↦ q) := by rfl

/-- Fixed-threshold dynamic social benefit $S(n_0, D)$. -/
def socialFixed (n₀ : ℕ) (D : ℕ → WithTop NNReal) : ℝ :=
  P.lam * ∑ n ∈ Finset.range n₀,
    P.steadyState n₀ n * (P.joiningProfitExt n (D n) + P.customerUtilityExt n (D n))

/-- Definitional formula for `PaperLib.ProbabilityTheory.MTOQueue.socialFixed`. -/
lemma socialFixed_def (n₀ : ℕ) (D : ℕ → WithTop NNReal) :
    P.socialFixed n₀ D = P.lam * ∑ n ∈ Finset.range n₀,
      P.steadyState n₀ n * (P.joiningProfitExt n (D n) + P.customerUtilityExt n (D n)) := by rfl

/-- Fixed-threshold single-quote social benefit $S_c(n_0, q)$. -/
def singleSocialFixed (n₀ : ℕ) (q : WithTop NNReal) : ℝ :=
  P.socialFixed n₀ (fun _ ↦ q)

/-- Definitional formula for `PaperLib.ProbabilityTheory.MTOQueue.singleSocialFixed`. -/
lemma singleSocialFixed_def (n₀ : ℕ) (q : WithTop NNReal) :
    P.singleSocialFixed n₀ q = P.socialFixed n₀ (fun _ ↦ q) := by rfl

end MTOQueue

-- Non-degenerate textbook witness for an observable M/M/1 Make-To-Order queueing system with
-- CARA customers (R = 2, p = 1, c = 1, l = 1/2, λ = 1, μ = 2, r = 1), verifying exact values
-- of the traffic intensity, effective rates, expected lateness, joining profits, and
-- finite-buffer steady-state distribution under standard Lean axioms.
example :
    ∃ P : MTOQueue,
      P.rho = 1 / 2 ∧
      P.v = 3 / 2 ∧
      P.uncompRate = 1 ∧
      P.expectedLateness 0 0 = 1 / 2 ∧
      P.joiningProfit 0 0 = 3 / 4 ∧
      P.joiningProfitExt 0 ⊤ = 1 ∧
      P.steadyState 2 1 = 2 / 7 := by
  let P : MTOQueue :=
    { R := 2
      p := 1
      c := 1
      l := 1 / 2
      lam := 1
      mu := 2
      r := 1
      lam_pos := by norm_num
      mu_pos := by norm_num
      l_nonneg := by norm_num
      l_le_c := by norm_num
      p_le_R := by norm_num
      r_pos := by norm_num }
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [P, MTOQueue.rho_def]
  · simp only [P, MTOQueue.v_def]; norm_num
  · simp only [P, MTOQueue.uncompRate_def]; norm_num
  · rw [MTOQueue.expectedLateness_zero]; norm_num [P]
  · rw [MTOQueue.joiningProfit_def, MTOQueue.expectedLateness_zero]
    simp only [P]
    norm_num
  · simp [P]
  · rw [MTOQueue.steadyState_def]
    have hrho : P.rho = 1 / 2 := by simp [P, MTOQueue.rho_def]
    rw [hrho, mm1FinSteadyState_of_le (by norm_num), Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    norm_num

end PaperLib.ProbabilityTheory
