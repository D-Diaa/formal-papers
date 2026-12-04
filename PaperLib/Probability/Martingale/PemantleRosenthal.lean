module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Process.Adapted

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Pemantle–Rosenthal Uniform L² Bound for Processes with Negative Drift and Bounded 4th Moments

This module formalizes the `p = 4, r = 2` case of the Pemantle–Rosenthal uniform `L²` boundedness
theorem (Pemantle & Rosenthal, *Moment conditions for a sequence with negative drift to be
uniformly bounded in $L^r$*, Stochastic Process. Appl. 82 (1999), 143–155):

If a nonnegative adapted real process $(\xi_t)_{t \in \mathbb{N}}$ on a probability space satisfies
$\xi_0 \le J$, has conditional drift $\mathbb{E}[\xi_{t+1} - \xi_t \mid \mathcal{F}_t] \le -b$
whenever $\xi_t > J$ ($b > 0$), and has conditional fourth-moment increments uniformly bounded by
$M \ge 0$, then $\sup_{t \in \mathbb{N}} \mathbb{E}[\xi_t^2]$ is bounded by an explicit constant
`ProbabilityTheory.pemantleRosenthalBound b J M` depending only on `b`, `J`, and `M`.

The proof proceeds in three main steps:
1. An inductive `L⁴`-to-`L¹`/`L²` integrability bootstrap for $\xi_t$ and its increments.
2. An inductive cubic upper-tail bound $\mathbb{P}(\xi_n > x) \le C / x^3$ for all $n$ and all
   $x \ge x_0$, proved via a four-event decomposition over the lookback window $[n - T, n]$ with
   $T = \lfloor x / (4b) \rfloor$ and an exponential MGF martingale inequality for symmetrically
   truncated increments.
3. Layer-cake integration of the cubic tail bound to obtain the uniform $L^2$ moment bound, together
   with a mixed-filtration corollary (`integral_sq_le_pemantleRosenthalBound_of_natural`) where
   the fourth-moment bound is conditioned on the natural filtration of $\xi$.

## Main declarations

* `ProbabilityTheory.pemantleRosenthalThreshold`,
  `ProbabilityTheory.pemantleRosenthalTailConst`,
  `ProbabilityTheory.pemantleRosenthalBound` (with `_def`, `_pos`, and `@[simp]` evaluation API):
  explicit constants for the tail threshold, cubic tail coefficient, and uniform $L^2$ bound.
* `ProbabilityTheory.measureReal_gt_le_pemantleRosenthalTailConst_div_cube`: uniform cubic tail
  bound $\mathbb{P}(\xi_n > x) \le C / x^3$ above `pemantleRosenthalThreshold b J M`.
* `ProbabilityTheory.integral_sq_le_pemantleRosenthalBound`: uniform $L^2$ boundedness under
  drift and fourth-moment assumptions on a filtration $\mathcal{F}$.
* `ProbabilityTheory.integral_sq_le_pemantleRosenthalBound_of_natural`: mixed-filtration corollary
  with conditional fourth moments given the natural filtration `Filtration.natural`.
* `ProbabilityTheory.exists_dirac_pemantleRosenthal_witness`,
  `ProbabilityTheory.exists_bool_coin_pemantleRosenthal_witness`: concrete deterministic and
  stochastic witnesses on `Measure.dirac ()` and `bernoulliMeasure`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Explicit Pemantle–Rosenthal constants -/

section Constants

/-- Explicit tail threshold $x_0(b, J, M)$ above which the cubic tail estimate
$\mathbb{P}(\xi_n > x) \le C / x^3$ holds in the Pemantle–Rosenthal $L^2$ theorem. -/
noncomputable def pemantleRosenthalThreshold (b J M : ℝ) : ℝ :=
  2 * J + 16 * b + 16 * 10 ^ 9 * M / b + 16 * 10 ^ 24 * M ^ 2 / b ^ 4 + 1

/-- Definitional expansion of `ProbabilityTheory.pemantleRosenthalThreshold`. -/
theorem pemantleRosenthalThreshold_def (b J M : ℝ) :
    pemantleRosenthalThreshold b J M =
      2 * J + 16 * b + 16 * 10 ^ 9 * M / b + 16 * 10 ^ 24 * M ^ 2 / b ^ 4 + 1 :=
  rfl

/-- Evaluation of `pemantleRosenthalThreshold` at `J = 0` and `M = 0`. -/
@[simp]
theorem pemantleRosenthalThreshold_zero_right (b : ℝ) :
    pemantleRosenthalThreshold b 0 0 = 16 * b + 1 := by
  rw [pemantleRosenthalThreshold_def]; ring

/-- Strict positivity of `pemantleRosenthalThreshold` (`≥ 1`) for `0 < b`, `0 ≤ J`, `0 ≤ M`. -/
theorem pemantleRosenthalThreshold_pos {b J M : ℝ} (hb : 0 < b) (hJ : 0 ≤ J) (hM : 0 ≤ M) :
    0 < pemantleRosenthalThreshold b J M := by
  rw [pemantleRosenthalThreshold_def]; positivity

/-- Explicit cubic tail coefficient $C(b, M)$ such that $\mathbb{P}(\xi_n > x) \le C / x^3$
for all $x \ge x_0(b, J, M)$. -/
noncomputable def pemantleRosenthalTailConst (b M : ℝ) : ℝ :=
  7 * (4 * 10 ^ 12 * M / b + 1 / b + 3)

/-- Definitional expansion of `ProbabilityTheory.pemantleRosenthalTailConst`. -/
theorem pemantleRosenthalTailConst_def (b M : ℝ) :
    pemantleRosenthalTailConst b M = 7 * (4 * 10 ^ 12 * M / b + 1 / b + 3) :=
  rfl

/-- Evaluation of `pemantleRosenthalTailConst` at `M = 0`. -/
@[simp]
theorem pemantleRosenthalTailConst_zero_right (b : ℝ) :
    pemantleRosenthalTailConst b 0 = 7 * (1 / b + 3) := by
  rw [pemantleRosenthalTailConst_def]; ring

/-- Strict positivity of `pemantleRosenthalTailConst` for `0 < b` and `0 ≤ M`. -/
theorem pemantleRosenthalTailConst_pos {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M) :
    0 < pemantleRosenthalTailConst b M := by
  rw [pemantleRosenthalTailConst_def]; positivity

/-- Explicit uniform $L^2$ moment bound $x_0^2 + 2 C / x_0$ in the $p = 4, r = 2$
Pemantle–Rosenthal theorem. -/
noncomputable def pemantleRosenthalBound (b J M : ℝ) : ℝ :=
  pemantleRosenthalThreshold b J M ^ 2 +
    2 * pemantleRosenthalTailConst b M / pemantleRosenthalThreshold b J M

/-- Definitional expansion of `ProbabilityTheory.pemantleRosenthalBound`. -/
theorem pemantleRosenthalBound_def (b J M : ℝ) :
    pemantleRosenthalBound b J M =
      pemantleRosenthalThreshold b J M ^ 2 +
        2 * pemantleRosenthalTailConst b M / pemantleRosenthalThreshold b J M :=
  rfl

/-- Strict positivity of `pemantleRosenthalBound` whenever `0 < b`, `0 ≤ J`, and `0 ≤ M`. -/
theorem pemantleRosenthalBound_pos {b J M : ℝ} (hb : 0 < b) (hJ : 0 ≤ J) (hM : 0 ≤ M) :
    0 < pemantleRosenthalBound b J M := by
  rw [pemantleRosenthalBound_def]
  have hx0 := pemantleRosenthalThreshold_pos hb hJ hM
  have hC := pemantleRosenthalTailConst_pos hb hM
  positivity

end Constants

/-! ### Private analytic and integrability helpers -/

section AnalyticHelpers

private lemma exp_le_one_add_add_exp_mul_sq {u B : ℝ} (hu : |u| ≤ B) :
    Real.exp u ≤ 1 + u + Real.exp B * u ^ 2 := by
  have hexpB1 : 1 ≤ Real.exp B := Real.one_le_exp ((abs_nonneg u).trans hu)
  rcases le_or_gt u 0 with hu0 | hu_pos
  · have hquad := Real.exp_le_one_add_add_sq_div_two_of_nonpos hu0
    have hcoeff : (1 / 2 : ℝ) ≤ Real.exp B := by linarith
    have hmul : u ^ 2 / 2 ≤ Real.exp B * u ^ 2 := by nlinarith [sq_nonneg u]
    linarith
  · have hexp_sum : HasSum (fun n : ℕ ↦ u ^ n / (Nat.factorial n : ℝ)) (Real.exp u) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp u
    have h2_sum : HasSum (fun n : ℕ ↦ u ^ (n + 2) / (Nat.factorial (n + 2) : ℝ))
        (Real.exp u - 1 - u) := by
      simpa [Finset.sum_range_succ, sub_sub] using (hasSum_nat_add_iff' 2).2 hexp_sum
    have hterm : ∀ n : ℕ, u ^ (n + 2) / (Nat.factorial (n + 2) : ℝ) ≤
        u ^ 2 * (u ^ n / (Nat.factorial n : ℝ)) := fun n ↦ by
      have hfac_le : (Nat.factorial n : ℝ) ≤ Nat.factorial (n + 2) := by
        exact_mod_cast Nat.factorial_le (Nat.le_add_right n 2)
      rw [show u ^ (n + 2) = u ^ 2 * u ^ n by ring, mul_div_assoc']
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_le
    have hrem : Real.exp u - 1 - u ≤ u ^ 2 * Real.exp u :=
      hasSum_le hterm h2_sum (hexp_sum.mul_left (u ^ 2))
    have hexp_le : Real.exp u ≤ Real.exp B := Real.exp_le_exp.mpr ((le_abs_self u).trans hu)
    nlinarith [sq_nonneg u]

private lemma exp_lam_c_x_mul_lam_sq_le {b M x T : ℝ} (hb : 0 < b) (hM : 0 ≤ M) (hx1 : 1 ≤ x)
    (hx_thr : 16 * 10 ^ 24 * M ^ 2 / b ^ 4 ≤ x) (hT : T ≤ x / (4 * b)) :
    let c : ℝ := 1 / 1000
    let lam : ℝ := 160 * Real.log x / x
    T * (Real.exp (lam * (c * x)) * lam ^ 2 * (4 * Real.sqrt M)) ≤ 1 := by
  intro c lam
  rcases le_or_gt T 0 with hTle | hTpos
  · exact (mul_nonpos_of_nonpos_of_nonneg hTle (by positivity)).trans zero_le_one
  have hx_pos : 0 < x := by linarith
  have hs1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hs2 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hs1
  let u : ℝ := Real.sqrt (Real.sqrt (Real.sqrt x))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hs2
  have hexpB : Real.exp (lam * (c * x)) ≤ Real.sqrt x := by
    have hB_eq : lam * (c * x) = (4 / 25 : ℝ) * Real.log x := by
      simp only [lam, c]; field_simp [hx_pos.ne']; ring
    rw [hB_eq]
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num : (4 / 25 : ℝ) ≤ 1 / 2)
      (Real.log_nonneg hx1))).trans_eq ?_
    rw [show (1 / 2 : ℝ) * Real.log x = Real.log x / 2 by ring, ← Real.log_sqrt hx_pos.le]
    exact Real.exp_log hs1
  have hlog2 : Real.log x ^ 2 ≤ 64 * Real.sqrt (Real.sqrt x) := by
    have hlog_eq : Real.log x = 8 * Real.log u := by
      rw [Real.log_sqrt hs2.le, Real.log_sqrt hs1.le, Real.log_sqrt hx_pos.le]; ring
    have hlog_le : Real.log x ≤ 8 * u := by linarith [Real.log_le_sub_one_of_pos hu_pos]
    have hsq : Real.log x ^ 2 ≤ (8 * u) ^ 2 :=
      sq_le_sq' (by linarith [Real.log_nonneg hx1, hu_pos.le]) hlog_le
    have hu_sq : u ^ 2 = Real.sqrt (Real.sqrt x) := Real.sq_sqrt hs2.le
    nlinarith
  have hlam_sq : lam ^ 2 ≤ 25600 * (64 * Real.sqrt (Real.sqrt x)) / x ^ 2 := by
    simp only [lam]
    rw [show (160 * Real.log x / x) ^ 2 = 25600 * Real.log x ^ 2 / x ^ 2 by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2 (by norm_num)) (by positivity)
  have hstep1 : T * (Real.exp (lam * (c * x)) * lam ^ 2 * (4 * Real.sqrt M)) ≤
      (x / (4 * b)) * (Real.sqrt x * (25600 * (64 * Real.sqrt (Real.sqrt x)) / x ^ 2) *
        (4 * Real.sqrt M)) :=
    mul_le_mul hT (mul_le_mul (mul_le_mul hexpB hlam_sq (by positivity) hs1.le) le_rfl
      (by positivity) (by positivity)) (by positivity) (by positivity)
  have hstep2 :
      (x / (4 * b)) * (Real.sqrt x * (25600 * (64 * Real.sqrt (Real.sqrt x)) / x ^ 2) *
        (4 * Real.sqrt M)) =
      (1638400 * Real.sqrt M / b) / Real.sqrt (Real.sqrt x) := by
    have hprod : Real.sqrt x * Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x) = x := by
      rw [mul_assoc, Real.mul_self_sqrt hs1.le, Real.mul_self_sqrt hx_pos.le]
    rw [eq_div_iff hs2.ne']
    calc (x / (4 * b)) * (Real.sqrt x * (25600 * (64 * Real.sqrt (Real.sqrt x)) / x ^ 2) *
            (4 * Real.sqrt M)) * Real.sqrt (Real.sqrt x)
        = (1638400 * Real.sqrt M / b) *
            (Real.sqrt x * Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x) / x) := by
          field_simp [hb.ne', hx_pos.ne']; ring
      _ = 1638400 * Real.sqrt M / b := by rw [hprod, div_self hx_pos.ne', mul_one]
  have hpow4 : (1638400 * Real.sqrt M / b) ^ 4 ≤ x := by
    have hM2 : Real.sqrt M ^ 4 = M ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hM]
    have hnum : (1638400 * Real.sqrt M / b) ^ 4 = 1638400 ^ 4 * M ^ 2 / b ^ 4 := by
      calc (1638400 * Real.sqrt M / b) ^ 4 = 1638400 ^ 4 * Real.sqrt M ^ 4 / b ^ 4 := by ring
        _ = 1638400 ^ 4 * M ^ 2 / b ^ 4 := by rw [hM2]
    have hbd : 1638400 ^ 4 * M ^ 2 / b ^ 4 ≤ 16 * 10 ^ 24 * M ^ 2 / b ^ 4 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg M)) (by positivity)
    linarith
  have hsqrt_le : 1638400 * Real.sqrt M / b ≤ Real.sqrt (Real.sqrt x) :=
    Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le (by simpa only [← pow_mul] using hpow4))
  exact hstep1.trans (hstep2.symm ▸ (div_le_one hs2).mpr hsqrt_le)

private lemma threshold_props {b J M x : ℝ} (hb : 0 < b) (hJ : 0 ≤ J) (hM : 0 ≤ M)
    (hx : pemantleRosenthalThreshold b J M ≤ x) :
    1 ≤ x ∧ 2 * J < x ∧ 16 * b ≤ x ∧
      (16 * 10 ^ 9 * M / b ≤ x ^ 3) ∧ (16 * 10 ^ 24 * M ^ 2 / b ^ 4 ≤ x) := by
  rw [pemantleRosenthalThreshold_def] at hx
  have hx1 : 1 ≤ x := by
    have : 0 ≤ 2 * J + 16 * b + 16 * 10 ^ 9 * M / b + 16 * 10 ^ 24 * M ^ 2 / b ^ 4 := by
      positivity
    linarith
  have hx2J : 2 * J < x := by
    have : 0 < 16 * b + 16 * 10 ^ 9 * M / b + 16 * 10 ^ 24 * M ^ 2 / b ^ 4 + 1 := by positivity
    linarith
  have hx16b : 16 * b ≤ x := by
    have : 0 ≤ 2 * J + 16 * 10 ^ 9 * M / b + 16 * 10 ^ 24 * M ^ 2 / b ^ 4 + 1 := by positivity
    linarith
  have hxM1 : 16 * 10 ^ 9 * M / b ≤ x := by
    have : 0 ≤ 2 * J + 16 * b + 16 * 10 ^ 24 * M ^ 2 / b ^ 4 + 1 := by positivity
    linarith
  have hxM2 : 16 * 10 ^ 24 * M ^ 2 / b ^ 4 ≤ x := by
    have : 0 ≤ 2 * J + 16 * b + 16 * 10 ^ 9 * M / b + 1 := by positivity
    linarith
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  have hx_le_cube : x ≤ x ^ 3 := by nlinarith
  exact ⟨hx1, hx2J, hx16b, hxM1.trans hx_le_cube, hxM2⟩

end AnalyticHelpers

/-! ### Integrability bootstrap -/

section IntegrabilityBootstrap

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ m0}
  {ξ : ℕ → Ω → ℝ}

private lemma integrable_sq_of_adapt [IsProbabilityMeasure P] {J : ℝ}
    (hξ_nonneg : ∀ t ω, 0 ≤ ξ t ω) (hξ_adapt : Adapted ℱ (fun t ↦ ξ t))
    (hξ₀ : ∀ ω, ξ 0 ω ≤ J)
    (hξ_int4 : ∀ t, Integrable (fun ω ↦ |ξ (t + 1) ω - ξ t ω| ^ 4) P) :
    ∀ t, Integrable (fun ω ↦ ξ t ω ^ 2) P := by
  have h4 : ∀ t, Integrable (fun ω ↦ ξ t ω ^ 4) P := fun t ↦ by
    induction t with
    | zero =>
      refine Integrable.of_bound
        ((hξ_adapt.measurable (i := 0)).pow_const 4).aestronglyMeasurable (J ^ 4)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (hξ_nonneg 0 ω) 4)]
      exact pow_le_pow_left₀ (hξ_nonneg 0 ω) (hξ₀ ω) 4
    | succ t ih =>
      refine ((ih.add (hξ_int4 t)).const_mul 8).mono'
        ((hξ_adapt.measurable (i := t + 1)).pow_const 4).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (hξ_nonneg (t + 1) ω) 4)]
      set a : ℝ := ξ t ω
      set c : ℝ := |ξ (t + 1) ω - ξ t ω|
      have hle : ξ (t + 1) ω ≤ a + c := by linarith [le_abs_self (ξ (t + 1) ω - ξ t ω)]
      have hpow : ξ (t + 1) ω ^ 4 ≤ (a + c) ^ 4 :=
        pow_le_pow_left₀ (hξ_nonneg (t + 1) ω) hle 4
      have h1 : (a + c) ^ 2 ≤ 2 * (a ^ 2 + c ^ 2) := by nlinarith [sq_nonneg (a - c)]
      have h2 : (a ^ 2 + c ^ 2) ^ 2 ≤ 2 * (a ^ 4 + c ^ 4) := by
        nlinarith [sq_nonneg (a ^ 2 - c ^ 2)]
      have h8 : (a + c) ^ 4 ≤ 8 * (a ^ 4 + c ^ 4) := by nlinarith [sq_nonneg (a + c)]
      dsimp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linarith
  intro t
  refine ((integrable_const (1 : ℝ)).add (h4 t)).mono'
    ((hξ_adapt.measurable (i := t)).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  dsimp only [Pi.add_apply]
  rcases le_total (ξ t ω) 1 with h | h
  · nlinarith [pow_nonneg (hξ_nonneg t ω) 4]
  · have : 1 ≤ ξ t ω ^ 2 := by nlinarith
    nlinarith [hξ_nonneg t ω]

private lemma integrable_diff_of_int4 [IsProbabilityMeasure P]
    (hξ_adapt : Adapted ℱ (fun t ↦ ξ t))
    (hξ_int4 : ∀ t, Integrable (fun ω ↦ |ξ (t + 1) ω - ξ t ω| ^ 4) P) :
    ∀ t, Integrable (fun ω ↦ ξ (t + 1) ω - ξ t ω) P := fun t ↦ by
  refine ((integrable_const (1 : ℝ)).add (hξ_int4 t)).mono'
    ((hξ_adapt.measurable (i := t + 1)).sub (hξ_adapt.measurable (i := t))).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  dsimp only [Pi.add_apply]
  rcases le_total |ξ (t + 1) ω - ξ t ω| 1 with h | h
  · linarith [pow_nonneg (abs_nonneg (ξ (t + 1) ω - ξ t ω)) 4]
  · have : |ξ (t + 1) ω - ξ t ω| ≤ |ξ (t + 1) ω - ξ t ω| ^ 2 := by nlinarith
    have : |ξ (t + 1) ω - ξ t ω| ^ 2 ≤ |ξ (t + 1) ω - ξ t ω| ^ 4 := by nlinarith
    linarith

private lemma integrable_diff_sq_of_int4 [IsProbabilityMeasure P]
    (hξ_adapt : Adapted ℱ (fun t ↦ ξ t))
    (hξ_int4 : ∀ t, Integrable (fun ω ↦ |ξ (t + 1) ω - ξ t ω| ^ 4) P) :
    ∀ t, Integrable (fun ω ↦ (ξ (t + 1) ω - ξ t ω) ^ 2) P := fun t ↦ by
  refine ((integrable_const (1 : ℝ)).add (hξ_int4 t)).mono'
    (((hξ_adapt.measurable (i := t + 1)).sub
      (hξ_adapt.measurable (i := t))).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  dsimp only [Pi.add_apply]
  rcases le_total |ξ (t + 1) ω - ξ t ω| 1 with h | h
  · nlinarith [pow_nonneg (abs_nonneg (ξ (t + 1) ω - ξ t ω)) 4]
  · have : 1 ≤ |ξ (t + 1) ω - ξ t ω| ^ 2 := by nlinarith
    nlinarith [abs_nonneg (ξ (t + 1) ω - ξ t ω)]

private lemma condExp_diff_sq_le_sqrt
    (hξ_int4 : ∀ t, Integrable (fun ω ↦ |ξ (t + 1) ω - ξ t ω| ^ 4) P)
    {M : ℝ}
    (hmom4 : ∀ t, P[fun ω' ↦ |ξ (t + 1) ω' - ξ t ω'| ^ 4 | ℱ t] ≤ᵐ[P] fun _ ↦ M) :
    ∀ t, P[fun ω' ↦ (ξ (t + 1) ω' - ξ t ω') ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ Real.sqrt M := fun t ↦ by
  have h4_eq : (fun ω ↦ ‖(ξ (t + 1) ω - ξ t ω) ^ 2‖ ^ (2 : ℝ)) =
      fun ω ↦ |ξ (t + 1) ω - ξ t ω| ^ 4 := by
    ext ω; rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, Real.rpow_two]; ring
  have hj := Integrable.norm_condExp_rpow_le (m := ℱ t) (p := 2) (by norm_num)
    (by rw [h4_eq]; exact hξ_int4 t)
  filter_upwards [hj, hmom4 t] with ω hωj hω4
  rw [h4_eq, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hωj
  exact Real.le_sqrt_of_sq_le (hωj.trans hω4)

end IntegrabilityBootstrap

/-! ### Truncated increment martingale-difference MGF -/

section TruncatedMartingaleMGF

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ m0}
  {ξ : ℕ → Ω → ℝ}

private noncomputable def truncInc (ξ : ℕ → Ω → ℝ) (θ : ℝ) (s : ℕ) (ω : Ω) : ℝ :=
  if |ξ (s + 1) ω - ξ s ω| ≤ θ then ξ (s + 1) ω - ξ s ω else 0

private noncomputable def truncTailInc (ξ : ℕ → Ω → ℝ) (θ : ℝ) (s : ℕ) (ω : Ω) : ℝ :=
  if |ξ (s + 1) ω - ξ s ω| ≤ θ then 0 else ξ (s + 1) ω - ξ s ω

private noncomputable def truncMartDiff (ℱ : Filtration ℕ m0) (P : Measure Ω)
    (ξ : ℕ → Ω → ℝ) (θ K : ℝ) (a s : ℕ) (ω : Ω) : ℝ :=
  if ∀ u ∈ Finset.Icc a s, K < ξ u ω then
    truncInc ξ θ s ω - P[truncInc ξ θ s | ℱ s] ω
  else 0

private noncomputable def truncMartSum (ℱ : Filtration ℕ m0) (P : Measure Ω)
    (ξ : ℕ → Ω → ℝ) (θ K : ℝ) (a k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range k, truncMartDiff ℱ P ξ θ K a (a + j) ω

private lemma measurable_truncInc (hξ_adapt : Adapted ℱ (fun t ↦ ξ t)) (θ : ℝ) (s : ℕ) :
    Measurable[ℱ (s + 1)] (truncInc ξ θ s) := by
  have hΔ : Measurable[ℱ (s + 1)] (fun ω ↦ ξ (s + 1) ω - ξ s ω) :=
    (hξ_adapt (s + 1)).sub (hξ_adapt.measurable_le (Nat.le_succ s))
  exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hΔ) measurable_const)
    hΔ measurable_const

private lemma abs_truncInc_le {θ : ℝ} (hθ : 0 ≤ θ) (ξ : ℕ → Ω → ℝ) (s : ℕ) (ω : Ω) :
    |truncInc ξ θ s ω| ≤ θ := by
  dsimp only [truncInc]
  split_ifs with h
  · exact h
  · simpa only [abs_zero] using hθ

private lemma integrable_truncInc [IsProbabilityMeasure P] (hξ_adapt : Adapted ℱ (fun t ↦ ξ t))
    {θ : ℝ} (hθ : 0 ≤ θ) (s : ℕ) :
    Integrable (truncInc ξ θ s) P := by
  refine Integrable.of_bound ((measurable_truncInc hξ_adapt θ s).mono (ℱ.le _)
    le_rfl).aestronglyMeasurable θ (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_truncInc_le hθ ξ s ω

private lemma abs_condExp_truncInc_le [IsProbabilityMeasure P]
    (hξ_adapt : Adapted ℱ (fun t ↦ ξ t)) {θ : ℝ} (hθ : 0 ≤ θ) (s : ℕ) :
    ∀ᵐ ω ∂P, |P[truncInc ξ θ s | ℱ s] ω| ≤ θ := by
  have hint := integrable_truncInc (P := P) hξ_adapt hθ s
  have hc1 := condExp_const (μ := P) (ℱ.le s) θ
  have hc2 := condExp_const (μ := P) (ℱ.le s) (-θ)
  have hle := condExp_mono (m := ℱ s) hint (integrable_const θ)
    (ae_of_all _ fun ω ↦ (abs_le.mp (abs_truncInc_le hθ ξ s ω)).2)
  have hge := condExp_mono (m := ℱ s) (integrable_const (-θ)) hint
    (ae_of_all _ fun ω ↦ (abs_le.mp (abs_truncInc_le hθ ξ s ω)).1)
  filter_upwards [hle, hge] with ω h1 h2
  rw [hc1] at h1
  rw [hc2] at h2
  exact abs_le.mpr ⟨h2, h1⟩

private lemma condExp_truncInc_le_neg_half [IsProbabilityMeasure P] {b J M θ K : ℝ}
    (hb : 0 < b) (hJK : J < K) (hθ : 0 < θ) (hθ3 : 2 * M / b ≤ θ ^ 3)
    (hξ_adapt : Adapted ℱ (fun t ↦ ξ t))
    (hξ_int4 : ∀ t, Integrable (fun ω ↦ |ξ (t + 1) ω - ξ t ω| ^ 4) P)
    (hdrift : ∀ t, ∀ᵐ ω ∂P, J < ξ t ω → P[fun ω' ↦ ξ (t + 1) ω' - ξ t ω' | ℱ t] ω ≤ -b)
    (hmom4 : ∀ t, P[fun ω' ↦ |ξ (t + 1) ω' - ξ t ω'| ^ 4 | ℱ t] ≤ᵐ[P] fun _ ↦ M)
    (s : ℕ) :
    ∀ᵐ ω ∂P, K < ξ s ω → P[truncInc ξ θ s | ℱ s] ω ≤ -b / 2 := by
  have hint_d := integrable_diff_of_int4 (P := P) hξ_adapt hξ_int4 s
  have hint_t := integrable_truncInc (P := P) hξ_adapt hθ.le s
  have hsplit : truncInc ξ θ s = (fun ω ↦ ξ (s + 1) ω - ξ s ω) - truncTailInc ξ θ s := by
    ext ω; dsimp only [Pi.sub_apply, truncInc, truncTailInc]; split_ifs <;> ring
  have hint_tail : Integrable (truncTailInc ξ θ s) P := by
    rw [show truncTailInc ξ θ s = (fun ω ↦ ξ (s + 1) ω - ξ s ω) - truncInc ξ θ s by
      ext ω; dsimp only [Pi.sub_apply, truncInc, truncTailInc]; split_ifs <;> ring]
    exact hint_d.sub hint_t
  have htail_pt : ∀ ω, -truncTailInc ξ θ s ω ≤ |ξ (s + 1) ω - ξ s ω| ^ 4 / θ ^ 3 := fun ω ↦ by
    dsimp only [truncTailInc]
    split_ifs with h
    · rw [neg_zero]; positivity
    · have h1 : 1 ≤ (|ξ (s + 1) ω - ξ s ω| / θ) ^ 3 :=
        one_le_pow₀ ((one_le_div hθ).mpr (lt_of_not_ge h).le)
      calc -((ξ (s + 1) ω - ξ s ω))
          ≤ |ξ (s + 1) ω - ξ s ω| := neg_le_abs _
        _ ≤ |ξ (s + 1) ω - ξ s ω| * (|ξ (s + 1) ω - ξ s ω| / θ) ^ 3 :=
            le_mul_of_one_le_right (abs_nonneg _) h1
        _ = |ξ (s + 1) ω - ξ s ω| ^ 4 / θ ^ 3 := by ring
  have hce_sub := condExp_sub hint_d hint_tail (ℱ s)
  have hce_tail : P[-truncTailInc ξ θ s | ℱ s] ≤ᵐ[P]
      P[(1 / θ ^ 3) • (fun ω ↦ |ξ (s + 1) ω - ξ s ω| ^ 4) | ℱ s] :=
    condExp_mono hint_tail.neg ((hξ_int4 s).smul (1 / θ ^ 3))
      (ae_of_all _ fun ω ↦ by
        simpa only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, one_div, inv_mul_eq_div]
          using htail_pt ω)
  have hM_bound : M / θ ^ 3 ≤ b / 2 := by
    rw [div_le_iff₀ (pow_pos hθ 3)]
    have h1 := mul_le_mul_of_nonneg_left hθ3 (by positivity : 0 ≤ b / 2)
    have h2 : (b / 2) * (2 * M / b) = M := by field_simp [hb.ne']
    linarith
  filter_upwards [hdrift s, hmom4 s, hce_sub, condExp_neg (truncTailInc ξ θ s) (ℱ s),
      hce_tail, condExp_smul (1 / θ ^ 3) (fun ω ↦ |ξ (s + 1) ω - ξ s ω| ^ 4) (ℱ s)] with
      ω hωd hωm hωsub hωneg hωtail hωsmul hK
  have htail_le : -P[truncTailInc ξ θ s | ℱ s] ω ≤ M / θ ^ 3 := by
    calc -P[truncTailInc ξ θ s | ℱ s] ω
        = P[-truncTailInc ξ θ s | ℱ s] ω := hωneg.symm
      _ ≤ P[(1 / θ ^ 3) • (fun ω' ↦ |ξ (s + 1) ω' - ξ s ω'| ^ 4) | ℱ s] ω := hωtail
      _ = (1 / θ ^ 3) * P[fun ω' ↦ |ξ (s + 1) ω' - ξ s ω'| ^ 4 | ℱ s] ω := by
          simpa only [Pi.smul_apply, smul_eq_mul] using hωsmul
      _ ≤ (1 / θ ^ 3) * M := mul_le_mul_of_nonneg_left hωm (by positivity)
      _ = M / θ ^ 3 := by ring
  have hsub_eval : P[truncInc ξ θ s | ℱ s] ω =
      P[fun ω' ↦ ξ (s + 1) ω' - ξ s ω' | ℱ s] ω - P[truncTailInc ξ θ s | ℱ s] ω := by
    simpa only [← hsplit, Pi.sub_apply] using hωsub
  linarith [hωd (hJK.trans hK)]

private lemma measurableSet_forall_Icc (hξ_adapt : Adapted ℱ (fun t ↦ ξ t)) (K : ℝ)
    (a s : ℕ) :
    MeasurableSet[ℱ s] {ω | ∀ u ∈ Finset.Icc a s, K < ξ u ω} := by
  rw [show {ω | ∀ u ∈ Finset.Icc a s, K < ξ u ω} =
      ⋂ u ∈ Finset.Icc a s, {ω | K < ξ u ω} by ext ω; simp]
  exact Finset.measurableSet_biInter _ fun u hu ↦
    measurableSet_lt measurable_const (hξ_adapt.measurable_le (Finset.mem_Icc.mp hu).2)

private lemma stronglyMeasurable_truncMartDiff (hξ_adapt : Adapted ℱ (fun t ↦ ξ t))
    (θ K : ℝ) (a s : ℕ) :
    StronglyMeasurable[ℱ (s + 1)] (truncMartDiff ℱ P ξ θ K a s) := by
  have hA : MeasurableSet[ℱ (s + 1)] {ω | ∀ u ∈ Finset.Icc a s, K < ξ u ω} :=
    ℱ.mono (Nat.le_succ s) _ (measurableSet_forall_Icc hξ_adapt K a s)
  have hdiff_eq : truncMartDiff ℱ P ξ θ K a s =
      {ω | ∀ u ∈ Finset.Icc a s, K < ξ u ω}.indicator
        (truncInc ξ θ s - P[truncInc ξ θ s | ℱ s]) := by
    ext ω; simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.sub_apply, truncMartDiff]
  rw [hdiff_eq]
  exact ((measurable_truncInc hξ_adapt θ s).stronglyMeasurable.sub
    (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ s)))).indicator hA

private lemma abs_truncMartDiff_le [IsProbabilityMeasure P] (hξ_adapt : Adapted ℱ (fun t ↦ ξ t))
    {θ : ℝ} (hθ : 0 ≤ θ) (K : ℝ) (a s : ℕ) :
    ∀ᵐ ω ∂P, |truncMartDiff ℱ P ξ θ K a s ω| ≤ 2 * θ := by
  filter_upwards [abs_condExp_truncInc_le (P := P) hξ_adapt hθ s] with ω hce
  dsimp only [truncMartDiff]
  split_ifs
  · exact (abs_sub _ _).trans (by linarith [abs_truncInc_le hθ ξ s ω])
  · rw [abs_zero]; positivity

private lemma integrable_truncMartDiff [IsProbabilityMeasure P] (hξ_adapt : Adapted ℱ (fun t ↦ ξ t))
    {θ : ℝ} (hθ : 0 ≤ θ) (K : ℝ) (a s : ℕ) :
    Integrable (truncMartDiff ℱ P ξ θ K a s) P := by
  refine Integrable.of_bound ((stronglyMeasurable_truncMartDiff hξ_adapt θ K a s).mono
    (ℱ.le _)).aestronglyMeasurable (2 * θ) ?_
  filter_upwards [abs_truncMartDiff_le (P := P) hξ_adapt hθ K a s] with ω hω
  rwa [Real.norm_eq_abs]

private lemma condExp_truncMartDiff_eq_zero [IsProbabilityMeasure P]
    (hξ_adapt : Adapted ℱ (fun t ↦ ξ t)) {θ : ℝ} (hθ : 0 ≤ θ) (K : ℝ) (a s : ℕ) :
    P[truncMartDiff ℱ P ξ θ K a s | ℱ s] =ᵐ[P] 0 := by
  let A : Set Ω := {ω | ∀ u ∈ Finset.Icc a s, K < ξ u ω}
  have hA : MeasurableSet[ℱ s] A := measurableSet_forall_Icc hξ_adapt K a s
  have hint_t := integrable_truncInc (P := P) hξ_adapt hθ s
  have hint_c : Integrable (P[truncInc ξ θ s | ℱ s]) P := integrable_condExp
  rw [show truncMartDiff ℱ P ξ θ K a s =
      A.indicator (truncInc ξ θ s - P[truncInc ξ θ s | ℱ s]) by
    ext ω; simp [truncMartDiff, A, Set.indicator_apply]]
  have h3 : P[P[truncInc ξ θ s | ℱ s] | ℱ s] = P[truncInc ξ θ s | ℱ s] :=
    condExp_of_stronglyMeasurable (ℱ.le s) stronglyMeasurable_condExp hint_c
  filter_upwards [condExp_indicator (m := ℱ s) (hint_t.sub hint_c) hA,
      condExp_sub hint_t hint_c (ℱ s)] with ω hω1 hω2
  simp only [Pi.zero_apply]
  rw [hω1]
  by_cases hωA : ω ∈ A
  · rw [Set.indicator_of_mem hωA, hω2, Pi.sub_apply, h3, sub_self]
  · simp only [Set.indicator_of_notMem hωA]

private lemma condExp_truncMartDiff_sq_le [IsProbabilityMeasure P]
    (hξ_adapt : Adapted ℱ (fun t ↦ ξ t))
    (hξ_int4 : ∀ t, Integrable (fun ω ↦ |ξ (t + 1) ω - ξ t ω| ^ 4) P)
    {M : ℝ}
    (hmom4 : ∀ t, P[fun ω' ↦ |ξ (t + 1) ω' - ξ t ω'| ^ 4 | ℱ t] ≤ᵐ[P] fun _ ↦ M)
    {θ : ℝ} (hθ : 0 ≤ θ) (K : ℝ) (a s : ℕ) :
    P[fun ω ↦ truncMartDiff ℱ P ξ θ K a s ω ^ 2 | ℱ s] ≤ᵐ[P] fun _ ↦ 4 * Real.sqrt M := by
  have hmeas_w2 : StronglyMeasurable (fun ω ↦ truncMartDiff ℱ P ξ θ K a s ω ^ 2) :=
    ((stronglyMeasurable_truncMartDiff hξ_adapt θ K a s).mono (ℱ.le _)).pow 2
  have hint_w2 : Integrable (fun ω ↦ truncMartDiff ℱ P ξ θ K a s ω ^ 2) P := by
    refine Integrable.of_bound hmeas_w2.aestronglyMeasurable ((2 * θ) ^ 2) ?_
    filter_upwards [abs_truncMartDiff_le (P := P) hξ_adapt hθ K a s] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (truncMartDiff ℱ P ξ θ K a s ω)]) hω
  have hint_t2 : Integrable (fun ω ↦ truncInc ξ θ s ω ^ 2) P := by
    refine Integrable.of_bound (((measurable_truncInc hξ_adapt θ s).mono (ℱ.le _)
      le_rfl).stronglyMeasurable.pow 2).aestronglyMeasurable (θ ^ 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (truncInc ξ θ s ω)]) (abs_truncInc_le hθ ξ s ω)
  have hint_c2 : Integrable (fun ω ↦ P[truncInc ξ θ s | ℱ s] ω ^ 2) P := by
    refine Integrable.of_bound
      (((stronglyMeasurable_condExp (μ := P) (m := ℱ s) (f := truncInc ξ θ s)).mono
        (ℱ.le s)).pow 2).aestronglyMeasurable (θ ^ 2) ?_
    filter_upwards [abs_condExp_truncInc_le (P := P) hξ_adapt hθ s] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (P[truncInc ξ θ s | ℱ s] ω)]) hω
  have hpt : (fun ω ↦ truncMartDiff ℱ P ξ θ K a s ω ^ 2) ≤
      (2 : ℝ) • (fun ω ↦ truncInc ξ θ s ω ^ 2) +
        (2 : ℝ) • (fun ω ↦ P[truncInc ξ θ s | ℱ s] ω ^ 2) := fun ω ↦ by
    dsimp only [truncMartDiff, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · nlinarith [sq_nonneg (truncInc ξ θ s ω + P[truncInc ξ θ s | ℱ s] ω)]
    · rw [zero_pow two_ne_zero]
      positivity
  have htsq : P[fun ω ↦ truncInc ξ θ s ω ^ 2 | ℱ s] ≤ᵐ[P] fun _ ↦ Real.sqrt M :=
    (condExp_mono hint_t2 (integrable_diff_sq_of_int4 hξ_adapt hξ_int4 s) (ae_of_all _ fun ω ↦ by
      dsimp only [truncInc]
      split_ifs
      · exact le_rfl
      · rw [zero_pow two_ne_zero]; exact sq_nonneg _)).trans
      (condExp_diff_sq_le_sqrt hξ_int4 hmom4 s)
  have hj_c2 : (fun ω ↦ P[truncInc ξ θ s | ℱ s] ω ^ 2) ≤ᵐ[P]
      P[fun ω ↦ truncInc ξ θ s ω ^ 2 | ℱ s] := by
    have ht2_norm : Integrable (fun ω ↦ ‖truncInc ξ θ s ω‖ ^ (2 : ℝ)) P := by
      simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs] using hint_t2
    filter_upwards [Integrable.norm_condExp_rpow_le (m := ℱ s) (p := 2) (by norm_num) ht2_norm]
      with ω hω
    simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs] using hω
  have hce_c2 : P[fun ω ↦ P[truncInc ξ θ s | ℱ s] ω ^ 2 | ℱ s] =
      fun ω ↦ P[truncInc ξ θ s | ℱ s] ω ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le s)
      ((stronglyMeasurable_condExp (μ := P) (m := ℱ s) (f := truncInc ξ θ s)).pow 2) hint_c2
  filter_upwards [condExp_mono (m := ℱ s) hint_w2
        ((hint_t2.smul (2 : ℝ)).add (hint_c2.smul (2 : ℝ))) (ae_of_all _ hpt),
      condExp_add (hint_t2.smul (2 : ℝ)) (hint_c2.smul (2 : ℝ)) (ℱ s),
      condExp_smul (2 : ℝ) (fun ω ↦ truncInc ξ θ s ω ^ 2) (ℱ s),
      condExp_smul (2 : ℝ) (fun ω ↦ P[truncInc ξ θ s | ℱ s] ω ^ 2) (ℱ s),
      hj_c2, htsq] with ω h1 h2 h3 h4 h5 h6
  rw [h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    hce_c2] at h1
  linarith

private lemma integrable_exp_truncMartSum [IsProbabilityMeasure P]
    (hξ_adapt : Adapted ℱ (fun t ↦ ξ t)) {θ : ℝ} (hθ : 0 ≤ θ) (K lam : ℝ)
    (hlam : 0 ≤ lam) (a k : ℕ) :
    Integrable (fun ω ↦ Real.exp (lam * truncMartSum ℱ P ξ θ K a k ω)) P := by
  have hsum_fn : truncMartSum ℱ P ξ θ K a k =
      ∑ j ∈ Finset.range k, truncMartDiff ℱ P ξ θ K a (a + j) := by
    ext ω; simp [truncMartSum]
  have hsm_sum : StronglyMeasurable[ℱ (a + k)] (truncMartSum ℱ P ξ θ K a k) := by
    rw [hsum_fn]
    refine Finset.stronglyMeasurable_sum (Finset.range k) fun j hj ↦ ?_
    have hle : a + j + 1 ≤ a + k := by rw [Finset.mem_range] at hj; omega
    exact (stronglyMeasurable_truncMartDiff hξ_adapt θ K a (a + j)).mono (ℱ.mono hle)
  have hall : ∀ᵐ ω ∂P, |truncMartSum ℱ P ξ θ K a k ω| ≤ (k : ℝ) * (2 * θ) := by
    have hae : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range k,
        |truncMartDiff ℱ P ξ θ K a (a + j) ω| ≤ 2 * θ :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun j _ ↦
        abs_truncMartDiff_le hξ_adapt hθ K a (a + j)
    filter_upwards [hae] with ω hω
    calc |truncMartSum ℱ P ξ θ K a k ω|
        ≤ ∑ j ∈ Finset.range k, |truncMartDiff ℱ P ξ θ K a (a + j) ω| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range k, (2 * θ) := Finset.sum_le_sum hω
      _ = (k : ℝ) * (2 * θ) := by simp [Finset.sum_const, nsmul_eq_mul]
  refine Integrable.of_bound (Real.continuous_exp.comp_stronglyMeasurable
    ((hsm_sum.mono (ℱ.le _)).const_mul lam)).aestronglyMeasurable
    (Real.exp (lam * ((k : ℝ) * (2 * θ)))) ?_
  filter_upwards [hall] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hω) hlam

private lemma integral_exp_truncMartSum_le [IsProbabilityMeasure P]
    (hξ_adapt : Adapted ℱ (fun t ↦ ξ t))
    (hξ_int4 : ∀ t, Integrable (fun ω ↦ |ξ (t + 1) ω - ξ t ω| ^ 4) P)
    {M : ℝ}
    (hmom4 : ∀ t, P[fun ω' ↦ |ξ (t + 1) ω' - ξ t ω'| ^ 4 | ℱ t] ≤ᵐ[P] fun _ ↦ M)
    {θ : ℝ} (hθ : 0 ≤ θ) (K lam : ℝ) (hlam : 0 ≤ lam) (a : ℕ) :
    ∀ k : ℕ,
      ∫ ω, Real.exp (lam * truncMartSum ℱ P ξ θ K a k ω) ∂P ≤
        Real.exp ((k : ℝ) * (Real.exp (lam * (2 * θ)) * lam ^ 2 * (4 * Real.sqrt M))) := by
  intro k
  induction k with
  | zero => simp [truncMartSum]
  | succ k ih =>
    let W : Ω → ℝ := truncMartDiff ℱ P ξ θ K a (a + k)
    let Z : Ω → ℝ := fun ω ↦ Real.exp (lam * truncMartSum ℱ P ξ θ K a k ω)
    let U : Ω → ℝ := fun ω ↦ Real.exp (lam * W ω)
    have hW_int : Integrable W P := integrable_truncMartDiff hξ_adapt hθ K a (a + k)
    have hW_meas : StronglyMeasurable W :=
      (stronglyMeasurable_truncMartDiff hξ_adapt θ K a (a + k)).mono (ℱ.le _)
    have hW2_int : Integrable (fun ω ↦ W ω ^ 2) P := by
      refine Integrable.of_bound (hW_meas.pow 2).aestronglyMeasurable ((2 * θ) ^ 2) ?_
      filter_upwards [abs_truncMartDiff_le (P := P) hξ_adapt hθ K a (a + k)] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (W ω)]) hω
    have hU_int : Integrable U P := by
      refine Integrable.of_bound
        (Real.continuous_exp.comp_stronglyMeasurable (hW_meas.const_mul lam)).aestronglyMeasurable
        (Real.exp (lam * (2 * θ))) ?_
      filter_upwards [abs_truncMartDiff_le (P := P) hξ_adapt hθ K a (a + k)] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hω) hlam
    have hZ_meas : StronglyMeasurable[ℱ (a + k)] Z := by
      have hsum_fn : truncMartSum ℱ P ξ θ K a k =
          ∑ j ∈ Finset.range k, truncMartDiff ℱ P ξ θ K a (a + j) := by
        ext ω; simp [truncMartSum]
      refine Real.continuous_exp.comp_stronglyMeasurable ((?_ :
        StronglyMeasurable[ℱ (a + k)] (truncMartSum ℱ P ξ θ K a k)).const_mul lam)
      rw [hsum_fn]
      refine Finset.stronglyMeasurable_sum (Finset.range k) fun j hj ↦ ?_
      have hle : a + j + 1 ≤ a + k := by rw [Finset.mem_range] at hj; omega
      exact (stronglyMeasurable_truncMartDiff hξ_adapt θ K a (a + j)).mono (ℱ.mono hle)
    have hZU_eq : (fun ω ↦ Z ω * U ω) =
        fun ω ↦ Real.exp (lam * truncMartSum ℱ P ξ θ K a (k + 1) ω) := by
      ext ω; simp only [Z, U, W, truncMartSum, Finset.sum_range_succ, mul_add, Real.exp_add]
    let Cstep : ℝ := Real.exp (lam * (2 * θ)) * lam ^ 2 * (4 * Real.sqrt M)
    have hU_pt : U ≤ᵐ[P] (fun _ ↦ (1 : ℝ)) + lam • W +
        (Real.exp (lam * (2 * θ)) * lam ^ 2) • (fun ω ↦ W ω ^ 2) := by
      filter_upwards [abs_truncMartDiff_le (P := P) hξ_adapt hθ K a (a + k)] with ω hω
      have hlamW : |lam * W ω| ≤ lam * (2 * θ) := by
        rw [abs_mul, abs_of_nonneg hlam]; exact mul_le_mul_of_nonneg_left hω hlam
      have hexp := exp_le_one_add_add_exp_mul_sq (u := lam * W ω) (B := lam * (2 * θ)) hlamW
      dsimp only [U, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [sq_nonneg (W ω), Real.exp_pos (lam * (2 * θ))]
    have hrhs_int : Integrable
        ((fun _ ↦ (1 : ℝ)) + lam • W +
          (Real.exp (lam * (2 * θ)) * lam ^ 2) • (fun ω ↦ W ω ^ 2)) P :=
      ((integrable_const (1 : ℝ)).add (hW_int.smul lam)).add
        (hW2_int.smul (Real.exp (lam * (2 * θ)) * lam ^ 2))
    have hce_U : P[U | ℱ (a + k)] ≤ᵐ[P] fun _ ↦ Real.exp Cstep := by
      filter_upwards [condExp_mono hU_int hrhs_int hU_pt,
          condExp_add ((integrable_const (1 : ℝ)).add (hW_int.smul lam))
            (hW2_int.smul (Real.exp (lam * (2 * θ)) * lam ^ 2)) (ℱ (a + k)),
          condExp_add (integrable_const (1 : ℝ)) (hW_int.smul lam) (ℱ (a + k)),
          condExp_smul lam W (ℱ (a + k)),
          condExp_smul (Real.exp (lam * (2 * θ)) * lam ^ 2) (fun ω ↦ W ω ^ 2) (ℱ (a + k)),
          condExp_truncMartDiff_eq_zero (P := P) hξ_adapt hθ K a (a + k),
          condExp_truncMartDiff_sq_le hξ_adapt hξ_int4 hmom4 hθ K a (a + k)] with
          ω hω1 hω2 hω3 hω4 hω5 hωW0 hωW2
      have hc1 : P[fun _ : Ω ↦ (1 : ℝ) | ℱ (a + k)] = fun _ ↦ 1 := condExp_const (ℱ.le (a + k)) 1
      rw [hω2, Pi.add_apply, hω3, Pi.add_apply, hc1, hω4, hω5, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, hωW0, Pi.zero_apply, mul_zero, add_zero] at hω1
      have hle_1 : P[U | ℱ (a + k)] ω ≤ 1 + Cstep := by
        have := mul_le_mul_of_nonneg_left hωW2
          (by positivity : 0 ≤ Real.exp (lam * (2 * θ)) * lam ^ 2)
        dsimp only [Cstep]; linarith
      exact hle_1.trans (by linarith [Real.add_one_le_exp Cstep])
    have hmul := TauCeti.MeasureTheory.integral_mul_le_of_condExp_le (ℱ.le (a + k))
      hZ_meas.aestronglyMeasurable (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (integrable_exp_truncMartSum hξ_adapt hθ K lam hlam a k) hU_int
      (hZU_eq ▸ integrable_exp_truncMartSum hξ_adapt hθ K lam hlam a (k + 1)) hce_U
    rw [hZU_eq] at hmul
    calc ∫ ω, Real.exp (lam * truncMartSum ℱ P ξ θ K a (k + 1) ω) ∂P
        ≤ Real.exp Cstep * ∫ ω, Real.exp (lam * truncMartSum ℱ P ξ θ K a k ω) ∂P := hmul
      _ ≤ Real.exp Cstep * Real.exp ((k : ℝ) * Cstep) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = Real.exp (((k + 1 : ℕ) : ℝ) * Cstep) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

end TruncatedMartingaleMGF

/-! ### Four-event decomposition and cubic tail bound -/

section TailInduction

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ m0}
  {ξ : ℕ → Ω → ℝ}

private lemma measureReal_gt_truncMartSum_le [IsProbabilityMeasure P] {b M : ℝ} (hb : 0 < b)
    (hM : 0 ≤ M) (hξ_adapt : Adapted ℱ (fun t ↦ ξ t))
    (hξ_int4 : ∀ t, Integrable (fun ω ↦ |ξ (t + 1) ω - ξ t ω| ^ 4) P)
    (hmom4 : ∀ t, P[fun ω' ↦ |ξ (t + 1) ω' - ξ t ω'| ^ 4 | ℱ t] ≤ᵐ[P] fun _ ↦ M)
    {x r : ℝ} {p : ℕ} (hx1 : 1 ≤ x) (hx_thr : 16 * 10 ^ 24 * M ^ 2 / b ^ 4 ≤ x)
    (hrp : 160 * r = (p : ℝ)) (K : ℝ) (a k : ℕ)
    (hk : (k : ℝ) ≤ x / (4 * b)) :
    P.real {ω | r * x < truncMartSum ℱ P ξ ((1 / 1000 : ℝ) * x / 2) K a k ω} ≤
      Real.exp 1 / x ^ p := by
  let c : ℝ := 1 / 1000
  let θ : ℝ := c * x / 2
  let lam : ℝ := 160 * Real.log x / x
  have hx_pos : 0 < x := by linarith
  have hθ_nonneg : 0 ≤ θ := by simp only [θ, c]; positivity
  have hlam_nonneg : 0 ≤ lam :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hx1)) hx_pos.le
  have h2θ : 2 * θ = c * x := by simp only [θ]; ring
  have hint_exp : ∫ ω, Real.exp (lam * truncMartSum ℱ P ξ θ K a k ω) ∂P ≤ Real.exp 1 := by
    refine (integral_exp_truncMartSum_le hξ_adapt hξ_int4 hmom4 hθ_nonneg K lam
      hlam_nonneg a k).trans (Real.exp_le_exp.mpr ?_)
    rw [h2θ]
    exact exp_lam_c_x_mul_lam_sq_le hb hM hx1 hx_thr hk
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    (integrable_exp_truncMartSum (P := P) hξ_adapt hθ_nonneg K lam hlam_nonneg a k)
    (Real.exp (lam * (r * x)))
  have hsub : {ω | r * x < truncMartSum ℱ P ξ θ K a k ω} ⊆
      {ω | Real.exp (lam * (r * x)) ≤ Real.exp (lam * truncMartSum ℱ P ξ θ K a k ω)} :=
    fun _ hω ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hω) hlam_nonneg)
  have hmul_le : Real.exp (lam * (r * x)) * P.real {ω | r * x < truncMartSum ℱ P ξ θ K a k ω} ≤
      Real.exp 1 :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      (hmarkov.trans hint_exp)
  have hlin : lam * (r * x) = (p : ℝ) * Real.log x := by
    simp only [lam]; field_simp [hx_pos.ne']; rw [← hrp]; ring
  calc P.real {ω | r * x < truncMartSum ℱ P ξ θ K a k ω}
      ≤ Real.exp 1 / Real.exp (lam * (r * x)) := (le_div_iff₀' (Real.exp_pos _)).mpr hmul_le
    _ = Real.exp 1 / x ^ p := by rw [hlin, Real.exp_nat_mul, Real.exp_log hx_pos]

private lemma truncMartSum_eq_sub_sum_condExp (ℱ : Filtration ℕ m0) (P : Measure Ω)
    (ξ : ℕ → Ω → ℝ) (θ K : ℝ) {a n : ℕ} (han : a ≤ n) {ω : Ω}
    (hK : ∀ s ∈ Finset.Ico a n, K < ξ s ω)
    (hθ : ∀ s ∈ Finset.Ico a n, |ξ (s + 1) ω - ξ s ω| ≤ θ) :
    truncMartSum ℱ P ξ θ K a (n - a) ω =
      ξ n ω - ξ a ω + ∑ s ∈ Finset.Ico a n, (-P[truncInc ξ θ s | ℱ s] ω) := by
  have hsum : truncMartSum ℱ P ξ θ K a (n - a) ω =
      ∑ s ∈ Finset.Ico a n, ((ξ (s + 1) ω - ξ s ω) - P[truncInc ξ θ s | ℱ s] ω) := by
    rw [truncMartSum, ← Finset.sum_Ico_eq_sum_range (fun s ↦ truncMartDiff ℱ P ξ θ K a s ω) a n]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs' := Finset.mem_Ico.mp hs
    have hsub_all : ∀ u ∈ Finset.Icc a s, K < ξ u ω := fun u hu ↦
      hK u (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hu).1, (Finset.mem_Icc.mp hu).2.trans_lt hs'.2⟩)
    have h1 : truncMartDiff ℱ P ξ θ K a s ω =
        truncInc ξ θ s ω - P[truncInc ξ θ s | ℱ s] ω :=
      ite_eq_left_of_eq_true _ _ (eq_true hsub_all)
    have h2 : truncInc ξ θ s ω = ξ (s + 1) ω - ξ s ω :=
      ite_eq_left_of_eq_true _ _ (eq_true (hθ s hs))
    rw [h1, h2]
  have htele : ∑ s ∈ Finset.Ico a n, (ξ (s + 1) ω - ξ s ω) = ξ n ω - ξ a ω :=
    Finset.sum_Ico_sub (fun s ↦ ξ s ω) han
  calc truncMartSum ℱ P ξ θ K a (n - a) ω
      = ∑ s ∈ Finset.Ico a n, ((ξ (s + 1) ω - ξ s ω) + (-P[truncInc ξ θ s | ℱ s] ω)) := by
        simpa only [sub_eq_add_neg] using hsum
    _ = ∑ s ∈ Finset.Ico a n, (ξ (s + 1) ω - ξ s ω) +
          ∑ s ∈ Finset.Ico a n, (-P[truncInc ξ θ s | ℱ s] ω) := Finset.sum_add_distrib
    _ = ξ n ω - ξ a ω + ∑ s ∈ Finset.Ico a n, (-P[truncInc ξ θ s | ℱ s] ω) := by rw [htele]

private lemma measureReal_Ebig_le [IsProbabilityMeasure P] {b M x : ℝ} (hb : 0 < b)
    (hM : 0 ≤ M) (hx_pos : 0 < x)
    (hξ_int4 : ∀ t, Integrable (fun ω ↦ |ξ (t + 1) ω - ξ t ω| ^ 4) P)
    (hmom4 : ∀ t, P[fun ω' ↦ |ξ (t + 1) ω' - ξ t ω'| ^ 4 | ℱ t] ≤ᵐ[P] fun _ ↦ M)
    (m n : ℕ) (hnm : ((n - m : ℕ) : ℝ) ≤ x / (4 * b)) :
    let c : ℝ := 1 / 1000
    let θ : ℝ := c * x / 2
    P.real (⋃ s ∈ Finset.Ico m n, {ω | θ < |ξ (s + 1) ω - ξ s ω|}) ≤
      (4 * 10 ^ 12 * M / b) / x ^ 3 := by
  intro c θ
  have hθ_pos : 0 < θ := by simp only [θ, c]; positivity
  have hterm : ∀ s ∈ Finset.Ico m n,
      P.real {ω | θ < |ξ (s + 1) ω - ξ s ω|} ≤ 16 * M / (c * x) ^ 4 := fun s _ ↦ by
    have hce_int : ∫ ω, |ξ (s + 1) ω - ξ s ω| ^ 4 ∂P ≤ M := by
      calc ∫ ω, |ξ (s + 1) ω - ξ s ω| ^ 4 ∂P
          = ∫ ω, P[fun ω' ↦ |ξ (s + 1) ω' - ξ s ω'| ^ 4 | ℱ s] ω ∂P :=
            (integral_condExp (ℱ.le s)).symm
        _ ≤ ∫ _ : Ω, M ∂P := integral_mono_ae integrable_condExp (integrable_const M) (hmom4 s)
        _ = M := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω ↦ pow_nonneg (abs_nonneg _) 4) (hξ_int4 s) (θ ^ 4)
    have hsub : {ω | θ < |ξ (s + 1) ω - ξ s ω|} ⊆ {ω | θ ^ 4 ≤ |ξ (s + 1) ω - ξ s ω| ^ 4} :=
      fun _ hω ↦ pow_le_pow_left₀ hθ_pos.le (le_of_lt hω) 4
    have hmul : θ ^ 4 * P.real {ω | θ < |ξ (s + 1) ω - ξ s ω|} ≤ M :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (pow_nonneg hθ_pos.le 4)).trans
        (hmarkov.trans hce_int)
    calc P.real {ω | θ < |ξ (s + 1) ω - ξ s ω|}
        ≤ M / θ ^ 4 := (le_div_iff₀' (pow_pos hθ_pos 4)).mpr hmul
      _ = 16 * M / (c * x) ^ 4 := by simp only [θ]; ring
  calc P.real (⋃ s ∈ Finset.Ico m n, {ω | θ < |ξ (s + 1) ω - ξ s ω|})
      ≤ ∑ s ∈ Finset.Ico m n, P.real {ω | θ < |ξ (s + 1) ω - ξ s ω|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _s ∈ Finset.Ico m n, (16 * M / (c * x) ^ 4) := Finset.sum_le_sum hterm
    _ = ((n - m : ℕ) : ℝ) * (16 * M / (c * x) ^ 4) := by
        simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ (x / (4 * b)) * (16 * M / (c * x) ^ 4) :=
        mul_le_mul_of_nonneg_right hnm (by positivity)
    _ = (4 * 10 ^ 12 * M / b) / x ^ 3 := by
        simp only [c]; field_simp [hb.ne', hx_pos.ne']; ring

/-- **Pemantle–Rosenthal uniform cubic tail bound**: above `pemantleRosenthalThreshold b J M`,
every coordinate `ξ n` satisfies `P.real {ω | x < ξ n ω} ≤ pemantleRosenthalTailConst b M / x ^ 3`
uniformly in `n`. -/
theorem measureReal_gt_le_pemantleRosenthalTailConst_div_cube
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {ξ : ℕ → Ω → ℝ} {b J M : ℝ}
    (hb : 0 < b) (hJ : 0 ≤ J) (hM : 0 ≤ M)
    (hξ_adapt : Adapted ℱ (fun t ↦ ξ t))
    (hξ₀ : ∀ ω, ξ 0 ω ≤ J)
    (hξ_int4 : ∀ t, Integrable (fun ω ↦ |ξ (t + 1) ω - ξ t ω| ^ 4) P)
    (hdrift : ∀ t, ∀ᵐ ω ∂P, J < ξ t ω → P[fun ω' ↦ ξ (t + 1) ω' - ξ t ω' | ℱ t] ω ≤ -b)
    (hmom4 : ∀ t, P[fun ω' ↦ |ξ (t + 1) ω' - ξ t ω'| ^ 4 | ℱ t] ≤ᵐ[P] fun _ ↦ M) :
    ∀ n : ℕ, ∀ x : ℝ, pemantleRosenthalThreshold b J M ≤ x →
      P.real {ω | x < ξ n ω} ≤ pemantleRosenthalTailConst b M / x ^ 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx
    set C : ℝ := pemantleRosenthalTailConst b M
    have hC_pos : 0 < C := pemantleRosenthalTailConst_pos hb hM
    obtain ⟨hx1, hx2J, hx16b, hxM3, hxM4⟩ := threshold_props hb hJ hM hx
    have hx_pos : 0 < x := by linarith
    cases n with
    | zero =>
      have hempty : {ω | x < ξ 0 ω} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact (hξ₀ ω).trans (by linarith)
      rw [hempty, measureReal_empty]; positivity
    | succ n0 =>
      let n : ℕ := n0 + 1
      let K : ℝ := x / 2
      let θ : ℝ := (1 / 1000 : ℝ) * x / 2
      let T : ℕ := ⌊x / (4 * b)⌋₊
      let m : ℕ := n - T
      have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
      have hθ3 : 2 * M / b ≤ θ ^ 3 := by
        rw [show θ ^ 3 = x ^ 3 / (8 * 10 ^ 9) by dsimp only [θ]; ring, le_div_iff₀ (by norm_num)]
        linarith [show 2 * M / b * (8 * 10 ^ 9) = 16 * 10 ^ 9 * M / b by ring]
      have hT_le : (T : ℝ) ≤ x / (4 * b) := Nat.floor_le (by positivity)
      have hT_gt : x / (4 * b) - 1 < (T : ℝ) := Nat.sub_one_lt_floor _
      have hT_pos : 1 ≤ T := by
        have h4 : (4 : ℝ) ≤ x / (4 * b) := by rw [le_div_iff₀ (by positivity)]; linarith
        have h1 : (0 : ℝ) < (T : ℝ) := by linarith
        exact Nat.one_le_iff_ne_zero.mpr (by intro hT0; simp [hT0] at h1)
      have hnm_le : ((n - m : ℕ) : ℝ) ≤ x / (4 * b) :=
        (Nat.cast_le.mpr (by omega : n - m ≤ T)).trans hT_le
      let Ebig : Set Ω := ⋃ s ∈ Finset.Ico m n, {ω | θ < |ξ (s + 1) ω - ξ s ω|}
      let A1 : Set Ω := {ω | (∀ s ∈ Finset.Icc m n, K < ξ s ω) ∧ (17 / 16 : ℝ) * x < ξ m ω}
      let A2 : Set Ω :=
        {ω | (∀ s ∈ Finset.Icc m n, K < ξ s ω) ∧ ξ m ω ≤ (17 / 16 : ℝ) * x ∧ x < ξ n ω} ∩
          Ebigᶜ
      let B : ℕ → Set Ω := fun t ↦
        {ω | ξ t ω ≤ K ∧ (∀ s ∈ Finset.Ioc t n, K < ξ s ω) ∧ x < ξ n ω} ∩ Ebigᶜ
      have hcover : {ω | x < ξ n ω} ⊆ Ebig ∪ A1 ∪ A2 ∪ ⋃ t ∈ Finset.Ico m n, B t := by
        intro ω hxn
        rw [Set.mem_ofPred_eq] at hxn
        by_cases hE : ω ∈ Ebig
        · exact Or.inl (Or.inl (Or.inl hE))
        · by_cases hall : ∀ s ∈ Finset.Icc m n, K < ξ s ω
          · by_cases hm17 : (17 / 16 : ℝ) * x < ξ m ω
            · exact Or.inl (Or.inl (Or.inr ⟨hall, hm17⟩))
            · exact Or.inl (Or.inr ⟨⟨hall, not_lt.mp hm17, hxn⟩, hE⟩)
          · push Not at hall
            have hne : ((Finset.Ico m n).filter (fun s ↦ ξ s ω ≤ K)).Nonempty := by
              obtain ⟨s, hs, hle⟩ := hall
              rw [Finset.mem_Icc] at hs
              have hsn : s ≠ n := by
                rintro rfl
                have : K < x := by dsimp only [K]; linarith
                linarith
              exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hs.1, lt_of_le_of_ne hs.2 hsn⟩,
                hle⟩⟩
            let t : ℕ := ((Finset.Ico m n).filter (fun s ↦ ξ s ω ≤ K)).max' hne
            have ht_mem := Finset.max'_mem _ hne
            have ht_Ico : t ∈ Finset.Ico m n := (Finset.mem_filter.mp ht_mem).1
            have ht_after : ∀ s ∈ Finset.Ioc t n, K < ξ s ω := fun s hs ↦ by
              rw [Finset.mem_Ioc] at hs
              rcases eq_or_lt_of_le hs.2 with rfl | hsn
              · exact lt_trans (by dsimp only [K]; linarith) hxn
              · by_contra! hle
                exact absurd (Finset.le_max' _ s (Finset.mem_filter.mpr
                  ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp ht_Ico).1.trans hs.1.le, hsn⟩, hle⟩))
                  (not_le.mpr hs.1)
            exact Or.inr (Set.mem_iUnion₂.mpr
              ⟨t, ht_Ico, ⟨⟨(Finset.mem_filter.mp ht_mem).2, ht_after, hxn⟩, hE⟩⟩)
      have hce_neg : ∀ᵐ ω ∂P, ∀ s : ℕ, K < ξ s ω → P[truncInc ξ θ s | ℱ s] ω ≤ -b / 2 :=
        ae_all_iff.mpr fun s ↦ condExp_truncInc_le_neg_half hb (by dsimp only [K]; linarith)
          hθ_pos hθ3 hξ_adapt hξ_int4 hdrift hmom4 s
      have hEbig_le : P.real Ebig ≤ (4 * 10 ^ 12 * M / b) / x ^ 3 :=
        measureReal_Ebig_le hb hM hx_pos hξ_int4 hmom4 m n hnm_le
      have hA1_le : P.real A1 ≤ (4096 / 4913 : ℝ) * C / x ^ 3 := by
        by_cases hTn : T < n
        · have hsub1 : A1 ⊆ {ω | (17 / 16 : ℝ) * x < ξ m ω} := fun _ hω ↦ hω.2
          refine ((measureReal_mono hsub1).trans
            (ih m (by dsimp only [m]; omega) ((17 / 16 : ℝ) * x)
              (hx.trans (by linarith)))).trans_eq ?_
          rw [mul_pow, show ((17 / 16 : ℝ) ^ 3) = 4913 / 4096 by norm_num]; ring
        · have hm0 : m = 0 := by dsimp only [m]; omega
          have hempty : A1 = ∅ := by
            ext ω; simp only [A1, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            intro hall _
            have h0lt := hall 0 (Finset.mem_Icc.mpr ⟨by omega, Nat.zero_le n⟩)
            dsimp only [K] at h0lt
            linarith [hξ₀ ω]
          rw [hempty, measureReal_empty]; positivity
      have hA2_le : P.real A2 ≤ 3 / x ^ 3 := by
        by_cases hTn : T < n
        · have hnm_eq : n - m = T := by dsimp only [m]; omega
          have hA2_ae : A2 ≤ᵐ[P] {ω | (1 / 32 : ℝ) * x < truncMartSum ℱ P ξ θ K m T ω} := by
            filter_upwards [hce_neg] with ω hω ⟨⟨hall, hm_le, hxn⟩, hnotE⟩
            have hsum_eq := truncMartSum_eq_sub_sum_condExp ℱ P ξ θ K (by omega : m ≤ n)
              (fun s hs ↦ hall s (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hs).1,
                (Finset.mem_Ico.mp hs).2.le⟩))
              (fun s hs ↦ by
                by_contra! hbig
                exact hnotE (Set.mem_iUnion₂.mpr ⟨s, hs, hbig⟩))
            have hce_sum :
                (T : ℝ) * (b / 2) ≤ ∑ s ∈ Finset.Ico m n, (-P[truncInc ξ θ s | ℱ s] ω) := by
              calc (T : ℝ) * (b / 2)
                  = ∑ _s ∈ Finset.Ico m n, (b / 2) := by
                    simp [Finset.sum_const, Nat.card_Ico, hnm_eq, nsmul_eq_mul]
                _ ≤ ∑ s ∈ Finset.Ico m n, (-P[truncInc ξ θ s | ℱ s] ω) :=
                    Finset.sum_le_sum fun s hs ↦ by
                      have hKs : K < ξ s ω := hall s (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hs).1,
                        (Finset.mem_Ico.mp hs).2.le⟩)
                      linarith [hω s hKs]
            have hTb : x / 8 - b / 2 < (T : ℝ) * (b / 2) := by
              have hmul := mul_lt_mul_of_pos_right hT_gt (by positivity : 0 < b / 2)
              have hleft : (x / (4 * b) - 1) * (b / 2) = x / 8 - b / 2 := by
                field_simp [hb.ne']; ring
              linarith
            rw [← hnm_eq, hsum_eq]
            linarith
          have hprob := (ENNReal.toReal_mono (measure_ne_top P _)
            (measure_mono_ae hA2_ae)).trans
            (measureReal_gt_truncMartSum_le hb hM hξ_adapt hξ_int4 hmom4 hx1 hxM4
              (by norm_num : (160 : ℝ) * (1 / 32) = (5 : ℕ)) K m T hT_le)
          have hx3_le_x5 : x ^ 3 ≤ x ^ 5 := pow_le_pow_right₀ hx1 (by norm_num)
          calc P.real A2 ≤ Real.exp 1 / x ^ 5 := hprob
            _ ≤ 3 / x ^ 5 := div_le_div_of_nonneg_right Real.exp_one_lt_three.le (by positivity)
            _ ≤ 3 / x ^ 3 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hx3_le_x5
        · have hm0 : m = 0 := by dsimp only [m]; omega
          have hempty : A2 = ∅ := by
            ext ω; simp only [A2, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false, not_and]
            intro h1 _
            have h0lt := h1.1 0 (Finset.mem_Icc.mpr ⟨by omega, Nat.zero_le n⟩)
            dsimp only [K] at h0lt
            linarith [hξ₀ ω]
          rw [hempty, measureReal_empty]; positivity
      have hB_term : ∀ t ∈ Finset.Ico m n, P.real (B t) ≤ Real.exp 1 / x ^ 40 := fun t ht ↦ by
        rw [Finset.mem_Ico] at ht
        have hB_ae : B t ≤ᵐ[P]
            {ω | (1 / 4 : ℝ) * x < truncMartSum ℱ P ξ θ K (t + 1) (n - (t + 1)) ω} := by
          filter_upwards [hce_neg] with ω hω ⟨⟨ht_le, hafter, hxn⟩, hnotE⟩
          have hsum_eq := truncMartSum_eq_sub_sum_condExp ℱ P ξ θ K ht.2
            (fun s hs ↦ by
              have hs' := Finset.mem_Ico.mp hs
              exact hafter s (Finset.mem_Ioc.mpr ⟨by omega, hs'.2.le⟩))
            (fun s hs ↦ by
              have hs' := Finset.mem_Ico.mp hs
              by_contra! hbig
              exact hnotE (Set.mem_iUnion₂.mpr
                ⟨s, Finset.mem_Ico.mpr ⟨by omega, hs'.2⟩, hbig⟩))
          have hnot_big_t : |ξ (t + 1) ω - ξ t ω| ≤ θ := by
            by_contra! hbig; exact hnotE (Set.mem_iUnion₂.mpr ⟨t, Finset.mem_Ico.mpr ht, hbig⟩)
          have hce_nonneg : 0 ≤ ∑ s ∈ Finset.Ico (t + 1) n, (-P[truncInc ξ θ s | ℱ s] ω) :=
            Finset.sum_nonneg fun s hs ↦ by
              have hs' := Finset.mem_Ico.mp hs
              linarith [hω s (hafter s (Finset.mem_Ioc.mpr ⟨by omega, hs'.2.le⟩))]
          rw [hsum_eq]
          dsimp only [K, θ] at ht_le hnot_big_t ⊢
          linarith [(abs_le.mp hnot_big_t).2]
        have hnk_le : ((n - (t + 1) : ℕ) : ℝ) ≤ x / (4 * b) :=
          (Nat.cast_le.mpr (Nat.sub_le_sub_left (by omega) n)).trans hnm_le
        exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hB_ae)).trans
          (measureReal_gt_truncMartSum_le hb hM hξ_adapt hξ_int4 hmom4 hx1 hxM4
            (by norm_num : (160 : ℝ) * (1 / 4) = (40 : ℕ))
            K (t + 1) (n - (t + 1)) hnk_le)
      have hB_le : P.real (⋃ t ∈ Finset.Ico m n, B t) ≤ (1 / b) / x ^ 3 := by
        calc P.real (⋃ t ∈ Finset.Ico m n, B t)
            ≤ ∑ t ∈ Finset.Ico m n, P.real (B t) := measureReal_biUnion_finset_le _ _
          _ ≤ ∑ _t ∈ Finset.Ico m n, (Real.exp 1 / x ^ 40) := Finset.sum_le_sum hB_term
          _ = ((n - m : ℕ) : ℝ) * (Real.exp 1 / x ^ 40) := by
              simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ (x / (4 * b)) * (Real.exp 1 / x ^ 40) :=
              mul_le_mul_of_nonneg_right hnm_le (by positivity)
          _ = (Real.exp 1 / (4 * b)) / x ^ 39 := by field_simp [hb.ne', hx_pos.ne']
          _ ≤ (1 / b) / x ^ 39 := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              rw [div_le_div_iff₀ (by positivity) hb]
              nlinarith [Real.exp_one_lt_three]
          _ ≤ (1 / b) / x ^ 3 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (pow_le_pow_right₀ hx1 (by norm_num))
      have hunion : P.real {ω | x < ξ n ω} ≤
          P.real Ebig + P.real A1 + P.real A2 + P.real (⋃ t ∈ Finset.Ico m n, B t) := by
        refine (measureReal_mono hcover).trans ?_
        have h1 := measureReal_union_le (μ := P) (Ebig ∪ A1 ∪ A2) (⋃ t ∈ Finset.Ico m n, B t)
        have h2 := measureReal_union_le (μ := P) (Ebig ∪ A1) A2
        have h3 := measureReal_union_le (μ := P) Ebig A1
        linarith
      have hsum_le :
          (4 * 10 ^ 12 * M / b) / x ^ 3 + (4096 / 4913 : ℝ) * C / x ^ 3 +
              3 / x ^ 3 + (1 / b) / x ^ 3 ≤ C / x ^ 3 := by
        have hC_eq : C = 7 * (4 * 10 ^ 12 * M / b + 1 / b + 3) :=
          pemantleRosenthalTailConst_def b M
        have hslack : 4 * 10 ^ 12 * M / b + 1 / b + 3 ≤ (817 / 4913 : ℝ) * C := by
          set S : ℝ := 4 * 10 ^ 12 * M / b + 1 / b + 3
          have hS : 0 ≤ S := by positivity
          rw [hC_eq]
          nlinarith
        have hnum : 4 * 10 ^ 12 * M / b + (4096 / 4913 : ℝ) * C + 3 + 1 / b ≤ C := by linarith
        simpa only [add_div] using div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ x ^ 3)
      linarith

end TailInduction

/-! ### Main uniform L² boundedness theorems -/

section MainTheorems

private lemma natural_le_of_adapted {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {ξ : ℕ → Ω → ℝ}
    (hξ_adapt : Adapted ℱ (fun t ↦ ξ t))
    (hξ_sm : ∀ t, StronglyMeasurable (ξ t)) :
    Filtration.natural ξ hξ_sm ≤ ℱ := fun _ ↦
  iSup₂_le fun _ hj ↦ (hξ_adapt.measurable_le hj).comap_le

/-- **Pemantle–Rosenthal uniform `L²` boundedness theorem (`p = 4, r = 2`)**: if `(ξ t)` is a
nonnegative adapted process on a probability space starting below `J`, experiencing conditional
negative drift `-b` (`b > 0`) above `J`, and having conditional fourth-moment increments uniformly
bounded by `M`, then `ξ t ^ 2` is integrable for every `t` and `∫ ω, ξ t ω ^ 2 ∂P` is uniformly
bounded by `pemantleRosenthalBound b J M`. -/
theorem integral_sq_le_pemantleRosenthalBound
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {ξ : ℕ → Ω → ℝ} {b J M : ℝ}
    (hb : 0 < b) (hJ : 0 ≤ J) (hM : 0 ≤ M)
    (hξ_nonneg : ∀ t ω, 0 ≤ ξ t ω)
    (hξ_adapt : Adapted ℱ (fun t ↦ ξ t))
    (hξ₀ : ∀ ω, ξ 0 ω ≤ J)
    (hξ_int4 : ∀ t, Integrable (fun ω ↦ |ξ (t + 1) ω - ξ t ω| ^ 4) P)
    (hdrift : ∀ t, ∀ᵐ ω ∂P, J < ξ t ω →
      P[fun ω' ↦ ξ (t + 1) ω' - ξ t ω' | ℱ t] ω ≤ -b)
    (hmom4 : ∀ t, P[fun ω' ↦ |ξ (t + 1) ω' - ξ t ω'| ^ 4 | ℱ t] ≤ᵐ[P] fun _ ↦ M) :
    (∀ t, Integrable (fun ω ↦ ξ t ω ^ 2) P) ∧
      ∀ t, ∫ ω, ξ t ω ^ 2 ∂P ≤ pemantleRosenthalBound b J M := by
  have hint2 := integrable_sq_of_adapt (P := P) hξ_nonneg hξ_adapt hξ₀ hξ_int4
  refine ⟨hint2, fun t ↦ ?_⟩
  let x₀ : ℝ := pemantleRosenthalThreshold b J M
  let C : ℝ := pemantleRosenthalTailConst b M
  have hx₀_pos : 0 < x₀ := pemantleRosenthalThreshold_pos hb hJ hM
  have hC_pos : 0 < C := pemantleRosenthalTailConst_pos hb hM
  have htail := measureReal_gt_le_pemantleRosenthalTailConst_div_cube hb hJ hM hξ_adapt hξ₀
    hξ_int4 hdrift hmom4 t
  have hlc := lintegral_rpow_eq_lintegral_meas_lt_mul P (f := ξ t)
    (ae_of_all _ fun ω ↦ hξ_nonneg t ω) (hξ_adapt.measurable (i := t)).aemeasurable
    (p := 2) two_pos
  have hIoc_le : ∫⁻ s in Set.Ioc 0 x₀, P {ω | s < ξ t ω} * ENNReal.ofReal (s ^ ((2 : ℝ) - 1)) ≤
      ENNReal.ofReal (x₀ ^ 2 / 2) := by
    have hpt : ∀ s ∈ Set.Ioc (0 : ℝ) x₀,
        P {ω | s < ξ t ω} * ENNReal.ofReal (s ^ ((2 : ℝ) - 1)) ≤ ENNReal.ofReal s := fun s _ ↦ by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (prob_le_one : P _ ≤ 1) (by positivity)
    have hid : ∫⁻ s in Set.Ioc 0 x₀, ENNReal.ofReal s = ENNReal.ofReal (x₀ ^ 2 / 2) := by
      have hint_id : IntegrableOn (fun s : ℝ ↦ s) (Set.Ioc 0 x₀) volume :=
        continuous_id.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_id
        (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hs ↦ hs.1.le)]
      congr 1
      rw [← intervalIntegral.integral_of_le hx₀_pos.le, integral_id]; ring
    exact (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc hpt)).trans_eq hid
  have hIoi_le : ∫⁻ s in Set.Ioi x₀, P {ω | s < ξ t ω} * ENNReal.ofReal (s ^ ((2 : ℝ) - 1)) ≤
      ENNReal.ofReal (C / x₀) := by
    have hpt : ∀ s ∈ Set.Ioi x₀,
        P {ω | s < ξ t ω} * ENNReal.ofReal (s ^ ((2 : ℝ) - 1)) ≤
          ENNReal.ofReal (C * s ^ (-2 : ℝ)) := fun s hs ↦ by
      have hs_pos : 0 < s := hx₀_pos.trans hs
      have hP_le : P {ω | s < ξ t ω} ≤ ENNReal.ofReal (C / s ^ 3) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
        exact ENNReal.ofReal_le_ofReal (htail s (le_of_lt hs))
      refine (mul_le_mul_of_nonneg_right hP_le (by positivity)).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs_pos.le, Real.rpow_natCast]
      field_simp [hs_pos.ne']
    have heq : ∫⁻ s in Set.Ioi x₀, ENNReal.ofReal (C * s ^ (-2 : ℝ)) = ENNReal.ofReal (C / x₀) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_Ioi_rpow_of_lt (by norm_num) hx₀_pos).const_mul C)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hs ↦
          mul_nonneg hC_pos.le (Real.rpow_nonneg (hx₀_pos.trans hs).le _)),
        integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hx₀_pos]
      congr 1; rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; ring
    exact (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi hpt)).trans_eq heq
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (ξ t ω ^ 2) ∂P ≤
      ENNReal.ofReal (pemantleRosenthalBound b J M) := by
    have hpow2 : (fun ω ↦ ENNReal.ofReal (ξ t ω ^ (2 : ℝ))) =
        fun ω ↦ ENNReal.ofReal (ξ t ω ^ 2) := by ext ω; rw [Real.rpow_two]
    rw [← hpow2, hlc, ← Ioc_union_Ioi_eq_Ioi hx₀_pos.le,
      lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl), mul_add]
    refine (add_le_add (mul_le_mul_of_nonneg_left hIoc_le (by positivity))
      (mul_le_mul_of_nonneg_left hIoi_le (by positivity))).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity), pemantleRosenthalBound_def]
    congr 1; ring
  have hofReal : ENNReal.ofReal (∫ ω, ξ t ω ^ 2 ∂P) ≤
      ENNReal.ofReal (pemantleRosenthalBound b J M) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hint2 t) (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (pemantleRosenthalBound_pos hb hJ hM).le).mp hofReal

/-- **Mixed-filtration Pemantle–Rosenthal uniform `L²` boundedness**: same conclusion as
`integral_sq_le_pemantleRosenthalBound`, except the conditional fourth-moment bound `hmom4` is
only assumed with respect to the natural filtration `Filtration.natural` of `ξ`, while the drift
condition `hdrift` is given on `ℱ`. -/
theorem integral_sq_le_pemantleRosenthalBound_of_natural
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {ξ : ℕ → Ω → ℝ} {b J M : ℝ}
    (hb : 0 < b) (hJ : 0 ≤ J) (hM : 0 ≤ M)
    (hξ_nonneg : ∀ t ω, 0 ≤ ξ t ω)
    (hξ_adapt : Adapted ℱ (fun t ↦ ξ t))
    (hξ₀ : ∀ ω, ξ 0 ω ≤ J)
    (hξ_int4 : ∀ t, Integrable (fun ω ↦ |ξ (t + 1) ω - ξ t ω| ^ 4) P)
    (hdrift : ∀ t, ∀ᵐ ω ∂P, J < ξ t ω →
      P[fun ω' ↦ ξ (t + 1) ω' - ξ t ω' | ℱ t] ω ≤ -b)
    (hmom4 : ∀ t,
      P[fun ω' ↦ |ξ (t + 1) ω' - ξ t ω'| ^ 4 |
        Filtration.natural ξ (fun _ ↦ hξ_adapt.stronglyAdapted.stronglyMeasurable) t] ≤ᵐ[P]
        fun _ ↦ M) :
    (∀ t, Integrable (fun ω ↦ ξ t ω ^ 2) P) ∧
      ∀ t, ∫ ω, ξ t ω ^ 2 ∂P ≤ pemantleRosenthalBound b J M := by
  let 𝒢 : Filtration ℕ m0 :=
    Filtration.natural ξ (fun _ ↦ hξ_adapt.stronglyAdapted.stronglyMeasurable)
  have h𝒢_adapt : Adapted 𝒢 (fun t ↦ ξ t) :=
    (Filtration.stronglyAdapted_natural
      (fun _ ↦ hξ_adapt.stronglyAdapted.stronglyMeasurable)).adapted
  have h𝒢_le : 𝒢 ≤ ℱ :=
    natural_le_of_adapted hξ_adapt (fun _ ↦ hξ_adapt.stronglyAdapted.stronglyMeasurable)
  have hdrift_nat : ∀ t, ∀ᵐ ω ∂P, J < ξ t ω →
      P[fun ω' ↦ ξ (t + 1) ω' - ξ t ω' | 𝒢 t] ω ≤ -b := fun t ↦ by
    let A : Set Ω := {ω | J < ξ t ω}
    have hA : MeasurableSet[𝒢 t] A := measurableSet_lt measurable_const (h𝒢_adapt t)
    have hpt : A.indicator (P[fun ω' ↦ ξ (t + 1) ω' - ξ t ω' | ℱ t]) ≤ᵐ[P]
        A.indicator (fun _ ↦ -b) := by
      filter_upwards [hdrift t] with ω hω
      by_cases hωA : ω ∈ A
      · simpa only [Set.indicator_of_mem hωA] using hω hωA
      · simp only [Set.indicator_of_notMem hωA, le_refl]
    have hconst : P[fun _ : Ω ↦ -b | 𝒢 t] = fun _ ↦ -b := condExp_const (𝒢.le t) (-b)
    filter_upwards [condExp_mono (m := 𝒢 t) (integrable_condExp.indicator (𝒢.le t A hA))
          ((integrable_const (-b)).indicator (𝒢.le t A hA)) hpt,
        condExp_indicator (m := 𝒢 t) (integrable_condExp (μ := P) (m := ℱ t)
          (f := fun ω' ↦ ξ (t + 1) ω' - ξ t ω')) hA,
        condExp_indicator (m := 𝒢 t) (integrable_const (μ := P) (-b)) hA,
        condExp_condExp_of_le (μ := P) (h𝒢_le t) (ℱ.le t)
          (f := fun ω' ↦ ξ (t + 1) ω' - ξ t ω')] with ω hωm hω1 hω2 hωt hωA
    have hlhs : P[A.indicator P[fun ω' ↦ ξ (t + 1) ω' - ξ t ω' | ℱ t] | 𝒢 t] ω =
        P[fun ω' ↦ ξ (t + 1) ω' - ξ t ω' | 𝒢 t] ω := by
      rw [hω1, Set.indicator_of_mem hωA]; exact hωt
    have hrhs : P[A.indicator (fun _ ↦ -b) | 𝒢 t] ω = -b := by
      rw [hω2, Set.indicator_of_mem hωA, hconst]
    linarith
  exact integral_sq_le_pemantleRosenthalBound hb hJ hM hξ_nonneg h𝒢_adapt hξ₀ hξ_int4
    hdrift_nat hmom4

end MainTheorems

/-! ### Concrete deterministic and stochastic witnesses -/

section Witnesses

/-- Deterministic shrinking witness on `Measure.dirac ()`: exhibits a nonnegative process with
initial value `1`, upward step to `2 > J = 1`, negative drift `-1 ≤ -1 / 2` above `J`, and
geometric decay `(1 / 2) ^ (t - 2)` thereafter, witnessing `integral_sq_le_pemantleRosenthalBound`
with positive `L²` norm `∫ ξ 1 ^ 2 = 4`. -/
theorem exists_dirac_pemantleRosenthal_witness :
    let P : Measure Unit := Measure.dirac ()
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) := ⊥
    let ξ : ℕ → Unit → ℝ := fun t _ ↦
      match t with
      | 0 => 1
      | 1 => 2
      | k + 2 => (1 / 2 : ℝ) ^ k
    IsProbabilityMeasure P ∧ Adapted ℱ ξ ∧
      (∀ t ω, 0 ≤ ξ t ω) ∧ (∀ ω, ξ 0 ω ≤ 1) ∧
      (∀ t, Integrable (fun ω ↦ |ξ (t + 1) ω - ξ t ω| ^ 4) P) ∧
      (∀ t, ∀ᵐ ω ∂P, 1 < ξ t ω → P[fun ω' ↦ ξ (t + 1) ω' - ξ t ω' | ℱ t] ω ≤ -(1 / 2)) ∧
      (∀ t, P[fun ω' ↦ |ξ (t + 1) ω' - ξ t ω'| ^ 4 | ℱ t] ≤ᵐ[P] fun _ ↦ (1 : ℝ)) ∧
      ∫ ω, ξ 1 ω ^ 2 ∂P = 4 ∧
      (∀ t, Integrable (fun ω ↦ ξ t ω ^ 2) P) ∧
      ∀ t, ∫ ω, ξ t ω ^ 2 ∂P ≤ pemantleRosenthalBound (1 / 2) 1 1 := by
  let P : Measure Unit := Measure.dirac ()
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) := ⊥
  let ξ : ℕ → Unit → ℝ := fun t _ ↦
    match t with
    | 0 => 1
    | 1 => 2
    | k + 2 => (1 / 2 : ℝ) ^ k
  have hnonneg : ∀ t ω, 0 ≤ ξ t ω := fun t _ ↦ by
    rcases t with _ | _ | k <;> dsimp only [ξ] <;> positivity
  have hadapt : Adapted ℱ ξ := fun _ ↦ measurable_const
  have h0 : ∀ ω, ξ 0 ω ≤ 1 := fun _ ↦ by simp [ξ]
  have hint4 : ∀ t, Integrable (fun ω ↦ |ξ (t + 1) ω - ξ t ω| ^ 4) P := fun _ ↦
    integrable_dirac (by norm_num)
  have hdrift : ∀ t, ∀ᵐ ω ∂P, 1 < ξ t ω →
      P[fun ω' ↦ ξ (t + 1) ω' - ξ t ω' | ℱ t] ω ≤ -(1 / 2 : ℝ) := fun t ↦ by
    have hbot : ℱ t = ⊥ := rfl
    rw [hbot, condExp_bot' (fun ω' ↦ ξ (t + 1) ω' - ξ t ω'), probReal_univ, inv_one, one_smul]
    refine ae_of_all _ fun _ hlt ↦ ?_
    rcases t with _ | _ | k
    · simp only [ξ, lt_self_iff_false] at hlt
    · simp only [ξ, pow_zero]; norm_num
    · have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      simp only [ξ] at hlt; linarith
  have hmom4 : ∀ t, P[fun ω' ↦ |ξ (t + 1) ω' - ξ t ω'| ^ 4 | ℱ t] ≤ᵐ[P] fun _ ↦ (1 : ℝ) :=
    fun t ↦ by
      have hbot : ℱ t = ⊥ := rfl
      rw [hbot, condExp_bot' (fun ω' ↦ |ξ (t + 1) ω' - ξ t ω'| ^ 4), probReal_univ, inv_one,
        one_smul, integral_dirac]
      refine ae_of_all _ fun _ ↦ ?_
      rcases t with _ | _ | k
      · simp [ξ]; norm_num
      · simp [ξ]; norm_num
      · have hdiff : |(1 / 2 : ℝ) ^ (k + 1) - (1 / 2 : ℝ) ^ k| = (1 / 2 : ℝ) ^ (k + 1) := by
          rw [pow_succ, abs_of_nonpos (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k])]
          ring
        simp only [ξ, hdiff]
        exact pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hmain := integral_sq_le_pemantleRosenthalBound (P := P) (ℱ := ℱ) (ξ := ξ)
    (b := 1 / 2) (J := 1) (M := 1) (by norm_num) zero_le_one zero_le_one
    hnonneg hadapt h0 hint4 hdrift hmom4
  have hint_one : ∫ ω, ξ 1 ω ^ 2 ∂P = 4 := by rw [integral_dirac]; simp only [ξ]; norm_num
  exact ⟨inferInstance, hadapt, hnonneg, h0, hint4, hdrift, hmom4, hint_one, hmain.1, hmain.2⟩

/-- Stochastic coin-flip witness on `Bool` equipped with the fair Bernoulli measure
`bernoulliMeasure true false ⟨1 / 2, _⟩`: exhibits a filtration `ℱ` and an adapted process `ξ`
with `ξ 1 = 2 > J = 1`, an upward jump `ξ 2 true - ξ 1 true = 1 > 0` alongside a downward jump
`ξ 2 false - ξ 1 false = -2` having negative conditional mean `-1 / 2`, non-constant states
`ξ t true ≠ ξ t false` for `t ≥ 2`, and
`∫ ξ 2 ^ 2 = 9 / 2 ≤ pemantleRosenthalBound (1 / 2) 1 16`. -/
theorem exists_bool_coin_pemantleRosenthal_witness :
    let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
    let ξ : ℕ → Bool → ℝ := fun t b ↦
      match t with
      | 0 => 1
      | 1 => 2
      | 2 => if b then 3 else 0
      | 3 => if b then 2 else 0
      | 4 => if b then 1 else 0
      | k + 5 => if b then (1 / 2 : ℝ) ^ k else 0
    ∃ ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool),
      IsProbabilityMeasure P ∧ Adapted ℱ ξ ∧
        (∀ t, 2 ≤ t → ξ t true ≠ ξ t false) ∧
        (P[fun ω ↦ ξ 2 ω - ξ 1 ω | ℱ 1] =ᵐ[P] fun _ ↦ -(1 / 2 : ℝ)) ∧
        ∫ ω, ξ 2 ω ^ 2 ∂P = 9 / 2 ∧
        (∀ t, Integrable (fun ω ↦ ξ t ω ^ 2) P) ∧
        ∀ t, ∫ ω, ξ t ω ^ 2 ∂P ≤ pemantleRosenthalBound (1 / 2) 1 16 := by
  let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun n ↦ if n ≤ 1 then ⊥ else ⊤
      mono' := fun i j hij ↦ by
        dsimp only; split_ifs <;> first | exact le_rfl | exact bot_le | omega
      le' := fun _ _ _ ↦ trivial }
  let ξ : ℕ → Bool → ℝ := fun t b ↦
    match t with
    | 0 => 1
    | 1 => 2
    | 2 => if b then 3 else 0
    | 3 => if b then 2 else 0
    | 4 => if b then 1 else 0
    | k + 5 => if b then (1 / 2 : ℝ) ^ k else 0
  have hnonneg : ∀ t ω, 0 ≤ ξ t ω := fun t b ↦ by
    rcases t with _ | _ | _ | _ | _ | k <;> dsimp only [ξ]
    · norm_num
    · norm_num
    · cases b <;> norm_num
    · cases b <;> norm_num
    · cases b <;> norm_num
    · cases b <;> positivity
  have hadapt : Adapted ℱ ξ := fun t ↦ by
    rcases t with _ | _ | _ | _ | _ | k
    · change Measurable[⊥] (fun _ ↦ (1 : ℝ)); exact measurable_const
    · change Measurable[⊥] (fun _ ↦ (2 : ℝ)); exact measurable_const
    all_goals change Measurable[⊤] _; exact fun _ _ ↦ trivial
  have h0 : ∀ ω, ξ 0 ω ≤ 1 := fun _ ↦ by simp [ξ]
  have hint4 : ∀ t, Integrable (fun ω ↦ |ξ (t + 1) ω - ξ t ω| ^ 4) P := fun _ ↦
    integrable_bernoulliMeasure _ _ _ _
  have hce_top : ∀ t, 2 ≤ t → ∀ f : Bool → ℝ, P[f | ℱ t] = f := fun t ht f ↦ by
    have htop : ℱ t = (inferInstance : MeasurableSpace Bool) := by
      dsimp only [ℱ]; split_ifs <;> [omega; rfl]
    rw [htop]
    exact condExp_of_stronglyMeasurable le_rfl (Measurable.stronglyMeasurable (by fun_prop))
      (integrable_bernoulliMeasure _ _ _ _)
  have hce1 : P[fun ω ↦ ξ 2 ω - ξ 1 ω | ℱ 1] =ᵐ[P] fun _ ↦ -(1 / 2 : ℝ) := by
    have hbot : ℱ 1 = ⊥ := rfl
    rw [hbot, condExp_bot' (fun ω ↦ ξ 2 ω - ξ 1 ω), probReal_univ, inv_one, one_smul,
      integral_bernoulliMeasure]
    refine ae_of_all _ fun _ ↦ ?_
    simp only [ξ, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]; norm_num
  have hdrift : ∀ t, ∀ᵐ ω ∂P, 1 < ξ t ω →
      P[fun ω' ↦ ξ (t + 1) ω' - ξ t ω' | ℱ t] ω ≤ -(1 / 2 : ℝ) := fun t ↦ by
    rcases t with _ | _ | _ | _ | _ | k
    · refine ae_of_all _ fun _ hlt ↦ by simp [ξ] at hlt
    · filter_upwards [hce1] with ω hω _; linarith
    · rw [hce_top 2 (by norm_num)]
      refine ae_of_all _ fun b hlt ↦ by
        cases b <;> simp only [ξ, ↓reduceIte, Bool.false_eq_true] at hlt ⊢ <;> linarith
    · rw [hce_top 3 (by norm_num)]
      refine ae_of_all _ fun b hlt ↦ by
        cases b <;> simp only [ξ, ↓reduceIte, Bool.false_eq_true] at hlt ⊢ <;> linarith
    · refine ae_of_all _ fun b hlt ↦ by
        cases b <;> simp only [ξ, ↓reduceIte, Bool.false_eq_true] at hlt <;> linarith
    · refine ae_of_all _ fun b hlt ↦ ?_
      have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      cases b <;> simp only [ξ, ↓reduceIte, Bool.false_eq_true] at hlt <;> linarith
  have hmom4 : ∀ t, P[fun ω' ↦ |ξ (t + 1) ω' - ξ t ω'| ^ 4 | ℱ t] ≤ᵐ[P] fun _ ↦ (16 : ℝ) :=
    fun t ↦ by
      rcases t with _ | _ | _ | _ | _ | k
      · have hbot : ℱ 0 = ⊥ := rfl
        rw [hbot, condExp_bot' (fun ω' ↦ |ξ 1 ω' - ξ 0 ω'| ^ 4), probReal_univ, inv_one, one_smul,
          integral_bernoulliMeasure]
        refine ae_of_all _ fun _ ↦ ?_; simp [ξ]; norm_num
      · have hbot : ℱ 1 = ⊥ := rfl
        rw [hbot, condExp_bot' (fun ω' ↦ |ξ 2 ω' - ξ 1 ω'| ^ 4), probReal_univ, inv_one, one_smul,
          integral_bernoulliMeasure]
        refine ae_of_all _ fun _ ↦ ?_
        simp only [ξ, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]; norm_num
      · rw [hce_top 2 (by norm_num)]
        refine ae_of_all _ fun b ↦ by cases b <;> simp [ξ]; norm_num
      · rw [hce_top 3 (by norm_num)]
        refine ae_of_all _ fun b ↦ by cases b <;> simp [ξ]; norm_num
      · rw [hce_top 4 (by norm_num)]
        refine ae_of_all _ fun b ↦ by cases b <;> simp [ξ]
      · rw [hce_top (k + 5) (by omega)]
        refine ae_of_all _ fun b ↦ ?_
        cases b
        · simp [ξ]
        · have hdiff : |(1 / 2 : ℝ) ^ (k + 1) - (1 / 2 : ℝ) ^ k| = (1 / 2 : ℝ) ^ (k + 1) := by
            rw [pow_succ,
              abs_of_nonpos (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k])]
            ring
          simp only [ξ, ↓reduceIte, hdiff]
          exact (pow_le_one₀ (by positivity)
            (pow_le_one₀ (by norm_num) (by norm_num))).trans (by norm_num)
  have hmain := integral_sq_le_pemantleRosenthalBound (P := P) (ℱ := ℱ)
    (ξ := ξ) (b := 1 / 2) (J := 1) (M := 16) (by norm_num) zero_le_one (by norm_num)
    hnonneg hadapt h0 hint4 hdrift hmom4
  have hneq : ∀ t, 2 ≤ t → ξ t true ≠ ξ t false := fun t ht ↦ by
    rcases t with _ | _ | _ | _ | _ | k <;> simp [ξ] <;> omega
  have hint_two : ∫ ω, ξ 2 ω ^ 2 ∂P = 9 / 2 := by
    rw [integral_bernoulliMeasure]
    simp only [ξ, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]; norm_num
  exact ⟨ℱ, inferInstance, hadapt, hneq, hce1, hint_two, hmain.1, hmain.2⟩

end Witnesses

end ProbabilityTheory
