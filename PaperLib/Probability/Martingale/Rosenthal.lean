module

public import PaperLib.Probability.Martingale.BurkholderDavisGundy

import PaperLib.Probability.Martingale.Transform.Isometry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Discrete-Time Martingale Rosenthal Inequality ($p \ge 2$)

This module establishes the discrete-time Rosenthal moment inequality for real-valued martingales
$M : \mathbb{N} \to \Omega \to \mathbb{R}$ and martingale-difference partial sums on a finite
measure space $(\Omega, \mathcal{F}, \mu)$ for all real exponents $p \ge 2$, under standard Lean
axioms:

* **Explicit Rosenthal constants**: `MeasureTheory.discreteQuadRosenthalConst` and
  `MeasureTheory.discreteRosenthalConst` (equal to $1$ and $4$ respectively at $p = 2$).
* **Quadratic-variation Rosenthal bound**:
  `MeasureTheory.Martingale.integral_quadraticVariation_rpow_le_rosenthal` bounds
  $\int_\Omega [M]_N^{p/2} \, d\mu$ by a constant multiple of
  $\int_\Omega \langle M \rangle_N^{p/2} \, d\mu + \sum_{k < N} \int_\Omega |\Delta M_k|^p \, d\mu$
  via the elementary power-increment bound $(a + x)^q - a^q \le q 2^{q-1} (a^{q-1} x + x^q)$
  ($q = p / 2 > 1$), conditional-expectation pull-out, Hölder's inequality, and Young/absorption.
* **Maximal and terminal martingale Rosenthal inequalities**:
  `MeasureTheory.Martingale.integral_partialSups_rpow_le_rosenthal`,
  `MeasureTheory.Martingale.integral_abs_rpow_le_rosenthal`, and the martingale-difference partial
  sum convenience theorem `MeasureTheory.integral_partialSups_sum_martingaleDiff_rpow_le_rosenthal`
  combine the quadratic-variation bound with the discrete upper BDG inequality from
  `PaperLib.Probability.Martingale.BurkholderDavisGundy`.
* **Non-vacuity witness**: `MeasureTheory.exists_nontrivial_martingale_rosenthal` verifies strict
  positivity and the Rosenthal bounds on `fairCoinWalk` over `Bool` at $p = 3$ and $p = 4$.

## Main declarations

* `MeasureTheory.discreteQuadRosenthalConst`, `MeasureTheory.discreteQuadRosenthalConst_def`,
  `MeasureTheory.discreteQuadRosenthalConst_two`, `MeasureTheory.discreteQuadRosenthalConst_pos`.
* `MeasureTheory.discreteRosenthalConst`, `MeasureTheory.discreteRosenthalConst_def`,
  `MeasureTheory.discreteRosenthalConst_two`, `MeasureTheory.discreteRosenthalConst_pos`.
* `MeasureTheory.Martingale.integral_quadraticVariation_rpow_le_rosenthal`.
* `MeasureTheory.Martingale.integral_partialSups_rpow_le_rosenthal`.
* `MeasureTheory.Martingale.integral_abs_rpow_le_rosenthal`.
* `MeasureTheory.integral_partialSups_sum_martingaleDiff_rpow_le_rosenthal`.
* `MeasureTheory.exists_nontrivial_martingale_rosenthal`.
-/

public section

open Filter Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-! ### Explicit Rosenthal constants -/

section Constants

/-- Explicit strictly positive constant in the quadratic-variation Rosenthal bound for real
exponent $p \ge 2$, equal to $1$ at $p = 2$. -/
noncomputable def discreteQuadRosenthalConst (p : ℝ) : ℝ :=
  if p ≤ 2 then 1 else (p * (2 : ℝ) ^ (p / 2)) ^ (p / 2)

/-- Definitional formula for `discreteQuadRosenthalConst`. -/
theorem discreteQuadRosenthalConst_def (p : ℝ) :
    discreteQuadRosenthalConst p =
      if p ≤ 2 then 1 else (p * (2 : ℝ) ^ (p / 2)) ^ (p / 2) :=
  (rfl)

/-- At exponent $p = 2$, `discreteQuadRosenthalConst` simplifies to $1$. -/
@[simp, grind =]
theorem discreteQuadRosenthalConst_two : discreteQuadRosenthalConst 2 = 1 := by
  simp [discreteQuadRosenthalConst_def]

/-- The explicit quadratic-variation Rosenthal constant is strictly positive for every real $p$. -/
theorem discreteQuadRosenthalConst_pos (p : ℝ) : 0 < discreteQuadRosenthalConst p := by
  rw [discreteQuadRosenthalConst_def]
  split_ifs with hp
  · exact one_pos
  · have hp0 : 0 < p := by linarith
    positivity

/-- Explicit strictly positive constant $C_p^{\mathrm{Ros}}$ in the discrete-time martingale
Rosenthal inequality for real exponent $p \ge 2$, equal to $4$ at $p = 2$. -/
noncomputable def discreteRosenthalConst (p : ℝ) : ℝ :=
  discreteBdgConst p * discreteQuadRosenthalConst p

/-- Definitional formula for `discreteRosenthalConst`. -/
theorem discreteRosenthalConst_def (p : ℝ) :
    discreteRosenthalConst p = discreteBdgConst p * discreteQuadRosenthalConst p :=
  (rfl)

/-- At exponent $p = 2$, `discreteRosenthalConst` simplifies to $4$. -/
@[simp, grind =]
theorem discreteRosenthalConst_two : discreteRosenthalConst 2 = 4 := by
  simp [discreteRosenthalConst_def]

/-- The explicit discrete-time martingale Rosenthal constant is strictly positive for every real
$p$. -/
theorem discreteRosenthalConst_pos (p : ℝ) : 0 < discreteRosenthalConst p :=
  mul_pos (discreteBdgConst_pos p) (discreteQuadRosenthalConst_pos p)

end Constants

/-! ### Elementary scalar power-increment and absorption inequalities -/

section ScalarHelpers

private lemma rpow_sub_rpow_le_mul {q a b : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (hab : a ≤ b) :
    b ^ q - a ^ q ≤ q * b ^ (q - 1) * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [Real.zero_rpow (by linarith), sub_zero, sub_zero, mul_assoc,
      ← Real.rpow_add_one hlt.ne', sub_add_cancel]
    exact le_mul_of_one_le_left (Real.rpow_nonneg hlt.le q) hq
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ q)
      (fun x ↦ q * x ^ (q - 1)) hlt
      (fun x hx ↦ (Real.continuousAt_rpow_const x q
        (Or.inl (ha_pos.trans_le hx.1).ne')).continuousWithinAt)
      (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (ha_pos.trans hx.1).ne'))
    have hba : 0 < b - a := sub_pos.mpr hlt
    rw [eq_div_iff hba.ne'] at hslope
    rw [show b ^ q - a ^ q = q * c ^ (q - 1) * (b - a) by linarith]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (ha_pos.trans hc.1).le hc.2.le (sub_nonneg.mpr hq)) (by linarith))
      hba.le

private lemma add_rpow_le_two_rpow_mul_of_nonneg {r a b : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    (a + b) ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
  set m := max a b
  have hm : 0 ≤ m := ha.trans (le_max_left a b)
  have hm_r : m ^ r ≤ a ^ r + b ^ r := by
    rcases le_total a b with hab | hba
    · rw [show m = b from max_eq_right hab]
      exact le_add_of_nonneg_left (Real.rpow_nonneg ha r)
    · rw [show m = a from max_eq_left hba]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hb r)
  have h2m : a + b ≤ 2 * m := by linarith [le_max_left a b, le_max_right a b]
  exact (Real.rpow_le_rpow (add_nonneg ha hb) h2m hr).trans
    (by rw [Real.mul_rpow zero_le_two hm]; gcongr)

private lemma add_rpow_sub_rpow_le_rosenthal {q a x : ℝ} (hq : 1 < q) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    (a + x) ^ q - a ^ q ≤ q * (2 : ℝ) ^ (q - 1) * (a ^ (q - 1) * x + x ^ q) := by
  have h1 := rpow_sub_rpow_le_mul hq.le ha (le_add_of_nonneg_right hx)
  rw [add_sub_cancel_left] at h1
  have h2 := add_rpow_le_two_rpow_mul_of_nonneg (sub_pos.mpr hq).le ha hx
  have hx_mul : x ^ (q - 1) * x = x ^ q := by
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp [Real.zero_rpow (by linarith : q ≠ 0)]
    · rw [← Real.rpow_add_one hx_pos.ne', sub_add_cancel]
  have h3 : q * (a + x) ^ (q - 1) * x ≤
      q * ((2 : ℝ) ^ (q - 1) * (a ^ (q - 1) + x ^ (q - 1))) * x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by linarith)) hx
  calc
    (a + x) ^ q - a ^ q
      ≤ q * (a + x) ^ (q - 1) * x := h1
    _ ≤ q * ((2 : ℝ) ^ (q - 1) * (a ^ (q - 1) + x ^ (q - 1))) * x := h3
    _ = q * (2 : ℝ) ^ (q - 1) * (a ^ (q - 1) * x + x ^ (q - 1) * x) := by ring
    _ = q * (2 : ℝ) ^ (q - 1) * (a ^ (q - 1) * x + x ^ q) := by rw [hx_mul]

private lemma rpow_alg_absorption {q K U A B : ℝ} (hq : 1 < q) (hK : 1 ≤ K) (hU : 0 ≤ U)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hineq : U ^ q ≤ K * U ^ (q - 1) * A + K * B ^ q) :
    U ^ q ≤ (2 * K) ^ q * (A ^ q + B ^ q) := by
  have hq0 : 0 < q := by linarith
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2Kq : 0 ≤ (2 * K) ^ q := Real.rpow_nonneg (by linarith) q
  have hAq : 0 ≤ A ^ q := Real.rpow_nonneg hA q
  have hBq : 0 ≤ B ^ q := Real.rpow_nonneg hB q
  by_cases hUA : U ≤ 2 * K * A
  · have hUq : U ^ q ≤ (2 * K) ^ q * A ^ q := by
      simpa only [Real.mul_rpow (by linarith : (0 : ℝ) ≤ 2 * K) hA] using
        Real.rpow_le_rpow hU hUA hq0.le
    rw [mul_add]
    exact hUq.trans (le_add_of_nonneg_right (mul_nonneg h2Kq hBq))
  · have hlt : 2 * K * A < U := not_le.mp hUA
    have hUpos : 0 < U := lt_of_le_of_lt (mul_nonneg (by linarith) hA) hlt
    have hUsplit : U ^ (q - 1) * U = U ^ q := by
      rw [← Real.rpow_add_one hUpos.ne', sub_add_cancel]
    have hmul : ((1 / 2 : ℝ) * U ^ (q - 1)) * (2 * K * A) ≤
        ((1 / 2 : ℝ) * U ^ (q - 1)) * U :=
      mul_le_mul_of_nonneg_left hlt.le (mul_nonneg (by norm_num) (Real.rpow_nonneg hU _))
    have hKA : K * U ^ (q - 1) * A ≤ (1 / 2) * U ^ q := by
      have heq1 : ((1 / 2 : ℝ) * U ^ (q - 1)) * (2 * K * A) = K * U ^ (q - 1) * A := by ring
      have heq2 : ((1 / 2 : ℝ) * U ^ (q - 1)) * U = (1 / 2) * U ^ q := by
        rw [mul_assoc, hUsplit]
      linarith
    have hUq_le : U ^ q ≤ 2 * K * B ^ q := by linarith
    have hpow : 2 * K ≤ (2 * K) ^ q := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h2K hq.le
    have h2KB : 2 * K * B ^ q ≤ (2 * K) ^ q * B ^ q := mul_le_mul_of_nonneg_right hpow hBq
    rw [mul_add]
    exact hUq_le.trans (h2KB.trans (le_add_of_nonneg_left (mul_nonneg h2Kq hAq)))

end ScalarHelpers

/-! ### Quadratic-variation, maximal, and terminal Rosenthal inequalities -/

section RosenthalInequalities

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

private lemma memLp_sq_increment_of_integrable {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) {p : ℝ} (hp : 2 ≤ p) {k N : ℕ} (hk : k < N)
    (hinc : ∀ j < N, Integrable (fun ω ↦ |M (j + 1) ω - M j ω| ^ p) μ) :
    MemLp (fun ω ↦ (M (k + 1) ω - M k ω) ^ 2) (ENNReal.ofReal (p / 2)) μ := by
  have hq0 : 0 < p / 2 := by linarith
  have haesm : AEStronglyMeasurable (fun ω ↦ (M (k + 1) ω - M k ω) ^ 2) μ :=
    ((((hM.stronglyMeasurable (k + 1)).mono (ℱ.le (k + 1))).sub
      ((hM.stronglyMeasurable k).mono (ℱ.le k))).pow 2).aestronglyMeasurable
  refine (integrable_norm_rpow_iff haesm (ENNReal.ofReal_ne_zero_iff.mpr hq0)
    ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hq0.le]
  refine (hinc k hk).congr (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (abs_nonneg _)]
  congr 1; push_cast; ring

private lemma memLp_quadraticVariation_of_integrable {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) {p : ℝ} (hp : 2 ≤ p) {n N : ℕ} (hn : n ≤ N)
    (hinc : ∀ j < N, Integrable (fun ω ↦ |M (j + 1) ω - M j ω| ^ p) μ) :
    MemLp (quadraticVariation M n) (ENNReal.ofReal (p / 2)) μ := by
  rw [show quadraticVariation M n = fun ω ↦ ∑ k ∈ Finset.range n, (M (k + 1) ω - M k ω) ^ 2 by
    ext ω; simp [quadraticVariation_def, Real.norm_eq_abs, sq_abs]]
  exact memLp_finsetSum (Finset.range n) fun k hk ↦
    memLp_sq_increment_of_integrable hM hp ((Finset.mem_range.mp hk).trans_le hn) hinc

private lemma integrable_quadraticVariation_rpow_of_integrable {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) {p : ℝ} (hp : 2 ≤ p) (N : ℕ)
    (hinc : ∀ k < N, Integrable (fun ω ↦ |M (k + 1) ω - M k ω| ^ p) μ) :
    Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ := by
  have hq0 : 0 < p / 2 := by linarith
  have hLp := memLp_quadraticVariation_of_integrable hM hp le_rfl hinc
  have h1 := (integrable_norm_rpow_iff hLp.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top).mpr hLp
  rw [ENNReal.toReal_ofReal hq0.le] at h1
  exact h1.congr (.of_forall fun ω ↦ by
    dsimp only; rw [Real.norm_of_nonneg (quadraticVariation_nonneg M N ω)])

/-- **Quadratic-variation discrete Rosenthal inequality** for real-valued martingales at all real
exponents $p \ge 2$ on a finite measure space:
$\int_\Omega [M]_N^{p/2} \, d\mu \le
\mathrm{discreteQuadRosenthalConst}(p) \left(
  \int_\Omega \langle M \rangle_N^{p/2} \, d\mu +
  \sum_{k < N} \int_\Omega |M_{k+1} - M_k|^p \, d\mu
\right)$. -/
theorem Martingale.integral_quadraticVariation_rpow_le_rosenthal [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {p : ℝ} (hp : 2 ≤ p) (N : ℕ)
    (hinc : ∀ k < N, Integrable (fun ω ↦ |M (k + 1) ω - M k ω| ^ p) μ) :
    ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ ≤
      discreteQuadRosenthalConst p *
        (∫ ω, predictableQuadVariation M ℱ μ N ω ^ (p / 2) ∂μ +
          ∑ k ∈ Finset.range N, ∫ ω, |M (k + 1) ω - M k ω| ^ p ∂μ) := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · rw [discreteQuadRosenthalConst_two, one_mul, show (2 : ℝ) / 2 = 1 by norm_num]
    simp_rw [Real.rpow_one]
    have hint_qv : ∀ k ∈ Finset.range N, Integrable (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ 2) μ :=
      fun k hk ↦ by
        simpa only [Real.norm_eq_abs, ← Real.rpow_natCast, Nat.cast_ofNat] using
          hinc k (Finset.mem_range.mp hk)
    have heq : ∫ ω, quadraticVariation M N ω ∂μ =
        ∫ ω, predictableQuadVariation M ℱ μ N ω ∂μ := by
      simp_rw [quadraticVariation_def, predictableQuadVariation_def]
      rw [integral_finsetSum _ hint_qv, integral_finsetSum _ fun _ _ ↦ integrable_condExp]
      exact Finset.sum_congr rfl fun k _ ↦ (integral_condExp (ℱ.le k)).symm
    rw [heq]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦
      integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) 2)
  let q : ℝ := p / 2
  have hq : 1 < q := by dsimp only [q]; linarith
  have hq0 : 0 < q := by linarith
  have hq_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq.le
  let X : ℕ → Ω → ℝ := fun k ω ↦ (M (k + 1) ω - M k ω) ^ 2
  let S : ℕ → Ω → ℝ := quadraticVariation M
  let Y : ℕ → Ω → ℝ := fun k ω ↦ max (μ[X k | ℱ k] ω) 0
  let Z : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range N, Y k ω
  have hX_nn : ∀ k ω, 0 ≤ X k ω := fun _ _ ↦ sq_nonneg _
  have hX_Lp : ∀ k < N, MemLp (X k) (ENNReal.ofReal q) μ := fun k hk ↦
    memLp_sq_increment_of_integrable hM hp hk hinc
  have hS_nn : ∀ n ω, 0 ≤ S n ω := quadraticVariation_nonneg M
  have hS_Lp : ∀ n ≤ N, MemLp (S n) (ENNReal.ofReal q) μ := fun n hn ↦
    memLp_quadraticVariation_of_integrable hM hp hn hinc
  have hY_ae : ∀ k < N, Y k =ᵐ[μ] μ[X k | ℱ k] := fun k _ ↦
    (condExp_nonneg (m := ℱ k) (.of_forall (hX_nn k))).mono fun _ hω ↦ max_eq_left hω
  have hY_Lp : ∀ k < N, MemLp (Y k) (ENNReal.ofReal q) μ := fun k hk ↦
    ((hX_Lp k hk).condExp hq_enn).ae_eq (hY_ae k hk).symm
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hZ_Lp : MemLp Z (ENNReal.ofReal q) μ :=
    memLp_finsetSum (Finset.range N) fun k hk ↦ hY_Lp k (Finset.mem_range.mp hk)
  have hqc : q.HolderConjugate (q / (q - 1)) := Real.HolderConjugate.conjExponent hq
  have _ : ENNReal.HolderConjugate (ENNReal.ofReal (q / (q - 1))) (ENNReal.ofReal q) :=
    ⟨by rw [← ENNReal.ofReal_inv_of_pos hqc.symm.pos, ← ENNReal.ofReal_inv_of_pos hqc.pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hqc.symm.pos.le) (inv_nonneg.mpr hqc.pos.le),
      hqc.symm.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]⟩
  have hSrpow_Lp : ∀ n ≤ N,
      MemLp (fun ω ↦ S n ω ^ (q - 1)) (ENNReal.ofReal (q / (q - 1))) μ := fun n hn ↦ by
    have hdiv := (hS_Lp n hn).norm_rpow_div (ENNReal.ofReal (q - 1))
    rw [ENNReal.toReal_ofReal (sub_pos.mpr hq).le,
      ← ENNReal.ofReal_div_of_pos (sub_pos.mpr hq)] at hdiv
    exact hdiv.ae_eq (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_of_nonneg (hS_nn n ω)])
  have hS_rpow_int : Integrable (fun ω ↦ S N ω ^ q) μ :=
    integrable_quadraticVariation_rpow_of_integrable hM hp N hinc
  have hSX_int : ∀ k < N, Integrable (fun ω ↦ S k ω ^ (q - 1) * X k ω) μ := fun k hk ↦
    (hSrpow_Lp k hk.le).integrable_mul (hX_Lp k hk)
  have hSNY_int : ∀ k < N, Integrable (fun ω ↦ S N ω ^ (q - 1) * Y k ω) μ := fun k hk ↦
    (hSrpow_Lp N le_rfl).integrable_mul (hY_Lp k hk)
  have hSNZ_int : Integrable (fun ω ↦ S N ω ^ (q - 1) * Z ω) μ :=
    (hSrpow_Lp N le_rfl).integrable_mul hZ_Lp
  have hXq_int : ∀ k < N, Integrable (fun ω ↦ X k ω ^ q) μ := fun k hk ↦
    (hinc k hk).congr (.of_forall fun ω ↦ by
      dsimp only [X, q]
      rw [← sq_abs, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; push_cast; ring)
  have hstep : ∀ k < N,
      ∫ ω, S k ω ^ (q - 1) * X k ω ∂μ ≤ ∫ ω, S N ω ^ (q - 1) * Y k ω ∂μ := fun k hk ↦ by
    have hSk_sm : StronglyMeasurable[ℱ k] (fun ω ↦ S k ω ^ (q - 1)) :=
      ((hM.stronglyAdapted.quadraticVariation k).measurable.pow_const (q - 1)).stronglyMeasurable
    have hpull := condExp_mul_of_stronglyMeasurable_left hSk_sm (hSX_int k hk)
      ((hX_Lp k hk).integrable hq_enn)
    have hSY_ae : μ[fun ω ↦ S k ω ^ (q - 1) * X k ω | ℱ k] =ᵐ[μ]
        fun ω ↦ S k ω ^ (q - 1) * Y k ω := by
      filter_upwards [hpull, hY_ae k hk] with ω hpω hyω
      change μ[(fun ω' ↦ S k ω' ^ (q - 1)) * X k | ℱ k] ω =
        (fun ω' ↦ S k ω' ^ (q - 1)) ω * μ[X k | ℱ k] ω at hpω
      exact hpω.trans (congrArg (S k ω ^ (q - 1) * ·) hyω.symm)
    rw [← integral_condExp (ℱ.le k), integral_congr_ae hSY_ae]
    exact integral_mono ((hSrpow_Lp k hk.le).integrable_mul (hY_Lp k hk)) (hSNY_int k hk)
      fun ω ↦ mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (hS_nn k ω) (monotone_quadraticVariation M ω hk.le)
          (sub_pos.mpr hq).le)
        (le_max_right _ _)
  let K : ℝ := q * (2 : ℝ) ^ (q - 1)
  have hK_pos : 0 < K := by positivity
  have hK_ge1 : 1 ≤ K :=
    one_le_mul_of_one_le_of_one_le hq.le (Real.one_le_rpow one_le_two (sub_pos.mpr hq).le)
  have hmain : ∫ ω, S N ω ^ q ∂μ ≤
      K * ∫ ω, S N ω ^ (q - 1) * Z ω ∂μ + K * ∑ k ∈ Finset.range N, ∫ ω, X k ω ^ q ∂μ := by
    have hrhs_int : Integrable (fun ω ↦
        K * ∑ k ∈ Finset.range N, S k ω ^ (q - 1) * X k ω +
          K * ∑ k ∈ Finset.range N, X k ω ^ q) μ :=
      ((integrable_finsetSum _ fun k hk ↦ hSX_int k (Finset.mem_range.mp hk)).const_mul K).add
        ((integrable_finsetSum _ fun k hk ↦ hXq_int k (Finset.mem_range.mp hk)).const_mul K)
    have hmono := integral_mono hS_rpow_int hrhs_int fun ω ↦ by
      rw [show S N ω ^ q = ∑ k ∈ Finset.range N, (S (k + 1) ω ^ q - S k ω ^ q) by
            rw [Finset.sum_range_sub (fun n ↦ S n ω ^ q) N]
            simp [S, Real.zero_rpow hq0.ne'],
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [← mul_add, show S (k + 1) ω = S k ω + X k ω by
        simp [S, X, quadraticVariation_succ, Real.norm_eq_abs, sq_abs]]
      exact add_rpow_sub_rpow_le_rosenthal hq (hS_nn k ω) (hX_nn k ω)
    rw [integral_add
        ((integrable_finsetSum _ fun k hk ↦ hSX_int k (Finset.mem_range.mp hk)).const_mul K)
        ((integrable_finsetSum _ fun k hk ↦ hXq_int k (Finset.mem_range.mp hk)).const_mul K),
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun k hk ↦ hSX_int k (Finset.mem_range.mp hk),
      integral_finsetSum _ fun k hk ↦ hXq_int k (Finset.mem_range.mp hk)] at hmono
    refine hmono.trans (add_le_add (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_range.mp hk)).trans (le_of_eq ?_))
      hK_pos.le) le_rfl)
    rw [← integral_finsetSum _ fun k hk ↦ hSNY_int k (Finset.mem_range.mp hk)]
    congr 2 with ω
    rw [← Finset.mul_sum]
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hqc.symm
    (.of_forall fun ω ↦ Real.rpow_nonneg (hS_nn N ω) _) (.of_forall hZ_nn)
    (hSrpow_Lp N le_rfl) hZ_Lp
  rw [show ∫ ω, (S N ω ^ (q - 1)) ^ (q / (q - 1)) ∂μ = ∫ ω, S N ω ^ q ∂μ from
    integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only; rw [← Real.rpow_mul (hS_nn N ω), mul_div_cancel₀ _ (sub_pos.mpr hq).ne'])]
    at hholder
  set IS := ∫ ω, S N ω ^ q ∂μ
  set IZ := ∫ ω, Z ω ^ q ∂μ
  set IB := ∑ k ∈ Finset.range N, ∫ ω, X k ω ^ q ∂μ
  have hIS_nn : 0 ≤ IS := integral_nonneg fun ω ↦ Real.rpow_nonneg (hS_nn N ω) q
  have hIZ_nn : 0 ≤ IZ := integral_nonneg fun ω ↦ Real.rpow_nonneg (hZ_nn ω) q
  have hIB_nn : 0 ≤ IB := Finset.sum_nonneg fun k _ ↦
    integral_nonneg fun ω ↦ Real.rpow_nonneg (hX_nn k ω) q
  set U := IS ^ (1 / q)
  set A := IZ ^ (1 / q)
  set B := IB ^ (1 / q)
  have hUq_eq : U ^ q = IS := by
    dsimp only [U]
    rw [← Real.rpow_mul hIS_nn, one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hAq_eq : A ^ q = IZ := by
    dsimp only [A]
    rw [← Real.rpow_mul hIZ_nn, one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hBq_eq : B ^ q = IB := by
    dsimp only [B]
    rw [← Real.rpow_mul hIB_nn, one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hUqm1_eq : IS ^ (1 / (q / (q - 1))) = U ^ (q - 1) := by
    dsimp only [U]
    rw [← Real.rpow_mul hIS_nn, show 1 / (q / (q - 1)) = (1 / q) * (q - 1) by field_simp [hq0.ne']]
  rw [hUqm1_eq] at hholder
  have hineq : U ^ q ≤ K * U ^ (q - 1) * A + K * B ^ q := by
    rw [hUq_eq, hBq_eq, mul_assoc]
    exact hmain.trans (add_le_add (mul_le_mul_of_nonneg_left hholder hK_pos.le) le_rfl)
  have habs := rpow_alg_absorption hq hK_ge1 (Real.rpow_nonneg hIS_nn _)
    (Real.rpow_nonneg hIZ_nn _) (Real.rpow_nonneg hIB_nn _) hineq
  rw [hUq_eq, hAq_eq, hBq_eq] at habs
  have hZ_eq : IZ = ∫ ω, predictableQuadVariation M ℱ μ N ω ^ (p / 2) ∂μ := by
    refine integral_congr_ae ?_
    have hall : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range N, Y k ω = μ[X k | ℱ k] ω :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦ hY_ae k (Finset.mem_range.mp hk)
    filter_upwards [hall] with ω hω
    dsimp only [Z, q]
    congr 1
    rw [predictableQuadVariation_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hω k hk]
    have hX_norm : (fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2) = X k := by
      ext ω'; simp [X, Real.norm_eq_abs, sq_abs]
    rw [hX_norm]
  have hB_eq : IB = ∑ k ∈ Finset.range N, ∫ ω, |M (k + 1) ω - M k ω| ^ p ∂μ :=
    Finset.sum_congr rfl fun k _ ↦ integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only [X, q]
      rw [← sq_abs, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; push_cast; ring)
  have hconst_le : (2 * K) ^ q ≤ discreteQuadRosenthalConst p := by
    rw [discreteQuadRosenthalConst_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hp2 h).elim]
    have h2K_eq : 2 * K = p * (2 : ℝ) ^ (p / 2 - 1) := by
      dsimp only [K, q]; ring
    rw [h2K_eq]
    refine Real.rpow_le_rpow (by positivity) ?_ hq0.le
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) (by linarith)
  rw [hZ_eq, hB_eq] at habs
  have hrhs_nn : 0 ≤ ∫ ω, predictableQuadVariation M ℱ μ N ω ^ (p / 2) ∂μ +
      ∑ k ∈ Finset.range N, ∫ ω, |M (k + 1) ω - M k ω| ^ p ∂μ :=
    add_nonneg
      (integral_nonneg_of_ae ((ae_nonneg_predictableQuadVariation M ℱ μ).mono fun ω hω ↦
        Real.rpow_nonneg (hω N) _))
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  exact habs.trans (mul_le_mul_of_nonneg_right hconst_le hrhs_nn)

/-- **Maximal discrete-time martingale Rosenthal inequality** for real-valued martingales with
zero initial value ($M_0 = 0$ $\mu$-a.e.) at all real exponents $p \ge 2$ on a finite measure
space:
$\int_\Omega (\sup_{k \le N} |M_k|)^p \, d\mu \le
C_p^{\mathrm{Ros}} \left(
  \int_\Omega \langle M \rangle_N^{p/2} \, d\mu +
  \sum_{k < N} \int_\Omega |M_{k+1} - M_k|^p \, d\mu
\right)$. -/
theorem Martingale.integral_partialSups_rpow_le_rosenthal [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0) {p : ℝ} (hp : 2 ≤ p) (N : ℕ)
    (hinc : ∀ k < N, Integrable (fun ω ↦ |M (k + 1) ω - M k ω| ^ p) μ) :
    ∫ ω, partialSups (fun k ω' ↦ |M k ω'|) N ω ^ p ∂μ ≤
      discreteRosenthalConst p *
        (∫ ω, predictableQuadVariation M ℱ μ N ω ^ (p / 2) ∂μ +
          ∑ k ∈ Finset.range N, ∫ ω, |M (k + 1) ω - M k ω| ^ p ∂μ) := by
  have hquad := integrable_quadraticVariation_rpow_of_integrable hM hp N hinc
  have hbdg := hM.integral_partialSups_abs_rpow_le_quadraticVariation hM0 (by linarith : 1 ≤ p) N
    hquad
  have hqv := hM.integral_quadraticVariation_rpow_le_rosenthal hp N hinc
  have hmul := mul_le_mul_of_nonneg_left hqv (discreteBdgConst_pos p).le
  rw [← mul_assoc, ← discreteRosenthalConst_def] at hmul
  exact hbdg.trans hmul

/-- **Terminal discrete-time martingale Rosenthal inequality** for real-valued martingales with
zero initial value ($M_0 = 0$ $\mu$-a.e.) at all real exponents $p \ge 2$ on a finite measure
space:
$\int_\Omega |M_N|^p \, d\mu \le
C_p^{\mathrm{Ros}} \left(
  \int_\Omega \langle M \rangle_N^{p/2} \, d\mu +
  \sum_{k < N} \int_\Omega |M_{k+1} - M_k|^p \, d\mu
\right)$. -/
theorem Martingale.integral_abs_rpow_le_rosenthal [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0) {p : ℝ} (hp : 2 ≤ p) (N : ℕ)
    (hinc : ∀ k < N, Integrable (fun ω ↦ |M (k + 1) ω - M k ω| ^ p) μ) :
    ∫ ω, |M N ω| ^ p ∂μ ≤
      discreteRosenthalConst p *
        (∫ ω, predictableQuadVariation M ℱ μ N ω ^ (p / 2) ∂μ +
          ∑ k ∈ Finset.range N, ∫ ω, |M (k + 1) ω - M k ω| ^ p ∂μ) := by
  have hquad := integrable_quadraticVariation_rpow_of_integrable hM hp N hinc
  have hbdg := hM.integral_abs_rpow_le_quadraticVariation hM0 (by linarith : 1 ≤ p) N hquad
  have hqv := hM.integral_quadraticVariation_rpow_le_rosenthal hp N hinc
  have hmul := mul_le_mul_of_nonneg_left hqv (discreteBdgConst_pos p).le
  rw [← mul_assoc, ← discreteRosenthalConst_def] at hmul
  exact hbdg.trans hmul

/-- **Martingale-difference partial-sum maximal Rosenthal inequality**: for any finite horizon
$N \in \mathbb{N}$, real exponent $p \ge 2$, and finite sequence $X_0, \dots, X_{N-1}$ of
$\mathcal{F}_{k+1}$-strongly-measurable random variables with $|X_k|^p \in L^1(\mu)$ and
$\mathbb{E}_\mu[X_k \mid \mathcal{F}_k] = 0$ $\mu$-a.e. for all $k < N$,
$\int_\Omega \bigl(\sup_{k \le N} \bigl|\sum_{j < k} X_j\bigr|\bigr)^p \, d\mu \le
C_p^{\mathrm{Ros}} \left(
  \int_\Omega \bigl(\sum_{k < N} \mathbb{E}_\mu[X_k^2 \mid \mathcal{F}_k]\bigr)^{p/2} \, d\mu +
  \sum_{k < N} \int_\Omega |X_k|^p \, d\mu
\right)$. -/
theorem integral_partialSups_sum_martingaleDiff_rpow_le_rosenthal [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {p : ℝ} (hp : 2 ≤ p) (N : ℕ)
    (hX_sm : ∀ k < N, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hX_int : ∀ k < N, Integrable (fun ω ↦ |X k ω| ^ p) μ)
    (hX_ce : ∀ k < N, μ[X k | ℱ k] =ᵐ[μ] 0) :
    ∫ ω, partialSups (fun k ω' ↦ |∑ j ∈ Finset.range k, X j ω'|) N ω ^ p ∂μ ≤
      discreteRosenthalConst p *
        (∫ ω, (∑ k ∈ Finset.range N, μ[fun ω' ↦ X k ω' ^ 2 | ℱ k] ω) ^ (p / 2) ∂μ +
          ∑ k ∈ Finset.range N, ∫ ω, |X k ω| ^ p ∂μ) := by
  have hp0 : 0 < p := by linarith
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : 1 ≤ p)
  let d : ℕ → Ω → ℝ := fun k ω ↦ if k < N then X k ω else 0
  let M : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, d k ω
  have hd_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k) := fun k ↦ by
    dsimp only [d]; split_ifs with hk
    · exact hX_sm k hk
    · exact stronglyMeasurable_zero
  have hd_int : ∀ k, Integrable (d k) μ := fun k ↦ by
    dsimp only [d]; split_ifs with hk
    · have haesm : AEStronglyMeasurable (X k) μ :=
        ((hX_sm k hk).mono (ℱ.le (k + 1))).aestronglyMeasurable
      have hLp : MemLp (X k) (ENNReal.ofReal p) μ :=
        (integrable_norm_rpow_iff haesm (ENNReal.ofReal_ne_zero_iff.mpr hp0)
          ENNReal.ofReal_ne_top).mp (by
          rw [ENNReal.toReal_ofReal hp0.le]
          exact (hX_int k hk).congr (.of_forall fun ω ↦ by simp [Real.norm_eq_abs]))
      exact hLp.integrable hp_enn
    · exact integrable_zero _ _ _
  have hd_ce : ∀ k, μ[d k | ℱ k] =ᵐ[μ] 0 := fun k ↦ by
    dsimp only [d]; split_ifs with hk
    · exact hX_ce k hk
    · exact condExp_zero.eventuallyEq
  have hadp : StronglyAdapted ℱ M := fun n ↦ by
    rw [show M n = ∑ k ∈ Finset.range n, d k by ext ω; simp [M]]
    exact Finset.stronglyMeasurable_sum _ fun k hk ↦
      (hd_sm k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
  have hM_int : ∀ n, Integrable (M n) μ := fun n ↦ by
    rw [show M n = ∑ k ∈ Finset.range n, d k by ext ω; simp [M]]
    exact integrable_finsetSum' _ fun k _ ↦ hd_int k
  have hM_mg : Martingale M ℱ μ := by
    refine ⟨hadp, fun s t hst ↦ ?_⟩
    induction t, hst using Nat.le_induction with
    | base => exact (condExp_of_stronglyMeasurable (ℱ.le s) (hadp s) (hM_int s)).eventuallyEq
    | succ k hsk ih =>
      rw [show M (k + 1) = M k + d k by ext ω; simp [M, Finset.sum_range_succ]]
      have htower : μ[d k | ℱ s] =ᵐ[μ] 0 :=
        (ℱ.condExp_condExp (d k) hsk).symm.trans
          ((condExp_congr_ae (hd_ce k)).trans (by simp only [condExp_zero]; rfl))
      filter_upwards [condExp_add (hM_int k) (hd_int k) (ℱ s), ih, htower] with ω ha h1 h2
      simp only [Pi.add_apply, Pi.zero_apply] at ha h1 h2 ⊢
      rw [ha, h1, h2, add_zero]
  have hM0 : M 0 =ᵐ[μ] 0 := .of_forall fun ω ↦ by simp [M]
  have hM_inc_eq : ∀ k < N, ∀ ω, M (k + 1) ω - M k ω = X k ω := fun k hk ω ↦ by
    simp [M, d, hk, Finset.sum_range_succ]
  have hM_inc : ∀ k < N, Integrable (fun ω ↦ |M (k + 1) ω - M k ω| ^ p) μ := fun k hk ↦
    (hX_int k hk).congr (.of_forall fun ω ↦ by dsimp only; rw [hM_inc_eq k hk ω])
  have hros := hM_mg.integral_partialSups_rpow_le_rosenthal hM0 hp N hM_inc
  have hsup_eq : ∀ ω,
      partialSups (fun k ω' ↦ |∑ j ∈ Finset.range k, X j ω'|) N ω =
        partialSups (fun k ω' ↦ |M k ω'|) N ω := fun ω ↦ by
    rw [Pi.partialSups_apply, Pi.partialSups_apply, partialSups_apply, partialSups_apply]
    refine Finset.sup'_congr Finset.nonempty_Iic rfl fun k hk ↦ ?_
    have hkN : k ≤ N := Finset.mem_Iic.mp hk
    congr 1
    exact (Finset.sum_congr rfl fun j hj ↦ by
      simp [d, (Finset.mem_range.mp hj).trans_le hkN]).symm
  have hpqv_eq : ∀ ω, predictableQuadVariation M ℱ μ N ω =
      ∑ k ∈ Finset.range N, μ[fun ω' ↦ X k ω' ^ 2 | ℱ k] ω := fun ω ↦ by
    rw [predictableQuadVariation_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hpt : (fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2) = fun ω' ↦ X k ω' ^ 2 := by
      ext ω'; rw [hM_inc_eq k (Finset.mem_range.mp hk) ω', Real.norm_eq_abs, sq_abs]
    rw [hpt]
  have hsum_eq : ∑ k ∈ Finset.range N, ∫ ω, |M (k + 1) ω - M k ω| ^ p ∂μ =
      ∑ k ∈ Finset.range N, ∫ ω, |X k ω| ^ p ∂μ :=
    Finset.sum_congr rfl fun k hk ↦ integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only; rw [hM_inc_eq k (Finset.mem_range.mp hk) ω])
  have hsup_int_eq : ∫ ω, partialSups (fun k ω' ↦ |∑ j ∈ Finset.range k, X j ω'|) N ω ^ p ∂μ =
      ∫ ω, partialSups (fun k ω' ↦ |M k ω'|) N ω ^ p ∂μ :=
    integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [hsup_eq ω])
  have hpqv_int_eq : ∫ ω, predictableQuadVariation M ℱ μ N ω ^ (p / 2) ∂μ =
      ∫ ω, (∑ k ∈ Finset.range N, μ[fun ω' ↦ X k ω' ^ 2 | ℱ k] ω) ^ (p / 2) ∂μ :=
    integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [hpqv_eq ω])
  rw [hsup_int_eq]
  rw [hpqv_int_eq, hsum_eq] at hros
  exact hros

end RosenthalInequalities

/-! ### Non-vacuity witness on the fair-coin space `Bool` -/

section Witnesses

/-- Non-vacuity witness on the nontrivial fair-coin probability space over `Bool`: at horizon
$N = 2$, `fairCoinWalk` satisfies both the quadratic-variation and maximal Rosenthal inequalities
with strictly positive left-hand sides at both $p = 3$ and $p = 4$. -/
theorem exists_nontrivial_martingale_rosenthal :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ Martingale M ℱ μ ∧ M 0 =ᵐ[μ] 0 ∧
      ∀ p ∈ ({(3 : ℝ), (4 : ℝ)} : Set ℝ),
        0 < ∫ ω, partialSups (fun k ω' ↦ |M k ω'|) 2 ω ^ p ∂μ ∧
        0 < ∫ ω, quadraticVariation M 2 ω ^ (p / 2) ∂μ ∧
        ∫ ω, quadraticVariation M 2 ω ^ (p / 2) ∂μ ≤
          discreteQuadRosenthalConst p *
            (∫ ω, predictableQuadVariation M ℱ μ 2 ω ^ (p / 2) ∂μ +
              ∑ k ∈ Finset.range 2, ∫ ω, |M (k + 1) ω - M k ω| ^ p ∂μ) ∧
        ∫ ω, partialSups (fun k ω' ↦ |M k ω'|) 2 ω ^ p ∂μ ≤
          discreteRosenthalConst p *
            (∫ ω, predictableQuadVariation M ℱ μ 2 ω ^ (p / 2) ∂μ +
              ∑ k ∈ Finset.range 2, ∫ ω, |M (k + 1) ω - M k ω| ^ p ∂μ) := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  refine ⟨μ, fairCoinFiltration, fairCoinWalk, inferInstance, martingale_fairCoinWalk,
    .of_forall fairCoinWalk_zero, fun p hp ↦ ?_⟩
  have hp2 : 2 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  have hsup_one : ∀ b : Bool, partialSups (fun k ω' ↦ |fairCoinWalk k ω'|) 2 b = 1 := fun b ↦ by
    rw [Pi.partialSups_apply, partialSups_apply]
    refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by
      cases k with
      | zero => simp [fairCoinWalk_zero]
      | succ k => cases b <;> simp [fairCoinWalk_succ]) ?_
    have h1 : |fairCoinWalk 1 b| ≤
        (Finset.Iic 2).sup' Finset.nonempty_Iic fun k ↦ |fairCoinWalk k b| :=
      Finset.le_sup' (fun k ↦ |fairCoinWalk k b|) (by decide : (1 : ℕ) ∈ Finset.Iic 2)
    cases b <;> simpa [fairCoinWalk_succ] using h1
  have hqv_one : ∀ b : Bool, quadraticVariation fairCoinWalk 2 b = 1 := fun b ↦ by
    rw [quadraticVariation_def, Finset.sum_range_succ, Finset.sum_range_one]
    cases b <;> simp [fairCoinWalk_zero, fairCoinWalk_succ]
  have hinc : ∀ k < 2, Integrable (fun ω ↦ |fairCoinWalk (k + 1) ω - fairCoinWalk k ω| ^ p) μ :=
    fun _ _ ↦ ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _
  refine ⟨?_, ?_,
    martingale_fairCoinWalk.integral_quadraticVariation_rpow_le_rosenthal hp2 2 hinc,
    martingale_fairCoinWalk.integral_partialSups_rpow_le_rosenthal
      (.of_forall fairCoinWalk_zero) hp2 2 hinc⟩
  · simp_rw [hsup_one, Real.one_rpow]
    rw [ProbabilityTheory.integral_bernoulliMeasure]; norm_num
  · simp_rw [hqv_one, Real.one_rpow]
    rw [ProbabilityTheory.integral_bernoulliMeasure]; norm_num

end Witnesses

end MeasureTheory
