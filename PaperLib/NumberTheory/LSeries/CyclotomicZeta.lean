module

public import PaperLib.NumberTheory.LSeries.CyclotomicGammaProduct
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Root-of-Unity Series Representation for $\zeta(m)$

Logarithmic zeta-series expansion of the cyclotomic infinite product $\Phi_m(z)$ on the open
unit disk, the resulting root-of-unity series representation for Riemann zeta values $\zeta(m)$
at integers $m \ge 2$, and the $m = 2$ trigonometric specialization.

## Main declarations

- `Complex.hasSum_log_phiProd`: for $m \ge 2$ and $\|z\| < 1$,
  $$\sum_{k=1}^\infty \frac{\zeta(m k)}{k} z^{m k} =
    \sum_{n=1}^\infty \log\left(\frac{n^m}{n^m - z^m}\right).$$
- `Complex.phiProd_eq_exp_tsum_zeta`: exponential zeta representation
  $$\Phi_m(z) = \exp\!\left(\sum_{k=1}^\infty \frac{\zeta(m k)}{k} z^{m k}\right)$$
  for $m \ge 2$ and $\|z\| < 1$.
- `Complex.hasSum_riemannZeta_rootOfUnity` and `Complex.riemannZeta_eq_tsum_rootOfUnity`:
  root-of-unity series representation for every integer $m \ge 2$,
  $$\zeta(m) = \sum_{n=1}^\infty
    \frac{m (-1)^{n-1} \prod_{j=1}^{m-1} \Gamma(1 - \omega_m^j n)}{n! \, n^m},$$
  where $\omega_m = e^{2\pi i / m}$.
- `Complex.phiProd_two_eq_one_add_tsum`, `Complex.phiProd_two_eq_pi_mul_div_sin`,
  `Complex.one_add_tsum_two_eq_pi_mul_div_sin`: $m = 2$ specialization recovering Euler's
  partial fraction expansion of $\pi z \csc(\pi z)$.

## Implementation notes

Expanding $-\log(1 - z^m / n^m)$ into its Taylor series for $\|z\| < 1$ and interchanging
summation via Fubini's theorem yields $\log \Phi_m(z) = \sum_{k=1}^\infty \frac{\zeta(mk)}{k}
z^{mk}$.
Dividing both the partial fraction expansion of $\Phi_m(z) - 1$ and the exponential series by
$z^m$ and taking the limit $z \to 0$ via dominated convergence yields the series for $\zeta(m)$.
All results hold under standard Lean axioms.
-/

namespace Complex

open scoped BigOperators Topology
open Filter Finset

public section

private lemma summable_one_div_nat_add_one_pow {m : ℕ} (hm : 2 ≤ m) :
    Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ m)) := by
  have h : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) ^ m)) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff (f := fun n : ℕ ↦
    (1 : ℝ) / ((n : ℝ) ^ m)) 1).mpr h

private lemma nat_add_one_pow_ge_sq {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    (n + 1 : ℝ) ^ 2 ≤ (n + 1 : ℝ) ^ m :=
  pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (n + 1 : ℝ)) hm

private lemma norm_pow_div_nat_lt_one {m : ℕ} (hm : 2 ≤ m) {z : ℂ} (hz : ‖z‖ < 1) (n : ℕ) :
    ‖z ^ m / (n + 1 : ℂ) ^ m‖ < 1 := by
  rw [norm_div, norm_pow, norm_pow,
    show (n + 1 : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_of_nonneg (by positivity)]
  have hden : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast Nat.succ_pos n)
  have hnum : ‖z‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg z) hz (by omega)
  exact (div_le_self (by positivity) hden).trans_lt hnum

private lemma log_phiProd_factor_eq_neg_log {m : ℕ} (hm : 2 ≤ m) {z : ℂ} (hz : ‖z‖ < 1) (n : ℕ) :
    Complex.log ((n + 1 : ℂ) ^ m / ((n + 1 : ℂ) ^ m - z ^ m)) =
      -Complex.log (1 - z ^ m / (n + 1 : ℂ) ^ m) := by
  have hn0 : (n + 1 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast Nat.succ_ne_zero n)
  have hrew : (n + 1 : ℂ) ^ m / ((n + 1 : ℂ) ^ m - z ^ m) =
      (1 - z ^ m / (n + 1 : ℂ) ^ m)⁻¹ := by
    field_simp [hn0]
  rw [hrew]
  have hslit : 1 - z ^ m / (n + 1 : ℂ) ^ m ∈ Complex.slitPlane := by
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one (by
      simpa [norm_neg] using norm_pow_div_nat_lt_one hm hz n)
  exact Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hslit)

private lemma summable_double_log_series {m : ℕ} (hm : 2 ≤ m) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦
      (z ^ m / (p.1 + 1 : ℂ) ^ m) ^ (p.2 + 1) / (p.2 + 1 : ℂ)) := by
  have hzm : ‖z‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg z) hz (by omega)
  have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ) ^ m) :=
    summable_one_div_nat_add_one_pow hm
  have h2 : Summable (fun k : ℕ ↦ (‖z‖ ^ m) ^ (k + 1)) := by
    simpa [pow_succ'] using (summable_geometric_of_lt_one (by positivity) hzm).mul_left (‖z‖ ^ m)
  have hprod : Summable (fun p : ℕ × ℕ ↦ (1 / (p.1 + 1 : ℝ) ^ m) * (‖z‖ ^ m) ^ (p.2 + 1)) :=
    h1.mul_of_nonneg h2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine hprod.of_norm_bounded fun p ↦ ?_
  have hcast_n : ‖(p.1 + 1 : ℂ)‖ = (p.1 + 1 : ℝ) := by
    rw [show (p.1 + 1 : ℂ) = (((p.1 + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by positivity)]
    push_cast; rfl
  have hcast_k : ‖(p.2 + 1 : ℂ)‖ = (p.2 + 1 : ℝ) := by
    rw [show (p.2 + 1 : ℂ) = (((p.2 + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by positivity)]
    push_cast; rfl
  rw [norm_div, norm_pow, norm_div, norm_pow, norm_pow, hcast_n, hcast_k]
  have hk1 : (1 : ℝ) ≤ (p.2 + 1 : ℝ) := by linarith
  have hnonneg : 0 ≤ (‖z‖ ^ m / (p.1 + 1 : ℝ) ^ m) ^ (p.2 + 1) :=
    pow_nonneg (div_nonneg (pow_nonneg (norm_nonneg z) m)
      (pow_nonneg (add_nonneg (Nat.cast_nonneg p.1) zero_le_one) m)) _
  have hstep1 : (‖z‖ ^ m / (p.1 + 1 : ℝ) ^ m) ^ (p.2 + 1) / (p.2 + 1 : ℝ) ≤
      (‖z‖ ^ m / (p.1 + 1 : ℝ) ^ m) ^ (p.2 + 1) := div_le_self hnonneg hk1
  have hinv_le : ((p.1 + 1 : ℝ) ^ m)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hpow_le : (((p.1 + 1 : ℝ) ^ m)⁻¹) ^ (p.2 + 1) ≤ ((p.1 + 1 : ℝ) ^ m)⁻¹ := by
    simpa [pow_one] using pow_le_pow_of_le_one (by positivity) hinv_le (Nat.succ_pos p.2)
  refine hstep1.trans ?_
  rw [div_pow, div_eq_mul_inv, ← inv_pow, one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right hpow_le (pow_nonneg (pow_nonneg (norm_nonneg z) m) _)

/-- Logarithmic zeta-series identity for $\Phi_m(z)$: for $m \ge 2$ and $\|z\| < 1$,
$$\sum_{k=1}^{\infty} \frac{\zeta(m k)}{k} z^{m k} =
  \sum_{n=1}^{\infty} \log\left(\frac{n^m}{n^m - z^m}\right).$$ -/
theorem hasSum_log_phiProd {m : ℕ} (hm : 2 ≤ m) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ riemannZeta ((m * (k + 1) : ℕ) : ℂ) / (k + 1 : ℂ) * z ^ (m * (k + 1)))
      (∑' n : ℕ, Complex.log ((n + 1 : ℂ) ^ m / ((n + 1 : ℂ) ^ m - z ^ m))) := by
  let a : ℕ → ℕ → ℂ := fun n k ↦ (z ^ m / (n + 1 : ℂ) ^ m) ^ (k + 1) / (k + 1 : ℂ)
  have ha : Summable (Function.uncurry a) := summable_double_log_series hm hz
  have hrow : ∀ n : ℕ, ∑' k : ℕ, a n k =
      Complex.log ((n + 1 : ℂ) ^ m / ((n + 1 : ℂ) ^ m - z ^ m)) := fun n ↦ by
    rw [log_phiProd_factor_eq_neg_log hm hz n]
    exact (Complex.hasSum_taylorSeries_neg_log' (norm_pow_div_nat_lt_one hm hz n)).tsum_eq
  have hcol : ∀ k : ℕ, ∑' n : ℕ, a n k =
      riemannZeta ((m * (k + 1) : ℕ) : ℂ) / (k + 1 : ℂ) * z ^ (m * (k + 1)) := fun k ↦ by
    have hre : 1 < (((m * (k + 1) : ℕ) : ℂ)).re := by
      have hgt : 1 < m * (k + 1) := by nlinarith
      simpa using (Nat.one_lt_cast (α := ℝ)).mpr hgt
    have hzeta : riemannZeta ((m * (k + 1) : ℕ) : ℂ) =
        ∑' n : ℕ, 1 / (n + 1 : ℂ) ^ (m * (k + 1)) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
      refine tsum_congr fun n ↦ ?_
      rw [Complex.cpow_natCast]
    have hterm : ∀ n : ℕ, a n k =
        (1 / (n + 1 : ℂ) ^ (m * (k + 1))) * (z ^ (m * (k + 1)) / (k + 1 : ℂ)) := fun n ↦ by
      simp only [a, div_pow, ← pow_mul]; ring
    simp_rw [hterm]
    rw [tsum_mul_right, ← hzeta]; ring
  have hsum_col : Summable (fun k : ℕ ↦ ∑' n : ℕ, a n k) := ha.prod_symm.prod
  have hcomm : ∑' k : ℕ, ∑' n : ℕ, a n k = ∑' n : ℕ, ∑' k : ℕ, a n k := ha.tsum_comm
  simp_rw [hcol, hrow] at hcomm hsum_col
  exact hcomm ▸ hsum_col.hasSum

/-- Exponential zeta representation of $\Phi_m(z)$: for $m \ge 2$ and $\|z\| < 1$,
$$\Phi_m(z) = \exp\!\left(\sum_{k=1}^{\infty} \frac{\zeta(m k)}{k} z^{m k}\right).$$ -/
theorem phiProd_eq_exp_tsum_zeta {m : ℕ} (hm : 2 ≤ m) {z : ℂ} (hz : ‖z‖ < 1) :
    phiProd m z =
      Complex.exp
        (∑' k : ℕ, riemannZeta ((m * (k + 1) : ℕ) : ℂ) / (k + 1 : ℂ) * z ^ (m * (k + 1))) := by
  have ha : Summable (fun p : ℕ × ℕ ↦
      (z ^ m / (p.1 + 1 : ℂ) ^ m) ^ (p.2 + 1) / (p.2 + 1 : ℂ)) :=
    summable_double_log_series hm hz
  have hlog_sum : Summable (fun n : ℕ ↦
      Complex.log ((n + 1 : ℂ) ^ m / ((n + 1 : ℂ) ^ m - z ^ m))) := by
    refine ha.prod.congr fun n ↦ ?_
    rw [log_phiProd_factor_eq_neg_log hm hz n]
    exact (Complex.hasSum_taylorSeries_neg_log' (norm_pow_div_nat_lt_one hm hz n)).tsum_eq
  have hne : ∀ n : ℕ, (n + 1 : ℂ) ^ m / ((n + 1 : ℂ) ^ m - z ^ m) ≠ 0 := fun n ↦ by
    have hn0 : (n + 1 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast Nat.succ_ne_zero n)
    have hden : (n + 1 : ℂ) ^ m - z ^ m ≠ 0 := by
      intro h
      have hlt := norm_pow_div_nat_lt_one hm hz n
      have hz_eq : (n + 1 : ℂ) ^ m = z ^ m := sub_eq_zero.mp h
      rw [← hz_eq, div_self hn0, norm_one] at hlt
      exact lt_irrefl 1 hlt
    exact div_ne_zero hn0 hden
  rw [(hasSum_log_phiProd hm hz).tsum_eq, Complex.cexp_tsum_eq_tprod hne hlog_sum, phiProd_def]

private lemma norm_riemannZeta_nat_le {p : ℕ} (hp : 2 ≤ p) :
    ‖riemannZeta (p : ℂ)‖ ≤ ∑' n : ℕ, (1 : ℝ) / (n + 1 : ℝ) ^ 2 := by
  have hre : 1 < ((p : ℂ)).re := by
    simpa using (Nat.one_lt_cast (α := ℝ)).mpr (by omega : 1 < p)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
  have hsum2 := summable_one_div_nat_add_one_pow (m := 2) le_rfl
  have hnorm_le : ∀ n : ℕ, ‖(1 : ℂ) / (n + 1 : ℂ) ^ (p : ℂ)‖ ≤ 1 / (n + 1 : ℝ) ^ 2 := fun n ↦ by
    rw [Complex.cpow_natCast, norm_div, norm_one, norm_pow,
      show (n + 1 : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by positivity)]
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (nat_add_one_pow_ge_sq hp n)
  have hsum_norm : Summable (fun n : ℕ ↦ ‖(1 : ℂ) / (n + 1 : ℂ) ^ (p : ℂ)‖) :=
    hsum2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le
  exact (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hnorm_le hsum2)

private lemma tendsto_exp_sub_one_div_zero :
    Tendsto (fun w : ℂ ↦ if w = 0 then (1 : ℂ) else (Complex.exp w - 1) / w) (𝓝 0) (𝓝 1) := by
  have hderiv : Tendsto (fun w : ℂ ↦ (Complex.exp w - 1) / w) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    simpa [div_eq_inv_mul, smul_eq_mul] using (Complex.hasDerivAt_exp (0 : ℂ)).tendsto_slope_zero
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.tendsto_nhdsWithin_nhds] at hderiv
  obtain ⟨δ, hδ, hball⟩ := hderiv ε hε
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hδ) fun w hw ↦ ?_
  by_cases hw0 : w = 0
  · simp [hw0, hε]
  · simp only [hw0, ↓reduceIte]
    exact hball hw0 (by simpa [Metric.mem_ball] using hw)

/-- `HasSum` root-of-unity series representation for $\zeta(m)$: for every integer $m \ge 2$,
$$\sum_{n=1}^{\infty}
  \frac{m (-1)^{n-1} \prod_{j=1}^{m-1} \Gamma(1 - \omega_m^j n)}{n! \, n^m} = \zeta(m),$$
where $\omega_m = e^{2\pi i / m}$. -/
theorem hasSum_riemannZeta_rootOfUnity {m : ℕ} (hm : 2 ≤ m) :
    HasSum
      (fun n : ℕ ↦ (m : ℂ) * (-1 : ℂ) ^ n *
        (∏ j ∈ Finset.Ico 1 m,
          Complex.Gamma
            (1 - Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j * (n + 1 : ℂ))) /
          (((n + 1).factorial : ℂ) * (n + 1 : ℂ) ^ m))
      (riemannZeta (m : ℂ)) := by
  let term : ℕ → ℂ := fun n ↦ (m : ℂ) * (-1 : ℂ) ^ n *
    (∏ j ∈ Finset.Ico 1 m,
      Complex.Gamma
        (1 - Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j * (n + 1 : ℂ))) /
      (((n + 1).factorial : ℂ) * (n + 1 : ℂ) ^ m)
  have hball_half : Metric.ball (0 : ℂ) (1 / 2) ∈ 𝓝[≠] (0 : ℂ) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (by norm_num))
  have hlim_pfd :
      Tendsto (fun z : ℂ ↦ (phiProd m z - 1) / z ^ m) (𝓝[≠] (0 : ℂ)) (𝓝 (∑' n : ℕ, term n)) := by
    let F : ℂ → ℕ → ℂ := fun z n ↦ (m : ℂ) * phiResidue m n / (z ^ m - (n + 1 : ℂ) ^ m)
    let bound : ℕ → ℝ := fun n ↦ (2 * (m : ℝ)) * (1 / (n + 1 : ℝ) ^ 2)
    have hbound_sum : Summable bound :=
      (summable_one_div_nat_add_one_pow (m := 2) le_rfl).mul_left (2 * (m : ℝ))
    have hpt : ∀ n : ℕ, Tendsto (fun z ↦ F z n) (𝓝[≠] (0 : ℂ)) (𝓝 (term n)) := fun n ↦ by
      have hden0 : (0 : ℂ) ^ m - (n + 1 : ℂ) ^ m ≠ 0 := by
        rw [zero_pow (by omega : m ≠ 0), zero_sub, neg_ne_zero]
        exact pow_ne_zero m (by exact_mod_cast Nat.succ_ne_zero n)
      have hc : ContinuousAt (fun z : ℂ ↦ F z n) 0 :=
        continuousAt_const.div ((continuousAt_id.pow m).sub continuousAt_const) hden0
      have hval : F 0 n = term n := by
        simp only [F, term, phiResidue_def, zero_pow (by omega : m ≠ 0), zero_sub, pow_succ']
        ring
      rw [← hval]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hbd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ n : ℕ, ‖F z n‖ ≤ bound n := by
      filter_upwards [hball_half] with z hz n
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hzm : ‖z ^ m‖ ≤ 1 / 4 := by
        rw [norm_pow]
        calc ‖z‖ ^ m ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (norm_nonneg z) hz.le m
          _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
          _ = 1 / 4 := by norm_num
      have hnm : (n + 1 : ℝ) ^ 2 ≤ (n + 1 : ℝ) ^ m := nat_add_one_pow_ge_sq hm n
      have hnm1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ m := one_le_pow₀ (by linarith)
      have hden_ge : (1 / 2 : ℝ) * (n + 1 : ℝ) ^ 2 ≤ ‖z ^ m - (n + 1 : ℂ) ^ m‖ := by
        have htri := norm_sub_norm_le ((n + 1 : ℂ) ^ m) (z ^ m)
        rw [norm_sub_rev, norm_pow,
          show (n + 1 : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_of_nonneg (by positivity)] at htri
        push_cast at htri; linarith
      simp only [F, bound]
      rw [norm_div, norm_mul, show (m : ℂ) = ((m : ℝ) : ℂ) by rfl,
        Complex.norm_of_nonneg (by positivity)]
      calc (m : ℝ) * ‖phiResidue m n‖ / ‖z ^ m - (n + 1 : ℂ) ^ m‖
            ≤ (m : ℝ) * 1 / ((1 / 2 : ℝ) * (n + 1 : ℝ) ^ 2) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (norm_phiResidue_le_one hm n) (by positivity))
            (by positivity) hden_ge
        _ = 2 * (m : ℝ) * (1 / (n + 1 : ℝ) ^ 2) := by
          have hn_pos : (0 : ℝ) < (n + 1 : ℝ) ^ 2 := by positivity
          field_simp [hn_pos.ne']
    have htannery := tendsto_tsum_of_dominated_convergence hbound_sum hpt hbd
    refine htannery.congr' ?_
    filter_upwards [hball_half, self_mem_nhdsWithin] with z hzball hz0
    rw [Metric.mem_ball, dist_zero_right] at hzball
    have hz_all : ∀ n : ℕ, z ^ m ≠ (n + 1 : ℂ) ^ m := fun n heq ↦ by
      have hlt := norm_pow_div_nat_lt_one hm (hzball.trans (by norm_num)) n
      have hn0 : (n + 1 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast Nat.succ_ne_zero n)
      rw [heq, div_self hn0, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have hp := hasSum_phiProd_sub_one hm hz_all
    rw [← hp.tsum_eq, ← tsum_div_const]
    refine tsum_congr fun n ↦ ?_
    have hzm0 : z ^ m ≠ 0 := pow_ne_zero m hz0
    simp only [F, phiResidue_def]
    set P : ℂ := ∏ j ∈ Finset.Ico 1 m,
      Complex.Gamma (1 - Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j * (n + 1 : ℂ))
    field_simp [hzm0]
  have hlim_exp :
      Tendsto (fun z : ℂ ↦ (phiProd m z - 1) / z ^ m) (𝓝[≠] (0 : ℂ)) (𝓝 (riemannZeta (m : ℂ))) := by
    let C : ℝ := ∑' n : ℕ, (1 : ℝ) / (n + 1 : ℝ) ^ 2
    have hC0 : 0 ≤ C := tsum_nonneg fun _ ↦ by positivity
    let R : ℂ → ℕ → ℂ := fun z k ↦
      riemannZeta ((m * (k + 2) : ℕ) : ℂ) / (k + 2 : ℂ) * z ^ (m * (k + 1))
    have hR_lim : Tendsto (fun z : ℂ ↦ ∑' k : ℕ, R z k) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have hbound_sum : Summable (fun k : ℕ ↦ C * (1 / 4 : ℝ) ^ (k + 1)) := by
        simpa [pow_succ'] using
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
            (1 / 4 : ℝ)).mul_left C
      have hpt : ∀ k : ℕ, Tendsto (fun z : ℂ ↦ R z k) (𝓝[≠] (0 : ℂ)) (𝓝 0) := fun k ↦ by
        have hc : Continuous (fun z : ℂ ↦ R z k) :=
          continuous_const.mul (continuous_pow (m * (k + 1)))
        have h0 : R 0 k = 0 := by
          simp only [R, zero_pow (by positivity : m * (k + 1) ≠ 0), mul_zero]
        have hlim0 : Tendsto (fun z : ℂ ↦ R z k) (𝓝 (0 : ℂ)) (𝓝 (R 0 k)) :=
          hc.continuousAt.tendsto
        rw [h0] at hlim0
        exact hlim0.mono_left nhdsWithin_le_nhds
      have hbd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ k : ℕ, ‖R z k‖ ≤ C * (1 / 4 : ℝ) ^ (k + 1) := by
        filter_upwards [hball_half] with z hz k
        rw [Metric.mem_ball, dist_zero_right] at hz
        have hzeta : ‖riemannZeta ((m * (k + 2) : ℕ) : ℂ)‖ ≤ C :=
          norm_riemannZeta_nat_le (by nlinarith)
        have hk2 : (1 : ℝ) ≤ ‖(k + 2 : ℂ)‖ := by
          rw [show (k + 2 : ℂ) = (((k + 2 : ℕ) : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_of_nonneg (by positivity)]
          exact_mod_cast (by omega : 1 ≤ k + 2)
        have hpow : ‖z ^ (m * (k + 1))‖ ≤ (1 / 4 : ℝ) ^ (k + 1) := by
          rw [norm_pow, pow_mul]
          have hzm : ‖z‖ ^ m ≤ 1 / 4 := by
            calc ‖z‖ ^ m ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (norm_nonneg z) hz.le m
              _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
              _ = 1 / 4 := by norm_num
          exact pow_le_pow_left₀ (by positivity) hzm (k + 1)
        simp only [R, norm_mul, norm_div]
        exact mul_le_mul ((div_le_self (norm_nonneg _) hk2).trans hzeta) hpow (by positivity) hC0
      simpa using tendsto_tsum_of_dominated_convergence hbound_sum hpt hbd
    let q : ℂ → ℂ := fun z ↦ riemannZeta (m : ℂ) + ∑' k : ℕ, R z k
    let u : ℂ → ℂ := fun z ↦ z ^ m * q z
    have hq_lim : Tendsto q (𝓝[≠] (0 : ℂ)) (𝓝 (riemannZeta (m : ℂ))) := by
      simpa [q] using tendsto_const_nhds.add hR_lim
    have hu_lim : Tendsto u (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have hzm : Tendsto (fun z : ℂ ↦ z ^ m) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
        have hlim0 : Tendsto (fun z : ℂ ↦ z ^ m) (𝓝 (0 : ℂ)) (𝓝 ((0 : ℂ) ^ m)) :=
          (continuous_pow m).continuousAt.tendsto
        rw [zero_pow (by omega : m ≠ 0)] at hlim0
        exact hlim0.mono_left nhdsWithin_le_nhds
      simpa [u] using hzm.mul hq_lim
    have hψ : Tendsto (fun z : ℂ ↦
        (if u z = 0 then (1 : ℂ) else (Complex.exp (u z) - 1) / u z) * q z)
        (𝓝[≠] (0 : ℂ)) (𝓝 (riemannZeta (m : ℂ))) := by
      simpa using (tendsto_exp_sub_one_div_zero.comp hu_lim).mul hq_lim
    refine hψ.congr' ?_
    filter_upwards [hball_half, self_mem_nhdsWithin] with z hzball hz0
    rw [Metric.mem_ball, dist_zero_right] at hzball
    have hz1 : ‖z‖ < 1 := hzball.trans (by norm_num)
    have hS_sum := (hasSum_log_phiProd hm hz1).summable
    have hS_eq : ∑' k : ℕ, riemannZeta ((m * (k + 1) : ℕ) : ℂ) / (k + 1 : ℂ) * z ^ (m * (k + 1)) =
        u z := by
      rw [hS_sum.tsum_eq_zero_add]
      simp only [zero_add, mul_one, u, q]
      have htail : ∑' k : ℕ,
          riemannZeta ((m * (k + 1 + 1) : ℕ) : ℂ) / ((k + 1 : ℕ) + 1 : ℂ) *
            z ^ (m * (k + 1 + 1)) = z ^ m * ∑' k : ℕ, R z k := by
        rw [← tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        simp only [R]
        rw [show m * (k + 1 + 1) = m + m * (k + 1) by ring, pow_add]
        push_cast; ring
      rw [htail]; ring
    rw [phiProd_eq_exp_tsum_zeta hm hz1, hS_eq]
    have hzm0 : z ^ m ≠ 0 := pow_ne_zero m hz0
    by_cases hu0 : u z = 0
    · have hq0 : q z = 0 := (mul_eq_zero.mp hu0).resolve_left hzm0
      simp [hu0, hq0]
    · simp only [hu0, ↓reduceIte, u]
      have hq_ne : q z ≠ 0 := right_ne_zero_of_mul hu0
      field_simp [hzm0, hq_ne]
  have hsum_term : Summable term := by
    refine ((summable_one_div_nat_add_one_pow (m := 2) le_rfl).mul_left (m : ℝ)).of_norm_bounded
      fun n ↦ ?_
    have hrew : term n = -(m : ℂ) * phiResidue m n / (n + 1 : ℂ) ^ m := by
      simp only [term, phiResidue_def, pow_succ']; ring
    rw [hrew, norm_div, norm_mul, norm_neg, show (m : ℂ) = ((m : ℝ) : ℂ) by rfl,
      Complex.norm_of_nonneg (by positivity), norm_pow,
      show (n + 1 : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by positivity)]
    push_cast
    calc (m : ℝ) * ‖phiResidue m n‖ / (n + 1 : ℝ) ^ m
          ≤ (m : ℝ) * 1 / (n + 1 : ℝ) ^ 2 :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (norm_phiResidue_le_one hm n) (by positivity))
          (by positivity) (nat_add_one_pow_ge_sq hm n)
      _ = (m : ℝ) * (1 / (n + 1 : ℝ) ^ 2) := by ring
  have heq : ∑' n : ℕ, term n = riemannZeta (m : ℂ) := tendsto_nhds_unique hlim_pfd hlim_exp
  exact heq ▸ hsum_term.hasSum

/-- Root-of-unity series representation for $\zeta(m)$: for every integer $m \ge 2$,
$$\zeta(m) = \sum_{n=1}^{\infty}
  \frac{m (-1)^{n-1} \prod_{j=1}^{m-1} \Gamma(1 - \omega_m^j n)}{n! \, n^m},$$
where $\omega_m = e^{2\pi i / m}$. -/
theorem riemannZeta_eq_tsum_rootOfUnity {m : ℕ} (hm : 2 ≤ m) :
    riemannZeta (m : ℂ) = ∑' n : ℕ, (m : ℂ) * (-1 : ℂ) ^ n *
      (∏ j ∈ Finset.Ico 1 m,
        Complex.Gamma
          (1 - Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j * (n + 1 : ℂ))) /
        (((n + 1).factorial : ℂ) * (n + 1 : ℂ) ^ m) :=
  (hasSum_riemannZeta_rootOfUnity hm).tsum_eq.symm

private lemma exp_two_pi_I_div_two :
    Complex.exp (2 * Real.pi * Complex.I / ((2 : ℕ) : ℂ)) = -1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

/-- Partial fraction expansion of $\Phi_2(z)$: for $z \notin \mathbb{Z} \setminus \{0\}$,
$$\Phi_2(z) = 1 + \sum_{n=1}^{\infty} \frac{2 (-1)^n z^2}{z^2 - n^2}.$$ -/
theorem phiProd_two_eq_one_add_tsum {z : ℂ} (hz : ∀ n : ℕ, z ^ 2 ≠ (n + 1 : ℂ) ^ 2) :
    phiProd 2 z = 1 + ∑' n : ℕ, 2 * (-1 : ℂ) ^ (n + 1) * z ^ 2 / (z ^ 2 - (n + 1 : ℂ) ^ 2) := by
  rw [phiProd_eq_one_add_tsum (m := 2) le_rfl hz]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hIco : Finset.Ico 1 2 = {1} := by decide
  rw [hIco, Finset.prod_singleton, pow_one, exp_two_pi_I_div_two]
  have hG : Complex.Gamma (1 - (-1 : ℂ) * (n + 1 : ℂ)) = ((n + 1).factorial : ℂ) := by
    rw [show (1 : ℂ) - (-1 : ℂ) * (n + 1 : ℂ) = (((n + 1 : ℕ) : ℂ) + 1) by push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
  have hf : ((n + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  rw [hG]
  push_cast
  field_simp [hf]

/-- Trigonometric identification $\Phi_2(z) = \frac{\pi z}{\sin(\pi z)}$ for
$z \notin \mathbb{Z}$. -/
theorem phiProd_two_eq_pi_mul_div_sin {z : ℂ} (hz : ∀ k : ℤ, z ≠ k) :
    phiProd 2 z = (Real.pi : ℂ) * z / Complex.sin ((Real.pi : ℂ) * z) := by
  have hz_sq : ∀ n : ℕ, z ^ 2 ≠ (n + 1 : ℂ) ^ 2 := fun n heq ↦ by
    have hfac : (z - (n + 1 : ℂ)) * (z + (n + 1 : ℂ)) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hz ((n + 1 : ℕ) : ℤ) (by push_cast; exact sub_eq_zero.mp h1)
    · exact hz (-((n + 1 : ℕ) : ℤ)) (by push_cast; linear_combination h2)
  rw [phiProd_eq_prod_Gamma (m := 2) le_rfl hz_sq]
  rw [Finset.prod_range_succ, Finset.prod_range_one, pow_zero, one_mul, pow_one,
    exp_two_pi_I_div_two]
  have hz0 : z ≠ 0 := by simpa using hz 0
  have hG : Complex.Gamma (1 - (-1 : ℂ) * z) = z * Complex.Gamma z := by
    rw [show (1 : ℂ) - (-1 : ℂ) * z = z + 1 by ring, Complex.Gamma_add_one z hz0]
  rw [hG]
  calc Complex.Gamma (1 - z) * (z * Complex.Gamma z)
        = z * (Complex.Gamma z * Complex.Gamma (1 - z)) := by ring
    _ = z * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) := by
      rw [Complex.Gamma_mul_Gamma_one_sub]
    _ = (Real.pi : ℂ) * z / Complex.sin ((Real.pi : ℂ) * z) := by ring

/-- Euler's partial fraction expansion of $\pi z \csc(\pi z)$: for $z \notin \mathbb{Z}$,
$$1 + \sum_{n=1}^{\infty} \frac{2 (-1)^n z^2}{z^2 - n^2} = \frac{\pi z}{\sin(\pi z)}.$$ -/
theorem one_add_tsum_two_eq_pi_mul_div_sin {z : ℂ} (hz : ∀ k : ℤ, z ≠ k) :
    1 + ∑' n : ℕ, 2 * (-1 : ℂ) ^ (n + 1) * z ^ 2 / (z ^ 2 - (n + 1 : ℂ) ^ 2) =
      (Real.pi : ℂ) * z / Complex.sin ((Real.pi : ℂ) * z) := by
  have hz_sq : ∀ n : ℕ, z ^ 2 ≠ (n + 1 : ℂ) ^ 2 := fun n heq ↦ by
    have hfac : (z - (n + 1 : ℂ)) * (z + (n + 1 : ℂ)) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hz ((n + 1 : ℕ) : ℤ) (by push_cast; exact sub_eq_zero.mp h1)
    · exact hz (-((n + 1 : ℕ) : ℤ)) (by push_cast; linear_combination h2)
  rw [← phiProd_two_eq_one_add_tsum hz_sq, phiProd_two_eq_pi_mul_div_sin hz]

end

end Complex
