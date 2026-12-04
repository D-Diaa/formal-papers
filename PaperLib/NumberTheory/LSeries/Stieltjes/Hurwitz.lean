module

public import PaperLib.NumberTheory.Harmonic.StieltjesConstant
public import PaperLib.NumberTheory.LSeries.LerchZeta
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import PaperLib.NumberTheory.Harmonic.LogarithmicBound
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.MeasureTheory.Function.Floor

/-!
# Generalized Stieltjes and Hurwitz–Stieltjes Constants and Laurent Expansions at `s = 1`

This module develops the theory of the classical Stieltjes constants $\gamma_k$
(`PaperLib.Real.stieltjes`) and the Hurwitz–Stieltjes constants $\gamma_k(a)$
(`PaperLib.Real.hurwitzStieltjes`), proves the Euler–Maclaurin fractional-part integral
representations of `HurwitzZeta.hurwitzZeta`, `riemannZeta`, and `lerchZeta` on the punctured
open right half-plane $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0 \wedge s \neq 1\}$, constructs the
entire regularized Hurwitz zeta function `PaperLib.HurwitzZeta.hurwitzZeta₀`, evaluates all its
iterated derivatives at $s = 1$ via Cauchy's integral estimate, and establishes the global Taylor
and Laurent series expansions about $s = 1$, following Berndt (1972) and Dilcher (1992).

## Main definitions

- `PaperLib.Real.stieltjesSeq`, `PaperLib.Real.stieltjes`: classical Stieltjes discrepancy
  sequence and Stieltjes constants $\gamma_k$.
- `PaperLib.Real.hurwitzStieltjesSeq`, `PaperLib.Real.hurwitzStieltjes`: Hurwitz–Stieltjes
  discrepancy sequence and Hurwitz–Stieltjes constants $\gamma_k(a)$.
- `PaperLib.HurwitzZeta.hurwitzZeta₀`: entire regularized Hurwitz zeta function
  $\zeta_0(s, a) = \phi(0, a; s) - (s - 1)^{-1}$.

## Main results

- `PaperLib.Real.antitoneOn_log_pow_div_Ici_exp`, `PaperLib.Real.tendsto_hurwitzStieltjesSeq`,
  `PaperLib.Real.hurwitzStieltjesSeq_sub_hurwitzStieltjes_bounds`,
  `PaperLib.Real.tendsto_stieltjesSeq`, `PaperLib.Real.hurwitzStieltjes_one`,
  `PaperLib.Real.stieltjes_zero`, `PaperLib.Real.stieltjes_one_eq_firstStieltjesConstant`,
  `PaperLib.Real.hurwitzStieltjes_add_one`, `PaperLib.Real.hurwitzStieltjes_add_natCast`:
  eventual monotonicity, convergence, quantitative tail bounds, specializations
  ($a = 1$, $k = 0$, $k = 1$), and shift identities.
- `PaperLib.HurwitzZeta.integrableOn_fract_div_add_cpow`,
  `PaperLib.HurwitzZeta.norm_integral_fract_div_add_cpow_le`,
  `PaperLib.HurwitzZeta.differentiableOn_integral_fract_div_add_cpow`,
  `PaperLib.HurwitzZeta.hurwitzZeta_eq_sum_add_div_sub_integral_fract`,
  `PaperLib.Complex.riemannZeta_eq_div_sub_integral_fract`,
  `PaperLib.HurwitzZeta.lerchZeta_zero_eq_sum_add_div_sub_integral_fract`: integrability,
  holomorphy, and fractional-part integral representations on
  $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0 \wedge s \neq 1\}$.
- `PaperLib.HurwitzZeta.differentiable_hurwitzZeta₀`,
  `PaperLib.HurwitzZeta.iteratedDeriv_hurwitzZeta₀_one`,
  `PaperLib.HurwitzZeta.hasSum_taylor_hurwitzZeta₀`,
  `PaperLib.HurwitzZeta.hasSum_laurent_hurwitzZeta`,
  `PaperLib.HurwitzZeta.hurwitzZeta_eq_one_div_sub_add_tsum`,
  `PaperLib.Complex.hasSum_laurent_riemannZeta`,
  `PaperLib.Complex.riemannZeta_eq_one_div_sub_add_tsum`,
  `PaperLib.HurwitzZeta.hasSum_laurent_lerchZeta_zero`,
  `PaperLib.HurwitzZeta.lerchZeta_zero_eq_one_div_sub_add_tsum`: entireness of the regularized
  Hurwitz zeta function, its iterated derivatives at $s = 1$, and global Laurent series.

## References

- Tom M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976,
  doi:10.1007/978-1-4757-5579-4.
- Tsuneo Arakawa, Tomoyoshi Ibukiyama, and Masanobu Kaneko,
  *Bernoulli Numbers and Zeta Functions*, Springer, 2014, doi:10.1007/978-4-431-54919-2.
- Bruce C. Berndt, *On the Hurwitz zeta-function*, Rocky Mountain Journal of Mathematics 2 (1972),
  no. 1, 151–157, doi:10.1216/rmj-1972-2-1-151.
- Karl Dilcher, *Generalized Euler Constants for Arithmetical Progressions*, Mathematics of
  Computation 59 (1992), no. 199, 259–282, doi:10.1090/s0025-5718-1992-1134726-5.
-/

public section

open Finset Filter Set MeasureTheory
open scoped Topology

namespace PaperLib

/-! ### Stieltjes and Hurwitz–Stieltjes Sequences and Constants -/

namespace Real

open _root_.Real

/-- The $k$-th Stieltjes discrepancy sequence
$u_k(m) = \left(\sum_{i=1}^m \frac{(\log i)^k}{i}\right) - \frac{(\log m)^{k+1}}{k + 1}$. -/
noncomputable def stieltjesSeq (k : ℕ) (m : ℕ) : ℝ :=
  (∑ i ∈ Finset.Icc 1 m, (Real.log i) ^ k / (i : ℝ)) - (Real.log m) ^ (k + 1) / (k + 1)

/-- Definitional unfolding of `PaperLib.Real.stieltjesSeq`. -/
theorem stieltjesSeq_def (k m : ℕ) :
    stieltjesSeq k m =
      (∑ i ∈ Finset.Icc 1 m, (Real.log i) ^ k / (i : ℝ)) -
        (Real.log m) ^ (k + 1) / (k + 1) := by rfl

/-- The $k$-th Stieltjes constant $\gamma_k = \lim_{m \to \infty} u_k(m)$. -/
noncomputable def stieltjes (k : ℕ) : ℝ := limUnder Filter.atTop (stieltjesSeq k)

/-- Definitional unfolding of `PaperLib.Real.stieltjes`. -/
theorem stieltjes_def (k : ℕ) : stieltjes k = limUnder Filter.atTop (stieltjesSeq k) := by rfl

/-- The $k$-th Hurwitz–Stieltjes discrepancy sequence at shift $a \in \mathbb{R}$:
$u_k(a; m) = \left(\sum_{i=0}^m \frac{(\log(i + a))^k}{i + a}\right) -
\frac{(\log(m + a))^{k+1}}{k + 1}$. -/
noncomputable def hurwitzStieltjesSeq (k : ℕ) (a : ℝ) (m : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (m + 1), (Real.log (i + a)) ^ k / (i + a)) -
    (Real.log (m + a)) ^ (k + 1) / (k + 1)

/-- Definitional unfolding of `PaperLib.Real.hurwitzStieltjesSeq`. -/
theorem hurwitzStieltjesSeq_def (k : ℕ) (a : ℝ) (m : ℕ) :
    hurwitzStieltjesSeq k a m =
      (∑ i ∈ Finset.range (m + 1), (Real.log (i + a)) ^ k / (i + a)) -
        (Real.log (m + a)) ^ (k + 1) / (k + 1) := by rfl

/-- The $k$-th Hurwitz–Stieltjes constant $\gamma_k(a) = \lim_{m \to \infty} u_k(a; m)$ for
$a > 0$, guarded to $0$ when $a \le 0$. -/
noncomputable def hurwitzStieltjes (k : ℕ) (a : ℝ) : ℝ :=
  if 0 < a then limUnder Filter.atTop (hurwitzStieltjesSeq k a) else 0

/-- Definitional unfolding of `PaperLib.Real.hurwitzStieltjes`. -/
theorem hurwitzStieltjes_def (k : ℕ) (a : ℝ) :
    hurwitzStieltjes k a =
      if 0 < a then limUnder Filter.atTop (hurwitzStieltjesSeq k a) else 0 := by rfl

/-- Domain guard: `PaperLib.Real.hurwitzStieltjes k a = 0` whenever $a \le 0$. -/
@[simp, grind =]
theorem hurwitzStieltjes_of_nonpos (k : ℕ) {a : ℝ} (ha : a ≤ 0) :
    hurwitzStieltjes k a = 0 := by
  rw [hurwitzStieltjes_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ha)]

/-- Exact index shift at $a = 1$: `hurwitzStieltjesSeq k 1 m = stieltjesSeq k (m + 1)` for all
$k, m \in \mathbb{N}$. -/
@[simp, grind =]
theorem hurwitzStieltjesSeq_one (k m : ℕ) :
    hurwitzStieltjesSeq k 1 m = stieltjesSeq k (m + 1) := by
  rw [hurwitzStieltjesSeq_def, stieltjesSeq_def]
  have hsum : (∑ i ∈ Finset.range (m + 1), (Real.log ((i : ℝ) + 1)) ^ k / ((i : ℝ) + 1)) =
      ∑ j ∈ Finset.Icc 1 (m + 1), (Real.log (j : ℝ)) ^ k / (j : ℝ) := by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ih]
      push_cast; rfl
  rw [hsum]; push_cast; rfl

private lemma hasDerivAt_log_pow_div_succ (k : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ (k + 1) / (k + 1 : ℝ))
      ((Real.log t) ^ k / t) t := by
  have hd := ((Real.hasDerivAt_log ht).pow (k + 1)).div_const (k + 1 : ℝ)
  refine hd.congr_deriv ?_
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp [ht, hk1]

private lemma integral_log_pow_div_unit (k : ℕ) {c : ℝ} (hc : 0 < c) :
    (∫ t in c..(c + 1), (Real.log t) ^ k / t) =
      ((Real.log (c + 1)) ^ (k + 1) - (Real.log c) ^ (k + 1)) / (k + 1) := by
  have hpos : ∀ t ∈ Set.uIcc c (c + 1), 0 < t := fun t ht ↦ by
    rw [Set.uIcc_of_le (by linarith)] at ht; exact hc.trans_le ht.1
  have hderiv : ∀ t ∈ Set.uIcc c (c + 1),
      HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ (k + 1) / (k + 1 : ℝ)) ((Real.log t) ^ k / t) t :=
    fun t ht ↦ hasDerivAt_log_pow_div_succ k (hpos t ht).ne'
  have hint : IntervalIntegrable (fun t : ℝ ↦ (Real.log t) ^ k / t) volume c (c + 1) :=
    ContinuousOn.intervalIntegrable fun t ht ↦
      ((Real.continuousAt_log (hpos t ht).ne').continuousWithinAt.pow k).div
        continuousWithinAt_id (hpos t ht).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

/-- On $[e^k, \infty)$, the function $t \mapsto \frac{(\log t)^k}{t}$ is antitone. -/
theorem antitoneOn_log_pow_div_Ici_exp (k : ℕ) :
    AntitoneOn (fun t : ℝ ↦ (Real.log t) ^ k / t) (Set.Ici (Real.exp k)) := by
  cases k with
  | zero =>
    intro x hx y _ hxy
    simp only [pow_zero, Nat.cast_zero, Real.exp_zero, Set.mem_Ici] at hx ⊢
    exact one_div_le_one_div_of_le (zero_lt_one.trans_le hx) hxy
  | succ n =>
    have hexp_pos : (0 : ℝ) < Real.exp ((n + 1 : ℕ) : ℝ) := Real.exp_pos _
    have hderiv_at : ∀ {t : ℝ}, t ≠ 0 →
        HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ (n + 1) / x)
          ((Real.log t) ^ n * (((n + 1 : ℕ) : ℝ) - Real.log t) / t ^ 2) t := fun ht ↦ by
      refine (((Real.hasDerivAt_log ht).fun_pow (n + 1)).div (hasDerivAt_id' _) ht).congr_deriv ?_
      simp only [Nat.add_sub_cancel]
      field_simp [ht]; ring
    have hcont : ContinuousOn (fun x : ℝ ↦ (Real.log x) ^ (n + 1) / x)
        (Set.Ici (Real.exp ((n + 1 : ℕ) : ℝ))) := fun _ ht ↦
      (hderiv_at (hexp_pos.trans_le ht).ne').continuousAt.continuousWithinAt
    have hd_int : ∀ t ∈ interior (Set.Ici (Real.exp ((n + 1 : ℕ) : ℝ))),
        HasDerivWithinAt (fun x : ℝ ↦ (Real.log x) ^ (n + 1) / x)
          ((Real.log t) ^ n * (((n + 1 : ℕ) : ℝ) - Real.log t) / t ^ 2)
          (interior (Set.Ici (Real.exp ((n + 1 : ℕ) : ℝ)))) t := fun t ht ↦ by
      rw [interior_Ici] at ht
      exact (hderiv_at (hexp_pos.trans ht).ne').hasDerivWithinAt
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) hcont hd_int fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hlog_gt : ((n + 1 : ℕ) : ℝ) < Real.log t := by
      simpa only [Real.log_exp] using Real.log_lt_log hexp_pos ht
    have hlog_pos : 0 < Real.log t := lt_of_le_of_lt (by positivity) hlog_gt
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hlog_pos.le n) (by linarith)) (sq_nonneg t)

private lemma hurwitzStieltjesSeq_succ_sub_bounds (k : ℕ) {a : ℝ} (ha : 0 < a) {m : ℕ}
    (hm : Real.exp k ≤ m + a) :
    (Real.log (m + 1 + a)) ^ k / (m + 1 + a) - (Real.log (m + a)) ^ k / (m + a) ≤
      hurwitzStieltjesSeq k a (m + 1) - hurwitzStieltjesSeq k a m ∧
    hurwitzStieltjesSeq k a (m + 1) - hurwitzStieltjesSeq k a m ≤ 0 := by
  have hc_pos : 0 < (m : ℝ) + a := by positivity
  have hle : (m : ℝ) + a ≤ (m : ℝ) + a + 1 := by linarith
  have hcast : ((m + 1 : ℕ) : ℝ) + a = (m : ℝ) + 1 + a := by push_cast; ring
  have hswap : (m : ℝ) + 1 + a = (m : ℝ) + a + 1 := by ring
  have hdiff : hurwitzStieltjesSeq k a (m + 1) - hurwitzStieltjesSeq k a m =
      (Real.log ((m : ℝ) + 1 + a)) ^ k / ((m : ℝ) + 1 + a) -
        ∫ t in ((m : ℝ) + a)..((m : ℝ) + a + 1), (Real.log t) ^ k / t := by
    rw [hurwitzStieltjesSeq_def, hurwitzStieltjesSeq_def, Finset.sum_range_succ, hcast,
      integral_log_pow_div_unit k hc_pos, hswap]
    ring
  have hint_f : IntervalIntegrable (fun t : ℝ ↦ (Real.log t) ^ k / t) volume
      ((m : ℝ) + a) ((m : ℝ) + a + 1) := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [Set.uIcc_of_le hle] at ht
    have ht0 : t ≠ 0 := (hc_pos.trans_le ht.1).ne'
    exact ((Real.continuousAt_log ht0).continuousWithinAt.pow k).div continuousWithinAt_id ht0
  have hanti := antitoneOn_log_pow_div_Ici_exp k
  have hint_low : (Real.log ((m : ℝ) + 1 + a)) ^ k / ((m : ℝ) + 1 + a) ≤
      ∫ t in ((m : ℝ) + a)..((m : ℝ) + a + 1), (Real.log t) ^ k / t := by
    rw [hswap]
    simpa using intervalIntegral.integral_mono_on hle intervalIntegrable_const hint_f fun t ht ↦
      hanti (hm.trans ht.1) (hm.trans hle) ht.2
  have hint_high : (∫ t in ((m : ℝ) + a)..((m : ℝ) + a + 1), (Real.log t) ^ k / t) ≤
      (Real.log ((m : ℝ) + a)) ^ k / ((m : ℝ) + a) := by
    simpa using intervalIntegral.integral_mono_on hle hint_f intervalIntegrable_const fun t ht ↦
      hanti hm (hm.trans ht.1) ht.1
  rw [hdiff]; exact ⟨by linarith, by linarith⟩

private lemma hurwitzStieltjesSeq_sub_bounds (k : ℕ) {a : ℝ} (ha : 0 < a) {m M : ℕ}
    (hm : Real.exp k ≤ m + a) (hmM : m ≤ M) :
    hurwitzStieltjesSeq k a m - (Real.log (m + a)) ^ k / (m + a) +
      (Real.log (M + a)) ^ k / (M + a) ≤ hurwitzStieltjesSeq k a M ∧
    hurwitzStieltjesSeq k a M ≤ hurwitzStieltjesSeq k a m := by
  obtain ⟨d, rfl⟩ : ∃ d, M = m + d := ⟨M - m, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    obtain ⟨ih_low, ih_high⟩ := ih (by omega)
    have hmd : Real.exp k ≤ ((m + d : ℕ) : ℝ) + a := hm.trans (by push_cast; linarith)
    obtain ⟨hstep_low, hstep_high⟩ := hurwitzStieltjesSeq_succ_sub_bounds k ha hmd
    have hcast : (((m + d + 1 : ℕ) : ℝ) + a) = ((m + d : ℕ) : ℝ) + 1 + a := by push_cast; ring
    rw [hcast]; exact ⟨by linarith, by linarith⟩

private lemma tendsto_log_pow_div_add_atTop (k : ℕ) (a : ℝ) :
    Tendsto (fun m : ℕ ↦ (Real.log ((m : ℝ) + a)) ^ k / ((m : ℝ) + a)) atTop (𝓝 0) :=
  (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero :
    Tendsto (fun x : ℝ ↦ (Real.log x) ^ k / x) atTop (𝓝 0)).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- For every $k \in \mathbb{N}$ and $a > 0$, the Hurwitz–Stieltjes sequence $u_k(a; m)$ converges
as $m \to \infty$ to `PaperLib.Real.hurwitzStieltjes k a`. -/
theorem tendsto_hurwitzStieltjesSeq (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (hurwitzStieltjesSeq k a) atTop (𝓝 (hurwitzStieltjes k a)) := by
  let m₀ : ℕ := Nat.ceil (Real.exp k)
  have hm₀ : Real.exp k ≤ (m₀ : ℝ) + a := by linarith [Nat.le_ceil (Real.exp k)]
  let v : ℕ → ℝ := fun n ↦ hurwitzStieltjesSeq k a (n + m₀)
  have hv_anti : Antitone v := antitone_nat_of_succ_le fun n ↦ by
    have hn : Real.exp k ≤ ((n + m₀ : ℕ) : ℝ) + a := hm₀.trans (by push_cast; linarith)
    have hstep := (hurwitzStieltjesSeq_succ_sub_bounds k ha hn).2
    dsimp only [v]
    rw [show n + 1 + m₀ = (n + m₀) + 1 by omega]
    linarith
  have hv_bdd : BddBelow (Set.range v) := by
    refine ⟨hurwitzStieltjesSeq k a m₀ - (Real.log ((m₀ : ℝ) + a)) ^ k / ((m₀ : ℝ) + a), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hlow := (hurwitzStieltjesSeq_sub_bounds k ha hm₀ (Nat.le_add_left m₀ n)).1
    have h1 : 1 ≤ ((n + m₀ : ℕ) : ℝ) + a :=
      (Real.one_le_exp (Nat.cast_nonneg k)).trans (hm₀.trans (by push_cast; linarith))
    have hnn : 0 ≤ (Real.log (((n + m₀ : ℕ) : ℝ) + a)) ^ k / (((n + m₀ : ℕ) : ℝ) + a) :=
      div_nonneg (pow_nonneg (Real.log_nonneg h1) k) (by linarith)
    dsimp only [v]; linarith
  have hu_tend : Tendsto (hurwitzStieltjesSeq k a) atTop (𝓝 (⨅ n, v n)) :=
    (tendsto_add_atTop_iff_nat m₀).mp (tendsto_atTop_ciInf hv_anti hv_bdd)
  simpa only [hurwitzStieltjes_def, ha, ↓reduceIte, hu_tend.limUnder_eq] using hu_tend

/-- Explicit Hurwitz–Stieltjes tail bound: whenever $a > 0$ and $m + a \ge e^k$,
$0 \le u_k(a; m) - \gamma_k(a) \le \frac{(\log(m + a))^k}{m + a}$. -/
theorem hurwitzStieltjesSeq_sub_hurwitzStieltjes_bounds (k : ℕ) {a : ℝ} (ha : 0 < a) {m : ℕ}
    (hm : Real.exp k ≤ m + a) :
    0 ≤ hurwitzStieltjesSeq k a m - hurwitzStieltjes k a ∧
      hurwitzStieltjesSeq k a m - hurwitzStieltjes k a ≤ (Real.log (m + a)) ^ k / (m + a) := by
  have hupper : hurwitzStieltjes k a ≤ hurwitzStieltjesSeq k a m := by
    refine le_of_tendsto (tendsto_hurwitzStieltjesSeq k ha) ?_
    filter_upwards [eventually_ge_atTop m] with M hmM
    exact (hurwitzStieltjesSeq_sub_bounds k ha hm hmM).2
  have htend_low : Tendsto (fun M : ℕ ↦
      hurwitzStieltjesSeq k a m - (Real.log (m + a)) ^ k / (m + a) +
        (Real.log (M + a)) ^ k / (M + a)) atTop
      (𝓝 (hurwitzStieltjesSeq k a m - (Real.log (m + a)) ^ k / (m + a) + 0)) :=
    tendsto_const_nhds.add (tendsto_log_pow_div_add_atTop k a)
  rw [add_zero] at htend_low
  have hlower : hurwitzStieltjesSeq k a m - (Real.log (m + a)) ^ k / (m + a) ≤
      hurwitzStieltjes k a := by
    refine le_of_tendsto_of_tendsto htend_low (tendsto_hurwitzStieltjesSeq k ha) ?_
    filter_upwards [eventually_ge_atTop m] with M hmM
    exact (hurwitzStieltjesSeq_sub_bounds k ha hm hmM).1
  exact ⟨by linarith, by linarith⟩

/-- For every $k \in \mathbb{N}$, the classical Stieltjes discrepancy sequence $u_k(m)$ converges
as $m \to \infty$ to `PaperLib.Real.stieltjes k`. -/
theorem tendsto_stieltjesSeq (k : ℕ) :
    Tendsto (stieltjesSeq k) atTop (𝓝 (stieltjes k)) := by
  have h1 : Tendsto (fun m : ℕ ↦ stieltjesSeq k (m + 1)) atTop (𝓝 (hurwitzStieltjes k 1)) :=
    (tendsto_hurwitzStieltjesSeq k zero_lt_one).congr (hurwitzStieltjesSeq_one k)
  have h0 : Tendsto (stieltjesSeq k) atTop (𝓝 (hurwitzStieltjes k 1)) :=
    (tendsto_add_atTop_iff_nat 1).mp h1
  rwa [stieltjes_def, h0.limUnder_eq]

/-- Specialization of `PaperLib.Real.hurwitzStieltjes` at $a = 1$: $\gamma_k(1) = \gamma_k$. -/
@[simp, grind =]
theorem hurwitzStieltjes_one (k : ℕ) :
    hurwitzStieltjes k 1 = stieltjes k :=
  tendsto_nhds_unique
    ((tendsto_hurwitzStieltjesSeq k zero_lt_one).congr (hurwitzStieltjesSeq_one k))
    ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_stieltjesSeq k))

/-- At $k = 0$, the zeroth Stieltjes constant equals the Euler–Mascheroni constant:
$\gamma_0 = \gamma$. -/
@[simp, grind =]
theorem stieltjes_zero : stieltjes 0 = eulerMascheroniConstant := by
  have heq : stieltjesSeq 0 =ᶠ[atTop] fun m : ℕ ↦ (harmonic m : ℝ) - Real.log m := by
    filter_upwards [eventually_ge_atTop 1] with m _
    simp only [stieltjesSeq_def, pow_zero, zero_add, pow_one, Nat.cast_zero, div_one,
      sum_Icc_one_div_eq_harmonic]
  exact tendsto_nhds_unique (tendsto_stieltjesSeq 0) (tendsto_harmonic_sub_log.congr' heq.symm)

/-- At $k = 1$, `PaperLib.Real.stieltjes 1` coincides with `Real.firstStieltjesConstant`. -/
theorem stieltjes_one_eq_firstStieltjesConstant :
    stieltjes 1 = firstStieltjesConstant := by
  have heq : stieltjesSeq 1 = weightedLogHarmonicDiscrepancy := by
    ext m
    simp only [stieltjesSeq_def, weightedLogHarmonicDiscrepancy_def, pow_one]
    norm_num
  rw [stieltjes_def, firstStieltjesConstant_def, heq]

/-- Unit shift identity for Hurwitz–Stieltjes constants ($a > 0$):
$\gamma_k(a + 1) = \gamma_k(a) - \frac{(\log a)^k}{a}$. -/
theorem hurwitzStieltjes_add_one (k : ℕ) {a : ℝ} (ha : 0 < a) :
    hurwitzStieltjes k (a + 1) = hurwitzStieltjes k a - (Real.log a) ^ k / a := by
  have hseq : ∀ m : ℕ, hurwitzStieltjesSeq k (a + 1) m =
      hurwitzStieltjesSeq k a (m + 1) - (Real.log a) ^ k / a := fun m ↦ by
    have hrhs : hurwitzStieltjesSeq k a (m + 1) =
        (∑ i ∈ Finset.range (m + 1), (Real.log ((i : ℝ) + 1 + a)) ^ k / ((i : ℝ) + 1 + a)) +
          (Real.log a) ^ k / a - (Real.log ((m : ℝ) + 1 + a)) ^ (k + 1) / (k + 1) := by
      rw [hurwitzStieltjesSeq_def, Finset.sum_range_succ']
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add]
    rw [hurwitzStieltjesSeq_def, hrhs]
    have hsum : (∑ i ∈ Finset.range (m + 1),
          (Real.log ((i : ℝ) + (a + 1))) ^ k / ((i : ℝ) + (a + 1))) =
        ∑ i ∈ Finset.range (m + 1), (Real.log ((i : ℝ) + 1 + a)) ^ k / ((i : ℝ) + 1 + a) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [show (i : ℝ) + (a + 1) = (i : ℝ) + 1 + a by ring]
    rw [hsum, show (m : ℝ) + (a + 1) = (m : ℝ) + 1 + a by ring]; ring
  exact tendsto_nhds_unique ((tendsto_hurwitzStieltjesSeq k (by linarith)).congr hseq)
    (((tendsto_add_atTop_iff_nat 1).mpr (tendsto_hurwitzStieltjesSeq k ha)).sub tendsto_const_nhds)

/-- Iterated integer shift identity for Hurwitz–Stieltjes constants ($a > 0$, $n \in \mathbb{N}$):
$\gamma_k(a + n) = \gamma_k(a) - \sum_{j=0}^{n-1} \frac{(\log(j + a))^k}{j + a}$. -/
theorem hurwitzStieltjes_add_natCast (k : ℕ) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    hurwitzStieltjes k (a + n) =
      hurwitzStieltjes k a - ∑ j ∈ Finset.range n, (Real.log (j + a)) ^ k / (j + a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hurwitzStieltjes_add_one k (by positivity), ih,
      Finset.sum_range_succ, add_comm a (n : ℝ)]; ring

end Real

/-! ### Fractional-Part Integral Representations on `0 < s.re` -/

section SharedEntireHelpers

private lemma differentiable_ofReal_cpow_neg_global {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun z : ℂ ↦ (x : ℂ) ^ (-z)) := by
  have hne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  simp_rw [Complex.cpow_def_of_ne_zero hne]
  exact (differentiable_id.neg.const_mul _).cexp

private lemma differentiable_sum_ofReal_add_cpow_neg {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Differentiable ℂ (fun z : ℂ ↦ ∑ k ∈ Finset.range m, (((k : ℝ) + a : ℝ) : ℂ) ^ (-z)) :=
  fun z ↦ DifferentiableAt.fun_sum fun k _ ↦
    differentiable_ofReal_cpow_neg_global (by positivity) z

private lemma sub_ceil_sub_one_mem_Ioc {a : ℝ} (ha : 0 < a) :
    a - (Nat.ceil (a - 1) : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by
  refine ⟨?_, by linarith [Nat.le_ceil (a - 1)]⟩
  by_cases hle : a ≤ 1
  · simp [Nat.ceil_eq_zero.mpr (by linarith : a - 1 ≤ 0), ha]
  · push Not at hle
    linarith [Nat.ceil_lt_add_one (show 0 ≤ a - 1 by linarith)]

end SharedEntireHelpers

namespace HurwitzZeta

private lemma aestronglyMeasurable_fract_div_add_cpow {a : ℝ} (ha : 0 < a) (N : ℕ) (s : ℂ) :
    AEStronglyMeasurable
      (fun x : ℝ ↦ ((Int.fract x : ℝ) : ℂ) / ((x + a : ℝ) : ℂ) ^ (s + 1))
      (volume.restrict (Set.Ioi (N : ℝ))) := by
  have hm_num : Measurable (fun x : ℝ ↦ ((Int.fract x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp measurable_fract
  have hc_den : ContinuousOn (fun x : ℝ ↦ (((x + a : ℝ) : ℂ) ^ (s + 1))⁻¹) (Set.Ioi (N : ℝ)) := by
    intro x hx
    have hpos : 0 < x + a := by linarith [Set.mem_Ioi.mp hx, Nat.cast_nonneg (α := ℝ) N]
    have hslit : ((x + a : ℝ) : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hpos
    have hne : ((x + a : ℝ) : ℂ) ^ (s + 1) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne')]
      exact Complex.exp_ne_zero _
    exact ((((Complex.continuous_ofReal.comp (continuous_id.add continuous_const)).continuousAt
      ).cpow continuousAt_const hslit).inv₀ hne).continuousWithinAt
  have hmul : AEStronglyMeasurable
      ((fun x : ℝ ↦ ((Int.fract x : ℝ) : ℂ)) * fun x : ℝ ↦ (((x + a : ℝ) : ℂ) ^ (s + 1))⁻¹)
      (volume.restrict (Set.Ioi (N : ℝ))) :=
    hm_num.aestronglyMeasurable.mul (hc_den.aestronglyMeasurable measurableSet_Ioi)
  exact hmul.congr (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)

private lemma integrableOn_add_rpow_Ioi {a : ℝ} (ha : 0 < a) (N : ℕ) {p : ℝ} (hp : p < -1) :
    IntegrableOn (fun x : ℝ ↦ (x + a) ^ p) (Set.Ioi (N : ℝ)) ∧
      (∫ x in Set.Ioi (N : ℝ), (x + a) ^ p) = -(N + a) ^ (p + 1) / (p + 1) := by
  have hc : 0 < (N : ℝ) + a := by positivity
  have hmp : MeasurePreserving (· + a) volume volume := measurePreserving_add_right volume a
  have hpre : (· + a) ⁻¹' Set.Ioi ((N : ℝ) + a) = Set.Ioi (N : ℝ) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioi, add_lt_add_iff_right]
  have hint_shift : IntegrableOn (fun u : ℝ ↦ u ^ p) (Set.Ioi ((N : ℝ) + a)) :=
    integrableOn_Ioi_rpow_of_lt hp hc
  have hint : IntegrableOn (fun x : ℝ ↦ (x + a) ^ p) (Set.Ioi (N : ℝ)) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.addRight a).measurableEmbedding).mpr
      hint_shift
  have heval : (∫ x in Set.Ioi (N : ℝ), (x + a) ^ p) =
      ∫ u in Set.Ioi ((N : ℝ) + a), u ^ p := by
    rw [← hpre]
    exact hmp.setIntegral_preimage_emb (MeasurableEquiv.addRight a).measurableEmbedding
      (fun u : ℝ ↦ u ^ p) (Set.Ioi ((N : ℝ) + a))
  exact ⟨hint, heval.trans (integral_Ioi_rpow_of_lt hp hc)⟩

/-- For every $a > 0$, $N \in \mathbb{N}$, and $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 0$, the
fractional-part integrand $x \mapsto \{x\} / (x + a)^{s + 1}$ is integrable on $(N, \infty)$. -/
theorem integrableOn_fract_div_add_cpow {a : ℝ} (ha : 0 < a) (N : ℕ) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ ↦ ↑(Int.fract x) / ((x + a : ℝ) : ℂ) ^ (s + 1))
      (Set.Ioi (N : ℝ)) := by
  have hdom := (integrableOn_add_rpow_Ioi ha N (p := -(s.re + 1)) (by linarith)).1
  refine Integrable.mono' hdom (aestronglyMeasurable_fract_div_add_cpow ha N s) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hpos : 0 < x + a := by linarith [Set.mem_Ioi.mp hx, Nat.cast_nonneg (α := ℝ) N]
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg x),
    Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.add_re, Complex.one_re,
    Real.rpow_neg hpos.le, ← one_div]
  exact div_le_div_of_nonneg_right (Int.fract_lt_one x).le (Real.rpow_nonneg hpos.le _)

/-- Explicit norm bound $\left\|\int_N^\infty \frac{\{x\}}{(x + a)^{s + 1}}\,\mathrm{d}x\right\|
\le \frac{(N + a)^{-\mathrm{Re}(s)}}{\mathrm{Re}(s)}$ for $a > 0$ and $\mathrm{Re}(s) > 0$. -/
theorem norm_integral_fract_div_add_cpow_le {a : ℝ} (ha : 0 < a) (N : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    ‖∫ x in Set.Ioi (N : ℝ), ↑(Int.fract x) / ((x + a : ℝ) : ℂ) ^ (s + 1)‖ ≤
      (N + a) ^ (-s.re) / s.re := by
  obtain ⟨hdom_int, hdom_eval⟩ :=
    integrableOn_add_rpow_Ioi ha N (p := -(s.re + 1)) (by linarith)
  calc ‖∫ x in Set.Ioi (N : ℝ), ↑(Int.fract x) / ((x + a : ℝ) : ℂ) ^ (s + 1)‖
    _ ≤ ∫ x in Set.Ioi (N : ℝ), ‖(↑(Int.fract x) : ℂ) / ((x + a : ℝ) : ℂ) ^ (s + 1)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x in Set.Ioi (N : ℝ), (x + a) ^ (-(s.re + 1)) := by
      refine setIntegral_mono_on (integrableOn_fract_div_add_cpow ha N hs).norm hdom_int
        measurableSet_Ioi fun x hx ↦ ?_
      have hpos : 0 < x + a := by linarith [Set.mem_Ioi.mp hx, Nat.cast_nonneg (α := ℝ) N]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg x),
        Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.add_re, Complex.one_re,
        Real.rpow_neg hpos.le, ← one_div]
      exact div_le_div_of_nonneg_right (Int.fract_lt_one x).le (Real.rpow_nonneg hpos.le _)
    _ = (N + a) ^ (-s.re) / s.re := by
      rw [hdom_eval, show -(s.re + 1) + 1 = -s.re by ring]; field_simp [hs.ne']

private lemma iUnion_Ioc_nat_add_eq_Ioi (N : ℕ) :
    (⋃ m : ℕ, Set.Ioc ((N + m : ℕ) : ℝ) ((N + m + 1 : ℕ) : ℝ)) = Set.Ioi (N : ℝ) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
  constructor
  · rintro ⟨m, hm1, _⟩
    exact lt_of_le_of_lt (by exact_mod_cast Nat.le_add_right N m) hm1
  · intro hx
    have hceil_pos : 0 < ⌈x - (N : ℝ)⌉₊ := Nat.ceil_pos.mpr (sub_pos.mpr hx)
    refine ⟨⌈x - (N : ℝ)⌉₊ - 1, ?_, ?_⟩
    · by_contra hle
      push Not at hle
      have h1 : x - (N : ℝ) ≤ ((⌈x - (N : ℝ)⌉₊ - 1 : ℕ) : ℝ) := by push_cast at hle ⊢; linarith
      have h2 : ⌈x - (N : ℝ)⌉₊ ≤ ⌈x - (N : ℝ)⌉₊ - 1 := Nat.ceil_le.mpr h1
      omega
    · have h1 : x - (N : ℝ) ≤ (⌈x - (N : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      rw [show N + (⌈x - (N : ℝ)⌉₊ - 1) + 1 = N + ⌈x - (N : ℝ)⌉₊ by omega]
      push_cast; linarith

private lemma hasSum_unitInterval_fract_div_add_cpow {a : ℝ} (ha : 0 < a) (N : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    HasSum (fun m : ℕ ↦ ∫ x in ((N + m : ℕ) : ℝ)..((N + m + 1 : ℕ) : ℝ),
        ((x - (N + m : ℕ) : ℝ) : ℂ) / ((x + a : ℝ) : ℂ) ^ (s + 1))
      (∫ x in Set.Ioi (N : ℝ), ↑(Int.fract x) / ((x + a : ℝ) : ℂ) ^ (s + 1)) := by
  have hdisj : Pairwise (Function.onFun Disjoint fun m : ℕ ↦
      Set.Ioc ((N + m : ℕ) : ℝ) ((N + m + 1 : ℕ) : ℝ)) := by
    intro m n hmn
    change Disjoint (Set.Ioc ((N + m : ℕ) : ℝ) ((N + m + 1 : ℕ) : ℝ))
      (Set.Ioc ((N + n : ℕ) : ℝ) ((N + n + 1 : ℕ) : ℝ))
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · refine Set.disjoint_left.mpr fun x hxm hxn ↦ ?_
      have hle : ((N + m + 1 : ℕ) : ℝ) ≤ ((N + n : ℕ) : ℝ) := by exact_mod_cast (by omega)
      linarith [hxm.2, hxn.1]
    · refine Set.disjoint_left.mpr fun x hxm hxn ↦ ?_
      have hle : ((N + n + 1 : ℕ) : ℝ) ≤ ((N + m : ℕ) : ℝ) := by exact_mod_cast (by omega)
      linarith [hxn.2, hxm.1]
  have hint := integrableOn_fract_div_add_cpow ha N hs
  rw [← iUnion_Ioc_nat_add_eq_Ioi N] at hint ⊢
  refine (hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj hint).congr_fun fun m ↦ ?_
  have hle : ((N + m : ℕ) : ℝ) ≤ ((N + m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
  rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hfl : ⌊x⌋ = ((N + m : ℕ) : ℤ) := Int.floor_eq_iff.mpr
    ⟨by exact_mod_cast hx.1.le, by push_cast at hx ⊢; linarith [hx.2]⟩
  simp only [Int.fract, hfl, Int.cast_natCast]

private lemma differentiable_unitInterval_fract_term {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Differentiable ℂ (fun s : ℂ ↦ ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ),
      ((x - (k : ℝ) : ℝ) : ℂ) / ((x + a : ℝ) : ℂ) ^ (s + 1)) := by
  intro s₀
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  let F : ℂ → ℝ → ℂ := fun z x ↦ ((x - (k : ℝ) : ℝ) : ℂ) * ((x + a : ℝ) : ℂ) ^ (-(z + 1))
  let F' : ℂ → ℝ → ℂ := fun z x ↦
    -((x - (k : ℝ) : ℝ) : ℂ) * (Real.log (x + a) : ℂ) * ((x + a : ℝ) : ℂ) ^ (-(z + 1))
  have hcongr : (fun s : ℂ ↦ ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ),
      ((x - (k : ℝ) : ℝ) : ℂ) / ((x + a : ℝ) : ℂ) ^ (s + 1)) =
      fun s : ℂ ↦ ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), F s x := by
    ext s; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [F]; rw [Complex.cpow_neg, div_eq_mul_inv]
  rw [hcongr]
  have hcontF : ∀ z : ℂ, ContinuousOn (F z) (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := fun z x hx ↦ by
    rw [Set.uIcc_of_le hle] at hx
    have hpos : 0 < x + a := by linarith [hx.1]
    have hslit : ((x + a : ℝ) : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hpos
    exact (((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousAt).mul
      (((Complex.continuous_ofReal.comp (continuous_id.add continuous_const)).continuousAt).cpow
        continuousAt_const hslit)).continuousWithinAt
  have hcontF' : ContinuousOn (F' s₀) (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := fun x hx ↦ by
    rw [Set.uIcc_of_le hle] at hx
    have hpos : 0 < x + a := by linarith [hx.1]
    have hslit : ((x + a : ℝ) : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hpos
    have hc1 : ContinuousAt (fun y : ℝ ↦ -((y - (k : ℝ) : ℝ) : ℂ)) x :=
      ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).neg).continuousAt
    have hlog_at : ContinuousAt (fun y : ℝ ↦ Real.log (y + a)) x :=
      ContinuousAt.comp (g := Real.log) (f := fun y : ℝ ↦ y + a)
        (Real.continuousAt_log hpos.ne') (continuousAt_id.add continuousAt_const)
    have hc2 : ContinuousAt (fun y : ℝ ↦ (Real.log (y + a) : ℂ)) x :=
      Complex.continuous_ofReal.continuousAt.comp hlog_at
    have hc3 : ContinuousAt (fun y : ℝ ↦ ((y + a : ℝ) : ℂ) ^ (-(s₀ + 1))) x :=
      ((Complex.continuous_ofReal.comp (continuous_id.add continuous_const)).continuousAt).cpow
        continuousAt_const hslit
    exact ((hc1.mul hc2).mul hc3).continuousWithinAt
  have hmeas : ∀ᶠ z : ℂ in 𝓝 s₀,
      AEStronglyMeasurable (F z) (volume.restrict (Set.uIoc (k : ℝ) ((k + 1 : ℕ) : ℝ))) :=
    Eventually.of_forall fun z ↦
      ((hcontF z).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hint0 : IntervalIntegrable (F s₀) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
    (hcontF s₀).intervalIntegrable
  have hmeas' : AEStronglyMeasurable (F' s₀)
      (volume.restrict (Set.uIoc (k : ℝ) ((k + 1 : ℕ) : ℝ))) :=
    (hcontF'.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  let K : Set (ℂ × ℝ) := Metric.closedBall s₀ 1 ×ˢ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)
  have hK_compact : IsCompact K := (ProperSpace.isCompact_closedBall s₀ 1).prod isCompact_Icc
  have hK_nonempty : K.Nonempty :=
    ⟨(s₀, k), Metric.mem_closedBall_self zero_le_one, ⟨le_rfl, hle⟩⟩
  have hK_cont : ContinuousOn (fun p : ℂ × ℝ ↦ ‖F' p.1 p.2‖) K := by
    intro p hp
    have hpos : 0 < p.2 + a := by linarith [hp.2.1]
    have hslit : ((p.2 + a : ℝ) : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hpos
    have hc1 : ContinuousAt (fun q : ℂ × ℝ ↦ -((q.2 - (k : ℝ) : ℝ) : ℂ)) p :=
      ((Complex.continuous_ofReal.comp (continuous_snd.sub continuous_const)).neg).continuousAt
    have hlog_at : ContinuousAt (fun q : ℂ × ℝ ↦ Real.log (q.2 + a)) p :=
      ContinuousAt.comp (g := Real.log) (f := fun q : ℂ × ℝ ↦ q.2 + a)
        (Real.continuousAt_log hpos.ne') (continuous_snd.continuousAt.add continuousAt_const)
    have hc2 : ContinuousAt (fun q : ℂ × ℝ ↦ (Real.log (q.2 + a) : ℂ)) p :=
      Complex.continuous_ofReal.continuousAt.comp hlog_at
    have hc3 : ContinuousAt (fun q : ℂ × ℝ ↦ ((q.2 + a : ℝ) : ℂ) ^ (-(q.1 + 1))) p :=
      ((Complex.continuous_ofReal.comp (continuous_snd.add continuous_const)).continuousAt).cpow
        (((continuous_fst.add continuous_const).neg).continuousAt) hslit
    exact (((hc1.mul hc2).mul hc3).norm).continuousWithinAt
  obtain ⟨p_max, _, hp_max⟩ := hK_compact.exists_isMaxOn hK_nonempty hK_cont
  set B : ℝ := ‖F' p_max.1 p_max.2‖
  have hbound : ∀ᵐ x : ℝ, x ∈ Set.uIoc (k : ℝ) ((k + 1 : ℕ) : ℝ) →
      ∀ z ∈ Metric.ball s₀ 1, ‖F' z x‖ ≤ (fun _ : ℝ ↦ B) x := by
    refine Eventually.of_forall fun x hx z hz ↦ ?_
    rw [Set.uIoc_of_le hle] at hx
    have hmem : (z, x) ∈ K := ⟨Metric.ball_subset_closedBall hz, Set.Ioc_subset_Icc_self hx⟩
    exact hp_max hmem
  have hdiff : ∀ᵐ x : ℝ, x ∈ Set.uIoc (k : ℝ) ((k + 1 : ℕ) : ℝ) →
      ∀ z ∈ Metric.ball s₀ 1, HasDerivAt (fun w : ℂ ↦ F w x) (F' z x) z := by
    refine Eventually.of_forall fun x hx z _ ↦ ?_
    rw [Set.uIoc_of_le hle] at hx
    have hpos : 0 < x + a := by linarith [hx.1]
    have hne : ((x + a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hexp_eq : (fun w : ℂ ↦ ((x + a : ℝ) : ℂ) ^ (-(w + 1))) =
        fun w : ℂ ↦ Complex.exp (Complex.log ((x + a : ℝ) : ℂ) * -(w + 1)) := by
      ext w; exact Complex.cpow_def_of_ne_zero hne _
    have hd_exp : HasDerivAt (fun w : ℂ ↦ ((x + a : ℝ) : ℂ) ^ (-(w + 1)))
        (((x + a : ℝ) : ℂ) ^ (-(z + 1)) * -(Real.log (x + a) : ℂ)) z := by
      rw [hexp_eq]
      have hd1 : HasDerivAt (fun w : ℂ ↦ Complex.log ((x + a : ℝ) : ℂ) * -(w + 1))
          (Complex.log ((x + a : ℝ) : ℂ) * -(1 + 0)) z :=
        (((hasDerivAt_id z).add (hasDerivAt_const z 1)).neg).const_mul _
      refine hd1.cexp.congr_deriv ?_
      rw [Complex.cpow_def_of_ne_zero hne, Complex.ofReal_log hpos.le]; ring
    refine (hd_exp.const_mul ((x - (k : ℝ) : ℝ) : ℂ)).congr_deriv ?_
    dsimp only [F']; ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s₀ zero_lt_one) hmeas hint0 hmeas' hbound intervalIntegrable_const
    hdiff).2.differentiableAt

/-- For every $a > 0$ and $N \in \mathbb{N}$, the improper integral
$s \mapsto \int_N^\infty \frac{\{x\}}{(x + a)^{s + 1}}\,\mathrm{d}x$ is complex differentiable on
the open right half-plane $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\}$. -/
theorem differentiableOn_integral_fract_div_add_cpow {a : ℝ} (ha : 0 < a) (N : ℕ) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ ∫ x in Set.Ioi (N : ℝ), ↑(Int.fract x) / ((x + a : ℝ) : ℂ) ^ (s + 1))
      {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀' : 0 < s₀.re := hs₀
  let σ₀ : ℝ := s₀.re / 2
  let σ₁ : ℝ := s₀.re + 1
  let U : Set ℂ := {s : ℂ | σ₀ < s.re ∧ s.re < σ₁}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hs₀U : s₀ ∈ U := ⟨by dsimp only [σ₀]; linarith, by dsimp only [σ₁]; linarith⟩
  have hσ₀ : 0 < σ₀ := by dsimp only [σ₀]; linarith
  have hσ₁ : 0 < σ₁ := by dsimp only [σ₁]; linarith
  let u : ℕ → ℝ := fun m ↦ max ((((N + m : ℕ) : ℝ) + a) ^ (-(σ₀ + 1)))
    ((((N + m : ℕ) : ℝ) + a) ^ (-(σ₁ + 1)))
  have hu_part : ∀ {σ : ℝ}, 0 < σ →
      Summable (fun m : ℕ ↦ (((N + m : ℕ) : ℝ) + a) ^ (-(σ + 1))) := by
    intro σ hσ
    have hbase : Summable (fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℝ) ^ (σ + 1)) :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr (by linarith))
    refine (summable_nat_add_iff 1).mp <| Summable.of_nonneg_of_le
      (fun m ↦ Real.rpow_nonneg (by positivity) _) (fun m ↦ ?_) hbase
    have hm1 : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [Real.rpow_neg (by positivity), one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos hm1 _)
      (Real.rpow_le_rpow hm1.le (by push_cast; linarith) (by linarith))
  have hu : Summable u :=
    Summable.of_nonneg_of_le
      (fun m ↦ le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _))
      (fun m ↦ max_le_add_of_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (by positivity) _))
      ((hu_part hσ₀).add (hu_part hσ₁))
  let f : ℕ → ℂ → ℂ := fun m s ↦ ∫ x in ((N + m : ℕ) : ℝ)..((N + m + 1 : ℕ) : ℝ),
    ((x - (N + m : ℕ) : ℝ) : ℂ) / ((x + a : ℝ) : ℂ) ^ (s + 1)
  have hf_diff : ∀ m : ℕ, DifferentiableOn ℂ (f m) U := fun m ↦
    (differentiable_unitInterval_fract_term ha (N + m)).differentiableOn
  have hbound : ∀ (m : ℕ) (s : ℂ), s ∈ U → ‖f m s‖ ≤ u m := fun m s hsU ↦ by
    have hle : ((N + m : ℕ) : ℝ) ≤ ((N + m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    have hsre : 0 < s.re := hσ₀.trans hsU.1
    have hc_pos : 0 < ((N + m : ℕ) : ℝ) + a := by positivity
    have h1 : ‖f m s‖ ≤ ∫ x in ((N + m : ℕ) : ℝ)..((N + m + 1 : ℕ) : ℝ),
        ‖((x - (N + m : ℕ) : ℝ) : ℂ) / ((x + a : ℝ) : ℂ) ^ (s + 1)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hle
    have hcont : ContinuousOn
        (fun x : ℝ ↦ ‖((x - (N + m : ℕ) : ℝ) : ℂ) / ((x + a : ℝ) : ℂ) ^ (s + 1)‖)
        (Set.uIcc ((N + m : ℕ) : ℝ) ((N + m + 1 : ℕ) : ℝ)) := by
      intro x hx
      rw [Set.uIcc_of_le hle] at hx
      have hpos : 0 < x + a := by linarith [hx.1]
      have hslit : ((x + a : ℝ) : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hpos
      have hne : ((x + a : ℝ) : ℂ) ^ (s + 1) ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne')]
        exact Complex.exp_ne_zero _
      exact (((((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousAt
        ).div (((Complex.continuous_ofReal.comp (continuous_id.add continuous_const)).continuousAt
          ).cpow continuousAt_const hslit) hne).norm)).continuousWithinAt
    have h2 : (∫ x in ((N + m : ℕ) : ℝ)..((N + m + 1 : ℕ) : ℝ),
        ‖((x - (N + m : ℕ) : ℝ) : ℂ) / ((x + a : ℝ) : ℂ) ^ (s + 1)‖) ≤
        ∫ _ in ((N + m : ℕ) : ℝ)..((N + m + 1 : ℕ) : ℝ),
          (((N + m : ℕ) : ℝ) + a) ^ (-(s.re + 1)) := by
      refine intervalIntegral.integral_mono_on hle hcont.intervalIntegrable intervalIntegrable_const
        fun x hx ↦ ?_
      have hpos : 0 < x + a := by linarith [hx.1, hc_pos]
      have hsub_le : |x - ((N + m : ℕ) : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg (by linarith [hx.1])]
        have hx2 := hx.2; push_cast at hx2 ⊢; linarith
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.add_re, Complex.one_re,
        Real.rpow_neg hc_pos.le, ← one_div]
      exact (div_le_div_of_nonneg_right hsub_le (Real.rpow_nonneg hpos.le _)).trans
        (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hc_pos _)
          (Real.rpow_le_rpow hc_pos.le (by linarith [hx.1]) (by linarith)))
    have h3 : (∫ _ in ((N + m : ℕ) : ℝ)..((N + m + 1 : ℕ) : ℝ),
        (((N + m : ℕ) : ℝ) + a) ^ (-(s.re + 1))) =
        (((N + m : ℕ) : ℝ) + a) ^ (-(s.re + 1)) := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      rw [show ((N + m + 1 : ℕ) : ℝ) - ((N + m : ℕ) : ℝ) = 1 by push_cast; ring, one_mul]
    have h4 : (((N + m : ℕ) : ℝ) + a) ^ (-(s.re + 1)) ≤ u m := by
      rcases le_or_gt 1 (((N + m : ℕ) : ℝ) + a) with hge1 | hlt1
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith [hsU.1]))
          (le_max_left _ _)
      · exact le_trans (Real.rpow_le_rpow_of_exponent_ge hc_pos hlt1.le (by linarith [hsU.2]))
          (le_max_right _ _)
    exact h1.trans (h2.trans (h3.le.trans h4))
  have hdiffU := (Complex.differentiableOn_tsum_of_summable_norm hu hf_diff hU_open hbound).congr
    fun s hsU ↦ (hasSum_unitInterval_fract_div_add_cpow ha N (hσ₀.trans hsU.1)).tsum_eq.symm
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hs₀U)).differentiableWithinAt

private lemma neg_mul_unitInterval_fract_eq {a : ℝ} (ha : 0 < a) (k : ℕ) {s : ℂ}
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    -s * (∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ),
        ((x - (k : ℝ) : ℝ) : ℂ) / ((x + a : ℝ) : ℂ) ^ (s + 1)) =
      1 / ((((k + 1 : ℕ) : ℝ) + a : ℝ) : ℂ) ^ s +
        (((((k + 1 : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (1 - s) - (((k : ℝ) + a : ℝ) : ℂ) ^ (1 - s)) /
          (s - 1) := by
  set c : ℝ := (k : ℝ) + a
  have hc : 0 < c := by positivity
  have hle : c ≤ c + 1 := by linarith
  have h0_not : (0 : ℝ) ∉ Set.uIcc c (c + 1) := by
    rw [Set.uIcc_of_le hle]; intro hm; linarith [hm.1]
  have hshift : (∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ),
      ((x - (k : ℝ) : ℝ) : ℂ) / ((x + a : ℝ) : ℂ) ^ (s + 1)) =
      ∫ u in c..(c + 1), (u : ℂ) ^ (-s) - (c : ℂ) * (u : ℂ) ^ (-(s + 1)) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun u : ℝ ↦ (((u - c : ℝ) : ℂ) / (u : ℂ) ^ (s + 1))) a (a := (k : ℝ))
      (b := ((k + 1 : ℕ) : ℝ))
    have hend : ((k + 1 : ℕ) : ℝ) + a = c + 1 := by dsimp only [c]; push_cast; ring
    simp_rw [show ∀ x : ℝ, (x + a) - c = x - (k : ℝ) from fun x ↦ by dsimp only [c]; ring] at hcomp
    rw [hend] at hcomp
    refine hcomp.trans (intervalIntegral.integral_congr fun u hu ↦ ?_)
    rw [Set.uIcc_of_le hle] at hu
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hc.trans_le hu.1).ne'
    have hcpow_succ : (u : ℂ) ^ (s + 1) = (u : ℂ) ^ s * (u : ℂ) := by
      rw [Complex.cpow_add _ _ hu_ne, Complex.cpow_one]
    push_cast; rw [sub_div, hcpow_succ, Complex.cpow_neg, Complex.cpow_neg, hcpow_succ]
    field_simp [hu_ne]
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) ^ (-s)) volume c (c + 1) :=
    intervalIntegral.intervalIntegrable_cpow (Or.inr h0_not)
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ (c : ℂ) * (u : ℂ) ^ (-(s + 1))) volume c (c + 1) :=
    hint1 |> fun _ ↦ (intervalIntegral.intervalIntegrable_cpow (Or.inr h0_not)).const_mul _
  rw [hshift, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    integral_cpow (Or.inr ⟨fun h ↦ hs1 (by linear_combination -h), h0_not⟩),
    integral_cpow (Or.inr ⟨fun h ↦ hs0 (by linear_combination -h), h0_not⟩)]
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hc1_ne : ((c + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [show -s + 1 = 1 - s by ring, show -(s + 1) + 1 = -s by ring,
    show (((k + 1 : ℕ) : ℝ) + a) = c + 1 by dsimp only [c]; push_cast; ring,
    one_div, ← Complex.cpow_neg ((c + 1 : ℝ) : ℂ) s]
  set A : ℂ := (c : ℂ) ^ (-s); set B : ℂ := ((c + 1 : ℝ) : ℂ) ^ (-s)
  set A₁ : ℂ := (c : ℂ) ^ (1 - s); set B₁ : ℂ := ((c + 1 : ℝ) : ℂ) ^ (1 - s)
  have hA : (c : ℂ) * A = A₁ := by
    dsimp only [A, A₁]; rw [show (1 : ℂ) - s = 1 + (-s) by ring, Complex.cpow_add _ _ hc_ne,
      Complex.cpow_one]
  have hB : (c : ℂ) * B = B₁ - B := by
    have h1 : ((c + 1 : ℝ) : ℂ) * B = B₁ := by
      dsimp only [B, B₁]; rw [show (1 : ℂ) - s = 1 + (-s) by ring, Complex.cpow_add _ _ hc1_ne,
        Complex.cpow_one]
    rw [show ((c + 1 : ℝ) : ℂ) = (c : ℂ) + 1 by push_cast; rfl] at h1
    linear_combination h1
  have hsub1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hsub1' : (1 : ℂ) - s ≠ 0 := fun h ↦ hs1 (by linear_combination -h)
  rw [mul_div_assoc', show (c : ℂ) * (B - A) = B₁ - B - A₁ by linear_combination hB - hA]
  field_simp [hs0, hsub1, hsub1']; ring

private lemma isPreconnected_re_pos_ne_one :
    IsPreconnected {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  let Bgt : Set ℂ := {s : ℂ | 1 < s.re}
  let Bup : Set ℂ := {s : ℂ | 0 < s.re ∧ 0 < s.im}
  let Blt : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 1}
  let Bdn : Set ℂ := {s : ℂ | 0 < s.re ∧ s.im < 0}
  have hBgt : IsPreconnected Bgt := by
    refine Convex.isPreconnected fun x hx y hy u v hu hv huv ↦ ?_
    simp only [Set.mem_ofPred_eq, Bgt, Complex.add_re, Complex.smul_re, smul_eq_mul] at hx hy ⊢
    rcases eq_or_lt_of_le hu with rfl | hu'
    · simp only [zero_mul, zero_add] at huv ⊢; subst huv; simpa using hy
    · nlinarith
  have hBup : IsPreconnected Bup := by
    refine Convex.isPreconnected fun x hx y hy u v hu hv huv ↦ ?_
    simp only [Set.mem_ofPred_eq, Bup, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul] at hx hy ⊢
    rcases eq_or_lt_of_le hu with rfl | hu'
    · simp only [zero_mul, zero_add] at huv ⊢; subst huv; simpa using hy
    · exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  have hBlt : IsPreconnected Blt := by
    refine Convex.isPreconnected fun x hx y hy u v hu hv huv ↦ ?_
    simp only [Set.mem_ofPred_eq, Blt, Complex.add_re, Complex.smul_re, smul_eq_mul] at hx hy ⊢
    rcases eq_or_lt_of_le hu with rfl | hu'
    · simp only [zero_mul, zero_add] at huv ⊢; subst huv; simpa using hy
    · exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  have hBdn : IsPreconnected Bdn := by
    refine Convex.isPreconnected fun x hx y hy u v hu hv huv ↦ ?_
    simp only [Set.mem_ofPred_eq, Bdn, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul] at hx hy ⊢
    rcases eq_or_lt_of_le hu with rfl | hu'
    · simp only [zero_mul, zero_add] at huv ⊢; subst huv; simpa using hy
    · exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  have h12 : IsPreconnected (Bgt ∪ Bup) :=
    hBgt.union' ⟨2 + Complex.I, by simp [Bgt], by simp [Bup]⟩ hBup
  have h123 : IsPreconnected ((Bgt ∪ Bup) ∪ Blt) :=
    h12.union' ⟨(1 / 2 : ℂ) + Complex.I, Or.inr ⟨by norm_num, by simp⟩,
      ⟨by norm_num, by norm_num⟩⟩ hBlt
  have h1234 : IsPreconnected (((Bgt ∪ Bup) ∪ Blt) ∪ Bdn) :=
    h123.union' ⟨2 - Complex.I, Or.inl (Or.inl (by simp [Bgt])), ⟨by simp, by simp⟩⟩ hBdn
  have heq : (((Bgt ∪ Bup) ∪ Blt) ∪ Bdn) = {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
    ext s; simp only [Set.mem_union, Set.mem_ofPred_eq, Bgt, Bup, Blt, Bdn]
    constructor
    · rintro (((hs | ⟨hs1, hs2⟩) | ⟨hs1, hs2⟩) | ⟨hs1, hs2⟩)
      · exact ⟨by linarith, fun h ↦ by simp [h] at hs⟩
      · exact ⟨hs1, fun h ↦ by simp [h] at hs2⟩
      · exact ⟨hs1, fun h ↦ by simp [h] at hs2⟩
      · exact ⟨hs1, fun h ↦ by simp [h] at hs2⟩
    · rintro ⟨hs_re, hs_ne⟩
      rcases lt_trichotomy s.im 0 with him_neg | him_zero | him_pos
      · exact Or.inr ⟨hs_re, him_neg⟩
      · rcases lt_trichotomy s.re 1 with hre_lt | hre_eq | hre_gt
        · exact Or.inl (Or.inr ⟨hs_re, hre_lt⟩)
        · exact absurd (Complex.ext (by simp [hre_eq]) (by simp [him_zero])) hs_ne
        · exact Or.inl (Or.inl (Or.inl hre_gt))
      · exact Or.inl (Or.inl (Or.inr ⟨hs_re, him_pos⟩))
  rwa [heq] at h1234

/-- Fractional-part integral representation of `HurwitzZeta.hurwitzZeta` for $a \in (0, 1]$,
$N \in \mathbb{N}$, and $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 0$ and $s \neq 1$:
$\zeta(s, a) = \sum_{n=0}^N \frac{1}{(n + a)^s} + \frac{(N + a)^{1 - s}}{s - 1} -
s \int_N^\infty \frac{\{x\}}{(x + a)^{s + 1}}\,\mathrm{d}x$. -/
theorem hurwitzZeta_eq_sum_add_div_sub_integral_fract {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (N : ℕ) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s =
      (∑ n ∈ Finset.range (N + 1), 1 / ((n + a : ℝ) : ℂ) ^ s) +
        ((N + a : ℝ) : ℂ) ^ (1 - s) / (s - 1) -
        s * ∫ x in Set.Ioi (N : ℝ), ↑(Int.fract x) / ((x + a : ℝ) : ℂ) ^ (s + 1) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  let g : ℂ → ℂ := fun z ↦
    (∑ n ∈ Finset.range (N + 1), 1 / ((n + a : ℝ) : ℂ) ^ z) +
      ((N + a : ℝ) : ℂ) ^ (1 - z) / (z - 1) -
      z * ∫ x in Set.Ioi (N : ℝ), ↑(Int.fract x) / ((x + a : ℝ) : ℂ) ^ (z + 1)
  have hf_diff : DifferentiableOn ℂ (HurwitzZeta.hurwitzZeta (a : UnitAddCircle)) U :=
    fun z hz ↦ (HurwitzZeta.differentiableAt_hurwitzZeta _ hz.2).differentiableWithinAt
  have hg_diff : DifferentiableOn ℂ g U := by
    intro z hz
    have hsum_d : DifferentiableAt ℂ
        (fun w : ℂ ↦ ∑ n ∈ Finset.range (N + 1), 1 / ((n + a : ℝ) : ℂ) ^ w) z := by
      refine DifferentiableAt.fun_sum fun n _ ↦ ?_
      have heq : (fun w : ℂ ↦ 1 / (((n : ℝ) + a : ℝ) : ℂ) ^ w) =
          fun w : ℂ ↦ (((n : ℝ) + a : ℝ) : ℂ) ^ (-w) := by
        ext w; rw [one_div, Complex.cpow_neg]
      rw [heq]
      exact differentiable_ofReal_cpow_neg_global (by linarith [ha.1, Nat.cast_nonneg (α := ℝ) n]) z
    have hpol_d : DifferentiableAt ℂ
        (fun w : ℂ ↦ (((N : ℝ) + a : ℝ) : ℂ) ^ (1 - w) / (w - 1)) z := by
      have hpos : 0 < (N : ℝ) + a := by linarith [ha.1, Nat.cast_nonneg (α := ℝ) N]
      have hne : (((N : ℝ) + a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      have heq : (fun w : ℂ ↦ (((N : ℝ) + a : ℝ) : ℂ) ^ (1 - w)) =
          fun w : ℂ ↦ Complex.exp (Complex.log (((N : ℝ) + a : ℝ) : ℂ) * (1 - w)) := by
        ext w; exact Complex.cpow_def_of_ne_zero hne _
      have hnum : DifferentiableAt ℂ (fun w : ℂ ↦ (((N : ℝ) + a : ℝ) : ℂ) ^ (1 - w)) z := by
        rw [heq]
        exact (((differentiableAt_const 1).sub differentiableAt_id).const_mul _).cexp
      exact hnum.div (differentiableAt_id.sub (differentiableAt_const 1)) (sub_ne_zero.mpr hz.2)
    have hint_d : DifferentiableAt ℂ
        (fun w : ℂ ↦ ∫ x in Set.Ioi (N : ℝ),
          ↑(Int.fract x) / ((x + a : ℝ) : ℂ) ^ (w + 1)) z :=
      (differentiableOn_integral_fract_div_add_cpow ha.1 N).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz.1)
    exact ((hsum_d.add hpol_d).sub (differentiableAt_id.mul hint_d)).differentiableWithinAt
  have hgt_one : ∀ z : ℂ, 1 < z.re → HurwitzZeta.hurwitzZeta (a : UnitAddCircle) z = g z := by
    intro z hz
    have hz0_re : 0 < z.re := by linarith
    have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
    have hz1 : z ≠ 1 := by rintro rfl; norm_num at hz
    have hdir := (hasSum_nat_add_iff' (N + 1)).mpr (hasSum_hurwitzZeta_Ioc_of_one_lt_re ha hz)
    have hunit := (hasSum_unitInterval_fract_div_add_cpow ha.1 N hz0_re).mul_left (-z)
    have htele : ∀ M : ℕ, (∑ m ∈ Finset.range M, -z *
        (∫ x in ((N + m : ℕ) : ℝ)..((N + m + 1 : ℕ) : ℝ),
          ((x - (N + m : ℕ) : ℝ) : ℂ) / ((x + a : ℝ) : ℂ) ^ (z + 1))) =
        (∑ m ∈ Finset.range M, 1 / (((m + (N + 1) : ℕ) + a : ℝ) : ℂ) ^ z) +
          ((((N + M : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (1 - z) / (z - 1) -
          (((N : ℝ) + a : ℝ) : ℂ) ^ (1 - z) / (z - 1) := by
      intro M; induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih, neg_mul_unitInterval_fract_eq ha.1 (N + M) hz0 hz1,
          Finset.sum_range_succ, show N + M + 1 = M + (N + 1) by omega,
          show N + (M + 1) = M + (N + 1) by omega]
        ring
    have hbdy : Tendsto
        (fun M : ℕ ↦ ((((N + M : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (1 - z) / (z - 1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun M : ℕ ↦ ‖((((N + M : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (1 - z) / (z - 1)‖) =
          fun M : ℕ ↦ (((N + M : ℕ) : ℝ) + a) ^ (-(z.re - 1)) / ‖z - 1‖ := by
        ext M
        have hposM : 0 < ((N + M : ℕ) : ℝ) + a := by
          linarith [ha.1, Nat.cast_nonneg (α := ℝ) (N + M)]
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hposM, Complex.sub_re, Complex.one_re,
          show 1 - z.re = -(z.re - 1) by ring]
      rw [hnorm, show (0 : ℝ) = 0 / ‖z - 1‖ by simp]
      refine Tendsto.div_const ((tendsto_rpow_neg_atTop (by linarith)).comp ?_) _
      exact (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (N : ℝ) + a))).congr fun M ↦ by push_cast; ring
    have hlim_rhs := (hdir.tendsto_sum_nat.add hbdy).sub
      (tendsto_const_nhds (x := (((N : ℝ) + a : ℝ) : ℂ) ^ (1 - z) / (z - 1)))
    have heq_lim := tendsto_nhds_unique (hunit.tendsto_sum_nat.congr htele) hlim_rhs
    dsimp only [g]; linear_combination -heq_lim
  exact (hf_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
    (hg_diff.analyticOnNhd hU_open) isPreconnected_re_pos_ne_one (by simp [U] : (2 : ℂ) ∈ U)
    (eventuallyEq_of_mem
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp : 1 < (2 : ℂ).re))
      hgt_one) ⟨hs, hs1⟩

private lemma integral_fract_div_add_cpow_shift_nat (a : ℝ) (N m : ℕ) (s : ℂ) :
    (∫ u in Set.Ioi (((N + m : ℕ) : ℝ)), ↑(Int.fract u) / ((u + a : ℝ) : ℂ) ^ (s + 1)) =
      ∫ x in Set.Ioi (N : ℝ), ↑(Int.fract x) / ((x + (a + m) : ℝ) : ℂ) ^ (s + 1) := by
  have hmp : MeasurePreserving (· + (m : ℝ)) volume volume :=
    measurePreserving_add_right volume (m : ℝ)
  have hpre : (· + (m : ℝ)) ⁻¹' Set.Ioi (((N + m : ℕ) : ℝ)) = Set.Ioi (N : ℝ) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioi]; push_cast
    exact add_lt_add_iff_right (m : ℝ)
  have hcomp := hmp.setIntegral_preimage_emb (MeasurableEquiv.addRight (m : ℝ)).measurableEmbedding
    (fun u : ℝ ↦ (↑(Int.fract u) : ℂ) / ((u + a : ℝ) : ℂ) ^ (s + 1))
    (Set.Ioi (((N + m : ℕ) : ℝ)))
  rw [hpre] at hcomp
  refine hcomp.symm.trans (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_)
  rw [Int.fract_add_natCast x m, show x + (m : ℝ) + a = x + (a + (m : ℝ)) by ring]

end HurwitzZeta

namespace Complex

/-- Fractional-part integral representation of `riemannZeta` on
$\{s \in \mathbb{C} : \mathrm{Re}(s) > 0 \wedge s \neq 1\}$:
$\zeta(s) = \frac{s}{s - 1} - s \int_1^\infty \frac{\{x\}}{x^{s + 1}}\,\mathrm{d}x$. -/
theorem riemannZeta_eq_div_sub_integral_fract {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      s / (s - 1) - s * ∫ x in Set.Ioi (1 : ℝ), ↑(Int.fract x) / (x : ℂ) ^ (s + 1) := by
  have h := HurwitzZeta.hurwitzZeta_eq_sum_add_div_sub_integral_fract
    (a := 1) ⟨zero_lt_one, le_rfl⟩ 0 hs hs1
  have hz : HurwitzZeta.hurwitzZeta ((1 : ℝ) : UnitAddCircle) s = riemannZeta s := by
    rw [show ((1 : ℝ) : UnitAddCircle) = 0 by simp, HurwitzZeta.hurwitzZeta_zero]
  have hshift := HurwitzZeta.integral_fract_div_add_cpow_shift_nat 0 0 1 s
  simp only [zero_add, add_zero, Nat.cast_one, Nat.cast_zero, Complex.ofReal_one, Complex.one_cpow,
    Finset.range_one, Finset.sum_singleton, div_one] at h hshift
  rw [hz, ← hshift] at h
  have hfrac : (1 : ℂ) + 1 / (s - 1) = s / (s - 1) := by
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp [hne]; ring
  linear_combination h + hfrac

end Complex

namespace HurwitzZeta

/-- Fractional-part integral representation of the zero-frequency Lerch zeta function
$\phi(0, a; s)$ for arbitrary $a > 0$, $N \in \mathbb{N}$, and $s \in \mathbb{C}$ with
$\mathrm{Re}(s) > 0$ and $s \neq 1$. -/
theorem lerchZeta_zero_eq_sum_add_div_sub_integral_fract {a : ℝ} (ha : 0 < a) (N : ℕ)
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    lerchZeta 0 a s =
      (∑ n ∈ Finset.range (N + 1), 1 / ((n + a : ℝ) : ℂ) ^ s) +
        ((N + a : ℝ) : ℂ) ^ (1 - s) / (s - 1) -
        s * ∫ x in Set.Ioi (N : ℝ), ↑(Int.fract x) / ((x + a : ℝ) : ℂ) ^ (s + 1) := by
  set m : ℕ := Nat.ceil (a - 1)
  set a₀ : ℝ := a - (m : ℝ)
  have ha₀ : a₀ ∈ Set.Ioc (0 : ℝ) 1 := sub_ceil_sub_one_mem_Ioc ha
  have hlerch := lerchZeta_of_int (α := (0 : ℝ)) ⟨0, by simp⟩ ha s
  change lerchZeta 0 a s = HurwitzZeta.hurwitzZeta (a₀ : UnitAddCircle) s -
    ∑ k ∈ Finset.range m, (((k : ℝ) + a₀ : ℝ) : ℂ) ^ (-s) at hlerch
  have hhur := HurwitzZeta.hurwitzZeta_eq_sum_add_div_sub_integral_fract ha₀ (N + m) hs hs1
  have hsum_split : (∑ k ∈ Finset.range (N + m + 1), 1 / (((k : ℝ) + a₀ : ℝ) : ℂ) ^ s) -
      (∑ k ∈ Finset.range m, (((k : ℝ) + a₀ : ℝ) : ℂ) ^ (-s)) =
      ∑ n ∈ Finset.range (N + 1), 1 / (((n : ℝ) + a : ℝ) : ℂ) ^ s := by
    rw [show N + m + 1 = m + (N + 1) by omega, Finset.sum_range_add]
    have hinit : (∑ k ∈ Finset.range m, 1 / (((k : ℝ) + a₀ : ℝ) : ℂ) ^ s) =
        ∑ k ∈ Finset.range m, (((k : ℝ) + a₀ : ℝ) : ℂ) ^ (-s) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [one_div, Complex.cpow_neg]
    have htail : (∑ n ∈ Finset.range (N + 1), 1 / ((((m + n : ℕ) : ℝ) + a₀ : ℝ) : ℂ) ^ s) =
        ∑ n ∈ Finset.range (N + 1), 1 / (((n : ℝ) + a : ℝ) : ℂ) ^ s :=
      Finset.sum_congr rfl fun n _ ↦ by congr 2; dsimp only [a₀]; push_cast; ring
    rw [hinit, htail]; ring
  have hpol : ((((N + m : ℕ) : ℝ) + a₀ : ℝ) : ℂ) = (((N : ℝ) + a : ℝ) : ℂ) := by
    congr 1; dsimp only [a₀]; push_cast; ring
  have hint := HurwitzZeta.integral_fract_div_add_cpow_shift_nat a₀ N m s
  rw [show a₀ + (m : ℝ) = a by dsimp only [a₀]; ring] at hint
  rw [hlerch, hhur, hpol, hint]
  linear_combination hsum_split

/-! ### Entire Regularized Hurwitz Zeta and Global Laurent Expansions at `s = 1` -/

/-- The regularized Hurwitz zeta function $\zeta_0(s, a)$, defined for $a > 0$ by
$\phi(0, a; s) - \frac{1}{s - 1}$ when $s \neq 1$ (which equals
$\zeta(s, a) - \frac{1}{s - 1}$ for $a \in (0, 1]$) and by $\gamma_0(a)$ at $s = 1$, and guarded
to $0$ when $a \le 0$. -/
noncomputable def hurwitzZeta₀ (a : ℝ) (s : ℂ) : ℂ :=
  if 0 < a then
    if s = 1 then (Real.hurwitzStieltjes 0 a : ℂ)
    else lerchZeta 0 a s - 1 / (s - 1)
  else 0

/-- Definitional unfolding of `PaperLib.HurwitzZeta.hurwitzZeta₀`. -/
theorem hurwitzZeta₀_def (a : ℝ) (s : ℂ) :
    hurwitzZeta₀ a s =
      if 0 < a then
        if s = 1 then (Real.hurwitzStieltjes 0 a : ℂ)
        else lerchZeta 0 a s - 1 / (s - 1)
      else 0 := by rfl

/-- Domain guard: `PaperLib.HurwitzZeta.hurwitzZeta₀ a s = 0` whenever $a \le 0$. -/
@[simp, grind =]
theorem hurwitzZeta₀_of_nonpos {a : ℝ} (ha : a ≤ 0) (s : ℂ) :
    hurwitzZeta₀ a s = 0 := by
  rw [hurwitzZeta₀_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ha)]

/-- Value of `PaperLib.HurwitzZeta.hurwitzZeta₀` at $s = 1$: $\zeta_0(1, a) = \gamma_0(a)$ for all
$a \in \mathbb{R}$. -/
@[simp, grind =]
theorem hurwitzZeta₀_one (a : ℝ) :
    hurwitzZeta₀ a 1 = (Real.hurwitzStieltjes 0 a : ℂ) := by
  by_cases ha : 0 < a
  · simp [hurwitzZeta₀_def, ha]
  · simp [hurwitzZeta₀_of_nonpos (not_lt.mp ha), Real.hurwitzStieltjes_of_nonpos 0 (not_lt.mp ha)]

/-- For $a \in (0, 1]$ and $s \neq 1$,
`hurwitzZeta₀ a s = HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s - 1 / (s - 1)`. -/
theorem hurwitzZeta₀_of_ne_one {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) {s : ℂ} (hs : s ≠ 1) :
    hurwitzZeta₀ a s = HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s - 1 / (s - 1) := by
  simp [hurwitzZeta₀_def, ha.1, hs, lerchZeta_zero_eq_hurwitzZeta ha]

/-- For arbitrary $a > 0$ and $s \neq 1$, `hurwitzZeta₀ a s = lerchZeta 0 a s - 1 / (s - 1)`. -/
theorem hurwitzZeta₀_eq_lerchZeta_sub {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : s ≠ 1) :
    hurwitzZeta₀ a s = lerchZeta 0 a s - 1 / (s - 1) := by
  simp [hurwitzZeta₀_def, ha, hs]

private noncomputable def dslopeOneSubCpow (c : ℝ) : ℂ → ℂ :=
  dslope (fun z : ℂ ↦ (c : ℂ) ^ (1 - z)) 1

private lemma one_sub_cpow_eq_mul_cexp {c : ℝ} (hc : 0 < c) (z : ℂ) :
    (c : ℂ) ^ (1 - z) = (c : ℂ) * Complex.exp (-(Real.log c : ℂ) * z) := by
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [Complex.cpow_def_of_ne_zero hc_ne, ← Complex.ofReal_log hc.le,
    show (Real.log c : ℂ) * (1 - z) = (Real.log c : ℂ) + -(Real.log c : ℂ) * z by ring,
    Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hc]

private lemma differentiable_one_sub_cpow {c : ℝ} (hc : 0 < c) :
    Differentiable ℂ (fun z : ℂ ↦ (c : ℂ) ^ (1 - z)) := by
  simp_rw [one_sub_cpow_eq_mul_cexp hc]
  exact ((differentiable_id.const_mul _).cexp).const_mul _

private lemma differentiable_dslopeOneSubCpow {c : ℝ} (hc : 0 < c) :
    Differentiable ℂ (dslopeOneSubCpow c) := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope univ_mem).mpr
    (differentiable_one_sub_cpow hc).differentiableOn

private lemma dslopeOneSubCpow_of_ne_one (c : ℝ) {z : ℂ} (hz : z ≠ 1) :
    dslopeOneSubCpow c z = ((c : ℂ) ^ (1 - z) - 1) / (z - 1) := by
  rw [dslopeOneSubCpow, dslope_of_ne _ hz, slope_def_field, sub_self, Complex.cpow_zero]

private lemma iteratedDeriv_succ_sub_one_mul {F : ℂ → ℂ} (hF : Differentiable ℂ F) (k : ℕ)
    (z : ℂ) :
    iteratedDeriv (k + 1) (fun w : ℂ ↦ (w - 1) * F w) z =
      ((k + 1 : ℕ) : ℂ) * iteratedDeriv k F z + (z - 1) * iteratedDeriv (k + 1) F z := by
  have hdiff_iter : ∀ n : ℕ, Differentiable ℂ (iteratedDeriv n F) := fun n ↦
    (hF.contDiff (n := (n + 1 : ℕ))).differentiable_iteratedDeriv n (by norm_cast; omega)
  induction k generalizing z with
  | zero =>
    rw [zero_add, iteratedDeriv_one, iteratedDeriv_zero, ← iteratedDeriv_one, Nat.cast_one, one_mul]
    have hd := (((hasDerivAt_id' z).sub (hasDerivAt_const z (1 : ℂ))).mul (hF z).hasDerivAt)
    have hd' : HasDerivAt (fun w : ℂ ↦ (w - 1) * F w) (1 * F z + (z - 1) * deriv F z) z :=
      hd.congr_deriv (by dsimp only [Pi.sub_apply]; ring)
    simpa only [iteratedDeriv_one, one_mul] using hd'.deriv
  | succ n ih =>
    rw [iteratedDeriv_succ, funext (ih ·)]
    have hd1 : HasDerivAt (fun w : ℂ ↦ ((n + 1 : ℕ) : ℂ) * iteratedDeriv n F w)
        (((n + 1 : ℕ) : ℂ) * deriv (iteratedDeriv n F) z) z :=
      ((hdiff_iter n z).hasDerivAt).const_mul _
    have hd2_raw := ((hasDerivAt_id' z).sub (hasDerivAt_const z (1 : ℂ))).mul
      ((hdiff_iter (n + 1) z).hasDerivAt)
    have hd2 : HasDerivAt (fun w : ℂ ↦ (w - 1) * iteratedDeriv (n + 1) F w)
        (iteratedDeriv (n + 1) F z + (z - 1) * deriv (iteratedDeriv (n + 1) F) z) z :=
      hd2_raw.congr_deriv (by dsimp only [Pi.sub_apply]; ring)
    have hsum_d : HasDerivAt
        (fun w : ℂ ↦ ((n + 1 : ℕ) : ℂ) * iteratedDeriv n F w +
          (w - 1) * iteratedDeriv (n + 1) F w)
        (((n + 1 : ℕ) : ℂ) * deriv (iteratedDeriv n F) z +
          (iteratedDeriv (n + 1) F z + (z - 1) * deriv (iteratedDeriv (n + 1) F) z)) z :=
      hd1.add hd2
    rw [hsum_d.deriv, ← iteratedDeriv_succ, ← iteratedDeriv_succ]
    push_cast; ring

private lemma iteratedDeriv_dslopeOneSubCpow_one {c : ℝ} (hc : 0 < c) (k : ℕ) :
    iteratedDeriv k (dslopeOneSubCpow c) 1 =
      -((-1 : ℂ) ^ k * ((Real.log c : ℂ) ^ (k + 1) / (k + 1 : ℂ))) := by
  have hprod_eq : (fun w : ℂ ↦ (w - 1) * dslopeOneSubCpow c w) =
      fun w : ℂ ↦ (c : ℂ) * Complex.exp (-(Real.log c : ℂ) * w) - 1 := by
    ext w
    simpa only [dslopeOneSubCpow, smul_eq_mul, sub_self, Complex.cpow_zero,
      one_sub_cpow_eq_mul_cexp hc] using sub_smul_dslope (fun z : ℂ ↦ (c : ℂ) ^ (1 - z)) 1 w
  have hrel := iteratedDeriv_succ_sub_one_mul (differentiable_dslopeOneSubCpow hc) k 1
  have hexp_cd : ContDiffAt ℂ ((k + 1 : ℕ))
      (fun w : ℂ ↦ (c : ℂ) * Complex.exp (-(Real.log c : ℂ) * w)) 1 :=
    (((differentiable_id.const_mul _).cexp).const_mul _).contDiff.contDiffAt
  rw [sub_self, zero_mul, add_zero, hprod_eq,
    iteratedDeriv_fun_sub (x := 1) hexp_cd contDiffAt_const,
    iteratedDeriv_const, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k), sub_zero,
    iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul] at hrel
  have hexp_one : (c : ℂ) * Complex.exp (-(Real.log c : ℂ) * 1) = 1 := by
    simpa only [sub_self, Complex.cpow_zero] using (one_sub_cpow_eq_mul_cexp hc 1).symm
  have hpow_neg : (-(Real.log c : ℂ)) ^ (k + 1) = -((-1 : ℂ) ^ k * (Real.log c : ℂ) ^ (k + 1)) := by
    rw [neg_eq_neg_one_mul, mul_pow, pow_succ']; ring
  have hrhs : (c : ℂ) * ((-(Real.log c : ℂ)) ^ (k + 1) * Complex.exp (-(Real.log c : ℂ) * 1)) =
      -((-1 : ℂ) ^ k * (Real.log c : ℂ) ^ (k + 1)) := by
    calc (c : ℂ) * ((-(Real.log c : ℂ)) ^ (k + 1) * Complex.exp (-(Real.log c : ℂ) * 1))
      _ = (-(Real.log c : ℂ)) ^ (k + 1) * ((c : ℂ) * Complex.exp (-(Real.log c : ℂ) * 1)) := by
        ring
      _ = -((-1 : ℂ) ^ k * (Real.log c : ℂ) ^ (k + 1)) := by rw [hexp_one, mul_one, hpow_neg]
  rw [hrhs, Nat.cast_add, Nat.cast_one] at hrel
  have hk1_ne : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp [hk1_ne]; linear_combination -hrel

private lemma dslopeOneSubCpow_one {c : ℝ} (hc : 0 < c) :
    dslopeOneSubCpow c 1 = -(Real.log c : ℂ) := by
  simpa using iteratedDeriv_dslopeOneSubCpow_one hc 0

private lemma iteratedDeriv_ofReal_cpow_neg_one {x : ℝ} (hx : 0 < x) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ ↦ (x : ℂ) ^ (-z)) 1 =
      (-1 : ℂ) ^ k * ((Real.log x : ℂ) ^ k / (x : ℂ)) := by
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have heq : (fun z : ℂ ↦ (x : ℂ) ^ (-z)) =
      fun z : ℂ ↦ Complex.exp (-(Real.log x : ℂ) * z) := by
    ext z
    rw [Complex.cpow_def_of_ne_zero hx_ne, ← Complex.ofReal_log hx.le]; congr 1; ring
  rw [heq, iteratedDeriv_cexp_const_mul]
  dsimp only
  rw [mul_one, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hx,
    neg_eq_neg_one_mul (Real.log x : ℂ), mul_pow]
  ring

private noncomputable def hurwitzRegModel (a : ℝ) (m : ℕ) (s : ℂ) : ℂ :=
  (∑ i ∈ Finset.range (m + 1), (((i : ℝ) + a : ℝ) : ℂ) ^ (-s)) +
    dslopeOneSubCpow ((m : ℝ) + a) s -
    s * ∫ x in Set.Ioi (m : ℝ), ↑(Int.fract x) / ((x + a : ℝ) : ℂ) ^ (s + 1)

private lemma differentiableOn_hurwitzRegModel {a : ℝ} (ha : 0 < a) (m : ℕ) :
    DifferentiableOn ℂ (hurwitzRegModel a m) {s : ℂ | 0 < s.re} := fun s hs ↦
  (((differentiable_sum_ofReal_add_cpow_neg ha (m + 1) s).add
    (differentiable_dslopeOneSubCpow (by positivity) s)).sub
    (differentiableAt_id.mul
      ((differentiableOn_integral_fract_div_add_cpow ha m).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)))).differentiableWithinAt

private lemma hurwitzRegModel_eq_hurwitzZeta₀_of_ne_one {a : ℝ} (ha : 0 < a) (m : ℕ) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    hurwitzRegModel a m s = hurwitzZeta₀ a s := by
  rw [hurwitzZeta₀_eq_lerchZeta_sub ha hs1,
    lerchZeta_zero_eq_sum_add_div_sub_integral_fract ha m hs hs1, hurwitzRegModel,
    dslopeOneSubCpow_of_ne_one _ hs1]
  have hsum : (∑ i ∈ Finset.range (m + 1), (((i : ℝ) + a : ℝ) : ℂ) ^ (-s)) =
      ∑ i ∈ Finset.range (m + 1), 1 / (((i : ℝ) + a : ℝ) : ℂ) ^ s :=
    Finset.sum_congr rfl fun i _ ↦ by rw [one_div, Complex.cpow_neg]
  rw [hsum, sub_div]; ring

private lemma hurwitzRegModel_eq_hurwitzZeta₀ {a : ℝ} (ha : 0 < a) (m : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    hurwitzRegModel a m s = hurwitzZeta₀ a s := by
  rcases eq_or_ne s 1 with rfl | hs1
  · have heq_one : ∀ M : ℕ, hurwitzRegModel a m 1 = hurwitzRegModel a M 1 := fun M ↦ by
      let seq : ℕ → ℂ := fun n ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
      have hseq_real : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hseq_tend : Tendsto seq atTop (𝓝 1) :=
        ((Complex.continuous_ofReal.tendsto 1).comp hseq_real).congr fun _ ↦ rfl
      have hre1 : {z : ℂ | 0 < z.re} ∈ 𝓝 (1 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
      have hcont_m : ContinuousAt (hurwitzRegModel a m) 1 :=
        ((differentiableOn_hurwitzRegModel ha m).differentiableAt hre1).continuousAt
      have hcont_M : ContinuousAt (hurwitzRegModel a M) 1 :=
        ((differentiableOn_hurwitzRegModel ha M).differentiableAt hre1).continuousAt
      have hseq_eq : ∀ n : ℕ,
          hurwitzRegModel a m (seq n) = hurwitzRegModel a M (seq n) := fun n ↦ by
        have hpos_n : 0 < (seq n).re := by
          dsimp only [seq]; rw [Complex.ofReal_re]; positivity
        have hne_n : seq n ≠ 1 := by
          dsimp only [seq]; rw [← Complex.ofReal_one, Ne, Complex.ofReal_inj]
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
        rw [hurwitzRegModel_eq_hurwitzZeta₀_of_ne_one ha m hpos_n hne_n,
          hurwitzRegModel_eq_hurwitzZeta₀_of_ne_one ha M hpos_n hne_n]
      exact tendsto_nhds_unique ((hcont_m.tendsto.comp hseq_tend).congr hseq_eq)
        (hcont_M.tendsto.comp hseq_tend)
    have hval_M : ∀ M : ℕ, hurwitzRegModel a M 1 =
        (Real.hurwitzStieltjesSeq 0 a M : ℂ) -
          ∫ x in Set.Ioi (M : ℝ), ↑(Int.fract x) / ((x + a : ℝ) : ℂ) ^ ((1 : ℂ) + 1) := fun M ↦ by
      rw [hurwitzRegModel, dslopeOneSubCpow_one (by positivity), one_mul,
        Real.hurwitzStieltjesSeq_def]
      simp only [pow_zero, zero_add, pow_one, Nat.cast_zero, div_one]
      have hsum : (∑ i ∈ Finset.range (M + 1), (((i : ℝ) + a : ℝ) : ℂ) ^ (-(1 : ℂ))) =
          ∑ i ∈ Finset.range (M + 1), (1 / ((i : ℝ) + a) : ℂ) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Complex.cpow_neg_one, one_div]; push_cast; rfl
      rw [hsum]; push_cast; ring
    have hrem_tend : Tendsto (fun M : ℕ ↦
        ∫ x in Set.Ioi (M : ℝ), ↑(Int.fract x) / ((x + a : ℝ) : ℂ) ^ ((1 : ℂ) + 1))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hmaj : Tendsto (fun M : ℕ ↦ ((M : ℝ) + a) ^ (-1 : ℝ)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop zero_lt_one).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun M ↦ by simpa using norm_integral_fract_div_add_cpow_le ha M (s := 1) (by simp)) hmaj
    have hseq_tend : Tendsto (fun M : ℕ ↦ hurwitzRegModel a M 1) atTop
        (𝓝 ((Real.hurwitzStieltjes 0 a : ℂ) - 0)) := by
      simp_rw [hval_M]
      exact ((Complex.continuous_ofReal.tendsto _).comp
        (Real.tendsto_hurwitzStieltjesSeq 0 ha)).sub hrem_tend
    rw [sub_zero] at hseq_tend
    rw [hurwitzZeta₀_one]
    exact tendsto_nhds_unique tendsto_const_nhds (hseq_tend.congr fun M ↦ (heq_one M).symm)
  · exact hurwitzRegModel_eq_hurwitzZeta₀_of_ne_one ha m hs hs1

/-- For every $a \in \mathbb{R}$, the regularized Hurwitz zeta function
$s \mapsto \zeta_0(s, a)$ is complex differentiable on all of $\mathbb{C}$ (entire). -/
@[fun_prop]
theorem differentiable_hurwitzZeta₀ (a : ℝ) :
    Differentiable ℂ (hurwitzZeta₀ a) := by
  by_cases ha : 0 < a
  · intro s₀
    rcases eq_or_ne s₀ 1 with rfl | hs₀
    · have hnhds : {s : ℂ | 0 < s.re} ∈ 𝓝 (1 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
      refine ((differentiableOn_hurwitzRegModel ha 0).differentiableAt hnhds).congr_of_eventuallyEq
        ?_
      filter_upwards [hnhds] with s hs
      exact (hurwitzRegModel_eq_hurwitzZeta₀ ha 0 hs).symm
    · have hnhds : ({1}ᶜ : Set ℂ) ∈ 𝓝 s₀ := isOpen_compl_singleton.mem_nhds hs₀
      set m : ℕ := Nat.ceil (a - 1)
      set a₀ : ℝ := a - (m : ℝ)
      have ha₀ : a₀ ∈ Set.Ioc (0 : ℝ) 1 := sub_ceil_sub_one_mem_Ioc ha
      have hd : DifferentiableAt ℂ
          (fun z : ℂ ↦ HurwitzZeta.hurwitzZeta (a₀ : UnitAddCircle) z -
            (∑ k ∈ Finset.range m, (((k : ℝ) + a₀ : ℝ) : ℂ) ^ (-z)) - 1 / (z - 1)) s₀ :=
        ((HurwitzZeta.differentiableAt_hurwitzZeta _ hs₀).sub
          (differentiable_sum_ofReal_add_cpow_neg ha₀.1 m s₀)).sub
          ((differentiableAt_const 1).div (differentiableAt_id.sub (differentiableAt_const 1))
            (sub_ne_zero.mpr hs₀))
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with z hz
      have hlerch := lerchZeta_of_int (α := (0 : ℝ)) ⟨0, by simp⟩ ha z
      change lerchZeta 0 a z = HurwitzZeta.hurwitzZeta (a₀ : UnitAddCircle) z -
        ∑ k ∈ Finset.range m, (((k : ℝ) + a₀ : ℝ) : ℂ) ^ (-z) at hlerch
      rw [hurwitzZeta₀_eq_lerchZeta_sub ha hz, hlerch]
  · rw [funext (hurwitzZeta₀_of_nonpos (not_lt.mp ha))]
    exact differentiable_const 0

/-- For every $a \in \mathbb{R}$ and $k \in \mathbb{N}$, the $k$-th complex derivative of
`PaperLib.HurwitzZeta.hurwitzZeta₀ a` at $s = 1$ equals $(-1)^k \gamma_k(a)$. -/
@[simp, grind =]
theorem iteratedDeriv_hurwitzZeta₀_one (a : ℝ) (k : ℕ) :
    iteratedDeriv k (hurwitzZeta₀ a) 1 = (-1 : ℂ) ^ k * (Real.hurwitzStieltjes k a : ℂ) := by
  by_cases ha : 0 < a
  · let R : ℕ → ℂ → ℂ := fun m z ↦
      -z * ∫ x in Set.Ioi (m : ℝ), ↑(Int.fract x) / ((x + a : ℝ) : ℂ) ^ (z + 1)
    have hR_diff : ∀ m : ℕ, DifferentiableOn ℂ (R m) {z : ℂ | 0 < z.re} := fun m z hz ↦
      (differentiableAt_id.neg.mul
        ((differentiableOn_integral_fract_div_add_cpow ha m).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz))).differentiableWithinAt
    have hdecomp : ∀ m : ℕ, iteratedDeriv k (hurwitzZeta₀ a) 1 =
        (-1 : ℂ) ^ k * (Real.hurwitzStieltjesSeq k a m : ℂ) + iteratedDeriv k (R m) 1 := by
      intro m
      have hnhds : {z : ℂ | 0 < z.re} ∈ 𝓝 (1 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
      have hev : hurwitzZeta₀ a =ᶠ[𝓝 (1 : ℂ)] hurwitzRegModel a m := by
        filter_upwards [hnhds] with z hz
        exact (hurwitzRegModel_eq_hurwitzZeta₀ ha m hz).symm
      rw [hev.iteratedDeriv_eq k]
      let S_fn : ℂ → ℂ := fun z ↦ ∑ i ∈ Finset.range (m + 1), (((i : ℝ) + a : ℝ) : ℂ) ^ (-z)
      have hmodel_eq : hurwitzRegModel a m = fun z ↦ (S_fn z + dslopeOneSubCpow ((m : ℝ) + a) z) +
          R m z := by
        ext z; simp only [hurwitzRegModel, S_fn, R, neg_mul, sub_eq_add_neg]
      have hS_entire : Differentiable ℂ S_fn := differentiable_sum_ofReal_add_cpow_neg ha (m + 1)
      have hD_entire : Differentiable ℂ (dslopeOneSubCpow ((m : ℝ) + a)) :=
        differentiable_dslopeOneSubCpow (by positivity)
      have hSD_cd : ContDiffAt ℂ k (fun z ↦ S_fn z + dslopeOneSubCpow ((m : ℝ) + a) z) 1 :=
        (hS_entire.add hD_entire).contDiff.contDiffAt
      have hR_cd : ContDiffAt ℂ k (R m) 1 :=
        ((hR_diff m).contDiffOn (isOpen_lt continuous_const Complex.continuous_re)).contDiffAt hnhds
      rw [hmodel_eq, iteratedDeriv_fun_add (x := 1) hSD_cd hR_cd,
        iteratedDeriv_fun_add (x := 1) hS_entire.contDiff.contDiffAt hD_entire.contDiff.contDiffAt]
      have hS_deriv : iteratedDeriv k S_fn 1 =
          ∑ i ∈ Finset.range (m + 1),
            (-1 : ℂ) ^ k * ((Real.log ((i : ℝ) + a) : ℂ) ^ k / (((i : ℝ) + a : ℝ) : ℂ)) := by
        have hterm_cd : ∀ i ∈ Finset.range (m + 1),
            ContDiffAt ℂ k (fun z : ℂ ↦ (((i : ℝ) + a : ℝ) : ℂ) ^ (-z)) 1 := fun i _ ↦
          (differentiable_ofReal_cpow_neg_global (by positivity)).contDiff.contDiffAt
        dsimp only [S_fn]
        rw [iteratedDeriv_fun_sum hterm_cd]
        exact Finset.sum_congr rfl fun i _ ↦ iteratedDeriv_ofReal_cpow_neg_one (by positivity) k
      rw [hS_deriv, iteratedDeriv_dslopeOneSubCpow_one (by positivity) k,
        Real.hurwitzStieltjesSeq_def, ← Finset.mul_sum]
      have hcast_sum : (∑ i ∈ Finset.range (m + 1),
          ((Real.log ((i : ℝ) + a) : ℂ) ^ k / (((i : ℝ) + a : ℝ) : ℂ))) =
          ((∑ i ∈ Finset.range (m + 1), (Real.log ((i : ℝ) + a)) ^ k / ((i : ℝ) + a) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast_sum]; push_cast; ring
    have hR_tend : Tendsto (fun m : ℕ ↦ iteratedDeriv k (R m) 1) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsub_ball : Metric.closedBall (1 : ℂ) (1 / 2) ⊆ {z : ℂ | 0 < z.re} := by
        intro z hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        have hre : |z.re - 1| ≤ ‖z - 1‖ := by
          simpa only [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (z - 1)
        have hlow := (abs_le.mp (hre.trans hz)).1
        simp only [Set.mem_ofPred_eq]; linarith
      have hmaj : Tendsto
          (fun m : ℕ ↦ (k.factorial : ℝ) * (3 * ((m : ℝ) + a) ^ (-(1 / 2 : ℝ))) / (1 / 2 : ℝ) ^ k)
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + a) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by norm_num)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using ((h1.const_mul 3).const_mul (k.factorial : ℝ)).div_const ((1 / 2 : ℝ) ^ k)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
      filter_upwards [eventually_ge_atTop 1] with m hm
      refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
        (by norm_num : (0 : ℝ) < 1 / 2) ((hR_diff m).diffContOnCl_ball hsub_ball) fun z hz ↦ ?_
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      have hre_ge : (1 / 2 : ℝ) ≤ z.re := by
        have hre : |z.re - 1| ≤ ‖z - 1‖ := by
          simpa only [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (z - 1)
        rw [hz] at hre; linarith [(abs_le.mp hre).1]
      have hnorm_z : ‖z‖ ≤ 3 / 2 := by
        calc ‖z‖ = ‖(z - 1) + 1‖ := by ring_nf
          _ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ = 3 / 2 := by rw [hz, norm_one]; norm_num
      have hm1 : 1 ≤ (m : ℝ) + a := by
        have hm_cast : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
        linarith
      have hint_le := norm_integral_fract_div_add_cpow_le ha m (s := z) (by linarith)
      dsimp only [R]; rw [norm_mul, norm_neg]
      calc ‖z‖ * ‖∫ x in Set.Ioi (m : ℝ), ↑(Int.fract x) / ((x + a : ℝ) : ℂ) ^ (z + 1)‖
        _ ≤ (3 / 2 : ℝ) * (((m : ℝ) + a) ^ (-z.re) / z.re) :=
          mul_le_mul hnorm_z hint_le (norm_nonneg _) (by norm_num)
        _ ≤ (3 / 2 : ℝ) * (((m : ℝ) + a) ^ (-(1 / 2 : ℝ)) / (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (Real.rpow_nonneg (by positivity) _)
            (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)) (by norm_num) hre_ge) (by norm_num)
        _ = 3 * ((m : ℝ) + a) ^ (-(1 / 2 : ℝ)) := by ring
    have hrhs_tend : Tendsto
        (fun m : ℕ ↦ (-1 : ℂ) ^ k * (Real.hurwitzStieltjesSeq k a m : ℂ) +
          iteratedDeriv k (R m) 1)
        atTop (𝓝 ((-1 : ℂ) ^ k * (Real.hurwitzStieltjes k a : ℂ) + 0)) :=
      (((Complex.continuous_ofReal.tendsto _).comp
        (Real.tendsto_hurwitzStieltjesSeq k ha)).const_mul _).add hR_tend
    rw [add_zero] at hrhs_tend
    exact tendsto_nhds_unique tendsto_const_nhds (hrhs_tend.congr fun m ↦ (hdecomp m).symm)
  · have hzero : hurwitzZeta₀ a = (0 : ℂ → ℂ) := funext (hurwitzZeta₀_of_nonpos (not_lt.mp ha))
    rw [hzero, Real.hurwitzStieltjes_of_nonpos k (not_lt.mp ha), Complex.ofReal_zero, mul_zero,
      iteratedDeriv_const_zero]

/-- Global Taylor series of `PaperLib.HurwitzZeta.hurwitzZeta₀ a` about $s = 1$, valid for all
$a \in \mathbb{R}$ and all $s \in \mathbb{C}$. -/
theorem hasSum_taylor_hurwitzZeta₀ (a : ℝ) (s : ℂ) :
    HasSum
      (fun k : ℕ ↦ (-1 : ℂ) ^ k / (k.factorial : ℂ) * (Real.hurwitzStieltjes k a : ℂ) *
        (s - 1) ^ k)
      (hurwitzZeta₀ a s) :=
  (Complex.hasSum_taylorSeries_of_entire (differentiable_hurwitzZeta₀ a) 1 s).congr_fun fun k ↦ by
    rw [iteratedDeriv_hurwitzZeta₀_one, smul_eq_mul, smul_eq_mul, div_eq_mul_inv]; ring

/-- Global Laurent series of `HurwitzZeta.hurwitzZeta` at $s = 1$ for $a \in (0, 1]$ and
$s \neq 1$:
$\sum_{k=0}^\infty \frac{(-1)^k}{k!} \gamma_k(a) (s - 1)^k = \zeta(s, a) - \frac{1}{s - 1}$. -/
theorem hasSum_laurent_hurwitzZeta {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) {s : ℂ} (hs : s ≠ 1) :
    HasSum
      (fun k : ℕ ↦ (-1 : ℂ) ^ k / (k.factorial : ℂ) * (Real.hurwitzStieltjes k a : ℂ) *
        (s - 1) ^ k)
      (HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s - 1 / (s - 1)) := by
  simpa only [hurwitzZeta₀_of_ne_one ha hs] using hasSum_taylor_hurwitzZeta₀ a s

/-- Global Laurent series formula for `HurwitzZeta.hurwitzZeta` at $s = 1$ ($a \in (0, 1]$,
$s \neq 1$):
$\zeta(s, a) = \frac{1}{s - 1} + \sum_{k=0}^\infty \frac{(-1)^k}{k!} \gamma_k(a) (s - 1)^k$. -/
theorem hurwitzZeta_eq_one_div_sub_add_tsum {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) {s : ℂ}
    (hs : s ≠ 1) :
    HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s =
      1 / (s - 1) + ∑' k : ℕ,
        (-1 : ℂ) ^ k / (k.factorial : ℂ) * (Real.hurwitzStieltjes k a : ℂ) * (s - 1) ^ k := by
  rw [(hasSum_laurent_hurwitzZeta ha hs).tsum_eq]; ring

end HurwitzZeta

namespace Complex

/-- Global Laurent series of `riemannZeta` at $s = 1$ for $s \neq 1$:
$\sum_{k=0}^\infty \frac{(-1)^k}{k!} \gamma_k (s - 1)^k = \zeta(s) - \frac{1}{s - 1}$. -/
theorem hasSum_laurent_riemannZeta {s : ℂ} (hs : s ≠ 1) :
    HasSum
      (fun k : ℕ ↦ (-1 : ℂ) ^ k / (k.factorial : ℂ) * (Real.stieltjes k : ℂ) * (s - 1) ^ k)
      (riemannZeta s - 1 / (s - 1)) := by
  have h := HurwitzZeta.hasSum_laurent_hurwitzZeta (a := 1) ⟨zero_lt_one, le_rfl⟩ hs
  have hz : HurwitzZeta.hurwitzZeta ((1 : ℝ) : UnitAddCircle) s = riemannZeta s := by
    rw [show ((1 : ℝ) : UnitAddCircle) = 0 by simp, HurwitzZeta.hurwitzZeta_zero]
  simpa only [Real.hurwitzStieltjes_one, hz] using h

/-- Global Laurent series formula for `riemannZeta` at $s = 1$ ($s \neq 1$):
$\zeta(s) = \frac{1}{s - 1} + \sum_{k=0}^\infty \frac{(-1)^k}{k!} \gamma_k (s - 1)^k$. -/
theorem riemannZeta_eq_one_div_sub_add_tsum {s : ℂ} (hs : s ≠ 1) :
    riemannZeta s =
      1 / (s - 1) + ∑' k : ℕ,
        (-1 : ℂ) ^ k / (k.factorial : ℂ) * (Real.stieltjes k : ℂ) * (s - 1) ^ k := by
  rw [(hasSum_laurent_riemannZeta hs).tsum_eq]; ring

end Complex

namespace HurwitzZeta

/-- Global Laurent series of the zero-frequency Lerch zeta function $\phi(0, a; s)$ at $s = 1$
for arbitrary $a > 0$ and $s \neq 1$:
$\sum_{k=0}^\infty \frac{(-1)^k}{k!} \gamma_k(a) (s - 1)^k = \phi(0, a; s) - \frac{1}{s - 1}$. -/
theorem hasSum_laurent_lerchZeta_zero {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : s ≠ 1) :
    HasSum
      (fun k : ℕ ↦ (-1 : ℂ) ^ k / (k.factorial : ℂ) * (Real.hurwitzStieltjes k a : ℂ) *
        (s - 1) ^ k)
      (lerchZeta 0 a s - 1 / (s - 1)) := by
  simpa only [hurwitzZeta₀_eq_lerchZeta_sub ha hs] using hasSum_taylor_hurwitzZeta₀ a s

/-- Global Laurent series formula for $\phi(0, a; s)$ at $s = 1$ ($a > 0$, $s \neq 1$):
$\phi(0, a; s) = \frac{1}{s - 1} + \sum_{k=0}^\infty \frac{(-1)^k}{k!} \gamma_k(a) (s - 1)^k$. -/
theorem lerchZeta_zero_eq_one_div_sub_add_tsum {a : ℝ} (ha : 0 < a) {s : ℂ}
    (hs : s ≠ 1) :
    lerchZeta 0 a s =
      1 / (s - 1) + ∑' k : ℕ,
        (-1 : ℂ) ^ k / (k.factorial : ℂ) * (Real.hurwitzStieltjes k a : ℂ) * (s - 1) ^ k := by
  rw [(hasSum_laurent_lerchZeta_zero ha hs).tsum_eq]; ring

end HurwitzZeta

end PaperLib
