module

public import PaperLib.NumberTheory.ArithmeticFunction.HyperbolaMethod
public import PaperLib.NumberTheory.RiemannHypothesis.Quasi
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.NumberTheory.Chebyshev
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic

import PaperLib.NumberTheory.LSeries.AnalyticIdentities
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.LSeries.Conditional
import PaperLib.NumberTheory.RiemannHypothesis.StripBounds
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula
import TauCeti.NumberTheory.LSeries.Convergence

/-!
# Mertens Function Equivalence for the Quasi-Riemann Hypothesis and PNT from $M(x) = o(x)$

This module establishes the classical Littlewood–Titchmarsh equivalence between the Quasi-Riemann
Hypothesis `QuasiRiemannHypothesis σ` ($1 / 2 \le \sigma \le 1$) and the Mertens growth bound
$M(x) = \sum_{1 \le n \le x} \mu(n) = O(x^{\sigma + \varepsilon})$ for every $\varepsilon > 0$,
together with an elementary proof of the Prime Number Theorem $\psi(x) \sim x$ from the
sublinear Mertens estimate $M(x) = o(x)$ via Dirichlet's hyperbola method:

1. **Effective truncated Perron bound for bounded arithmetic coefficients**: for any
   $f : \mathbb{N} \to \mathbb{C}$ with $\lVert f(n) \rVert \le B$ ($B \ge 0$), at half-integers
   $x = m + 1 / 2$ ($m \ge 2$), $c = 1 + 1 / \log x$, and $T \ge 2$, the truncated Perron
   integral approximates $\sum_{n=1}^{m} f(n)$ within $O(B\,x \log x / T)$.
2. **Mertens growth from the Quasi-Riemann Hypothesis**: shifting the truncated Perron contour for
   $\zeta(s)^{-1}$ into the zero-free strip $\mathrm{Re}(s) > \sigma$ using vertical-strip growth
   bounds for $\zeta(s)^{-1}$ yields $M(x) = O(x^{\sigma + \varepsilon})$ for every
   $\varepsilon > 0$.
3. **Quasi-Riemann Hypothesis from Mertens growth and full equivalence**: $M(x) = O(x^{\sigma +
   \varepsilon})$ forces the abscissa of ordinary convergence of $\sum \mu(n) n^{-s}$ to be at most
   $\sigma$, analytically continuing $\zeta(s)^{-1}$ to $\mathrm{Re}(s) > \sigma$ and ruling out
   zeros there. This yields full `↔` equivalences for `QuasiRiemannHypothesis σ`
   ($1 / 2 \le \sigma \le 1$) and `RiemannHypothesis`, plus unconditional base-case ($\sigma = 1$)
   and sharpness ($\sigma = 1 / 4$) witnesses.
4. **Elementary deduction of $\psi(x) \sim x$ from $M(x) = o(x)$**: applying Dirichlet's
   two-parameter hyperbola identity to $\mu \ast h$, where
   $h(n) = \log n - \sigma_0(n) + 2\gamma$ satisfies $S_h(y) = O(\sqrt{y})$ and
   $S_{\mu \ast h}(x) = \psi(x) - \lfloor x \rfloor + 2\gamma$, yields $\psi(x) \sim x$ directly
   from $M(x) = o(x)$ without appealing to contour integration or analytic Prime Number Theorem
   machinery.

## Main declarations

- `RiemannZeta.exists_perron_bounded_error_le`: effective truncated Perron error bound
  $O(B\,x \log x / T)$ for uniformly bounded coefficients.
- `QuasiRiemannHypothesis.summatory_moebius_isBigO`: `QuasiRiemannHypothesis σ`
  ($1 / 2 \le \sigma \le 1$) implies $M(x) = O(x^{\sigma + \varepsilon})$ for every
  $\varepsilon > 0$.
- `RiemannZeta.quasiRiemannHypothesis_of_summatory_moebius_isBigO`: for $\sigma \ge 0$,
  $M(x) = O(x^{\sigma + \varepsilon})$ for every $\varepsilon > 0$ implies
  `QuasiRiemannHypothesis σ`.
- `RiemannZeta.quasiRiemannHypothesis_iff_summatory_moebius_isBigO`,
  `RiemannZeta.riemannHypothesis_iff_summatory_moebius_isBigO`,
  `RiemannHypothesis.summatory_moebius_isBigO`: Mertens equivalences for `QuasiRiemannHypothesis`
  and `RiemannHypothesis`.
- `RiemannZeta.summatory_moebius_isBigO_one_add`,
  `RiemannZeta.not_summatory_moebius_isBigO_quarter`: unconditional base-case ($\sigma = 1$) and
  sharpness ($\sigma = 1 / 4$) witnesses.
- `Chebyshev.isEquivalent_psi_id_of_summatory_moebius_isLittleO`: elementary hyperbola-method
  deduction of $\psi(x) \sim x$ from $M(x) = o(x)$.
-/

public section

open Asymptotics Complex Filter Finset MeasureTheory Metric Real Set
open scoped Topology ArithmeticFunction.Moebius ArithmeticFunction.zeta
  ArithmeticFunction.vonMangoldt LSeries.notation

/-! ### 1. Effective Truncated Perron Bound for Bounded Coefficients -/

namespace RiemannZeta

/-- Elementary lower bound `|x - y| / (2 * x) ≤ |Real.log (x / y)|` for `0 < x` and
`0 < y ≤ 2 * x`. -/
private lemma abs_sub_div_le_abs_log_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hhi : y ≤ 2 * x) : |x - y| / (2 * x) ≤ |Real.log (x / y)| := by
  rcases le_or_gt y x with hle | hgt
  · have h1 : 1 ≤ x / y := (one_le_div hy).mpr hle
    have hlog : 1 - y / x ≤ Real.log (x / y) := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
      rwa [inv_div] at h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (Real.log_nonneg h1)]
    have h2 : (x - y) / (2 * x) ≤ 1 - y / x := by
      rw [show 1 - y / x = (x - y) / x by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) hx (by linarith)
    linarith
  · have h1 : 1 ≤ y / x := (one_le_div hx).mpr hgt.le
    have hlog : 1 - x / y ≤ Real.log (y / x) := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
      rwa [inv_div] at h
    have hlog_neg : Real.log (x / y) = -Real.log (y / x) := by
      rw [← Real.log_inv, inv_div]
    rw [abs_of_neg (by linarith), hlog_neg, abs_neg, abs_of_nonneg (Real.log_nonneg h1)]
    have h2 : (y - x) / (2 * x) ≤ 1 - x / y := by
      rw [show 1 - x / y = (y - x) / y by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) hy hhi
    have hneg_eq : -(x - y) / (2 * x) = (y - x) / (2 * x) := by ring
    linarith

/-- Elementary harmonic upper bound `∑ k ∈ Icc 1 N, 1 / k ≤ 1 + Real.log N` for `1 ≤ N`. -/
private lemma sum_Icc_one_div_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      have hih := ih hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log k := by
        rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
        rw [inv_div] at h1
        have heq : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith

/-- Sum of `1 / |x - n|` over integers `n` in `[1, 2m + 1]` at half-integer `x = m + 1/2`
(`m ≥ 2`). -/
private lemma sum_near_inv_abs_sub_le {m : ℕ} (hm : 2 ≤ m) :
    let x : ℝ := (m : ℝ) + 1 / 2
    let S_near : Finset ℕ := (Finset.Icc 1 (2 * m + 1)).filter fun n ↦
      x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x
    ∑ n ∈ S_near, (1 : ℝ) / |x - (n : ℝ)| ≤ 16 * (1 + 1 / Real.log 2) * Real.log x := by
  intro x S_near
  have hx2 : 2 ≤ x := by
    have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp only [x]; linarith
  have hx_pos : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hsub_Icc : S_near ⊆ Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m + 1) := by
    intro n hn
    have hmem := (Finset.mem_filter.mp hn).1
    rw [Finset.mem_Icc] at hmem
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m + 1)) :=
    Finset.disjoint_left.mpr fun n h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
  have hle1 : ∑ n ∈ S_near, (1 : ℝ) / |x - (n : ℝ)| ≤
      (∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / |x - (n : ℝ)|) +
      (∑ n ∈ Finset.Icc (m + 1) (2 * m + 1), (1 : ℝ) / |x - (n : ℝ)|) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc (fun _ _ _ ↦ by positivity)).trans_eq
      (Finset.sum_union hdisj)
  have hleft : ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / |x - (n : ℝ)| ≤ 2 * (1 + Real.log (m : ℝ)) := by
    have hre : ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / |x - (n : ℝ)| ≤
        ∑ k ∈ Finset.Icc 1 m, (2 : ℝ) / (k : ℝ) := by
      have hbij : ∑ n ∈ Finset.Icc 1 m, (2 : ℝ) / ((m + 1 - n : ℕ) : ℝ) =
          ∑ k ∈ Finset.Icc 1 m, (2 : ℝ) / (k : ℝ) := by
        refine Finset.sum_nbij (fun n ↦ m + 1 - n) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ h ↦ ?_)
          (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
        · rw [Finset.mem_Icc] at hn ⊢; omega
        · rw [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂; dsimp only at h; omega
        · rw [Finset.mem_coe, Finset.mem_Icc] at hk
          exact ⟨m + 1 - k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)),
            by dsimp only; omega⟩
      rw [← hbij]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn
      have hdiff : ((m + 1 - n : ℕ) : ℝ) / 2 ≤ |x - (n : ℝ)| := by
        have hcast : ((m + 1 - n : ℕ) : ℝ) = (m : ℝ) + 1 - (n : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hnm : (n : ℝ) ≤ m := by exact_mod_cast hn.2
        rw [hcast, abs_of_pos (by dsimp only [x]; linarith)]
        dsimp only [x]; linarith
      have hpos_k : (0 : ℝ) < ((m + 1 - n : ℕ) : ℝ) / 2 := by
        have : (1 : ℝ) ≤ ((m + 1 - n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1 - n)
        linarith
      calc (1 : ℝ) / |x - (n : ℝ)| ≤ 1 / (((m + 1 - n : ℕ) : ℝ) / 2) :=
              div_le_div_of_nonneg_left zero_le_one hpos_k hdiff
        _ = 2 / ((m + 1 - n : ℕ) : ℝ) := by ring
    calc ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / |x - (n : ℝ)|
        ≤ ∑ k ∈ Finset.Icc 1 m, (2 : ℝ) / (k : ℝ) := hre
      _ = 2 * ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 2 * (1 + Real.log (m : ℝ)) := by gcongr; exact sum_Icc_one_div_le_one_add_log (by omega)
  have hright : ∑ n ∈ Finset.Icc (m + 1) (2 * m + 1), (1 : ℝ) / |x - (n : ℝ)| ≤
      2 * (1 + Real.log ((m + 1 : ℕ) : ℝ)) := by
    have hre : ∑ n ∈ Finset.Icc (m + 1) (2 * m + 1), (1 : ℝ) / |x - (n : ℝ)| ≤
        ∑ k ∈ Finset.Icc 1 (m + 1), (2 : ℝ) / (k : ℝ) := by
      have hbij : ∑ n ∈ Finset.Icc (m + 1) (2 * m + 1), (2 : ℝ) / ((n - m : ℕ) : ℝ) =
          ∑ k ∈ Finset.Icc 1 (m + 1), (2 : ℝ) / (k : ℝ) := by
        refine Finset.sum_nbij (fun n ↦ n - m) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ h ↦ ?_)
          (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
        · rw [Finset.mem_Icc] at hn ⊢; omega
        · rw [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂; dsimp only at h; omega
        · rw [Finset.mem_coe, Finset.mem_Icc] at hk
          exact ⟨k + m, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)),
            by dsimp only; omega⟩
      rw [← hbij]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn
      have hdiff : ((n - m : ℕ) : ℝ) / 2 ≤ |x - (n : ℝ)| := by
        have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := by
          rw [Nat.cast_sub (by omega)]
        have hmn : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn.1
        rw [hcast, abs_of_neg (by dsimp only [x]; linarith)]
        dsimp only [x]; linarith
      have hpos_k : (0 : ℝ) < ((n - m : ℕ) : ℝ) / 2 := by
        have : (1 : ℝ) ≤ ((n - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - m)
        linarith
      calc (1 : ℝ) / |x - (n : ℝ)| ≤ 1 / (((n - m : ℕ) : ℝ) / 2) :=
              div_le_div_of_nonneg_left zero_le_one hpos_k hdiff
        _ = 2 / ((n - m : ℕ) : ℝ) := by ring
    calc ∑ n ∈ Finset.Icc (m + 1) (2 * m + 1), (1 : ℝ) / |x - (n : ℝ)|
        ≤ ∑ k ∈ Finset.Icc 1 (m + 1), (2 : ℝ) / (k : ℝ) := hre
      _ = 2 * ∑ k ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / (k : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 2 * (1 + Real.log ((m + 1 : ℕ) : ℝ)) := by
            gcongr; exact sum_Icc_one_div_le_one_add_log (by omega)
  have hlogm : Real.log (m : ℝ) ≤ Real.log x :=
    Real.log_le_log (by positivity) (by dsimp only [x]; linarith)
  have hlogm1 : Real.log ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.log x := by
    have hle2x : ((m + 1 : ℕ) : ℝ) ≤ 2 * x := by
      dsimp only [x]; push_cast
      have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    calc Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log (2 * x) := Real.log_le_log (by positivity) hle2x
      _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx_pos.ne'
      _ ≤ 2 * Real.log x := by linarith
  have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log x := by
    rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlogx_ge
  nlinarith

/-- Elementary upper bound `∑' n : ℕ, 1 / (n : ℝ) ^ c ≤ 1 + 1 / (c - 1)` for `1 < c`. -/
private lemma tsum_one_div_nat_rpow_le {c : ℝ} (hc : 1 < c) :
    ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ c ≤ 1 + 1 / (c - 1) := by
  have hc_re : 1 < (c : ℂ).re := by simpa using hc
  have hzeta : riemannZeta (c : ℂ) = ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ c : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hc_re, Complex.ofReal_tsum]
    congr 1 with n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [(by linarith : c ≠ 0), (by exact_mod_cast (by linarith : c ≠ 0) : (c : ℂ) ≠ 0)]
    · rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg n),
        Complex.ofReal_natCast]
  have hre : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ c = (riemannZeta (c : ℂ)).re := by
    rw [hzeta, Complex.ofReal_re]
  rw [hre]
  exact (Complex.re_le_norm _).trans
    (by simpa using RiemannZeta.norm_riemannZeta_le_one_add_inv hc_re)

/-- Near-range Perron kernel error bound for uniformly bounded coefficients `‖f n‖ ≤ B` at
half-integer `x = m + 1/2` (`m ≥ 2`), `c = 1 + 1 / log x`, `T ≥ 2`. -/
private lemma perron_near_sum_le {f : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ n : ℕ, ‖f n‖ ≤ B)
    {m : ℕ} {T : ℝ} (hm : 2 ≤ m) (hT : 2 ≤ T) :
    let x : ℝ := (m : ℝ) + 1 / 2
    let c : ℝ := 1 + 1 / Real.log x
    let S_near : Finset ℕ := (Finset.Icc 1 (2 * m + 1)).filter fun n ↦
      x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x
    ∑ n ∈ S_near, ‖f n‖ * ((x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|)) ≤
      ((2 : ℝ) ^ (1 + 1 / Real.log 2) * (32 / π) * (1 + 1 / Real.log 2)) *
        B * (x * Real.log x / T) := by
  intro x c S_near
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hx2 : 2 ≤ x := by
    have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp only [x]; linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx_pos : 0 < Real.log x := hlog2.trans_le hlogx_ge
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_le : c ≤ 1 + 1 / Real.log 2 := by dsimp only [c]; gcongr
  have hterm : ∀ n ∈ S_near,
      ‖f n‖ * ((x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|)) ≤
      (B * (2 : ℝ) ^ (1 + 1 / Real.log 2) * (2 * x) / (π * T)) * (1 / |x - (n : ℝ)|) := by
    intro n hn
    obtain ⟨hIcc, hlo, hhi⟩ := Finset.mem_filter.mp hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hIcc).1
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hxn_le : (x / (n : ℝ)) ^ c ≤ (2 : ℝ) ^ (1 + 1 / Real.log 2) := by
      have h2 : x / (n : ℝ) ≤ 2 := (div_le_iff₀ hn_rpos).mpr (by linarith)
      calc (x / (n : ℝ)) ^ c ≤ (2 : ℝ) ^ c :=
              Real.rpow_le_rpow (div_nonneg hx_pos.le hn_rpos.le) h2 hc_pos.le
        _ ≤ (2 : ℝ) ^ (1 + 1 / Real.log 2) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two hc_le
    have hlog_lo : |x - (n : ℝ)| / (2 * x) ≤ |Real.log (x / (n : ℝ))| :=
      abs_sub_div_le_abs_log_div hx_pos hn_rpos hhi
    have habs_pos : 0 < |x - (n : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (by
      intro hEq
      have h1 : (m : ℝ) < (n : ℝ) := by dsimp only [x] at hEq; linarith
      have h2 : (n : ℝ) < ((m + 1 : ℕ) : ℝ) := by dsimp only [x] at hEq; push_cast; linarith
      have h1' : m < n := Nat.cast_lt.mp h1
      have h2' : n < m + 1 := Nat.cast_lt.mp h2
      omega))
    have hdiv_le : (x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|) ≤
        (2 : ℝ) ^ (1 + 1 / Real.log 2) / (π * T * (|x - (n : ℝ)| / (2 * x))) :=
      div_le_div₀ (by positivity) hxn_le (by positivity) (by gcongr)
    calc ‖f n‖ * ((x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|))
        ≤ B * ((2 : ℝ) ^ (1 + 1 / Real.log 2) / (π * T * (|x - (n : ℝ)| / (2 * x)))) :=
          mul_le_mul (hf n) hdiv_le (by positivity) hB
      _ = (B * (2 : ℝ) ^ (1 + 1 / Real.log 2) * (2 * x) / (π * T)) *
            (1 / |x - (n : ℝ)|) := by field_simp
  calc ∑ n ∈ S_near, ‖f n‖ * ((x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|))
      ≤ ∑ n ∈ S_near,
          (B * (2 : ℝ) ^ (1 + 1 / Real.log 2) * (2 * x) / (π * T)) * (1 / |x - (n : ℝ)|) :=
        Finset.sum_le_sum hterm
    _ = (B * (2 : ℝ) ^ (1 + 1 / Real.log 2) * (2 * x) / (π * T)) *
          ∑ n ∈ S_near, (1 / |x - (n : ℝ)|) := (Finset.mul_sum _ _ _).symm
    _ ≤ (B * (2 : ℝ) ^ (1 + 1 / Real.log 2) * (2 * x) / (π * T)) *
          (16 * (1 + 1 / Real.log 2) * Real.log x) := by
        gcongr; exact sum_near_inv_abs_sub_le hm
    _ = ((2 : ℝ) ^ (1 + 1 / Real.log 2) * (32 / π) * (1 + 1 / Real.log 2)) *
          B * (x * Real.log x / T) := by ring

/-- Splitting a nonnegative series along a finite set `S` when `g n ≤ h n` outside `S` for a
summable nonnegative majorant `h`. -/
private lemma tsum_le_finset_add_majorant {g h : ℕ → ℝ} {S : Finset ℕ}
    (hg_nn : ∀ n, 0 ≤ g n) (hh_nn : ∀ n, 0 ≤ h n) (hh_sum : Summable h)
    (hout : ∀ n, n ∉ S → g n ≤ h n) :
    ∑' n : ℕ, g n ≤ (∑ n ∈ S, g n) + ∑' n : ℕ, h n := by
  have hfin : Summable fun n : ℕ ↦ if n ∈ S then g n else 0 :=
    summable_of_ne_finset_zero (s := S) fun n hn ↦ by simp [hn]
  have hg_sum : Summable g := by
    refine Summable.of_nonneg_of_le hg_nn (fun n ↦ ?_) (hh_sum.add hfin)
    by_cases hn : n ∈ S
    · simp only [hn, ↓reduceIte]; linarith [hh_nn n]
    · simp only [hn, ↓reduceIte, add_zero]; exact hout n hn
  have hcomp : Summable fun n : ℕ ↦ if n ∈ S then 0 else g n := by
    refine (hg_sum.sub hfin).congr fun n ↦ ?_
    by_cases hn : n ∈ S <;> simp [hn]
  have hpart : ∑' n : ℕ, g n = (∑ n ∈ S, g n) + ∑' n : ℕ, (if n ∈ S then 0 else g n) := by
    have hsum_ite : ∑ n ∈ S, g n = ∑' n : ℕ, if n ∈ S then g n else 0 := by
      rw [tsum_eq_sum (s := S) (fun n hn ↦ by simp [hn])]
      exact Finset.sum_congr rfl fun n hn ↦ by simp [hn]
    rw [hsum_ite, ← hfin.tsum_add hcomp]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : n ∈ S <;> simp [hn]
  rw [hpart]
  refine add_le_add le_rfl (Summable.tsum_le_tsum (fun n ↦ ?_) hcomp hh_sum)
  by_cases hn : n ∈ S
  · simp only [hn, ↓reduceIte]; exact hh_nn n
  · simp only [hn, ↓reduceIte]; exact hout n hn

/-- **Effective truncated Perron formula error bound for uniformly bounded coefficients**:
there exists an absolute constant $C > 0$ such that for any $f : \mathbb{N} \to \mathbb{C}$ with
$\lVert f(n) \rVert \le B$ ($B \ge 0$), any integer $m \ge 2$, and any truncation height $T \ge 2$,
setting $x = m + 1 / 2$ and $c = 1 + 1 / \log x$,
$$\left\lVert \frac{1}{2\pi} \int_{-T}^{T} L(f, c + it)\,\frac{x^{c+it}}{c+it}\,dt
  - \sum_{n=1}^{m} f(n) \right\rVert \le C B\,\frac{x \log x}{T}.$$ -/
theorem exists_perron_bounded_error_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℕ → ℂ) (B : ℝ), 0 ≤ B → (∀ n : ℕ, ‖f n‖ ≤ B) →
      ∀ (m : ℕ) (T : ℝ), 2 ≤ m → 2 ≤ T →
        let x : ℝ := (m : ℝ) + 1 / 2
        let c : ℝ := 1 + 1 / Real.log x
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            (∫ t in (-T)..T, LSeries f ((c : ℂ) + (t : ℂ) * Complex.I) *
              TauCeti.perronIntegrand x c t) - ∑ n ∈ Finset.Icc 1 m, f n‖ ≤
          C * B * (x * Real.log x / T) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_tail : ℝ := Real.exp 1 * (1 / Real.log 2 + 1) / (π * Real.log 2)
  set C_near : ℝ := (2 : ℝ) ^ (1 + 1 / Real.log 2) * (32 / π) * (1 + 1 / Real.log 2)
  refine ⟨C_tail + C_near, by positivity, fun f B hB hf m T hm hT ↦ ?_⟩
  set x : ℝ := (m : ℝ) + 1 / 2
  have hx2 : 2 ≤ x := by
    have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp only [x]; linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx_pos : 0 < Real.log x := hlog2.trans_le hlogx_ge
  set c : ℝ := 1 + 1 / Real.log x
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlogx_pos]
  have hc_pos : 0 < c := by linarith
  have hinv_sum : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ c := by
    have hs : Summable fun n : ℕ ↦ (n : ℝ) ^ (-c) :=
      Real.summable_nat_rpow.mpr (by linarith)
    refine hs.congr fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [(by linarith : c ≠ 0), (by linarith : -c ≠ 0)]
    · rw [Real.rpow_neg (Nat.cast_nonneg n), one_div]
  have hLsum : LSeriesSummable f (c : ℂ) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hinv_sum.mul_left B)
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [↓reduceIte, Nat.cast_zero, Real.zero_rpow hc_pos.ne', div_zero, mul_zero, le_rfl]
    · simp only [hn, ↓reduceIte, ofReal_re]
      have hdiv : ‖f n‖ / (n : ℝ) ^ c ≤ B / (n : ℝ) ^ c :=
        div_le_div_of_nonneg_right (hf n) (Real.rpow_nonneg (Nat.cast_nonneg n) c)
      simpa [div_eq_mul_inv] using hdiv
  have hoff : ∀ n : ℕ, f n ≠ 0 → x ≠ (n : ℝ) := by
    intro n _ hEq
    have h1 : (m : ℝ) < x := by dsimp only [x]; linarith
    have h2 : x < ((m + 1 : ℕ) : ℝ) := by dsimp only [x]; push_cast; linarith
    rw [hEq] at h1 h2
    have h1' : m < n := Nat.cast_lt.mp h1
    have h2' : n < m + 1 := Nat.cast_lt.mp h2
    omega
  have hceil : ⌈x⌉₊ = m + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero m)]
    exact ⟨by dsimp only [x]; push_cast; linarith, by dsimp only [x]; push_cast; linarith⟩
  have hIco : Finset.Ico 1 ⌈x⌉₊ = Finset.Icc 1 m := by
    rw [hceil]; ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hper := TauCeti.norm_truncatedPerron_LSeries_sub_sum_le
    (f := f) (T := T) hx_pos hc_pos (by linarith) hoff hLsum
  rw [hIco] at hper
  dsimp only
  refine hper.trans ?_
  set g : ℕ → ℝ := fun n ↦ ‖f n‖ * ((x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|))
  set S_near : Finset ℕ := (Finset.Icc 1 (2 * m + 1)).filter fun n ↦
    x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x
  have hxc : x ^ c = x * Real.exp 1 := by
    dsimp only [c]
    rw [Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos,
      mul_one_div_cancel hlogx_pos.ne']
  have hg_out : ∀ n : ℕ, n ∉ S_near →
      g n ≤ (B * x * Real.exp 1 / (π * T * Real.log 2)) * ((1 : ℝ) / (n : ℝ) ^ c) := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp only [g, Nat.cast_zero, div_zero, Real.zero_rpow hc_pos.ne', zero_div, mul_zero]
      positivity
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hlog_ge : Real.log 2 ≤ |Real.log (x / (n : ℝ))| := by
      have hnot : ¬ (x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x) := by
        intro h
        apply hn
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn_pos, ?_⟩, h⟩
        have h2x : (2 * m + 1 : ℝ) = 2 * x := by dsimp only [x]; ring
        have : (n : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact Nat.cast_le.mp this
      rcases lt_or_ge (n : ℝ) (x / 2) with hlt | hge
      · have h2 : 2 ≤ x / (n : ℝ) := (le_div_iff₀ hn_rpos).mpr (by linarith)
        rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
        exact Real.log_le_log (by norm_num) h2
      · have hgt : 2 * x < (n : ℝ) := by
          by_contra hle; push Not at hle; exact hnot ⟨hge, hle⟩
        have h2 : 2 ≤ (n : ℝ) / x := (le_div_iff₀ hx_pos).mpr (by linarith)
        have hneg : Real.log (x / (n : ℝ)) = -Real.log ((n : ℝ) / x) := by
          rw [← Real.log_inv, inv_div]
        rw [hneg, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith))]
        exact Real.log_le_log (by norm_num) h2
    dsimp only [g]
    rw [Real.div_rpow hx_pos.le hn_rpos.le, hxc]
    have hle1 : (x * Real.exp 1 / (n : ℝ) ^ c) / (π * T * |Real.log (x / (n : ℝ))|) ≤
        (x * Real.exp 1 / (n : ℝ) ^ c) / (π * T * Real.log 2) := by gcongr
    have hmul : ‖f n‖ * ((x * Real.exp 1 / (n : ℝ) ^ c) / (π * T * |Real.log (x / (n : ℝ))|)) ≤
        B * ((x * Real.exp 1 / (n : ℝ) ^ c) / (π * T * Real.log 2)) :=
      mul_le_mul (hf n) hle1 (by positivity) hB
    exact hmul.trans_eq (by ring)
  have hg_split : ∑' n : ℕ, g n ≤
      (∑ n ∈ S_near, g n) +
      (B * x * Real.exp 1 / (π * T * Real.log 2)) * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ c := by
    rw [← tsum_mul_left]
    exact tsum_le_finset_add_majorant (fun _ ↦ by dsimp only [g]; positivity)
      (fun _ ↦ by positivity) (hinv_sum.mul_left _) hg_out
  have htsum_bd : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ c ≤ (1 / Real.log 2 + 1) * Real.log x := by
    have h1 := tsum_one_div_nat_rpow_le hc_gt1
    have hc_sub : 1 / (c - 1) = Real.log x := by
      dsimp only [c]; rw [add_sub_cancel_left, one_div_one_div]
    have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log x := by
      rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlogx_ge
    linarith
  have htail_bd : (B * x * Real.exp 1 / (π * T * Real.log 2)) *
      ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ c ≤ C_tail * B * (x * Real.log x / T) := by
    calc (B * x * Real.exp 1 / (π * T * Real.log 2)) * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ c
        ≤ (B * x * Real.exp 1 / (π * T * Real.log 2)) * ((1 / Real.log 2 + 1) * Real.log x) := by
          gcongr
      _ = C_tail * B * (x * Real.log x / T) := by dsimp only [C_tail]; ring
  have hnear_bd : ∑ n ∈ S_near, g n ≤ C_near * B * (x * Real.log x / T) :=
    perron_near_sum_le hB hf hm hT
  calc ∑' n : ℕ, g n
      ≤ (∑ n ∈ S_near, g n) +
          (B * x * Real.exp 1 / (π * T * Real.log 2)) * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ c := hg_split
    _ ≤ C_near * B * (x * Real.log x / T) + C_tail * B * (x * Real.log x / T) :=
          add_le_add hnear_bd htail_bd
    _ = (C_tail + C_near) * B * (x * Real.log x / T) := by ring

end RiemannZeta

/-! ### 2. Mertens Growth Bounds Under the Quasi-Riemann Hypothesis -/

namespace QuasiRiemannHypothesis

/-- Under `QuasiRiemannHypothesis σ` ($\sigma \ge 0$), the entire function `riemannZeta₁`
satisfies `riemannZeta₁ s ≠ 0` on the entire open half-plane $\mathrm{Re}(s) > \sigma$. -/
private lemma riemannZeta₁_ne_zero_of_lt_re {σ : ℝ} (hQRH : QuasiRiemannHypothesis σ)
    (hσ : 0 ≤ σ) {s : ℂ} (hs : σ < s.re) : riemannZeta₁ s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1; rw [riemannZeta₁_one]; exact one_ne_zero
  · intro h0
    have hζ : riemannZeta s = 0 := by rw [riemannZeta_eq_inv_sub_mul hs1, h0, mul_zero]
    exact hQRH.riemannZeta_ne_zero_of_lt_re (hσ.trans_lt hs) hs hs1 hζ

/-- Unified vertical-strip upper bound on `‖(s - 1) * (riemannZeta₁ s)⁻¹‖` for ALL `s` with
`σ + d ≤ s.re` (including `|s.im| ≤ 1`), obtained by combining the vertical-strip reciprocal bound
with the uniform `Re s ≥ 3/2` bound and compactness on `[σ + d, 3/2] × [-1, 1]`. -/
private lemma exists_norm_sub_one_mul_inv_riemannZeta₁_le {σ : ℝ}
    (hQRH : QuasiRiemannHypothesis σ) (hσ_lo : 1 / 2 ≤ σ) (hσ_hi : σ ≤ 1)
    {d η : ℝ} (hd : 0 < d) (hη : 0 < η) :
    ∃ C > 0, ∀ s : ℂ, σ + d ≤ s.re →
      ‖(s - 1) * (riemannZeta₁ s)⁻¹‖ ≤ C * (|s.im| + 2) ^ η := by
  obtain ⟨C₁, hC₁, hstrip⟩ := hQRH.exists_inv_norm_riemannZeta_le_rpow_of_le_re hσ_lo hσ_hi hd hη
  obtain ⟨C₂, hC₂, hhalf⟩ := RiemannZeta.inv_norm_riemannZeta_le_of_three_halves_le_re
  let K : Set ℂ := Set.Icc (σ + d) (3 / 2) ×ℂ Set.Icc (-1 : ℝ) 1
  have hK_compact : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK_cont : ContinuousOn (fun s : ℂ ↦ (s - 1) * (riemannZeta₁ s)⁻¹) K := by
    refine (continuous_id.sub continuous_const).continuousOn.mul ?_
    refine differentiable_riemannZeta₁.continuous.continuousOn.inv₀ fun s hs ↦ ?_
    exact riemannZeta₁_ne_zero_of_lt_re hQRH (by linarith) (by linarith [hs.1.1])
  obtain ⟨C₃, hC₃⟩ := hK_compact.exists_bound_of_continuousOn hK_cont
  let C : ℝ := max C₁ (max C₂ (max C₃ 1))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨C, hC_pos, fun s hs ↦ ?_⟩
  have hrpow_ge1 : (1 : ℝ) ≤ (|s.im| + 2) ^ η :=
    Real.one_le_rpow (by linarith [abs_nonneg s.im]) hη.le
  by_cases him : 1 ≤ |s.im|
  · have hs1 : s ≠ 1 := fun h ↦ by rw [h, Complex.one_im, abs_zero] at him; linarith
    rw [← inv_riemannZeta_eq_sub_mul_of_ne_one hs1, norm_inv]
    exact (hstrip s hs him).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at him
    by_cases hre : 3 / 2 ≤ s.re
    · have hs1 : s ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hre; linarith
      rw [← inv_riemannZeta_eq_sub_mul_of_ne_one hs1, norm_inv]
      have hC₂_le : C₂ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      calc ‖riemannZeta s‖⁻¹ ≤ C₂ := hhalf s hre
        _ = C₂ * 1 := (mul_one _).symm
        _ ≤ C * (|s.im| + 2) ^ η := mul_le_mul hC₂_le hrpow_ge1 zero_le_one hC_pos.le
    · push Not at hre
      have hsK : s ∈ K := ⟨⟨hs, hre.le⟩, abs_le.mp him.le⟩
      have hC₃_le : C₃ ≤ C :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      calc ‖(s - 1) * (riemannZeta₁ s)⁻¹‖ ≤ C₃ := hC₃ s hsK
        _ ≤ C := hC₃_le
        _ = C * 1 := (mul_one _).symm
        _ ≤ C * (|s.im| + 2) ^ η := mul_le_mul_of_nonneg_left hrpow_ge1 hC_pos.le

/-- Exact integral `∫ t in (-T)..T, 1 / (1 + |t|) = 2 * Real.log (1 + T)` for `0 < T`. -/
private lemma integral_inv_one_add_abs {T : ℝ} (hT : 0 < T) :
    ∫ t in (-T)..T, (1 : ℝ) / (1 + |t|) = 2 * Real.log (1 + T) := by
  have hcont : Continuous fun t : ℝ ↦ (1 : ℝ) / (1 + |t|) :=
    continuous_const.div (continuous_const.add continuous_abs) fun t ↦
      (by positivity : (0 : ℝ) < 1 + |t|).ne'
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hpos : ∫ t in (0 : ℝ)..T, (1 : ℝ) / (1 + |t|) = Real.log (1 + T) := by
    have hcongr : ∫ t in (0 : ℝ)..T, (1 : ℝ) / (1 + |t|) = ∫ t in (0 : ℝ)..T, (1 + t)⁻¹ := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT.le] at ht
      rw [abs_of_nonneg ht.1, one_div]
    rw [hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ Real.log (1 + t)) (f' := fun t ↦ (1 + t)⁻¹)
      (fun t ht ↦ by
        rw [Set.uIcc_of_le hT.le] at ht
        have hne : 1 + id t ≠ 0 := by simp only [id_eq]; linarith [ht.1]
        simpa using ((hasDerivAt_id t).const_add 1).log hne)
      ((continuousOn_const.add continuousOn_id).inv₀ fun t ht ↦ by
        rw [Set.uIcc_of_le hT.le] at ht
        change (1 : ℝ) + t ≠ 0; linarith [ht.1]).intervalIntegrable
    simpa using hftc
  have hneg : ∫ t in (-T)..(0 : ℝ), (1 : ℝ) / (1 + |t|) =
      ∫ t in (0 : ℝ)..T, (1 : ℝ) / (1 + |t|) := by
    simpa only [neg_zero, abs_neg] using
      (intervalIntegral.integral_comp_neg (f := fun t : ℝ ↦ (1 : ℝ) / (1 + |t|))
        (a := 0) (b := T)).symm
  rw [hneg, hpos]; ring

/-- Horizontal-edge estimate for the shifted Perron rectangle integrand of $\zeta(s)^{-1}$ on
`[α, c] + y * I` when `|y| = x'` and `x' ≥ 2`. -/
private lemma norm_horiz_moebius_edge_le {α η C_inv x' y : ℝ}
    (hα_pos : 0 < α) (hα_lt1 : α < 1) (hη : 0 < η) (hC_inv : 0 < C_inv)
    (hx2 : 2 ≤ x') (hy : |y| = x')
    (hinv_bd : ∀ s : ℂ, α ≤ s.re → ‖(s - 1) * (riemannZeta₁ s)⁻¹‖ ≤ C_inv * (|s.im| + 2) ^ η) :
    let c : ℝ := 1 + 1 / Real.log x'
    ‖∫ u in α..c,
        ((u : ℂ) + (y : ℂ) * I - 1) * (riemannZeta₁ ((u : ℂ) + (y : ℂ) * I))⁻¹ *
          (x' : ℂ) ^ ((u : ℂ) + (y : ℂ) * I) / ((u : ℂ) + (y : ℂ) * I)‖ ≤
      C_inv * 2 ^ η * Real.exp 1 * (1 + 1 / Real.log 2) * x' ^ η := by
  intro c
  have hx_pos : 0 < x' := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx_ge : Real.log 2 ≤ Real.log x' := Real.log_le_log (by norm_num) hx2
  have hlogx_pos : 0 < Real.log x' := hlog2.trans_le hlogx_ge
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlogx_pos]
  have hc_le : c ≤ 1 + 1 / Real.log 2 := by dsimp only [c]; gcongr
  have hxc : x' ^ c = x' * Real.exp 1 := by
    dsimp only [c]
    rw [Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos,
      mul_one_div_cancel hlogx_pos.ne']
  have hbd : ∀ u ∈ Set.uIoc α c,
      ‖((u : ℂ) + (y : ℂ) * I - 1) * (riemannZeta₁ ((u : ℂ) + (y : ℂ) * I))⁻¹ *
        (x' : ℂ) ^ ((u : ℂ) + (y : ℂ) * I) / ((u : ℂ) + (y : ℂ) * I)‖ ≤
      C_inv * 2 ^ η * Real.exp 1 * x' ^ η := by
    intro u hu
    rw [Set.uIoc_of_le (by linarith)] at hu
    set s : ℂ := (u : ℂ) + (y : ℂ) * I
    have hs_re : s.re = u := by simp [s]
    have hs_im : s.im = y := by simp [s]
    have hinv : ‖(s - 1) * (riemannZeta₁ s)⁻¹‖ ≤ C_inv * 2 ^ η * x' ^ η := by
      have h1 := hinv_bd s (by rw [hs_re]; exact hu.1.le)
      rw [hs_im, hy] at h1
      have h2x : (x' + 2) ^ η ≤ 2 ^ η * x' ^ η := by
        rw [← Real.mul_rpow (by norm_num) hx_pos.le]
        exact Real.rpow_le_rpow (by linarith) (by linarith) hη.le
      calc ‖(s - 1) * (riemannZeta₁ s)⁻¹‖ ≤ C_inv * (x' + 2) ^ η := h1
        _ ≤ C_inv * (2 ^ η * x' ^ η) := mul_le_mul_of_nonneg_left h2x hC_inv.le
        _ = C_inv * 2 ^ η * x' ^ η := by ring
    have hpow : ‖(x' : ℂ) ^ s‖ ≤ x' * Real.exp 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hs_re, ← hxc]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hu.2
    have hden : x' ≤ ‖s‖ := by
      calc x' = |y| := hy.symm
        _ = |s.im| := by rw [hs_im]
        _ ≤ ‖s‖ := Complex.abs_im_le_norm s
    rw [norm_div, norm_mul]
    calc ‖(s - 1) * (riemannZeta₁ s)⁻¹‖ * ‖(x' : ℂ) ^ s‖ / ‖s‖
        ≤ (C_inv * 2 ^ η * x' ^ η) * (x' * Real.exp 1) / x' :=
          div_le_div₀ (by positivity)
            (mul_le_mul hinv hpow (norm_nonneg _) (by positivity)) hx_pos hden
      _ = C_inv * 2 ^ η * Real.exp 1 * x' ^ η := by field_simp
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  have hlen : |c - α| ≤ 1 + 1 / Real.log 2 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  calc ‖∫ u in α..c,
        ((u : ℂ) + (y : ℂ) * I - 1) * (riemannZeta₁ ((u : ℂ) + (y : ℂ) * I))⁻¹ *
          (x' : ℂ) ^ ((u : ℂ) + (y : ℂ) * I) / ((u : ℂ) + (y : ℂ) * I)‖
      ≤ C_inv * 2 ^ η * Real.exp 1 * x' ^ η * |c - α| := hnorm
    _ ≤ C_inv * 2 ^ η * Real.exp 1 * x' ^ η * (1 + 1 / Real.log 2) := by gcongr
    _ = C_inv * 2 ^ η * Real.exp 1 * (1 + 1 / Real.log 2) * x' ^ η := by ring

/-- Left vertical-edge estimate for the shifted Perron rectangle integrand of $\zeta(s)^{-1}$ on
`α + [-x', x'] * I` when `1 / 2 ≤ α` and `x' ≥ 2`. -/
private lemma norm_left_moebius_edge_le {α η C_inv x' : ℝ}
    (hα_lo : 1 / 2 ≤ α) (hη : 0 < η) (hC_inv : 0 < C_inv) (hx2 : 2 ≤ x')
    (hinv_bd : ∀ s : ℂ, α ≤ s.re → ‖(s - 1) * (riemannZeta₁ s)⁻¹‖ ≤ C_inv * (|s.im| + 2) ^ η) :
    ‖∫ t in (-x')..x',
        ((α : ℂ) + (t : ℂ) * I - 1) * (riemannZeta₁ ((α : ℂ) + (t : ℂ) * I))⁻¹ *
          (x' : ℂ) ^ ((α : ℂ) + (t : ℂ) * I) / ((α : ℂ) + (t : ℂ) * I)‖ ≤
      (16 * C_inv * 2 ^ η / η) * x' ^ (α + 2 * η) := by
  have hx_pos : 0 < x' := by linarith
  have hle_int : ‖∫ t in (-x')..x',
        ((α : ℂ) + (t : ℂ) * I - 1) * (riemannZeta₁ ((α : ℂ) + (t : ℂ) * I))⁻¹ *
          (x' : ℂ) ^ ((α : ℂ) + (t : ℂ) * I) / ((α : ℂ) + (t : ℂ) * I)‖ ≤
      ∫ t in (-x')..x', (4 * C_inv * 2 ^ η * x' ^ (α + η)) * ((1 : ℝ) / (1 + |t|)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ ?_
    · filter_upwards with t ht
      have ht_abs : |t| ≤ x' := abs_le.mpr ⟨ht.1.le, ht.2⟩
      set s : ℂ := (α : ℂ) + (t : ℂ) * I
      have hs_re : s.re = α := by simp [s]
      have hs_im : s.im = t := by simp [s]
      have hinv : ‖(s - 1) * (riemannZeta₁ s)⁻¹‖ ≤ C_inv * 2 ^ η * x' ^ η := by
        have h1 := hinv_bd s (by rw [hs_re])
        rw [hs_im] at h1
        have h2x : (|t| + 2) ^ η ≤ 2 ^ η * x' ^ η := by
          rw [← Real.mul_rpow (by norm_num) hx_pos.le]
          exact Real.rpow_le_rpow (by positivity) (by linarith) hη.le
        calc ‖(s - 1) * (riemannZeta₁ s)⁻¹‖ ≤ C_inv * (|t| + 2) ^ η := h1
          _ ≤ C_inv * (2 ^ η * x' ^ η) := mul_le_mul_of_nonneg_left h2x hC_inv.le
          _ = C_inv * 2 ^ η * x' ^ η := by ring
      have hpow : ‖(x' : ℂ) ^ s‖ = x' ^ α := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hs_re]
      have hden : (1 + |t|) / 4 ≤ ‖s‖ := by
        have h1 : (1 / 2 : ℝ) ≤ ‖s‖ := by
          have := Complex.abs_re_le_norm s
          rw [hs_re, abs_of_pos (by linarith)] at this
          linarith
        have h2 : |t| ≤ ‖s‖ := by simpa [hs_im] using Complex.abs_im_le_norm s
        linarith
      rw [norm_div, norm_mul, hpow]
      have hmul_pow : x' ^ η * x' ^ α = x' ^ (α + η) := by
        rw [mul_comm, ← Real.rpow_add hx_pos]
      have hpos_t : (0 : ℝ) < 1 + |t| := by positivity
      calc ‖(s - 1) * (riemannZeta₁ s)⁻¹‖ * x' ^ α / ‖s‖
          ≤ (C_inv * 2 ^ η * x' ^ η) * x' ^ α / ((1 + |t|) / 4) :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) hden
        _ = (4 * C_inv * 2 ^ η * (x' ^ η * x' ^ α)) * ((1 : ℝ) / (1 + |t|)) := by
            field_simp [hpos_t.ne']
        _ = (4 * C_inv * 2 ^ η * x' ^ (α + η)) * ((1 : ℝ) / (1 + |t|)) := by rw [hmul_pow]
    · exact (continuous_const.mul (continuous_const.div
        (continuous_const.add continuous_abs) fun t ↦
          (by positivity : (0 : ℝ) < 1 + |t|).ne')).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, integral_inv_one_add_abs hx_pos] at hle_int
  have hlog1x : Real.log (1 + x') ≤ 2 * Real.log x' := by
    have h1 : 1 + x' ≤ x' ^ 2 := by nlinarith
    calc Real.log (1 + x') ≤ Real.log (x' ^ 2) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log x' := by rw [Real.log_pow]; ring
  have hlog_rpow : Real.log x' ≤ (1 / η) * x' ^ η := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos η)
    rw [Real.log_rpow hx_pos] at h1
    have h2 : η * Real.log x' ≤ x' ^ η := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg zero_le_one hη.le)
    rw [one_div, inv_mul_cancel_left₀ hη.ne', ← one_div] at h3
    exact h3
  have hlog_comb : 2 * Real.log (1 + x') ≤ (4 / η) * x' ^ η := by
    calc 2 * Real.log (1 + x') ≤ 2 * (2 * Real.log x') := by gcongr
      _ ≤ 2 * (2 * ((1 / η) * x' ^ η)) := by gcongr
      _ = (4 / η) * x' ^ η := by ring
  have hpow_add : x' ^ (α + η) * x' ^ η = x' ^ (α + 2 * η) := by
    rw [← Real.rpow_add hx_pos]; congr 1; ring
  calc ‖∫ t in (-x')..x',
        ((α : ℂ) + (t : ℂ) * I - 1) * (riemannZeta₁ ((α : ℂ) + (t : ℂ) * I))⁻¹ *
          (x' : ℂ) ^ ((α : ℂ) + (t : ℂ) * I) / ((α : ℂ) + (t : ℂ) * I)‖
      ≤ (4 * C_inv * 2 ^ η * x' ^ (α + η)) * (2 * Real.log (1 + x')) := hle_int
    _ ≤ (4 * C_inv * 2 ^ η * x' ^ (α + η)) * ((4 / η) * x' ^ η) := by gcongr
    _ = (16 * C_inv * 2 ^ η / η) * (x' ^ (α + η) * x' ^ η) := by ring
    _ = (16 * C_inv * 2 ^ η / η) * x' ^ (α + 2 * η) := by rw [hpow_add]

/-- Rectangular Cauchy-Goursat contour shift for the truncated Perron integral of $\zeta(s)^{-1}$
on `[α, c] × [-x', x']` under `QuasiRiemannHypothesis σ` (`σ < α < 1 < c`). -/
private lemma norm_right_moebius_edge_le_of_cauchy {σ α x' c : ℝ}
    (hQRH : QuasiRiemannHypothesis σ) (hσ_nn : 0 ≤ σ) (hσα : σ < α) (hαc : α ≤ c) (hc1 : 1 < c)
    (hx'_pos : 0 < x') :
    let G : ℂ → ℂ := fun s ↦ (s - 1) * (riemannZeta₁ s)⁻¹ * (x' : ℂ) ^ s / s
    ‖∫ t in (-x')..x', LSeries ↗μ ((c : ℂ) + (t : ℂ) * I) * TauCeti.perronIntegrand x' c t‖ ≤
      ‖∫ t in (-x')..x', G ((α : ℂ) + (t : ℂ) * I)‖ +
      ‖∫ u in α..c, G ((u : ℂ) + (x' : ℂ) * I)‖ +
      ‖∫ u in α..c, G ((u : ℂ) + ((-x' : ℝ) : ℂ) * I)‖ := by
  intro G
  let z_bl : ℂ := (α : ℂ) - (x' : ℂ) * I
  let w_tr : ℂ := (c : ℂ) + (x' : ℂ) * I
  have hz_re : z_bl.re = α := by simp [z_bl]
  have hz_im : z_bl.im = -x' := by simp [z_bl]
  have hw_re : w_tr.re = c := by simp [w_tr]
  have hw_im : w_tr.im = x' := by simp [w_tr]
  have hG_diff :
      DifferentiableOn ℂ G (Set.uIcc z_bl.re w_tr.re ×ℂ Set.uIcc z_bl.im w_tr.im) := by
    intro s hs
    rw [Complex.mem_reProdIm, hz_re, hw_re, Set.uIcc_of_le hαc] at hs
    have hs_gt : σ < s.re := lt_of_lt_of_le hσα hs.1.1
    have hs_ne0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs_gt; linarith
    have hζ₁_ne0 : riemannZeta₁ s ≠ 0 := riemannZeta₁_ne_zero_of_lt_re hQRH hσ_nn hs_gt
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (w - 1) * (riemannZeta₁ w)⁻¹) s :=
      (differentiableAt_id.sub (differentiableAt_const 1)).mul
        ((differentiable_riemannZeta₁ s).inv hζ₁_ne0)
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ (x' : ℂ) ^ w) s :=
      (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hx'_pos.ne'))) s
    exact ((h1.mul h2).div differentiableAt_id hs_ne0).differentiableWithinAt
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G z_bl w_tr hG_diff
  rw [hz_re, hw_re, hz_im, hw_im] at hcauchy
  have hright_eq :
      ∫ t in (-x')..x', LSeries ↗μ ((c : ℂ) + (t : ℂ) * I) * TauCeti.perronIntegrand x' c t =
      ∫ t in (-x')..x', G ((c : ℂ) + (t : ℂ) * I) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hre_gt1 : 1 < ((c : ℂ) + (t : ℂ) * I).re := by simp [hc1]
    have hne1 : (c : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    rw [PaperLib.ArithmeticFunction.LSeries_moebius hre_gt1,
      inv_riemannZeta_eq_sub_mul_of_ne_one hne1,
      TauCeti.perronIntegrand_def]
    dsimp only [G]
    ring
  rw [hright_eq]
  have hrel : I * (∫ t in (-x')..x', G ((c : ℂ) + (t : ℂ) * I)) =
      I * (∫ t in (-x')..x', G ((α : ℂ) + (t : ℂ) * I)) +
      (∫ u in α..c, G ((u : ℂ) + (x' : ℂ) * I)) -
      (∫ u in α..c, G ((u : ℂ) + ((-x' : ℝ) : ℂ) * I)) := by
    simp only [smul_eq_mul, Complex.ofReal_neg] at hcauchy ⊢
    linear_combination hcauchy
  have h1 : ‖I * (∫ t in (-x')..x', G ((c : ℂ) + (t : ℂ) * I))‖ =
      ‖∫ t in (-x')..x', G ((c : ℂ) + (t : ℂ) * I)‖ := by simp
  have h2 : ‖I * (∫ t in (-x')..x', G ((α : ℂ) + (t : ℂ) * I))‖ =
      ‖∫ t in (-x')..x', G ((α : ℂ) + (t : ℂ) * I)‖ := by simp
  calc ‖∫ t in (-x')..x', G ((c : ℂ) + (t : ℂ) * I)‖
      = ‖I * (∫ t in (-x')..x', G ((α : ℂ) + (t : ℂ) * I)) +
          (∫ u in α..c, G ((u : ℂ) + (x' : ℂ) * I)) -
          (∫ u in α..c, G ((u : ℂ) + ((-x' : ℝ) : ℂ) * I))‖ := by rw [← h1, hrel]
    _ ≤ ‖I * (∫ t in (-x')..x', G ((α : ℂ) + (t : ℂ) * I)) +
          (∫ u in α..c, G ((u : ℂ) + (x' : ℂ) * I))‖ +
        ‖∫ u in α..c, G ((u : ℂ) + ((-x' : ℝ) : ℂ) * I)‖ := norm_sub_le _ _
    _ ≤ ‖I * (∫ t in (-x')..x', G ((α : ℂ) + (t : ℂ) * I))‖ +
        ‖∫ u in α..c, G ((u : ℂ) + (x' : ℂ) * I)‖ +
        ‖∫ u in α..c, G ((u : ℂ) + ((-x' : ℝ) : ℂ) * I)‖ := by gcongr; exact norm_add_le _ _
    _ = _ := by rw [h2]

/-- **Mertens bound from the Quasi-Riemann Hypothesis**: if `QuasiRiemannHypothesis σ` holds with
$1 / 2 \le \sigma \le 1$, then for every $\varepsilon > 0$,
$$M(x) = \sum_{1 \le n \le x} \mu(n) = O(x^{\sigma + \varepsilon}) \qquad (x \to \infty).$$ -/
theorem summatory_moebius_isBigO {σ : ℝ}
    (hQRH : QuasiRiemannHypothesis σ) (hσ_lo : 1 / 2 ≤ σ) (hσ_hi : σ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ) x)
      =O[Filter.atTop] fun x : ℝ ↦ x ^ (σ + ε) := by
  rcases eq_or_lt_of_le hσ_hi with rfl | hσ_lt1
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1, eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩⟩
    have hx_pos : 0 < x := by linarith
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _), one_mul,
      PaperLib.ArithmeticFunction.summatory_apply]
    calc |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((μ : ArithmeticFunction ℝ) n)|
        ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |((μ : ArithmeticFunction ℝ) n)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ by
          simpa using (show (|μ n| : ℝ) ≤ 1 by exact_mod_cast ArithmeticFunction.abs_moebius_le_one)
      _ = (⌊x⌋₊ : ℝ) := by simp
      _ ≤ x := Nat.floor_le hx_pos.le
      _ = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  · obtain ⟨C_per, hC_per, hper⟩ := RiemannZeta.exists_perron_bounded_error_le
    let d : ℝ := min (ε / 3) ((1 - σ) / 2)
    have hd_pos : 0 < d := lt_min (by linarith) (by linarith)
    let α : ℝ := σ + d
    have hα_lo : 1 / 2 ≤ α := by dsimp only [α]; linarith
    have hα_pos : 0 < α := by linarith
    have hα_lt1 : α < 1 := by
      have : d ≤ (1 - σ) / 2 := min_le_right _ _
      dsimp only [α]; linarith
    let η : ℝ := ε / 3
    have hη_pos : 0 < η := by positivity
    have hα_2η_le : α + 2 * η ≤ σ + ε := by
      have : d ≤ ε / 3 := min_le_left _ _
      dsimp only [α, η]; linarith
    obtain ⟨C_inv, hC_inv, hinv_bd⟩ :=
      exists_norm_sub_one_mul_inv_riemannZeta₁_le hQRH hσ_lo hσ_lt1.le hd_pos hη_pos
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    let C_h : ℝ := C_inv * 2 ^ η * Real.exp 1 * (1 + 1 / Real.log 2)
    let C_l : ℝ := 16 * C_inv * 2 ^ η / η
    let C_tot : ℝ := (2 * C_per + (C_l + 2 * C_h) / (2 * π)) * (2 : ℝ) ^ (σ + ε)
    rw [Asymptotics.isBigO_iff]
    refine ⟨C_tot, eventually_atTop.mpr ⟨2, fun x hx ↦ ?_⟩⟩
    have hx_pos : 0 < x := by linarith
    set m : ℕ := ⌊x⌋₊
    have hm2 : 2 ≤ m := Nat.le_floor (by exact_mod_cast hx)
    set x' : ℝ := (m : ℝ) + 1 / 2
    have hx'2 : 2 ≤ x' := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      dsimp only [x']; linarith
    have hx'_pos : 0 < x' := by linarith
    have hx'_le_2x : x' ≤ 2 * x := by
      have hm_le : (m : ℝ) ≤ x := Nat.floor_le hx_pos.le
      dsimp only [x']; linarith
    set c : ℝ := 1 + 1 / Real.log x'
    have hlogx'_pos : 0 < Real.log x' := Real.log_pos (by linarith)
    have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlogx'_pos]
    have hμ_bd : ∀ n : ℕ, ‖(↗μ : ℕ → ℂ) n‖ ≤ 1 := fun n ↦ by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hper_m := hper ↗μ 1 zero_le_one hμ_bd m x' hm2 hx'2
    dsimp only at hper_m
    have hper_simp : ‖((2 * π : ℝ) : ℂ)⁻¹ *
        (∫ t in (-x')..x', LSeries ↗μ ((c : ℂ) + (t : ℂ) * I) *
          TauCeti.perronIntegrand x' c t) - ∑ n ∈ Finset.Icc 1 m, (↗μ : ℕ → ℂ) n‖ ≤
        C_per * Real.log x' := by
      refine hper_m.trans_eq ?_
      change C_per * 1 * (x' * Real.log x' / x') = C_per * Real.log x'
      field_simp [hx'_pos.ne']
    have hrect_norm := norm_right_moebius_edge_le_of_cauchy (α := α) hQRH (by linarith)
      (by dsimp only [α]; linarith) (by linarith) hc_gt1 hx'_pos
    dsimp only at hrect_norm
    have htop := norm_horiz_moebius_edge_le hα_pos hα_lt1 hη_pos hC_inv hx'2
      (abs_of_pos hx'_pos) hinv_bd
    have hbot := norm_horiz_moebius_edge_le hα_pos hα_lt1 hη_pos hC_inv hx'2
      (by rw [abs_neg, abs_of_pos hx'_pos]) hinv_bd
    have hleft := norm_left_moebius_edge_le hα_lo hη_pos hC_inv hx'2 hinv_bd
    have hpow_η : x' ^ η ≤ x' ^ (σ + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [η]; linarith)
    have hpow_α2η : x' ^ (α + 2 * η) ≤ x' ^ (σ + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hα_2η_le
    have hlog_le : Real.log x' ≤ 2 * x' ^ (σ + ε) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx'_pos (1 / 2 : ℝ))
      rw [Real.log_rpow hx'_pos] at h1
      have h2 : Real.log x' ≤ 2 * x' ^ (1 / 2 : ℝ) := by linarith
      have h3 : x' ^ (1 / 2 : ℝ) ≤ x' ^ (σ + ε) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      linarith
    have hM_norm : ‖PaperLib.ArithmeticFunction.summatory (μ : ArithmeticFunction ℝ) x‖ =
        ‖∑ n ∈ Finset.Icc 1 m, (↗μ : ℕ → ℂ) n‖ := by
      rw [PaperLib.ArithmeticFunction.summatory_apply]
      have hcast : ((∑ n ∈ Finset.Icc 1 m, ((μ : ArithmeticFunction ℝ) n) : ℝ) : ℂ) =
          ∑ n ∈ Finset.Icc 1 m, (↗μ : ℕ → ℂ) n := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun n _ ↦ by simp
      rw [← hcast, Complex.norm_real]
    have htri : ‖∑ n ∈ Finset.Icc 1 m, (↗μ : ℕ → ℂ) n‖ ≤
        ‖((2 * π : ℝ) : ℂ)⁻¹ *
            (∫ t in (-x')..x', LSeries ↗μ ((c : ℂ) + (t : ℂ) * I) *
              TauCeti.perronIntegrand x' c t) - ∑ n ∈ Finset.Icc 1 m, (↗μ : ℕ → ℂ) n‖ +
        ‖((2 * π : ℝ) : ℂ)⁻¹ *
            (∫ t in (-x')..x', LSeries ↗μ ((c : ℂ) + (t : ℂ) * I) *
              TauCeti.perronIntegrand x' c t)‖ := by
      rw [norm_sub_rev]
      exact norm_le_norm_sub_add
        (∑ n ∈ Finset.Icc 1 m, (↗μ : ℕ → ℂ) n)
        (((2 * π : ℝ) : ℂ)⁻¹ *
          (∫ t in (-x')..x', LSeries ↗μ ((c : ℂ) + (t : ℂ) * I) *
            TauCeti.perronIntegrand x' c t))
    have hnorm_2pi : ‖((2 * π : ℝ) : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hI_bd : ‖((2 * π : ℝ) : ℂ)⁻¹ *
        (∫ t in (-x')..x', LSeries ↗μ ((c : ℂ) + (t : ℂ) * I) *
          TauCeti.perronIntegrand x' c t)‖ ≤ ((C_l + 2 * C_h) / (2 * π)) * x' ^ (σ + ε) := by
      rw [norm_mul, hnorm_2pi]
      have htl := hleft.trans (mul_le_mul_of_nonneg_left hpow_α2η (by positivity))
      have hth := htop.trans (mul_le_mul_of_nonneg_left hpow_η (by positivity))
      have hbh := hbot.trans (mul_le_mul_of_nonneg_left hpow_η (by positivity))
      have hsum3 : ‖∫ t in (-x')..x',
          LSeries ↗μ ((c : ℂ) + (t : ℂ) * I) * TauCeti.perronIntegrand x' c t‖ ≤
          (C_l + 2 * C_h) * x' ^ (σ + ε) := by
        dsimp only [C_l, C_h]; linarith
      calc (2 * π)⁻¹ * ‖∫ t in (-x')..x',
              LSeries ↗μ ((c : ℂ) + (t : ℂ) * I) * TauCeti.perronIntegrand x' c t‖
          ≤ (2 * π)⁻¹ * ((C_l + 2 * C_h) * x' ^ (σ + ε)) := by gcongr
        _ = ((C_l + 2 * C_h) / (2 * π)) * x' ^ (σ + ε) := by ring
    have hx'_pow : x' ^ (σ + ε) ≤ (2 : ℝ) ^ (σ + ε) * x ^ (σ + ε) := by
      rw [← Real.mul_rpow (by norm_num) hx_pos.le]
      exact Real.rpow_le_rpow hx'_pos.le hx'_le_2x (by linarith)
    rw [hM_norm, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
    calc ‖∑ n ∈ Finset.Icc 1 m, (↗μ : ℕ → ℂ) n‖
        ≤ C_per * Real.log x' + ((C_l + 2 * C_h) / (2 * π)) * x' ^ (σ + ε) :=
          htri.trans (add_le_add hper_simp hI_bd)
      _ ≤ C_per * (2 * x' ^ (σ + ε)) + ((C_l + 2 * C_h) / (2 * π)) * x' ^ (σ + ε) := by gcongr
      _ = (2 * C_per + (C_l + 2 * C_h) / (2 * π)) * x' ^ (σ + ε) := by ring
      _ ≤ (2 * C_per + (C_l + 2 * C_h) / (2 * π)) * ((2 : ℝ) ^ (σ + ε) * x ^ (σ + ε)) := by
          gcongr
      _ = C_tot * x ^ (σ + ε) := by dsimp only [C_tot]; ring

end QuasiRiemannHypothesis

/-! ### 3. Quasi-Riemann Hypothesis from Mertens Bounds and Equivalences -/

namespace RiemannZeta

/-- **Converse Mertens criterion for the Quasi-Riemann Hypothesis**: if $\sigma \ge 0$ and
$M(x) = O(x^{\sigma + \varepsilon})$ for every $\varepsilon > 0$, then `QuasiRiemannHypothesis σ`
holds. -/
theorem quasiRiemannHypothesis_of_summatory_moebius_isBigO {σ : ℝ} (hσ : 0 ≤ σ)
    (hM : ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) x)
        =O[Filter.atTop] fun x : ℝ ↦ x ^ (σ + ε)) :
    QuasiRiemannHypothesis σ := by
  have habsc : TauCeti.LSeries.abscissaOfConv ↗μ ≤ (σ : EReal) := by
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    obtain ⟨r, hσr, hrc⟩ := EReal.exists_between_coe_real hc
    have hσr' : σ < r := by exact_mod_cast hσr
    have hO_real := hM (r - σ) (sub_pos.mpr hσr')
    have hO_nat : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (↗μ : ℕ → ℂ) k) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ r := by
      have hcomp := hO_real.comp_tendsto tendsto_natCast_atTop_atTop
      rw [Asymptotics.isBigO_iff] at hcomp ⊢
      obtain ⟨C, hC⟩ := hcomp
      refine ⟨C, hC.mono fun n hn ↦ ?_⟩
      have heq_sum : ‖∑ k ∈ Finset.Icc 1 n, (↗μ : ℕ → ℂ) k‖ =
          ‖PaperLib.ArithmeticFunction.summatory (μ : ArithmeticFunction ℝ) (n : ℝ)‖ := by
        rw [PaperLib.ArithmeticFunction.summatory_natCast]
        have hcast : ((∑ k ∈ Finset.Icc 1 n, ((μ : ArithmeticFunction ℝ) k) : ℝ) : ℂ) =
            ∑ k ∈ Finset.Icc 1 n, (↗μ : ℕ → ℂ) k := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by simp
        rw [← hcast, Complex.norm_real]
      have hadd : σ + (r - σ) = r := by ring
      simpa only [Function.comp_apply, hadd, ← heq_sum] using hn
    exact (TauCeti.LSeries.abscissaOfConv_le_of_sum_isBigO hO_nat).trans hrc.le
  let U : Set ℂ := {s : ℂ | σ < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_sub : U ⊆ {s : ℂ | TauCeti.LSeries.abscissaOfConv ↗μ < s.re} := fun s hs ↦
    lt_of_le_of_lt habsc (by exact_mod_cast hs)
  have hF_an : AnalyticOnNhd ℂ (fun s : ℂ ↦ LSeries.orderedSum ↗μ s * riemannZeta₁ s) U :=
    ((LSeries.analyticOnNhd_orderedSum ↗μ).mono hU_sub).mul
      (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hU_open)
  have hG_an : AnalyticOnNhd ℂ (fun s : ℂ ↦ s - 1) U :=
    (analyticOnNhd_id.sub analyticOnNhd_const).mono (Set.subset_univ U)
  let z₀ : ℂ := ((max σ 1 + 1 : ℝ) : ℂ)
  have hz₀U : z₀ ∈ U := by
    change σ < z₀.re
    simp only [z₀, ofReal_re]
    linarith [le_max_left σ 1]
  have hfg : (fun s : ℂ ↦ LSeries.orderedSum ↗μ s * riemannZeta₁ s) =ᶠ[𝓝 z₀]
      fun s : ℂ ↦ s - 1 := by
    have hV_open : IsOpen {s : ℂ | max σ 1 < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hz₀V : z₀ ∈ {s : ℂ | max σ 1 < s.re} := by
      change max σ 1 < z₀.re
      simp only [z₀, ofReal_re]; linarith
    filter_upwards [hV_open.mem_nhds hz₀V] with s hs
    have hs1_re : 1 < s.re := lt_of_le_of_lt (le_max_right σ 1) hs
    have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hs1_re; linarith
    have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs1_re.le
    have hord : LSeries.orderedSum ↗μ s = (riemannZeta s)⁻¹ := by
      rw [(ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs1_re).orderedSum_eq_LSeries,
        PaperLib.ArithmeticFunction.LSeries_moebius hs1_re]
    have hζ₁ : riemannZeta₁ s = (s - 1) * riemannZeta s := by
      rw [riemannZeta_eq_inv_sub_mul hs1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs1),
        one_mul]
    rw [hord, hζ₁, mul_left_comm, inv_mul_cancel₀ hζ_ne, mul_one]
  have heq : EqOn (fun s : ℂ ↦ LSeries.orderedSum ↗μ s * riemannZeta₁ s)
      (fun s : ℂ ↦ s - 1) U :=
    hF_an.eqOn_of_preconnected_of_eventuallyEq hG_an (convex_halfSpace_re_gt σ).isPreconnected
      hz₀U hfg
  rw [quasiRiemannHypothesis_iff_ne_zero_of_lt_re hσ]
  intro s hs hs1 hζ
  have hζ₁ : riemannZeta₁ s = 0 := by
    have h := riemannZeta_eq_inv_sub_mul hs1
    rw [hζ] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero (sub_ne_zero.mpr hs1))
  have hprod := heq hs
  dsimp only at hprod
  rw [hζ₁, mul_zero] at hprod
  exact sub_ne_zero.mpr hs1 hprod.symm

/-- **Mertens equivalence for the Quasi-Riemann Hypothesis**: for every $\sigma \in [1 / 2, 1]$,
`QuasiRiemannHypothesis σ` holds if and only if $M(x) = O(x^{\sigma + \varepsilon})$ for every
$\varepsilon > 0$. -/
theorem quasiRiemannHypothesis_iff_summatory_moebius_isBigO {σ : ℝ}
    (hσ_lo : 1 / 2 ≤ σ) (hσ_hi : σ ≤ 1) :
    QuasiRiemannHypothesis σ ↔
      ∀ ε : ℝ, 0 < ε →
        (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) x)
          =O[Filter.atTop] fun x : ℝ ↦ x ^ (σ + ε) :=
  ⟨fun hQRH _ hε ↦ hQRH.summatory_moebius_isBigO hσ_lo hσ_hi hε,
    quasiRiemannHypothesis_of_summatory_moebius_isBigO (by linarith)⟩

/-- **Littlewood's Mertens equivalence for the Riemann Hypothesis**: `RiemannHypothesis` holds if
and only if $M(x) = O(x^{1 / 2 + \varepsilon})$ for every $\varepsilon > 0$. -/
theorem riemannHypothesis_iff_summatory_moebius_isBigO :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε →
        (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) x)
          =O[Filter.atTop] fun x : ℝ ↦ x ^ (1 / 2 + ε) :=
  quasiRiemannHypothesis_half_iff.symm.trans
    (quasiRiemannHypothesis_iff_summatory_moebius_isBigO le_rfl (by norm_num))

/-- Unconditional base-case witness ($\sigma = 1$): $M(x) = O(x^{1 + \varepsilon})$ for every
$\varepsilon > 0$. -/
theorem summatory_moebius_isBigO_one_add {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ) x)
      =O[Filter.atTop] fun x : ℝ ↦ x ^ (1 + ε) :=
  quasiRiemannHypothesis_one.summatory_moebius_isBigO (by norm_num) le_rfl hε

/-- Unconditional sharpness witness ($\sigma = 1 / 4$): it is false that
$M(x) = O(x^{1 / 4 + \varepsilon})$ for every $\varepsilon > 0$. -/
theorem not_summatory_moebius_isBigO_quarter :
    ¬ ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) x)
        =O[Filter.atTop] fun x : ℝ ↦ x ^ (1 / 4 + ε) :=
  fun h ↦ not_quasiRiemannHypothesis_quarter
    (quasiRiemannHypothesis_of_summatory_moebius_isBigO (by norm_num) h)

end RiemannZeta

namespace RiemannHypothesis

/-- Under `RiemannHypothesis`, $M(x) = O(x^{1 / 2 + \varepsilon})$ for every $\varepsilon > 0$. -/
theorem summatory_moebius_isBigO (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ) x)
      =O[Filter.atTop] fun x : ℝ ↦ x ^ (1 / 2 + ε) :=
  RiemannZeta.riemannHypothesis_iff_summatory_moebius_isBigO.mp hRH ε hε

end RiemannHypothesis

/-! ### 4. Elementary Proof of $\psi(x) \sim x$ from $M(x) = o(x)$ via Dirichlet's Hyperbola -/

namespace Chebyshev

open scoped ArithmeticFunction.sigma

/-- Elementary upper bound `∑ a ∈ Icc 1 N, 1 / √a ≤ 2 * √N` for every `N : ℕ`. -/
private lemma sum_Icc_one_div_sqrt_le (N : ℕ) :
    ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (a : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    have hk1_pos : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hstep : (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
      rw [div_le_iff₀ hk1_pos]
      have hsq1 : Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
        rw [Real.mul_self_sqrt (by positivity)]; push_cast; rfl
      have hsq2 : (2 * Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 ≤
          (2 * (k : ℝ) + 1) ^ 2 := by
        have hmul : (Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 =
            (k : ℝ) * ((k : ℝ) + 1) := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), Real.sq_sqrt (by positivity)]
          push_cast; rfl
        nlinarith [hmul]
      have hroot : 2 * Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) + 1 := by
        nlinarith [Real.sqrt_nonneg (k : ℝ), Real.sqrt_nonneg ((k + 1 : ℕ) : ℝ)]
      nlinarith [hsq1, hroot]
    linarith

/-- Convolution identity `μ * (log - σ₀ + 2γ • ζ) = Λ - ζ + 2γ • 1` in `ArithmeticFunction ℝ`. -/
private lemma moebius_mul_auxiliary_eq :
    (μ : ArithmeticFunction ℝ) *
      (ArithmeticFunction.log - (σ 0 : ArithmeticFunction ℝ) +
        (2 * Real.eulerMascheroniConstant) • (ζ : ArithmeticFunction ℝ)) =
      Λ - (ζ : ArithmeticFunction ℝ) +
        (2 * Real.eulerMascheroniConstant) • (1 : ArithmeticFunction ℝ) := by
  have hσ₀ : (σ 0 : ArithmeticFunction ℝ) =
      (ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) := by
    rw [PaperLib.ArithmeticFunction.sigma_zero_eq_zeta_mul_zeta, ArithmeticFunction.natCoe_mul]
  have hμσ₀ : (μ : ArithmeticFunction ℝ) * (σ 0 : ArithmeticFunction ℝ) =
      (ζ : ArithmeticFunction ℝ) := by
    rw [hσ₀, ← mul_assoc, ArithmeticFunction.coe_moebius_mul_coe_zeta, one_mul]
  have hsmul : (μ : ArithmeticFunction ℝ) *
      ((2 * Real.eulerMascheroniConstant) • (ζ : ArithmeticFunction ℝ)) =
      (2 * Real.eulerMascheroniConstant) • (1 : ArithmeticFunction ℝ) := by
    ext n
    rw [ArithmeticFunction.mul_apply, ← ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ),
      _root_.smul_apply, ArithmeticFunction.mul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [_root_.smul_apply, smul_eq_mul]
    ring
  rw [mul_add, mul_sub, ArithmeticFunction.moebius_mul_log_eq_vonMangoldt, hμσ₀, hsmul]

/-- Summatory evaluation of `μ * (log - σ₀ + 2γ • ζ)` at `x ≥ 1`:
`S_{μ * h}(x) = ψ(x) - ⌊x⌋₊ + 2γ`. -/
private lemma summatory_moebius_mul_auxiliary {x : ℝ} (hx : 1 ≤ x) :
    PaperLib.ArithmeticFunction.summatory
      ((μ : ArithmeticFunction ℝ) *
        (ArithmeticFunction.log - (σ 0 : ArithmeticFunction ℝ) +
          (2 * Real.eulerMascheroniConstant) • (ζ : ArithmeticFunction ℝ))) x =
      Chebyshev.psi x - (⌊x⌋₊ : ℝ) + 2 * Real.eulerMascheroniConstant := by
  rw [moebius_mul_auxiliary_eq, PaperLib.ArithmeticFunction.summatory_add,
    PaperLib.ArithmeticFunction.summatory_sub, PaperLib.ArithmeticFunction.summatory_smul,
    PaperLib.ArithmeticFunction.summatory_coe_zeta, smul_eq_mul]
  have hpsi : PaperLib.ArithmeticFunction.summatory Λ x = Chebyshev.psi x := by
    rw [PaperLib.ArithmeticFunction.summatory_apply, Chebyshev.psi_eq_sum_Icc,
      ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le _),
      Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add, zero_add]
  have hone : PaperLib.ArithmeticFunction.summatory (1 : ArithmeticFunction ℝ) x = 1 := by
    rw [PaperLib.ArithmeticFunction.summatory_apply]
    have hmem : 1 ∈ Finset.Icc 1 ⌊x⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl, Nat.floor_pos.mpr hx⟩
    rw [Finset.sum_eq_single 1 (fun b _ hb ↦ by simp [hb]) (fun h ↦ absurd hmem h)]
    simp
  rw [hpsi, hone, mul_one]

/-- Explicit $O(\sqrt{y})$ bound on the summatory function of the balanced auxiliary function
`h = log - σ₀ + 2γ • ζ` for every `y ≥ 1`. -/
private lemma abs_summatory_auxiliary_le {y : ℝ} (hy : 1 ≤ y) :
    |PaperLib.ArithmeticFunction.summatory
      (ArithmeticFunction.log - (σ 0 : ArithmeticFunction ℝ) +
        (2 * Real.eulerMascheroniConstant) • (ζ : ArithmeticFunction ℝ)) y| ≤
      (9 + 2 * |Real.eulerMascheroniConstant|) * Real.sqrt y := by
  have hy_pos : 0 < y := by linarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt y := Real.one_le_sqrt.mpr hy
  rw [PaperLib.ArithmeticFunction.summatory_add, PaperLib.ArithmeticFunction.summatory_sub,
    PaperLib.ArithmeticFunction.summatory_smul, PaperLib.ArithmeticFunction.summatory_natCoe,
    PaperLib.ArithmeticFunction.summatory_coe_zeta, smul_eq_mul]
  have hlog_eq : PaperLib.ArithmeticFunction.summatory ArithmeticFunction.log y =
      ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, Real.log (n : ℝ) := by
    rw [PaperLib.ArithmeticFunction.summatory_eq_sum_Ioc]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hlog_err : |PaperLib.ArithmeticFunction.summatory ArithmeticFunction.log y -
      (y * Real.log y - y)| ≤ Real.log y + 1 := by
    rw [hlog_eq, abs_le]
    constructor <;> linarith [Real.le_sum_log hy, Real.sum_log_le hy]
  have hdiv_err : |((PaperLib.ArithmeticFunction.summatory (σ 0) y : ℕ) : ℝ) -
      (y * Real.log y + (2 * Real.eulerMascheroniConstant - 1) * y)| ≤ 6 * Real.sqrt y :=
    PaperLib.ArithmeticFunction.abs_summatory_sigma_zero_sub_le hy
  have hfloor_err : |2 * Real.eulerMascheroniConstant * ((⌊y⌋₊ : ℝ) - y)| ≤
      2 * |Real.eulerMascheroniConstant| := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos]
    have hfrac : |(⌊y⌋₊ : ℝ) - y| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [Nat.floor_le hy_pos.le, Nat.lt_floor_add_one y]
    calc 2 * |Real.eulerMascheroniConstant| * |(⌊y⌋₊ : ℝ) - y|
        ≤ 2 * |Real.eulerMascheroniConstant| * 1 := by gcongr
      _ = 2 * |Real.eulerMascheroniConstant| := mul_one _
  have hlog_le : Real.log y ≤ 2 * Real.sqrt y := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy_pos)
    rw [Real.log_sqrt hy_pos.le] at h1
    linarith
  have hdecomp : PaperLib.ArithmeticFunction.summatory ArithmeticFunction.log y -
      ((PaperLib.ArithmeticFunction.summatory (σ 0) y : ℕ) : ℝ) +
      2 * Real.eulerMascheroniConstant * (⌊y⌋₊ : ℝ) =
      (PaperLib.ArithmeticFunction.summatory ArithmeticFunction.log y - (y * Real.log y - y)) -
      (((PaperLib.ArithmeticFunction.summatory (σ 0) y : ℕ) : ℝ) -
        (y * Real.log y + (2 * Real.eulerMascheroniConstant - 1) * y)) +
      2 * Real.eulerMascheroniConstant * ((⌊y⌋₊ : ℝ) - y) := by ring
  rw [hdecomp]
  calc |(PaperLib.ArithmeticFunction.summatory ArithmeticFunction.log y - (y * Real.log y - y)) -
        (((PaperLib.ArithmeticFunction.summatory (σ 0) y : ℕ) : ℝ) -
          (y * Real.log y + (2 * Real.eulerMascheroniConstant - 1) * y)) +
        2 * Real.eulerMascheroniConstant * ((⌊y⌋₊ : ℝ) - y)|
      ≤ |(PaperLib.ArithmeticFunction.summatory ArithmeticFunction.log y - (y * Real.log y - y)) -
        (((PaperLib.ArithmeticFunction.summatory (σ 0) y : ℕ) : ℝ) -
          (y * Real.log y + (2 * Real.eulerMascheroniConstant - 1) * y))| +
        |2 * Real.eulerMascheroniConstant * ((⌊y⌋₊ : ℝ) - y)| := abs_add_le _ _
    _ ≤ |PaperLib.ArithmeticFunction.summatory ArithmeticFunction.log y - (y * Real.log y - y)| +
        |((PaperLib.ArithmeticFunction.summatory (σ 0) y : ℕ) : ℝ) -
          (y * Real.log y + (2 * Real.eulerMascheroniConstant - 1) * y)| +
        |2 * Real.eulerMascheroniConstant * ((⌊y⌋₊ : ℝ) - y)| := by gcongr; exact abs_sub _ _
    _ ≤ (Real.log y + 1) + 6 * Real.sqrt y + 2 * |Real.eulerMascheroniConstant| := by
        linarith
    _ ≤ (2 * Real.sqrt y + Real.sqrt y) + 6 * Real.sqrt y +
        2 * |Real.eulerMascheroniConstant| * Real.sqrt y := by
        nlinarith [abs_nonneg Real.eulerMascheroniConstant]
    _ = (9 + 2 * |Real.eulerMascheroniConstant|) * Real.sqrt y := by ring

/-- Hyperbola-head estimate for the Möbius-weighted summatory function of `h = log - σ₀ + 2γ • ζ`:
for `A ≥ 1` and `x ≥ 0`, `|∑_{1 ≤ a ≤ x/A} μ(a) S_h(x/a)| ≤ (2 * C_h / √A) * x`. -/
private lemma abs_sum_moebius_mul_auxiliary_le {A x : ℝ} (hA : 1 ≤ A) (hx : 0 ≤ x) :
    let h : ArithmeticFunction ℝ :=
      ArithmeticFunction.log - (σ 0 : ArithmeticFunction ℝ) +
        (2 * Real.eulerMascheroniConstant) • (ζ : ArithmeticFunction ℝ)
    |∑ a ∈ Finset.Icc 1 ⌊x / A⌋₊,
        ((μ : ArithmeticFunction ℝ) a) * PaperLib.ArithmeticFunction.summatory h (x / a)| ≤
      (2 * (9 + 2 * |Real.eulerMascheroniConstant|) / Real.sqrt A) * x := by
  intro h
  set C_h : ℝ := 9 + 2 * |Real.eulerMascheroniConstant|
  have hA_pos : 0 < A := by linarith
  have h1 : |∑ a ∈ Finset.Icc 1 ⌊x / A⌋₊,
        ((μ : ArithmeticFunction ℝ) a) * PaperLib.ArithmeticFunction.summatory h (x / a)| ≤
      ∑ a ∈ Finset.Icc 1 ⌊x / A⌋₊, C_h * Real.sqrt x * (1 / Real.sqrt (a : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha_le : (a : ℝ) ≤ x / A :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp ha).2).trans
        (Nat.floor_le (div_nonneg hx hA_pos.le))
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
    have hxa_ge1 : 1 ≤ x / (a : ℝ) := by
      have hA_le : A ≤ x / (a : ℝ) := (le_div_iff₀ ha_pos).mpr
        (by have := (le_div_iff₀ hA_pos).mp ha_le; linarith)
      linarith
    rw [abs_mul]
    have hμ1 : |((μ : ArithmeticFunction ℝ) a)| ≤ 1 := by
      simpa using (show (|μ a| : ℝ) ≤ 1 by exact_mod_cast ArithmeticFunction.abs_moebius_le_one)
    have hh := abs_summatory_auxiliary_le hxa_ge1
    calc |((μ : ArithmeticFunction ℝ) a)| * |PaperLib.ArithmeticFunction.summatory h (x / a)|
        ≤ 1 * (C_h * Real.sqrt (x / a)) :=
          mul_le_mul hμ1 hh (abs_nonneg _) zero_le_one
      _ = C_h * Real.sqrt x * (1 / Real.sqrt (a : ℝ)) := by
          rw [one_mul, Real.sqrt_div hx]; ring
  have h2 : ∑ a ∈ Finset.Icc 1 ⌊x / A⌋₊, (1 : ℝ) / Real.sqrt (a : ℝ) ≤
      2 * Real.sqrt x / Real.sqrt A := by
    calc ∑ a ∈ Finset.Icc 1 ⌊x / A⌋₊, (1 : ℝ) / Real.sqrt (a : ℝ)
        ≤ 2 * Real.sqrt (⌊x / A⌋₊ : ℝ) := sum_Icc_one_div_sqrt_le _
      _ ≤ 2 * Real.sqrt (x / A) := by
          gcongr; exact Nat.floor_le (div_nonneg hx hA_pos.le)
      _ = 2 * Real.sqrt x / Real.sqrt A := by rw [Real.sqrt_div hx]; ring
  calc |∑ a ∈ Finset.Icc 1 ⌊x / A⌋₊,
          ((μ : ArithmeticFunction ℝ) a) * PaperLib.ArithmeticFunction.summatory h (x / a)|
      ≤ C_h * Real.sqrt x * ∑ a ∈ Finset.Icc 1 ⌊x / A⌋₊, (1 / Real.sqrt (a : ℝ)) := by
          simpa [Finset.mul_sum] using h1
    _ ≤ C_h * Real.sqrt x * (2 * Real.sqrt x / Real.sqrt A) := by gcongr
    _ = (2 * C_h / Real.sqrt A) * (Real.sqrt x * Real.sqrt x) := by ring
    _ = (2 * C_h / Real.sqrt A) * x := by rw [Real.mul_self_sqrt hx]

/-- **Elementary Prime Number Theorem from $M(x) = o(x)$**: if the Mertens summatory function
satisfies $M(x) = \sum_{1 \le n \le x} \mu(n) = o(x)$ as $x \to \infty$, then Chebyshev's function
satisfies $\psi(x) \sim x$ as $x \to \infty$. Proved purely elementarily via Dirichlet's hyperbola
method applied to $\mu \ast (\log - \sigma_0 + 2\gamma \cdot \zeta)$. -/
theorem isEquivalent_psi_id_of_summatory_moebius_isLittleO
    (hM : (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) x) =o[Filter.atTop] fun x : ℝ ↦ x) :
    Chebyshev.psi ~[Filter.atTop] fun x : ℝ ↦ x := by
  change (Chebyshev.psi - fun x : ℝ ↦ x) =o[Filter.atTop] fun x : ℝ ↦ x
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let h : ArithmeticFunction ℝ :=
    ArithmeticFunction.log - (σ 0 : ArithmeticFunction ℝ) +
      (2 * Real.eulerMascheroniConstant) • (ζ : ArithmeticFunction ℝ)
  let C_h : ℝ := 9 + 2 * |Real.eulerMascheroniConstant|
  have hCh_pos : 0 < C_h := by dsimp only [C_h]; positivity
  let A : ℝ := max 1 ((8 * C_h / ε) ^ 2)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := by linarith
  have hsqrtA : 8 * C_h / ε ≤ Real.sqrt A := by
    have hsq : (8 * C_h / ε) ^ 2 ≤ A := le_max_right _ _
    calc 8 * C_h / ε = Real.sqrt ((8 * C_h / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt A := Real.sqrt_le_sqrt hsq
  have hS1_coeff : 2 * C_h / Real.sqrt A ≤ ε / 4 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hA_pos)]
    have hmul := mul_le_mul_of_nonneg_left hsqrtA (by positivity : (0 : ℝ) ≤ ε / 4)
    have hsimp : ε / 4 * (8 * C_h / ε) = 2 * C_h := by field_simp; ring
    linarith
  let B_A : ℝ := (∑ b ∈ Finset.Icc 1 ⌊A⌋₊, |h b| / (b : ℝ)) + 1
  have hBA_pos : 0 < B_A := by
    have : 0 ≤ ∑ b ∈ Finset.Icc 1 ⌊A⌋₊, |h b| / (b : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    dsimp only [B_A]; linarith
  let K_A : ℝ := |PaperLib.ArithmeticFunction.summatory h A| + 1
  have hKA_pos : 0 < K_A := by dsimp only [K_A]; positivity
  let η : ℝ := min (ε / (4 * B_A)) (ε / (4 * K_A))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (Asymptotics.isLittleO_iff.mp hM hη_pos)
  let X₁ : ℝ := max X₀ 1
  have hX₁_ge1 : 1 ≤ X₁ := le_max_right _ _
  let X : ℝ := max (A * X₁) (max 1 (4 * (1 + 2 * |Real.eulerMascheroniConstant|) / ε))
  refine eventually_atTop.mpr ⟨X, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hx_pos : 0 < x := by linarith
  have hxAX : A * X₁ ≤ x := (le_max_left _ _).trans hx
  have hx_err : 4 * (1 + 2 * |Real.eulerMascheroniConstant|) / ε ≤ x :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hxA_ge : X₁ ≤ x / A := (le_div_iff₀ hA_pos).mpr (by linarith)
  have hconv_val := summatory_moebius_mul_auxiliary hx1
  have hhyp := PaperLib.ArithmeticFunction.summatory_mul_eq_hyperbola (μ : ArithmeticFunction ℝ) h
    (div_nonneg hx_pos.le hA_pos.le) hA_pos.le (div_mul_cancel₀ x hA_pos.ne')
  set S₁ : ℝ := ∑ a ∈ Finset.Icc 1 ⌊x / A⌋₊,
    ((μ : ArithmeticFunction ℝ) a) * PaperLib.ArithmeticFunction.summatory h (x / a)
  set S₂ : ℝ := ∑ b ∈ Finset.Icc 1 ⌊A⌋₊,
    h b * PaperLib.ArithmeticFunction.summatory (μ : ArithmeticFunction ℝ) (x / b)
  set S₃ : ℝ := PaperLib.ArithmeticFunction.summatory (μ : ArithmeticFunction ℝ) (x / A) *
    PaperLib.ArithmeticFunction.summatory h A
  have hS₁_bd : |S₁| ≤ (ε / 4) * x :=
    (abs_sum_moebius_mul_auxiliary_le hA1 hx_pos.le).trans (by gcongr)
  have hS₂_bd : |S₂| ≤ (ε / 4) * x := by
    have h1 : |S₂| ≤ ∑ b ∈ Finset.Icc 1 ⌊A⌋₊, η * x * (|h b| / (b : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb ↦ ?_)
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
      have hb_le : (b : ℝ) ≤ A :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hb).2).trans (Nat.floor_le hA_pos.le)
      have hxb_ge : X₀ ≤ x / (b : ℝ) := by
        have h1 : x / A ≤ x / (b : ℝ) := div_le_div_of_nonneg_left hx_pos.le hb_pos hb_le
        linarith [le_max_left X₀ 1]
      have hM_xb := hX₀ (x / (b : ℝ)) hxb_ge
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg hx_pos.le hb_pos.le)] at hM_xb
      rw [abs_mul]
      calc |h b| * |PaperLib.ArithmeticFunction.summatory (μ : ArithmeticFunction ℝ) (x / b)|
          ≤ |h b| * (η * (x / (b : ℝ))) := mul_le_mul_of_nonneg_left hM_xb (abs_nonneg _)
        _ = η * x * (|h b| / (b : ℝ)) := by ring
    have hη_le : η * B_A ≤ ε / 4 := by
      calc η * B_A ≤ (ε / (4 * B_A)) * B_A := by gcongr; exact min_le_left _ _
        _ = ε / 4 := by field_simp
    calc |S₂| ≤ η * x * ∑ b ∈ Finset.Icc 1 ⌊A⌋₊, |h b| / (b : ℝ) := by
            simpa [Finset.mul_sum] using h1
      _ ≤ η * x * B_A := by gcongr; dsimp only [B_A]; linarith
      _ = (η * B_A) * x := by ring
      _ ≤ (ε / 4) * x := by gcongr
  have hS₃_bd : |S₃| ≤ (ε / 4) * x := by
    have hM_xA := hX₀ (x / A) (by linarith [le_max_left X₀ 1])
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg hx_pos.le hA_pos.le)] at hM_xA
    have hη_le : η * K_A ≤ ε / 4 := by
      calc η * K_A ≤ (ε / (4 * K_A)) * K_A := by gcongr; exact min_le_right _ _
        _ = ε / 4 := by field_simp
    have hxA_le : x / A ≤ x := div_le_self hx_pos.le hA1
    rw [abs_mul]
    calc |PaperLib.ArithmeticFunction.summatory (μ : ArithmeticFunction ℝ) (x / A)| *
          |PaperLib.ArithmeticFunction.summatory h A|
        ≤ (η * (x / A)) * K_A := by
          gcongr; dsimp only [K_A]; linarith
      _ ≤ (η * x) * K_A := by gcongr
      _ = (η * K_A) * x := by ring
      _ ≤ (ε / 4) * x := by gcongr
  have hrem_bd : |(x - (⌊x⌋₊ : ℝ)) + 2 * Real.eulerMascheroniConstant| ≤ (ε / 4) * x := by
    have h1 : |(x - (⌊x⌋₊ : ℝ)) + 2 * Real.eulerMascheroniConstant| ≤
        1 + 2 * |Real.eulerMascheroniConstant| := by
      have hfrac : |x - (⌊x⌋₊ : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hx_pos.le))]
        linarith [Nat.lt_floor_add_one x]
      have h2γ : |2 * Real.eulerMascheroniConstant| = 2 * |Real.eulerMascheroniConstant| := by
        rw [abs_mul, abs_of_pos two_pos]
      calc |(x - (⌊x⌋₊ : ℝ)) + 2 * Real.eulerMascheroniConstant|
          ≤ |x - (⌊x⌋₊ : ℝ)| + |2 * Real.eulerMascheroniConstant| := abs_add_le _ _
        _ = |x - (⌊x⌋₊ : ℝ)| + 2 * |Real.eulerMascheroniConstant| := by rw [h2γ]
        _ ≤ 1 + 2 * |Real.eulerMascheroniConstant| := by linarith
    have h2 : 1 + 2 * |Real.eulerMascheroniConstant| ≤ (ε / 4) * x := by
      have := (div_le_iff₀ hε).mp hx_err
      linarith
    linarith
  have hpsi_sub : Chebyshev.psi x - x =
      S₁ + S₂ - S₃ - ((x - (⌊x⌋₊ : ℝ)) + 2 * Real.eulerMascheroniConstant) := by
    linarith [hconv_val, hhyp]
  change ‖Chebyshev.psi x - x‖ ≤ ε * ‖x‖
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hx_pos.le, hpsi_sub]
  calc |S₁ + S₂ - S₃ - ((x - (⌊x⌋₊ : ℝ)) + 2 * Real.eulerMascheroniConstant)|
      ≤ |S₁ + S₂ - S₃| + |(x - (⌊x⌋₊ : ℝ)) + 2 * Real.eulerMascheroniConstant| := abs_sub _ _
    _ ≤ (|S₁ + S₂| + |S₃|) + |(x - (⌊x⌋₊ : ℝ)) + 2 * Real.eulerMascheroniConstant| := by
        gcongr; exact abs_sub _ _
    _ ≤ ((|S₁| + |S₂|) + |S₃|) + |(x - (⌊x⌋₊ : ℝ)) + 2 * Real.eulerMascheroniConstant| := by
        gcongr; exact abs_add_le _ _
    _ ≤ (ε / 4) * x + (ε / 4) * x + (ε / 4) * x + (ε / 4) * x := by linarith
    _ = ε * x := by ring

end Chebyshev
