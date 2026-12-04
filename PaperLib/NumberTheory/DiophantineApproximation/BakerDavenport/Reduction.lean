module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Analytic, Dujella–Pethő, and Legendre Reduction Tools for Baker–Davenport Arguments

## Overview

This module provides the three core reduction lemmas used to convert Baker-type linear-form bounds
into effective small bounds on solutions of Diophantine equations:

- **Guzmán Sánchez–Luca lemma** (`PaperLib.Real.lt_two_pow_mul_log_pow_of_div_log_pow_lt` and its
  natural-exponent specialization
  `PaperLib.Real.lt_two_pow_mul_log_pow_of_div_log_pow_lt_nat`): whenever $1 \le r$,
  $(4 r^2)^r < H$, and $L / (\log L)^r < H$, one obtains the explicit upper bound
  $L < 2^r H (\log H)^r$.
- **Dujella–Pethő Baker–Davenport reduction**
  (`PaperLib.Real.lt_log_div_log_of_dujellaPetho_of_int`,
  `PaperLib.Real.dujellaPetho_reduction_of_int`,
  `PaperLib.Real.lt_log_div_log_of_dujellaPetho`, and
  `PaperLib.Real.dujellaPetho_reduction`): given a rational approximation $p / q$ to $\kappa$ with
  $q > 6 M$ and $0 < \varepsilon \le \|\mu q\|_{\mathbb{Z}} - M \|\kappa q\|_{\mathbb{Z}}$, every
  pair $(m, n)$ with $m \le M$ satisfying $|m \kappa - n + \mu| < A B^{-k}$ obeys
  $k < \log(A q / \varepsilon) / \log B$ (equivalently, no such $m, n$ satisfy the inequality when
  $\log(A q / \varepsilon) / \log B \le k$).
- **Legendre finite-window convergent and partial-quotient lower bounds**
  (`PaperLib.Real.exists_convergent_of_abs_sub_int_div_lt`,
  `PaperLib.Real.maxPartialQuotientPrefix`, `PaperLib.Real.maxCfTerm`,
  `PaperLib.Real.one_div_maxPartialQuotientPrefix_add_two_mul_sq_le_abs_sub`,
  `PaperLib.Real.one_div_maxCfTerm_add_two_mul_sq_le_abs_sub`): every integer-ratio approximation
  $x / y$ within $1 / (2 y^2)$ of $\kappa$ is a convergent of $\kappa$, and for any
  $M < q_N(\kappa)$ and $0 < y < M$, $|\kappa - x / y| \ge ((A_{\max} + 2) y^2)^{-1}$ where
  $A_{\max}$ is the maximum partial quotient prefix (or continued-fraction term prefix), holding
  unconditionally even when $\kappa$ is rational.
- **Concrete non-vacuity and sharpness witnesses**: explicit parameter checks for the Guzmán
  Sánchez–Luca bound at $r = 2$ (and sharpness showing the factor $2^r$ cannot be omitted), a
  concrete Dujella–Pethő reduction witness on $\kappa = \sqrt{2}$ with $M = 4$ and $\mu = 1/2$, and
  an explicit Legendre finite-window witness on `Real.goldenRatio`.

## Main declarations

- `PaperLib.Real.lt_two_pow_mul_log_pow_of_div_log_pow_lt`,
  `PaperLib.Real.lt_two_pow_mul_log_pow_of_div_log_pow_lt_nat`: Guzmán Sánchez–Luca lemma.
- `PaperLib.Real.lt_log_div_log_of_dujellaPetho_of_int`,
  `PaperLib.Real.dujellaPetho_reduction_of_int`,
  `PaperLib.Real.lt_log_div_log_of_dujellaPetho`, `PaperLib.Real.dujellaPetho_reduction`:
  Dujella–Pethő reduction lemmas.
- `PaperLib.Real.exists_convergent_of_abs_sub_int_div_lt`: integer-fraction form of Legendre's
  theorem.
- `PaperLib.Real.maxPartialQuotientPrefix`, `PaperLib.Real.maxCfTerm`: finite prefix maxima of
  continued-fraction partial quotients and terms.
- `PaperLib.Real.one_div_maxPartialQuotientPrefix_add_two_mul_sq_le_abs_sub`,
  `PaperLib.Real.one_div_maxCfTerm_add_two_mul_sq_le_abs_sub`: Legendre finite-window lower bounds.

## References

- A. Baker and H. Davenport, *The equations $3x^2 - 2 = y^2$ and $8x^2 - 7 = z^2$*,
  Quart. J. Math. Oxford Ser. (2) **20** (1969), 129–137, doi:10.1093/qmath/20.1.129.
- A. Dujella and A. Pethő, *A generalization of a theorem of Baker and Davenport*,
  Quart. J. Math. Oxford Ser. (2) **49** (1998), no. 195, 291–306,
  doi:10.1093/qjmath/49.195.291.
- S. Guzmán Sánchez and F. Luca, *Linear combinations of factorials and $s$-units in a binary
  recurrence sequence*, Ann. Math. Qué. **38** (2014), 169–188.
- T. N. Shorey and R. Tijdeman, *Exponential Diophantine Equations*, Cambridge Tracts in
  Mathematics **87**, Cambridge University Press, 1986, doi:10.1017/cbo9780511566042.
- N. P. Smart, *The Algorithmic Resolution of Diophantine Equations*, London Mathematical Society
  Student Texts **41**, Cambridge University Press, 1998, doi:10.1017/cbo9781107359994.
-/

public section

namespace PaperLib.Real

open _root_.Real

/-! ### 1. Guzmán Sánchez–Luca lemma -/

private lemma div_log_mono_of_exp_one_le {x y : ℝ} (hx : _root_.Real.exp 1 ≤ x) (hxy : x ≤ y) :
    x / _root_.Real.log x ≤ y / _root_.Real.log y := by
  have hx0 : 0 < x := (_root_.Real.exp_pos 1).trans_le hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hlogx : 1 ≤ _root_.Real.log x := by
    rw [← _root_.Real.log_exp 1]
    exact _root_.Real.log_le_log (_root_.Real.exp_pos 1) hx
  have hlogy : 1 ≤ _root_.Real.log y := hlogx.trans (_root_.Real.log_le_log hx0 hxy)
  have hlogx_pos : 0 < _root_.Real.log x := zero_lt_one.trans_le hlogx
  have hlogy_pos : 0 < _root_.Real.log y := zero_lt_one.trans_le hlogy
  have hdiv : _root_.Real.log (y / x) ≤ y / x - 1 :=
    _root_.Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [_root_.Real.log_div hy0.ne' hx0.ne'] at hdiv
  have hmul : x * (_root_.Real.log y - _root_.Real.log x) ≤ y - x := by
    have h1 := mul_le_mul_of_nonneg_left hdiv hx0.le
    have h2 : x * (y / x - 1) = y - x := by field_simp [hx0.ne']
    linarith
  have hmul2 : y - x ≤ (y - x) * _root_.Real.log x := by nlinarith [sub_nonneg.mpr hxy]
  have hcross : x * _root_.Real.log y ≤ y * _root_.Real.log x := by linarith
  exact (div_le_div_iff₀ hlogx_pos hlogy_pos).mpr hcross

private lemma div_log_rpow_mono_of_exp_le {r x y : ℝ} (hr : 0 < r) (hx : _root_.Real.exp r ≤ x)
    (hxy : x ≤ y) :
    x / (_root_.Real.log x) ^ r ≤ y / (_root_.Real.log y) ^ r := by
  have hx_pos : 0 < x := (_root_.Real.exp_pos r).trans_le hx
  have hy_pos : 0 < y := hx_pos.trans_le hxy
  set u : ℝ := x ^ r⁻¹
  set v : ℝ := y ^ r⁻¹
  have hu_exp : _root_.Real.exp 1 ≤ u := by
    calc _root_.Real.exp 1 = (_root_.Real.exp r) ^ r⁻¹ := by
          rw [← _root_.Real.exp_mul, mul_inv_cancel₀ hr.ne']
      _ ≤ x ^ r⁻¹ := _root_.Real.rpow_le_rpow (_root_.Real.exp_pos r).le hx (inv_nonneg.mpr hr.le)
  have huv : u ≤ v := _root_.Real.rpow_le_rpow hx_pos.le hxy (inv_nonneg.mpr hr.le)
  have hmono : u / _root_.Real.log u ≤ v / _root_.Real.log v :=
    div_log_mono_of_exp_one_le hu_exp huv
  have hlog_x : r ≤ _root_.Real.log x := by
    rw [← _root_.Real.log_exp r]
    exact _root_.Real.log_le_log (_root_.Real.exp_pos r) hx
  have hlog_y : r ≤ _root_.Real.log y := hlog_x.trans (_root_.Real.log_le_log hx_pos hxy)
  have hlog_u_pos : 0 < _root_.Real.log u := by
    have h1 : 1 ≤ _root_.Real.log u := by
      rw [← _root_.Real.log_exp 1]
      exact _root_.Real.log_le_log (_root_.Real.exp_pos 1) hu_exp
    linarith
  have hlog_v_pos : 0 < _root_.Real.log v :=
    hlog_u_pos.trans_le (_root_.Real.log_le_log ((_root_.Real.exp_pos 1).trans_le hu_exp) huv)
  have hu_pos : 0 < u := _root_.Real.rpow_pos_of_pos hx_pos _
  have hv_pos : 0 < v := _root_.Real.rpow_pos_of_pos hy_pos _
  have hpow_mono : (u / _root_.Real.log u) ^ r ≤ (v / _root_.Real.log v) ^ r :=
    _root_.Real.rpow_le_rpow (div_nonneg hu_pos.le hlog_u_pos.le) hmono hr.le
  have hlogu_eq : _root_.Real.log u = r⁻¹ * _root_.Real.log x := by
    rw [show u = x ^ r⁻¹ by rfl, _root_.Real.log_rpow hx_pos]
  have hlogv_eq : _root_.Real.log v = r⁻¹ * _root_.Real.log y := by
    rw [show v = y ^ r⁻¹ by rfl, _root_.Real.log_rpow hy_pos]
  have hx_eq : x / (_root_.Real.log x) ^ r = (r⁻¹) ^ r * (u / _root_.Real.log u) ^ r := by
    rw [_root_.Real.div_rpow hu_pos.le hlog_u_pos.le,
      show u ^ r = x by rw [show u = x ^ r⁻¹ by rfl, ← _root_.Real.rpow_mul hx_pos.le,
        inv_mul_cancel₀ hr.ne', _root_.Real.rpow_one],
      hlogu_eq, _root_.Real.mul_rpow (inv_nonneg.mpr hr.le) (hr.le.trans hlog_x)]
    field_simp
  have hy_eq : y / (_root_.Real.log y) ^ r = (r⁻¹) ^ r * (v / _root_.Real.log v) ^ r := by
    rw [_root_.Real.div_rpow hv_pos.le hlog_v_pos.le,
      show v ^ r = y by rw [show v = y ^ r⁻¹ by rfl, ← _root_.Real.rpow_mul hy_pos.le,
        inv_mul_cancel₀ hr.ne', _root_.Real.rpow_one],
      hlogv_eq, _root_.Real.mul_rpow (inv_nonneg.mpr hr.le) (hr.le.trans hlog_y)]
    field_simp
  rw [hx_eq, hy_eq]
  exact mul_le_mul_of_nonneg_left hpow_mono (_root_.Real.rpow_nonneg (inv_nonneg.mpr hr.le) r)

private lemma log_lt_half_self {y : ℝ} (hy : 0 < y) : _root_.Real.log y < y / 2 := by
  have h1 : _root_.Real.log (y / 2) ≤ y / 2 - 1 := _root_.Real.log_le_sub_one_of_pos (by positivity)
  rw [_root_.Real.log_div hy.ne' two_ne_zero] at h1
  have hlog2 : _root_.Real.log 2 < 1 := by
    rw [← _root_.Real.log_exp 1]
    exact _root_.Real.log_lt_log two_pos (by linarith [_root_.Real.exp_one_gt_d9])
  linarith

/-- **Guzmán Sánchez–Luca lemma** (real-exponent form): if $1 \le r$, $(4 r^2)^r < H$, and
$L / (\log L)^r < H$, then $L < 2^r H (\log H)^r$. -/
theorem lt_two_pow_mul_log_pow_of_div_log_pow_lt {r H L : ℝ} (hr : 1 ≤ r)
    (hH : (4 * r ^ 2) ^ r < H) (hL : L / (_root_.Real.log L) ^ r < H) :
    L < 2 ^ r * H * (_root_.Real.log H) ^ r := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have h4r2 : 4 ≤ 4 * r ^ 2 := by nlinarith
  have h4_le_pow : (4 : ℝ) ≤ (4 * r ^ 2) ^ r := by
    calc (4 : ℝ) = 4 ^ (1 : ℝ) := (_root_.Real.rpow_one 4).symm
      _ ≤ (4 * r ^ 2) ^ (1 : ℝ) := _root_.Real.rpow_le_rpow (by positivity) h4r2 zero_le_one
      _ ≤ (4 * r ^ 2) ^ r := _root_.Real.rpow_le_rpow_of_exponent_le (by linarith) hr
  have h4_lt_H : 4 < H := h4_le_pow.trans_lt hH
  have hH0 : 0 < H := by linarith
  have h1_lt_logH : 1 < _root_.Real.log H := by
    have hexp1 : _root_.Real.exp 1 < 4 := by linarith [_root_.Real.exp_one_lt_d9]
    rw [← _root_.Real.log_exp 1]
    exact _root_.Real.log_lt_log (_root_.Real.exp_pos 1) (hexp1.trans h4_lt_H)
  have hlogH_pos : 0 < _root_.Real.log H := zero_lt_one.trans h1_lt_logH
  rcases le_or_gt L 1 with _hL1 | _hL1
  · have h2r : 1 ≤ (2 : ℝ) ^ r := _root_.Real.one_le_rpow (by norm_num) hr_pos.le
    have hlogr : 1 ≤ (_root_.Real.log H) ^ r :=
      _root_.Real.one_le_rpow h1_lt_logH.le hr_pos.le
    have h1_lt_2rH : 1 < 2 ^ r * H := by
      have hH_le : H ≤ 2 ^ r * H := le_mul_of_one_le_left hH0.le h2r
      linarith [h4_lt_H]
    have h2rH_le : 2 ^ r * H ≤ 2 ^ r * H * (_root_.Real.log H) ^ r :=
      le_mul_of_one_le_right (by positivity) hlogr
    linarith
  · by_contra! hge
    set T : ℝ := 2 ^ r * H * (_root_.Real.log H) ^ r
    have hlogH_gt_r : r < _root_.Real.log H := by
      have hexp_lt : _root_.Real.exp r < H := by
        have h1 : _root_.Real.exp 1 < 4 := by linarith [_root_.Real.exp_one_lt_d9]
        have h_base : _root_.Real.exp 1 < 4 * r ^ 2 := by linarith
        calc _root_.Real.exp r = (_root_.Real.exp 1) ^ r := by rw [← _root_.Real.exp_mul, one_mul]
          _ < (4 * r ^ 2) ^ r :=
              _root_.Real.rpow_lt_rpow (_root_.Real.exp_pos 1).le h_base hr_pos
          _ < H := hH
      rw [← _root_.Real.log_exp r]
      exact _root_.Real.log_lt_log (_root_.Real.exp_pos r) hexp_lt
    have hT_gt_exp : _root_.Real.exp r < T := by
      have h1 : (1 : ℝ) ≤ 2 ^ r := _root_.Real.one_le_rpow (by norm_num) hr_pos.le
      have h2 : (1 : ℝ) ≤ (_root_.Real.log H) ^ r :=
        _root_.Real.one_le_rpow h1_lt_logH.le hr_pos.le
      have hexp_lt_H : _root_.Real.exp r < H := by
        rw [← _root_.Real.log_lt_log_iff (_root_.Real.exp_pos r) hH0, _root_.Real.log_exp]
        exact hlogH_gt_r
      have hH_le_T : H ≤ T := by
        calc H = 1 * H * 1 := by ring
          _ ≤ 2 ^ r * H * (_root_.Real.log H) ^ r := by gcongr
      exact hexp_lt_H.trans_le hH_le_T
    have hmono : T / (_root_.Real.log T) ^ r ≤ L / (_root_.Real.log L) ^ r :=
      div_log_rpow_mono_of_exp_le hr_pos hT_gt_exp.le hge
    have hlog_bound : _root_.Real.log T ≤ 2 * _root_.Real.log H := by
      have h2r_pos : 0 < (2 : ℝ) ^ r := _root_.Real.rpow_pos_of_pos two_pos r
      have hlogr_pos : 0 < (_root_.Real.log H) ^ r := _root_.Real.rpow_pos_of_pos hlogH_pos r
      have hlogT_eq :
          _root_.Real.log T =
            r * _root_.Real.log 2 + _root_.Real.log H +
              r * _root_.Real.log (_root_.Real.log H) := by
        simp only [T]
        rw [_root_.Real.log_mul (mul_pos h2r_pos hH0).ne' hlogr_pos.ne',
          _root_.Real.log_mul h2r_pos.ne' hH0.ne', _root_.Real.log_rpow two_pos,
          _root_.Real.log_rpow hlogH_pos]
      have h4r2_log : r * _root_.Real.log (4 * r ^ 2) < _root_.Real.log H := by
        rw [← _root_.Real.log_rpow (by positivity : (0 : ℝ) < 4 * r ^ 2)]
        exact _root_.Real.log_lt_log (by positivity) hH
      have hy_pos : 0 < _root_.Real.log H / r := div_pos hlogH_pos hr_pos
      have h4r2_eq : _root_.Real.log (4 * r ^ 2) = 2 * _root_.Real.log (2 * r) := by
        rw [show (4 * r ^ 2 : ℝ) = (2 * r) ^ 2 by ring, _root_.Real.log_pow]
        norm_num
      have hy_gt : 2 * _root_.Real.log (2 * r) < _root_.Real.log H / r := by
        rw [lt_div_iff₀ hr_pos]
        rw [h4r2_eq, mul_comm] at h4r2_log
        linarith
      have hlog_half : _root_.Real.log (_root_.Real.log H / r) < (_root_.Real.log H / r) / 2 :=
        log_lt_half_self hy_pos
      have hlog_logH :
          _root_.Real.log (_root_.Real.log H) =
            _root_.Real.log r + _root_.Real.log (_root_.Real.log H / r) := by
        rw [← _root_.Real.log_mul hr_pos.ne' hy_pos.ne', mul_div_cancel₀ _ hr_pos.ne']
      have hsum_lt :
          _root_.Real.log 2 + _root_.Real.log (_root_.Real.log H) < _root_.Real.log H / r := by
        calc _root_.Real.log 2 + _root_.Real.log (_root_.Real.log H)
            = _root_.Real.log 2 + _root_.Real.log r +
                _root_.Real.log (_root_.Real.log H / r) := by rw [hlog_logH]; ring
          _ = _root_.Real.log (2 * r) + _root_.Real.log (_root_.Real.log H / r) := by
              rw [_root_.Real.log_mul two_ne_zero hr_pos.ne']
          _ < (_root_.Real.log H / r) / 2 + (_root_.Real.log H / r) / 2 := by linarith
          _ = _root_.Real.log H / r := by ring
      have hmul_lt :
          r * _root_.Real.log 2 + r * _root_.Real.log (_root_.Real.log H) < _root_.Real.log H := by
        calc r * _root_.Real.log 2 + r * _root_.Real.log (_root_.Real.log H)
            = r * (_root_.Real.log 2 + _root_.Real.log (_root_.Real.log H)) := by ring
          _ < r * (_root_.Real.log H / r) := mul_lt_mul_of_pos_left hsum_lt hr_pos
          _ = _root_.Real.log H := mul_div_cancel₀ _ hr_pos.ne'
      linarith
    have hlogT_pos : 0 < _root_.Real.log T := by
      have : r < _root_.Real.log T := by
        rw [← _root_.Real.log_exp r]
        exact _root_.Real.log_lt_log (_root_.Real.exp_pos r) hT_gt_exp
      exact hr_pos.trans this
    have hT_div_ge : H ≤ T / (_root_.Real.log T) ^ r := by
      have hpow_le : (_root_.Real.log T) ^ r ≤ (2 * _root_.Real.log H) ^ r :=
        _root_.Real.rpow_le_rpow hlogT_pos.le hlog_bound hr_pos.le
      have h2_mul_log_eq : (2 * _root_.Real.log H) ^ r = 2 ^ r * (_root_.Real.log H) ^ r :=
        _root_.Real.mul_rpow zero_le_two hlogH_pos.le
      calc H = T / (2 ^ r * (_root_.Real.log H) ^ r) := by
            simp only [T]
            field_simp
        _ = T / (2 * _root_.Real.log H) ^ r := by rw [h2_mul_log_eq]
        _ ≤ T / (_root_.Real.log T) ^ r := by
            gcongr
    linarith

/-- **Guzmán Sánchez–Luca lemma** (natural-exponent form): if $1 \le m$, $(4 m^2)^m < H$, and
$L / (\log L)^m < H$, then $L < 2^m H (\log H)^m$. -/
theorem lt_two_pow_mul_log_pow_of_div_log_pow_lt_nat {m : ℕ} (hm : 1 ≤ m) {H L : ℝ}
    (hH : ((4 * (m : ℝ) ^ 2) ^ m) < H) (hL : L / (_root_.Real.log L) ^ m < H) :
    L < 2 ^ m * H * (_root_.Real.log H) ^ m := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hH' : (4 * (m : ℝ) ^ 2) ^ (m : ℝ) < H := by simpa [_root_.Real.rpow_natCast] using hH
  have hL' : L / (_root_.Real.log L) ^ (m : ℝ) < H := by
    simpa [_root_.Real.rpow_natCast] using hL
  have hres := lt_two_pow_mul_log_pow_of_div_log_pow_lt hmR hH' hL'
  simpa [_root_.Real.rpow_natCast] using hres

/-! ### 2. Dujella–Pethő Baker–Davenport reduction lemma -/

/-- **Dujella–Pethő Baker–Davenport reduction lemma** (explicit rational-approximation form):
given $B > 1$, a rational approximation $p / q$ with $q > 0$, and a positive margin
$\varepsilon \le \|\mu q\|_{\mathbb{Z}} - M |\kappa q - p|$, any integers $m, n, k \in \mathbb{N}$
with $m \le M$ satisfying $|m \kappa - n + \mu| < A B^{-k}$ obey
$k < \log(A q / \varepsilon) / \log B$. -/
theorem lt_log_div_log_of_dujellaPetho_of_int {κ A B μ : ℝ} (hB : 1 < B) {M : ℕ}
    {p : ℤ} {q : ℕ} (hq : 0 < q) {ε : ℝ} (hε : 0 < ε)
    (hmargin : ε ≤ distInt (μ * q) - (M : ℝ) * |κ * q - p|) {m n k : ℕ} (hm : m ≤ M)
    (hlt : |m * κ - n + μ| < A * B ^ (-(k : ℝ))) :
    (k : ℝ) < _root_.Real.log (A * q / ε) / _root_.Real.log B := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hB_pos : 0 < B := zero_lt_one.trans hB
  have hlogB_pos : 0 < _root_.Real.log B := _root_.Real.log_pos hB
  have hm_le : (m : ℝ) ≤ M := by exact_mod_cast hm
  let z : ℤ := (m : ℤ) * p - (n : ℤ) * (q : ℤ)
  have hmul : |(q : ℝ) * (m * κ - n + μ)| < (q : ℝ) * A * B ^ (-(k : ℝ)) := by
    calc |(q : ℝ) * (m * κ - n + μ)| = (q : ℝ) * |m * κ - n + μ| := by
          rw [abs_mul, abs_of_pos hq_pos]
      _ < (q : ℝ) * (A * B ^ (-(k : ℝ))) := mul_lt_mul_of_pos_left hlt hq_pos
      _ = (q : ℝ) * A * B ^ (-(k : ℝ)) := by ring
  have hlower : distInt (μ * q) - (M : ℝ) * |κ * q - p| ≤ |(q : ℝ) * (m * κ - n + μ)| := by
    have htri1 : distInt (μ * q) ≤ |μ * q + (z : ℝ)| := by
      rw [← distInt_add_intCast (μ * q) z]
      exact distInt_le_abs_sub_int (μ * q + z) 0 |> fun h ↦ by simpa using h
    have htri2 : |μ * q + (z : ℝ)| ≤ |(q : ℝ) * (m * κ - n + μ)| + (m : ℝ) * |κ * q - p| := by
      have hdecomp : μ * q + (z : ℝ) = (q : ℝ) * (m * κ - n + μ) - (m : ℝ) * (κ * q - p) := by
        simp only [z]
        push_cast
        ring
      rw [hdecomp]
      calc |(q : ℝ) * (m * κ - n + μ) - (m : ℝ) * (κ * q - p)|
          ≤ |(q : ℝ) * (m * κ - n + μ)| + |(m : ℝ) * (κ * q - p)| := abs_sub _ _
        _ = |(q : ℝ) * (m * κ - n + μ)| + (m : ℝ) * |κ * q - p| := by
            have hm_abs : |(m : ℝ) * (κ * q - p)| = (m : ℝ) * |κ * q - p| := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
            rw [hm_abs]
    have hm_mul : (m : ℝ) * |κ * q - p| ≤ (M : ℝ) * |κ * q - p| :=
      mul_le_mul_of_nonneg_right hm_le (abs_nonneg _)
    linarith
  have hε_lt : ε < (q : ℝ) * A * B ^ (-(k : ℝ)) := by
    have h1 : ε ≤ |(q : ℝ) * (m * κ - n + μ)| := hmargin.trans hlower
    exact h1.trans_lt hmul
  have hpow_lt : B ^ (k : ℝ) < A * q / ε := by
    rw [_root_.Real.rpow_neg hB_pos.le, ← div_eq_mul_inv] at hε_lt
    have hε_lt' : ε < (q : ℝ) * A / B ^ (k : ℝ) := hε_lt
    rw [lt_div_iff₀ (_root_.Real.rpow_pos_of_pos hB_pos _)] at hε_lt'
    rw [lt_div_iff₀ hε]
    linarith
  have hlog_lt : (k : ℝ) * _root_.Real.log B < _root_.Real.log (A * q / ε) := by
    have h := _root_.Real.log_lt_log (_root_.Real.rpow_pos_of_pos hB_pos k) hpow_lt
    rwa [_root_.Real.log_rpow hB_pos] at h
  exact (lt_div_iff₀ hlogB_pos).mpr hlog_lt

/-- **Dujella–Pethő Baker–Davenport reduction lemma** (explicit rational-approximation lower-bound
form): given $B > 1$, $p / q$ with $q > 0$, and $0 < \varepsilon \le \|\mu q\|_{\mathbb{Z}} - M
|\kappa q - p|$, no $m, n, k \in \mathbb{N}$ with $m \le M$ and
$\log(A q / \varepsilon) / \log B \le k$ can satisfy $|m \kappa - n + \mu| < A B^{-k}$. -/
theorem dujellaPetho_reduction_of_int {κ A B μ : ℝ} (hB : 1 < B) {M : ℕ}
    {p : ℤ} {q : ℕ} (hq : 0 < q) {ε : ℝ} (hε : 0 < ε)
    (hmargin : ε ≤ distInt (μ * q) - (M : ℝ) * |κ * q - p|) {m n k : ℕ} (hm : m ≤ M)
    (hk : _root_.Real.log (A * q / ε) / _root_.Real.log B ≤ k) :
    ¬ |m * κ - n + μ| < A * B ^ (-(k : ℝ)) :=
  fun hlt ↦ (lt_log_div_log_of_dujellaPetho_of_int hB hq hε hmargin hm hlt).not_ge hk

/-- **Dujella–Pethő Baker–Davenport reduction lemma** (continued-fraction direct cutoff form):
given $B > 1$, $M > 1$, and a convergent index `idx` of $\kappa$ with
$6 M < q_{\mathrm{idx}}(\kappa)$, if $0 < \varepsilon \le \|\mu q\|_{\mathbb{Z}} - M
\|q \kappa\|_{\mathbb{Z}}$, then any $m, n, k \in \mathbb{N}$ with $m \le M$ satisfying
$|m \kappa - n + \mu| < A B^{-k}$ obey $k < \log(A q / \varepsilon) / \log B$. -/
theorem lt_log_div_log_of_dujellaPetho {κ A B μ : ℝ} (hB : 1 < B) {M : ℕ} (hM : 1 < M)
    (idx : ℕ) (hq_gt : 6 * M < (κ.convergent idx).den) {ε : ℝ} (hε : 0 < ε)
    (hmargin : ε ≤ distInt (μ * (κ.convergent idx).den) -
      (M : ℝ) * distInt ((κ.convergent idx).den * κ))
    {m n k : ℕ} (hm : m ≤ M)
    (hlt : |m * κ - n + μ| < A * B ^ (-(k : ℝ))) :
    (k : ℝ) < _root_.Real.log (A * (κ.convergent idx).den / ε) / _root_.Real.log B := by
  set p : ℤ := (κ.convergent idx).num
  set q : ℕ := (κ.convergent idx).den
  have hq_pos : 0 < q := (κ.convergent idx).pos
  have hqR_pos : (0 : ℝ) < q := by exact_mod_cast hq_pos
  have hq12 : 12 < q := by omega
  have hqR12 : (12 : ℝ) < q := by exact_mod_cast hq12
  have hconv_err := abs_sub_convergent_le κ idx
  have hq_le_q1 : (q : ℝ) ≤ (κ.convergent (idx + 1)).den := by
    exact_mod_cast monotone_den_convergent κ idx.le_succ
  have hq1_pos : (0 : ℝ) < (κ.convergent (idx + 1)).den := by
    exact_mod_cast (κ.convergent (idx + 1)).pos
  have hlin_err : |κ * q - p| ≤ 1 / (q : ℝ) := by
    have hmul : |κ * q - p| = (q : ℝ) * |κ - κ.convergent idx| := by
      rw [Rat.cast_def, show κ * q - p = (q : ℝ) * (κ - (p : ℝ) / q) by field_simp,
        abs_mul, abs_of_pos hqR_pos]
    rw [hmul]
    calc (q : ℝ) * |κ - κ.convergent idx|
        ≤ (q : ℝ) * (1 / ((q : ℝ) * (κ.convergent (idx + 1)).den)) :=
          mul_le_mul_of_nonneg_left hconv_err hqR_pos.le
      _ = 1 / ((κ.convergent (idx + 1)).den : ℝ) := by field_simp
      _ ≤ 1 / (q : ℝ) := one_div_le_one_div_of_le hqR_pos hq_le_q1
  have herr_half : |κ * q - p| < 1 / 2 := by
    have : 1 / (q : ℝ) < 1 / 2 := one_div_lt_one_div_of_lt two_pos (by linarith)
    exact hlin_err.trans_lt this
  have hdist_eq : |κ * q - p| = distInt ((q : ℝ) * κ) := by
    refine le_antisymm ?_ ?_
    · rw [distInt_def]
      by_contra! hlt
      have hround_ne : round ((q : ℝ) * κ) ≠ p := fun heq ↦ by
        rw [heq, mul_comm] at hlt
        exact lt_irrefl _ hlt
      have h1 : (1 : ℝ) ≤ |((round ((q : ℝ) * κ) - p : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hround_ne)
      have htri : |((round ((q : ℝ) * κ) - p : ℤ) : ℝ)| ≤
          |(q : ℝ) * κ - round ((q : ℝ) * κ)| + |κ * q - p| := by
        have : ((round ((q : ℝ) * κ) - p : ℤ) : ℝ) =
            (κ * q - p) - ((q : ℝ) * κ - round ((q : ℝ) * κ)) := by push_cast; ring
        rw [this]
        calc |(κ * q - p) - ((q : ℝ) * κ - round ((q : ℝ) * κ))|
            ≤ |κ * q - p| + |(q : ℝ) * κ - round ((q : ℝ) * κ)| := abs_sub _ _
          _ = |(q : ℝ) * κ - round ((q : ℝ) * κ)| + |κ * q - p| := add_comm _ _
      linarith [distInt_le_half ((q : ℝ) * κ)]
    · rw [mul_comm (q : ℝ) κ]
      exact distInt_le_abs_sub_int (κ * q) p
  rw [← hdist_eq] at hmargin
  exact lt_log_div_log_of_dujellaPetho_of_int hB hq_pos hε hmargin hm hlt

/-- **Dujella–Pethő Baker–Davenport reduction lemma** (continued-fraction convergent form):
given $B > 1$, $M > 1$, and a convergent index `idx` of $\kappa$ whose denominator
$q = q_{\mathrm{idx}}(\kappa)$ satisfies $6 M < q$, if $0 < \varepsilon \le
\|\mu q\|_{\mathbb{Z}} - M \|q \kappa\|_{\mathbb{Z}}$, then no $m, n, k \in \mathbb{N}$ with
$m \le M$ and $\log(A q / \varepsilon) / \log B \le k$ can satisfy
$|m \kappa - n + \mu| < A B^{-k}$. -/
theorem dujellaPetho_reduction {κ A B μ : ℝ} (hB : 1 < B) {M : ℕ} (hM : 1 < M)
    (idx : ℕ) (hq_gt : 6 * M < (κ.convergent idx).den) {ε : ℝ} (hε : 0 < ε)
    (hmargin : ε ≤ distInt (μ * (κ.convergent idx).den) -
      (M : ℝ) * distInt ((κ.convergent idx).den * κ))
    {m n k : ℕ} (hm : m ≤ M)
    (hk : _root_.Real.log (A * (κ.convergent idx).den / ε) / _root_.Real.log B ≤ k) :
    ¬ |m * κ - n + μ| < A * B ^ (-(k : ℝ)) :=
  fun hlt ↦ (lt_log_div_log_of_dujellaPetho hB hM idx hq_gt hε hmargin hm hlt).not_ge hk

/-! ### 3. Legendre finite-window convergent and partial-quotient lower bound -/

/-- Integer-ratio formulation of **Legendre's theorem**: if $x \in \mathbb{Z}$, $y \in \mathbb{N}$
with $0 < y$, and $|\kappa - x / y| < 1 / (2 y^2)$, then $(x : \mathbb{Q}) / y$ is a convergent
of the regular continued fraction of $\kappa$. -/
theorem exists_convergent_of_abs_sub_int_div_lt {κ : ℝ} {x : ℤ} {y : ℕ} (hy : 0 < y)
    (h : |κ - (x : ℝ) / y| < 1 / (2 * (y : ℝ) ^ 2)) :
    ∃ k : ℕ, (x : ℚ) / y = κ.convergent k := by
  set r : ℚ := (x : ℚ) / y
  have hr_cast : (r : ℝ) = (x : ℝ) / y := by simp [r]
  have hdvd : r.den ≤ y := by
    have hd := Rat.den_dvd x y
    rw [Rat.divInt_eq_div] at hd
    exact Nat.le_of_dvd hy (Int.natCast_dvd_natCast.mp hd)
  have hle : 1 / (2 * (y : ℝ) ^ 2) ≤ 1 / (2 * (r.den : ℝ) ^ 2) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    gcongr
  have hrat : |κ - (r : ℝ)| < 1 / (2 * (r.den : ℝ) ^ 2) := by
    rw [hr_cast]
    exact h.trans_le hle
  exact exists_rat_eq_convergent hrat

/-- Maximum of the first $N$ partial quotients $\max_{0 \le k < N} a_{k+1}(\kappa)$ of $\kappa$
(`0` when $N = 0$). -/
noncomputable def maxPartialQuotientPrefix (κ : ℝ) (N : ℕ) : ℕ :=
  (Finset.range N).sup κ.partialQuotient

/-- Definitional equality for `PaperLib.Real.maxPartialQuotientPrefix`. -/
theorem maxPartialQuotientPrefix_def (κ : ℝ) (N : ℕ) :
    maxPartialQuotientPrefix κ N = (Finset.range N).sup κ.partialQuotient := by rfl

/-- At `N = 0`, `PaperLib.Real.maxPartialQuotientPrefix κ 0 = 0`. -/
@[simp, grind =]
theorem maxPartialQuotientPrefix_zero (κ : ℝ) : maxPartialQuotientPrefix κ 0 = 0 := by
  simp [maxPartialQuotientPrefix_def]

/-- Every partial quotient with index `k < N` is bounded above by
`PaperLib.Real.maxPartialQuotientPrefix κ N`. -/
theorem le_maxPartialQuotientPrefix {κ : ℝ} {k N : ℕ} (hk : k < N) :
    κ.partialQuotient k ≤ maxPartialQuotientPrefix κ N :=
  Finset.le_sup (f := κ.partialQuotient) (Finset.mem_range.mpr hk)

/-- Prefix monotonicity of `PaperLib.Real.maxPartialQuotientPrefix`. -/
theorem maxPartialQuotientPrefix_mono (κ : ℝ) {M N : ℕ} (hMN : M ≤ N) :
    maxPartialQuotientPrefix κ M ≤ maxPartialQuotientPrefix κ N :=
  Finset.sup_mono (Finset.range_mono hMN)

/-- Upper-bound characterization of `PaperLib.Real.maxPartialQuotientPrefix`. -/
@[grind =]
theorem maxPartialQuotientPrefix_le_iff {κ : ℝ} {N B : ℕ} :
    maxPartialQuotientPrefix κ N ≤ B ↔ ∀ k < N, κ.partialQuotient k ≤ B := by
  simp [maxPartialQuotientPrefix_def]

/-- Maximum continued-fraction term
$\max(\lfloor \kappa \rfloor, \max_{0 \le k < N} a_{k+1}(\kappa))$ over the floor
$a_0(\kappa) = \lfloor \kappa \rfloor$ and the first $N$ partial quotients. -/
noncomputable def maxCfTerm (κ : ℝ) (N : ℕ) : ℤ :=
  max ⌊κ⌋ (maxPartialQuotientPrefix κ N : ℤ)

/-- Definitional equality for `PaperLib.Real.maxCfTerm`. -/
theorem maxCfTerm_def (κ : ℝ) (N : ℕ) :
    maxCfTerm κ N = max ⌊κ⌋ (maxPartialQuotientPrefix κ N : ℤ) := by rfl

/-- At `N = 0`, `PaperLib.Real.maxCfTerm κ 0 = max ⌊κ⌋ 0`. -/
@[simp, grind =]
theorem maxCfTerm_zero (κ : ℝ) : maxCfTerm κ 0 = max ⌊κ⌋ 0 := by
  simp [maxCfTerm_def]

/-- `PaperLib.Real.maxCfTerm κ N` is always nonnegative. -/
theorem nonneg_maxCfTerm (κ : ℝ) (N : ℕ) : 0 ≤ maxCfTerm κ N :=
  le_trans (Int.natCast_nonneg _) (le_max_right _ _)

/-- `⌊κ⌋ ≤ PaperLib.Real.maxCfTerm κ N`. -/
theorem floor_le_maxCfTerm (κ : ℝ) (N : ℕ) : ⌊κ⌋ ≤ maxCfTerm κ N :=
  le_max_left _ _

/-- `(PaperLib.Real.maxPartialQuotientPrefix κ N : ℤ) ≤ PaperLib.Real.maxCfTerm κ N`. -/
theorem maxPartialQuotientPrefix_le_maxCfTerm (κ : ℝ) (N : ℕ) :
    (maxPartialQuotientPrefix κ N : ℤ) ≤ maxCfTerm κ N :=
  le_max_right _ _

/-- Every partial quotient with index `k < N` satisfies
`(κ.partialQuotient k : ℤ) ≤ PaperLib.Real.maxCfTerm κ N`. -/
theorem partialQuotient_le_maxCfTerm {κ : ℝ} {k N : ℕ} (hk : k < N) :
    (κ.partialQuotient k : ℤ) ≤ maxCfTerm κ N :=
  (Int.ofNat_le.mpr (le_maxPartialQuotientPrefix hk)).trans
    (maxPartialQuotientPrefix_le_maxCfTerm κ N)

/-- Prefix monotonicity of `PaperLib.Real.maxCfTerm`. -/
theorem maxCfTerm_mono (κ : ℝ) {M N : ℕ} (hMN : M ≤ N) :
    maxCfTerm κ M ≤ maxCfTerm κ N :=
  max_le_max_left ⌊κ⌋ (Int.ofNat_le.mpr (maxPartialQuotientPrefix_mono κ hMN))

private lemma one_div_partialQuotient_add_two_mul_sq_lt_abs_sub_convergent_of_not_terminatedAt
    {κ : ℝ} {j : ℕ} (ht : ¬(GenContFract.of κ).TerminatedAt j) :
    1 / ((κ.partialQuotient j + 2 : ℝ) * ((κ.convergent j).den : ℝ) ^ 2) <
      |κ - κ.convergent j| := by
  have hq_pos : (0 : ℝ) < (κ.convergent j).den := by exact_mod_cast (κ.convergent j).pos
  have hden_le : ((κ.convergent (j + 1)).den : ℝ) ≤
      (κ.partialQuotient j + 1 : ℝ) * (κ.convergent j).den := by
    exact_mod_cast den_convergent_succ_le_partialQuotient_add_one_mul_of_not_terminatedAt ht
  have hlow : 1 / ((κ.convergent j).den * ((κ.convergent j).den + (κ.convergent (j + 1)).den)) <
      |κ - κ.convergent j| := by
    rw [den_convergent, den_convergent, ← convs_eq_convergent]
    exact GenContFract.one_div_lt_abs_sub_convs ht
  refine lt_of_le_of_lt ?_ hlow
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc ((κ.convergent j).den : ℝ) * ((κ.convergent j).den + (κ.convergent (j + 1)).den)
      ≤ ((κ.convergent j).den : ℝ) *
          ((κ.convergent j).den + (κ.partialQuotient j + 1 : ℝ) * (κ.convergent j).den) :=
        mul_le_mul_of_nonneg_left (by linarith) hq_pos.le
    _ = (κ.partialQuotient j + 2 : ℝ) * ((κ.convergent j).den : ℝ) ^ 2 := by ring

/-- **Legendre finite-window partial-quotient lower bound**: if $M < q_N(\kappa)$, then for every
integer $x \in \mathbb{Z}$ and every $0 < y < M$,
$$\frac{1}{(\max_{0 \le k < N} a_{k+1}(\kappa) + 2)\,y^2} \le \left|\kappa - \frac{x}{y}\right|,$$
holding unconditionally (even when $\kappa$ is rational). -/
theorem one_div_maxPartialQuotientPrefix_add_two_mul_sq_le_abs_sub {κ : ℝ} {M N : ℕ}
    (hM : M < (κ.convergent N).den) {x : ℤ} {y : ℕ} (hy0 : 0 < y) (hyM : y < M) :
    1 / (((maxPartialQuotientPrefix κ N : ℝ) + 2) * (y : ℝ) ^ 2) ≤ |κ - (x : ℝ) / y| := by
  by_cases hfar : 1 / (2 * (y : ℝ) ^ 2) ≤ |κ - (x : ℝ) / y|
  · refine le_trans ?_ hfar
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith [sq_nonneg (y : ℝ), (Nat.cast_nonneg (maxPartialQuotientPrefix κ N) : (0 : ℝ) ≤ _)]
  · push Not at hfar
    obtain ⟨j, hj⟩ := exists_convergent_of_abs_sub_int_div_lt hy0 hfar
    have hqj_le_y : (κ.convergent j).den ≤ y := by
      have hd := Rat.den_dvd x y
      rw [Rat.divInt_eq_div] at hd
      rw [← hj]
      exact Nat.le_of_dvd hy0 (Int.natCast_dvd_natCast.mp hd)
    have hqj_lt_qN : (κ.convergent j).den < (κ.convergent N).den :=
      hqj_le_y.trans_lt (hyM.trans hM)
    have hjN : j < N := by
      by_contra hle
      exact hqj_lt_qN.not_ge (monotone_den_convergent κ (not_lt.mp hle))
    have hnot_term : ¬(GenContFract.of κ).TerminatedAt j := by
      intro ht
      have hstab : κ.convergent N = κ.convergent j := by
        apply Rat.cast_injective (α := ℝ)
        rw [← convs_eq_convergent, ← convs_eq_convergent]
        exact GenContFract.convs_stable_of_terminated hjN.le ht
      rw [hstab] at hqj_lt_qN
      exact lt_irrefl _ hqj_lt_qN
    have hconv_lt :=
      one_div_partialQuotient_add_two_mul_sq_lt_abs_sub_convergent_of_not_terminatedAt hnot_term
    have ha_le : (κ.partialQuotient j : ℝ) ≤ maxPartialQuotientPrefix κ N := by
      exact_mod_cast le_maxPartialQuotientPrefix hjN
    have hqj_pos : (0 : ℝ) < (κ.convergent j).den := by exact_mod_cast (κ.convergent j).pos
    have hqj_le_yR : ((κ.convergent j).den : ℝ) ≤ y := by exact_mod_cast hqj_le_y
    have hden_le : (κ.partialQuotient j + 2 : ℝ) * ((κ.convergent j).den : ℝ) ^ 2 ≤
        ((maxPartialQuotientPrefix κ N : ℝ) + 2) * (y : ℝ) ^ 2 := by
      have h1 : (κ.partialQuotient j + 2 : ℝ) ≤ (maxPartialQuotientPrefix κ N : ℝ) + 2 := by
        linarith
      have h2 : ((κ.convergent j).den : ℝ) ^ 2 ≤ (y : ℝ) ^ 2 :=
        pow_le_pow_left₀ hqj_pos.le hqj_le_yR 2
      exact mul_le_mul h1 h2 (by positivity) (by linarith)
    have hcast : (κ.convergent j : ℝ) = (x : ℝ) / y := by
      rw [← hj]
      simp
    rw [hcast] at hconv_lt
    refine (one_div_le_one_div_of_le (by positivity) hden_le).trans hconv_lt.le

/-- **Legendre finite-window continued-fraction term lower bound**: if $M < q_N(\kappa)$, then
for every integer $x \in \mathbb{Z}$ and every $0 < y < M$,
$$\frac{1}{(\mathrm{maxCfTerm}(\kappa, N) + 2)\,y^2} \le \left|\kappa - \frac{x}{y}\right|,$$
holding unconditionally even when $\kappa$ is rational. -/
theorem one_div_maxCfTerm_add_two_mul_sq_le_abs_sub {κ : ℝ} {M N : ℕ}
    (hM : M < (κ.convergent N).den) {x : ℤ} {y : ℕ} (hy0 : 0 < y) (hyM : y < M) :
    1 / (((maxCfTerm κ N : ℝ) + 2) * (y : ℝ) ^ 2) ≤ |κ - (x : ℝ) / y| := by
  have hle := one_div_maxPartialQuotientPrefix_add_two_mul_sq_le_abs_sub hM (x := x) hy0 hyM
  refine le_trans ?_ hle
  have hprefix_le : (maxPartialQuotientPrefix κ N : ℝ) ≤ maxCfTerm κ N := by
    exact_mod_cast maxPartialQuotientPrefix_le_maxCfTerm κ N
  refine one_div_le_one_div_of_le (by positivity) ?_
  gcongr

/-! ### 4. Concrete non-vacuity and sharpness witnesses -/

/- Non-vacuity witness for `PaperLib.Real.lt_two_pow_mul_log_pow_of_div_log_pow_lt_nat` at
$r = 2$, $H = 300$, and $L = 5000$: all hypotheses hold and the conclusion gives
$5000 < 4 \cdot 300 \cdot (\log 300)^2$. -/
example :
    (2 : ℝ) ≤ 2 ^ 2 * 300 * (_root_.Real.log 300) ^ 2 ∧
      ((4 * ((2 : ℝ)) ^ 2) ^ (2 : ℕ) < (300 : ℝ)) ∧
      (5000 : ℝ) / (_root_.Real.log 5000) ^ (2 : ℕ) < 300 ∧
      (5000 : ℝ) < 2 ^ 2 * 300 * (_root_.Real.log 300) ^ 2 := by
  have hexp3 : _root_.Real.exp 3 < 30 := by
    have h1 : _root_.Real.exp 1 < 3 := _root_.Real.exp_one_lt_three
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, _root_.Real.exp_add, _root_.Real.exp_add]
    nlinarith [_root_.Real.exp_pos 1]
  have hexp6 : _root_.Real.exp 6 < 5000 := by
    rw [show (6 : ℝ) = 3 + 3 by norm_num, _root_.Real.exp_add]
    nlinarith [_root_.Real.exp_pos 3]
  have h6_lt_log : 6 < _root_.Real.log 5000 := by
    rw [← _root_.Real.log_exp 6]
    exact _root_.Real.log_lt_log (_root_.Real.exp_pos 6) hexp6
  have hdiv : (5000 : ℝ) / (_root_.Real.log 5000) ^ (2 : ℕ) < 300 := by
    have hsq : (36 : ℝ) < (_root_.Real.log 5000) ^ 2 := by nlinarith
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hH : ((4 * ((2 : ℝ)) ^ 2) ^ (2 : ℕ) < (300 : ℝ)) := by norm_num
  have hbound : (5000 : ℝ) < 2 ^ 2 * 300 * (_root_.Real.log 300) ^ 2 :=
    lt_two_pow_mul_log_pow_of_div_log_pow_lt_nat (m := 2) (by decide) hH hdiv
  refine ⟨by linarith, hH, hdiv, hbound⟩

/-- Sharpness witness for `PaperLib.Real.lt_two_pow_mul_log_pow_of_div_log_pow_lt` at $r = 1$:
the factor $2^r$ cannot be omitted (dropped to $1$), since $H = e^2$ and $L = 3 e^2$ satisfy
$(4 \cdot 1^2)^1 < H$ and $L / (\log L)^1 < H$, yet $H (\log H)^1 < L$ fails the $1$-fold
bound. -/
theorem guzmanSanchezLuca_sharpness_two_pow_needed :
    ∃ r H L : ℝ, 1 ≤ r ∧ 0 < H ∧ (4 * r ^ 2) ^ r < H ∧ 0 ≤ L ∧
      L / (_root_.Real.log L) ^ r < H ∧ H * (_root_.Real.log H) ^ r < L := by
  refine ⟨1, _root_.Real.exp 2, 3 * _root_.Real.exp 2, le_rfl, _root_.Real.exp_pos 2, ?_,
    by positivity, ?_, ?_⟩
  · have h1 : (27 / 10 : ℝ) < _root_.Real.exp 1 := by linarith [_root_.Real.exp_one_gt_d9]
    have h2 : (7 : ℝ) < _root_.Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, _root_.Real.exp_add]
      nlinarith
    norm_num
    linarith
  · have hlog : _root_.Real.log (3 * _root_.Real.exp 2) = _root_.Real.log 3 + 2 := by
      rw [_root_.Real.log_mul (by norm_num) (_root_.Real.exp_pos 2).ne', _root_.Real.log_exp]
    have hlog3 : 1 < _root_.Real.log 3 := by
      rw [← _root_.Real.log_exp 1]
      exact _root_.Real.log_lt_log (_root_.Real.exp_pos 1) _root_.Real.exp_one_lt_three
    rw [_root_.Real.rpow_one, hlog, div_lt_iff₀ (by linarith)]
    nlinarith [_root_.Real.exp_pos 2]
  · simp only [_root_.Real.rpow_one, _root_.Real.log_exp]
    linarith [_root_.Real.exp_pos 2]

private lemma sqrt_two_bounds : (1414 / 1000 : ℝ) < √2 ∧ √2 < 1415 / 1000 := by
  constructor
  · rw [← _root_.Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414 / 1000)]
    exact _root_.Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← _root_.Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1415 / 1000)]
    exact _root_.Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma floor_sqrt_two : ⌊√2⌋ = 1 :=
  Int.floor_eq_iff.mpr ⟨by push_cast; linarith [sqrt_two_bounds.1],
    by push_cast; linarith [sqrt_two_bounds.2]⟩

private lemma floor_sqrt_two_add_one : ⌊√2 + 1⌋ = 2 := by
  have h1 := sqrt_two_bounds.1
  have h2 := sqrt_two_bounds.2
  exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩

private lemma inv_fract_sqrt_two : (Int.fract √2)⁻¹ = √2 + 1 := by
  rw [Int.fract, floor_sqrt_two, Int.cast_one]
  have hsq : (√2 : ℝ) ^ 2 = 2 := _root_.Real.sq_sqrt zero_le_two
  have hne : √2 - 1 ≠ 0 := by linarith [sqrt_two_bounds.1]
  rw [inv_eq_iff_eq_inv]
  field_simp [hne]
  nlinarith [hsq]

private lemma inv_fract_sqrt_two_add_one : (Int.fract (√2 + 1))⁻¹ = √2 + 1 := by
  rw [Int.fract, floor_sqrt_two_add_one]
  have hsq : (√2 : ℝ) ^ 2 = 2 := _root_.Real.sq_sqrt zero_le_two
  have hne : √2 + 1 - ((2 : ℤ) : ℝ) ≠ 0 := by push_cast; linarith [sqrt_two_bounds.1]
  rw [inv_eq_iff_eq_inv]
  field_simp [hne]
  push_cast
  nlinarith [hsq]

private lemma convergent_sqrt_two_four : (√2).convergent 4 = 41 / 29 := by
  have h0 : (√2 + 1).convergent 0 = 2 := by
    rw [convergent_zero, floor_sqrt_two_add_one]
    norm_num
  have h1 : (√2 + 1).convergent 1 = 5 / 2 := by
    rw [convergent_succ, floor_sqrt_two_add_one, inv_fract_sqrt_two_add_one, h0]
    norm_num
  have h2 : (√2 + 1).convergent 2 = 12 / 5 := by
    rw [convergent_succ, floor_sqrt_two_add_one, inv_fract_sqrt_two_add_one, h1]
    norm_num
  have h3 : (√2 + 1).convergent 3 = 29 / 12 := by
    rw [convergent_succ, floor_sqrt_two_add_one, inv_fract_sqrt_two_add_one, h2]
    norm_num
  rw [convergent_succ, floor_sqrt_two, inv_fract_sqrt_two, h3]
  norm_num

-- Non-vacuity witness for `PaperLib.Real.dujellaPetho_reduction` and
-- `PaperLib.Real.dujellaPetho_reduction_of_int` on $\kappa = \sqrt{2}$ at convergent index `4`
-- ($p_4 / q_4 = 41 / 29$, $q_4 = 29 > 24 = 6 M$), with $M = 4$, $\mu = 1 / 2$, $A = 10$, $B = 2$,
-- and $\varepsilon = 1 / 4$: no $m \le 4$, $n \in \mathbb{N}$, and $k \ge 11$ satisfy
-- $|m \sqrt{2} - n + 1 / 2| < 10 \cdot 2^{-k}$.
example {m n k : ℕ} (hm : m ≤ 4) (hk : 11 ≤ k) :
    ¬ |(m : ℝ) * √2 - n + 1 / 2| < 10 * (2 : ℝ) ^ (-(k : ℝ)) := by
  have hden : ((√2).convergent 4).den = 29 := by
    rw [convergent_sqrt_two_four]
    norm_num
  have hq_gt : 6 * 4 < ((√2).convergent 4).den := by rw [hden]; decide
  have hsqrt := sqrt_two_bounds
  have herr : distInt (((√2).convergent 4).den * √2) < 1 / 25 := by
    rw [hden]
    refine (distInt_le_abs_sub_int _ 41).trans_lt ?_
    push_cast
    rw [abs_of_pos (by linarith)]
    linarith
  have hdist : distInt ((1 / 2 : ℝ) * ((√2).convergent 4).den) = 1 / 2 := by
    rw [hden]
    have hmul : (1 / 2 : ℝ) * (29 : ℕ) = ((14 : ℤ) : ℝ) + (2 : ℝ)⁻¹ := by norm_num
    rw [hmul, add_comm, distInt_add_intCast]
    refine le_antisymm (distInt_le_half _) ?_
    obtain ⟨z, hz⟩ := exists_int_distInt_eq (2 : ℝ)⁻¹
    rw [hz]
    rcases le_or_gt z 0 with hz0 | hz1
    · have hzR : (z : ℝ) ≤ 0 := Int.cast_nonpos.mpr hz0
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hzR : (1 : ℝ) ≤ z := by exact_mod_cast hz1
      rw [abs_of_nonpos (by linarith)]; linarith
  have hmargin : (1 / 4 : ℝ) ≤ distInt ((1 / 2 : ℝ) * ((√2).convergent 4).den) -
      (4 : ℕ) * distInt (((√2).convergent 4).den * √2) := by
    rw [hdist]
    push_cast
    linarith
  have hlog :
      _root_.Real.log (10 * ((√2).convergent 4).den / (1 / 4 : ℝ)) / _root_.Real.log 2 ≤ k := by
    rw [hden]
    have hlog2 : 0 < _root_.Real.log 2 := _root_.Real.log_pos one_lt_two
    have h2pow11 : (10 * (29 : ℕ) / (1 / 4 : ℝ)) < (2 : ℝ) ^ (11 : ℝ) := by norm_num
    have hlog_lt : _root_.Real.log (10 * (29 : ℕ) / (1 / 4 : ℝ)) < 11 * _root_.Real.log 2 := by
      rw [← _root_.Real.log_rpow two_pos (11 : ℝ)]
      exact _root_.Real.log_lt_log (by norm_num) h2pow11
    have hkR : (11 : ℝ) ≤ k := by exact_mod_cast hk
    have hle11 : _root_.Real.log (10 * (29 : ℕ) / (1 / 4 : ℝ)) / _root_.Real.log 2 ≤ 11 :=
      (div_le_iff₀ hlog2).mpr hlog_lt.le
    exact hle11.trans hkR
  exact dujellaPetho_reduction one_lt_two (by decide) 4 hq_gt (by norm_num)
    hmargin hm hlog

private lemma floor_goldenRatio : ⌊goldenRatio⌋ = 1 :=
  Int.floor_eq_iff.mpr ⟨by norm_num; exact one_lt_goldenRatio.le,
    by norm_num; exact goldenRatio_lt_two⟩

private lemma inv_fract_goldenRatio : (Int.fract goldenRatio)⁻¹ = goldenRatio := by
  rw [Int.fract, floor_goldenRatio, Int.cast_one]
  have hne : goldenRatio - 1 ≠ 0 := sub_ne_zero.mpr one_lt_goldenRatio.ne'
  rw [inv_eq_iff_eq_inv]
  field_simp [hne]
  have hsq : √5 * √5 = 5 := _root_.Real.mul_self_sqrt (by norm_num)
  nlinarith [hsq]

private lemma stream_goldenRatio (k : ℕ) :
    GenContFract.IntFractPair.stream goldenRatio k =
      some (GenContFract.IntFractPair.of goldenRatio) := by
  induction k with
  | zero => exact GenContFract.IntFractPair.stream_zero goldenRatio
  | succ k ih =>
    have hfr : (GenContFract.IntFractPair.of goldenRatio).fr ≠ 0 := by
      change Int.fract goldenRatio ≠ 0
      rw [Int.fract, floor_goldenRatio, Int.cast_one]
      exact sub_ne_zero.mpr one_lt_goldenRatio.ne'
    rw [GenContFract.IntFractPair.stream_succ_of_some ih hfr]
    congr 2
    exact inv_fract_goldenRatio

/-- Every partial quotient of `Real.goldenRatio` equals `1`. -/
theorem goldenRatio_partialQuotient_eq_one (k : ℕ) : goldenRatio.partialQuotient k = 1 := by
  have hs := GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream
    (stream_goldenRatio (k + 1))
  have hp : (GenContFract.of goldenRatio).partDens.get? k =
      some (((GenContFract.IntFractPair.of goldenRatio).b : ℤ) : ℝ) :=
    GenContFract.partDen_eq_s_b hs
  have hb : (GenContFract.IntFractPair.of goldenRatio).b = 1 := floor_goldenRatio
  rw [partialQuotient_def, hp, hb]
  norm_num

/-- Every prefix maximum partial quotient of `Real.goldenRatio` is at most `1`. -/
theorem goldenRatio_maxPartialQuotientPrefix_le_one (N : ℕ) :
    maxPartialQuotientPrefix goldenRatio N ≤ 1 := by
  rw [maxPartialQuotientPrefix_le_iff]
  intro k _
  exact (goldenRatio_partialQuotient_eq_one k).le

/-- Every prefix maximum continued-fraction term of `Real.goldenRatio` equals `1`. -/
theorem goldenRatio_maxCfTerm_eq_one (N : ℕ) : maxCfTerm goldenRatio N = 1 := by
  rw [maxCfTerm_def, floor_goldenRatio]
  exact max_eq_left (Int.ofNat_le.mpr (goldenRatio_maxPartialQuotientPrefix_le_one N))

private lemma goldenRatio_convergent_four : goldenRatio.convergent 4 = 8 / 5 := by
  have h0 : goldenRatio.convergent 0 = 1 := by simp [convergent_zero, floor_goldenRatio]
  have h1 : goldenRatio.convergent 1 = 2 := by
    rw [convergent_succ, floor_goldenRatio, inv_fract_goldenRatio, h0]
    norm_num
  have h2 : goldenRatio.convergent 2 = 3 / 2 := by
    rw [convergent_succ, floor_goldenRatio, inv_fract_goldenRatio, h1]
    norm_num
  have h3 : goldenRatio.convergent 3 = 5 / 3 := by
    rw [convergent_succ, floor_goldenRatio, inv_fract_goldenRatio, h2]
    norm_num
  rw [convergent_succ, floor_goldenRatio, inv_fract_goldenRatio, h3]
  norm_num

-- Non-vacuity witness for
-- `PaperLib.Real.one_div_maxPartialQuotientPrefix_add_two_mul_sq_le_abs_sub`
-- and `PaperLib.Real.one_div_maxCfTerm_add_two_mul_sq_le_abs_sub` on `Real.goldenRatio`: using
-- $M = N = 4$ ($4 < 5 = q_4(\varphi)$), every integer $x \in \mathbb{Z}$ and $0 < y < 4$ satisfies
-- $1 / (3 y^2) \le |\varphi - x / y|$.
example {x : ℤ} {y : ℕ} (hy0 : 0 < y) (hy4 : y < 4) :
    1 / (3 * (y : ℝ) ^ 2) ≤ |goldenRatio - (x : ℝ) / y| := by
  have hden : (goldenRatio.convergent 4).den = 5 := by
    rw [goldenRatio_convergent_four]
    norm_num
  have hM : 4 < (goldenRatio.convergent 4).den := by rw [hden]; decide
  have hle := one_div_maxCfTerm_add_two_mul_sq_le_abs_sub hM (x := x) hy0 hy4
  rwa [goldenRatio_maxCfTerm_eq_one, Int.cast_one, show (1 : ℝ) + 2 = 3 by norm_num] at hle

end PaperLib.Real
