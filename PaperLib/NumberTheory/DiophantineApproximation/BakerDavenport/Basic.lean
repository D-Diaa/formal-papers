module

public import PaperLib.NumberTheory.Equidistribution.Basic
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Lagrange

/-!
# Baker–Davenport and Dujella–Pethö Inhomogeneous Linear-Form Reduction

This module develops the analytic and continued-fraction reduction theory of Baker–Davenport (1969)
and Dujella–Pethö (1998) for inhomogeneous three-variable Diophantine inequalities
`|m * τ - n + μ| < A * B ^ (-k)`:

- Sublinearity of `Real.distInt` under natural or integer scaling
  (`PaperLib.Real.distInt_nat_mul_le`, `PaperLib.Real.distInt_mul_nat_le`,
  `PaperLib.Real.distInt_int_mul_le`, `PaperLib.Real.distInt_mul_int_le`, re-exporting
  `Real.distInt_le_abs` from `PaperLib.NumberTheory.Equidistribution.Basic`).
- The Dujella–Pethö residual `PaperLib.Real.dujellaPethoEps M τ μ q = Real.distInt (μ * q) - M *
  Real.distInt (τ * q)`, its boundary, integer-periodicity, parity, antitonicity, and `1 / 2`
  upper-bound API, and the fundamental lower bound `PaperLib.Real.dujellaPethoEps M τ μ q ≤
  q * |m * τ - n + μ|` for `m.natAbs ≤ M` (`PaperLib.Real.dujellaPethoEps_le_mul_abs`,
  `PaperLib.Real.div_le_abs_of_dujellaPethoEps`).
- General-denominator Dujella–Pethö reduction for `1 ≤ q`, `0 < A`, `1 < B`, and
  `0 < PaperLib.Real.dujellaPethoEps M τ μ q` (`PaperLib.Real.dujellaPetho_rpow_lt_log_div`,
  `PaperLib.Real.dujellaPetho_lt_log_div`, `PaperLib.Real.dujellaPetho_nat_lt_log_div`,
  `PaperLib.Real.not_dujellaPetho_abs_lt_of_le`, `PaperLib.Real.not_dujellaPetho_pos_lt_of_nonneg`).
- Specialization to regular continued-fraction convergents `τ.convergent j` of irrational `τ`
  (`PaperLib.Irrational.exists_convergent_six_mul_lt`,
  `PaperLib.Irrational.abs_mul_den_convergent_sub_num_eq_distInt`,
  `PaperLib.Irrational.distInt_mul_den_convergent_lt_inv_succ`,
  `PaperLib.Irrational.distInt_mul_den_convergent_lt_inv`,
  `PaperLib.Irrational.mul_distInt_den_convergent_lt_inv_six`,
  `PaperLib.Irrational.dujellaPethoEps_pos_of_le_distInt`,
  `PaperLib.Irrational.dujellaPetho_lt_log_div_of_convergent`,
  `PaperLib.Irrational.not_dujellaPetho_of_convergent`,
  `PaperLib.Irrational.not_dujellaPetho_pos_of_convergent`).
- Quadratic continued-fraction witnesses at `τ = √2` (`PaperLib.Real.convergent_sqrt_two_three`,
  `PaperLib.Real.convergent_sqrt_two_four`,
  `PaperLib.Real.two_div_five_lt_dujellaPethoEps_sqrt_two`) and sharpness counterexamples for
  `0 ≤ m` / `m.natAbs ≤ M` (`PaperLib.Real.exists_neg_int_dujellaPetho_counterexample`) and
  `0 < PaperLib.Real.dujellaPethoEps`
  (`PaperLib.Real.exists_dujellaPethoEps_eq_zero_counterexample`,
  `PaperLib.Real.exists_dujellaPethoEps_neg_counterexample`).

## Main declarations

- `PaperLib.Real.distInt_nat_mul_le`, `PaperLib.Real.distInt_mul_nat_le`,
  `PaperLib.Real.distInt_int_mul_le`, `PaperLib.Real.distInt_mul_int_le`: natural and
  integer-scaling sublinearity of `Real.distInt`.
- `PaperLib.Real.dujellaPethoEps`, `PaperLib.Real.dujellaPethoEps_le_half`,
  `PaperLib.Real.dujellaPethoEps_le_mul_abs`: Dujella–Pethö residual and fundamental inhomogeneous
  lower bound.
- `PaperLib.Real.dujellaPetho_lt_log_div`, `PaperLib.Real.not_dujellaPetho_abs_lt_of_le`,
  `PaperLib.Real.not_dujellaPetho_pos_lt_of_nonneg`: general-denominator Dujella–Pethö reduction.
- `PaperLib.Irrational.mul_distInt_den_convergent_lt_inv_six`,
  `PaperLib.Irrational.dujellaPethoEps_pos_of_le_distInt`,
  `PaperLib.Irrational.not_dujellaPetho_of_convergent`,
  `PaperLib.Irrational.not_dujellaPetho_pos_of_convergent`: continued-fraction convergent
  reduction.
- `PaperLib.Real.convergent_sqrt_two_three`,
  `PaperLib.Real.exists_neg_int_dujellaPetho_counterexample`,
  `PaperLib.Real.exists_dujellaPethoEps_eq_zero_counterexample`,
  `PaperLib.Real.exists_dujellaPethoEps_neg_counterexample`: quadratic witnesses and sharpness.

## References

- A. Baker and H. Davenport, *The equations $3x^2 - 2 = y^2$ and $8x^2 - 7 = z^2$*,
  Quart. J. Math. Oxford Ser. (2) **20** (1969), 129–137, doi:10.1093/qmath/20.1.129.
- A. Dujella and A. Pethő, *A generalization of a theorem of Baker and Davenport*,
  Quart. J. Math. Oxford Ser. (2) **49** (1998), 291–309, doi:10.1093/qjmath/49.195.291.
- N. P. Smart, *The Algorithmic Resolution of Diophantine Equations*, Cambridge University Press,
  1998, doi:10.1017/cbo9781107359994.
- A. Baker, *Transcendental Number Theory*, Cambridge University Press, 1975,
  doi:10.1017/cbo9780511565977.
-/

public section

namespace PaperLib.Real

open _root_.Real

/-! ### Nearest-integer distance sublinearity -/

/-- Scaling sublinearity $\|m x\|_{\mathbb{Z}} \le m \|x\|_{\mathbb{Z}}$ of `Real.distInt` under
left multiplication by a natural number $m \in \mathbb{N}$. -/
theorem distInt_nat_mul_le (m : ℕ) (x : ℝ) : distInt ((m : ℝ) * x) ≤ (m : ℝ) * distInt x := by
  obtain ⟨k, hk⟩ := exists_int_distInt_eq x
  calc distInt ((m : ℝ) * x)
      ≤ |(m : ℝ) * x - ((m * k : ℤ) : ℝ)| := distInt_le_abs_sub_int _ _
    _ = |(m : ℝ) * (x - k)| := by push_cast; ring_nf
    _ = (m : ℝ) * distInt x := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m), ← hk]

/-- Scaling sublinearity $\|x m\|_{\mathbb{Z}} \le \|x\|_{\mathbb{Z}} m$ of `Real.distInt` under
right multiplication by a natural number $m \in \mathbb{N}$. -/
theorem distInt_mul_nat_le (x : ℝ) (m : ℕ) : distInt (x * m) ≤ distInt x * m := by
  rw [mul_comm x (m : ℝ), mul_comm (distInt x) (m : ℝ)]
  exact distInt_nat_mul_le m x

/-- Scaling sublinearity $\|m x\|_{\mathbb{Z}} \le |m| \, \|x\|_{\mathbb{Z}}$ of `Real.distInt`
under left multiplication by an integer $m \in \mathbb{Z}$. -/
theorem distInt_int_mul_le (m : ℤ) (x : ℝ) : distInt ((m : ℝ) * x) ≤ |(m : ℝ)| * distInt x := by
  obtain ⟨k, hk⟩ := exists_int_distInt_eq x
  calc distInt ((m : ℝ) * x)
      ≤ |(m : ℝ) * x - ((m * k : ℤ) : ℝ)| := distInt_le_abs_sub_int _ _
    _ = |(m : ℝ) * (x - k)| := by push_cast; ring_nf
    _ = |(m : ℝ)| * distInt x := by rw [abs_mul, ← hk]

/-- Scaling sublinearity $\|x m\|_{\mathbb{Z}} \le \|x\|_{\mathbb{Z}} \, |m|$ of `Real.distInt`
under right multiplication by an integer $m \in \mathbb{Z}$. -/
theorem distInt_mul_int_le (x : ℝ) (m : ℤ) : distInt (x * m) ≤ distInt x * |(m : ℝ)| := by
  rw [mul_comm x (m : ℝ), mul_comm (distInt x) |(m : ℝ)|]
  exact distInt_int_mul_le m x

/-! ### Dujella–Pethö inhomogeneous residual -/

/-- The Dujella–Pethö inhomogeneous residual
$\varepsilon_M(\tau, \mu; q) = \|\mu q\|_{\mathbb{Z}} - M \|\tau q\|_{\mathbb{Z}}$ associated to a
coefficient bound $M \in \mathbb{N}$, real slope $\tau \in \mathbb{R}$, inhomogeneous shift
$\mu \in \mathbb{R}$, and denominator $q \in \mathbb{N}$. -/
noncomputable def dujellaPethoEps (M : ℕ) (τ μ : ℝ) (q : ℕ) : ℝ :=
  distInt (μ * q) - (M : ℝ) * distInt (τ * q)

/-- Definitional equality for `PaperLib.Real.dujellaPethoEps`. -/
theorem dujellaPethoEps_def (M : ℕ) (τ μ : ℝ) (q : ℕ) :
    dujellaPethoEps M τ μ q = distInt (μ * q) - (M : ℝ) * distInt (τ * q) := by rfl

/-- At coefficient bound $M = 0$, the Dujella–Pethö residual equals $\|\mu q\|_{\mathbb{Z}}$. -/
@[simp, grind =] theorem dujellaPethoEps_zero_left (τ μ : ℝ) (q : ℕ) :
    dujellaPethoEps 0 τ μ q = distInt (μ * q) := by simp [dujellaPethoEps_def]

/-- At denominator $q = 0$, the Dujella–Pethö residual vanishes identically. -/
@[simp, grind =] theorem dujellaPethoEps_zero_right (M : ℕ) (τ μ : ℝ) :
    dujellaPethoEps M τ μ 0 = 0 := by simp [dujellaPethoEps_def]

/-- Integer-translation invariance of `PaperLib.Real.dujellaPethoEps` in the inhomogeneous shift
$\mu$. -/
@[simp, grind =] theorem dujellaPethoEps_add_intCast_right (M : ℕ) (τ μ : ℝ) (z : ℤ) (q : ℕ) :
    dujellaPethoEps M τ (μ + z) q = dujellaPethoEps M τ μ q := by
  rw [dujellaPethoEps_def, dujellaPethoEps_def,
    show (μ + (z : ℝ)) * q = μ * q + ((z * q : ℤ) : ℝ) by push_cast; ring, distInt_add_intCast]

/-- Integer-subtraction invariance of `PaperLib.Real.dujellaPethoEps` in the inhomogeneous shift
$\mu$. -/
@[simp, grind =] theorem dujellaPethoEps_sub_intCast_right (M : ℕ) (τ μ : ℝ) (z : ℤ) (q : ℕ) :
    dujellaPethoEps M τ (μ - z) q = dujellaPethoEps M τ μ q := by
  rw [dujellaPethoEps_def, dujellaPethoEps_def,
    show (μ - (z : ℝ)) * q = μ * q - ((z * q : ℤ) : ℝ) by push_cast; ring, distInt_sub_intCast]

/-- Integer-translation invariance of `PaperLib.Real.dujellaPethoEps` in the homogeneous slope
$\tau$. -/
@[simp, grind =] theorem dujellaPethoEps_add_intCast_left (M : ℕ) (τ : ℝ) (z : ℤ) (μ : ℝ) (q : ℕ) :
    dujellaPethoEps M (τ + z) μ q = dujellaPethoEps M τ μ q := by
  rw [dujellaPethoEps_def, dujellaPethoEps_def,
    show (τ + (z : ℝ)) * q = τ * q + ((z * q : ℤ) : ℝ) by push_cast; ring, distInt_add_intCast]

/-- Integer-subtraction invariance of `PaperLib.Real.dujellaPethoEps` in the homogeneous slope
$\tau$. -/
@[simp, grind =] theorem dujellaPethoEps_sub_intCast_left (M : ℕ) (τ : ℝ) (z : ℤ) (μ : ℝ) (q : ℕ) :
    dujellaPethoEps M (τ - z) μ q = dujellaPethoEps M τ μ q := by
  rw [dujellaPethoEps_def, dujellaPethoEps_def,
    show (τ - (z : ℝ)) * q = τ * q - ((z * q : ℤ) : ℝ) by push_cast; ring, distInt_sub_intCast]

/-- Sign-reversal invariance of `PaperLib.Real.dujellaPethoEps` in the homogeneous slope $\tau$. -/
@[simp, grind =] theorem dujellaPethoEps_neg_left (M : ℕ) (τ μ : ℝ) (q : ℕ) :
    dujellaPethoEps M (-τ) μ q = dujellaPethoEps M τ μ q := by
  rw [dujellaPethoEps_def, dujellaPethoEps_def, neg_mul, distInt_neg]

/-- Sign-reversal invariance of `PaperLib.Real.dujellaPethoEps` in the inhomogeneous shift $\mu$. -/
@[simp, grind =] theorem dujellaPethoEps_neg_right (M : ℕ) (τ μ : ℝ) (q : ℕ) :
    dujellaPethoEps M τ (-μ) q = dujellaPethoEps M τ μ q := by
  rw [dujellaPethoEps_def, dujellaPethoEps_def, neg_mul, distInt_neg]

/-- Antitonicity of `PaperLib.Real.dujellaPethoEps` with respect to the coefficient bound $M$. -/
theorem dujellaPethoEps_anti_left {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (τ μ : ℝ) (q : ℕ) :
    dujellaPethoEps M₂ τ μ q ≤ dujellaPethoEps M₁ τ μ q := by
  rw [dujellaPethoEps_def, dujellaPethoEps_def]
  have hMR : (M₁ : ℝ) ≤ M₂ := Nat.cast_le.mpr hM
  linarith [mul_le_mul_of_nonneg_right hMR (distInt_nonneg (τ * q))]

/-- The Dujella–Pethö residual never exceeds $1 / 2$. -/
theorem dujellaPethoEps_le_half (M : ℕ) (τ μ : ℝ) (q : ℕ) :
    dujellaPethoEps M τ μ q ≤ 1 / 2 := by
  rw [dujellaPethoEps_def]
  linarith [distInt_le_half (μ * q),
    mul_nonneg (Nat.cast_nonneg M) (distInt_nonneg (τ * q))]

/-- **Fundamental inhomogeneous residual lower bound.** For all $M, q \in \mathbb{N}$, real
$\tau, \mu \in \mathbb{R}$, and integers $m, n \in \mathbb{Z}$ with $|m| \le M$, the Dujella–Pethö
residual satisfies $\varepsilon_M(\tau, \mu; q) \le q \, |m \tau - n + \mu|$. -/
theorem dujellaPethoEps_le_mul_abs {M q : ℕ} {τ μ : ℝ} {m n : ℤ} (hm : m.natAbs ≤ M) :
    dujellaPethoEps M τ μ q ≤ (q : ℝ) * |(m : ℝ) * τ - n + μ| := by
  let Λ : ℝ := (m : ℝ) * τ - n + μ
  have hdecomp : μ * (q : ℝ) =
      (Λ * q + (-(m : ℝ)) * (τ * q)) + ((n * q : ℤ) : ℝ) := by
    simp only [Λ]; push_cast; ring
  have hdist_mu : distInt (μ * q) ≤ (q : ℝ) * |Λ| + |(m : ℝ)| * distInt (τ * q) := by
    calc distInt (μ * q)
        = distInt (Λ * q + (-(m : ℝ)) * (τ * q)) := by
          rw [hdecomp, distInt_add_intCast]
      _ ≤ distInt (Λ * q) + distInt ((-(m : ℝ)) * (τ * q)) := distInt_add_le _ _
      _ ≤ |Λ * q| + distInt (-((m : ℝ) * (τ * q))) := by
          rw [neg_mul]
          exact add_le_add_left (distInt_le_abs (Λ * q)) _
      _ = (q : ℝ) * |Λ| + distInt ((m : ℝ) * (τ * q)) := by
          rw [abs_mul, mul_comm |Λ|, abs_of_nonneg (Nat.cast_nonneg q), distInt_neg]
      _ ≤ (q : ℝ) * |Λ| + |(m : ℝ)| * distInt (τ * q) :=
          add_le_add_right (distInt_int_mul_le m (τ * q)) _
  have hm_abs : |(m : ℝ)| ≤ M := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hm
  have hm_term : |(m : ℝ)| * distInt (τ * q) ≤ (M : ℝ) * distInt (τ * q) :=
    mul_le_mul_of_nonneg_right hm_abs (distInt_nonneg (τ * q))
  rw [dujellaPethoEps_def]
  linarith

/-- Divided form of `PaperLib.Real.dujellaPethoEps_le_mul_abs`: when $1 \le q$ and $|m| \le M$, one
has $\varepsilon_M(\tau, \mu; q) / q \le |m \tau - n + \mu|$. -/
theorem div_le_abs_of_dujellaPethoEps {M q : ℕ} (hq : 1 ≤ q) {τ μ : ℝ} {m n : ℤ}
    (hm : m.natAbs ≤ M) :
    dujellaPethoEps M τ μ q / q ≤ |(m : ℝ) * τ - n + μ| := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  exact (div_le_iff₀ hq_pos).mpr (by rw [mul_comm]; exact dujellaPethoEps_le_mul_abs hm)

/-! ### General-denominator Dujella–Pethö inhomogeneous reduction -/

/-- **General-denominator Dujella–Pethö reduction (real exponent).** If $1 \le q$, $0 < A$,
$1 < B$, $\varepsilon = \varepsilon_M(\tau, \mu; q) > 0$, $|m| \le M$, and
$|m \tau - n + \mu| < A B^{-\kappa}$ for $\kappa \in \mathbb{R}$, then
$\kappa < \log(A q / \varepsilon) / \log B$. -/
theorem dujellaPetho_rpow_lt_log_div {M q : ℕ} (hq : 1 ≤ q) {τ μ A B κ : ℝ}
    (hA : 0 < A) (hB : 1 < B) (hε : 0 < dujellaPethoEps M τ μ q)
    {m n : ℤ} (hm : m.natAbs ≤ M)
    (hineq : |(m : ℝ) * τ - n + μ| < A * B ^ (-κ)) :
    κ < _root_.Real.log (A * q / dujellaPethoEps M τ μ q) / _root_.Real.log B := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hAq_pos : 0 < A * q := mul_pos hA hq_pos
  have hB_pos : 0 < B := zero_lt_one.trans hB
  have hε_lt : dujellaPethoEps M τ μ q < (A * q) * B ^ (-κ) := by
    calc dujellaPethoEps M τ μ q
        ≤ (q : ℝ) * |(m : ℝ) * τ - n + μ| := dujellaPethoEps_le_mul_abs hm
      _ < (q : ℝ) * (A * B ^ (-κ)) := mul_lt_mul_of_pos_left hineq hq_pos
      _ = (A * q) * B ^ (-κ) := by ring
  have hlog : _root_.Real.log (dujellaPethoEps M τ μ q) <
      _root_.Real.log (A * q) - κ * _root_.Real.log B := by
    calc _root_.Real.log (dujellaPethoEps M τ μ q)
        < _root_.Real.log ((A * q) * B ^ (-κ)) := _root_.Real.log_lt_log hε hε_lt
      _ = _root_.Real.log (A * q) + _root_.Real.log (B ^ (-κ)) :=
          _root_.Real.log_mul hAq_pos.ne' (_root_.Real.rpow_pos_of_pos hB_pos (-κ)).ne'
      _ = _root_.Real.log (A * q) - κ * _root_.Real.log B := by
          rw [_root_.Real.log_rpow hB_pos]; ring
  have hmul : κ * _root_.Real.log B <
      _root_.Real.log (A * q / dujellaPethoEps M τ μ q) := by
    rw [_root_.Real.log_div hAq_pos.ne' hε.ne']
    linarith
  exact (lt_div_iff₀ (_root_.Real.log_pos hB)).mpr hmul

/-- **General-denominator Dujella–Pethö reduction (integer exponent).** If $1 \le q$, $0 < A$,
$1 < B$, $\varepsilon = \varepsilon_M(\tau, \mu; q) > 0$, $|m| \le M$, and
$|m \tau - n + \mu| < A B^{-k}$ for $m, n, k \in \mathbb{Z}$, then
$k < \log(A q / \varepsilon) / \log B$. -/
theorem dujellaPetho_lt_log_div {M q : ℕ} (hq : 1 ≤ q) {τ μ A B : ℝ}
    (hA : 0 < A) (hB : 1 < B) (hε : 0 < dujellaPethoEps M τ μ q)
    {m n k : ℤ} (hm : m.natAbs ≤ M)
    (hineq : |(m : ℝ) * τ - n + μ| < A * B ^ (-k)) :
    (k : ℝ) < _root_.Real.log (A * q / dujellaPethoEps M τ μ q) / _root_.Real.log B := by
  refine dujellaPetho_rpow_lt_log_div (n := n) hq hA hB hε hm ?_
  rwa [← Int.cast_neg, _root_.Real.rpow_intCast]

/-- Natural-exponent specialization of `PaperLib.Real.dujellaPetho_lt_log_div`: if $1 \le q$,
$0 < A$, $1 < B$, $\varepsilon = \varepsilon_M(\tau, \mu; q) > 0$, $|m| \le M$, and
$|m \tau - n + \mu| < A / B^k$ for $k \in \mathbb{N}$, then
$k < \log(A q / \varepsilon) / \log B$. -/
theorem dujellaPetho_nat_lt_log_div {M q k : ℕ} (hq : 1 ≤ q) {τ μ A B : ℝ}
    (hA : 0 < A) (hB : 1 < B) (hε : 0 < dujellaPethoEps M τ μ q)
    {m n : ℤ} (hm : m.natAbs ≤ M)
    (hineq : |(m : ℝ) * τ - n + μ| < A / B ^ k) :
    (k : ℝ) < _root_.Real.log (A * q / dujellaPethoEps M τ μ q) / _root_.Real.log B := by
  have hineq' : |(m : ℝ) * τ - n + μ| < A * B ^ (-(k : ℤ)) := by
    rwa [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
  exact_mod_cast dujellaPetho_lt_log_div hq hA hB hε hm hineq'

/-- **Contrapositive two-sided Dujella–Pethö reduction.** If $1 \le q$, $0 < A$, $1 < B$,
$\varepsilon = \varepsilon_M(\tau, \mu; q) > 0$, $|m| \le M$, and
$\log(A q / \varepsilon) / \log B \le k$, then $|m \tau - n + \mu| < A B^{-k}$ cannot hold. -/
theorem not_dujellaPetho_abs_lt_of_le {M q : ℕ} (hq : 1 ≤ q) {τ μ A B : ℝ}
    (hA : 0 < A) (hB : 1 < B) (hε : 0 < dujellaPethoEps M τ μ q)
    {m n k : ℤ} (hm : m.natAbs ≤ M)
    (hk : _root_.Real.log (A * q / dujellaPethoEps M τ μ q) / _root_.Real.log B ≤ (k : ℝ)) :
    ¬(|(m : ℝ) * τ - n + μ| < A * B ^ (-k)) :=
  fun hineq ↦ (dujellaPetho_lt_log_div hq hA hB hε hm hineq).not_ge hk

/-- **Nonnegative one-sided Dujella–Pethö reduction.** If $1 \le q$, $0 < A$, $1 < B$,
$\varepsilon = \varepsilon_M(\tau, \mu; q) > 0$, $0 \le m \le M$, and
$\log(A q / \varepsilon) / \log B \le k$, then $0 < m \tau - n + \mu < A B^{-k}$ has no solution.
-/
theorem not_dujellaPetho_pos_lt_of_nonneg {M q : ℕ} (hq : 1 ≤ q) {τ μ A B : ℝ}
    (hA : 0 < A) (hB : 1 < B) (hε : 0 < dujellaPethoEps M τ μ q)
    {m n k : ℤ} (hm0 : 0 ≤ m) (hmM : m ≤ M)
    (hk : _root_.Real.log (A * q / dujellaPethoEps M τ μ q) / _root_.Real.log B ≤ (k : ℝ)) :
    ¬(0 < (m : ℝ) * τ - n + μ ∧ (m : ℝ) * τ - n + μ < A * B ^ (-k)) := by
  rintro ⟨hpos, hlt⟩
  have hm : m.natAbs ≤ M :=
    Int.ofNat_le.mp (by rw [Int.ofNat_natAbs_of_nonneg hm0]; exact hmM)
  refine not_dujellaPetho_abs_lt_of_le (n := n) hq hA hB hε hm hk ?_
  rwa [abs_of_pos hpos]

end PaperLib.Real

namespace PaperLib.Irrational

open _root_.Irrational

/-! ### Continued-fraction convergent specialization -/

/-- For every irrational real number $\tau$ and every $M \in \mathbb{N}$, some continued-fraction
convergent denominator of $\tau$ strictly exceeds $6 M$. -/
theorem exists_convergent_six_mul_lt {τ : ℝ} (hτ : Irrational τ) (M : ℕ) :
    ∃ j : ℕ, 6 * M < (τ.convergent j).den :=
  ((_root_.Real.tendsto_den_convergent hτ).eventually_gt_atTop (6 * M)).exists

/-- For an irrational real number $\tau$ and every convergent index $j \ge 1$, the homogeneous
convergent error $|\tau q_j(\tau) - p_j(\tau)|$ equals `Real.distInt (τ * (τ.convergent j).den)`.
-/
theorem abs_mul_den_convergent_sub_num_eq_distInt {τ : ℝ} (hτ : Irrational τ) {j : ℕ}
    (hj : 1 ≤ j) :
    |τ * (τ.convergent j).den - (τ.convergent j).num| =
      _root_.Real.distInt (τ * (τ.convergent j).den) := by
  have hbest := hτ.isBestApproxSecondKind_convergent_of_one_le hj
  simpa only [mul_comm τ] using hbest.abs_mul_sub_eq_distInt

/-- For an irrational real number $\tau$ and every $j \in \mathbb{N}$, the nearest-integer distance
$\|\tau q_j(\tau)\|_{\mathbb{Z}}$ is strictly less than $1 / q_{j+1}(\tau)$. -/
theorem distInt_mul_den_convergent_lt_inv_succ {τ : ℝ} (hτ : Irrational τ) (j : ℕ) :
    _root_.Real.distInt (τ * (τ.convergent j).den) < 1 / (τ.convergent (j + 1)).den := by
  have hid := _root_.Real.den_convergent_mul_abs_err_add_eq_one (hτ.not_of_terminatedAt j)
  have hqj_pos : (0 : ℝ) < (τ.convergent j).den := Nat.cast_pos.mpr (τ.convergent j).pos
  have hqj1_pos : (0 : ℝ) < (τ.convergent (j + 1)).den :=
    Nat.cast_pos.mpr (τ.convergent (j + 1)).pos
  have herr_ne : ((τ.convergent (j + 1)).den : ℝ) * τ - (τ.convergent (j + 1)).num ≠ 0 := by
    intro h0
    refine hτ.ne_rat (τ.convergent (j + 1)) ?_
    rw [Rat.cast_def, eq_div_iff hqj1_pos.ne']
    linarith
  have hprod_lt : ((τ.convergent (j + 1)).den : ℝ) *
      |((τ.convergent j).den : ℝ) * τ - (τ.convergent j).num| < 1 := by
    have hterm_pos : 0 < ((τ.convergent j).den : ℝ) *
        |((τ.convergent (j + 1)).den : ℝ) * τ - (τ.convergent (j + 1)).num| :=
      mul_pos hqj_pos (abs_pos.mpr herr_ne)
    linarith
  calc _root_.Real.distInt (τ * (τ.convergent j).den)
      ≤ |τ * (τ.convergent j).den - (τ.convergent j).num| :=
        _root_.Real.distInt_le_abs_sub_int _ _
    _ = |((τ.convergent j).den : ℝ) * τ - (τ.convergent j).num| := by
        rw [mul_comm τ]
    _ < 1 / (τ.convergent (j + 1)).den :=
        (lt_div_iff₀ hqj1_pos).mpr (by rwa [mul_comm])

/-- For an irrational real number $\tau$ and every $j \in \mathbb{N}$, the nearest-integer distance
$\|\tau q_j(\tau)\|_{\mathbb{Z}}$ is strictly less than $1 / q_j(\tau)$. -/
theorem distInt_mul_den_convergent_lt_inv {τ : ℝ} (hτ : Irrational τ) (j : ℕ) :
    _root_.Real.distInt (τ * (τ.convergent j).den) < 1 / (τ.convergent j).den := by
  have hqj_pos : (0 : ℝ) < (τ.convergent j).den := Nat.cast_pos.mpr (τ.convergent j).pos
  have hmono : ((τ.convergent j).den : ℝ) ≤ (τ.convergent (j + 1)).den :=
    Nat.cast_le.mpr (_root_.Real.monotone_den_convergent τ j.le_succ)
  exact (distInt_mul_den_convergent_lt_inv_succ hτ j).trans_le
    (one_div_le_one_div_of_le hqj_pos hmono)

/-- For an irrational real number $\tau$ and any convergent index $j \in \mathbb{N}$ satisfying
$6 M < q_j(\tau)$, the scaled homogeneous error satisfies
$M \|\tau q_j(\tau)\|_{\mathbb{Z}} < 1 / 6$. -/
theorem mul_distInt_den_convergent_lt_inv_six {τ : ℝ} (hτ : Irrational τ) {M j : ℕ}
    (hq : 6 * M < (τ.convergent j).den) :
    (M : ℝ) * _root_.Real.distInt (τ * (τ.convergent j).den) < 1 / 6 := by
  have hq_pos : (0 : ℝ) < (τ.convergent j).den :=
    Nat.cast_pos.mpr ((Nat.zero_le (6 * M)).trans_lt hq)
  have hqR : 6 * (M : ℝ) < (τ.convergent j).den := by exact_mod_cast hq
  calc (M : ℝ) * _root_.Real.distInt (τ * (τ.convergent j).den)
      ≤ (M : ℝ) * (1 / (τ.convergent j).den) :=
        mul_le_mul_of_nonneg_left (distInt_mul_den_convergent_lt_inv hτ j).le (Nat.cast_nonneg M)
    _ = (M : ℝ) / (τ.convergent j).den := mul_one_div _ _
    _ < 1 / 6 := by
        rw [div_lt_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 6)]
        linarith

/-- If $\tau$ is irrational, $6 M < q_j(\tau)$, and $1 / 6 \le \|\mu q_j(\tau)\|_{\mathbb{Z}}$,
then the Dujella–Pethö residual $\varepsilon_M(\tau, \mu; q_j(\tau))$ is strictly positive. -/
theorem dujellaPethoEps_pos_of_le_distInt {τ : ℝ} (hτ : Irrational τ) {M j : ℕ}
    (hq : 6 * M < (τ.convergent j).den) {μ : ℝ}
    (hμ : 1 / 6 ≤ _root_.Real.distInt (μ * (τ.convergent j).den)) :
    0 < PaperLib.Real.dujellaPethoEps M τ μ (τ.convergent j).den := by
  rw [PaperLib.Real.dujellaPethoEps_def]
  linarith [mul_distInt_den_convergent_lt_inv_six hτ hq]

/-- **Dujella–Pethö convergent exponent bound.** For irrational $\tau$, convergent index $j$ with
$6 M < q_j(\tau)$, real $\mu, A, B$ with $0 < A$, $1 < B$, and
$\varepsilon = \varepsilon_M(\tau, \mu; q_j(\tau)) > 0$, any integer triple $(m, n, k)$ with
$|m| \le M$ and $|m \tau - n + \mu| < A B^{-k}$ satisfies
$k < \log(A q_j(\tau) / \varepsilon) / \log B$. -/
theorem dujellaPetho_lt_log_div_of_convergent {τ : ℝ} (hτ : Irrational τ) {M j : ℕ}
    (hq : 6 * M < (τ.convergent j).den) {μ A B : ℝ}
    (hA : 0 < A) (hB : 1 < B)
    (hε : 0 < PaperLib.Real.dujellaPethoEps M τ μ (τ.convergent j).den)
    {m n k : ℤ} (hm : m.natAbs ≤ M)
    (hineq : |(m : ℝ) * τ - n + μ| < A * B ^ (-k)) :
    (k : ℝ) < _root_.Real.log (A * (τ.convergent j).den /
      PaperLib.Real.dujellaPethoEps M τ μ (τ.convergent j).den) / _root_.Real.log B := by
  set q := (τ.convergent j).den
  set p := (τ.convergent j).num
  have hq1 : 1 ≤ q := (Nat.zero_le (6 * M)).trans_lt hq
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hAq_pos : 0 < A * q := mul_pos hA hq_pos
  have hB_pos : 0 < B := zero_lt_one.trans hB
  have hε_le : PaperLib.Real.dujellaPethoEps M τ μ q ≤ (q : ℝ) * |(m : ℝ) * τ - n + μ| := by
    by_cases hM : M = 0
    · subst hM
      have hm0 : m = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hm)
      subst hm0
      rw [PaperLib.Real.dujellaPethoEps_zero_left,
        show μ * (q : ℝ) = ((0 : ℤ) * τ - n + μ) * q + ((n * q : ℤ) : ℝ) by push_cast; ring,
        _root_.Real.distInt_add_intCast]
      calc _root_.Real.distInt (((0 : ℤ) * τ - n + μ) * q)
          ≤ |((0 : ℤ) * τ - n + μ) * q| := _root_.Real.distInt_le_abs _
        _ = (q : ℝ) * |((0 : ℤ) : ℝ) * τ - n + μ| := by
            rw [abs_mul, mul_comm _ |(q : ℝ)|, abs_of_nonneg (Nat.cast_nonneg q)]
    · have hj : 1 ≤ j := by
        by_contra hj0
        have hjeq : j = 0 := Nat.eq_zero_of_not_pos hj0
        have hq_zero : q = 1 := by simp [q, hjeq, _root_.Real.convergent_zero]
        omega
      have herr_eq := abs_mul_den_convergent_sub_num_eq_distInt hτ hj
      have hdist_mu : _root_.Real.distInt (μ * q) ≤
          (q : ℝ) * |(m : ℝ) * τ - n + μ| + (M : ℝ) * _root_.Real.distInt (τ * q) := by
        calc _root_.Real.distInt (μ * q)
            ≤ |μ * q - ((n * q - m * p : ℤ) : ℝ)| := _root_.Real.distInt_le_abs_sub_int _ _
          _ = |(q : ℝ) * ((m : ℝ) * τ - n + μ) - (m : ℝ) * (τ * q - p)| := by
              push_cast; ring_nf
          _ ≤ |(q : ℝ) * ((m : ℝ) * τ - n + μ)| + |(m : ℝ) * (τ * q - p)| := abs_sub _ _
          _ = (q : ℝ) * |(m : ℝ) * τ - n + μ| + |(m : ℝ)| * _root_.Real.distInt (τ * q) := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q), abs_mul, herr_eq]
          _ ≤ (q : ℝ) * |(m : ℝ) * τ - n + μ| + (M : ℝ) * _root_.Real.distInt (τ * q) := by
              refine add_le_add_right
                (mul_le_mul_of_nonneg_right ?_ (_root_.Real.distInt_nonneg _)) _
              rw [← Int.cast_abs, Int.abs_eq_natAbs]
              exact_mod_cast hm
      rw [PaperLib.Real.dujellaPethoEps_def]
      linarith
  have hε_lt : PaperLib.Real.dujellaPethoEps M τ μ q < (A * q) * B ^ (-k) := by
    calc PaperLib.Real.dujellaPethoEps M τ μ q
        ≤ (q : ℝ) * |(m : ℝ) * τ - n + μ| := hε_le
      _ < (q : ℝ) * (A * B ^ (-k)) := mul_lt_mul_of_pos_left hineq hq_pos
      _ = (A * q) * B ^ (-k) := by ring
  have hlog : _root_.Real.log (PaperLib.Real.dujellaPethoEps M τ μ q) <
      _root_.Real.log (A * q) - (k : ℝ) * _root_.Real.log B := by
    calc _root_.Real.log (PaperLib.Real.dujellaPethoEps M τ μ q)
        < _root_.Real.log ((A * q) * B ^ (-k)) := _root_.Real.log_lt_log hε hε_lt
      _ = _root_.Real.log (A * q) + _root_.Real.log (B ^ (-k)) :=
          _root_.Real.log_mul hAq_pos.ne' (zpow_ne_zero (-k) hB_pos.ne')
      _ = _root_.Real.log (A * q) - (k : ℝ) * _root_.Real.log B := by
          rw [_root_.Real.log_zpow]; push_cast; ring
  have hmul : (k : ℝ) * _root_.Real.log B <
      _root_.Real.log (A * q / PaperLib.Real.dujellaPethoEps M τ μ q) := by
    rw [_root_.Real.log_div hAq_pos.ne' hε.ne']
    linarith
  exact (lt_div_iff₀ (_root_.Real.log_pos hB)).mpr hmul

/-- **Dujella–Pethö convergent reduction (two-sided form).** For irrational $\tau$,
$M \in \mathbb{N}$, convergent index $j \in \mathbb{N}$ with $6 M < q_j(\tau)$, and real
$\mu, A, B$ with $0 < A$, $1 < B$, and $\varepsilon = \varepsilon_M(\tau, \mu; q_j(\tau)) > 0$,
there is no integer triple $(m, n, k)$ with $|m| \le M$,
$\log(A q_j(\tau) / \varepsilon) / \log B \le k$, and $|m \tau - n + \mu| < A B^{-k}$. -/
theorem not_dujellaPetho_of_convergent {τ : ℝ} (hτ : Irrational τ) {M j : ℕ}
    (hq : 6 * M < (τ.convergent j).den) {μ A B : ℝ}
    (hA : 0 < A) (hB : 1 < B)
    (hε : 0 < PaperLib.Real.dujellaPethoEps M τ μ (τ.convergent j).den)
    {m n k : ℤ} (hm : m.natAbs ≤ M)
    (hk : _root_.Real.log (A * (τ.convergent j).den /
      PaperLib.Real.dujellaPethoEps M τ μ (τ.convergent j).den) / _root_.Real.log B ≤ (k : ℝ)) :
    ¬(|(m : ℝ) * τ - n + μ| < A * B ^ (-k)) :=
  fun hineq ↦ (dujellaPetho_lt_log_div_of_convergent hτ hq hA hB hε hm hineq).not_ge hk

/-- **Dujella–Pethö convergent reduction (nonnegative one-sided form).** For irrational $\tau$,
$M \in \mathbb{N}$, convergent index $j \in \mathbb{N}$ with $6 M < q_j(\tau)$, and real $\mu, A, B$
with $0 < A$, $1 < B$, and $\varepsilon = \varepsilon_M(\tau, \mu; q_j(\tau)) > 0$, there is no
integer triple $(m, n, k)$ with $0 \le m \le M$, $\log(A q_j(\tau) / \varepsilon) / \log B \le k$,
and $0 < m \tau - n + \mu < A B^{-k}$. -/
theorem not_dujellaPetho_pos_of_convergent {τ : ℝ} (hτ : Irrational τ) {M j : ℕ}
    (hq : 6 * M < (τ.convergent j).den) {μ A B : ℝ}
    (hA : 0 < A) (hB : 1 < B)
    (hε : 0 < PaperLib.Real.dujellaPethoEps M τ μ (τ.convergent j).den)
    {m n k : ℤ} (hm0 : 0 ≤ m) (hmM : m ≤ M)
    (hk : _root_.Real.log (A * (τ.convergent j).den /
      PaperLib.Real.dujellaPethoEps M τ μ (τ.convergent j).den) / _root_.Real.log B ≤ (k : ℝ)) :
    ¬(0 < (m : ℝ) * τ - n + μ ∧ (m : ℝ) * τ - n + μ < A * B ^ (-k)) := by
  rintro ⟨hpos, hlt⟩
  have hm : m.natAbs ≤ M :=
    Int.ofNat_le.mp (by rw [Int.ofNat_natAbs_of_nonneg hm0]; exact hmM)
  refine not_dujellaPetho_of_convergent hτ (n := n) hq hA hB hε hm hk ?_
  rwa [abs_of_pos hpos]

end PaperLib.Irrational

namespace PaperLib.Real

open _root_.Real

/-! ### Concrete quadratic witnesses and hypothesis-sharpness counterexamples -/

private lemma sqrt_two_lt_two : √2 < (2 : ℝ) := by
  calc √2 < √4 := _root_.Real.sqrt_lt_sqrt zero_le_two (by norm_num)
    _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, _root_.Real.sqrt_sq zero_le_two]

private lemma floor_sqrt_two : ⌊√2⌋ = 1 :=
  Int.floor_eq_iff.mpr ⟨by norm_num [one_lt_sqrt_two.le], by norm_num [sqrt_two_lt_two]⟩

private lemma inv_fract_sqrt_two : (Int.fract √2)⁻¹ = √2 + 1 := by
  rw [Int.fract, floor_sqrt_two, Int.cast_one]
  refine inv_eq_iff_eq_inv.mpr (eq_inv_of_mul_eq_one_left ?_)
  nlinarith [_root_.Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]

private lemma floor_sqrt_two_add_one : ⌊√2 + 1⌋ = 2 := by
  refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩ <;> push_cast <;>
    linarith [one_lt_sqrt_two, sqrt_two_lt_two]

private lemma inv_fract_sqrt_two_add_one : (Int.fract (√2 + 1))⁻¹ = √2 + 1 := by
  have hfr : Int.fract (√2 + 1) = Int.fract √2 := by
    rw [Int.fract, floor_sqrt_two_add_one, Int.fract, floor_sqrt_two]; push_cast; ring
  rw [hfr, inv_fract_sqrt_two]

private lemma convergent_sqrt_two_add_one_zero : (√2 + 1).convergent 0 = 2 := by
  rw [convergent_zero, floor_sqrt_two_add_one]; rfl

private lemma convergent_sqrt_two_add_one_succ (n : ℕ) :
    (√2 + 1).convergent (n + 1) = 2 + ((√2 + 1).convergent n)⁻¹ := by
  rw [convergent_succ, floor_sqrt_two_add_one, inv_fract_sqrt_two_add_one]; norm_num

/-- The $0$-th regular continued-fraction convergent of $\sqrt{2}$ is $1$. -/
theorem convergent_sqrt_two_zero : (√2).convergent 0 = 1 := by
  rw [convergent_zero, floor_sqrt_two]; rfl

/-- The $1$-st regular continued-fraction convergent of $\sqrt{2}$ is $3 / 2$. -/
theorem convergent_sqrt_two_one : (√2).convergent 1 = 3 / 2 := by
  rw [convergent_succ, floor_sqrt_two, inv_fract_sqrt_two, convergent_sqrt_two_add_one_zero]
  norm_num

/-- The $2$-nd regular continued-fraction convergent of $\sqrt{2}$ is $7 / 5$. -/
theorem convergent_sqrt_two_two : (√2).convergent 2 = 7 / 5 := by
  rw [convergent_succ, floor_sqrt_two, inv_fract_sqrt_two, convergent_sqrt_two_add_one_succ,
    convergent_sqrt_two_add_one_zero]; norm_num

/-- The $3$-rd regular continued-fraction convergent of $\sqrt{2}$ is $17 / 12$. -/
theorem convergent_sqrt_two_three : (√2).convergent 3 = 17 / 12 := by
  rw [convergent_succ, floor_sqrt_two, inv_fract_sqrt_two, convergent_sqrt_two_add_one_succ,
    convergent_sqrt_two_add_one_succ, convergent_sqrt_two_add_one_zero]; norm_num

/-- The reduced numerator of the $3$-rd convergent of $\sqrt{2}$ is $17$. -/
theorem num_convergent_sqrt_two_three : ((√2).convergent 3).num = 17 := by
  rw [convergent_sqrt_two_three]; norm_num

/-- The reduced denominator of the $3$-rd convergent of $\sqrt{2}$ is $12$. -/
theorem den_convergent_sqrt_two_three : ((√2).convergent 3).den = 12 := by
  rw [convergent_sqrt_two_three]; norm_num

/-- The $4$-th regular continued-fraction convergent of $\sqrt{2}$ is $41 / 29$. -/
theorem convergent_sqrt_two_four : (√2).convergent 4 = 41 / 29 := by
  rw [convergent_succ, floor_sqrt_two, inv_fract_sqrt_two, convergent_sqrt_two_add_one_succ,
    convergent_sqrt_two_add_one_succ, convergent_sqrt_two_add_one_succ,
    convergent_sqrt_two_add_one_zero]; norm_num

/-- The reduced denominator of the $4$-th convergent of $\sqrt{2}$ is $29$. -/
theorem den_convergent_sqrt_two_four : ((√2).convergent 4).den = 29 := by
  rw [convergent_sqrt_two_four]; norm_num

/-- Explicit lower bound $\varepsilon_1(\sqrt{2}, 1/24; 12) > 2 / 5$ at the $3$-rd convergent
denominator $q = 12$ of $\sqrt{2}$. -/
theorem two_div_five_lt_dujellaPethoEps_sqrt_two :
    (2 / 5 : ℝ) < dujellaPethoEps 1 (√2) (1 / 24) 12 := by
  have h12_lo : (169 / 10 : ℝ) < √2 * 12 := by
    have hsq : (169 / 10 : ℝ) ^ 2 < (√2 * 12) ^ 2 := by
      rw [mul_pow, _root_.Real.sq_sqrt zero_le_two]; norm_num
    nlinarith [_root_.Real.sqrt_nonneg 2]
  have h12_hi : √2 * 12 < (17 : ℝ) := by
    have hsq : (√2 * 12) ^ 2 < (17 : ℝ) ^ 2 := by
      rw [mul_pow, _root_.Real.sq_sqrt zero_le_two]; norm_num
    nlinarith [_root_.Real.sqrt_nonneg 2]
  have hdist12 : distInt (√2 * (12 : ℕ)) < 1 / 10 := by
    calc distInt (√2 * (12 : ℕ))
        ≤ |√2 * (12 : ℕ) - (17 : ℤ)| := distInt_le_abs_sub_int _ 17
      _ = 17 - √2 * 12 := by push_cast; rw [abs_of_nonpos (by linarith)]; ring
      _ < 1 / 10 := by linarith
  have hmu12 : distInt ((1 / 24 : ℝ) * (12 : ℕ)) = 1 / 2 := by
    rw [show (1 / 24 : ℝ) * (12 : ℕ) = 1 / 2 by push_cast; ring, distInt_half]
  rw [dujellaPethoEps_def, hmu12, Nat.cast_one, one_mul]
  linarith

/-- Positivity $\varepsilon_1(\sqrt{2}, 1/24; 12) > 0$ at the $3$-rd convergent denominator
$q = 12$ of $\sqrt{2}$. -/
theorem dujellaPethoEps_sqrt_two_pos :
    0 < dujellaPethoEps 1 (√2) (1 / 24) 12 :=
  (by norm_num : (0 : ℝ) < 2 / 5).trans two_div_five_lt_dujellaPethoEps_sqrt_two

private lemma neg_int_dujellaPetho_sqrt_two_witness :
    Irrational √2 ∧
      ((√2).convergent 3).den = 12 ∧
      6 * 1 < ((√2).convergent 3).den ∧
      0 < dujellaPethoEps 1 (√2) (1 / 24) 12 ∧
      (-17 : ℤ) ≤ (1 : ℤ) ∧
      _root_.Real.log (1 * (12 : ℕ) / dujellaPethoEps 1 (√2) (1 / 24) 12) /
        _root_.Real.log 2 ≤ (6 : ℝ) ∧
      0 < (-17 : ℝ) * √2 - (-24 : ℤ) + 1 / 24 ∧
      (-17 : ℝ) * √2 - (-24 : ℤ) + 1 / 24 < 1 * (2 : ℝ) ^ (-(6 : ℤ)) := by
  have hε25 := two_div_five_lt_dujellaPethoEps_sqrt_two
  have hε0 := dujellaPethoEps_sqrt_two_pos
  have hquot_pos : 0 < 1 * ((12 : ℕ) : ℝ) / dujellaPethoEps 1 (√2) (1 / 24) 12 :=
    div_pos (by norm_num) hε0
  have hquot_le : 1 * ((12 : ℕ) : ℝ) / dujellaPethoEps 1 (√2) (1 / 24) 12 ≤ (2 : ℝ) ^ 6 := by
    calc 1 * ((12 : ℕ) : ℝ) / dujellaPethoEps 1 (√2) (1 / 24) 12
        ≤ 12 / (2 / 5 : ℝ) := by
          rw [Nat.cast_ofNat, one_mul]
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hε25.le
      _ ≤ (2 : ℝ) ^ 6 := by norm_num
  have hlog_le : _root_.Real.log (1 * (12 : ℕ) / dujellaPethoEps 1 (√2) (1 / 24) 12) /
      _root_.Real.log 2 ≤ (6 : ℝ) := by
    rw [div_le_iff₀ (_root_.Real.log_pos one_lt_two)]
    calc _root_.Real.log (1 * (12 : ℕ) / dujellaPethoEps 1 (√2) (1 / 24) 12)
        ≤ _root_.Real.log ((2 : ℝ) ^ 6) := _root_.Real.log_le_log hquot_pos hquot_le
      _ = (6 : ℝ) * _root_.Real.log 2 := by rw [_root_.Real.log_pow]; norm_num
  have h17_hi : 17 * √2 < (577 / 24 : ℝ) := by
    have hsq : (17 * √2) ^ 2 < (577 / 24 : ℝ) ^ 2 := by
      rw [mul_pow, _root_.Real.sq_sqrt zero_le_two]; norm_num
    nlinarith [_root_.Real.sqrt_nonneg 2]
  have h17_lo : (4613 / 192 : ℝ) < 17 * √2 := by
    have hsq : (4613 / 192 : ℝ) ^ 2 < (17 * √2) ^ 2 := by
      rw [mul_pow, _root_.Real.sq_sqrt zero_le_two]; norm_num
    nlinarith [_root_.Real.sqrt_nonneg 2]
  refine ⟨irrational_sqrt_two, den_convergent_sqrt_two_three,
    by rw [den_convergent_sqrt_two_three]; decide, hε0, by decide, hlog_le, ?_, ?_⟩
  · push_cast; linarith
  · have hpow : (1 : ℝ) * (2 : ℝ) ^ (-(6 : ℤ)) = 1 / 64 := by norm_num
    rw [hpow]; push_cast; linarith

/-- **Sharpness of `0 ≤ m` / `m.natAbs ≤ M` in Dujella–Pethö reduction.** Even with $M \ge 1$,
irrational $\tau$, a continued-fraction convergent denominator $q = q_j(\tau) > 6 M$, positive
rational $\mu, A, B$ with $A > 0$ and $B > 1$, and $\varepsilon_M(\tau, \mu; q) > 0$, there exists
an integer triple $(m, n, k)$ with $m \le M$, $\log(A q / \varepsilon) / \log B \le k$, and
$0 < m \tau - n + \mu < A B^{-k}$. -/
theorem exists_neg_int_dujellaPetho_counterexample :
    ∃ (M j : ℕ) (τ : ℝ) (μ A B : ℚ) (m n k : ℤ),
      1 ≤ M ∧ Irrational τ ∧ 6 * M < (τ.convergent j).den ∧
      (0 : ℝ) < A ∧ (1 : ℝ) < B ∧
      0 < dujellaPethoEps M τ μ (τ.convergent j).den ∧
      m ≤ (M : ℤ) ∧
      _root_.Real.log ((A : ℝ) * (τ.convergent j).den /
        dujellaPethoEps M τ μ (τ.convergent j).den) / _root_.Real.log B ≤ (k : ℝ) ∧
      0 < (m : ℝ) * τ - n + μ ∧
      (m : ℝ) * τ - n + μ < (A : ℝ) * (B : ℝ) ^ (-k) := by
  obtain ⟨hirr, hden, hq6, hε0, hm, hlog, hpos, hlt⟩ := neg_int_dujellaPetho_sqrt_two_witness
  refine ⟨1, 3, √2, 1 / 24, 1, 2, -17, -24, 6, le_rfl, hirr, hq6, by norm_num, by norm_num, ?_,
    hm, ?_, ?_, ?_⟩
  · rw [hden]; simpa using hε0
  · rw [hden]; simpa using hlog
  · simpa using hpos
  · simpa using hlt

/-- **Sharpness of `0 < PaperLib.Real.dujellaPethoEps` at `ε = 0`.** At $M = 1$, $\tau = \sqrt{2}$,
$j = 3$ ($q = q_3(\sqrt{2}) = 12 > 6 \cdot 1$), $\mu = 2 - \sqrt{2}$, $A = 1$, and $B = 2$, the
residual $\varepsilon_1(\sqrt{2}, 2 - \sqrt{2}; 12)$ vanishes ($\varepsilon \le 0$), and
$(m, n) = (1, 2)$ with $1 \le m \le M$ and $|m| \le M$ satisfies $|m \tau - n + \mu| < A B^{-k}$
for every $k \in \mathbb{Z}$. -/
theorem exists_dujellaPethoEps_eq_zero_counterexample :
    ∃ (M j : ℕ) (τ μ A B : ℝ) (m n : ℤ),
      1 ≤ M ∧ Irrational τ ∧ 6 * M < (τ.convergent j).den ∧
      0 < A ∧ 1 < B ∧
      dujellaPethoEps M τ μ (τ.convergent j).den = 0 ∧
      1 ≤ m ∧ m ≤ M ∧ m.natAbs ≤ M ∧
      ∀ k : ℤ, |(m : ℝ) * τ - n + μ| < A * B ^ (-k) := by
  refine ⟨1, 3, √2, 2 - √2, 1, 2, 1, 2, le_rfl, irrational_sqrt_two,
    by rw [den_convergent_sqrt_two_three]; decide, zero_lt_one, one_lt_two, ?_,
    le_rfl, le_rfl, le_rfl, fun k ↦ ?_⟩
  · rw [den_convergent_sqrt_two_three, dujellaPethoEps_def, Nat.cast_one, one_mul,
      show (2 - √2) * (12 : ℕ) = -(√2 * (12 : ℕ)) + ((24 : ℤ) : ℝ) by push_cast; ring,
      distInt_add_intCast, distInt_neg, sub_self]
  · have hzero : |(1 : ℝ) * √2 - (2 : ℤ) + (2 - √2)| = 0 := by
      push_cast
      rw [show (1 : ℝ) * √2 - 2 + (2 - √2) = 0 by ring, abs_zero]
    rw [Int.cast_one, hzero, one_mul]
    exact zpow_pos zero_lt_two (-k)

/-- **Sharpness of `0 < PaperLib.Real.dujellaPethoEps` at `ε < 0` with strictly positive linear
forms.** For every threshold $K \in \mathbb{Z}$, there exist $M, j \in \mathbb{N}$, real
$\tau, \mu, A, B$, and $m, n, k \in \mathbb{Z}$ with $1 \le M$, $\tau$ irrational,
$6 M < q_j(\tau)$, $0 < A$, $1 < B$, $\varepsilon_M(\tau, \mu; q_j(\tau)) < 0$ (hence
$\varepsilon \le 0$), $1 \le m \le M$, $|m| \le M$, $K \le k$, and
$0 < m \tau - n + \mu < A B^{-k}$. -/
theorem exists_dujellaPethoEps_neg_counterexample (K : ℤ) :
    ∃ (M j : ℕ) (τ μ A B : ℝ) (m n k : ℤ),
      1 ≤ M ∧ Irrational τ ∧ 6 * M < (τ.convergent j).den ∧
      0 < A ∧ 1 < B ∧
      dujellaPethoEps M τ μ (τ.convergent j).den < 0 ∧
      1 ≤ m ∧ m ≤ M ∧ m.natAbs ≤ M ∧ K ≤ k ∧
      0 < (m : ℝ) * τ - n + μ ∧ (m : ℝ) * τ - n + μ < A * B ^ (-k) := by
  let k : ℤ := max K 12
  let δ : ℝ := (2 : ℝ) ^ (-(k + 1))
  let μ : ℝ := 2 - √2 + δ
  have hk12 : (12 : ℤ) ≤ k := le_max_right K 12
  have hδ_pos : 0 < δ := zpow_pos zero_lt_two (-(k + 1))
  have hδ_le : δ ≤ (2 : ℝ) ^ (-(13 : ℤ)) :=
    zpow_le_zpow_right₀ one_le_two (by omega : -(k + 1) ≤ -13)
  have h29_lo : (41 + 1 / 83 : ℝ) < √2 * 29 := by
    have hsq : (41 + 1 / 83 : ℝ) ^ 2 < (√2 * 29) ^ 2 := by
      rw [mul_pow, _root_.Real.sq_sqrt zero_le_two]; norm_num
    nlinarith [_root_.Real.sqrt_nonneg 2]
  have hdist_tau : distInt (√2 * ((√2).convergent 4).den) = √2 * 29 - 41 := by
    have heq := PaperLib.Irrational.abs_mul_den_convergent_sub_num_eq_distInt
      irrational_sqrt_two (j := 4) (by decide)
    have hnum4 : ((√2).convergent 4).num = 41 := by rw [convergent_sqrt_two_four]; norm_num
    rw [← heq, den_convergent_sqrt_two_four, hnum4]
    push_cast
    exact abs_of_pos (by linarith)
  have hdist_mu : distInt (μ * ((√2).convergent 4).den) ≤ (√2 * 29 - 41) - 29 * δ := by
    rw [den_convergent_sqrt_two_four]
    calc distInt (μ * (29 : ℕ))
        ≤ |μ * (29 : ℕ) - (17 : ℤ)| := distInt_le_abs_sub_int _ 17
      _ = |-((√2 * 29 - 41) - 29 * δ)| := by simp only [μ]; push_cast; ring_nf
      _ = |(√2 * 29 - 41) - 29 * δ| := abs_neg _
      _ = (√2 * 29 - 41) - 29 * δ := by
          have h29δ : 29 * δ < 1 / 83 := by
            calc 29 * δ ≤ 29 * (2 : ℝ) ^ (-(13 : ℤ)) :=
                  mul_le_mul_of_nonneg_left hδ_le (by norm_num)
              _ < 1 / 83 := by norm_num
          exact abs_of_pos (by linarith)
  refine ⟨1, 4, √2, μ, 1, 2, 1, 2, k, le_rfl, irrational_sqrt_two,
    by rw [den_convergent_sqrt_two_four]; decide, zero_lt_one, one_lt_two, ?_,
    le_rfl, le_rfl, le_rfl, le_max_left K 12, ?_, ?_⟩
  · rw [dujellaPethoEps_def, Nat.cast_one, one_mul, hdist_tau]
    linarith
  · simp only [μ]; push_cast; linarith
  · have hlin : (1 : ℤ) * √2 - (2 : ℤ) + μ = δ := by simp only [μ]; push_cast; ring
    rw [hlin, one_mul]
    exact zpow_lt_zpow_right₀ one_lt_two (by omega : -(k + 1) < -k)

end PaperLib.Real
