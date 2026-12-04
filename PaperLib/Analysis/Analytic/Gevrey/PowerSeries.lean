/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Asymptotics.GevreyBorel.Series
public import PaperLib.Analysis.Analytic.WeightedPowerSeries.Weierstrass
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Gevrey Formal Power Series and Shrinking-Radius Criteria

This module develops logarithmic growth equivalences for `Asymptotics.IsGevreySeries`, univariate
and multivariate Gevrey formal power series over $\mathbb{C}$
(`PaperLib.PowerSeries.IsGevreyPowerSeries` and `PaperLib.MvPowerSeries.IsGevreyMvPowerSeries`),
homogeneous slice supremum characterizations, algebraic and differential closure, coordinate
permutation invariance, even-support invariance, shrinking-radius KAM criteria for weighted
$\ell^1$ and polydisk $\ell^1$ approximations, and nontrivial sharpness and super-Gevrey witnesses.

Under the function-derivative indexing convention, a formal power series
$\sum_{n \ge 0} c_n z^n$ whose coefficient sequence satisfies
`Asymptotics.IsGevreySeries α c` ($\|c_n\| \le C A^n (n!)^\alpha$) has formal derivatives at the
origin satisfying $\|f^{(n)}(0)\| = n!\,\|c_n\| \le C A^n (n!)^{1 + \alpha}$, corresponding to
Gevrey class $G^{1 + \alpha}$ (`PaperLib.Asymptotics.isGevreySeries_Add_one_factorial_smul_iff`,
`PaperLib.PowerSeries.isGevreySeries_constantCoeff_iterate_derivative_iff`).

## Main definitions

- `PaperLib.PowerSeries.IsGevreyPowerSeries`: Gevrey-$\alpha$ predicate for univariate formal power
  series over $\mathbb{C}$.
- `PaperLib.MvPowerSeries.IsGevreyMvPowerSeries`: Gevrey-$\alpha$ predicate for multivariate formal
  power series over $\mathbb{C}$ in `Fin d` variables.
- `PaperLib.MvPowerSeries.homogSupNorm`: degree-$n$ homogeneous slice supremum norm
  $\sup_{|m| = n} \|f_m\|$ of a multivariate formal power series.

## Main results

- **Logarithmic growth equivalences (`PaperLib.Asymptotics`)**:
  `PaperLib.Asymptotics.factorial_rpow_le_exp_mul_log`,
  `PaperLib.Asymptotics.exp_mul_log_le_exp_pow_mul_factorial_rpow`,
  `PaperLib.Asymptotics.isGevreySeries_iff_exp_mul_log`,
  `PaperLib.Asymptotics.isGevreySeries_iff_pow_exp_mul_log`,
  `PaperLib.Asymptotics.isGevreySeries_Add_one_factorial_smul_iff`.
- **Shrinking-radius sequence criterion (`PaperLib.Asymptotics`)**:
  `PaperLib.Asymptotics.mul_three_halves_pow_le_of_floor_rec`,
  `PaperLib.Asymptotics.three_halves_pow_le_of_floor_rec`,
  `PaperLib.Asymptotics.exists_pow_exp_mul_log_of_shrinking_radius`,
  `PaperLib.Asymptotics.isGevreySeries_of_shrinking_radius`.
- **Univariate Gevrey power series (`PaperLib.PowerSeries`)**:
  `PaperLib.PowerSeries.isGevreyPowerSeries_iff`,
  `PaperLib.PowerSeries.isGevreyPowerSeries_iff_exp_mul_log`,
  `PaperLib.PowerSeries.isGevreyPowerSeries_iff_pow_exp_mul_log`,
  `PaperLib.PowerSeries.isGevreySeries_constantCoeff_iterate_derivative_iff`,
  algebraic and differential closure (`mono`, `zero`, `C`, `X`, `polynomial`, `add`, `neg`, `sub`,
  `smul`, `mul`, `derivative`), `PaperLib.PowerSeries.isGevreyPowerSeries_even_iff_pow_exp_mul_log`,
  `PaperLib.PowerSeries.isGevreyPowerSeries_of_hasWeightedL1_shrinking`, and univariate sharpness /
  super-Gevrey witnesses.
- **Multivariate Gevrey power series (`PaperLib.MvPowerSeries`)**:
  `PaperLib.MvPowerSeries.isGevreyMvPowerSeries_iff`,
  `PaperLib.MvPowerSeries.isGevreyMvPowerSeries_iff_exp_mul_log`,
  `PaperLib.MvPowerSeries.isGevreyMvPowerSeries_iff_isGevreySeries_homogSupNorm`,
  `PaperLib.MvPowerSeries.isGevreyMvPowerSeries_iff_pow_exp_mul_log_of_norm_constantCoeff_le_one`,
  `PaperLib.MvPowerSeries.isGevreyMvPowerSeries_iff_pow_exp_mul_log_of_constantCoeff_eq_zero`,
  algebraic, differential, and coordinate-reindexing closure (`mono`, `zero`, `C`, `X`, `add`,
  `neg`, `sub`, `smul`, `pderiv`, `renameEquiv`),
  `PaperLib.MvPowerSeries.isGevreyMvPowerSeries_of_hasPolydiskL1_shrinking`, and multivariate
  sharpness / super-Gevrey witnesses.

## References

- L. Boutet de Monvel and P. Krée, *Pseudo-differential operators and Gevrey classes*,
  Ann. Inst. Fourier **17** (1967), no. 1, 295–323.
- R. W. Braun, R. Meise, and B. A. Taylor, *Ultradifferentiable functions and Fourier analysis*,
  Results Math. **17** (1990), no. 3–4, 206–237.
- A. B. Ferrari and E. S. Titi, *Gevrey regularity for nonlinear analytic parabolic equations*,
  Comm. Partial Differential Equations **23** (1998), no. 1–2, 424–448.
- L. Rodino, *Linear Partial Differential Operators in Gevrey Spaces*, World Scientific, 1993.
- L. Hörmander, *The Analysis of Linear Partial Differential Operators I*,
  Classics in Mathematics, Springer, 2003.
-/

public section

open Filter Finset
open scoped BigOperators

private lemma nat_factorial_le_pow (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (n + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ n) n))

private lemma succ_mul_factorial_succ_rpow_le (n : ℕ) (α : ℝ) :
    ((n : ℝ) + 1) * ((n + 1).factorial : ℝ) ^ α ≤
      ((2 : ℝ) ^ max (α + 1) 0) ^ n * (n.factorial : ℝ) ^ α := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hpow : ((n : ℝ) + 1) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
  calc ((n : ℝ) + 1) * ((n + 1).factorial : ℝ) ^ α
      = ((n : ℝ) + 1) ^ (1 : ℝ) * (((n : ℝ) + 1) ^ α * (n.factorial : ℝ) ^ α) := by
        rw [Real.rpow_one, hfac, Real.mul_rpow (by positivity) (by positivity)]
    _ = ((n : ℝ) + 1) ^ (1 + α) * (n.factorial : ℝ) ^ α := by
        rw [← mul_assoc, ← Real.rpow_add (by positivity)]
    _ ≤ ((n : ℝ) + 1) ^ max (α + 1) 0 * (n.factorial : ℝ) ^ α := by
        gcongr
        exact le_max_iff.mpr (Or.inl (by linarith))
    _ ≤ ((2 : ℝ) ^ n) ^ max (α + 1) 0 * (n.factorial : ℝ) ^ α := by
        gcongr
    _ = ((2 : ℝ) ^ max (α + 1) 0) ^ n * (n.factorial : ℝ) ^ α := by
        rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by positivity),
          mul_comm (n : ℝ) (max (α + 1) 0), Real.rpow_mul (by positivity), Real.rpow_natCast]

private lemma not_forall_factorial_rpow_le_mul_pow {δ C A : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (h : ∀ k : ℕ, (k.factorial : ℝ) ^ δ ≤ C * A ^ k) : False := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  have h1m : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ δ := by
    push_cast
    exact hm.le
  have hle : ∀ k : ℕ, (k.factorial : ℝ) ≤ C ^ (m + 1) * (A ^ (m + 1)) ^ k := by
    intro k
    have hfac1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hpow_le : (k.factorial : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ C * A ^ k :=
      (Real.rpow_le_rpow_of_exponent_le hfac1 h1m).trans (h k)
    have hpow_m : ((k.factorial : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))) ^ (m + 1) ≤
        (C * A ^ k) ^ (m + 1) :=
      pow_le_pow_left₀ (by positivity) hpow_le (m + 1)
    have hlhs : ((k.factorial : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))) ^ (m + 1) =
        (k.factorial : ℝ) := by
      rw [← Real.rpow_natCast ((k.factorial : ℝ) ^ _) (m + 1),
        ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel (by positivity), Real.rpow_one]
    have hrhs : (C * A ^ k) ^ (m + 1) = C ^ (m + 1) * (A ^ (m + 1)) ^ k := by
      rw [mul_pow, ← pow_mul, mul_comm k (m + 1), pow_mul]
    linarith
  have hCpow : 0 < C ^ (m + 1) := pow_pos hC (m + 1)
  obtain ⟨k, hk⟩ := ((Real.summable_pow_div_factorial (A ^ (m + 1))).tendsto_atTop_zero.eventually
    (gt_mem_nhds (inv_pos.mpr hCpow))).exists
  exact not_lt_of_ge ((le_div_iff₀ (Nat.cast_pos.mpr k.factorial_pos)).mpr
    ((mul_le_mul_of_nonneg_left (hle k) (inv_nonneg.mpr hCpow.le)).trans_eq
      (inv_mul_cancel_left₀ hCpow.ne' _))) hk

private lemma not_forall_factorial_pow_le_mul_pow_factorial_rpow {α C A : ℝ} (hC : 0 < C)
    (h : ∀ k : ℕ, (k.factorial : ℝ) ^ k ≤ C * A ^ k * (k.factorial : ℝ) ^ α) : False := by
  obtain ⟨k, hk_lim, hk_ge⟩ := (((Real.summable_pow_div_factorial A).tendsto_atTop_zero.eventually
    (gt_mem_nhds (inv_pos.mpr hC))).and (eventually_ge_atTop (Nat.ceil (max α 0) + 1))).exists
  have hk_cast : α + 1 ≤ (k : ℝ) := by
    have h1 : max α 0 + 1 ≤ (Nat.ceil (max α 0) : ℝ) + 1 := by
      gcongr; exact Nat.le_ceil _
    have h2 : (Nat.ceil (max α 0) + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    linarith [le_max_left α 0]
  have hfac_ge : (k.factorial : ℝ) * (k.factorial : ℝ) ^ α ≤ (k.factorial : ℝ) ^ k := by
    have h1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    calc (k.factorial : ℝ) * (k.factorial : ℝ) ^ α
        = (k.factorial : ℝ) ^ (1 : ℝ) * (k.factorial : ℝ) ^ α := by rw [Real.rpow_one]
      _ = (k.factorial : ℝ) ^ (1 + α) := (Real.rpow_add (by positivity) 1 α).symm
      _ ≤ (k.factorial : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ = (k.factorial : ℝ) ^ k := Real.rpow_natCast _ k
  have hfac_le : (k.factorial : ℝ) ≤ C * A ^ k := by
    have hpos : 0 < (k.factorial : ℝ) ^ α := by positivity
    exact le_of_mul_le_mul_right (hfac_ge.trans (h k)) hpos
  exact not_lt_of_ge ((le_div_iff₀ (Nat.cast_pos.mpr k.factorial_pos)).mpr
    ((mul_le_mul_of_nonneg_left hfac_le (inv_nonneg.mpr hC.le)).trans_eq
      (inv_mul_cancel_left₀ hC.ne' _))) hk_lim

namespace PaperLib.Asymptotics

open _root_.Asymptotics (IsGevreySeries isGevreySeries_iff)

/-! ### Logarithmic growth equivalence for `IsGevreySeries` -/

/-- Upper bound $(n!)^\alpha \le \exp(\alpha n \log n)$ for all $n \in \mathbb{N}$ and
$\alpha \ge 0$, using $n! \le n^n$ and the Mathlib convention $\log 0 = 0$. -/
theorem factorial_rpow_le_exp_mul_log (n : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    (n.factorial : ℝ) ^ α ≤ Real.exp (α * (n : ℝ) * Real.log (n : ℝ)) := by
  cases n with
  | zero => simp
  | succ n =>
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hfac : ((n + 1).factorial : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (n + 1) := by
      exact_mod_cast nat_factorial_le_pow (n + 1)
    have hpow_eq : ((n + 1 : ℕ) : ℝ) ^ (n + 1) =
        Real.exp (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
      calc ((n + 1 : ℕ) : ℝ) ^ (n + 1)
          = (Real.exp (Real.log ((n + 1 : ℕ) : ℝ))) ^ (n + 1) := by rw [Real.exp_log hn_pos]
        _ = Real.exp (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
            rw [← Real.exp_nat_mul]
    calc (((n + 1).factorial : ℝ)) ^ α
        ≤ (Real.exp (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) ^ α :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (hfac.trans_eq hpow_eq) hα
      _ = Real.exp (α * ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
          rw [← Real.exp_mul]; ring_nf

/-- Lower factorial-exponential comparison $\exp(\alpha n \log n) \le e^{\alpha n} (n!)^\alpha$
for all $n \in \mathbb{N}$ and $\alpha \ge 0$, using $n^n \le e^n n!$. -/
theorem exp_mul_log_le_exp_pow_mul_factorial_rpow (n : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    Real.exp (α * (n : ℝ) * Real.log (n : ℝ)) ≤ (Real.exp α) ^ n * (n.factorial : ℝ) ^ α := by
  cases n with
  | zero => simp
  | succ n =>
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hpow_le : ((n + 1 : ℕ) : ℝ) ^ (n + 1) ≤
        Real.exp ((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
      have hdiv := Real.pow_div_factorial_le_exp ((n + 1 : ℕ) : ℝ) hn_pos.le (n + 1)
      exact (div_le_iff₀ (Nat.cast_pos.mpr (n + 1).factorial_pos)).mp hdiv
    have hexp_eq : Real.exp (α * ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) =
        (((n + 1 : ℕ) : ℝ) ^ (n + 1)) ^ α := by
      calc Real.exp (α * ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))
          = Real.exp ((((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) * α) := by ring_nf
        _ = (Real.exp (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) ^ α := Real.exp_mul _ _
        _ = ((Real.exp (Real.log ((n + 1 : ℕ) : ℝ))) ^ (n + 1)) ^ α := by
            rw [← Real.exp_nat_mul]
        _ = (((n + 1 : ℕ) : ℝ) ^ (n + 1)) ^ α := by rw [Real.exp_log hn_pos]
    calc Real.exp (α * ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))
        = (((n + 1 : ℕ) : ℝ) ^ (n + 1)) ^ α := hexp_eq
      _ ≤ (Real.exp ((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) ^ α :=
          Real.rpow_le_rpow (by positivity) hpow_le hα
      _ = (Real.exp ((n + 1 : ℕ) : ℝ)) ^ α * ((n + 1).factorial : ℝ) ^ α :=
          Real.mul_rpow (Real.exp_pos _).le (Nat.cast_nonneg _)
      _ = (Real.exp α) ^ (n + 1) * ((n + 1).factorial : ℝ) ^ α := by
          rw [← Real.exp_mul, ← Real.exp_nat_mul, mul_comm]

/-- Logarithmic growth equivalence for `IsGevreySeries` of order $\alpha \ge 0$ in any
seminormed additive commutative group. -/
theorem isGevreySeries_iff_exp_mul_log {E : Type*} [SeminormedAddCommGroup E]
    {α : ℝ} (hα : 0 ≤ α) {c : ℕ → E} :
    IsGevreySeries α c ↔
      ∃ C > 0, ∃ A > 0, ∀ n : ℕ, ‖c n‖ ≤ C * A ^ n * Real.exp (α * (n : ℝ) * Real.log (n : ℝ)) := by
  rw [isGevreySeries_iff]
  constructor
  · rintro ⟨C, hC, A, hA, hb⟩
    refine ⟨C, hC, A, hA, fun n ↦ (hb n).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (factorial_rpow_le_exp_mul_log n hα) (by positivity)
  · rintro ⟨C, hC, A, hA, hb⟩
    refine ⟨C, hC, A * Real.exp α, mul_pos hA (Real.exp_pos α), fun n ↦ (hb n).trans ?_⟩
    calc C * A ^ n * Real.exp (α * (n : ℝ) * Real.log (n : ℝ))
        ≤ C * A ^ n * ((Real.exp α) ^ n * (n.factorial : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_left (exp_mul_log_le_exp_pow_mul_factorial_rpow n hα) (by positivity)
      _ = C * (A * Real.exp α) ^ n * (n.factorial : ℝ) ^ α := by rw [mul_pow]; ring

/-- Pure-base $C^n \exp(\alpha n \log n)$ characterization of `IsGevreySeries` of order
$\alpha \ge 0$ when $\|c_0\| \le 1$. -/
theorem isGevreySeries_iff_pow_exp_mul_log {E : Type*} [SeminormedAddCommGroup E]
    {α : ℝ} (hα : 0 ≤ α) {c : ℕ → E} (hc0 : ‖c 0‖ ≤ 1) :
    IsGevreySeries α c ↔
      ∃ C > 0, ∀ n : ℕ, ‖c n‖ ≤ C ^ n * Real.exp (α * (n : ℝ) * Real.log (n : ℝ)) := by
  rw [isGevreySeries_iff_exp_mul_log hα]
  constructor
  · rintro ⟨C₀, _, A, hA, hb⟩
    refine ⟨max 1 C₀ * A, mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 C₀)) hA, fun n ↦ ?_⟩
    cases n with
    | zero => simpa using hc0
    | succ n =>
      have hC_le : C₀ ≤ (max 1 C₀) ^ (n + 1) :=
        (le_max_right 1 C₀).trans (le_self_pow₀ (le_max_left 1 C₀) (Nat.succ_ne_zero n))
      calc ‖c (n + 1)‖
          ≤ C₀ * A ^ (n + 1) * Real.exp (α * ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) :=
            hb (n + 1)
        _ ≤ (max 1 C₀) ^ (n + 1) * A ^ (n + 1) *
              Real.exp (α * ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by gcongr
        _ = (max 1 C₀ * A) ^ (n + 1) *
              Real.exp (α * ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by rw [mul_pow]
  · rintro ⟨C, hC, hb⟩
    exact ⟨1, zero_lt_one, C, hC, fun n ↦ by simpa using hb n⟩

/-- Convention bridge between power-series coefficient Gevrey order $\alpha$ and derivative Gevrey
order $1 + \alpha$: $(n! \cdot c_n)_{n \in \mathbb{N}}$ is Gevrey-$(1 + \alpha)$ if and only if
$(c_n)_{n \in \mathbb{N}}$ is Gevrey-$\alpha$. -/
theorem isGevreySeries_Add_one_factorial_smul_iff (α : ℝ) (c : ℕ → ℂ) :
    IsGevreySeries (1 + α) (fun n ↦ (n.factorial : ℂ) * c n) ↔ IsGevreySeries α c := by
  simp only [isGevreySeries_iff]
  have hnorm_fac : ∀ n : ℕ, ‖(n.factorial : ℂ) * c n‖ = (n.factorial : ℝ) * ‖c n‖ := fun n ↦ by
    rw [norm_mul, Complex.norm_natCast]
  have hrpow : ∀ n : ℕ, ((n.factorial : ℝ)) ^ (1 + α) =
      (n.factorial : ℝ) * ((n.factorial : ℝ)) ^ α := fun n ↦ by
    rw [Real.rpow_add (Nat.cast_pos.mpr n.factorial_pos), Real.rpow_one]
  refine ⟨fun ⟨C, hC, A, hA, hb⟩ ↦ ⟨C, hC, A, hA, fun n ↦ ?_⟩,
    fun ⟨C, hC, A, hA, hb⟩ ↦ ⟨C, hC, A, hA, fun n ↦ ?_⟩⟩
  · have h := hb n
    rw [hnorm_fac, hrpow] at h
    exact le_of_mul_le_mul_left (h.trans_eq (by ring)) (Nat.cast_pos.mpr n.factorial_pos)
  · rw [hnorm_fac, hrpow]
    exact (mul_le_mul_of_nonneg_left (hb n) (Nat.cast_nonneg _)).trans_eq (by ring)

/-! ### Shrinking-radius KAM criterion for sequences -/

/-- Exponential lower bound $(M_0)(3/2)^n \le M_n$ for the recursion
$M_{n+1} = \lfloor 3 M_n / 2 \rfloor + 1$. -/
theorem mul_three_halves_pow_le_of_floor_rec {M : ℕ → ℕ}
    (hrec : ∀ n : ℕ, M (n + 1) = Nat.floor ((3 : ℝ) * (M n : ℝ) / 2) + 1) (n : ℕ) :
    (M 0 : ℝ) * (3 / 2 : ℝ) ^ n ≤ (M n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (3 / 2 : ℝ) * (M n : ℝ) < (M (n + 1) : ℝ) := by
      rw [hrec n, Nat.cast_add, Nat.cast_one]
      linarith [Nat.lt_floor_add_one ((3 : ℝ) * (M n : ℝ) / 2)]
    calc (M 0 : ℝ) * (3 / 2 : ℝ) ^ (n + 1)
        = (3 / 2 : ℝ) * ((M 0 : ℝ) * (3 / 2 : ℝ) ^ n) := by rw [pow_succ]; ring
      _ ≤ (3 / 2 : ℝ) * (M n : ℝ) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ (M (n + 1) : ℝ) := hstep.le

/-- Unit-anchored exponential lower bound $(3/2)^n \le M_n$ when $M_0 \ge 1$ and
$M_{n+1} = \lfloor 3 M_n / 2 \rfloor + 1$. -/
theorem three_halves_pow_le_of_floor_rec {M : ℕ → ℕ} (hM0 : 1 ≤ M 0)
    (hrec : ∀ n : ℕ, M (n + 1) = Nat.floor ((3 : ℝ) * (M n : ℝ) / 2) + 1) (n : ℕ) :
    (3 / 2 : ℝ) ^ n ≤ (M n : ℝ) := by
  have h1 : (1 : ℝ) ≤ (M 0 : ℝ) := by exact_mod_cast hM0
  calc (3 / 2 : ℝ) ^ n = 1 * (3 / 2 : ℝ) ^ n := (one_mul _).symm
    _ ≤ (M 0 : ℝ) * (3 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ (M n : ℝ) := mul_three_halves_pow_le_of_floor_rec hrec n

/-- Shrinking-radius KAM sequence criterion: a nonnegative sequence $u_k$ with $u_0 \le 1$ and
levelwise geometric bounds $u_k \le C_0 (\bar\gamma^{n+1} \rho_0)^{-k}$ on $(M_n, M_{n+1}]$
(with $M_n \ge c_1 \theta^n$, $\theta > 1$, $\bar\gamma \in (0, 1)$) satisfies
$u_k \le C^k \exp(\alpha k \log k)$ with $\alpha = \log(1 / \bar\gamma) / \log \theta > 0$. -/
theorem exists_pow_exp_mul_log_of_shrinking_radius
    {ρ₀ γBar θ c₁ C₀ : ℝ} (hρ₀ : 0 < ρ₀) (hγ0 : 0 < γBar) (hγ1 : γBar < 1)
    (hθ : 1 < θ) (hc₁ : 0 < c₁)
    {M : ℕ → ℕ} (hM : ∀ n : ℕ, c₁ * θ ^ n ≤ (M n : ℝ))
    {u : ℕ → ℝ} (hu0 : u 0 ≤ 1)
    (hinit : ∀ k ≤ M 0, u k ≤ C₀ * ρ₀⁻¹ ^ k)
    (hstep : ∀ n k : ℕ, M n < k → k ≤ M (n + 1) →
      u k ≤ C₀ * (γBar ^ (n + 1) * ρ₀)⁻¹ ^ k) :
    ∃ C > 0, ∀ k : ℕ,
      u k ≤ C ^ k * Real.exp ((Real.log (1 / γBar) / Real.log θ) * (k : ℝ) * Real.log (k : ℝ)) := by
  set α := Real.log (1 / γBar) / Real.log θ
  have hlogθ : 0 < Real.log θ := Real.log_pos hθ
  have hlogγ : 0 < Real.log (1 / γBar) := Real.log_pos (one_lt_one_div hγ0 hγ1)
  have hα_pos : 0 < α := div_pos hlogγ hlogθ
  set B : ℝ := max 1 C₀ * ρ₀⁻¹ * γBar⁻¹ * max 1 (c₁ ^ (-α))
  have hγinv1 : 1 ≤ γBar⁻¹ := (one_lt_inv₀ hγ0 |>.mpr hγ1).le
  have hB_pos : 0 < B :=
    mul_pos (mul_pos (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 C₀)) (inv_pos.mpr hρ₀))
      (inv_pos.mpr hγ0)) (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
  refine ⟨B, hB_pos, fun k ↦ ?_⟩
  cases k with
  | zero => simpa using hu0
  | succ k =>
    have hC₀_le : C₀ ≤ (max 1 C₀) ^ (k + 1) :=
      (le_max_right 1 C₀).trans (le_self_pow₀ (le_max_left 1 C₀) (Nat.succ_ne_zero k))
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    by_cases hk0 : k + 1 ≤ M 0
    · have h2 : max 1 C₀ * ρ₀⁻¹ ≤ B := by
        have hm : 1 ≤ γBar⁻¹ * max 1 (c₁ ^ (-α)) :=
          one_le_mul_of_one_le_of_one_le hγinv1 (le_max_left 1 _)
        calc max 1 C₀ * ρ₀⁻¹ = max 1 C₀ * ρ₀⁻¹ * 1 := (mul_one _).symm
          _ ≤ max 1 C₀ * ρ₀⁻¹ * (γBar⁻¹ * max 1 (c₁ ^ (-α))) :=
            mul_le_mul_of_nonneg_left hm (by positivity)
          _ = B := by dsimp [B]; ring
      have hexp1 : 1 ≤ Real.exp (α * ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) :=
        Real.one_le_exp (mul_nonneg (by positivity)
          (Real.log_nonneg (by exact_mod_cast Nat.succ_pos k)))
      calc u (k + 1) ≤ C₀ * ρ₀⁻¹ ^ (k + 1) := hinit (k + 1) hk0
        _ ≤ (max 1 C₀) ^ (k + 1) * ρ₀⁻¹ ^ (k + 1) := by gcongr
        _ ≤ B ^ (k + 1) * 1 := by
            rw [← mul_pow, mul_one]
            exact pow_le_pow_left₀ (by positivity) h2 (k + 1)
        _ ≤ B ^ (k + 1) * Real.exp (α * ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp1 (by positivity)
    · have hreach : ∃ n : ℕ, k + 1 ≤ M n := by
        have htend : Tendsto (fun n : ℕ ↦ c₁ * θ ^ n) atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt hθ).const_mul_atTop hc₁
        obtain ⟨n, hn⟩ := (htend.eventually_ge_atTop ((k + 1 : ℕ) : ℝ)).exists
        exact ⟨n, by exact_mod_cast hn.trans (hM n)⟩
      classical
      have hN_spec : k + 1 ≤ M (Nat.find hreach) := Nat.find_spec hreach
      have hN_pos : Nat.find hreach ≠ 0 := fun h0 ↦ hk0 (h0 ▸ hN_spec)
      obtain ⟨n, hn_eq⟩ := Nat.exists_eq_succ_of_ne_zero hN_pos
      have hN_spec' : k + 1 ≤ M (n + 1) := by simpa only [hn_eq] using hN_spec
      have hn_lt : M n < k + 1 :=
        Nat.lt_of_not_le (Nat.find_min hreach (by omega))
      have hθ_lt : θ ^ n < ((k + 1 : ℕ) : ℝ) / c₁ := by
        have hMn_lt : (M n : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hn_lt
        exact (lt_div_iff₀' hc₁).mpr ((hM n).trans_lt hMn_lt)
      have hn_log : (n : ℝ) * Real.log θ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log c₁ := by
        have hlog_le := Real.log_le_log (pow_pos (by linarith) n) hθ_lt.le
        rwa [Real.log_pow, Real.log_div hk_pos.ne' hc₁.ne'] at hlog_le
      have hn_logγ : (n : ℝ) * Real.log (1 / γBar) ≤
          α * Real.log ((k + 1 : ℕ) : ℝ) - α * Real.log c₁ := by
        have h1 : α * Real.log θ = Real.log (1 / γBar) := by
          dsimp [α]; exact div_mul_cancel₀ _ hlogθ.ne'
        calc (n : ℝ) * Real.log (1 / γBar)
            = α * ((n : ℝ) * Real.log θ) := by rw [← h1]; ring
          _ ≤ α * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log c₁) :=
              mul_le_mul_of_nonneg_left hn_log hα_pos.le
          _ = α * Real.log ((k + 1 : ℕ) : ℝ) - α * Real.log c₁ := by ring
      have hγ_pow : γBar⁻¹ ^ n ≤ c₁ ^ (-α) * Real.exp (α * Real.log ((k + 1 : ℕ) : ℝ)) := by
        have hpow_exp : γBar⁻¹ ^ n = Real.exp ((n : ℝ) * Real.log (1 / γBar)) := by
          rw [← one_div, Real.exp_nat_mul, Real.exp_log (one_div_pos.mpr hγ0)]
        have hc₁_eq : Real.exp (-α * Real.log c₁) = c₁ ^ (-α) := by
          rw [Real.rpow_def_of_pos hc₁]; congr 1; ring
        calc γBar⁻¹ ^ n = Real.exp ((n : ℝ) * Real.log (1 / γBar)) := hpow_exp
          _ ≤ Real.exp (α * Real.log ((k + 1 : ℕ) : ℝ) + (-α * Real.log c₁)) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = c₁ ^ (-α) * Real.exp (α * Real.log ((k + 1 : ℕ) : ℝ)) := by
              rw [Real.exp_add, hc₁_eq, mul_comm]
      have hbase_le : (γBar ^ (n + 1) * ρ₀)⁻¹ ≤
          ρ₀⁻¹ * γBar⁻¹ * max 1 (c₁ ^ (-α)) * Real.exp (α * Real.log ((k + 1 : ℕ) : ℝ)) := by
        have hrew : (γBar ^ (n + 1) * ρ₀)⁻¹ = ρ₀⁻¹ * γBar⁻¹ * γBar⁻¹ ^ n := by
          rw [mul_inv, inv_pow, pow_succ]; ring
        rw [hrew]
        calc ρ₀⁻¹ * γBar⁻¹ * γBar⁻¹ ^ n
            ≤ ρ₀⁻¹ * γBar⁻¹ * (c₁ ^ (-α) * Real.exp (α * Real.log ((k + 1 : ℕ) : ℝ))) := by
              gcongr
          _ ≤ ρ₀⁻¹ * γBar⁻¹ * (max 1 (c₁ ^ (-α)) * Real.exp (α * Real.log ((k + 1 : ℕ) : ℝ))) := by
              gcongr; exact le_max_right 1 _
          _ = ρ₀⁻¹ * γBar⁻¹ * max 1 (c₁ ^ (-α)) * Real.exp (α * Real.log ((k + 1 : ℕ) : ℝ)) := by
              ring
      have hexp_pow : (Real.exp (α * Real.log ((k + 1 : ℕ) : ℝ))) ^ (k + 1) =
          Real.exp (α * ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      calc u (k + 1) ≤ C₀ * (γBar ^ (n + 1) * ρ₀)⁻¹ ^ (k + 1) := hstep n (k + 1) hn_lt hN_spec'
        _ ≤ (max 1 C₀) ^ (k + 1) *
              (ρ₀⁻¹ * γBar⁻¹ * max 1 (c₁ ^ (-α)) * Real.exp (α * Real.log ((k + 1 : ℕ) : ℝ))) ^
                (k + 1) :=
            mul_le_mul hC₀_le (pow_le_pow_left₀ (by positivity) hbase_le (k + 1))
              (by positivity) (by positivity)
        _ = B ^ (k + 1) * Real.exp (α * ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
            rw [mul_pow, hexp_pow, ← mul_assoc, ← mul_pow,
              show max 1 C₀ * (ρ₀⁻¹ * γBar⁻¹ * max 1 (c₁ ^ (-α))) = B by dsimp [B]; ring]

/-- Shrinking-radius KAM criterion in `IsGevreySeries` form. -/
theorem isGevreySeries_of_shrinking_radius
    {ρ₀ γBar θ c₁ C₀ : ℝ} (hρ₀ : 0 < ρ₀) (hγ0 : 0 < γBar) (hγ1 : γBar < 1)
    (hθ : 1 < θ) (hc₁ : 0 < c₁)
    {M : ℕ → ℕ} (hM : ∀ n : ℕ, c₁ * θ ^ n ≤ (M n : ℝ))
    {u : ℕ → ℝ} (hu_nonneg : ∀ k : ℕ, 0 ≤ u k) (hu0 : u 0 ≤ 1)
    (hinit : ∀ k ≤ M 0, u k ≤ C₀ * ρ₀⁻¹ ^ k)
    (hstep : ∀ n k : ℕ, M n < k → k ≤ M (n + 1) →
      u k ≤ C₀ * (γBar ^ (n + 1) * ρ₀)⁻¹ ^ k) :
    IsGevreySeries (Real.log (1 / γBar) / Real.log θ) u := by
  have hα : 0 ≤ Real.log (1 / γBar) / Real.log θ :=
    div_nonneg (Real.log_pos (one_lt_one_div hγ0 hγ1)).le (Real.log_pos hθ).le
  have hnorm0 : ‖u 0‖ ≤ 1 := by rwa [Real.norm_of_nonneg (hu_nonneg 0)]
  rw [isGevreySeries_iff_pow_exp_mul_log hα hnorm0]
  obtain ⟨C, hC, hb⟩ := exists_pow_exp_mul_log_of_shrinking_radius
    hρ₀ hγ0 hγ1 hθ hc₁ hM hu0 hinit hstep
  exact ⟨C, hC, fun k ↦ by rw [Real.norm_of_nonneg (hu_nonneg k)]; exact hb k⟩

end PaperLib.Asymptotics

namespace PaperLib.PowerSeries

open PaperLib.PowerSeries (HasWeightedL1 geomWeight geomWeight_def norm_coeff_mul_weight_le
  weightedL1Norm)

/-! ### Univariate Gevrey formal power series -/

/-- A univariate complex formal power series `q : PowerSeries ℂ` is of *Gevrey order `α`* if its
coefficient sequence satisfies `Asymptotics.IsGevreySeries α (fun k ↦ PowerSeries.coeff k q)`,
i.e. `‖coeff k q‖ ≤ C * A ^ k * (k!) ^ α`. Under the function-derivative convention, this
corresponds to Gevrey class $G^{1 + \alpha}$. -/
@[expose]
def IsGevreyPowerSeries (α : ℝ) (q : _root_.PowerSeries ℂ) : Prop :=
  _root_.Asymptotics.IsGevreySeries α fun k ↦ _root_.PowerSeries.coeff k q

/-- Definitional unfolding of `PaperLib.PowerSeries.IsGevreyPowerSeries`. -/
lemma isGevreyPowerSeries_def (α : ℝ) (q : _root_.PowerSeries ℂ) :
    IsGevreyPowerSeries α q =
      _root_.Asymptotics.IsGevreySeries α (fun k ↦ _root_.PowerSeries.coeff k q) := rfl

/-- Characterization of `PaperLib.PowerSeries.IsGevreyPowerSeries` by factorial coefficient
growth. -/
@[grind =]
lemma isGevreyPowerSeries_iff {α : ℝ} {q : _root_.PowerSeries ℂ} :
    IsGevreyPowerSeries α q ↔
      ∃ C > 0, ∃ A > 0, ∀ k : ℕ,
        ‖_root_.PowerSeries.coeff k q‖ ≤ C * A ^ k * (k.factorial : ℝ) ^ α :=
  _root_.Asymptotics.isGevreySeries_iff

/-- Equivalence between `PaperLib.PowerSeries.IsGevreyPowerSeries` and
`Asymptotics.IsGevreySeries` on the coefficient sequence. -/
lemma isGevreyPowerSeries_iff_isGevreySeries {α : ℝ} {q : _root_.PowerSeries ℂ} :
    IsGevreyPowerSeries α q ↔
      _root_.Asymptotics.IsGevreySeries α (fun k ↦ _root_.PowerSeries.coeff k q) :=
  Iff.rfl

/-- Logarithmic growth characterization of `PaperLib.PowerSeries.IsGevreyPowerSeries` for
`0 ≤ α`. -/
theorem isGevreyPowerSeries_iff_exp_mul_log {α : ℝ} (hα : 0 ≤ α) {q : _root_.PowerSeries ℂ} :
    IsGevreyPowerSeries α q ↔
      ∃ C > 0, ∃ A > 0, ∀ k : ℕ,
        ‖_root_.PowerSeries.coeff k q‖ ≤
          C * A ^ k * Real.exp (α * (k : ℝ) * Real.log (k : ℝ)) :=
  PaperLib.Asymptotics.isGevreySeries_iff_exp_mul_log hα

/-- Pure-base $C^k \exp(\alpha k \log k)$ characterization of
`PaperLib.PowerSeries.IsGevreyPowerSeries` for `0 ≤ α` when `‖coeff 0 q‖ ≤ 1`. -/
theorem isGevreyPowerSeries_iff_pow_exp_mul_log {α : ℝ} (hα : 0 ≤ α)
    {q : _root_.PowerSeries ℂ} (hq0 : ‖_root_.PowerSeries.coeff 0 q‖ ≤ 1) :
    IsGevreyPowerSeries α q ↔
      ∃ C > 0, ∀ k : ℕ,
        ‖_root_.PowerSeries.coeff k q‖ ≤ C ^ k * Real.exp (α * (k : ℝ) * Real.log (k : ℝ)) :=
  PaperLib.Asymptotics.isGevreySeries_iff_pow_exp_mul_log hα hq0

/-- Derivative-order bridge: the iterated formal derivatives of `q` at `0` form a
Gevrey-$(1 + \alpha)$ sequence if and only if `q` has coefficient Gevrey order $\alpha$. -/
theorem isGevreySeries_constantCoeff_iterate_derivative_iff (α : ℝ) (q : _root_.PowerSeries ℂ) :
    _root_.Asymptotics.IsGevreySeries (1 + α)
      (fun k ↦ _root_.PowerSeries.constantCoeff ((_root_.PowerSeries.derivative)^[k] q)) ↔
      IsGevreyPowerSeries α q := by
  have hrew : (fun k ↦
        _root_.PowerSeries.constantCoeff ((_root_.PowerSeries.derivative)^[k] q)) =
      fun k ↦ (k.factorial : ℂ) * _root_.PowerSeries.coeff k q := funext fun k ↦ by
    simpa using _root_.PowerSeries.constantCoeff_iterate_derivative q k
  rw [hrew]
  exact PaperLib.Asymptotics.isGevreySeries_Add_one_factorial_smul_iff α _

/-- Monotonicity of `IsGevreyPowerSeries` in the Gevrey order `α ≤ β`. -/
theorem IsGevreyPowerSeries.mono {α β : ℝ} {q : _root_.PowerSeries ℂ} (hαβ : α ≤ β)
    (hq : IsGevreyPowerSeries α q) : IsGevreyPowerSeries β q :=
  _root_.Asymptotics.IsGevreySeries.mono hαβ hq

/-- The zero power series is Gevrey-`α` for every `α : ℝ`. -/
theorem IsGevreyPowerSeries.zero (α : ℝ) :
    IsGevreyPowerSeries α (0 : _root_.PowerSeries ℂ) := by
  simpa [isGevreyPowerSeries_iff_isGevreySeries] using
    _root_.Asymptotics.IsGevreySeries.zero (E := ℂ) α

/-- Constant power series `PowerSeries.C c` are Gevrey-`α` for every `α : ℝ`. -/
theorem IsGevreyPowerSeries.C (α : ℝ) (c : ℂ) :
    IsGevreyPowerSeries α (_root_.PowerSeries.C c) := by
  rw [isGevreyPowerSeries_iff]
  refine ⟨‖c‖ + 1, by positivity, 1, zero_lt_one, fun k ↦ ?_⟩
  cases k with
  | zero => simp
  | succ k =>
    simp only [_root_.PowerSeries.coeff_succ_C, norm_zero, one_pow, mul_one]
    positivity

/-- The indeterminate `PowerSeries.X` is Gevrey-`α` for every `α : ℝ`. -/
theorem IsGevreyPowerSeries.X (α : ℝ) :
    IsGevreyPowerSeries α (_root_.PowerSeries.X : _root_.PowerSeries ℂ) := by
  rw [isGevreyPowerSeries_iff]
  refine ⟨1, zero_lt_one, 1, zero_lt_one, fun k ↦ ?_⟩
  rw [_root_.PowerSeries.coeff_X]
  split_ifs with hk
  · subst hk; simp
  · simp only [norm_zero, one_pow, mul_one]; positivity

/-- Every polynomial coerced to `PowerSeries ℂ` is Gevrey-`α` for every `α : ℝ`. -/
theorem IsGevreyPowerSeries.polynomial (α : ℝ) (p : Polynomial ℂ) :
    IsGevreyPowerSeries α (p : _root_.PowerSeries ℂ) := by
  rw [isGevreyPowerSeries_iff]
  let M : ℝ := (∑ j ∈ Finset.range (p.natDegree + 1), ‖p.coeff j‖ / (j.factorial : ℝ) ^ α) + 1
  have hM : 0 < M := by
    have hnn : 0 ≤ ∑ j ∈ Finset.range (p.natDegree + 1), ‖p.coeff j‖ / (j.factorial : ℝ) ^ α :=
      Finset.sum_nonneg fun j _ ↦ div_nonneg (norm_nonneg _) (by positivity)
    linarith
  refine ⟨M, hM, 1, zero_lt_one, fun k ↦ ?_⟩
  rw [Polynomial.coeff_coe, one_pow, mul_one]
  by_cases hk : k ≤ p.natDegree
  · have hmem : k ∈ Finset.range (p.natDegree + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    have hle : ‖p.coeff k‖ / (k.factorial : ℝ) ^ α ≤ M := by
      have hterm := Finset.single_le_sum (f := fun j ↦ ‖p.coeff j‖ / (j.factorial : ℝ) ^ α)
        (fun j _ ↦ div_nonneg (norm_nonneg _) (by positivity)) hmem
      linarith
    exact (div_le_iff₀ (by positivity)).mp hle
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hk), norm_zero]
    positivity

/-- Addition preserves `IsGevreyPowerSeries`. -/
theorem IsGevreyPowerSeries.add {α : ℝ} {p q : _root_.PowerSeries ℂ}
    (hp : IsGevreyPowerSeries α p) (hq : IsGevreyPowerSeries α q) :
    IsGevreyPowerSeries α (p + q) := by
  simpa [isGevreyPowerSeries_iff_isGevreySeries, map_add] using
    _root_.Asymptotics.IsGevreySeries.add hp hq

/-- Negation preserves `IsGevreyPowerSeries`. -/
theorem IsGevreyPowerSeries.neg {α : ℝ} {q : _root_.PowerSeries ℂ}
    (hq : IsGevreyPowerSeries α q) :
    IsGevreyPowerSeries α (-q) := by
  simpa [isGevreyPowerSeries_iff_isGevreySeries, map_neg] using
    _root_.Asymptotics.IsGevreySeries.neg hq

/-- Subtraction preserves `IsGevreyPowerSeries`. -/
theorem IsGevreyPowerSeries.sub {α : ℝ} {p q : _root_.PowerSeries ℂ}
    (hp : IsGevreyPowerSeries α p) (hq : IsGevreyPowerSeries α q) :
    IsGevreyPowerSeries α (p - q) := by
  simpa [isGevreyPowerSeries_iff_isGevreySeries, map_sub] using
    _root_.Asymptotics.IsGevreySeries.sub hp hq

/-- Scalar multiplication preserves `IsGevreyPowerSeries`. -/
theorem IsGevreyPowerSeries.smul {α : ℝ} (c : ℂ) {q : _root_.PowerSeries ℂ}
    (hq : IsGevreyPowerSeries α q) : IsGevreyPowerSeries α (c • q) := by
  simpa [isGevreyPowerSeries_iff_isGevreySeries, _root_.PowerSeries.coeff_smul] using
    _root_.Asymptotics.IsGevreySeries.const_smul c hq

/-- Cauchy product preserves `IsGevreyPowerSeries` for `0 ≤ α`. -/
theorem IsGevreyPowerSeries.mul {α : ℝ} (hα : 0 ≤ α) {p q : _root_.PowerSeries ℂ}
    (hp : IsGevreyPowerSeries α p) (hq : IsGevreyPowerSeries α q) :
    IsGevreyPowerSeries α (p * q) := by
  have hmul := _root_.Asymptotics.IsGevreySeries.cauchy_mul hα hp hq
  rw [isGevreyPowerSeries_iff_isGevreySeries]
  simpa only [_root_.PowerSeries.coeff_mul] using hmul

/-- Formal differentiation preserves `IsGevreyPowerSeries` for every `α : ℝ`. -/
theorem IsGevreyPowerSeries.derivative {α : ℝ} {q : _root_.PowerSeries ℂ}
    (hq : IsGevreyPowerSeries α q) :
    IsGevreyPowerSeries α (_root_.PowerSeries.derivative q) := by
  rw [isGevreyPowerSeries_iff] at hq ⊢
  obtain ⟨C, hC, A, hA, hb⟩ := hq
  refine ⟨C * A, mul_pos hC hA, A * (2 : ℝ) ^ max (α + 1) 0, by positivity, fun k ↦ ?_⟩
  have hnorm_k : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
  rw [_root_.PowerSeries.coeff_derivative, norm_mul, hnorm_k]
  calc ‖_root_.PowerSeries.coeff (k + 1) q‖ * ((k : ℝ) + 1)
      ≤ (C * A ^ (k + 1) * ((k + 1).factorial : ℝ) ^ α) * ((k : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (hb (k + 1)) (by positivity)
    _ = C * A ^ (k + 1) * (((k : ℝ) + 1) * ((k + 1).factorial : ℝ) ^ α) := by ring
    _ ≤ C * A ^ (k + 1) * (((2 : ℝ) ^ max (α + 1) 0) ^ k * (k.factorial : ℝ) ^ α) :=
        mul_le_mul_of_nonneg_left (succ_mul_factorial_succ_rpow_le k α) (by positivity)
    _ = (C * A) * (A * (2 : ℝ) ^ max (α + 1) 0) ^ k * (k.factorial : ℝ) ^ α := by
        rw [pow_succ, mul_pow]; ring

/-- Even-subseries invariance: if `0 ≤ α`, `‖coeff 0 q‖ ≤ 1`, and `q` has zero odd coefficients,
then `IsGevreyPowerSeries α q` is equivalent to the pure-base bound on even indices `2 * k`. -/
theorem isGevreyPowerSeries_even_iff_pow_exp_mul_log {α : ℝ} (hα : 0 ≤ α)
    {q : _root_.PowerSeries ℂ} (hq0 : ‖_root_.PowerSeries.coeff 0 q‖ ≤ 1)
    (heven : ∀ k : ℕ, _root_.PowerSeries.coeff (2 * k + 1) q = 0) :
    IsGevreyPowerSeries α q ↔
      ∃ C > 0, ∀ k : ℕ,
        ‖_root_.PowerSeries.coeff (2 * k) q‖ ≤
          C ^ (2 * k) * Real.exp (α * ((2 * k : ℕ) : ℝ) * Real.log ((2 * k : ℕ) : ℝ)) := by
  rw [isGevreyPowerSeries_iff_pow_exp_mul_log hα hq0]
  refine ⟨fun ⟨C, hC, hb⟩ ↦ ⟨C, hC, fun k ↦ hb (2 * k)⟩, fun ⟨C, hC, hb⟩ ↦ ⟨C, hC, fun n ↦ ?_⟩⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact hb k
  · rw [heven k, norm_zero]
    positivity

/-- Univariate shrinking-radius KAM criterion: if `q` agrees up to degree `M n` with weighted
$\ell^1$ approximations `q_seq n` of uniform norm `≤ C₀` at geometric radii `γBar ^ n * ρ₀`
(with `M n ≥ c₁ * θ ^ n`, `θ > 1`, `γBar ∈ (0, 1)`), then `q` satisfies both the explicit
pure-base bound and `IsGevreyPowerSeries α q` for `α = Real.log (1 / γBar) / Real.log θ`. -/
theorem isGevreyPowerSeries_of_hasWeightedL1_shrinking
    {ρ₀ γBar θ c₁ C₀ : ℝ} (hρ₀ : 0 < ρ₀) (hγ0 : 0 < γBar) (hγ1 : γBar < 1)
    (hθ : 1 < θ) (hc₁ : 0 < c₁)
    {M : ℕ → ℕ} (hM : ∀ n : ℕ, c₁ * θ ^ n ≤ (M n : ℝ))
    {q : _root_.PowerSeries ℂ} (hq0 : ‖_root_.PowerSeries.coeff 0 q‖ ≤ 1)
    {q_seq : ℕ → _root_.PowerSeries ℂ}
    (hL1 : ∀ n : ℕ, HasWeightedL1 (geomWeight (γBar ^ n * ρ₀)) (q_seq n))
    (hnorm : ∀ n : ℕ, weightedL1Norm (geomWeight (γBar ^ n * ρ₀)) (q_seq n) ≤ C₀)
    (hmatch : ∀ n k : ℕ, k ≤ M n →
      _root_.PowerSeries.coeff k q = _root_.PowerSeries.coeff k (q_seq n)) :
    (∃ C > 0, ∀ k : ℕ,
      ‖_root_.PowerSeries.coeff k q‖ ≤
        C ^ k * Real.exp ((Real.log (1 / γBar) / Real.log θ) * (k : ℝ) * Real.log (k : ℝ))) ∧
      IsGevreyPowerSeries (Real.log (1 / γBar) / Real.log θ) q := by
  have hbound : ∀ n k : ℕ, k ≤ M n →
      ‖_root_.PowerSeries.coeff k q‖ ≤ C₀ * (γBar ^ n * ρ₀)⁻¹ ^ k := by
    intro n k hk
    rw [hmatch n k hk]
    have hw_nn : ∀ j : ℕ, 0 ≤ geomWeight (γBar ^ n * ρ₀) j := fun j ↦ by
      rw [geomWeight_def]; positivity
    have hcoeff := norm_coeff_mul_weight_le hw_nn (hL1 n) k
    rw [geomWeight_def] at hcoeff
    have hpow_pos : 0 < (γBar ^ n * ρ₀) ^ k := pow_pos (mul_pos (pow_pos hγ0 n) hρ₀) k
    calc ‖_root_.PowerSeries.coeff k (q_seq n)‖
        ≤ weightedL1Norm (geomWeight (γBar ^ n * ρ₀)) (q_seq n) / (γBar ^ n * ρ₀) ^ k :=
          (le_div_iff₀ hpow_pos).mpr hcoeff
      _ ≤ C₀ / (γBar ^ n * ρ₀) ^ k := div_le_div_of_nonneg_right (hnorm n) hpow_pos.le
      _ = C₀ * (γBar ^ n * ρ₀)⁻¹ ^ k := by rw [div_eq_mul_inv, inv_pow]
  have hinit : ∀ k ≤ M 0, ‖_root_.PowerSeries.coeff k q‖ ≤ C₀ * ρ₀⁻¹ ^ k := fun k hk ↦ by
    simpa using hbound 0 k hk
  have hstep : ∀ n k : ℕ, M n < k → k ≤ M (n + 1) →
      ‖_root_.PowerSeries.coeff k q‖ ≤ C₀ * (γBar ^ (n + 1) * ρ₀)⁻¹ ^ k :=
    fun n k _ hk ↦ hbound (n + 1) k hk
  have hexp := PaperLib.Asymptotics.exists_pow_exp_mul_log_of_shrinking_radius
    hρ₀ hγ0 hγ1 hθ hc₁ hM hq0 hinit hstep
  have hα : 0 ≤ Real.log (1 / γBar) / Real.log θ :=
    div_nonneg (Real.log_pos (one_lt_one_div hγ0 hγ1)).le (Real.log_pos hθ).le
  refine ⟨hexp, ?_⟩
  rw [isGevreyPowerSeries_iff_pow_exp_mul_log hα hq0]
  exact hexp

/-! ### Univariate positive, sharpness, and super-Gevrey witnesses -/

/-- Positive witness: $\sum_{k \ge 0} (k!)^\alpha X^k$ is a Gevrey-$\alpha$ formal power series
for every $\alpha \in \mathbb{R}$. -/
theorem isGevreyPowerSeries_factorial_rpow (α : ℝ) :
    IsGevreyPowerSeries α
      (_root_.PowerSeries.mk fun k ↦ (((k.factorial : ℝ) ^ α : ℝ) : ℂ)) := by
  rw [isGevreyPowerSeries_iff]
  refine ⟨1, zero_lt_one, 1, zero_lt_one, fun k ↦ ?_⟩
  rw [_root_.PowerSeries.coeff_mk, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k.factorial) α), one_pow, one_mul,
    one_mul]

/-- Sharpness witness: $\sum_{k \ge 0} (k!)^\alpha X^k$ is not Gevrey-$\beta$ for any
$\beta < \alpha$. -/
theorem not_isGevreyPowerSeries_factorial_rpow {α β : ℝ} (hβα : β < α) :
    ¬ IsGevreyPowerSeries β
      (_root_.PowerSeries.mk fun k ↦ (((k.factorial : ℝ) ^ α : ℝ) : ℂ)) := by
  rw [isGevreyPowerSeries_iff]
  rintro ⟨C, hC, A, _, hb⟩
  refine @not_forall_factorial_rpow_le_mul_pow (α - β) C A (sub_pos.mpr hβα) hC fun k ↦ ?_
  have hk := hb k
  rw [_root_.PowerSeries.coeff_mk, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k.factorial) α)] at hk
  have hpos : 0 < (k.factorial : ℝ) ^ β := by positivity
  rw [show α - β = α + (-β) from sub_eq_add_neg α β,
    Real.rpow_add (Nat.cast_pos.mpr k.factorial_pos), Real.rpow_neg (Nat.cast_nonneg _),
    mul_inv_le_iff₀ hpos]
  exact hk

/-- Super-Gevrey witness: $\sum_{k \ge 0} (k!)^k X^k$ fails to be Gevrey-$\alpha$ for every
$\alpha \in \mathbb{R}$. -/
theorem not_isGevreyPowerSeries_factorial_pow (α : ℝ) :
    ¬ IsGevreyPowerSeries α (_root_.PowerSeries.mk fun k ↦ ((k.factorial : ℂ) ^ k)) := by
  rw [isGevreyPowerSeries_iff]
  rintro ⟨C, hC, A, _, hb⟩
  refine @not_forall_factorial_pow_le_mul_pow_factorial_rpow α C A hC fun k ↦ ?_
  have hk := hb k
  simpa [_root_.PowerSeries.coeff_mk] using hk

end PaperLib.PowerSeries

namespace PaperLib.MvPowerSeries

/-! ### Multivariate Gevrey formal power series and homogeneous slice norm -/

/-- A multivariate complex formal power series `f : MvPowerSeries (Fin d) ℂ` is of
*Gevrey order `α`* if there exist $C > 0$ and $A > 0$ such that
`‖coeff m f‖ ≤ C * A ^ (∑ i, m i) * ((∑ i, m i)!) ^ α` for all multi-indices `m : Fin d →₀ ℕ`. -/
@[expose]
def IsGevreyMvPowerSeries {d : ℕ} (α : ℝ) (f : _root_.MvPowerSeries (Fin d) ℂ) : Prop :=
  ∃ C > 0, ∃ A > 0, ∀ m : Fin d →₀ ℕ,
    ‖_root_.MvPowerSeries.coeff m f‖ ≤ C * A ^ (∑ i, m i) * ((∑ i, m i).factorial : ℝ) ^ α

/-- Definitional unfolding of `PaperLib.MvPowerSeries.IsGevreyMvPowerSeries`. -/
lemma isGevreyMvPowerSeries_def {d : ℕ} (α : ℝ) (f : _root_.MvPowerSeries (Fin d) ℂ) :
    IsGevreyMvPowerSeries α f =
      (∃ C > 0, ∃ A > 0, ∀ m : Fin d →₀ ℕ,
        ‖_root_.MvPowerSeries.coeff m f‖ ≤
          C * A ^ (∑ i, m i) * ((∑ i, m i).factorial : ℝ) ^ α) := rfl

/-- Characterization of `PaperLib.MvPowerSeries.IsGevreyMvPowerSeries` by factorial multi-index
growth. -/
@[grind =]
lemma isGevreyMvPowerSeries_iff {d : ℕ} {α : ℝ} {f : _root_.MvPowerSeries (Fin d) ℂ} :
    IsGevreyMvPowerSeries α f ↔
      ∃ C > 0, ∃ A > 0, ∀ m : Fin d →₀ ℕ,
        ‖_root_.MvPowerSeries.coeff m f‖ ≤
          C * A ^ (∑ i, m i) * ((∑ i, m i).factorial : ℝ) ^ α := Iff.rfl

/-- Logarithmic growth characterization of `PaperLib.MvPowerSeries.IsGevreyMvPowerSeries` for
`0 ≤ α`. -/
theorem isGevreyMvPowerSeries_iff_exp_mul_log {d : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {f : _root_.MvPowerSeries (Fin d) ℂ} :
    IsGevreyMvPowerSeries α f ↔
      ∃ C > 0, ∃ A > 0, ∀ m : Fin d →₀ ℕ,
        ‖_root_.MvPowerSeries.coeff m f‖ ≤
          C * A ^ (∑ i, m i) *
            Real.exp (α * ((∑ i, m i : ℕ) : ℝ) * Real.log ((∑ i, m i : ℕ) : ℝ)) := by
  rw [isGevreyMvPowerSeries_iff]
  constructor
  · rintro ⟨C, hC, A, hA, hb⟩
    refine ⟨C, hC, A, hA, fun m ↦ (hb m).trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (PaperLib.Asymptotics.factorial_rpow_le_exp_mul_log (∑ i, m i) hα) (by positivity)
  · rintro ⟨C, hC, A, hA, hb⟩
    refine ⟨C, hC, A * Real.exp α, mul_pos hA (Real.exp_pos α), fun m ↦ (hb m).trans ?_⟩
    calc C * A ^ (∑ i, m i) *
            Real.exp (α * ((∑ i, m i : ℕ) : ℝ) * Real.log ((∑ i, m i : ℕ) : ℝ))
        ≤ C * A ^ (∑ i, m i) * ((Real.exp α) ^ (∑ i, m i) * ((∑ i, m i).factorial : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_left
            (PaperLib.Asymptotics.exp_mul_log_le_exp_pow_mul_factorial_rpow (∑ i, m i) hα)
            (by positivity)
      _ = C * (A * Real.exp α) ^ (∑ i, m i) * ((∑ i, m i).factorial : ℝ) ^ α := by
          rw [mul_pow]; ring

/-- The degree-`n` homogeneous slice supremum norm of `f : MvPowerSeries (Fin d) ℂ`, defined as
the maximum of `‖coeff m f‖` over all `m : Fin d →₀ ℕ` with `∑ i, m i = n` (and `0` if empty). -/
@[expose]
noncomputable def homogSupNorm {d : ℕ} (f : _root_.MvPowerSeries (Fin d) ℂ) (n : ℕ) : ℝ :=
  if h : (Finset.finsuppAntidiag (Finset.univ : Finset (Fin d)) n).Nonempty then
    (Finset.finsuppAntidiag (Finset.univ : Finset (Fin d)) n).sup' h
      fun m ↦ ‖_root_.MvPowerSeries.coeff m f‖
  else 0

/-- Definitional unfolding of `PaperLib.MvPowerSeries.homogSupNorm`. -/
lemma homogSupNorm_def {d : ℕ} (f : _root_.MvPowerSeries (Fin d) ℂ) (n : ℕ) :
    homogSupNorm f n =
      if h : (Finset.finsuppAntidiag (Finset.univ : Finset (Fin d)) n).Nonempty then
        (Finset.finsuppAntidiag (Finset.univ : Finset (Fin d)) n).sup' h
          fun m ↦ ‖_root_.MvPowerSeries.coeff m f‖
      else 0 := rfl

/-- Nonnegativity of `PaperLib.MvPowerSeries.homogSupNorm`. -/
lemma homogSupNorm_nonneg {d : ℕ} (f : _root_.MvPowerSeries (Fin d) ℂ) (n : ℕ) :
    0 ≤ homogSupNorm f n := by
  rw [homogSupNorm_def]
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    exact (norm_nonneg _).trans (Finset.le_sup' (fun m ↦ ‖_root_.MvPowerSeries.coeff m f‖) hm)
  · exact le_rfl

@[simp]
lemma homogSupNorm_zero (d n : ℕ) :
    homogSupNorm (0 : _root_.MvPowerSeries (Fin d) ℂ) n = 0 := by
  rw [homogSupNorm_def]
  split_ifs with h
  · refine le_antisymm (Finset.sup'_le h _ fun _ _ ↦ by simp) ?_
    obtain ⟨m, hm⟩ := h
    exact (norm_nonneg _).trans
      (Finset.le_sup' (fun m ↦ ‖_root_.MvPowerSeries.coeff m (0 : _root_.MvPowerSeries (Fin d) ℂ)‖)
        hm)
  · rfl

@[simp]
lemma homogSupNorm_apply_zero {d : ℕ} (f : _root_.MvPowerSeries (Fin d) ℂ) :
    homogSupNorm f 0 = ‖_root_.MvPowerSeries.constantCoeff f‖ := by
  rw [homogSupNorm_def]
  split_ifs with h
  · simp [Finset.finsuppAntidiag_zero, _root_.MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  · exact (h ⟨0, by simp⟩).elim

/-- Every multi-index coefficient of total degree `n` is bounded by `homogSupNorm f n`. -/
lemma norm_coeff_le_homogSupNorm {d : ℕ} (f : _root_.MvPowerSeries (Fin d) ℂ) {n : ℕ}
    {m : Fin d →₀ ℕ} (hm : ∑ i, m i = n) :
    ‖_root_.MvPowerSeries.coeff m f‖ ≤ homogSupNorm f n := by
  have hmem : m ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin d)) n :=
    Finset.mem_finsuppAntidiag.mpr ⟨hm, Finset.subset_univ _⟩
  rw [homogSupNorm_def]
  split_ifs with h
  · exact Finset.le_sup' (fun m ↦ ‖_root_.MvPowerSeries.coeff m f‖) hmem
  · exact (h ⟨m, hmem⟩).elim

/-- Upper-bound characterization of `homogSupNorm f n ≤ B` for `0 ≤ B`. -/
lemma homogSupNorm_le_iff {d : ℕ} {f : _root_.MvPowerSeries (Fin d) ℂ} {n : ℕ} {B : ℝ}
    (hB : 0 ≤ B) :
    homogSupNorm f n ≤ B ↔
      ∀ m : Fin d →₀ ℕ, ∑ i, m i = n → ‖_root_.MvPowerSeries.coeff m f‖ ≤ B := by
  constructor
  · intro h m hm
    exact (norm_coeff_le_homogSupNorm f hm).trans h
  · intro h
    rw [homogSupNorm_def]
    split_ifs with hne
    · refine Finset.sup'_le hne _ fun m hm ↦ ?_
      exact h m (Finset.mem_finsuppAntidiag.mp hm).1
    · exact hB

/-- Equivalence between `PaperLib.MvPowerSeries.IsGevreyMvPowerSeries` and
`Asymptotics.IsGevreySeries` on the homogeneous slice supremum norm `homogSupNorm`. -/
theorem isGevreyMvPowerSeries_iff_isGevreySeries_homogSupNorm {d : ℕ} {α : ℝ}
    {f : _root_.MvPowerSeries (Fin d) ℂ} :
    IsGevreyMvPowerSeries α f ↔ _root_.Asymptotics.IsGevreySeries α (homogSupNorm f) := by
  rw [isGevreyMvPowerSeries_iff, _root_.Asymptotics.isGevreySeries_iff]
  constructor
  · rintro ⟨C, hC, A, hA, hb⟩
    refine ⟨C, hC, A, hA, fun n ↦ ?_⟩
    rw [Real.norm_of_nonneg (homogSupNorm_nonneg f n), homogSupNorm_le_iff (by positivity)]
    intro m hm
    simpa [hm] using hb m
  · rintro ⟨C, hC, A, hA, hb⟩
    refine ⟨C, hC, A, hA, fun m ↦ ?_⟩
    have hn := hb (∑ i, m i)
    rw [Real.norm_of_nonneg (homogSupNorm_nonneg f _)] at hn
    exact (norm_coeff_le_homogSupNorm f rfl).trans hn

/-- Pure-base $C^n \exp(\alpha n \log n)$ homogeneous-slice characterization of
`PaperLib.MvPowerSeries.IsGevreyMvPowerSeries` for `0 ≤ α` when `‖constantCoeff f‖ ≤ 1`. -/
theorem isGevreyMvPowerSeries_iff_pow_exp_mul_log_of_norm_constantCoeff_le_one {d : ℕ}
    {α : ℝ} (hα : 0 ≤ α) {f : _root_.MvPowerSeries (Fin d) ℂ}
    (hf0 : ‖_root_.MvPowerSeries.constantCoeff f‖ ≤ 1) :
    IsGevreyMvPowerSeries α f ↔
      ∃ C > 0, ∀ n : ℕ, homogSupNorm f n ≤ C ^ n * Real.exp (α * (n : ℝ) * Real.log (n : ℝ)) := by
  have hnorm0 : ‖homogSupNorm f 0‖ ≤ 1 := by simpa using hf0
  rw [isGevreyMvPowerSeries_iff_isGevreySeries_homogSupNorm,
    PaperLib.Asymptotics.isGevreySeries_iff_pow_exp_mul_log hα hnorm0]
  simp only [Real.norm_of_nonneg (homogSupNorm_nonneg f _)]

/-- Pure-base $C^n \exp(\alpha n \log n)$ homogeneous-slice characterization of
`PaperLib.MvPowerSeries.IsGevreyMvPowerSeries` for `0 ≤ α` when `constantCoeff f = 0`. -/
theorem isGevreyMvPowerSeries_iff_pow_exp_mul_log_of_constantCoeff_eq_zero {d : ℕ}
    {α : ℝ} (hα : 0 ≤ α) {f : _root_.MvPowerSeries (Fin d) ℂ}
    (hf0 : _root_.MvPowerSeries.constantCoeff f = 0) :
    IsGevreyMvPowerSeries α f ↔
      ∃ C > 0, ∀ n : ℕ, homogSupNorm f n ≤ C ^ n * Real.exp (α * (n : ℝ) * Real.log (n : ℝ)) :=
  isGevreyMvPowerSeries_iff_pow_exp_mul_log_of_norm_constantCoeff_le_one hα (by simp [hf0])

/-- Monotonicity of `IsGevreyMvPowerSeries` in the Gevrey order `α ≤ β`. -/
theorem IsGevreyMvPowerSeries.mono {d : ℕ} {α β : ℝ} {f : _root_.MvPowerSeries (Fin d) ℂ}
    (hαβ : α ≤ β) (hf : IsGevreyMvPowerSeries α f) : IsGevreyMvPowerSeries β f := by
  rw [isGevreyMvPowerSeries_iff_isGevreySeries_homogSupNorm] at hf ⊢
  exact _root_.Asymptotics.IsGevreySeries.mono hαβ hf

/-- The zero multivariate power series is Gevrey-`α` for every `α : ℝ`. -/
theorem IsGevreyMvPowerSeries.zero (d : ℕ) (α : ℝ) :
    IsGevreyMvPowerSeries α (0 : _root_.MvPowerSeries (Fin d) ℂ) := by
  rw [isGevreyMvPowerSeries_iff_isGevreySeries_homogSupNorm]
  simpa [homogSupNorm_zero] using _root_.Asymptotics.IsGevreySeries.zero (E := ℝ) α

/-- Constant multivariate power series `MvPowerSeries.C c` are Gevrey-`α` for every `α : ℝ`. -/
theorem IsGevreyMvPowerSeries.C {d : ℕ} (α : ℝ) (c : ℂ) :
    IsGevreyMvPowerSeries α (_root_.MvPowerSeries.C c : _root_.MvPowerSeries (Fin d) ℂ) := by
  rw [isGevreyMvPowerSeries_iff]
  refine ⟨‖c‖ + 1, by positivity, 1, zero_lt_one, fun m ↦ ?_⟩
  by_cases hm : m = 0
  · subst hm; simp
  · rw [_root_.MvPowerSeries.coeff_C, ite_eq_right_iff.mpr fun h ↦ (hm h).elim, norm_zero]
    positivity

/-- Coordinate indeterminates `MvPowerSeries.X i` are Gevrey-`α` for every `α : ℝ`. -/
theorem IsGevreyMvPowerSeries.X {d : ℕ} (α : ℝ) (i : Fin d) :
    IsGevreyMvPowerSeries α (_root_.MvPowerSeries.X i : _root_.MvPowerSeries (Fin d) ℂ) := by
  classical
  rw [isGevreyMvPowerSeries_iff]
  refine ⟨1, zero_lt_one, 1, zero_lt_one, fun m ↦ ?_⟩
  rw [_root_.MvPowerSeries.coeff_X]
  split_ifs with hm
  · subst hm; simp
  · simp only [norm_zero, one_pow, mul_one]; positivity

/-- Addition preserves `IsGevreyMvPowerSeries`. -/
theorem IsGevreyMvPowerSeries.add {d : ℕ} {α : ℝ} {f g : _root_.MvPowerSeries (Fin d) ℂ}
    (hf : IsGevreyMvPowerSeries α f) (hg : IsGevreyMvPowerSeries α g) :
    IsGevreyMvPowerSeries α (f + g) := by
  rw [isGevreyMvPowerSeries_iff_isGevreySeries_homogSupNorm] at hf hg ⊢
  obtain ⟨C₁, hC₁, A₁, hA₁, hb₁⟩ := _root_.Asymptotics.isGevreySeries_iff.mp hf
  obtain ⟨C₂, hC₂, A₂, hA₂, hb₂⟩ := _root_.Asymptotics.isGevreySeries_iff.mp hg
  rw [_root_.Asymptotics.isGevreySeries_iff]
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, max A₁ A₂, lt_of_lt_of_le hA₁ (le_max_left _ _), fun n ↦ ?_⟩
  rw [Real.norm_of_nonneg (homogSupNorm_nonneg _ n), homogSupNorm_le_iff (by positivity)]
  intro m hm
  have hm₁ := (norm_coeff_le_homogSupNorm f hm).trans
    (by simpa [Real.norm_of_nonneg (homogSupNorm_nonneg f n)] using hb₁ n)
  have hm₂ := (norm_coeff_le_homogSupNorm g hm).trans
    (by simpa [Real.norm_of_nonneg (homogSupNorm_nonneg g n)] using hb₂ n)
  have hpow₁ : A₁ ^ n ≤ (max A₁ A₂) ^ n := pow_le_pow_left₀ hA₁.le (le_max_left _ _) n
  have hpow₂ : A₂ ^ n ≤ (max A₁ A₂) ^ n := pow_le_pow_left₀ hA₂.le (le_max_right _ _) n
  calc ‖_root_.MvPowerSeries.coeff m (f + g)‖
      ≤ ‖_root_.MvPowerSeries.coeff m f‖ + ‖_root_.MvPowerSeries.coeff m g‖ := by
        rw [map_add]; exact norm_add_le _ _
    _ ≤ C₁ * A₁ ^ n * (n.factorial : ℝ) ^ α + C₂ * A₂ ^ n * (n.factorial : ℝ) ^ α :=
        add_le_add hm₁ hm₂
    _ ≤ C₁ * (max A₁ A₂) ^ n * (n.factorial : ℝ) ^ α +
          C₂ * (max A₁ A₂) ^ n * (n.factorial : ℝ) ^ α := by gcongr
    _ = (C₁ + C₂) * (max A₁ A₂) ^ n * (n.factorial : ℝ) ^ α := by ring

/-- Negation preserves `IsGevreyMvPowerSeries`. -/
theorem IsGevreyMvPowerSeries.neg {d : ℕ} {α : ℝ} {f : _root_.MvPowerSeries (Fin d) ℂ}
    (hf : IsGevreyMvPowerSeries α f) : IsGevreyMvPowerSeries α (-f) := by
  rw [isGevreyMvPowerSeries_iff] at hf ⊢
  obtain ⟨C, hC, A, hA, hb⟩ := hf
  exact ⟨C, hC, A, hA, fun m ↦ by simpa [map_neg, norm_neg] using hb m⟩

/-- Subtraction preserves `IsGevreyMvPowerSeries`. -/
theorem IsGevreyMvPowerSeries.sub {d : ℕ} {α : ℝ} {f g : _root_.MvPowerSeries (Fin d) ℂ}
    (hf : IsGevreyMvPowerSeries α f) (hg : IsGevreyMvPowerSeries α g) :
    IsGevreyMvPowerSeries α (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiplication preserves `IsGevreyMvPowerSeries`. -/
theorem IsGevreyMvPowerSeries.smul {d : ℕ} {α : ℝ} (c : ℂ) {f : _root_.MvPowerSeries (Fin d) ℂ}
    (hf : IsGevreyMvPowerSeries α f) : IsGevreyMvPowerSeries α (c • f) := by
  rw [isGevreyMvPowerSeries_iff] at hf ⊢
  obtain ⟨C, hC, A, hA, hb⟩ := hf
  refine ⟨(‖c‖ + 1) * C, by positivity, A, hA, fun m ↦ ?_⟩
  rw [_root_.MvPowerSeries.coeff_smul, norm_mul]
  calc ‖c‖ * ‖_root_.MvPowerSeries.coeff m f‖
      ≤ (‖c‖ + 1) * (C * A ^ (∑ i, m i) * ((∑ i, m i).factorial : ℝ) ^ α) :=
        mul_le_mul (by linarith) (hb m) (norm_nonneg _) (by positivity)
    _ = (‖c‖ + 1) * C * A ^ (∑ i, m i) * ((∑ i, m i).factorial : ℝ) ^ α := by ring

/-- Formal partial differentiation preserves `IsGevreyMvPowerSeries` for every `α : ℝ`. -/
theorem IsGevreyMvPowerSeries.pderiv {d : ℕ} {α : ℝ} (i : Fin d)
    {f : _root_.MvPowerSeries (Fin d) ℂ} (hf : IsGevreyMvPowerSeries α f) :
    IsGevreyMvPowerSeries α (_root_.MvPowerSeries.pderiv i f) := by
  rw [isGevreyMvPowerSeries_iff] at hf ⊢
  obtain ⟨C, hC, A, hA, hb⟩ := hf
  refine ⟨C * A, mul_pos hC hA, A * (2 : ℝ) ^ max (α + 1) 0, by positivity, fun m ↦ ?_⟩
  set n := ∑ j, m j
  have hsum : ∑ j : Fin d, (m + Finsupp.single i 1 : Fin d →₀ ℕ) j = n + 1 := by
    simp [n, Finset.sum_add_distrib]
  have hmi : ((m i : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    have hle : m i ≤ n := Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
    exact_mod_cast Nat.succ_le_succ hle
  have hbm : ‖_root_.MvPowerSeries.coeff (m + Finsupp.single i 1) f‖ ≤
      C * A ^ (n + 1) * ((n + 1).factorial : ℝ) ^ α := by
    have h0 := hb (m + Finsupp.single i 1)
    rwa [hsum] at h0
  rw [_root_.MvPowerSeries.coeff_pderiv, norm_mul,
    show ‖(m i : ℂ) + 1‖ = (m i : ℝ) + 1 by
      rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]]
  calc ‖_root_.MvPowerSeries.coeff (m + Finsupp.single i 1) f‖ * ((m i : ℝ) + 1)
      ≤ (C * A ^ (n + 1) * ((n + 1).factorial : ℝ) ^ α) * ((n : ℝ) + 1) :=
        mul_le_mul hbm hmi (by positivity) (by positivity)
    _ = C * A ^ (n + 1) * (((n : ℝ) + 1) * ((n + 1).factorial : ℝ) ^ α) := by ring
    _ ≤ C * A ^ (n + 1) * (((2 : ℝ) ^ max (α + 1) 0) ^ n * (n.factorial : ℝ) ^ α) :=
        mul_le_mul_of_nonneg_left (succ_mul_factorial_succ_rpow_le n α) (by positivity)
    _ = (C * A) * (A * (2 : ℝ) ^ max (α + 1) 0) ^ n * (n.factorial : ℝ) ^ α := by
        rw [pow_succ, mul_pow]; ring

private lemma isGevreyMvPowerSeries_renameEquiv_of {d d' : ℕ} {α : ℝ} (e : Fin d ≃ Fin d')
    {f : _root_.MvPowerSeries (Fin d) ℂ} (hf : IsGevreyMvPowerSeries α f) :
    IsGevreyMvPowerSeries α (_root_.MvPowerSeries.renameEquiv ℂ e f) := by
  rw [isGevreyMvPowerSeries_iff] at hf ⊢
  obtain ⟨C, hC, A, hA, hb⟩ := hf
  refine ⟨C, hC, A, hA, fun m ↦ ?_⟩
  let m' : Fin d →₀ ℕ := Finsupp.mapDomain e.symm m
  have heq_m : Finsupp.embDomain e.toEmbedding m' = m := by
    rw [Finsupp.embDomain_eq_mapDomain]
    change Finsupp.mapDomain e (Finsupp.mapDomain e.symm m) = m
    rw [← Finsupp.mapDomain_comp, show (e ∘ e.symm) = id from funext e.apply_symm_apply,
      Finsupp.mapDomain_id]
  have hcoeff : _root_.MvPowerSeries.coeff m (_root_.MvPowerSeries.renameEquiv ℂ e f) =
      _root_.MvPowerSeries.coeff m' f := by
    rw [_root_.MvPowerSeries.renameEquiv_apply]
    nth_rw 1 [← heq_m]
    exact _root_.MvPowerSeries.coeff_embDomain_rename e.toEmbedding f m'
  have hsum : ∑ i : Fin d, m' i = ∑ j : Fin d', m j := by
    calc ∑ i : Fin d, m' i
        = m'.sum (fun _ k ↦ k) := (Finsupp.sum_fintype m' (fun _ k ↦ k) (fun _ ↦ rfl)).symm
      _ = m.sum (fun _ k ↦ k) := Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      _ = ∑ j : Fin d', m j := Finsupp.sum_fintype m (fun _ k ↦ k) (fun _ ↦ rfl)
  rw [hcoeff, ← hsum]
  exact hb m'

/-- Coordinate permutation / reindexing invariance for
`PaperLib.MvPowerSeries.IsGevreyMvPowerSeries`. -/
theorem isGevreyMvPowerSeries_renameEquiv_iff {d d' : ℕ} {α : ℝ} (e : Fin d ≃ Fin d')
    (f : _root_.MvPowerSeries (Fin d) ℂ) :
    IsGevreyMvPowerSeries α (_root_.MvPowerSeries.renameEquiv ℂ e f) ↔
      IsGevreyMvPowerSeries α f := by
  refine ⟨fun h ↦ ?_, isGevreyMvPowerSeries_renameEquiv_of e⟩
  have hback := isGevreyMvPowerSeries_renameEquiv_of e.symm h
  simpa [_root_.MvPowerSeries.renameEquiv_apply] using hback

/-- Coordinate permutation preserves `IsGevreyMvPowerSeries` (dot-notation form). -/
theorem IsGevreyMvPowerSeries.renameEquiv {d d' : ℕ} {α : ℝ} (e : Fin d ≃ Fin d')
    {f : _root_.MvPowerSeries (Fin d) ℂ} (hf : IsGevreyMvPowerSeries α f) :
    IsGevreyMvPowerSeries α (_root_.MvPowerSeries.renameEquiv ℂ e f) :=
  (isGevreyMvPowerSeries_renameEquiv_iff e f).mpr hf

/-! ### Multivariate shrinking-radius KAM criterion -/

/-- Multivariate shrinking-radius KAM criterion: if `f : MvPowerSeries (Fin d) ℂ` has
`‖constantCoeff f‖ ≤ 1` and agrees on total degree `≤ M n` with polydisk $\ell^1$ approximations
`f_seq n` of uniform norm `≤ C₀` at radii `γBar ^ n * ρ₀` (with `M n ≥ c₁ * θ ^ n`, `θ > 1`,
`γBar ∈ (0, 1)`), then `f` satisfies both the pure-base bound on `homogSupNorm f` and
`IsGevreyMvPowerSeries α f` for `α = Real.log (1 / γBar) / Real.log θ`. -/
theorem isGevreyMvPowerSeries_of_hasPolydiskL1_shrinking {d : ℕ}
    {ρ₀ γBar θ c₁ C₀ : ℝ} (hρ₀ : 0 < ρ₀) (hγ0 : 0 < γBar) (hγ1 : γBar < 1)
    (hθ : 1 < θ) (hc₁ : 0 < c₁)
    {M : ℕ → ℕ} (hM : ∀ n : ℕ, c₁ * θ ^ n ≤ (M n : ℝ))
    {f : _root_.MvPowerSeries (Fin d) ℂ} (hf0 : ‖_root_.MvPowerSeries.constantCoeff f‖ ≤ 1)
    {f_seq : ℕ → _root_.MvPowerSeries (Fin d) ℂ}
    (hL1 : ∀ n : ℕ, PaperLib.PowerSeries.HasPolydiskL1 (fun _ : Fin d ↦ γBar ^ n * ρ₀) (f_seq n))
    (hnorm : ∀ n : ℕ,
      PaperLib.PowerSeries.polydiskL1Norm (fun _ : Fin d ↦ γBar ^ n * ρ₀) (f_seq n) ≤ C₀)
    (hmatch : ∀ n : ℕ, ∀ m : Fin d →₀ ℕ, (∑ i, m i) ≤ M n →
      _root_.MvPowerSeries.coeff m f = _root_.MvPowerSeries.coeff m (f_seq n)) :
    (∃ C > 0, ∀ n : ℕ,
      homogSupNorm f n ≤
        C ^ n * Real.exp ((Real.log (1 / γBar) / Real.log θ) * (n : ℝ) * Real.log (n : ℝ))) ∧
      IsGevreyMvPowerSeries (Real.log (1 / γBar) / Real.log θ) f := by
  have hC₀_nn : 0 ≤ C₀ :=
    (PaperLib.PowerSeries.polydiskL1Norm_nonneg
      (fun _ : Fin d ↦ by positivity) (f_seq 0)).trans (hnorm 0)
  have hbound : ∀ n k : ℕ, k ≤ M n →
      homogSupNorm f k ≤ C₀ * (γBar ^ n * ρ₀)⁻¹ ^ k := by
    intro n k hk
    rw [homogSupNorm_le_iff (by positivity)]
    intro m hm
    rw [hmatch n m (hm ▸ hk)]
    have hrad_pos : 0 < γBar ^ n * ρ₀ := mul_pos (pow_pos hγ0 n) hρ₀
    have hcoeff := PaperLib.PowerSeries.norm_coeff_mul_polydiskWeight_le
      (fun _ : Fin d ↦ hrad_pos.le) (hL1 n) m
    have hwt : PaperLib.PowerSeries.polydiskWeight (fun _ : Fin d ↦ γBar ^ n * ρ₀) m =
        (γBar ^ n * ρ₀) ^ k := by
      rw [PaperLib.PowerSeries.polydiskWeight_def, Finset.prod_pow_eq_pow_sum, hm]
    rw [hwt] at hcoeff
    have hpow_pos : 0 < (γBar ^ n * ρ₀) ^ k := pow_pos hrad_pos k
    calc ‖_root_.MvPowerSeries.coeff m (f_seq n)‖
        ≤ PaperLib.PowerSeries.polydiskL1Norm (fun _ : Fin d ↦ γBar ^ n * ρ₀) (f_seq n) /
            (γBar ^ n * ρ₀) ^ k := (le_div_iff₀ hpow_pos).mpr hcoeff
      _ ≤ C₀ / (γBar ^ n * ρ₀) ^ k := div_le_div_of_nonneg_right (hnorm n) hpow_pos.le
      _ = C₀ * (γBar ^ n * ρ₀)⁻¹ ^ k := by rw [div_eq_mul_inv, inv_pow]
  have hu0 : homogSupNorm f 0 ≤ 1 := by simpa using hf0
  have hinit : ∀ k ≤ M 0, homogSupNorm f k ≤ C₀ * ρ₀⁻¹ ^ k := fun k hk ↦ by
    simpa using hbound 0 k hk
  have hstep : ∀ n k : ℕ, M n < k → k ≤ M (n + 1) →
      homogSupNorm f k ≤ C₀ * (γBar ^ (n + 1) * ρ₀)⁻¹ ^ k :=
    fun n k _ hk ↦ hbound (n + 1) k hk
  have hexp := PaperLib.Asymptotics.exists_pow_exp_mul_log_of_shrinking_radius
    hρ₀ hγ0 hγ1 hθ hc₁ hM hu0 hinit hstep
  have hα : 0 ≤ Real.log (1 / γBar) / Real.log θ :=
    div_nonneg (Real.log_pos (one_lt_one_div hγ0 hγ1)).le (Real.log_pos hθ).le
  refine ⟨hexp, ?_⟩
  rw [isGevreyMvPowerSeries_iff_pow_exp_mul_log_of_norm_constantCoeff_le_one hα hf0]
  exact hexp

/-! ### Multivariate positive, sharpness, and super-Gevrey witnesses -/

/-- Positive multivariate witness on `Fin 2`: the series with coefficients
`((∑ i, m i)!) ^ α` is Gevrey-`α` for every `α : ℝ`. -/
theorem isGevreyMvPowerSeries_factorial_rpow (α : ℝ) :
    IsGevreyMvPowerSeries α
      ((fun m : Fin 2 →₀ ℕ ↦ (((∑ i, m i).factorial : ℝ) ^ α : ℝ) :
        (Fin 2 →₀ ℕ) → ℂ) : _root_.MvPowerSeries (Fin 2) ℂ) := by
  refine ⟨1, zero_lt_one, 1, zero_lt_one, fun m ↦ ?_⟩
  change ‖((((∑ i, m i).factorial : ℝ) ^ α : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) α), one_pow, one_mul, one_mul]

/-- Sharpness multivariate witness on `Fin 2`: the series with coefficients
`((∑ i, m i)!) ^ α` is not Gevrey-`β` for any `β < α`. -/
theorem not_isGevreyMvPowerSeries_factorial_rpow {α β : ℝ} (hβα : β < α) :
    ¬ IsGevreyMvPowerSeries β
      ((fun m : Fin 2 →₀ ℕ ↦ (((∑ i, m i).factorial : ℝ) ^ α : ℝ) :
        (Fin 2 →₀ ℕ) → ℂ) : _root_.MvPowerSeries (Fin 2) ℂ) := by
  rintro ⟨C, hC, A, _, hb⟩
  refine @not_forall_factorial_rpow_le_mul_pow (α - β) C A (sub_pos.mpr hβα) hC fun k ↦ ?_
  have hsum0 : ∑ i : Fin 2, (Finsupp.single (0 : Fin 2) k) i = k := by simp
  have hk : ‖((((∑ i, (Finsupp.single (0 : Fin 2) k) i).factorial : ℝ) ^ α : ℝ) : ℂ)‖ ≤
      C * A ^ (∑ i, (Finsupp.single (0 : Fin 2) k) i) *
        ((∑ i, (Finsupp.single (0 : Fin 2) k) i).factorial : ℝ) ^ β :=
    hb (Finsupp.single (0 : Fin 2) k)
  rw [hsum0, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k.factorial) α)] at hk
  have hpos : 0 < (k.factorial : ℝ) ^ β := by positivity
  rw [show α - β = α + (-β) from sub_eq_add_neg α β,
    Real.rpow_add (Nat.cast_pos.mpr k.factorial_pos), Real.rpow_neg (Nat.cast_nonneg _),
    mul_inv_le_iff₀ hpos]
  exact hk

/-- Super-Gevrey multivariate witness on `Fin 2`: the series with coefficients
`((∑ i, m i)!) ^ (∑ i, m i)` fails to be Gevrey-`α` for every `α : ℝ`. -/
theorem not_isGevreyMvPowerSeries_factorial_pow (α : ℝ) :
    ¬ IsGevreyMvPowerSeries α
      ((fun m : Fin 2 →₀ ℕ ↦ ((∑ i, m i).factorial : ℂ) ^ (∑ i, m i)) :
        _root_.MvPowerSeries (Fin 2) ℂ) := by
  rintro ⟨C, hC, A, _, hb⟩
  refine @not_forall_factorial_pow_le_mul_pow_factorial_rpow α C A hC fun k ↦ ?_
  have hsum0 : ∑ i : Fin 2, (Finsupp.single (0 : Fin 2) k) i = k := by simp
  have hk : ‖((∑ i, (Finsupp.single (0 : Fin 2) k) i).factorial : ℂ) ^
        (∑ i, (Finsupp.single (0 : Fin 2) k) i)‖ ≤
      C * A ^ (∑ i, (Finsupp.single (0 : Fin 2) k) i) *
        ((∑ i, (Finsupp.single (0 : Fin 2) k) i).factorial : ℝ) ^ α :=
    hb (Finsupp.single (0 : Fin 2) k)
  rw [hsum0] at hk
  simpa using hk

end PaperLib.MvPowerSeries
