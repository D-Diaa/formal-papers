module

public import PaperLib.NumberTheory.BracketingCover.NonEqGrid

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Certification Criteria and Exact Evaluations for $\kappa(\delta, 2)$

Algebraic (radical and rational-power) and elementary analytic certification criteria for the
two-dimensional non-equidistant grid stopping index $\kappa(\delta, 2)$, together with exact
evaluations of $\kappa(1/N, 2)$ for $N = 2, \dots, 20$ and exact stopping indices and grid-cover
cardinalities $|\mathcal{G}_\delta| = (\kappa(\delta, 2) + 1)^2$ at all eight benchmark scales of
Gnewuch (2008): $\delta \in \{0.25, 0.1, 0.05, 0.01, 0.005, 0.001, 0.0005, 0.0001\}$.

## Main declarations

* `nonEqGridSeq_two_sub_mul_sqrt_pow`, `nonEqGridSeq_two_le_iff_sqrt`,
  `nonEqGridSeq_two_le_iff_pow`, `nonEqGridSeq_two_inv_even_le_iff`,
  `nonEqGridSeq_two_inv_odd_le_iff`, `nonEqGridKappa_two_eq_of_pow_bounds`: radical identity,
  square-root and rational-power threshold equivalences, integer specializations for $\delta = 1/N$,
  and polynomial-power certification criterion for $\kappa(\delta, 2) = m$.
* `nonEqGridKappa2Real`, `nonEqGridKappaArg_two_eq`, `nonEqGridKappa_two_eq_ceil_real`,
  `nonEqGridKappa_two_eq_iff_real`: closed form
  $F(\delta) = 2 \ln(1 + \sqrt{1 - \delta}) / (-\ln(1 - \delta))$.
* `kappa2ULo`, `kappa2UHi`, `kappa2Lower`, `kappa2Upper`,
  `kappa2Lower_lt_nonEqGridKappa2Real`, `nonEqGridKappa2Real_lt_kappa2Upper`,
  `nonEqGridKappa_two_eq_of_rational_bounds`, `card_nonEqGridCells_two_eq_of_kappa_eq`: certified
  degree-3 rational brackets $F_{\mathrm{lo}}(\delta) < F(\delta) < F_{\mathrm{hi}}(\delta)$ on
  $(0, 1/2]$.
* `nonEqGridKappa_two_inv_2` through `nonEqGridKappa_two_inv_20`: exact values of $\kappa(1/N, 2)$
  for $N = 2, \dots, 20$ certified via `nonEqGridKappa_two_eq_of_pow_bounds`.
* `nonEqGridKappa_two_0_25` through `nonEqGridKappa_two_0_0001` and
  `card_nonEqGridCells_two_0_25` through `card_nonEqGridCells_two_0_0001`: exact stopping indices
  and cell-cover cardinalities at all eight Section 6 benchmark scales.
-/

@[expose] public section

open Real

namespace NumberTheory.BracketingCover

/-! ### 1. Radical Identity and Rational-Power Criterion -/

section PowerCriterion
/-- Radical identity $(x_i(\delta, 2) - \delta) (\sqrt{1 - \delta})^i =
\sqrt{1 - \delta} \bigl((\sqrt{1 - \delta})^i (1 + \sqrt{1 - \delta}) - 1\bigr)$ for
$\delta \le 1$. -/
theorem nonEqGridSeq_two_sub_mul_sqrt_pow {δ : ℝ} (hδ1 : δ ≤ 1) (i : ℕ) :
    (nonEqGridSeq δ 2 i - δ) * (Real.sqrt (1 - δ)) ^ i =
      Real.sqrt (1 - δ) * ((Real.sqrt (1 - δ)) ^ i * (1 + Real.sqrt (1 - δ)) - 1) := by
  set s : ℝ := Real.sqrt (1 - δ)
  have hs2 : s ^ 2 = 1 - δ := Real.sq_sqrt (sub_nonneg.mpr hδ1)
  have hδ_eq : δ = 1 - s ^ 2 := by linarith
  by_cases h1 : δ = 1
  · subst h1; have hs0 : s = 0 := by simp [s]
    cases i <;> simp [hs0]
  · have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr (lt_of_le_of_ne hδ1 h1))
    induction i with
    | zero => rw [nonEqGridSeq_zero, pow_zero, mul_one, one_mul, hδ_eq]; ring
    | succ k ih =>
      rw [nonEqGridSeq_two_succ_eq hδ1 k]
      have hdiv : ((nonEqGridSeq δ 2 k - δ) / s - δ) * s ^ (k + 1) =
          (nonEqGridSeq δ 2 k - δ) * s ^ k - δ * s ^ (k + 1) := by
        rw [pow_succ]; field_simp [hs_pos.ne']
      rw [hdiv, ih, hδ_eq, pow_succ]; ring

/-- Square-root threshold equivalence: $x_i(\delta, 2) \le \delta \iff
(\sqrt{1 - \delta})^i (1 + \sqrt{1 - \delta}) \le 1$ for $\delta < 1$. -/
theorem nonEqGridSeq_two_le_iff_sqrt {δ : ℝ} (hδ1 : δ < 1) (i : ℕ) :
    nonEqGridSeq δ 2 i ≤ δ ↔ (Real.sqrt (1 - δ)) ^ i * (1 + Real.sqrt (1 - δ)) ≤ 1 := by
  set s : ℝ := Real.sqrt (1 - δ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hδ1)
  have hpow_pos : 0 < s ^ i := pow_pos hs_pos i
  have hid := nonEqGridSeq_two_sub_mul_sqrt_pow hδ1.le i
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hle := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hpow_pos.le
    rw [hid] at hle; linarith [nonpos_of_mul_nonpos_right hle hs_pos]
  · have hle := mul_nonpos_of_nonneg_of_nonpos hs_pos.le (sub_nonpos.mpr h)
    rw [← hid] at hle; linarith [nonpos_of_mul_nonpos_left hle hpow_pos]

private lemma pow_mul_sqrt_le_iff_pow_le {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (m : ℕ) :
    r ^ m * Real.sqrt r ≤ c ↔ r ^ (2 * m + 1) ≤ c ^ 2 := by
  have hs2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr
  have hsq_eq : (r ^ m * Real.sqrt r) ^ 2 = r ^ (2 * m + 1) := by
    calc (r ^ m * Real.sqrt r) ^ 2 = r ^ m * r ^ m * Real.sqrt r ^ 2 := by ring
      _ = r ^ (2 * m + 1) := by rw [← pow_add, hs2, ← pow_succ, show m + m = 2 * m by omega]
  refine ⟨fun h ↦ ?_, fun h ↦ le_of_sq_le_sq (hsq_eq.symm ▸ h) hc⟩
  rw [← hsq_eq]; exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg hr m) (Real.sqrt_nonneg r)) h 2

/-- Rational-power threshold equivalence for $\delta \in (0, 1)$ and $i \in \mathbb{N}$:
$x_i(\delta, 2) \le \delta \iff (1 - \delta)^{2 \lfloor i / 2 \rfloor + 1} \le
(1 - (1 - \delta)^{\lceil i / 2 \rceil})^2$. -/
theorem nonEqGridSeq_two_le_iff_pow {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : ℕ) :
    nonEqGridSeq δ 2 i ≤ δ ↔
      (1 - δ) ^ (2 * (i / 2) + 1) ≤ (1 - (1 - δ) ^ ((i + 1) / 2)) ^ 2 := by
  rw [nonEqGridSeq_two_le_iff_sqrt hδ1 i]
  set r : ℝ := 1 - δ
  have hr0 : 0 < r := sub_pos.mpr hδ1
  have hr1 : r < 1 := by linarith
  have hs2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0.le
  rcases Nat.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show (m + m) / 2 = m by omega, show (m + m + 1) / 2 = m by omega,
      show Real.sqrt r ^ (m + m) = r ^ m by rw [show m + m = 2 * m by omega, pow_mul, hs2],
      show r ^ m * (1 + Real.sqrt r) ≤ 1 ↔ r ^ m * Real.sqrt r ≤ 1 - r ^ m by
        constructor <;> intro h <;> linarith]
    exact pow_mul_sqrt_le_iff_pow_le hr0.le (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)) m
  · have hsm : Real.sqrt r ^ (2 * m + 1) * (1 + Real.sqrt r) =
        r ^ m * Real.sqrt r + r ^ (m + 1) := by
      rw [pow_succ, pow_mul, hs2]
      calc r ^ m * Real.sqrt r * (1 + Real.sqrt r)
          = r ^ m * Real.sqrt r + r ^ m * Real.sqrt r ^ 2 := by ring
        _ = r ^ m * Real.sqrt r + r ^ (m + 1) := by rw [hs2, ← pow_succ]
    rw [show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega, hsm,
      show r ^ m * Real.sqrt r + r ^ (m + 1) ≤ 1 ↔ r ^ m * Real.sqrt r ≤ 1 - r ^ (m + 1) by
        constructor <;> intro h <;> linarith]
    exact pow_mul_sqrt_le_iff_pow_le hr0.le (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)) m

/-- Rational-power certification criterion for $\kappa(\delta, 2) = m$. -/
theorem nonEqGridKappa_two_eq_of_pow_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {m : ℕ}
    (hm : 1 ≤ m)
    (hlo : (1 - (1 - δ) ^ (m / 2)) ^ 2 < (1 - δ) ^ (2 * ((m - 1) / 2) + 1))
    (hhi : (1 - δ) ^ (2 * (m / 2) + 1) ≤ (1 - (1 - δ) ^ ((m + 1) / 2)) ^ 2) :
    nonEqGridKappa δ 2 = m := by
  refine nonEqGridKappa_eq_of_bounds (by omega) hδ0 hδ1 hm ?_ ?_
  · rw [← not_le, nonEqGridSeq_two_le_iff_pow hδ0 hδ1 (m - 1), show m - 1 + 1 = m by omega]
    exact hlo.not_ge
  · exact (nonEqGridSeq_two_le_iff_pow hδ0 hδ1 m).mpr hhi

private lemma one_sub_inv_eq_cast_sub_div {N : ℕ} (hN : 2 ≤ N) :
    1 - (1 : ℝ) / N = ((N - 1 : ℕ) : ℝ) / N := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; field_simp [hN_pos.ne']

/-- Integer criterion for $\delta = 1/N$ at even index $i = 2m$:
$x_{2m}(1/N, 2) \le 1/N \iff (N - 1)^{2m + 1} \le N (N^m - (N - 1)^m)^2$. -/
theorem nonEqGridSeq_two_inv_even_le_iff {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    nonEqGridSeq (1 / (N : ℝ)) 2 (2 * m) ≤ 1 / (N : ℝ) ↔
      (N - 1) ^ (2 * m + 1) ≤ N * (N ^ m - (N - 1) ^ m) ^ 2 := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hδ1 : (1 / (N : ℝ)) < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast (by omega : 1 < N))
  rw [nonEqGridSeq_two_le_iff_pow (by positivity) hδ1 (2 * m),
    show 2 * m / 2 = m by omega, show (2 * m + 1) / 2 = m by omega,
    one_sub_inv_eq_cast_sub_div hN, div_pow, div_pow]
  have hrhs : (1 - ((N - 1 : ℕ) : ℝ) ^ m / (N : ℝ) ^ m) ^ 2 =
      ((N : ℝ) * (((N : ℝ) ^ m - ((N - 1 : ℕ) : ℝ) ^ m) ^ 2)) / (N : ℝ) ^ (2 * m + 1) := by
    rw [show (N : ℝ) ^ (2 * m + 1) = (N : ℝ) * ((N : ℝ) ^ m) ^ 2 by
      rw [pow_succ, ← pow_mul, show m * 2 = 2 * m by omega]; ring]
    field_simp [hN_pos.ne']
  rw [hrhs, div_le_div_iff_of_pos_right (pow_pos hN_pos _)]
  have hcast : (N : ℝ) ^ m - ((N - 1 : ℕ) : ℝ) ^ m = ((N ^ m - (N - 1) ^ m : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le N 1) m)]; push_cast; rfl
  rw [hcast]; exact_mod_cast Iff.rfl

/-- Integer criterion for $\delta = 1/N$ at odd index $i = 2m + 1$:
$x_{2m + 1}(1/N, 2) \le 1/N \iff N (N - 1)^{2m + 1} \le (N^{m + 1} - (N - 1)^{m + 1})^2$. -/
theorem nonEqGridSeq_two_inv_odd_le_iff {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    nonEqGridSeq (1 / (N : ℝ)) 2 (2 * m + 1) ≤ 1 / (N : ℝ) ↔
      N * (N - 1) ^ (2 * m + 1) ≤ (N ^ (m + 1) - (N - 1) ^ (m + 1)) ^ 2 := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hδ1 : (1 / (N : ℝ)) < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast (by omega : 1 < N))
  rw [nonEqGridSeq_two_le_iff_pow (by positivity) hδ1 (2 * m + 1),
    show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
    one_sub_inv_eq_cast_sub_div hN, div_pow, div_pow]
  have hlhs : ((N - 1 : ℕ) : ℝ) ^ (2 * m + 1) / (N : ℝ) ^ (2 * m + 1) =
      ((N : ℝ) * ((N - 1 : ℕ) : ℝ) ^ (2 * m + 1)) / (N : ℝ) ^ (2 * m + 2) := by
    rw [show (N : ℝ) ^ (2 * m + 2) = (N : ℝ) * (N : ℝ) ^ (2 * m + 1) by
      rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ]; ring]
    field_simp [hN_pos.ne']
  have hrhs : (1 - ((N - 1 : ℕ) : ℝ) ^ (m + 1) / (N : ℝ) ^ (m + 1)) ^ 2 =
      (((N : ℝ) ^ (m + 1) - ((N - 1 : ℕ) : ℝ) ^ (m + 1)) ^ 2) / (N : ℝ) ^ (2 * m + 2) := by
    rw [show (N : ℝ) ^ (2 * m + 2) = ((N : ℝ) ^ (m + 1)) ^ 2 by
      rw [← pow_mul, show (m + 1) * 2 = 2 * m + 2 by omega]]
    field_simp [hN_pos.ne']
  rw [hlhs, hrhs, div_le_div_iff_of_pos_right (pow_pos hN_pos _)]
  have hcast : (N : ℝ) ^ (m + 1) - ((N - 1 : ℕ) : ℝ) ^ (m + 1) =
      ((N ^ (m + 1) - (N - 1) ^ (m + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le N 1) _)]; push_cast; rfl
  rw [hcast]; exact_mod_cast Iff.rfl
end PowerCriterion

/-! ### 2. Logarithmic Identity and Rational Analytic Bracket -/

section RationalCriterion
/-- Simplified 2D stopping-index function
$F(\delta) := 2 \ln(1 + \sqrt{1 - \delta}) / (-\ln(1 - \delta))$. -/
noncomputable def nonEqGridKappa2Real (δ : ℝ) : ℝ :=
  2 * Real.log (1 + Real.sqrt (1 - δ)) / (-Real.log (1 - δ))

theorem nonEqGridKappa2Real_def (δ : ℝ) :
    nonEqGridKappa2Real δ = 2 * Real.log (1 + Real.sqrt (1 - δ)) / (-Real.log (1 - δ)) := rfl

/-- For $\delta \in (0, 1)$, `nonEqGridKappaArg δ 2 = nonEqGridKappa2Real δ`. -/
theorem nonEqGridKappaArg_two_eq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    nonEqGridKappaArg δ 2 = nonEqGridKappa2Real δ := by
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ1
  have h1ps : 0 < 1 + Real.sqrt (1 - δ) := by linarith [Real.sqrt_pos.mpr hpos]
  have hdiff_eq : 1 - (1 - δ) ^ (1 / (2 : ℝ)) = δ / (1 + Real.sqrt (1 - δ)) := by
    rw [← Real.sqrt_eq_rpow, eq_div_iff h1ps.ne']
    nlinarith [Real.sq_sqrt hpos.le]
  have hlog_ne : Real.log (1 - δ) ≠ 0 := (Real.log_neg hpos (by linarith)).ne
  rw [nonEqGridKappaArg_def, nonEqGridKappa2Real_def]
  norm_num only
  rw [hdiff_eq, Real.log_div hδ0.ne' h1ps.ne']
  field_simp [hlog_ne]; ring

/-- Ceiling formula $\kappa(\delta, 2) = \lceil F(\delta) \rceil$ for $\delta \in (0, 1)$. -/
theorem nonEqGridKappa_two_eq_ceil_real {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    nonEqGridKappa δ 2 = ⌈nonEqGridKappa2Real δ⌉₊ := by
  rw [nonEqGridKappa_def, nonEqGridKappaArg_two_eq hδ0 hδ1]

/-- Exact characterization $\kappa(\delta, 2) = m \iff m - 1 < F(\delta) \le m$ for $m \ge 1$. -/
theorem nonEqGridKappa_two_eq_iff_real {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {m : ℕ} (hm : 1 ≤ m) :
    nonEqGridKappa δ 2 = m ↔ (m - 1 : ℝ) < nonEqGridKappa2Real δ ∧ nonEqGridKappa2Real δ ≤ m := by
  rw [nonEqGridKappa_two_eq_ceil_real hδ0 hδ1, Nat.ceil_eq_iff (by omega : m ≠ 0)]
  push_cast [Nat.cast_sub hm]; exact Iff.rfl

/-- Rational lower proxy $u_{\mathrm{lo}}(\delta) = \delta / 4 + \delta^2 / 16$. -/
noncomputable def kappa2ULo (δ : ℝ) : ℝ := δ / 4 + δ ^ 2 / 16

theorem kappa2ULo_def (δ : ℝ) : kappa2ULo δ = δ / 4 + δ ^ 2 / 16 := rfl

@[simp, grind =] theorem kappa2ULo_zero : kappa2ULo 0 = 0 := by simp [kappa2ULo_def]

/-- Rational upper proxy $u_{\mathrm{hi}}(\delta) = \delta / 4 + \delta^2 / 16 + \delta^3 / 20$. -/
noncomputable def kappa2UHi (δ : ℝ) : ℝ := δ / 4 + δ ^ 2 / 16 + δ ^ 3 / 20

theorem kappa2UHi_def (δ : ℝ) : kappa2UHi δ = δ / 4 + δ ^ 2 / 16 + δ ^ 3 / 20 := rfl

@[simp, grind =] theorem kappa2UHi_zero : kappa2UHi 0 = 0 := by simp [kappa2UHi_def]

/-- Certified rational lower bound $F_{\mathrm{lo}}(\delta)$ for $F(\delta)$ on $(0, 1/2]$. -/
noncomputable def kappa2Lower (δ : ℝ) : ℝ :=
  2 * ((693147179 / 1000000000 : ℝ) - kappa2UHi δ - kappa2UHi δ ^ 2 / 2 -
      kappa2UHi δ ^ 3 / (3 * (1 - kappa2UHi δ))) /
    (δ + δ ^ 2 / 2 + δ ^ 3 / (3 * (1 - δ)))

theorem kappa2Lower_def (δ : ℝ) :
    kappa2Lower δ =
      2 * ((693147179 / 1000000000 : ℝ) - kappa2UHi δ - kappa2UHi δ ^ 2 / 2 -
          kappa2UHi δ ^ 3 / (3 * (1 - kappa2UHi δ))) /
        (δ + δ ^ 2 / 2 + δ ^ 3 / (3 * (1 - δ))) := rfl

/-- Certified rational upper bound $F_{\mathrm{hi}}(\delta)$ for $F(\delta)$ on $(0, 1/2]$. -/
noncomputable def kappa2Upper (δ : ℝ) : ℝ :=
  2 * ((693147181 / 1000000000 : ℝ) - kappa2ULo δ - kappa2ULo δ ^ 2 / 2) /
    (δ + δ ^ 2 / 2 + δ ^ 3 / 3)

theorem kappa2Upper_def (δ : ℝ) :
    kappa2Upper δ =
      2 * ((693147181 / 1000000000 : ℝ) - kappa2ULo δ - kappa2ULo δ ^ 2 / 2) /
        (δ + δ ^ 2 / 2 + δ ^ 3 / 3) := rfl

private lemma lt_of_hasDerivAt_pos {f f' : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hderiv : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) t, 0 < f' x) : f 0 < f t :=
  (strictMonoOn_of_deriv_pos (convex_Icc 0 t)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ by
      rw [interior_Icc] at hx
      rw [(hderiv x (Set.Ioo_subset_Icc_self hx)).deriv]; exact hpos x hx))
    ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht

private lemma cubic_lt_neg_log_one_sub {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t + t ^ 2 / 2 + t ^ 3 / 3 < -Real.log (1 - t) := by
  have h := lt_of_hasDerivAt_pos (f := fun x ↦ -Real.log (1 - x) - (x + x ^ 2 / 2 + x ^ 3 / 3))
    (f' := fun x ↦ x ^ 3 / (1 - x)) ht0
    (fun x hx ↦ by
      have h1 : 1 - x ≠ 0 := by linarith [hx.2]
      have hlog : HasDerivAt (fun s ↦ -Real.log (1 - s)) (1 / (1 - x)) x := by
        convert (((hasDerivAt_id' x).const_sub 1).log h1).neg using 1; field_simp [h1]
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) x x := by
        convert (hasDerivAt_pow 2 x).div_const (2 : ℝ) using 1; ring
      have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (x ^ 2) x := by
        convert (hasDerivAt_pow 3 x).div_const (3 : ℝ) using 1; ring
      convert hlog.sub (((hasDerivAt_id' x).add h2).add h3) using 1; field_simp [h1]; ring)
    (fun x hx ↦ div_pos (pow_pos hx.1 3) (by linarith [hx.2]))
  simp only [sub_zero, Real.log_one, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero, sub_self] at h
  linarith

private lemma neg_log_one_sub_lt_cubic_div {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    -Real.log (1 - t) < t + t ^ 2 / 2 + t ^ 3 / (3 * (1 - t)) := by
  have h := lt_of_hasDerivAt_pos
    (f := fun x ↦ (x + x ^ 2 / 2 + x ^ 3 / (3 * (1 - x))) + Real.log (1 - x))
    (f' := fun x ↦ x ^ 3 / (3 * (1 - x) ^ 2)) ht0
    (fun x hx ↦ by
      have h1 : 1 - x ≠ 0 := by linarith [hx.2]
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) x x := by
        convert (hasDerivAt_pow 2 x).div_const (2 : ℝ) using 1; ring
      have hden : HasDerivAt (fun s : ℝ ↦ 3 * (1 - s)) (-3) x := by
        convert ((hasDerivAt_id' x).const_sub 1).const_mul (3 : ℝ) using 1; ring
      have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / (3 * (1 - s)))
          ((3 * x ^ 2 * (3 * (1 - x)) - x ^ 3 * (-3)) / (3 * (1 - x)) ^ 2) x := by
        simpa [Pi.div_def] using (hasDerivAt_pow 3 x).div hden (mul_ne_zero (by norm_num) h1)
      have hlog : HasDerivAt (fun s ↦ Real.log (1 - s)) (-1 / (1 - x)) x := by
        simpa [neg_div] using ((hasDerivAt_id' x).const_sub 1).log h1
      convert (((hasDerivAt_id' x).add h2).add h3).add hlog using 1; field_simp [h1]; ring)
    (fun x hx ↦ div_pos (pow_pos hx.1 3) (mul_pos (by norm_num) (pow_pos (by linarith [hx.2]) 2)))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero, sub_zero,
    Real.log_one] at h
  linarith

private lemma sqrt_one_sub_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    1 - δ / 2 - δ ^ 2 / 8 - δ ^ 3 / 10 < Real.sqrt (1 - δ) ∧
      Real.sqrt (1 - δ) < 1 - δ / 2 - δ ^ 2 / 8 := by
  have hhi_sq : 1 - δ < (1 - δ / 2 - δ ^ 2 / 8) ^ 2 := by
    have : (1 - δ / 2 - δ ^ 2 / 8) ^ 2 - (1 - δ) = δ ^ 3 / 8 + δ ^ 4 / 64 := by ring
    nlinarith [pow_pos hδ0 3, pow_pos hδ0 4]
  have hlo_sq : (1 - δ / 2 - δ ^ 2 / 8 - δ ^ 3 / 10) ^ 2 < 1 - δ := by
    have hid : (1 - δ / 2 - δ ^ 2 / 8 - δ ^ 3 / 10) ^ 2 - (1 - δ) =
        δ ^ 3 * (-3 / 40 + 37 / 320 * δ + 1 / 40 * δ ^ 2 + 1 / 100 * δ ^ 3) := by ring
    have hd2 : δ ^ 2 ≤ 1 / 4 := by nlinarith
    have hd3 : δ ^ 3 ≤ 1 / 8 := by nlinarith
    have hmul : δ ^ 3 * (-3 / 40 + 37 / 320 * δ + 1 / 40 * δ ^ 2 + 1 / 100 * δ ^ 3) < 0 :=
      mul_neg_of_pos_of_neg (pow_pos hδ0 3) (by linarith)
    linarith
  refine ⟨?_, (Real.sqrt_lt' (by nlinarith)).mpr hhi_sq⟩
  by_cases hnn : 0 ≤ 1 - δ / 2 - δ ^ 2 / 8 - δ ^ 3 / 10
  · exact Real.lt_sqrt_of_sq_lt hlo_sq
  · linarith [Real.sqrt_pos.mpr (show 0 < 1 - δ by linarith)]

/-- Certified strict lower bound `kappa2Lower δ < nonEqGridKappa2Real δ` on $(0, 1/2]$. -/
theorem kappa2Lower_lt_nonEqGridKappa2Real {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    kappa2Lower δ < nonEqGridKappa2Real δ := by
  have hlt1 : δ < 1 := by linarith
  have hsb := sqrt_one_sub_bounds hδ0 hδ1
  let u : ℝ := (1 - Real.sqrt (1 - δ)) / 2
  have hu_pos : 0 < u := by dsimp only [u]; nlinarith [hsb.2, sq_nonneg δ]
  have hu_lt : u < kappa2UHi δ := by rw [kappa2UHi_def]; dsimp only [u]; linarith [hsb.1]
  have huh_le : kappa2UHi δ ≤ 47 / 320 := by
    rw [kappa2UHi_def]; have : δ ^ 2 ≤ 1 / 4 := by nlinarith
    have : δ ^ 3 ≤ 1 / 8 := by nlinarith
    linarith
  have huh_pos : 0 < kappa2UHi δ := hu_pos.trans hu_lt
  have hL : (693147179 / 1000000000 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlogu := neg_log_one_sub_lt_cubic_div hu_pos (by linarith)
  have hmono : u + u ^ 2 / 2 + u ^ 3 / (3 * (1 - u)) <
      kappa2UHi δ + kappa2UHi δ ^ 2 / 2 + kappa2UHi δ ^ 3 / (3 * (1 - kappa2UHi δ)) := by
    have hsq : u ^ 2 < kappa2UHi δ ^ 2 := by nlinarith
    have hdiv : u ^ 3 / (3 * (1 - u)) ≤ kappa2UHi δ ^ 3 / (3 * (1 - kappa2UHi δ)) :=
      div_le_div₀ (pow_nonneg huh_pos.le 3) (pow_le_pow_left₀ hu_pos.le hu_lt.le 3)
        (by linarith) (by linarith)
    linarith
  have h1ps : 1 + Real.sqrt (1 - δ) = 2 * (1 - u) := by dsimp only [u]; ring
  have hnum_lt : (693147179 / 1000000000 : ℝ) - kappa2UHi δ - kappa2UHi δ ^ 2 / 2 -
      kappa2UHi δ ^ 3 / (3 * (1 - kappa2UHi δ)) < Real.log (1 + Real.sqrt (1 - δ)) := by
    rw [h1ps, Real.log_mul (by norm_num) (by linarith : 1 - u ≠ 0)]; linarith
  have hnum_pos : 0 < Real.log (1 + Real.sqrt (1 - δ)) :=
    Real.log_pos (by linarith [Real.sqrt_pos.mpr (sub_pos.mpr hlt1)])
  have hden_lt := neg_log_one_sub_lt_cubic_div hδ0 hlt1
  have hden_pos : 0 < -Real.log (1 - δ) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hden_hi_pos : 0 < δ + δ ^ 2 / 2 + δ ^ 3 / (3 * (1 - δ)) := hden_pos.trans hden_lt
  rw [kappa2Lower_def, nonEqGridKappa2Real_def]
  calc _ < 2 * Real.log (1 + Real.sqrt (1 - δ)) / (δ + δ ^ 2 / 2 + δ ^ 3 / (3 * (1 - δ))) :=
        div_lt_div_of_pos_right (by linarith) hden_hi_pos
    _ ≤ 2 * Real.log (1 + Real.sqrt (1 - δ)) / (-Real.log (1 - δ)) :=
        div_le_div_of_nonneg_left (by linarith) hden_pos hden_lt.le

/-- Certified strict upper bound `nonEqGridKappa2Real δ < kappa2Upper δ` on $(0, 1/2]$. -/
theorem nonEqGridKappa2Real_lt_kappa2Upper {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    nonEqGridKappa2Real δ < kappa2Upper δ := by
  have hlt1 : δ < 1 := by linarith
  have hsb := sqrt_one_sub_bounds hδ0 hδ1
  let u : ℝ := (1 - Real.sqrt (1 - δ)) / 2
  have hu_gt : kappa2ULo δ < u := by rw [kappa2ULo_def]; dsimp only [u]; linarith [hsb.2]
  have hulo_pos : 0 < kappa2ULo δ := by rw [kappa2ULo_def]; positivity
  have hu_pos : 0 < u := hulo_pos.trans hu_gt
  have hu_lt1 : u < 1 := by dsimp only [u]; linarith [Real.sqrt_nonneg (1 - δ)]
  have hU : Real.log 2 < (693147181 / 1000000000 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlogu := cubic_lt_neg_log_one_sub hu_pos hu_lt1
  have h1ps : 1 + Real.sqrt (1 - δ) = 2 * (1 - u) := by dsimp only [u]; ring
  have hnum_lt : Real.log (1 + Real.sqrt (1 - δ)) <
      (693147181 / 1000000000 : ℝ) - kappa2ULo δ - kappa2ULo δ ^ 2 / 2 := by
    rw [h1ps, Real.log_mul (by norm_num) (by linarith : 1 - u ≠ 0)]
    have : kappa2ULo δ ^ 2 < u ^ 2 := by nlinarith
    have : 0 < u ^ 3 / 3 := by positivity
    linarith
  have hnum_pos : 0 < Real.log (1 + Real.sqrt (1 - δ)) :=
    Real.log_pos (by linarith [Real.sqrt_pos.mpr (sub_pos.mpr hlt1)])
  have hden_gt := cubic_lt_neg_log_one_sub hδ0 hlt1
  have hden_pos : 0 < δ + δ ^ 2 / 2 + δ ^ 3 / 3 := by positivity
  rw [nonEqGridKappa2Real_def, kappa2Upper_def]
  calc _ ≤ 2 * Real.log (1 + Real.sqrt (1 - δ)) / (δ + δ ^ 2 / 2 + δ ^ 3 / 3) :=
        div_le_div_of_nonneg_left (by linarith) hden_pos hden_gt.le
    _ < _ := div_lt_div_of_pos_right (by linarith) hden_pos

/-- Rational certification criterion for $\kappa(\delta, 2) = m$ on $(0, 1/2]$. -/
theorem nonEqGridKappa_two_eq_of_rational_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) {m : ℕ}
    (hm : 1 ≤ m) (hlo : (m - 1 : ℝ) ≤ kappa2Lower δ) (hhi : kappa2Upper δ ≤ m) :
    nonEqGridKappa δ 2 = m := by
  rw [nonEqGridKappa_two_eq_iff_real hδ0 (by linarith) hm]
  exact ⟨hlo.trans_lt (kappa2Lower_lt_nonEqGridKappa2Real hδ0 hδ1),
    (nonEqGridKappa2Real_lt_kappa2Upper hδ0 hδ1).le.trans hhi⟩

/-- Helper converting $\kappa(\delta, 2) = m$ into $|\mathcal{G}_\delta| = (m + 1)^2$. -/
theorem card_nonEqGridCells_two_eq_of_kappa_eq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {m : ℕ}
    (hk : nonEqGridKappa δ 2 = m) : (nonEqGridCells δ 2).card = (m + 1) ^ 2 := by
  rw [card_nonEqGridCells (by omega) hδ0 hδ1, hk]
end RationalCriterion

/-! ### 3. Exact Evaluations for $\delta = 1/N$ ($N = 2, \dots, 20$) -/

section ReciprocalBenchmarks
/-- Exact value $\kappa(1/2, 2) = 2$. -/
theorem nonEqGridKappa_two_inv_2 : nonEqGridKappa (1 / 2 : ℝ) 2 = 2 :=
  nonEqGridKappa_two_eq_of_pow_bounds (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num)

/-- Exact value $\kappa(1/3, 2) = 3$. -/
theorem nonEqGridKappa_two_inv_3 : nonEqGridKappa (1 / 3 : ℝ) 2 = 3 :=
  nonEqGridKappa_two_eq_of_pow_bounds (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num)

/-- Exact value $\kappa(1/4, 2) = 5$. -/
theorem nonEqGridKappa_two_inv_4 : nonEqGridKappa (1 / 4 : ℝ) 2 = 5 :=
  nonEqGridKappa_two_eq_of_pow_bounds (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num)

/-- Exact value $\kappa(1/5, 2) = 6$. -/
theorem nonEqGridKappa_two_inv_5 : nonEqGridKappa (1 / 5 : ℝ) 2 = 6 :=
  nonEqGridKappa_two_eq_of_pow_bounds (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num)

/-- Exact value $\kappa(1/6, 2) = 8$. -/
theorem nonEqGridKappa_two_inv_6 : nonEqGridKappa (1 / 6 : ℝ) 2 = 8 :=
  nonEqGridKappa_two_eq_of_pow_bounds (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num)

/-- Exact value $\kappa(1/7, 2) = 9$. -/
theorem nonEqGridKappa_two_inv_7 : nonEqGridKappa (1 / 7 : ℝ) 2 = 9 :=
  nonEqGridKappa_two_eq_of_pow_bounds (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num)

/-- Exact value $\kappa(1/8, 2) = 10$. -/
theorem nonEqGridKappa_two_inv_8 : nonEqGridKappa (1 / 8 : ℝ) 2 = 10 :=
  nonEqGridKappa_two_eq_of_pow_bounds (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num)

/-- Exact value $\kappa(1/9, 2) = 12$. -/
theorem nonEqGridKappa_two_inv_9 : nonEqGridKappa (1 / 9 : ℝ) 2 = 12 :=
  nonEqGridKappa_two_eq_of_pow_bounds (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num)

/-- Exact value $\kappa(1/10, 2) = 13$. -/
theorem nonEqGridKappa_two_inv_10 : nonEqGridKappa (1 / 10 : ℝ) 2 = 13 :=
  nonEqGridKappa_two_eq_of_pow_bounds (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num)

/-- Exact value $\kappa(1/11, 2) = 15$. -/
theorem nonEqGridKappa_two_inv_11 : nonEqGridKappa (1 / 11 : ℝ) 2 = 15 :=
  nonEqGridKappa_two_eq_of_pow_bounds (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num)

/-- Exact value $\kappa(1/12, 2) = 16$. -/
theorem nonEqGridKappa_two_inv_12 : nonEqGridKappa (1 / 12 : ℝ) 2 = 16 :=
  nonEqGridKappa_two_eq_of_pow_bounds (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num)

/-- Exact value $\kappa(1/13, 2) = 17$. -/
theorem nonEqGridKappa_two_inv_13 : nonEqGridKappa (1 / 13 : ℝ) 2 = 17 :=
  nonEqGridKappa_two_eq_of_pow_bounds (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num)

/-- Exact value $\kappa(1/14, 2) = 19$. -/
theorem nonEqGridKappa_two_inv_14 : nonEqGridKappa (1 / 14 : ℝ) 2 = 19 :=
  nonEqGridKappa_two_eq_of_pow_bounds (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num)

/-- Exact value $\kappa(1/15, 2) = 20$. -/
theorem nonEqGridKappa_two_inv_15 : nonEqGridKappa (1 / 15 : ℝ) 2 = 20 :=
  nonEqGridKappa_two_eq_of_pow_bounds (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num)

/-- Exact value $\kappa(1/16, 2) = 21$. -/
theorem nonEqGridKappa_two_inv_16 : nonEqGridKappa (1 / 16 : ℝ) 2 = 21 :=
  nonEqGridKappa_two_eq_of_pow_bounds (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num)

/-- Exact value $\kappa(1/17, 2) = 23$. -/
theorem nonEqGridKappa_two_inv_17 : nonEqGridKappa (1 / 17 : ℝ) 2 = 23 :=
  nonEqGridKappa_two_eq_of_pow_bounds (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num)

/-- Exact value $\kappa(1/18, 2) = 24$. -/
theorem nonEqGridKappa_two_inv_18 : nonEqGridKappa (1 / 18 : ℝ) 2 = 24 :=
  nonEqGridKappa_two_eq_of_pow_bounds (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num)

/-- Exact value $\kappa(1/19, 2) = 26$. -/
theorem nonEqGridKappa_two_inv_19 : nonEqGridKappa (1 / 19 : ℝ) 2 = 26 :=
  nonEqGridKappa_two_eq_of_pow_bounds (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num)

/-- Exact value $\kappa(1/20, 2) = 27$. -/
theorem nonEqGridKappa_two_inv_20 : nonEqGridKappa (1 / 20 : ℝ) 2 = 27 :=
  nonEqGridKappa_two_eq_of_pow_bounds (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num)
end ReciprocalBenchmarks

/-! ### 4. Exact Evaluations for the Eight Benchmark Table Values -/

section TableBenchmarks
/-- Exact stopping index $\kappa(0.25, 2) = 5$. -/
theorem nonEqGridKappa_two_0_25 : nonEqGridKappa (0.25 : ℝ) 2 = 5 := by
  rw [show (0.25 : ℝ) = 1 / 4 by norm_num]; exact nonEqGridKappa_two_inv_4

/-- Exact stopping index $\kappa(0.1, 2) = 13$. -/
theorem nonEqGridKappa_two_0_1 : nonEqGridKappa (0.1 : ℝ) 2 = 13 := by
  rw [show (0.1 : ℝ) = 1 / 10 by norm_num]; exact nonEqGridKappa_two_inv_10

/-- Exact stopping index $\kappa(0.05, 2) = 27$. -/
theorem nonEqGridKappa_two_0_05 : nonEqGridKappa (0.05 : ℝ) 2 = 27 := by
  rw [show (0.05 : ℝ) = 1 / 20 by norm_num]; exact nonEqGridKappa_two_inv_20

/-- Exact stopping index $\kappa(0.01, 2) = 138$. -/
theorem nonEqGridKappa_two_0_01 : nonEqGridKappa (0.01 : ℝ) 2 = 138 :=
  nonEqGridKappa_two_eq_of_rational_bounds (by norm_num) (by norm_num) (by omega)
    (by rw [kappa2Lower_def, kappa2UHi_def]; norm_num)
    (by rw [kappa2Upper_def, kappa2ULo_def]; norm_num)

/-- Exact stopping index $\kappa(0.005, 2) = 277$. -/
theorem nonEqGridKappa_two_0_005 : nonEqGridKappa (0.005 : ℝ) 2 = 277 :=
  nonEqGridKappa_two_eq_of_rational_bounds (by norm_num) (by norm_num) (by omega)
    (by rw [kappa2Lower_def, kappa2UHi_def]; norm_num)
    (by rw [kappa2Upper_def, kappa2ULo_def]; norm_num)

/-- Exact stopping index $\kappa(0.001, 2) = 1386$. -/
theorem nonEqGridKappa_two_0_001 : nonEqGridKappa (0.001 : ℝ) 2 = 1386 :=
  nonEqGridKappa_two_eq_of_rational_bounds (by norm_num) (by norm_num) (by omega)
    (by rw [kappa2Lower_def, kappa2UHi_def]; norm_num)
    (by rw [kappa2Upper_def, kappa2ULo_def]; norm_num)

/-- Exact stopping index $\kappa(0.0005, 2) = 2772$. -/
theorem nonEqGridKappa_two_0_0005 : nonEqGridKappa (0.0005 : ℝ) 2 = 2772 :=
  nonEqGridKappa_two_eq_of_rational_bounds (by norm_num) (by norm_num) (by omega)
    (by rw [kappa2Lower_def, kappa2UHi_def]; norm_num)
    (by rw [kappa2Upper_def, kappa2ULo_def]; norm_num)

/-- Exact stopping index $\kappa(0.0001, 2) = 13862$. -/
theorem nonEqGridKappa_two_0_0001 : nonEqGridKappa (0.0001 : ℝ) 2 = 13862 :=
  nonEqGridKappa_two_eq_of_rational_bounds (by norm_num) (by norm_num) (by omega)
    (by rw [kappa2Lower_def, kappa2UHi_def]; norm_num)
    (by rw [kappa2Upper_def, kappa2ULo_def]; norm_num)

/-- Exact grid-cover cardinality $|\mathcal{G}_{0.25}| = 36$. -/
theorem card_nonEqGridCells_two_0_25 : (nonEqGridCells (0.25 : ℝ) 2).card = 36 := by
  simpa using card_nonEqGridCells_two_eq_of_kappa_eq (by norm_num) (by norm_num)
    nonEqGridKappa_two_0_25

/-- Exact grid-cover cardinality $|\mathcal{G}_{0.1}| = 196$. -/
theorem card_nonEqGridCells_two_0_1 : (nonEqGridCells (0.1 : ℝ) 2).card = 196 := by
  simpa using card_nonEqGridCells_two_eq_of_kappa_eq (by norm_num) (by norm_num)
    nonEqGridKappa_two_0_1

/-- Exact grid-cover cardinality $|\mathcal{G}_{0.05}| = 784$. -/
theorem card_nonEqGridCells_two_0_05 : (nonEqGridCells (0.05 : ℝ) 2).card = 784 := by
  simpa using card_nonEqGridCells_two_eq_of_kappa_eq (by norm_num) (by norm_num)
    nonEqGridKappa_two_0_05

/-- Exact grid-cover cardinality $|\mathcal{G}_{0.01}| = 19\,321$. -/
theorem card_nonEqGridCells_two_0_01 : (nonEqGridCells (0.01 : ℝ) 2).card = 19321 := by
  simpa using card_nonEqGridCells_two_eq_of_kappa_eq (by norm_num) (by norm_num)
    nonEqGridKappa_two_0_01

/-- Exact grid-cover cardinality $|\mathcal{G}_{0.005}| = 77\,284$. -/
theorem card_nonEqGridCells_two_0_005 : (nonEqGridCells (0.005 : ℝ) 2).card = 77284 := by
  simpa using card_nonEqGridCells_two_eq_of_kappa_eq (by norm_num) (by norm_num)
    nonEqGridKappa_two_0_005

/-- Exact grid-cover cardinality $|\mathcal{G}_{0.001}| = 1\,923\,769$. -/
theorem card_nonEqGridCells_two_0_001 : (nonEqGridCells (0.001 : ℝ) 2).card = 1923769 := by
  simpa using card_nonEqGridCells_two_eq_of_kappa_eq (by norm_num) (by norm_num)
    nonEqGridKappa_two_0_001

/-- Exact grid-cover cardinality $|\mathcal{G}_{0.0005}| = 7\,689\,529$. -/
theorem card_nonEqGridCells_two_0_0005 : (nonEqGridCells (0.0005 : ℝ) 2).card = 7689529 := by
  simpa using card_nonEqGridCells_two_eq_of_kappa_eq (by norm_num) (by norm_num)
    nonEqGridKappa_two_0_0005

/-- Exact grid-cover cardinality $|\mathcal{G}_{0.0001}| = 192\,182\,769$. -/
theorem card_nonEqGridCells_two_0_0001 : (nonEqGridCells (0.0001 : ℝ) 2).card = 192182769 := by
  simpa using card_nonEqGridCells_two_eq_of_kappa_eq (by norm_num) (by norm_num)
    nonEqGridKappa_two_0_0001
end TableBenchmarks

end NumberTheory.BracketingCover
