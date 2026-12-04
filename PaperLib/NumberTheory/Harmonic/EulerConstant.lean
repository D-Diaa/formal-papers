module

public import PaperLib.NumberTheory.Harmonic.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Generalized Euler–Mascheroni Constants

This module develops generalized Euler–Mascheroni constants $\gamma_\alpha$ ($\alpha > 0$) via the
power-integral discrepancy sequence
$E_\alpha(n) = H_{n,\alpha} - \int_1^n x^{-\alpha}\,\mathrm{d}x$, following:
* the generalized Euler–Mascheroni discrepancy sequence `Real.genEulerSeq` ($E_\alpha(n)$), its
  limit constant `Real.genEulerConstant` ($\gamma_\alpha$), and explicit integral evaluations at
  $\alpha = 1$ and $\alpha \ne 1$;
* antitonicity of $E_\alpha(n)$ on $\{n \in \mathbb{N} \mid n \ge 1\}$, convergence
  $E_\alpha(n) \to \gamma_\alpha$ for $\alpha > 0$, the sandwich bounds
  $n^{-\alpha} \le E_\alpha(n) \le 1$ and $0 \le \gamma_\alpha \le 1$, and the quantitative tail
  bound $0 \le E_\alpha(n) - \gamma_\alpha \le n^{-\alpha}$;
* $O(n^{-\alpha})$ and $o(1)$ asymptotic expansions for $E_\alpha(n) - \gamma_\alpha$, generalized
  harmonic numbers $H_{n,\alpha}$ ($\alpha > 0$, $\alpha \ne 1$), and classical harmonic numbers
  $H_n$;
* the classical specialization $\gamma_1 = \gamma$ (`Real.eulerMascheroniConstant`) and the
  convergent Dirichlet-series formula
  $\gamma_\alpha = \sum_{k=0}^\infty (k + 1)^{-\alpha} - \frac{1}{\alpha - 1}$ for $\alpha > 1$.

## Main declarations

- `Real.genEulerSeq`, `Real.genEulerConstant`: generalized Euler–Mascheroni discrepancy sequence
  $E_\alpha(n)$ and limit constant $\gamma_\alpha$
- `Real.genEulerSeq_one_left`, `Real.genEulerSeq_of_ne_one`: explicit formulas for $E_\alpha(n)$ at
  $\alpha = 1$ and $\alpha \ne 1$ for $n \ge 1$
- `Real.antitoneOn_genEulerSeq`, `Real.tendsto_genEulerSeq`,
  `Real.genEulerSeq_sub_genEulerConstant_le`: antitonicity, convergence to $\gamma_\alpha$, and
  $n^{-\alpha}$ tail bound for $\alpha > 0$
- `Real.isBigO_genHarmonic_sub_of_ne_one`, `Real.isLittleO_genHarmonic_sub_of_ne_one`,
  `Real.isBigO_harmonic_sub_log_sub_eulerMascheroni`,
  `Real.isLittleO_harmonic_sub_log_sub_eulerMascheroni`: quantitative $O(n^{-\alpha})$ and $o(1)$
  asymptotic expansions of $H_{n,\alpha}$ and $H_n$
- `Real.genEulerConstant_one`, `Real.hasSum_nat_add_one_rpow_neg_genEulerConstant`,
  `Real.genEulerConstant_eq_tsum_sub_of_one_lt`: classical specialization $\gamma_1 = \gamma$ and
  convergent Dirichlet-series representation for $\alpha > 1$
-/

@[expose] public section

namespace Real

open Filter Harmonic MeasureTheory Set intervalIntegral
open scoped Topology

/-! ### Discrepancy Sequence and Explicit Integral Evaluations -/

/-- For $\alpha \in \mathbb{R}$ and $n \in \mathbb{N}$, the generalized Euler–Mascheroni discrepancy
sequence is $E_\alpha(n) = H_{n,\alpha} - \int_1^n x^{-\alpha}\,\mathrm{d}x$. -/
noncomputable def genEulerSeq (α : ℝ) (n : ℕ) : ℝ :=
  genHarmonic n α - ∫ x in (1 : ℝ)..(n : ℝ), x ^ (-α)

/-- For $\alpha \in \mathbb{R}$, the generalized Euler–Mascheroni constant is the limit
$\gamma_\alpha = \lim_{n \to \infty} E_\alpha(n)$. -/
noncomputable def genEulerConstant (α : ℝ) : ℝ :=
  limUnder atTop (genEulerSeq α)

/-- Unfolding equation for `Real.genEulerSeq`. -/
lemma genEulerSeq_def (α : ℝ) (n : ℕ) :
    genEulerSeq α n = genHarmonic n α - ∫ x in (1 : ℝ)..(n : ℝ), x ^ (-α) := rfl

/-- Unfolding equation for `Real.genEulerConstant`. -/
lemma genEulerConstant_def (α : ℝ) :
    genEulerConstant α = limUnder atTop (genEulerSeq α) := rfl

/-- At $n = 1$, the generalized Euler–Mascheroni discrepancy $E_\alpha(1)$ equals $1$ for every
$\alpha \in \mathbb{R}$. -/
@[simp, grind =]
lemma genEulerSeq_one_right (α : ℝ) : genEulerSeq α 1 = 1 := by
  simp [genEulerSeq_def]

/-- For every natural number $n \ge 1$, the integral $\int_1^n x^{-1}\,\mathrm{d}x$ evaluates to
$\log n$. -/
lemma integral_rpow_neg_one_eq_log {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (1 : ℝ)..(n : ℝ), x ^ (-1 : ℝ) = log n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcongr : ∫ x in (1 : ℝ)..(n : ℝ), x ^ (-1 : ℝ) = ∫ x in (1 : ℝ)..(n : ℝ), 1 / x :=
    integral_congr fun x _ ↦ by rw [rpow_neg_one, one_div]
  rw [hcongr, integral_one_div_of_pos zero_lt_one hn_pos, div_one]

/-- At $\alpha = 1$ and every natural number $n \ge 1$, the generalized Euler–Mascheroni discrepancy
evaluates to $E_1(n) = H_n - \log n$. -/
theorem genEulerSeq_one_left {n : ℕ} (hn : 1 ≤ n) :
    genEulerSeq 1 n = (harmonic n : ℝ) - log n := by
  rw [genEulerSeq_def, genHarmonic_one, integral_rpow_neg_one_eq_log hn]

/-- For $\alpha \ne 1$ and every natural number $n \ge 1$, the power integral
$\int_1^n x^{-\alpha}\,\mathrm{d}x$ evaluates to $\frac{n^{1-\alpha} - 1}{1 - \alpha}$. -/
lemma integral_rpow_neg_of_ne_one {α : ℝ} (hα : α ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (1 : ℝ)..(n : ℝ), x ^ (-α) = ((n : ℝ) ^ (1 - α) - 1) / (1 - α) := by
  have h0 : (0 : ℝ) ∉ uIcc (1 : ℝ) (n : ℝ) := by
    rw [uIcc_of_le (Nat.one_le_cast.mpr hn), mem_Icc]
    rintro ⟨h1, -⟩
    linarith
  have hne : -α ≠ -1 := fun h ↦ hα (neg_inj.mp h)
  rw [integral_rpow (Or.inr ⟨hne, h0⟩), show -α + 1 = 1 - α by ring, one_rpow]

/-- For $\alpha \ne 1$ and every natural number $n \ge 1$, the generalized Euler–Mascheroni
discrepancy evaluates to $E_\alpha(n) = H_{n,\alpha} - \frac{n^{1-\alpha} - 1}{1 - \alpha}$. -/
theorem genEulerSeq_of_ne_one {α : ℝ} (hα : α ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    genEulerSeq α n = genHarmonic n α - ((n : ℝ) ^ (1 - α) - 1) / (1 - α) := by
  rw [genEulerSeq_def, integral_rpow_neg_of_ne_one hα hn]

/-! ### Monotonicity, Convergence, Tail Bounds, and Special Values -/

private lemma intervalIntegrable_rpow_neg_of_pos {α a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ (-α)) volume a b := by
  refine intervalIntegral.intervalIntegrable_rpow (Or.inr ?_)
  rw [uIcc_of_le hab, mem_Icc]
  rintro ⟨h, -⟩
  linarith

/-- For $\alpha \in \mathbb{R}$ and every natural number $n \ge 1$, the consecutive difference
$E_\alpha(n + 1) - E_\alpha(n)$ equals
$(n + 1)^{-\alpha} - \int_n^{n+1} x^{-\alpha}\,\mathrm{d}x$. -/
lemma genEulerSeq_succ_sub {α : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    genEulerSeq α (n + 1) - genEulerSeq α n =
      ((n + 1 : ℕ) : ℝ) ^ (-α) - ∫ x in (n : ℝ)..(n + 1 : ℝ), x ^ (-α) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsplit := integral_add_adjacent_intervals
    (intervalIntegrable_rpow_neg_of_pos (α := α) zero_lt_one (Nat.one_le_cast.mpr hn))
    (intervalIntegrable_rpow_neg_of_pos (α := α) (b := (n : ℝ) + 1) hn_pos (by linarith))
  have hcast : (∫ x in (1 : ℝ)..((n + 1 : ℕ) : ℝ), x ^ (-α)) =
      ∫ x in (1 : ℝ)..(n + 1 : ℝ), x ^ (-α) := by rw [Nat.cast_add, Nat.cast_one]
  rw [genEulerSeq_def, genEulerSeq_def, genHarmonic_succ, hcast, ← hsplit]
  ring

private lemma rpow_neg_succ_le_integral_rpow_neg {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ) ^ (-α) ≤ ∫ x in (n : ℝ)..(n + 1 : ℝ), x ^ (-α) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hle : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hconst : ∫ _ in (n : ℝ)..(n + 1 : ℝ), ((n + 1 : ℕ) : ℝ) ^ (-α) =
      ((n + 1 : ℕ) : ℝ) ^ (-α) := by simp
  rw [← hconst]
  refine integral_mono_on hle intervalIntegrable_const
    (intervalIntegrable_rpow_neg_of_pos hn_pos hle) fun x hx ↦ ?_
  have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
  have hx_le : x ≤ ((n + 1 : ℕ) : ℝ) := by rw [Nat.cast_add, Nat.cast_one]; exact hx.2
  exact rpow_le_rpow_of_nonpos hx_pos hx_le (neg_nonpos.mpr hα.le)

private lemma integral_rpow_neg_le_rpow_neg {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (n : ℝ)..(n + 1 : ℝ), x ^ (-α) ≤ (n : ℝ) ^ (-α) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hle : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hconst : ∫ _ in (n : ℝ)..(n + 1 : ℝ), (n : ℝ) ^ (-α) = (n : ℝ) ^ (-α) := by simp
  rw [← hconst]
  refine integral_mono_on hle (intervalIntegrable_rpow_neg_of_pos hn_pos hle)
    intervalIntegrable_const fun x hx ↦ ?_
  exact rpow_le_rpow_of_nonpos hn_pos hx.1 (neg_nonpos.mpr hα.le)

/-- For $\alpha > 0$, the generalized Euler–Mascheroni discrepancy sequence $E_\alpha(n)$ is
antitone on $\{n \in \mathbb{N} \mid n \ge 1\}$. -/
theorem antitoneOn_genEulerSeq {α : ℝ} (hα : 0 < α) :
    AntitoneOn (genEulerSeq α) (Ici 1) := by
  have hsucc : Antitone (fun k : ℕ ↦ genEulerSeq α (k + 1)) :=
    antitone_nat_of_succ_le fun k ↦ by
      linarith [genEulerSeq_succ_sub (α := α) (Nat.succ_pos k),
        rpow_neg_succ_le_integral_rpow_neg hα (Nat.succ_pos k)]
  intro m hm n hn hmn
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact hsucc (Nat.add_le_add_iff_right.mp hmn)

/-- For $\alpha > 0$ and every natural number $n \ge 1$, $E_\alpha(n) \le 1$. -/
theorem genEulerSeq_le_one {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    genEulerSeq α n ≤ 1 := by
  simpa only [genEulerSeq_one_right] using antitoneOn_genEulerSeq hα (mem_Ici.mpr le_rfl) hn hn

/-- For $\alpha > 0$ and every natural number $n \ge 1$, $n^{-\alpha} \le E_\alpha(n)$. -/
theorem rpow_neg_le_genEulerSeq {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (-α) ≤ genEulerSeq α n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    linarith [ih hk1, genEulerSeq_succ_sub (α := α) hk1, integral_rpow_neg_le_rpow_neg hα hk1]

/-- For $\alpha > 0$, the shifted discrepancy sequence $n \mapsto E_\alpha(n + 1)$ is antitone on
$\mathbb{N}$. -/
lemma antitone_genEulerSeq_succ {α : ℝ} (hα : 0 < α) :
    Antitone (fun n : ℕ ↦ genEulerSeq α (n + 1)) := fun m n hmn ↦
  antitoneOn_genEulerSeq hα (Nat.le_add_left 1 m) (Nat.le_add_left 1 n) (Nat.add_le_add_right hmn 1)

/-- For $\alpha > 0$, the range of $n \mapsto E_\alpha(n + 1)$ is bounded below. -/
lemma bddBelow_range_genEulerSeq_succ {α : ℝ} (hα : 0 < α) :
    BddBelow (range fun n : ℕ ↦ genEulerSeq α (n + 1)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact le_trans (by positivity) (rpow_neg_le_genEulerSeq hα (Nat.le_add_left 1 n))

/-- For every $\alpha > 0$, the discrepancy sequence $E_\alpha(n)$ converges as $n \to \infty$ to
the generalized Euler–Mascheroni constant $\gamma_\alpha$. -/
theorem tendsto_genEulerSeq {α : ℝ} (hα : 0 < α) :
    Tendsto (genEulerSeq α) atTop (𝓝 (genEulerConstant α)) := by
  have hshift : Tendsto (fun n : ℕ ↦ genEulerSeq α (n + 1)) atTop
      (𝓝 (⨅ n : ℕ, genEulerSeq α (n + 1))) :=
    tendsto_atTop_ciInf (antitone_genEulerSeq_succ hα) (bddBelow_range_genEulerSeq_succ hα)
  have ht : Tendsto (genEulerSeq α) atTop (𝓝 (⨅ n : ℕ, genEulerSeq α (n + 1))) :=
    (tendsto_add_atTop_iff_nat 1).mp hshift
  rwa [genEulerConstant_def, ht.limUnder_eq]

/-- For every $\alpha > 0$, $0 \le \gamma_\alpha$. -/
theorem genEulerConstant_nonneg {α : ℝ} (hα : 0 < α) :
    0 ≤ genEulerConstant α := by
  refine ge_of_tendsto (tendsto_genEulerSeq hα) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact le_trans (by positivity) (rpow_neg_le_genEulerSeq hα hn)

/-- For every $\alpha > 0$, $\gamma_\alpha \le 1$. -/
theorem genEulerConstant_le_one {α : ℝ} (hα : 0 < α) :
    genEulerConstant α ≤ 1 := by
  refine le_of_tendsto (tendsto_genEulerSeq hα) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact genEulerSeq_le_one hα hn

/-- For $\alpha > 0$ and every natural number $n \ge 1$, $\gamma_\alpha \le E_\alpha(n)$. -/
theorem genEulerConstant_le_genEulerSeq {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    genEulerConstant α ≤ genEulerSeq α n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (antitone_genEulerSeq_succ hα).le_of_tendsto
    ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_genEulerSeq hα)) m

/-- For $\alpha > 0$ and every natural number $n \ge 1$, $0 \le E_\alpha(n) - \gamma_\alpha$. -/
theorem sub_genEulerConstant_nonneg {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ genEulerSeq α n - genEulerConstant α :=
  sub_nonneg.mpr (genEulerConstant_le_genEulerSeq hα hn)

/-- For $\alpha > 0$, every natural number $n \ge 1$, and $k \in \mathbb{N}$,
$E_\alpha(n) - E_\alpha(n + k) \le n^{-\alpha} - (n + k)^{-\alpha}$. -/
lemma genEulerSeq_sub_add_le {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    genEulerSeq α n - genEulerSeq α (n + k) ≤ (n : ℝ) ^ (-α) - ((n + k : ℕ) : ℝ) ^ (-α) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnk : 1 ≤ n + k := le_trans hn (Nat.le_add_right n k)
    have hstep := genEulerSeq_succ_sub (α := α) hnk
    have hint := integral_rpow_neg_le_rpow_neg hα hnk
    rw [Nat.add_succ]
    linarith

/-- For $\alpha > 0$ and every natural number $n \ge 1$,
$E_\alpha(n) - \gamma_\alpha \le n^{-\alpha}$. -/
theorem genEulerSeq_sub_genEulerConstant_le {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    genEulerSeq α n - genEulerConstant α ≤ (n : ℝ) ^ (-α) := by
  have hshift : Tendsto (fun k : ℕ ↦ genEulerSeq α (n + k)) atTop (𝓝 (genEulerConstant α)) := by
    simpa only [Nat.add_comm] using (tendsto_add_atTop_iff_nat n).mpr (tendsto_genEulerSeq hα)
  refine le_of_tendsto (tendsto_const_nhds.sub hshift) (Eventually.of_forall fun k ↦ ?_)
  have hnonneg : (0 : ℝ) ≤ ((n + k : ℕ) : ℝ) ^ (-α) := by positivity
  linarith [genEulerSeq_sub_add_le hα hn k]

/-! ### Asymptotic Expansions and Classical/Dirichlet Specializations -/

/-- For $\alpha > 0$, the remainder $E_\alpha(n) - \gamma_\alpha$ is $O(n^{-\alpha})$ as
$n \to \infty$. -/
theorem isBigO_genEulerSeq_sub_genEulerConstant {α : ℝ} (hα : 0 < α) :
    (fun n : ℕ ↦ genEulerSeq α n - genEulerConstant α) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-α)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [one_mul, norm_of_nonneg (sub_genEulerConstant_nonneg hα hn), norm_of_nonneg (by positivity)]
  exact genEulerSeq_sub_genEulerConstant_le hα hn

/-- For $\alpha > 0$, the remainder $E_\alpha(n) - \gamma_\alpha$ is $o(1)$ as $n \to \infty$. -/
theorem isLittleO_genEulerSeq_sub_genEulerConstant {α : ℝ} (hα : 0 < α) :
    (fun n : ℕ ↦ genEulerSeq α n - genEulerConstant α) =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isLittleO_one_iff]
  simpa only [sub_self] using
    (tendsto_genEulerSeq hα).sub (tendsto_const_nhds (x := genEulerConstant α))

/-- For $\alpha > 0$ with $\alpha \ne 1$, the generalized harmonic sum satisfies
$H_{n,\alpha} - \frac{n^{1-\alpha} - 1}{1 - \alpha} - \gamma_\alpha = O(n^{-\alpha})$ as
$n \to \infty$. -/
theorem isBigO_genHarmonic_sub_of_ne_one {α : ℝ} (hα : 0 < α) (hne : α ≠ 1) :
    (fun n : ℕ ↦ genHarmonic n α - ((n : ℝ) ^ (1 - α) - 1) / (1 - α) - genEulerConstant α)
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-α)) := by
  refine (isBigO_genEulerSeq_sub_genEulerConstant hα).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [genEulerSeq_of_ne_one hne hn]

/-- For $\alpha > 0$ with $\alpha \ne 1$, the generalized harmonic sum satisfies
$H_{n,\alpha} - \frac{n^{1-\alpha} - 1}{1 - \alpha} - \gamma_\alpha = o(1)$ as $n \to \infty$. -/
theorem isLittleO_genHarmonic_sub_of_ne_one {α : ℝ} (hα : 0 < α) (hne : α ≠ 1) :
    (fun n : ℕ ↦ genHarmonic n α - ((n : ℝ) ^ (1 - α) - 1) / (1 - α) - genEulerConstant α)
      =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine (isLittleO_genEulerSeq_sub_genEulerConstant hα).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [genEulerSeq_of_ne_one hne hn]

/-- At $\alpha = 1$, the generalized Euler–Mascheroni constant coincides with the classical
Euler–Mascheroni constant: $\gamma_1 = \gamma$. -/
@[simp, grind =]
theorem genEulerConstant_one : genEulerConstant 1 = eulerMascheroniConstant := by
  refine tendsto_nhds_unique (tendsto_genEulerSeq zero_lt_one)
    (tendsto_harmonic_sub_log.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (genEulerSeq_one_left hn).symm

/-- Classical harmonic asymptotic expansion with quantitative $O(n^{-1})$ remainder:
$H_n - \log n - \gamma = O(n^{-1})$ as $n \to \infty$. -/
theorem isBigO_harmonic_sub_log_sub_eulerMascheroni :
    (fun n : ℕ ↦ (harmonic n : ℝ) - log n - eulerMascheroniConstant) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) := by
  refine (isBigO_genEulerSeq_sub_genEulerConstant zero_lt_one).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [genEulerSeq_one_left hn, genEulerConstant_one]

/-- Classical harmonic asymptotic expansion $H_n - \log n - \gamma = o(1)$ as $n \to \infty$. -/
theorem isLittleO_harmonic_sub_log_sub_eulerMascheroni :
    (fun n : ℕ ↦ (harmonic n : ℝ) - log n - eulerMascheroniConstant) =o[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine (isLittleO_genEulerSeq_sub_genEulerConstant zero_lt_one).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [genEulerSeq_one_left hn, genEulerConstant_one]

/-- For $\alpha > 1$, the Dirichlet series $\sum_{k=0}^\infty (k + 1)^{-\alpha}$ converges to
$\gamma_\alpha + \frac{1}{\alpha - 1}$. -/
theorem hasSum_nat_add_one_rpow_neg_genEulerConstant {α : ℝ} (hα : 1 < α) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-α)) (genEulerConstant α + 1 / (α - 1)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by positivity]
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - α)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < α - 1)).comp tendsto_natCast_atTop_atTop).congr
      fun n ↦ by dsimp; congr 1; ring
  have hint : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 - α) - 1) / (1 - α)) atTop
      (𝓝 (1 / (α - 1))) := by
    have h0 : ((0 : ℝ) - 1) / (1 - α) = 1 / (α - 1) := by
      have : 1 - α ≠ 0 := by linarith
      have : α - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [← h0]
    exact (hrpow.sub tendsto_const_nhds).div_const (1 - α)
  refine ((tendsto_genEulerSeq (by linarith)).add hint).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [genEulerSeq_of_ne_one (by linarith) hn, sub_add_cancel, genHarmonic_eq_sum_range]
  simp only [Nat.cast_add, Nat.cast_one]

/-- For $\alpha > 1$, the generalized Euler–Mascheroni constant equals
$\gamma_\alpha = \left(\sum_{k=0}^\infty (k + 1)^{-\alpha}\right) - \frac{1}{\alpha - 1}$. -/
theorem genEulerConstant_eq_tsum_sub_of_one_lt {α : ℝ} (hα : 1 < α) :
    genEulerConstant α = (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-α)) - 1 / (α - 1) := by
  rw [(hasSum_nat_add_one_rpow_neg_genEulerConstant hα).tsum_eq, add_sub_cancel_right]

end Real
