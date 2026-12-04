module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity

/-!
# Gawlik's Composite $p$th-Root Rational Iteration

Algebraic, order-theoretic, and doubly exponential uniform convergence theory of Gawlik's
composite rational iteration for principal real $p$th roots $x^{1/p}$ ($p \ge 2$) on compact
subintervals $[\alpha_0^p, 1] \subset (0, 1]$, together with explicit uniform-in-$\alpha_0$
two-stage iteration bounds for $p = 2$ and concrete numerical evaluations.

## Main definitions

* `PaperLib.NumericalAnalysis.gawlikMu`: geometric-mean scaling parameter $\mu_p(\alpha)$.
* `PaperLib.NumericalAnalysis.gawlikAlpha`: scalar interval-ratio sequence $\alpha_k$.
* `PaperLib.NumericalAnalysis.gawlikIter`: unscaled rational iterate $f_k(x)$.
* `PaperLib.NumericalAnalysis.gawlikScaledIter`: relative-error-centered scaled approximant
  $g_k(x) = \frac{2\alpha_k}{1 + \alpha_k} f_k(x)$.

## Main results

* `PaperLib.NumericalAnalysis.gawlikMu_eq_div`, `PaperLib.NumericalAnalysis.gawlikMu_pow`,
  `PaperLib.NumericalAnalysis.lt_gawlikMu`, `PaperLib.NumericalAnalysis.gawlikMu_le_rpow`,
  `PaperLib.NumericalAnalysis.gawlikMu_lt_one`, `PaperLib.NumericalAnalysis.gawlikAlpha_succ_eq`,
  `PaperLib.NumericalAnalysis.one_sub_gawlikAlpha_succ_eq`: exact algebraic identities and
  parameter bounds for $(\mu_k, \alpha_k)$.
* `PaperLib.NumericalAnalysis.gawlikAlpha_mem_Ioo`,
  `PaperLib.NumericalAnalysis.gawlikAlpha_lt_succ`,
  `PaperLib.NumericalAnalysis.gawlikAlpha_strictMono`,
  `PaperLib.NumericalAnalysis.one_sub_gawlikAlpha_succ_le`,
  `PaperLib.NumericalAnalysis.tendsto_gawlikAlpha_atTop`: strict monotonicity, quadratic
  contraction, and convergence $\alpha_k \to 1$.
* `PaperLib.NumericalAnalysis.gawlikIter_div_rpow_mem_Icc`,
  `PaperLib.NumericalAnalysis.abs_gawlikScaledIter_sub_rpow_div_le`,
  `PaperLib.NumericalAnalysis.gawlik_rel_error_doubly_exponential`,
  `PaperLib.NumericalAnalysis.gawlik_abs_error_doubly_exponential`: direct inductive enclosure
  $f_k(x) / x^{1/p} \in [1, 1/\alpha_k]$ on $[\alpha_0^p, 1]$ and uniform doubly exponential
  relative and absolute error bounds.
* `PaperLib.NumericalAnalysis.gawlikSqrt_alpha_ge`,
  `PaperLib.NumericalAnalysis.gawlikSqrt_alpha_ge_of_add`,
  `PaperLib.NumericalAnalysis.one_sub_gawlikSqrt_alpha_add_le`,
  `PaperLib.NumericalAnalysis.gawlikSqrt_rel_error_le_of_add`,
  `PaperLib.NumericalAnalysis.gawlikSqrt_rel_error_le_of_add_alpha`: explicit uniform-in-$\alpha_0$
  two-stage step bounds for $p = 2$.
* `PaperLib.NumericalAnalysis.gawlikAlpha_two_quarter_one`,
  `PaperLib.NumericalAnalysis.abs_gawlikScaledIter_two_quarter_one_sub`,
  `PaperLib.NumericalAnalysis.gawlik_quarter_interval_ssubset`: concrete evaluations at $p = 2$,
  $\alpha_0 = 1/4$.

## References

* E. S. Gawlik, *Zolotarev iterations for the matrix square root*, SIAM J. Matrix Anal. Appl.
  **40** (2019), 696--719, `doi:10.1137/18M1178529`.
* E. S. Gawlik, *Rational minimax iterations for computing the matrix $p$th root*, Constr.
  Approx. **54** (2020), 1--34, `doi:10.1007/s00365-020-09504-3`.
* N. J. Higham, *Functions of Matrices*, Society for Industrial and Applied Mathematics, 2008,
  `doi:10.1137/1.9780898717778`.
* L. N. Trefethen, *Approximation Theory and Approximation Practice*, Society for Industrial
  and Applied Mathematics, 2013.
-/

public section

namespace PaperLib.NumericalAnalysis

/-! ### 1. Definitions of Gawlik's Composite $p$th-Root Iteration -/

section Definitions

/-- Geometric-mean scaling parameter
$\mu_p(\alpha) = \bigl((\alpha \sum_{j=0}^{p-2} \alpha^j) / (p - 1)\bigr)^{1/p}$ for Gawlik's
$p$th-root iteration, avoiding $0 / 0$ division at $\alpha = 1$. -/
noncomputable def gawlikMu (p : ℕ) (α : ℝ) : ℝ :=
  ((α * ∑ j ∈ Finset.range (p - 1), α ^ j) / (p - 1 : ℝ)) ^ ((1 : ℝ) / p)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.gawlikMu`. -/
theorem gawlikMu_def (p : ℕ) (α : ℝ) :
    gawlikMu p α =
      ((α * ∑ j ∈ Finset.range (p - 1), α ^ j) / (p - 1 : ℝ)) ^ ((1 : ℝ) / p) := by rfl

/-- Closed rational form of `PaperLib.NumericalAnalysis.gawlikMu` for `2 ≤ p` and `α ≠ 1`:
`gawlikMu p α = ((α - α ^ p) / ((p - 1 : ℝ) * (1 - α))) ^ ((1 : ℝ) / p)`. -/
theorem gawlikMu_eq_div {p : ℕ} {α : ℝ} (hp : 2 ≤ p) (hα : α ≠ 1) :
    gawlikMu p α = ((α - α ^ p) / ((p - 1 : ℝ) * (1 - α))) ^ ((1 : ℝ) / p) := by
  rw [gawlikMu_def]
  have h1α : (1 : ℝ) - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hp1 : ((p : ℝ) - 1) ≠ 0 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  congr 1
  have hgeom : (∑ j ∈ Finset.range (p - 1), α ^ j) * (1 - α) = 1 - α ^ (p - 1) :=
    geom_sum_mul_neg α (p - 1)
  have hpow : α * α ^ (p - 1) = α ^ p := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hnum : (α * ∑ j ∈ Finset.range (p - 1), α ^ j) * (1 - α) = α - α ^ p := by
    calc (α * ∑ j ∈ Finset.range (p - 1), α ^ j) * (1 - α)
        = α * ((∑ j ∈ Finset.range (p - 1), α ^ j) * (1 - α)) := by ring
      _ = α * (1 - α ^ (p - 1)) := by rw [hgeom]
      _ = α - α * α ^ (p - 1) := by ring
      _ = α - α ^ p := by rw [hpow]
  field_simp [h1α, hp1]
  exact hnum

/-- Scalar parameter sequence $\alpha_k$ in Gawlik's composite $p$th-root iteration. -/
noncomputable def gawlikAlpha (p : ℕ) (α₀ : ℝ) : ℕ → ℝ
  | 0 => α₀
  | k + 1 =>
    let α := gawlikAlpha p α₀ k
    let μ := gawlikMu p α
    (p * α) / ((p - 1) * μ + μ ^ (1 - (p : ℤ)) * α ^ p)

/-- Base case `gawlikAlpha p α₀ 0 = α₀`. -/
@[simp, grind =]
theorem gawlikAlpha_zero (p : ℕ) (α₀ : ℝ) : gawlikAlpha p α₀ 0 = α₀ := by rfl

/-- Recurrence step for `PaperLib.NumericalAnalysis.gawlikAlpha`. -/
theorem gawlikAlpha_succ (p : ℕ) (α₀ : ℝ) (k : ℕ) :
    gawlikAlpha p α₀ (k + 1) =
      (p * gawlikAlpha p α₀ k) /
        ((p - 1) * gawlikMu p (gawlikAlpha p α₀ k) +
          gawlikMu p (gawlikAlpha p α₀ k) ^ (1 - (p : ℤ)) * gawlikAlpha p α₀ k ^ p) := by rfl

/-- Unscaled rational iterate sequence $f_k(x)$ in Gawlik's composite $p$th-root iteration. -/
noncomputable def gawlikIter (p : ℕ) (α₀ x : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    let μ := gawlikMu p (gawlikAlpha p α₀ k)
    let f := gawlikIter p α₀ x k
    ((p - 1) * μ * f + x / (μ ^ (p - 1) * f ^ (p - 1))) / p

/-- Base case `gawlikIter p α₀ x 0 = 1`. -/
@[simp, grind =]
theorem gawlikIter_zero (p : ℕ) (α₀ x : ℝ) : gawlikIter p α₀ x 0 = 1 := by rfl

/-- Recurrence step for `PaperLib.NumericalAnalysis.gawlikIter`. -/
theorem gawlikIter_succ (p : ℕ) (α₀ x : ℝ) (k : ℕ) :
    gawlikIter p α₀ x (k + 1) =
      ((p - 1) * gawlikMu p (gawlikAlpha p α₀ k) * gawlikIter p α₀ x k +
        x / (gawlikMu p (gawlikAlpha p α₀ k) ^ (p - 1) * gawlikIter p α₀ x k ^ (p - 1))) / p := by
  rfl

/-- Relative-error-centered scaled Gawlik approximant
$g_k(x) = \frac{2 \alpha_k}{1 + \alpha_k} f_k(x)$. -/
noncomputable def gawlikScaledIter (p : ℕ) (α₀ x : ℝ) (k : ℕ) : ℝ :=
  (2 * gawlikAlpha p α₀ k / (1 + gawlikAlpha p α₀ k)) * gawlikIter p α₀ x k

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.gawlikScaledIter`. -/
theorem gawlikScaledIter_def (p : ℕ) (α₀ x : ℝ) (k : ℕ) :
    gawlikScaledIter p α₀ x k =
      (2 * gawlikAlpha p α₀ k / (1 + gawlikAlpha p α₀ k)) * gawlikIter p α₀ x k := by rfl

/-- Base case `gawlikScaledIter p α₀ x 0 = 2 * α₀ / (1 + α₀)`. -/
@[simp, grind =]
theorem gawlikScaledIter_zero (p : ℕ) (α₀ x : ℝ) :
    gawlikScaledIter p α₀ x 0 = 2 * α₀ / (1 + α₀) := by
  simp [gawlikScaledIter_def]

end Definitions

/-! ### 2. Exact Algebraic and Monotonicity Theory of $(\mu_k, \alpha_k)$ -/

section ParameterTheory

/-- Polynomial identity $(1 - t)^2 \sum_{j=0}^{m-1} (j + 1) t^j = m t^{m+1} - (m + 1) t^m + 1$
for all $m \ge 1$ and $t \in \mathbb{R}$. -/
private theorem one_sub_sq_mul_sum_succ_eq {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    (1 - t) ^ 2 * ∑ j ∈ Finset.range m, (j + 1 : ℝ) * t ^ j =
      (m : ℝ) * t ^ (m + 1) - (m + 1 : ℝ) * t ^ m + 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hm with h1 | hm'
    · rw [← h1]
      simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero,
        zero_add, pow_zero, mul_one, Nat.cast_one, one_mul]
      ring
    · rw [Finset.sum_range_succ, mul_add, ih (by omega)]
      push_cast
      ring

/-- Specialized polynomial factorization for $m = p - 1$ ($p \ge 2$). -/
private theorem one_sub_sq_mul_sum_succ_sub_one {p : ℕ} (hp : 2 ≤ p) (t : ℝ) :
    (1 - t) ^ 2 * ∑ j ∈ Finset.range (p - 1), (j + 1 : ℝ) * t ^ j =
      ((p : ℝ) - 1) * t ^ p - (p : ℝ) * t ^ (p - 1) + 1 := by
  have hp1 : 1 ≤ p := by omega
  have hpoly := one_sub_sq_mul_sum_succ_eq (m := p - 1) (by omega) t
  have hcast1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp1, Nat.cast_one]
  have hcast2 : ((p : ℝ) - 1 + 1) = (p : ℝ) := by ring
  have hpow : t ^ ((p - 1) + 1) = t ^ p := by rw [Nat.sub_add_cancel hp1]
  rwa [hcast1, hcast2, hpow] at hpoly

private theorem zpow_one_sub_nat {p : ℕ} (hp : 1 ≤ p) (t : ℝ) :
    t ^ (1 - (p : ℤ)) = (t ^ (p - 1))⁻¹ := by
  have hexp : (1 : ℤ) - (p : ℤ) = -((p - 1 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_neg, zpow_natCast]

private theorem zpow_neg_nat_sub_one {p : ℕ} (hp : 1 ≤ p) (t : ℝ) :
    t ^ (-(p - 1 : ℤ)) = (t ^ (p - 1))⁻¹ := by
  have hexp : -(p - 1 : ℤ) = -((p - 1 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_neg, zpow_natCast]

private theorem pow_sub_one_mul {p : ℕ} (hp : 1 ≤ p) (t : ℝ) : t ^ (p - 1) * t = t ^ p := by
  rw [← pow_succ, Nat.sub_add_cancel hp]

private theorem mul_pow_sub_one {p : ℕ} (hp : 1 ≤ p) (t : ℝ) : t * t ^ (p - 1) = t ^ p := by
  rw [← pow_succ', Nat.sub_add_cancel hp]

/-- Exact $p$th-power identity for `PaperLib.NumericalAnalysis.gawlikMu` when `2 ≤ p` and
`0 ≤ α`. -/
theorem gawlikMu_pow {p : ℕ} {α : ℝ} (hp : 2 ≤ p) (hα : 0 ≤ α) :
    gawlikMu p α ^ p = (α * ∑ j ∈ Finset.range (p - 1), α ^ j) / (p - 1 : ℝ) := by
  rw [gawlikMu_def]
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hsum : 0 ≤ ∑ j ∈ Finset.range (p - 1), α ^ j :=
    Finset.sum_nonneg fun j _ ↦ pow_nonneg hα j
  have hbase : 0 ≤ (α * ∑ j ∈ Finset.range (p - 1), α ^ j) / (p - 1 : ℝ) :=
    div_nonneg (mul_nonneg hα hsum) hp1.le
  simpa only [one_div] using Real.rpow_inv_natCast_pow hbase (by omega : p ≠ 0)

/-- Strict lower bound `α < gawlikMu p α` for `2 ≤ p` and `α ∈ Set.Ioo 0 1`. -/
theorem lt_gawlikMu {p : ℕ} {α : ℝ} (hp : 2 ≤ p) (hα : α ∈ Set.Ioo 0 1) :
    α < gawlikMu p α := by
  rcases hα with ⟨hα0, hα1⟩
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hsum_ge : ((p - 1 : ℕ) : ℝ) * α ^ (p - 2) ≤ ∑ j ∈ Finset.range (p - 1), α ^ j := by
    calc ((p - 1 : ℕ) : ℝ) * α ^ (p - 2)
        = ∑ _j ∈ Finset.range (p - 1), α ^ (p - 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range (p - 1), α ^ j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          exact pow_le_pow_of_le_one hα0.le hα1.le (by omega)
  have hp1_nat : 1 ≤ p := by omega
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp1_nat, Nat.cast_one]
  have hpow_le : α ^ (p - 1) ≤ gawlikMu p α ^ p := by
    rw [gawlikMu_pow hp hα0.le, le_div_iff₀ hp1_pos]
    have hpow_eq : α ^ (p - 1) = α * α ^ (p - 2) := by
      rw [← pow_succ', show (p - 2) + 1 = p - 1 by omega]
    calc α ^ (p - 1) * ((p : ℝ) - 1)
        = α * (((p - 1 : ℕ) : ℝ) * α ^ (p - 2)) := by rw [hpow_eq, hcast]; ring
      _ ≤ α * ∑ j ∈ Finset.range (p - 1), α ^ j :=
          mul_le_mul_of_nonneg_left hsum_ge hα0.le
  have hpow_lt : α ^ p < α ^ (p - 1) := by
    rw [← pow_sub_one_mul hp1_nat]
    exact mul_lt_of_lt_one_right (pow_pos hα0 _) hα1
  have hμ_nonneg : 0 ≤ gawlikMu p α := by
    rw [gawlikMu_def]
    exact Real.rpow_nonneg (div_nonneg (mul_nonneg hα0.le
      (Finset.sum_nonneg fun j _ ↦ pow_nonneg hα0.le j)) hp1_pos.le) _
  exact lt_of_pow_lt_pow_left₀ p hμ_nonneg (hpow_lt.trans_le hpow_le)

/-- Upper bound `gawlikMu p α ≤ α ^ ((1 : ℝ) / p)` for `2 ≤ p` and `α ∈ Set.Ioo 0 1`. -/
theorem gawlikMu_le_rpow {p : ℕ} {α : ℝ} (hp : 2 ≤ p) (hα : α ∈ Set.Ioo 0 1) :
    gawlikMu p α ≤ α ^ ((1 : ℝ) / p) := by
  rcases hα with ⟨hα0, hα1⟩
  rw [gawlikMu_def]
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hp1_nat : 1 ≤ p := by omega
  have hsum_le : ∑ j ∈ Finset.range (p - 1), α ^ j ≤ (p : ℝ) - 1 := by
    calc ∑ j ∈ Finset.range (p - 1), α ^ j
        ≤ ∑ _j ∈ Finset.range (p - 1), (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ pow_le_one₀ hα0.le hα1.le
      _ = (p : ℝ) - 1 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
            Nat.cast_sub hp1_nat, Nat.cast_one]
  have hbase_le : (α * ∑ j ∈ Finset.range (p - 1), α ^ j) / (p - 1 : ℝ) ≤ α := by
    rw [div_le_iff₀ hp1_pos]
    exact mul_le_mul_of_nonneg_left hsum_le hα0.le
  have hbase_nonneg : 0 ≤ (α * ∑ j ∈ Finset.range (p - 1), α ^ j) / (p - 1 : ℝ) :=
    div_nonneg (mul_nonneg hα0.le (Finset.sum_nonneg fun j _ ↦ pow_nonneg hα0.le j)) hp1_pos.le
  exact Real.rpow_le_rpow hbase_nonneg hbase_le (by positivity)

/-- Strict upper bound `gawlikMu p α < 1` for `2 ≤ p` and `α ∈ Set.Ioo 0 1`. -/
theorem gawlikMu_lt_one {p : ℕ} {α : ℝ} (hp : 2 ≤ p) (hα : α ∈ Set.Ioo 0 1) :
    gawlikMu p α < 1 := by
  have hp_pos : (0 : ℝ) < (1 : ℝ) / p :=
    div_pos zero_lt_one (by exact_mod_cast (by omega : 0 < p))
  calc gawlikMu p α
      ≤ α ^ ((1 : ℝ) / p) := gawlikMu_le_rpow hp hα
    _ < (1 : ℝ) ^ ((1 : ℝ) / p) := Real.rpow_lt_rpow hα.1.le hα.2 hp_pos
    _ = 1 := Real.one_rpow _

/-- Membership `gawlikMu p α ∈ Set.Ioo 0 1` for `2 ≤ p` and `α ∈ Set.Ioo 0 1`. -/
theorem gawlikMu_mem_Ioo {p : ℕ} {α : ℝ} (hp : 2 ≤ p) (hα : α ∈ Set.Ioo 0 1) :
    gawlikMu p α ∈ Set.Ioo 0 1 :=
  ⟨hα.1.trans (lt_gawlikMu hp hα), gawlikMu_lt_one hp hα⟩

/-- Simplified step identity
`gawlikAlpha p α₀ (k + 1) = (p * μ_k ^ (p - 1)) / ((p - 1) * μ_k ^ p + 1)`
whenever `2 ≤ p` and `gawlikAlpha p α₀ k ∈ Set.Ioo 0 1`. -/
theorem gawlikAlpha_succ_eq {p : ℕ} {α₀ : ℝ} (hp : 2 ≤ p) {k : ℕ}
    (hk : gawlikAlpha p α₀ k ∈ Set.Ioo 0 1) :
    gawlikAlpha p α₀ (k + 1) =
      (p * gawlikMu p (gawlikAlpha p α₀ k) ^ (p - 1)) /
        ((p - 1) * gawlikMu p (gawlikAlpha p α₀ k) ^ p + 1) := by
  set α := gawlikAlpha p α₀ k
  set μ := gawlikMu p α
  have hα0 : 0 < α := hk.1
  have hμ0 : 0 < μ := (gawlikMu_mem_Ioo hp hk).1
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  -- Step 1: Relate `(p - 1) * μ ^ p + α ^ p` to `(p - 1) * μ ^ p + 1`.
  have hμp : ((p : ℝ) - 1) * μ ^ p = α * ∑ j ∈ Finset.range (p - 1), α ^ j := by
    rw [gawlikMu_pow hp hα0.le, mul_div_cancel₀ _ hp1_pos.ne']
  have hid : ((p : ℝ) - 1) * μ ^ p + α ^ p = α * (((p : ℝ) - 1) * μ ^ p + 1) := by
    rw [hμp]
    have hsum1 : α * ∑ j ∈ Finset.range (p - 1), α ^ j =
        ∑ j ∈ Finset.range (p - 1), α ^ (j + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (pow_succ' α j).symm
    have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    have hsum2 : ∑ j ∈ Finset.range p, α ^ (j + 1) =
        α * (1 + ∑ j ∈ Finset.range (p - 1), α ^ (j + 1)) := by
      conv_lhs => rw [hp_eq, Finset.sum_range_succ']
      simp only [pow_zero, pow_succ', ← Finset.mul_sum]
      ring
    calc α * ∑ j ∈ Finset.range (p - 1), α ^ j + α ^ p
        = ∑ j ∈ Finset.range (p - 1), α ^ (j + 1) + α ^ ((p - 1) + 1) := by
          rw [hsum1, ← hp_eq]
      _ = ∑ j ∈ Finset.range p, α ^ (j + 1) := by
          conv_rhs => rw [hp_eq, Finset.sum_range_succ]
      _ = α * (α * ∑ j ∈ Finset.range (p - 1), α ^ j + 1) := by
          rw [hsum2, hsum1, add_comm]
  -- Step 2: Factor `(μ ^ (p - 1))⁻¹ * α` out of the recurrence denominator.
  have hμpow_ne : μ ^ (p - 1) ≠ 0 := pow_ne_zero _ hμ0.ne'
  have hden_ne : ((p : ℝ) - 1) * μ ^ p + 1 ≠ 0 := by positivity
  have hden1 : ((p : ℝ) - 1) * μ + μ ^ (1 - (p : ℤ)) * α ^ p =
      (μ ^ (p - 1))⁻¹ * α * (((p : ℝ) - 1) * μ ^ p + 1) := by
    rw [zpow_one_sub_nat (by omega)]
    field_simp [hμpow_ne]
    rw [← hid, mul_assoc, mul_pow_sub_one (by omega)]
  rw [gawlikAlpha_succ]
  change (p * α) / (((p : ℝ) - 1) * μ + μ ^ (1 - (p : ℤ)) * α ^ p) =
    (p * μ ^ (p - 1)) / (((p : ℝ) - 1) * μ ^ p + 1)
  rw [hden1]
  field_simp [hα0.ne', hμpow_ne, hden_ne]

/-- Exact error-factorization identity for `1 - gawlikAlpha p α₀ (k + 1)` whenever `2 ≤ p` and
`gawlikAlpha p α₀ k ∈ Set.Ioo 0 1`. -/
theorem one_sub_gawlikAlpha_succ_eq {p : ℕ} {α₀ : ℝ} (hp : 2 ≤ p) {k : ℕ}
    (hk : gawlikAlpha p α₀ k ∈ Set.Ioo 0 1) :
    1 - gawlikAlpha p α₀ (k + 1) =
      ((1 - gawlikMu p (gawlikAlpha p α₀ k)) ^ 2 *
        ∑ j ∈ Finset.range (p - 1), (j + 1 : ℝ) * gawlikMu p (gawlikAlpha p α₀ k) ^ j) /
        ((p - 1) * gawlikMu p (gawlikAlpha p α₀ k) ^ p + 1) := by
  rw [gawlikAlpha_succ_eq hp hk]
  set μ := gawlikMu p (gawlikAlpha p α₀ k)
  have hμ0 : 0 < μ := (gawlikMu_mem_Ioo hp hk).1
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hden_ne : ((p : ℝ) - 1) * μ ^ p + 1 ≠ 0 := by positivity
  have hpoly := one_sub_sq_mul_sum_succ_sub_one hp μ
  rw [one_sub_div hden_ne]
  congr 1
  linarith [hpoly]

/-- Invariance of `Set.Ioo 0 1` along `gawlikAlpha p α₀` for `2 ≤ p` and `α₀ ∈ Set.Ioo 0 1`. -/
theorem gawlikAlpha_mem_Ioo {p : ℕ} {α₀ : ℝ} (hp : 2 ≤ p) (hα₀ : α₀ ∈ Set.Ioo 0 1) (k : ℕ) :
    gawlikAlpha p α₀ k ∈ Set.Ioo 0 1 := by
  induction k with
  | zero => simpa using hα₀
  | succ k ih =>
    have hμ := gawlikMu_mem_Ioo hp ih
    set μ := gawlikMu p (gawlikAlpha p α₀ k)
    have hμ0 : 0 < μ := hμ.1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    refine ⟨?_, ?_⟩
    · rw [gawlikAlpha_succ_eq hp ih]
      positivity
    · rw [← sub_pos, one_sub_gawlikAlpha_succ_eq hp ih]
      have h1μ : 0 < 1 - μ := sub_pos.mpr hμ.2
      have hsum : 0 < ∑ j ∈ Finset.range (p - 1), (j + 1 : ℝ) * μ ^ j := by
        refine Finset.sum_pos (fun j _ ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
        positivity
      positivity

/-- Strict single-step increase `gawlikAlpha p α₀ k < gawlikAlpha p α₀ (k + 1)` for `2 ≤ p` and
`α₀ ∈ Set.Ioo 0 1`. -/
theorem gawlikAlpha_lt_succ {p : ℕ} {α₀ : ℝ} (hp : 2 ≤ p) (hα₀ : α₀ ∈ Set.Ioo 0 1) (k : ℕ) :
    gawlikAlpha p α₀ k < gawlikAlpha p α₀ (k + 1) := by
  have hk := gawlikAlpha_mem_Ioo hp hα₀ k
  have hμ := gawlikMu_mem_Ioo hp hk
  set α := gawlikAlpha p α₀ k
  set μ := gawlikMu p α
  have hα0 : 0 < α := hk.1
  have hμ0 : 0 < μ := hμ.1
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hα_lt_μ : α < μ := lt_gawlikMu hp hk
  have hpow1 : α ^ (p - 1) < μ ^ (p - 1) :=
    pow_lt_pow_left₀ hα_lt_μ hα0.le (by omega : p - 1 ≠ 0)
  have hpow2 : α ^ p < α ^ (p - 1) := by
    rw [← pow_sub_one_mul (by omega)]
    exact mul_lt_of_lt_one_right (pow_pos hα0 _) hk.2
  have hzpow : μ ^ (1 - (p : ℤ)) * α ^ p < 1 := by
    rw [zpow_one_sub_nat (by omega), inv_mul_lt_one₀ (pow_pos hμ0 _)]
    exact hpow2.trans hpow1
  have hterm1 : ((p : ℝ) - 1) * μ < (p : ℝ) - 1 :=
    mul_lt_of_lt_one_right hp1_pos hμ.2
  have hden_lt : ((p : ℝ) - 1) * μ + μ ^ (1 - (p : ℤ)) * α ^ p < p := by linarith
  have hden_pos : 0 < ((p : ℝ) - 1) * μ + μ ^ (1 - (p : ℤ)) * α ^ p := by
    have : 0 < μ ^ (1 - (p : ℤ)) := zpow_pos hμ0 _
    positivity
  rw [gawlikAlpha_succ]
  refine (lt_div_iff₀ hden_pos).mpr ?_
  calc gawlikAlpha p α₀ k * (((p : ℝ) - 1) * μ + μ ^ (1 - (p : ℤ)) * α ^ p)
      = α * (((p : ℝ) - 1) * μ + μ ^ (1 - (p : ℤ)) * α ^ p) := rfl
    _ < α * p := mul_lt_mul_of_pos_left hden_lt hα0
    _ = p * gawlikAlpha p α₀ k := mul_comm _ _

/-- Strict monotonicity of `k ↦ gawlikAlpha p α₀ k` for `2 ≤ p` and `α₀ ∈ Set.Ioo 0 1`. -/
theorem gawlikAlpha_strictMono {p : ℕ} {α₀ : ℝ} (hp : 2 ≤ p) (hα₀ : α₀ ∈ Set.Ioo 0 1) :
    StrictMono (gawlikAlpha p α₀) :=
  strictMono_nat_of_lt_succ (gawlikAlpha_lt_succ hp hα₀)

/-- Sum of `j + 1` over `j ∈ Finset.range m` equals `m * (m + 1) / 2`. -/
private theorem sum_range_succ_eq (m : ℕ) :
    ∑ j ∈ Finset.range m, (j + 1 : ℝ) = (m : ℝ) * (m + 1 : ℝ) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Quadratic error contraction
`1 - gawlikAlpha p α₀ (k + 1) ≤ ((p * (p - 1) : ℝ) / 2) * (1 - gawlikAlpha p α₀ k) ^ 2`
for `2 ≤ p`, `α₀ ∈ Set.Ioo 0 1`, and all `k : ℕ`. -/
theorem one_sub_gawlikAlpha_succ_le {p : ℕ} {α₀ : ℝ} (hp : 2 ≤ p)
    (hα₀ : α₀ ∈ Set.Ioo 0 1) (k : ℕ) :
    1 - gawlikAlpha p α₀ (k + 1) ≤
      ((p * (p - 1) : ℝ) / 2) * (1 - gawlikAlpha p α₀ k) ^ 2 := by
  have hk := gawlikAlpha_mem_Ioo hp hα₀ k
  have hμ := gawlikMu_mem_Ioo hp hk
  rw [one_sub_gawlikAlpha_succ_eq hp hk]
  set α := gawlikAlpha p α₀ k
  set μ := gawlikMu p α
  have hμ0 : 0 < μ := hμ.1
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp1_nat : 1 ≤ p := by omega
  have hden_ge : (1 : ℝ) ≤ ((p : ℝ) - 1) * μ ^ p + 1 := by
    have hnonneg : 0 ≤ ((p : ℝ) - 1) * μ ^ p := by positivity
    linarith
  have hsum_le : ∑ j ∈ Finset.range (p - 1), (j + 1 : ℝ) * μ ^ j ≤
      ((p * (p - 1) : ℝ) / 2) := by
    calc ∑ j ∈ Finset.range (p - 1), (j + 1 : ℝ) * μ ^ j
        ≤ ∑ j ∈ Finset.range (p - 1), (j + 1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hμ0.le hμ.2.le)
      _ = ((p - 1 : ℕ) : ℝ) * (((p - 1 : ℕ) : ℝ) + 1) / 2 := sum_range_succ_eq (p - 1)
      _ = ((p * (p - 1) : ℝ) / 2) := by
          rw [Nat.cast_sub hp1_nat, Nat.cast_one]
          ring
  have hsq_le : (1 - μ) ^ 2 ≤ (1 - α) ^ 2 := by
    have h1μ : 0 ≤ 1 - μ := sub_nonneg.mpr hμ.2.le
    have hle : 1 - μ ≤ 1 - α := sub_le_sub_left (lt_gawlikMu hp hk).le 1
    exact pow_le_pow_left₀ h1μ hle 2
  have hnum_le : (1 - μ) ^ 2 * ∑ j ∈ Finset.range (p - 1), (j + 1 : ℝ) * μ ^ j ≤
      ((p * (p - 1) : ℝ) / 2) * (1 - α) ^ 2 := by
    calc (1 - μ) ^ 2 * ∑ j ∈ Finset.range (p - 1), (j + 1 : ℝ) * μ ^ j
        ≤ (1 - α) ^ 2 * ((p * (p - 1) : ℝ) / 2) :=
          mul_le_mul hsq_le hsum_le
            (Finset.sum_nonneg fun j _ ↦ by positivity) (sq_nonneg _)
      _ = ((p * (p - 1) : ℝ) / 2) * (1 - α) ^ 2 := mul_comm _ _
  have hnum_nonneg :
      0 ≤ (1 - μ) ^ 2 * ∑ j ∈ Finset.range (p - 1), (j + 1 : ℝ) * μ ^ j := by
    refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ ↦ ?_)
    positivity
  exact (div_le_self hnum_nonneg hden_ge).trans hnum_le

/-- Convergence `gawlikAlpha p α₀ k → 1` as `k → ∞` for `2 ≤ p` and `α₀ ∈ Set.Ioo 0 1`. -/
theorem tendsto_gawlikAlpha_atTop {p : ℕ} {α₀ : ℝ} (hp : 2 ≤ p) (hα₀ : α₀ ∈ Set.Ioo 0 1) :
    Filter.Tendsto (gawlikAlpha p α₀) Filter.atTop (nhds 1) := by
  -- Step 1: Extract the monotone limit `L ∈ (0, 1]`.
  have hmono : Monotone (gawlikAlpha p α₀) := (gawlikAlpha_strictMono hp hα₀).monotone
  have hbdd : BddAbove (Set.range (gawlikAlpha p α₀)) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (gawlikAlpha_mem_Ioo hp hα₀ k).2.le⟩
  set L := ⨆ k, gawlikAlpha p α₀ k
  have htend : Filter.Tendsto (gawlikAlpha p α₀) Filter.atTop (nhds L) :=
    tendsto_atTop_ciSup hmono hbdd
  have hL_pos : 0 < L :=
    lt_of_lt_of_le hα₀.1 (by simpa using le_ciSup hbdd 0)
  have hL_le : L ≤ 1 :=
    ciSup_le fun k ↦ (gawlikAlpha_mem_Ioo hp hα₀ k).2.le
  -- Step 2: Show the update map is continuous at `L`, hence `L` is a fixed point.
  let g : ℝ → ℝ := fun α ↦
    (p * α) / ((p - 1) * gawlikMu p α + gawlikMu p α ^ (1 - (p : ℤ)) * α ^ p)
  have hμ_cont : Continuous (gawlikMu p) := by
    unfold gawlikMu
    refine Continuous.rpow_const ?_ fun _ ↦ Or.inr (by positivity)
    exact (continuous_id.mul (by fun_prop)).div_const _
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hμL_pos : 0 < gawlikMu p L := by
    rw [gawlikMu_def]
    have hsum : 0 < ∑ j ∈ Finset.range (p - 1), L ^ j :=
      Finset.sum_pos (fun j _ ↦ pow_pos hL_pos j) ⟨0, Finset.mem_range.mpr (by omega)⟩
    exact Real.rpow_pos_of_pos (div_pos (mul_pos hL_pos hsum) hp1_pos) _
  have hdenL_ne :
      ((p : ℝ) - 1) * gawlikMu p L + gawlikMu p L ^ (1 - (p : ℤ)) * L ^ p ≠ 0 := by
    have : 0 < gawlikMu p L ^ (1 - (p : ℤ)) := zpow_pos hμL_pos _
    positivity
  have hg_cont : ContinuousAt g L := by
    refine ContinuousAt.div (continuousAt_const.mul continuousAt_id) ?_ hdenL_ne
    refine ContinuousAt.add (continuousAt_const.mul hμ_cont.continuousAt) ?_
    exact ((continuousAt_zpow₀ _ _ (Or.inl hμL_pos.ne')).comp hμ_cont.continuousAt).mul
      (continuous_pow p).continuousAt
  have htend_shift : Filter.Tendsto (fun k ↦ gawlikAlpha p α₀ (k + 1)) Filter.atTop (nhds L) :=
    htend.comp (Filter.tendsto_add_atTop_nat 1)
  have htend_comp : Filter.Tendsto (fun k ↦ g (gawlikAlpha p α₀ k)) Filter.atTop (nhds (g L)) :=
    hg_cont.tendsto.comp htend
  have hfix : g L = L := tendsto_nhds_unique htend_comp htend_shift
  -- Step 3: Rule out `L < 1` via strict single-step increase.
  suffices hL1 : L = 1 by rwa [hL1] at htend
  by_contra hne
  have hL_lt : L < 1 := lt_of_le_of_ne hL_le hne
  have hlt : L < gawlikAlpha p L 1 := gawlikAlpha_lt_succ hp ⟨hL_pos, hL_lt⟩ 0
  have heq1 : gawlikAlpha p L 1 = g L := rfl
  linarith

end ParameterTheory

/-! ### 3. Direct Inductive Enclosure and Doubly Exponential Error Bounds -/

section EnclosureAndConvergence

/-- Auxiliary convex function $\varphi(t) = ((p - 1) t + t^{-(p - 1)}) / p$ on $(0, \infty)$. -/
private noncomputable def gawlikPhi (p : ℕ) (t : ℝ) : ℝ :=
  ((p - 1 : ℝ) * t + t ^ (-(p - 1 : ℤ))) / (p : ℝ)

private theorem gawlikPhi_ge_one {p : ℕ} (hp : 2 ≤ p) {t : ℝ} (ht : 0 < t) :
    1 ≤ gawlikPhi p t := by
  rw [gawlikPhi, one_le_div (by exact_mod_cast (by omega : 0 < p))]
  have hpoly := one_sub_sq_mul_sum_succ_sub_one hp t
  have hnonneg : 0 ≤ (1 - t) ^ 2 * ∑ j ∈ Finset.range (p - 1), (j + 1 : ℝ) * t ^ j := by
    refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ ↦ ?_)
    positivity
  have htpow_pos : 0 < t ^ (p - 1) := pow_pos ht _
  rw [zpow_neg_nat_sub_one (by omega), ← sub_nonneg]
  have hident : ((p : ℝ) - 1) * t + (t ^ (p - 1))⁻¹ - (p : ℝ) =
      (((p : ℝ) - 1) * t ^ p - (p : ℝ) * t ^ (p - 1) + 1) / t ^ (p - 1) := by
    field_simp [htpow_pos.ne']
    rw [mul_assoc, mul_pow_sub_one (by omega)]
    ring
  rw [hident, ← hpoly]
  exact div_nonneg hnonneg htpow_pos.le

private theorem convexOn_gawlikPhi {p : ℕ} (hp : 2 ≤ p) :
    ConvexOn ℝ (Set.Ioi 0) (gawlikPhi p) := by
  have hp1_nonneg : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hp_inv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have h1 : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ ((p : ℝ) - 1) * t) :=
    (convexOn_id (convex_Ioi (0 : ℝ))).smul hp1_nonneg
  have h2 : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ t ^ (-(p - 1 : ℤ))) :=
    convexOn_zpow (-(p - 1 : ℤ))
  have h3 : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ ((p : ℝ) - 1) * t + t ^ (-(p - 1 : ℤ))) :=
    h1.add h2
  have h4 := h3.smul hp_inv_nonneg
  have heq : (fun t : ℝ ↦ (p : ℝ)⁻¹ • (((p : ℝ) - 1) * t + t ^ (-(p - 1 : ℤ)))) =
      gawlikPhi p := by
    ext t
    rw [smul_eq_mul, gawlikPhi, div_eq_inv_mul]
  rwa [heq] at h4

private theorem gawlikPhi_mu_eq {p : ℕ} {α₀ : ℝ} (hp : 2 ≤ p) {k : ℕ}
    (hk : gawlikAlpha p α₀ k ∈ Set.Ioo 0 1) :
    gawlikPhi p (gawlikMu p (gawlikAlpha p α₀ k)) = 1 / gawlikAlpha p α₀ (k + 1) := by
  rw [gawlikAlpha_succ_eq hp hk, one_div_div, gawlikPhi]
  set μ := gawlikMu p (gawlikAlpha p α₀ k)
  have hμ0 : 0 < μ := (gawlikMu_mem_Ioo hp hk).1
  have hμpow_ne : μ ^ (p - 1) ≠ 0 := pow_ne_zero _ hμ0.ne'
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  rw [zpow_neg_nat_sub_one (by omega)]
  field_simp [hμpow_ne, hp0]
  rw [mul_assoc, mul_pow_sub_one (by omega)]

private theorem gawlikPhi_mu_div_alpha_eq {p : ℕ} {α₀ : ℝ} (hp : 2 ≤ p) {k : ℕ}
    (hk : gawlikAlpha p α₀ k ∈ Set.Ioo 0 1) :
    gawlikPhi p (gawlikMu p (gawlikAlpha p α₀ k) / gawlikAlpha p α₀ k) =
      1 / gawlikAlpha p α₀ (k + 1) := by
  rw [gawlikAlpha_succ, one_div_div, gawlikPhi]
  set α := gawlikAlpha p α₀ k
  set μ := gawlikMu p α
  have hα0 : 0 < α := hk.1
  have hzpow : (μ / α) ^ (-(p - 1 : ℤ)) = μ ^ (1 - (p : ℤ)) * α ^ (p - 1) := by
    rw [zpow_neg_nat_sub_one (by omega), zpow_one_sub_nat (by omega), div_pow, inv_div]
    ring
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  rw [hzpow]
  field_simp [hα0.ne', hp0]
  rw [mul_right_comm α (μ ^ (1 - (p : ℤ))) (α ^ (p - 1)), mul_pow_sub_one (by omega),
    mul_comm (α ^ p)]

/-- Direct inductive enclosure of the unscaled Gawlik iterate on all of `[α₀ ^ p, 1]`:
for `2 ≤ p`, `α₀ ∈ Set.Ioo 0 1`, `x ∈ Set.Icc (α₀ ^ p) 1`, and all `k : ℕ`,
`gawlikIter p α₀ x k / x ^ ((1 : ℝ) / p) ∈ Set.Icc 1 (1 / gawlikAlpha p α₀ k)`. -/
theorem gawlikIter_div_rpow_mem_Icc {p : ℕ} {α₀ x : ℝ} (hp : 2 ≤ p)
    (hα₀ : α₀ ∈ Set.Ioo 0 1) (hx : x ∈ Set.Icc (α₀ ^ p) 1) (k : ℕ) :
    gawlikIter p α₀ x k / x ^ ((1 : ℝ) / p) ∈ Set.Icc 1 (1 / gawlikAlpha p α₀ k) := by
  -- Step 1: Establish basic bounds on `r = x ^ (1 / p)`.
  rcases hx with ⟨hx_low, hx_high⟩
  have hα0 : 0 < α₀ := hα₀.1
  have hx0 : 0 < x := lt_of_lt_of_le (pow_pos hα0 p) hx_low
  set r := x ^ ((1 : ℝ) / p)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hx0 _
  have hr_pow : r ^ p = x := by
    dsimp only [r]
    simpa only [one_div] using Real.rpow_inv_natCast_pow hx0.le (by omega : p ≠ 0)
  have hr_ge : α₀ ≤ r := by
    refine le_of_pow_le_pow_left₀ (by omega : p ≠ 0) hr_pos.le ?_
    rwa [hr_pow]
  have hr_le : r ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow hx0.le hx_high (by positivity : (0 : ℝ) ≤ (1 : ℝ) / p)
  -- Step 2: Induct on `k` using `u_{k+1} = φ(μ_k * u_k)` and convexity of `φ`.
  induction k with
  | zero =>
    rw [gawlikIter_zero, gawlikAlpha_zero]
    exact ⟨(one_le_div hr_pos).mpr hr_le, one_div_le_one_div_of_le hα0 hr_ge⟩
  | succ k ih =>
    rcases ih with ⟨ih_low, ih_high⟩
    have hk := gawlikAlpha_mem_Ioo hp hα₀ k
    have hμ := gawlikMu_mem_Ioo hp hk
    set α := gawlikAlpha p α₀ k
    set μ := gawlikMu p α
    set u := gawlikIter p α₀ x k / r
    have hf_eq : gawlikIter p α₀ x k = r * u := (mul_div_cancel₀ _ hr_pos.ne').symm
    have hu_step : gawlikIter p α₀ x (k + 1) / r = gawlikPhi p (μ * u) := by
      rw [gawlikIter_succ, gawlikPhi]
      have hzpow : (μ * u) ^ (-(p - 1 : ℤ)) = (μ ^ (p - 1) * u ^ (p - 1))⁻¹ := by
        rw [zpow_neg_nat_sub_one (by omega), mul_pow]
      have hx_split : x = r ^ (p - 1) * r := by rw [← hr_pow, pow_sub_one_mul (by omega)]
      have hμ_ne : μ ≠ 0 := hμ.1.ne'
      have hu_ne : u ≠ 0 := (by linarith : 0 < u).ne'
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
      rw [hzpow]
      change (((p : ℝ) - 1) * μ * (gawlikIter p α₀ x k) +
        x / (μ ^ (p - 1) * (gawlikIter p α₀ x k) ^ (p - 1))) / p / r =
        (((p : ℝ) - 1) * (μ * u) + (μ ^ (p - 1) * u ^ (p - 1))⁻¹) / p
      rw [hf_eq, hx_split]
      field_simp [hμ_ne, hu_ne, hr_pos.ne', hp0]
      ring
    rw [hu_step]
    have hμu_pos : 0 < μ * u := mul_pos hμ.1 (by linarith)
    refine ⟨gawlikPhi_ge_one hp hμu_pos, ?_⟩
    have hmem : μ * u ∈ Set.Icc μ (μ / α) :=
      ⟨le_mul_of_one_le_right hμ.1.le ih_low,
        by rw [div_eq_mul_inv]
           exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using ih_high) hμ.1.le⟩
    have hmax := (convexOn_gawlikPhi hp).le_max_of_mem_Icc hμ.1 (div_pos hμ.1 hk.1) hmem
    rw [gawlikPhi_mu_eq hp hk, gawlikPhi_mu_div_alpha_eq hp hk, max_self] at hmax
    exact hmax

/-- Sharp relative error bound for the scaled Gawlik approximant on `[α₀ ^ p, 1]`:
`|(gawlikScaledIter p α₀ x k - x ^ ((1 : ℝ) / p)) / x ^ ((1 : ℝ) / p)| ≤`
`(1 - gawlikAlpha p α₀ k) / (1 + gawlikAlpha p α₀ k)`. -/
theorem abs_gawlikScaledIter_sub_rpow_div_le {p : ℕ} {α₀ x : ℝ} (hp : 2 ≤ p)
    (hα₀ : α₀ ∈ Set.Ioo 0 1) (hx : x ∈ Set.Icc (α₀ ^ p) 1) (k : ℕ) :
    |(gawlikScaledIter p α₀ x k - x ^ ((1 : ℝ) / p)) / x ^ ((1 : ℝ) / p)| ≤
      (1 - gawlikAlpha p α₀ k) / (1 + gawlikAlpha p α₀ k) := by
  have hk := gawlikAlpha_mem_Ioo hp hα₀ k
  have hx0 : 0 < x := lt_of_lt_of_le (pow_pos hα₀.1 p) hx.1
  set r := x ^ ((1 : ℝ) / p)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hx0 _
  rcases gawlikIter_div_rpow_mem_Icc hp hα₀ hx k with ⟨hu_low, hu_high⟩
  set α := gawlikAlpha p α₀ k
  set u := gawlikIter p α₀ x k / r
  have h1α_pos : 0 < 1 + α := by linarith [hk.1]
  have hcoeff_pos : 0 < 2 * α / (1 + α) := div_pos (by linarith [hk.1]) h1α_pos
  have hf_eq : gawlikIter p α₀ x k = r * u := (mul_div_cancel₀ _ hr_pos.ne').symm
  have hrel : (gawlikScaledIter p α₀ x k - r) / r = (2 * α / (1 + α)) * u - 1 := by
    rw [gawlikScaledIter_def]
    change (2 * α / (1 + α) * gawlikIter p α₀ x k - r) / r = (2 * α / (1 + α)) * u - 1
    rw [hf_eq]
    field_simp [hr_pos.ne']
  rw [hrel, abs_le]
  refine ⟨?_, ?_⟩
  · have hmul : 2 * α / (1 + α) * 1 ≤ (2 * α / (1 + α)) * u :=
      mul_le_mul_of_nonneg_left hu_low hcoeff_pos.le
    have hid : -((1 - α) / (1 + α)) = 2 * α / (1 + α) * 1 - 1 := by
      field_simp [h1α_pos.ne']
      ring
    linarith
  · have hmul : (2 * α / (1 + α)) * u ≤ (2 * α / (1 + α)) * (1 / α) :=
      mul_le_mul_of_nonneg_left hu_high hcoeff_pos.le
    have hid : (2 * α / (1 + α)) * (1 / α) - 1 = (1 - α) / (1 + α) := by
      field_simp [h1α_pos.ne', hk.1.ne']
      ring
    linarith

/-- Uniform doubly exponential relative error bound on `[α₀ ^ p, 1]` for all `2 ≤ p` and
`α₀ ∈ Set.Ioo 0 1`. -/
theorem gawlik_rel_error_doubly_exponential {p : ℕ} {α₀ : ℝ} (hp : 2 ≤ p)
    (hα₀ : α₀ ∈ Set.Ioo 0 1) :
    ∃ C > 0, ∃ c > 0, ∀ k : ℕ, ∀ x ∈ Set.Icc (α₀ ^ p) 1,
      |(gawlikScaledIter p α₀ x k - x ^ ((1 : ℝ) / p)) / x ^ ((1 : ℝ) / p)| ≤
        C * Real.exp (-c * (2 : ℝ) ^ k) := by
  -- Step 1: Choose `k₀` with `K * (1 - α_{k₀}) ≤ 1 / 2` and propagate quadratic contraction.
  set K : ℝ := (p * (p - 1) : ℝ) / 2
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hK_ge : (1 : ℝ) ≤ K := by
    dsimp [K]
    nlinarith
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge
  have htend := tendsto_gawlikAlpha_atTop hp hα₀
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨k₀, hk₀⟩ := htend (1 / (2 * K)) (by positivity)
  have he₀ : K * (1 - gawlikAlpha p α₀ k₀) ≤ 1 / 2 := by
    have hdist := Real.dist_eq (gawlikAlpha p α₀ k₀) 1 ▸ hk₀ k₀ le_rfl
    have hsub : 1 - gawlikAlpha p α₀ k₀ ≤ 1 / (2 * K) := (abs_lt.mp (by rwa [abs_sub_comm])).2.le
    calc K * (1 - gawlikAlpha p α₀ k₀)
        ≤ K * (1 / (2 * K)) := mul_le_mul_of_nonneg_left hsub hK_pos.le
      _ = 1 / 2 := by field_simp [hK_pos.ne']
  have htail : ∀ m : ℕ, 1 - gawlikAlpha p α₀ (k₀ + m) ≤ (1 / 2 : ℝ) ^ (2 ^ m) := by
    intro m
    have hKm : K * (1 - gawlikAlpha p α₀ (k₀ + m)) ≤ (1 / 2 : ℝ) ^ (2 ^ m) := by
      induction m with
      | zero => simpa using he₀
      | succ m ihm =>
        have hstep := one_sub_gawlikAlpha_succ_le hp hα₀ (k₀ + m)
        have hnonneg : 0 ≤ K * (1 - gawlikAlpha p α₀ (k₀ + m)) :=
          mul_nonneg hK_pos.le (sub_nonneg.mpr (gawlikAlpha_mem_Ioo hp hα₀ (k₀ + m)).2.le)
        calc K * (1 - gawlikAlpha p α₀ (k₀ + (m + 1)))
            ≤ K * (K * (1 - gawlikAlpha p α₀ (k₀ + m)) ^ 2) :=
              mul_le_mul_of_nonneg_left hstep hK_pos.le
          _ = (K * (1 - gawlikAlpha p α₀ (k₀ + m))) ^ 2 := by ring
          _ ≤ ((1 / 2 : ℝ) ^ (2 ^ m)) ^ 2 := pow_le_pow_left₀ hnonneg ihm 2
          _ = (1 / 2 : ℝ) ^ (2 ^ (m + 1)) := by
              rw [← pow_mul, pow_succ]
    calc 1 - gawlikAlpha p α₀ (k₀ + m)
        = 1 * (1 - gawlikAlpha p α₀ (k₀ + m)) := (one_mul _).symm
      _ ≤ K * (1 - gawlikAlpha p α₀ (k₀ + m)) :=
          mul_le_mul_of_nonneg_right hK_ge
            (sub_nonneg.mpr (gawlikAlpha_mem_Ioo hp hα₀ (k₀ + m)).2.le)
      _ ≤ (1 / 2 : ℝ) ^ (2 ^ m) := hKm
  -- Step 2: Conclude uniform bound for `k ≥ k₀` and `k < k₀` with `C = 2`, `c = log 2 / 2 ^ k₀`.
  refine ⟨2, by norm_num, Real.log 2 / (2 : ℝ) ^ k₀,
    div_pos (Real.log_pos one_lt_two) (by positivity), fun k x hx ↦ ?_⟩
  have hrel := abs_gawlikScaledIter_sub_rpow_div_le hp hα₀ hx k
  have hk := gawlikAlpha_mem_Ioo hp hα₀ k
  have hdiv_le : (1 - gawlikAlpha p α₀ k) / (1 + gawlikAlpha p α₀ k) ≤ 1 - gawlikAlpha p α₀ k :=
    div_le_self (sub_nonneg.mpr hk.2.le) (by linarith [hk.1])
  refine (hrel.trans hdiv_le).trans ?_
  by_cases hk_ge : k₀ ≤ k
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk_ge
    have hexp_eq : Real.exp (-(Real.log 2 / (2 : ℝ) ^ k₀) * (2 : ℝ) ^ (k₀ + m)) =
        (1 / 2 : ℝ) ^ (2 ^ m) := by
      have h2k₀ : (2 : ℝ) ^ k₀ ≠ 0 := by positivity
      have harg : -(Real.log 2 / (2 : ℝ) ^ k₀) * (2 : ℝ) ^ (k₀ + m) =
          ((2 ^ m : ℕ) : ℝ) * (-Real.log 2) := by
        rw [pow_add]
        push_cast
        field_simp [h2k₀]
      rw [harg, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num), one_div]
    rw [hexp_eq]
    calc 1 - gawlikAlpha p α₀ (k₀ + m)
        ≤ (1 / 2 : ℝ) ^ (2 ^ m) := htail m
      _ ≤ 2 * (1 / 2 : ℝ) ^ (2 ^ m) := le_mul_of_one_le_left (by positivity) (by norm_num)
  · have hk_lt : k ≤ k₀ := (Nat.lt_of_not_ge hk_ge).le
    have hpow_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k₀ := pow_le_pow_right₀ (by norm_num) hk_lt
    have hc_le : (Real.log 2 / (2 : ℝ) ^ k₀) * (2 : ℝ) ^ k ≤ Real.log 2 := by
      have hlog_nonneg : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
      calc (Real.log 2 / (2 : ℝ) ^ k₀) * (2 : ℝ) ^ k
          = Real.log 2 * ((2 : ℝ) ^ k / (2 : ℝ) ^ k₀) := by ring
        _ ≤ Real.log 2 * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hpow_le) hlog_nonneg
        _ = Real.log 2 := mul_one _
    have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-(Real.log 2 / (2 : ℝ) ^ k₀) * (2 : ℝ) ^ k) := by
      calc (1 / 2 : ℝ)
          = Real.exp (-Real.log 2) := by
            rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
        _ ≤ Real.exp (-(Real.log 2 / (2 : ℝ) ^ k₀) * (2 : ℝ) ^ k) :=
            Real.exp_le_exp.mpr (by linarith)
    calc 1 - gawlikAlpha p α₀ k
        ≤ 1 := by linarith [hk.1]
      _ = 2 * (1 / 2 : ℝ) := by norm_num
      _ ≤ 2 * Real.exp (-(Real.log 2 / (2 : ℝ) ^ k₀) * (2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hexp_ge (by norm_num)

/-- Uniform doubly exponential absolute error bound on `[α₀ ^ p, 1]` for all `2 ≤ p` and
`α₀ ∈ Set.Ioo 0 1`. -/
theorem gawlik_abs_error_doubly_exponential {p : ℕ} {α₀ : ℝ} (hp : 2 ≤ p)
    (hα₀ : α₀ ∈ Set.Ioo 0 1) :
    ∃ C > 0, ∃ c > 0, ∀ k : ℕ, ∀ x ∈ Set.Icc (α₀ ^ p) 1,
      |gawlikScaledIter p α₀ x k - x ^ ((1 : ℝ) / p)| ≤ C * Real.exp (-c * (2 : ℝ) ^ k) := by
  obtain ⟨C, hC, c, hc, hbound⟩ := gawlik_rel_error_doubly_exponential hp hα₀
  refine ⟨C, hC, c, hc, fun k x hx ↦ ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (pow_pos hα₀.1 p) hx.1
  set r := x ^ ((1 : ℝ) / p)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hx0 _
  have hr_le : r ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow hx0.le hx.2 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / p)
  have hid : gawlikScaledIter p α₀ x k - r = ((gawlikScaledIter p α₀ x k - r) / r) * r :=
    (div_mul_cancel₀ _ hr_pos.ne').symm
  calc |gawlikScaledIter p α₀ x k - r|
      = |(gawlikScaledIter p α₀ x k - r) / r * r| := by rw [← hid]
    _ = |(gawlikScaledIter p α₀ x k - r) / r| * |r| := abs_mul _ _
    _ ≤ (C * Real.exp (-c * (2 : ℝ) ^ k)) * 1 :=
        mul_le_mul (hbound k x hx) (by rwa [abs_of_pos hr_pos]) (abs_nonneg _)
          (mul_nonneg hC.le (Real.exp_pos _).le)
    _ = C * Real.exp (-c * (2 : ℝ) ^ k) := mul_one _

/-- Explicit stage-1 lower bound for `p = 2`: `α₀ ^ ((1 / 2 : ℝ) ^ k₀) ≤ gawlikAlpha 2 α₀ k₀`
for `α₀ ∈ Set.Ioo 0 1` and all `k₀ : ℕ`. -/
theorem gawlikSqrt_alpha_ge {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 1) (k₀ : ℕ) :
    α₀ ^ ((1 / 2 : ℝ) ^ k₀) ≤ gawlikAlpha 2 α₀ k₀ := by
  induction k₀ with
  | zero => simp
  | succ k₀ ih =>
    have hk₀ := gawlikAlpha_mem_Ioo (by norm_num : 2 ≤ 2) hα₀ k₀
    have hμ_eq : gawlikMu 2 (gawlikAlpha 2 α₀ k₀) = gawlikAlpha 2 α₀ k₀ ^ ((1 / 2 : ℝ)) := by
      rw [gawlikMu_def]
      norm_num
    have hstep_ge : gawlikAlpha 2 α₀ k₀ ^ ((1 / 2 : ℝ)) ≤ gawlikAlpha 2 α₀ (k₀ + 1) := by
      have hstep_eq : gawlikAlpha 2 α₀ (k₀ + 1) =
          (2 * (gawlikAlpha 2 α₀ k₀ ^ ((1 / 2 : ℝ)))) /
            ((gawlikAlpha 2 α₀ k₀ ^ ((1 / 2 : ℝ))) ^ 2 + 1) := by
        rw [gawlikAlpha_succ_eq (by norm_num : 2 ≤ 2) hk₀, hμ_eq]
        norm_num
      have hsq : (gawlikAlpha 2 α₀ k₀ ^ ((1 / 2 : ℝ))) ^ 2 = gawlikAlpha 2 α₀ k₀ := by
        simpa only [one_div, Nat.cast_ofNat] using
          Real.rpow_inv_natCast_pow hk₀.1.le (by norm_num : 2 ≠ 0)
      have hrpow_pos : 0 < gawlikAlpha 2 α₀ k₀ ^ ((1 / 2 : ℝ)) := Real.rpow_pos_of_pos hk₀.1 _
      have hden_pos : 0 < (gawlikAlpha 2 α₀ k₀ ^ ((1 / 2 : ℝ))) ^ 2 + 1 := by positivity
      rw [hstep_eq, le_div_iff₀ hden_pos]
      nlinarith [hk₀.2]
    calc α₀ ^ ((1 / 2 : ℝ) ^ (k₀ + 1))
        = (α₀ ^ ((1 / 2 : ℝ) ^ k₀)) ^ ((1 / 2 : ℝ)) := by
          rw [← Real.rpow_mul hα₀.1.le, pow_succ]
      _ ≤ gawlikAlpha 2 α₀ k₀ ^ ((1 / 2 : ℝ)) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hα₀.1.le _) ih (by norm_num)
      _ ≤ gawlikAlpha 2 α₀ (k₀ + 1) := hstep_ge

/-- Explicit two-stage lower bound for `p = 2`:
`α₀ ^ ((1 / 2 : ℝ) ^ k₀) ≤ gawlikAlpha 2 α₀ (k₀ + m)` for `α₀ ∈ Set.Ioo 0 1` and `k₀ m : ℕ`. -/
theorem gawlikSqrt_alpha_ge_of_add {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 1) (k₀ m : ℕ) :
    α₀ ^ ((1 / 2 : ℝ) ^ k₀) ≤ gawlikAlpha 2 α₀ (k₀ + m) :=
  (gawlikSqrt_alpha_ge hα₀ k₀).trans
    ((gawlikAlpha_strictMono (by norm_num : 2 ≤ 2) hα₀).monotone (Nat.le_add_right k₀ m))

/-- Explicit stage-2 quadratic contraction for `p = 2`:
`1 - gawlikAlpha 2 α₀ (k₀ + m) ≤ (1 - gawlikAlpha 2 α₀ k₀) ^ (2 ^ m)` for `α₀ ∈ Set.Ioo 0 1`
and `k₀ m : ℕ`. -/
theorem one_sub_gawlikSqrt_alpha_add_le {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 1) (k₀ m : ℕ) :
    1 - gawlikAlpha 2 α₀ (k₀ + m) ≤ (1 - gawlikAlpha 2 α₀ k₀) ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ihm =>
    have hstep := one_sub_gawlikAlpha_succ_le (by norm_num : 2 ≤ 2) hα₀ (k₀ + m)
    have hstep' : 1 - gawlikAlpha 2 α₀ (k₀ + m + 1) ≤ (1 - gawlikAlpha 2 α₀ (k₀ + m)) ^ 2 := by
      norm_num at hstep
      linarith
    have hnonneg : 0 ≤ 1 - gawlikAlpha 2 α₀ (k₀ + m) :=
      sub_nonneg.mpr (gawlikAlpha_mem_Ioo (by norm_num : 2 ≤ 2) hα₀ (k₀ + m)).2.le
    calc 1 - gawlikAlpha 2 α₀ (k₀ + (m + 1))
        = 1 - gawlikAlpha 2 α₀ ((k₀ + m) + 1) := by rw [add_assoc]
      _ ≤ (1 - gawlikAlpha 2 α₀ (k₀ + m)) ^ 2 := hstep'
      _ ≤ ((1 - gawlikAlpha 2 α₀ k₀) ^ (2 ^ m)) ^ 2 := pow_le_pow_left₀ hnonneg ihm 2
      _ = (1 - gawlikAlpha 2 α₀ k₀) ^ (2 ^ (m + 1)) := by
          rw [← pow_mul, pow_succ]

/-- Explicit two-stage relative error bound for `p = 2` in terms of `gawlikAlpha 2 α₀ k₀`:
`|(gawlikScaledIter 2 α₀ x (k₀ + m) - x ^ ((1 : ℝ) / 2)) / x ^ ((1 : ℝ) / 2)| ≤`
`(1 - gawlikAlpha 2 α₀ k₀) ^ (2 ^ m)`. -/
theorem gawlikSqrt_rel_error_le_of_add_alpha {α₀ x : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 1)
    (hx : x ∈ Set.Icc (α₀ ^ 2) 1) (k₀ m : ℕ) :
    |(gawlikScaledIter 2 α₀ x (k₀ + m) - x ^ ((1 : ℝ) / 2)) / x ^ ((1 : ℝ) / 2)| ≤
      (1 - gawlikAlpha 2 α₀ k₀) ^ (2 ^ m) := by
  have hp2 : 2 ≤ 2 := le_rfl
  have hrel := abs_gawlikScaledIter_sub_rpow_div_le hp2 hα₀ hx (k₀ + m)
  have hkm := gawlikAlpha_mem_Ioo hp2 hα₀ (k₀ + m)
  have hdiv : (1 - gawlikAlpha 2 α₀ (k₀ + m)) / (1 + gawlikAlpha 2 α₀ (k₀ + m)) ≤
      1 - gawlikAlpha 2 α₀ (k₀ + m) :=
    div_le_self (sub_nonneg.mpr hkm.2.le) (by linarith [hkm.1])
  exact (hrel.trans hdiv).trans (one_sub_gawlikSqrt_alpha_add_le hα₀ k₀ m)

/-- Explicit uniform-in-`α₀` two-stage relative error bound for `p = 2` in terms of `α₀`:
`|(gawlikScaledIter 2 α₀ x (k₀ + m) - x ^ ((1 : ℝ) / 2)) / x ^ ((1 : ℝ) / 2)| ≤`
`(1 - α₀ ^ ((1 / 2 : ℝ) ^ k₀)) ^ (2 ^ m)` for all `α₀ ∈ Set.Ioo 0 1`, `x ∈ Set.Icc (α₀ ^ 2) 1`,
and `k₀ m : ℕ`. -/
theorem gawlikSqrt_rel_error_le_of_add {α₀ x : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 1)
    (hx : x ∈ Set.Icc (α₀ ^ 2) 1) (k₀ m : ℕ) :
    |(gawlikScaledIter 2 α₀ x (k₀ + m) - x ^ ((1 : ℝ) / 2)) / x ^ ((1 : ℝ) / 2)| ≤
      (1 - α₀ ^ ((1 / 2 : ℝ) ^ k₀)) ^ (2 ^ m) := by
  have hk₀ := gawlikAlpha_mem_Ioo (by norm_num : 2 ≤ 2) hα₀ k₀
  have hsub_le : 1 - gawlikAlpha 2 α₀ k₀ ≤ 1 - α₀ ^ ((1 / 2 : ℝ) ^ k₀) :=
    sub_le_sub_left (gawlikSqrt_alpha_ge hα₀ k₀) 1
  have hpow_le : (1 - gawlikAlpha 2 α₀ k₀) ^ (2 ^ m) ≤
      (1 - α₀ ^ ((1 / 2 : ℝ) ^ k₀)) ^ (2 ^ m) :=
    pow_le_pow_left₀ (sub_nonneg.mpr hk₀.2.le) hsub_le (2 ^ m)
  exact (gawlikSqrt_rel_error_le_of_add_alpha hα₀ hx k₀ m).trans hpow_le

end EnclosureAndConvergence

/-! ### 4. Concrete Evaluations -/

section ConcreteEvaluations

private theorem gawlikMu_two_quarter : gawlikMu 2 (1 / 4 : ℝ) = 1 / 2 := by
  have hpow : gawlikMu 2 (1 / 4 : ℝ) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [gawlikMu_pow (by norm_num : 2 ≤ 2) (by norm_num)]
    norm_num
  have hnonneg : 0 ≤ gawlikMu 2 (1 / 4 : ℝ) := by
    rw [gawlikMu_def]
    positivity
  nlinarith

/-- Concrete single-step parameter evaluation at `p = 2` and `α₀ = 1/4`:
`gawlikAlpha 2 (1 / 4 : ℝ) 1 = 4 / 5`. -/
theorem gawlikAlpha_two_quarter_one : gawlikAlpha 2 (1 / 4 : ℝ) 1 = 4 / 5 := by
  rw [gawlikAlpha_succ_eq (by norm_num : 2 ≤ 2) (by constructor <;> norm_num),
    gawlikAlpha_zero, gawlikMu_two_quarter]
  norm_num

/-- Concrete single-step error evaluation at `p = 2`, `α₀ = 1/4`, and `x = 1/4`:
`|gawlikScaledIter 2 (1 / 4) (1 / 4) 1 - (1 / 4 : ℝ) ^ ((1 : ℝ) / 2)| ≤ 1 / 18`. -/
theorem abs_gawlikScaledIter_two_quarter_one_sub :
    |gawlikScaledIter 2 (1 / 4 : ℝ) (1 / 4 : ℝ) 1 - (1 / 4 : ℝ) ^ ((1 : ℝ) / 2)| ≤ 1 / 18 := by
  have hrpow : (1 / 4 : ℝ) ^ ((1 : ℝ) / 2) = 1 / 2 := by
    rw [← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), one_div]
  have hiter : gawlikIter 2 (1 / 4 : ℝ) (1 / 4 : ℝ) 1 = 1 / 2 := by
    rw [gawlikIter_succ, gawlikIter_zero, gawlikAlpha_zero, gawlikMu_two_quarter]
    norm_num
  have hscaled : gawlikScaledIter 2 (1 / 4 : ℝ) (1 / 4 : ℝ) 1 = 4 / 9 := by
    rw [gawlikScaledIter_def, gawlikAlpha_two_quarter_one, hiter]
    norm_num
  rw [hscaled, hrpow]
  norm_num

/-- Concrete interval-contraction evaluation at `p = 2` and `α₀ = 1/4`:
`[(4/5)^2, 1] = [16/25, 1]` is a strict subset of `[1/16, 1]`. -/
theorem gawlik_quarter_interval_ssubset :
    Set.Icc ((gawlikAlpha 2 (1 / 4 : ℝ) 1) ^ 2) 1 ⊂ Set.Icc ((1 / 4 : ℝ) ^ 2) 1 := by
  rw [gawlikAlpha_two_quarter_one]
  have hsub : Set.Icc ((4 / 5 : ℝ) ^ 2) 1 ⊆ Set.Icc ((1 / 4 : ℝ) ^ 2) 1 :=
    fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩
  exact (Set.ssubset_iff_of_subset hsub).mpr
    ⟨1 / 4, ⟨by norm_num, by norm_num⟩, fun h ↦ by linarith [h.1]⟩

end ConcreteEvaluations

end PaperLib.NumericalAnalysis
