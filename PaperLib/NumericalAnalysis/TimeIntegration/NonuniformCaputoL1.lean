module

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Nonuniform $L1$ Caputo Discretization: Kernel Monotonicity, MBP, Coercivity, and Consistency

Develops the nonuniform $L1$ finite-difference approximation of the left-sided Caputo fractional
derivative ${}_0^C D_t^\alpha v(t_n)$ of order $\alpha \in (0, 1)$ on an arbitrary strictly
increasing temporal grid $t_0 < t_1 < \cdots < t_N$:

$$(\mathbb{D}_\tau^\alpha v)^n := \sum_{k=1}^n A_{n-k}^{(n)} (v_k - v_{k-1}), \qquad
A_{n-k}^{(n)} := \frac{1}{\tau_k} \int_{t_{k-1}}^{t_k} \omega_{1-\alpha}(t_n - s)\,\mathrm{d}s
= \frac{\omega_{2-\alpha}(t_n - t_{k-1}) - \omega_{2-\alpha}(t_n - t_k)}{\tau_k},$$

where $\omega_\beta(x) := x^{\beta - 1} / \Gamma(\beta)$ is the Riemann–Liouville kernel,
$\tau_k := t_k - t_{k-1}$ is the local time step, and $r_k := \tau_k / \tau_{k-1}$ is the
adjacent step ratio.

## Main declarations

- `NumericalAnalysis.rlKernel`, `NumericalAnalysis.rlKernel_def`, `NumericalAnalysis.rlKernel_pos`,
  `NumericalAnalysis.rlKernel_nonneg`, `NumericalAnalysis.rlKernel_strictAnti`,
  `NumericalAnalysis.integral_rlKernel`, `NumericalAnalysis.rlKernel_eq_laplace`:
  Riemann–Liouville kernel $\omega_\beta(x)$, positivity, monotonicity, exact antiderivative, and
  Euler–Laplace representation on $(0, \infty)$.
- `NumericalAnalysis.gridStep`, `NumericalAnalysis.gridStep_def`,
  `NumericalAnalysis.gridStep_pos`, `NumericalAnalysis.gridStep_nonneg`,
  `NumericalAnalysis.gridRatio`, `NumericalAnalysis.gridRatio_def`,
  `NumericalAnalysis.gridRatio_pos`, `NumericalAnalysis.gridStep_eq_mul_gridRatio`:
  local temporal grid steps $\tau_k$ and adjacent step ratios $r_k$.
- `NumericalAnalysis.l1Kernel`, `NumericalAnalysis.l1Kernel_def`,
  `NumericalAnalysis.l1Kernel_eq_integral`, `NumericalAnalysis.l1Kernel_diag`,
  `NumericalAnalysis.l1Kernel_pos`, `NumericalAnalysis.l1Kernel_lt_pointwise`,
  `NumericalAnalysis.pointwise_lt_l1Kernel`, `NumericalAnalysis.l1Kernel_strictMono`:
  nonuniform $L1$ discrete convolution kernels $A_{n-k}^{(n)}$, integral identity, positivity,
  pointwise kernel bracketing, and strict monotonicity $A_{n-k+1}^{(n)} < A_{n-k}^{(n)}$ on
  arbitrary strictly increasing grids.
- `NumericalAnalysis.l1Caputo`, `NumericalAnalysis.l1Caputo_def`, `NumericalAnalysis.l1Caputo_zero`,
  `NumericalAnalysis.l1Caputo_one`, `NumericalAnalysis.l1Caputo_const`,
  `NumericalAnalysis.l1Caputo_add`, `NumericalAnalysis.l1Caputo_sub`,
  `NumericalAnalysis.l1Caputo_smul`, `NumericalAnalysis.l1Caputo_congr`,
  `NumericalAnalysis.l1History_eq_sum`, `NumericalAnalysis.l1Caputo_eq_sum`,
  `NumericalAnalysis.abs_l1History_le`, `NumericalAnalysis.l1Caputo_nonneg_of_max`:
  discrete $L1$ Caputo operator, linearity, summation-by-parts decomposition, $\ell^\infty$ history
  bound, and discrete maximum-principle comparison inequality.
- `NumericalAnalysis.l1Kernel_eq_laplace`, `NumericalAnalysis.l1Kernel_inner_nonneg`,
  `NumericalAnalysis.l1Caputo_inner_nonneg`, `NumericalAnalysis.l1Caputo_uniform_inner_nonneg`,
  `NumericalAnalysis.exists_neg_l1Caputo_state_inner`:
  unconditional positive semidefiniteness of the nonuniform $L1$ convolution kernel and gradient
  inner product via Laplace transform and Tonelli's theorem, together with the uniform-grid state
  inner-product inequality and an explicit nonuniform counterexample showing why the backward
  difference is essential in the outer factor on general nonuniform grids.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped BigOperators Topology

namespace NumericalAnalysis

/-! ### 1. Riemann–Liouville Kernel and Temporal Grid Steps -/

section KernelAndGrid

/-- Riemann–Liouville fractional kernel $\omega_\beta(x) = x^{\beta - 1} / \Gamma(\beta)$. -/
noncomputable def rlKernel (β x : ℝ) : ℝ :=
  x ^ (β - 1) / Real.Gamma β

/-- Definitional unfolding of `NumericalAnalysis.rlKernel`. -/
@[simp, grind =] theorem rlKernel_def (β x : ℝ) :
    rlKernel β x = x ^ (β - 1) / Real.Gamma β := rfl

/-- Positivity of `rlKernel β x` for `0 < β` and `0 < x`. -/
theorem rlKernel_pos {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) : 0 < rlKernel β x := by
  rw [rlKernel_def]
  exact div_pos (Real.rpow_pos_of_pos hx _) (Real.Gamma_pos_of_pos hβ)

/-- Nonnegativity of `rlKernel β x` for `0 < β` and `0 ≤ x`. -/
theorem rlKernel_nonneg {β x : ℝ} (hβ : 0 < β) (hx : 0 ≤ x) : 0 ≤ rlKernel β x := by
  rw [rlKernel_def]
  exact div_nonneg (Real.rpow_nonneg hx _) (Real.Gamma_pos_of_pos hβ).le

/-- For `0 < β < 1`, `rlKernel β` is strictly decreasing on `(0, ∞)`. -/
theorem rlKernel_strictAnti {β x y : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hx : 0 < x) (hxy : x < y) : rlKernel β y < rlKernel β x := by
  rw [rlKernel_def, rlKernel_def]
  refine div_lt_div_of_pos_right ?_ (Real.Gamma_pos_of_pos hβ0)
  have hy : 0 < y := hx.trans hxy
  rw [show β - 1 = -(1 - β) by ring, Real.rpow_neg hy.le, Real.rpow_neg hx.le]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hx _)
    (Real.rpow_lt_rpow hx.le hxy (sub_pos.mpr hβ1))

/-- For `1 < β` and `0 ≤ x < y`, `rlKernel β x < rlKernel β y`. -/
theorem rlKernel_strictMono_of_one_lt {β x y : ℝ} (hβ : 1 < β)
    (hx : 0 ≤ x) (hxy : x < y) : rlKernel β x < rlKernel β y := by
  rw [rlKernel_def, rlKernel_def]
  refine div_lt_div_of_pos_right ?_ (Real.Gamma_pos_of_pos (by linarith))
  exact Real.rpow_lt_rpow hx hxy (sub_pos.mpr hβ)

/-- Exact interval integral of the shifted Riemann–Liouville kernel:
$\int_a^b \omega_\beta(c - s)\,\mathrm{d}s = \omega_{\beta + 1}(c - a) - \omega_{\beta + 1}(c - b)$
for $\beta > 0$. -/
theorem integral_rlKernel {β a b c : ℝ} (hβ : 0 < β) :
    (∫ s in a..b, rlKernel β (c - s)) = rlKernel (β + 1) (c - a) - rlKernel (β + 1) (c - b) := by
  simp_rw [rlKernel_def, intervalIntegral.integral_div]
  have hcomp : (∫ s in a..b, (c - s) ^ (β - 1)) = ∫ u in (c - b)..(c - a), u ^ (β - 1) := by
    simpa [sub_self] using (intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (β - 1)) c)
  rw [hcomp, integral_rpow (Or.inl (by linarith)), show β - 1 + 1 = β by ring,
    Real.Gamma_add_one hβ.ne']
  have hΓ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  field_simp
  simp only [add_sub_cancel_right]

/-- Local temporal step size $\tau_k = t_k - t_{k-1}$. -/
def gridStep (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  t k - t (k - 1)

/-- Definitional unfolding of `NumericalAnalysis.gridStep`. -/
@[simp, grind =] theorem gridStep_def (t : ℕ → ℝ) (k : ℕ) :
    gridStep t k = t k - t (k - 1) := rfl

/-- Positivity of `gridStep t k` for `1 ≤ k` on a strictly increasing grid. -/
theorem gridStep_pos {t : ℕ → ℝ} (ht : StrictMono t) {k : ℕ} (hk : 1 ≤ k) :
    0 < gridStep t k := by
  rw [gridStep_def]
  exact sub_pos.mpr (ht (Nat.sub_lt hk one_pos))

/-- Nonnegativity of `gridStep t k` on a monotone grid. -/
theorem gridStep_nonneg {t : ℕ → ℝ} (ht : Monotone t) (k : ℕ) :
    0 ≤ gridStep t k := by
  rw [gridStep_def]
  exact sub_nonneg.mpr (ht (Nat.sub_le k 1))

/-- Adjacent temporal step-size ratio $r_k = \tau_k / \tau_{k-1}$. -/
noncomputable def gridRatio (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  gridStep t k / gridStep t (k - 1)

/-- Definitional unfolding of `NumericalAnalysis.gridRatio`. -/
@[simp, grind =] theorem gridRatio_def (t : ℕ → ℝ) (k : ℕ) :
    gridRatio t k = gridStep t k / gridStep t (k - 1) := rfl

/-- Positivity of `gridRatio t k` for `2 ≤ k` on a strictly increasing grid. -/
theorem gridRatio_pos {t : ℕ → ℝ} (ht : StrictMono t) {k : ℕ} (hk : 2 ≤ k) :
    0 < gridRatio t k := by
  rw [gridRatio_def]
  exact div_pos (gridStep_pos ht (by omega)) (gridStep_pos ht (by omega))

/-- Step-size recursion $\tau_k = r_k \tau_{k-1}$ for `2 ≤ k` on a strictly increasing grid. -/
theorem gridStep_eq_mul_gridRatio {t : ℕ → ℝ} (ht : StrictMono t) {k : ℕ} (hk : 2 ≤ k) :
    gridStep t k = gridRatio t k * gridStep t (k - 1) := by
  rw [gridRatio_def, div_mul_cancel₀ _ (gridStep_pos ht (by omega)).ne']

end KernelAndGrid

/-! ### 2. Nonuniform $L1$ Convolution Kernel, Positivity, and Strict Monotonicity -/

section L1Kernel

/-- Nonuniform $L1$ discrete convolution kernel $A_{n-k}^{(n)}$ (indexed by $1 \le k \le n$):
$A_{n-k}^{(n)} = \frac{\omega_{2-\alpha}(t_n - t_{k-1}) - \omega_{2-\alpha}(t_n - t_k)}{\tau_k}$. -/
noncomputable def l1Kernel (α : ℝ) (t : ℕ → ℝ) (n k : ℕ) : ℝ :=
  (rlKernel (2 - α) (t n - t (k - 1)) - rlKernel (2 - α) (t n - t k)) / gridStep t k

/-- Definitional unfolding of `NumericalAnalysis.l1Kernel`. -/
@[simp, grind =] theorem l1Kernel_def (α : ℝ) (t : ℕ → ℝ) (n k : ℕ) :
    l1Kernel α t n k =
      (rlKernel (2 - α) (t n - t (k - 1)) - rlKernel (2 - α) (t n - t k)) / gridStep t k := rfl

/-- Integral representation of the nonuniform $L1$ discrete convolution kernel:
$A_{n-k}^{(n)} = \frac{1}{\tau_k} \int_{t_{k-1}}^{t_k} \omega_{1-\alpha}(t_n - s)\,\mathrm{d}s$
for $\alpha < 1$. -/
theorem l1Kernel_eq_integral {α : ℝ} (hα1 : α < 1) (t : ℕ → ℝ) (n k : ℕ) :
    l1Kernel α t n k =
      (∫ s in t (k - 1)..t k, rlKernel (1 - α) (t n - s)) / gridStep t k := by
  rw [l1Kernel_def, integral_rlKernel (sub_pos.mpr hα1), show 1 - α + 1 = 2 - α by ring]

/-- Closed-form diagonal value $A_0^{(n)} = \frac{\tau_n^{-\alpha}}{\Gamma(2 - \alpha)}$
for $\alpha < 1$ and $1 \le n$. -/
theorem l1Kernel_diag {α : ℝ} (hα1 : α < 1) {t : ℕ → ℝ} (ht : StrictMono t)
    {n : ℕ} (hn : 1 ≤ n) :
    l1Kernel α t n n = gridStep t n ^ (-α) / Real.Gamma (2 - α) := by
  have hτ : 0 < gridStep t n := gridStep_pos ht hn
  have h1α : 2 - α - 1 ≠ 0 := sub_ne_zero.mpr (by linarith)
  rw [l1Kernel_def, sub_self, rlKernel_def, rlKernel_def, Real.zero_rpow h1α, zero_div, sub_zero,
    ← gridStep_def, div_div, mul_comm (Real.Gamma _), ← div_div, ← Real.rpow_sub_one hτ.ne']
  ring_nf

/-- **(P1) Positivity of the nonuniform $L1$ convolution kernel**:
$0 < A_{n-k}^{(n)}$ for all $\alpha < 1$, strictly increasing grids $t$, and $1 \le k \le n$. -/
theorem l1Kernel_pos {α : ℝ} (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 < l1Kernel α t n k := by
  rw [l1Kernel_def]
  refine div_pos ?_ (gridStep_pos ht hk1)
  refine sub_pos.mpr (rlKernel_strictMono_of_one_lt (by linarith)
    (sub_nonneg.mpr (ht.monotone hkn)) ?_)
  exact sub_lt_sub_left (ht (Nat.sub_lt hk1 one_pos)) (t n)

/-- Upper pointwise bracketing of the nonuniform $L1$ kernel for $2 \le k \le n$:
$A_{n-k+1}^{(n)} < \omega_{1-\alpha}(t_n - t_{k-1})$. -/
theorem l1Kernel_lt_pointwise {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    l1Kernel α t n (k - 1) < rlKernel (1 - α) (t n - t (k - 1)) := by
  have hk1 : 1 ≤ k - 1 := by omega
  rw [l1Kernel_eq_integral hα1 t n (k - 1)]
  set a : ℝ := t (k - 1 - 1)
  set b : ℝ := t (k - 1)
  have hab : a < b := ht (Nat.sub_lt hk1 one_pos)
  have hbn : b < t n := ht (by omega)
  have hτ : 0 < gridStep t (k - 1) := gridStep_pos ht hk1
  rw [div_lt_iff₀ hτ, mul_comm (rlKernel _ _)]
  set m : ℝ := (a + b) / 2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have hcont : ContinuousOn (fun s : ℝ ↦ rlKernel (1 - α) (t n - s)) (Icc a b) := by
    refine ContinuousOn.div_const (ContinuousOn.rpow_const
      ((continuousOn_const (s := Icc a b)).sub continuousOn_id) fun s hs ↦ Or.inl ?_) _
    have hsb : s ≤ b := hs.2
    change t n - s ≠ 0
    linarith
  have hi1 : IntervalIntegrable (fun s : ℝ ↦ rlKernel (1 - α) (t n - s)) volume a m :=
    (hcont.mono (Icc_subset_Icc_right hmb.le)).intervalIntegrable_of_Icc ham.le
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ rlKernel (1 - α) (t n - s)) volume m b :=
    (hcont.mono (Icc_subset_Icc_left ham.le)).intervalIntegrable_of_Icc hmb.le
  have hle1 : (∫ s in a..m, rlKernel (1 - α) (t n - s)) ≤
      (m - a) * rlKernel (1 - α) (t n - m) := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    refine intervalIntegral.integral_mono_on ham.le hi1 intervalIntegrable_const fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.2 with rfl | hsm
    · exact le_rfl
    · exact (rlKernel_strictAnti (sub_pos.mpr hα1) (by linarith) (sub_pos.mpr (by linarith))
        (sub_lt_sub_left hsm (t n))).le
  have hle2 : (∫ s in m..b, rlKernel (1 - α) (t n - s)) ≤
      (b - m) * rlKernel (1 - α) (t n - b) := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    refine intervalIntegral.integral_mono_on hmb.le hi2 intervalIntegrable_const fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.2 with rfl | hsb
    · exact le_rfl
    · exact (rlKernel_strictAnti (sub_pos.mpr hα1) (by linarith) (sub_pos.mpr hbn)
        (sub_lt_sub_left hsb (t n))).le
  have hstrict : rlKernel (1 - α) (t n - m) < rlKernel (1 - α) (t n - b) :=
    rlKernel_strictAnti (sub_pos.mpr hα1) (by linarith) (sub_pos.mpr hbn)
      (sub_lt_sub_left hmb (t n))
  have hsplit : (∫ s in a..b, rlKernel (1 - α) (t n - s)) =
      (∫ s in a..m, rlKernel (1 - α) (t n - s)) + ∫ s in m..b, rlKernel (1 - α) (t n - s) :=
    (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hτ_eq : gridStep t (k - 1) = (m - a) + (b - m) := by
    rw [gridStep_def]; change b - a = (m - a) + (b - m); ring
  rw [hsplit, hτ_eq, add_mul]
  linarith [mul_lt_mul_of_pos_left hstrict (sub_pos.mpr ham)]

/-- Lower pointwise bracketing of the nonuniform $L1$ kernel for $1 \le k \le n$:
$\omega_{1-\alpha}(t_n - t_{k-1}) < A_{n-k}^{(n)}$. -/
theorem pointwise_lt_l1Kernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    rlKernel (1 - α) (t n - t (k - 1)) < l1Kernel α t n k := by
  rw [l1Kernel_eq_integral hα1 t n k]
  set a : ℝ := t (k - 1)
  set b : ℝ := t k
  have hab : a < b := ht (Nat.sub_lt hk1 one_pos)
  have hbn : b ≤ t n := ht.monotone hkn
  have hτ : 0 < gridStep t k := gridStep_pos ht hk1
  rw [lt_div_iff₀ hτ, mul_comm (rlKernel _ _)]
  set m₁ : ℝ := a + (b - a) / 3
  set m₂ : ℝ := a + 2 * (b - a) / 3
  have ham₁ : a < m₁ := by dsimp [m₁]; linarith
  have hm₁₂ : m₁ < m₂ := by dsimp [m₁, m₂]; linarith
  have hm₂b : m₂ < b := by dsimp [m₂]; linarith
  have hi1 : IntervalIntegrable (fun s : ℝ ↦ rlKernel (1 - α) (t n - s)) volume a m₁ := by
    refine ContinuousOn.intervalIntegrable_of_Icc ham₁.le ?_
    refine ContinuousOn.div_const (ContinuousOn.rpow_const
      ((continuousOn_const (s := Icc a m₁)).sub continuousOn_id) fun s hs ↦ Or.inl ?_) _
    have hsm₁ : s ≤ m₁ := hs.2
    change t n - s ≠ 0
    linarith
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ rlKernel (1 - α) (t n - s)) volume m₁ m₂ := by
    refine ContinuousOn.intervalIntegrable_of_Icc hm₁₂.le ?_
    refine ContinuousOn.div_const (ContinuousOn.rpow_const
      ((continuousOn_const (s := Icc m₁ m₂)).sub continuousOn_id) fun s hs ↦ Or.inl ?_) _
    have hsm₂ : s ≤ m₂ := hs.2
    change t n - s ≠ 0
    linarith
  have hi3 : IntervalIntegrable (fun s : ℝ ↦ rlKernel (1 - α) (t n - s)) volume m₂ b := by
    have hcomp : IntervalIntegrable (fun u : ℝ ↦ u ^ ((1 - α) - 1)) volume (t n - b) (t n - m₂) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hsub : IntervalIntegrable (fun s : ℝ ↦ (t n - s) ^ ((1 - α) - 1)) volume m₂ b := by
      simpa [sub_self] using (hcomp.comp_sub_left (t n)).symm
    simpa [rlKernel_def] using hsub.div_const (Real.Gamma (1 - α))
  have hle1 : (m₁ - a) * rlKernel (1 - α) (t n - a) ≤
      ∫ s in a..m₁, rlKernel (1 - α) (t n - s) := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    refine intervalIntegral.integral_mono_on ham₁.le intervalIntegrable_const hi1 fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.1 with rfl | has
    · exact le_rfl
    · have hsm₁ : s ≤ m₁ := hs.2
      exact (rlKernel_strictAnti (sub_pos.mpr hα1) (by linarith) (sub_pos.mpr (by linarith))
        (sub_lt_sub_left has (t n))).le
  have hle2 : (m₂ - m₁) * rlKernel (1 - α) (t n - m₁) ≤
      ∫ s in m₁..m₂, rlKernel (1 - α) (t n - s) := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    refine intervalIntegral.integral_mono_on hm₁₂.le intervalIntegrable_const hi2 fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.1 with rfl | hm₁s
    · exact le_rfl
    · have hsm₂ : s ≤ m₂ := hs.2
      exact (rlKernel_strictAnti (sub_pos.mpr hα1) (by linarith) (sub_pos.mpr (by linarith))
        (sub_lt_sub_left hm₁s (t n))).le
  have hle3 : (b - m₂) * rlKernel (1 - α) (t n - a) ≤
      ∫ s in m₂..b, rlKernel (1 - α) (t n - s) := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const,
      intervalIntegral.integral_of_le hm₂b.le, intervalIntegral.integral_of_le hm₂b.le]
    refine setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hi3.1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_iff.mpr (by simp : (volume.restrict (Ioc m₂ b)) {s | ¬ s ≠ t n} = 0)] with s hs hne
    have hsn : s < t n := lt_of_le_of_ne (hs.2.trans hbn) hne
    have has : a < s := by linarith [ham₁, hm₁₂, hs.1]
    exact (rlKernel_strictAnti (sub_pos.mpr hα1) (by linarith) (sub_pos.mpr hsn)
      (sub_lt_sub_left has (t n))).le
  have hstrict : rlKernel (1 - α) (t n - a) < rlKernel (1 - α) (t n - m₁) :=
    rlKernel_strictAnti (sub_pos.mpr hα1) (by linarith) (sub_pos.mpr (by linarith))
      (sub_lt_sub_left ham₁ (t n))
  have hsplit12 : IntervalIntegrable (fun s : ℝ ↦ rlKernel (1 - α) (t n - s)) volume a m₂ :=
    hi1.trans hi2
  have hsplit : (∫ s in a..b, rlKernel (1 - α) (t n - s)) =
      ((∫ s in a..m₁, rlKernel (1 - α) (t n - s)) + ∫ s in m₁..m₂, rlKernel (1 - α) (t n - s)) +
        ∫ s in m₂..b, rlKernel (1 - α) (t n - s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hsplit12 hi3,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hτ_eq : gridStep t k = ((m₁ - a) + (m₂ - m₁)) + (b - m₂) := by
    rw [gridStep_def]; change b - a = ((m₁ - a) + (m₂ - m₁)) + (b - m₂); ring
  rw [hsplit, hτ_eq, add_mul, add_mul]
  linarith [mul_lt_mul_of_pos_left hstrict (sub_pos.mpr hm₁₂)]

/-- **(P2) Strict monotonicity of the nonuniform $L1$ convolution kernel**:
$A_{n-k+1}^{(n)} < A_{n-k}^{(n)}$ (`l1Kernel α t n (k - 1) < l1Kernel α t n k`)
for $0 < \alpha < 1$, any strictly increasing grid $t$, and $2 \le k \le n$. -/
theorem l1Kernel_strictMono {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    l1Kernel α t n (k - 1) < l1Kernel α t n k :=
  (l1Kernel_lt_pointwise hα0 hα1 ht hk2 hkn).trans
    (pointwise_lt_l1Kernel hα0 hα1 ht (by omega) hkn)

end L1Kernel

/-! ### 3. Discrete $L1$ Caputo Operator, Summation by Parts, and MBP Bounds -/

section L1CaputoAndMBP

/-- Nonuniform $L1$ discrete Caputo derivative:
$(\mathbb{D}_\tau^\alpha v)^n = \sum_{k=1}^n A_{n-k}^{(n)} (v_k - v_{k-1})$. -/
noncomputable def l1Caputo (α : ℝ) (t : ℕ → ℝ) (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, l1Kernel α t n k * (v k - v (k - 1))

/-- Definitional unfolding of `NumericalAnalysis.l1Caputo`. -/
theorem l1Caputo_def (α : ℝ) (t : ℕ → ℝ) (v : ℕ → ℝ) (n : ℕ) :
    l1Caputo α t v n = ∑ k ∈ Finset.Icc 1 n, l1Kernel α t n k * (v k - v (k - 1)) := rfl

/-- At `n = 0`, `l1Caputo α t v 0 = 0`. -/
@[simp, grind =] theorem l1Caputo_zero (α : ℝ) (t : ℕ → ℝ) (v : ℕ → ℝ) :
    l1Caputo α t v 0 = 0 := by simp [l1Caputo_def]

/-- At `n = 1`, `l1Caputo α t v 1 = l1Kernel α t 1 1 * (v 1 - v 0)`. -/
@[simp, grind =] theorem l1Caputo_one (α : ℝ) (t : ℕ → ℝ) (v : ℕ → ℝ) :
    l1Caputo α t v 1 = l1Kernel α t 1 1 * (v 1 - v 0) := by simp [l1Caputo_def]

/-- `l1Caputo` annihilates constant sequences. -/
@[simp] theorem l1Caputo_const (α : ℝ) (t : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    l1Caputo α t (fun _ ↦ c) n = 0 := by simp [l1Caputo_def]

/-- Additivity of `l1Caputo`. -/
theorem l1Caputo_add (α : ℝ) (t : ℕ → ℝ) (u v : ℕ → ℝ) (n : ℕ) :
    l1Caputo α t (u + v) n = l1Caputo α t u n + l1Caputo α t v n := by
  simp only [l1Caputo_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Subtractivity of `l1Caputo`. -/
theorem l1Caputo_sub (α : ℝ) (t : ℕ → ℝ) (u v : ℕ → ℝ) (n : ℕ) :
    l1Caputo α t (u - v) n = l1Caputo α t u n - l1Caputo α t v n := by
  simp only [l1Caputo_def, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Scalar homogeneity of `l1Caputo`. -/
theorem l1Caputo_smul (α : ℝ) (t : ℕ → ℝ) (c : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    l1Caputo α t (c • v) n = c * l1Caputo α t v n := by
  simp only [l1Caputo_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Prefix congruence for `l1Caputo`: `l1Caputo α t v n` depends only on `v k` for `k ≤ n`. -/
theorem l1Caputo_congr (α : ℝ) (t : ℕ → ℝ) {u v : ℕ → ℝ} {n : ℕ}
    (h : ∀ k ≤ n, u k = v k) : l1Caputo α t u n = l1Caputo α t v n := by
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [h k hk.2, h (k - 1) (by omega)]

private lemma Icc_one_insert_right {m : ℕ} (hm : 1 ≤ m) :
    Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_insert]
  constructor
  · intro hk; omega
  · rintro (rfl | hk) <;> omega

private lemma sum_Icc_sub_mul_sub (K v : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    K n * v (n - 1) - ∑ k ∈ Finset.Icc 1 (n - 1), K k * (v k - v (k - 1)) =
      ∑ k ∈ Finset.Icc 1 (n - 1), (K (k + 1) - K k) * v k + K 1 * v 0 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hnot : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [Icc_one_insert_right hm, Finset.sum_insert hnot, Finset.sum_insert hnot]
    linarith

/-- Discrete summation-by-parts identity for the $L1$ history operator:
$A_0^{(n)} v_{n-1} - \sum_{k=1}^{n-1} A_{n-k}^{(n)} (v_k - v_{k-1})
= \sum_{k=1}^{n-1} (A_{n-k-1}^{(n)} - A_{n-k}^{(n)}) v_k + A_{n-1}^{(n)} v_0$
for every $n \ge 1$. -/
theorem l1History_eq_sum (α : ℝ) (t : ℕ → ℝ) (v : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    l1Kernel α t n n * v (n - 1) -
        ∑ k ∈ Finset.Icc 1 (n - 1), l1Kernel α t n k * (v k - v (k - 1)) =
      ∑ k ∈ Finset.Icc 1 (n - 1), (l1Kernel α t n (k + 1) - l1Kernel α t n k) * v k +
        l1Kernel α t n 1 * v 0 :=
  sum_Icc_sub_mul_sub (l1Kernel α t n) v hn

/-- Discrete summation-by-parts identity for the nonuniform $L1$ Caputo derivative:
$(\mathbb{D}_\tau^\alpha v)^n = A_0^{(n)} v_n
- \left(\sum_{k=1}^{n-1} (A_{n-k-1}^{(n)} - A_{n-k}^{(n)}) v_k + A_{n-1}^{(n)} v_0\right)$
for every $n \ge 1$. -/
theorem l1Caputo_eq_sum (α : ℝ) (t : ℕ → ℝ) (v : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    l1Caputo α t v n = l1Kernel α t n n * v n -
      (∑ k ∈ Finset.Icc 1 (n - 1), (l1Kernel α t n (k + 1) - l1Kernel α t n k) * v k +
        l1Kernel α t n 1 * v 0) := by
  have hnot : n ∉ Finset.Icc 1 (n - 1) := by simp; omega
  rw [l1Caputo_def, Icc_one_insert_right hn, Finset.sum_insert hnot, ← l1History_eq_sum α t v hn]
  ring

private lemma sum_Icc_kernel_diff_add (K : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n - 1), (K (k + 1) - K k) + K 1 = K n := by
  have h := sum_Icc_sub_mul_sub K (fun _ ↦ (1 : ℝ)) hn
  simpa using h.symm

/-- $\ell^\infty$ upper bound for the $L1$ history operator: if $|v_k| \le \beta$ for all
$k \le n - 1$, then
$\left|A_0^{(n)} v_{n-1} - \sum_{k=1}^{n-1} A_{n-k}^{(n)} (v_k - v_{k-1})\right|
\le A_0^{(n)} \beta$. -/
theorem abs_l1History_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {v : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) {β : ℝ}
    (hv : ∀ k ≤ n - 1, |v k| ≤ β) :
    |l1Kernel α t n n * v (n - 1) -
        ∑ k ∈ Finset.Icc 1 (n - 1), l1Kernel α t n k * (v k - v (k - 1))| ≤
      l1Kernel α t n n * β := by
  rw [l1History_eq_sum α t v hn]
  have h1_pos : 0 < l1Kernel α t n 1 := l1Kernel_pos hα1 ht le_rfl hn
  have hdiff_pos : ∀ k ∈ Finset.Icc 1 (n - 1),
      0 < l1Kernel α t n (k + 1) - l1Kernel α t n k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact sub_pos.mpr (l1Kernel_strictMono hα0 hα1 ht (k := k + 1) (by omega) (by omega))
  have htri : |∑ k ∈ Finset.Icc 1 (n - 1), (l1Kernel α t n (k + 1) - l1Kernel α t n k) * v k +
      l1Kernel α t n 1 * v 0| ≤
      ∑ k ∈ Finset.Icc 1 (n - 1), |(l1Kernel α t n (k + 1) - l1Kernel α t n k) * v k| +
        |l1Kernel α t n 1 * v 0| :=
    (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
  have habs : ∑ k ∈ Finset.Icc 1 (n - 1), |(l1Kernel α t n (k + 1) - l1Kernel α t n k) * v k| +
      |l1Kernel α t n 1 * v 0| ≤
      ∑ k ∈ Finset.Icc 1 (n - 1), (l1Kernel α t n (k + 1) - l1Kernel α t n k) * β +
        l1Kernel α t n 1 * β := by
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun k hk ↦ ?_
      have hd := hdiff_pos k hk
      rw [abs_mul, abs_of_pos hd]
      rw [Finset.mem_Icc] at hk
      exact mul_le_mul_of_nonneg_left (hv k hk.2) hd.le
    · rw [abs_mul, abs_of_pos h1_pos]
      exact mul_le_mul_of_nonneg_left (hv 0 (Nat.zero_le _)) h1_pos.le
  have hsum : ∑ k ∈ Finset.Icc 1 (n - 1), (l1Kernel α t n (k + 1) - l1Kernel α t n k) * β +
      l1Kernel α t n 1 * β = l1Kernel α t n n * β := by
    rw [← Finset.sum_mul, ← add_mul, sum_Icc_kernel_diff_add (l1Kernel α t n) hn]
  exact htri.trans (habs.trans_eq hsum)

/-- Discrete maximum principle for `l1Caputo`: if $v_k \le v_n$ for all $k \le n$, then
$0 \le (\mathbb{D}_\tau^\alpha v)^n$. -/
theorem l1Caputo_nonneg_of_max {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {v : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hmax : ∀ k ≤ n, v k ≤ v n) : 0 ≤ l1Caputo α t v n := by
  rw [l1Caputo_eq_sum α t v hn]
  have h1_pos : 0 < l1Kernel α t n 1 := l1Kernel_pos hα1 ht le_rfl hn
  have hdiff_pos : ∀ k ∈ Finset.Icc 1 (n - 1),
      0 < l1Kernel α t n (k + 1) - l1Kernel α t n k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact sub_pos.mpr (l1Kernel_strictMono hα0 hα1 ht (k := k + 1) (by omega) (by omega))
  have hle : ∑ k ∈ Finset.Icc 1 (n - 1), (l1Kernel α t n (k + 1) - l1Kernel α t n k) * v k +
      l1Kernel α t n 1 * v 0 ≤
      ∑ k ∈ Finset.Icc 1 (n - 1), (l1Kernel α t n (k + 1) - l1Kernel α t n k) * v n +
        l1Kernel α t n 1 * v n := by
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun k hk ↦ ?_
      have hd := hdiff_pos k hk
      rw [Finset.mem_Icc] at hk
      exact mul_le_mul_of_nonneg_left (hmax k (by omega)) hd.le
    · exact mul_le_mul_of_nonneg_left (hmax 0 (Nat.zero_le _)) h1_pos.le
  have hsum : ∑ k ∈ Finset.Icc 1 (n - 1), (l1Kernel α t n (k + 1) - l1Kernel α t n k) * v n +
      l1Kernel α t n 1 * v n = l1Kernel α t n n * v n := by
    rw [← Finset.sum_mul, ← add_mul, sum_Icc_kernel_diff_add (l1Kernel α t n) hn]
  linarith

end L1CaputoAndMBP

/-! ### 4. Laplace Representation and Positive Semidefiniteness of the $L1$ Kernel -/

section L1PositiveSemidefinite

/-- Laplace integral representation of $\omega_{1-\alpha}(u)$ for $0 < \alpha < 1$ and $u > 0$:
$\omega_{1-\alpha}(u) = \frac{1}{\Gamma(\alpha)\Gamma(1 - \alpha)}
\int_0^\infty z^{\alpha - 1} e^{-u z}\,\mathrm{d}z$. -/
theorem rlKernel_eq_laplace {α u : ℝ} (hα : 0 < α) (hu : 0 < u) :
    rlKernel (1 - α) u =
      (∫ z in Ioi (0 : ℝ), z ^ (α - 1) * Real.exp (-u * z)) /
        (Real.Gamma α * Real.Gamma (1 - α)) := by
  have hint := integral_rpow_mul_exp_neg_mul_Ioi hα hu
  have hcongr : (∫ z in Ioi (0 : ℝ), z ^ (α - 1) * Real.exp (-u * z)) =
      ∫ z in Ioi (0 : ℝ), z ^ (α - 1) * Real.exp (-(u * z)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    ring_nf
  rw [hcongr, hint, one_div, inv_rpow hu.le, ← rpow_neg hu.le, rlKernel_def,
    show (1 - α) - 1 = -α by ring]
  have hΓ : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  field_simp

private lemma exp_sub_intervalIntegral {a b z : ℝ} (hab : a ≤ b) (hz : 0 < z) :
    (∫ x in Ioo a b, Real.exp (-(x * z))) = (Real.exp (-(a * z)) - Real.exp (-(b * z))) / z := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun y : ℝ ↦ -Real.exp (-(y * z)) / z) (Real.exp (-(x * z))) x := by
    intro x _
    have h0 : HasDerivAt (fun y : ℝ ↦ y * z) z x := by
      simpa using (hasDerivAt_id' x).mul_const z
    have h1 : HasDerivAt (fun y : ℝ ↦ -(y * z)) (-z) x := h0.neg
    have h2 : HasDerivAt (fun y : ℝ ↦ -Real.exp (-(y * z))) (-(Real.exp (-(x * z)) * -z)) x :=
      h1.exp.neg
    simpa [hz.ne'] using h2.div_const z
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.exp (-(x * z))) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma integrableOn_rpow_neg_indicator_Ioo {α a b : ℝ}
    (hα1 : α < 1) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntegrableOn (fun x : ℝ ↦ x ^ (-α) • ((Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x)) (Ioi 0) := by
  have hsub : Ioo a b ⊆ Ioi 0 := Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha)
  have hint_ab : IntegrableOn (fun x : ℝ ↦ x ^ (-α)) (Ioo a b) := by
    have hi : IntervalIntegrable (fun x : ℝ ↦ x ^ ((1 - α) - 1)) volume a b :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    simpa [show (1 - α) - 1 = -α by ring] using
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hi
  have hcongr : EqOn (fun x : ℝ ↦ x ^ (-α) • ((Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x))
      ((Ioo a b).indicator (fun x : ℝ ↦ x ^ (-α))) (Ioi 0) := by
    intro x _
    by_cases hx : x ∈ Ioo a b <;> simp [hx]
  rw [integrableOn_congr_fun hcongr measurableSet_Ioi]
  exact (integrableOn_indicator_iff (s := Ioo a b) (t := Ioi (0 : ℝ))
    measurableSet_Ioo.nullMeasurableSet).mpr (by rwa [inter_eq_left.mpr hsub])

private lemma l1Kernel_laplace_integrand_integrable {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℕ → ℝ} (ht : StrictMono t) {k j : ℕ} (hjk : j ≤ k) :
    IntegrableOn (fun z : ℝ ↦ z ^ (α - 1) *
      (Real.exp (-t k * z) * (Real.exp (t j * z) - Real.exp (t (j - 1) * z)) /
        (gridStep t j * z))) (Ioi 0) := by
  set a : ℝ := t k - t j
  set b : ℝ := t k - t (j - 1)
  have ha : 0 ≤ a := sub_nonneg.mpr (ht.monotone hjk)
  have hab : a ≤ b := sub_le_sub_left (ht.monotone (Nat.sub_le j 1)) (t k)
  have hsub : Ioo a b ⊆ Ioi 0 := Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha)
  have hint := TauCeti.integrableOn_rpow_smul_integral_exp_neg_mul_smul (α := α - 1)
    (g := (Ioo a b).indicator (fun _ ↦ (1 : ℝ))) (by linarith)
    (by simpa [show -((α - 1) + 1) = -α by ring] using
      integrableOn_rpow_neg_indicator_Ioo hα1 ha hab)
  have hdiv : IntegrableOn (fun z : ℝ ↦ (z ^ (α - 1) •
      ∫ x in Ioi (0 : ℝ), Real.exp (-(x * z)) • (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x) /
      gridStep t j) (Ioi 0) := hint.div_const (gridStep t j)
  refine hdiv.congr_fun (fun z (hz : 0 < z) ↦ ?_) measurableSet_Ioi
  have hind : (∫ x in Ioi (0 : ℝ), Real.exp (-(x * z)) •
      (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x) =
      (Real.exp (-(a * z)) - Real.exp (-(b * z))) / z := by
    have hcongr : EqOn (fun x : ℝ ↦ Real.exp (-(x * z)) •
        (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x)
        ((Ioo a b).indicator (fun x : ℝ ↦ Real.exp (-(x * z)))) (Ioi 0) := by
      intro x _
      by_cases hx : x ∈ Ioo a b <;> simp [hx]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub,
      exp_sub_intervalIntegral hab hz]
  simp only [smul_eq_mul] at hind ⊢
  rw [hind]
  have hexp : Real.exp (-(a * z)) - Real.exp (-(b * z)) =
      Real.exp (-t k * z) * (Real.exp (t j * z) - Real.exp (t (j - 1) * z)) := by
    dsimp [a, b]
    rw [show -((t k - t j) * z) = -t k * z + t j * z by ring,
      show -((t k - t (j - 1)) * z) = -t k * z + t (j - 1) * z by ring,
      Real.exp_add, Real.exp_add, ← mul_sub]
  rw [hexp]
  ring

/-- Laplace-transform representation of the nonuniform $L1$ discrete convolution kernel
for $0 < \alpha < 1$ and $1 \le j \le k$:
$A_{k-j}^{(k)} = \frac{1}{\Gamma(\alpha)\Gamma(1 - \alpha)}
\int_0^\infty z^{\alpha - 1} \frac{e^{-t_k z}(e^{t_j z} - e^{t_{j-1} z})}{\tau_j z}
\,\mathrm{d}z$. -/
theorem l1Kernel_eq_laplace {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    l1Kernel α t k j =
      (∫ z in Ioi (0 : ℝ), z ^ (α - 1) *
        (Real.exp (-t k * z) * (Real.exp (t j * z) - Real.exp (t (j - 1) * z)) /
          (gridStep t j * z))) /
        (Real.Gamma α * Real.Gamma (1 - α)) := by
  set a : ℝ := t k - t j
  set b : ℝ := t k - t (j - 1)
  have ha : 0 ≤ a := sub_nonneg.mpr (ht.monotone hjk)
  have hab : a ≤ b := sub_le_sub_left (ht.monotone (Nat.sub_le j 1)) (t k)
  have hsub : Ioo a b ⊆ Ioi 0 := Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha)
  have hton := TauCeti.integral_Ioi_rpow_neg_smul (α := α - 1)
    (g := (Ioo a b).indicator (fun _ ↦ (1 : ℝ))) (by linarith)
    (by simpa [show -((α - 1) + 1) = -α by ring] using
      integrableOn_rpow_neg_indicator_Ioo hα1 ha hab)
  simp only [show (α - 1) + 1 = α by ring, smul_eq_mul] at hton
  have hlhs : (∫ x in Ioi (0 : ℝ), x ^ (-α) * (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x) =
      Real.Gamma (1 - α) * gridStep t j * l1Kernel α t k j := by
    have hcongr : EqOn (fun x : ℝ ↦ x ^ (-α) * (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x)
        ((Ioo a b).indicator (fun x : ℝ ↦ x ^ (-α))) (Ioi 0) := by
      intro x _
      by_cases hx : x ∈ Ioo a b <;> simp [hx]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      show (fun x : ℝ ↦ x ^ (-α)) = fun x : ℝ ↦ x ^ ((1 - α) - 1) by ext x; ring_nf,
      integral_rpow (Or.inl (by linarith)), show (1 - α) - 1 + 1 = 1 - α by ring,
      l1Kernel_def, rlKernel_def, rlKernel_def]
    have hτ : gridStep t j ≠ 0 := (gridStep_pos ht hj).ne'
    have hΓ1 : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
    have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
    have hΓ2 : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
      simpa [show (1 - α) + 1 = 2 - α by ring] using Real.Gamma_add_one h1α
    rw [hΓ2, show 2 - α - 1 = 1 - α by ring]
    change (b ^ (1 - α) - a ^ (1 - α)) / (1 - α) =
      Real.Gamma (1 - α) * gridStep t j *
        ((b ^ (1 - α) / ((1 - α) * Real.Gamma (1 - α)) -
          a ^ (1 - α) / ((1 - α) * Real.Gamma (1 - α))) / gridStep t j)
    field_simp
  have hrhs : (∫ z in Ioi (0 : ℝ), z ^ (α - 1) *
      ∫ x in Ioi (0 : ℝ), Real.exp (-(x * z)) * (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x) =
      gridStep t j * ∫ z in Ioi (0 : ℝ), z ^ (α - 1) *
        (Real.exp (-t k * z) * (Real.exp (t j * z) - Real.exp (t (j - 1) * z)) /
          (gridStep t j * z)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    have hcongr : EqOn (fun x : ℝ ↦ Real.exp (-(x * z)) *
        (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x)
        ((Ioo a b).indicator (fun x : ℝ ↦ Real.exp (-(x * z)))) (Ioi 0) := by
      intro x _
      by_cases hx : x ∈ Ioo a b <;> simp [hx]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub,
      exp_sub_intervalIntegral hab hz]
    have hexp : Real.exp (-(a * z)) - Real.exp (-(b * z)) =
        Real.exp (-t k * z) * (Real.exp (t j * z) - Real.exp (t (j - 1) * z)) := by
      dsimp [a, b]
      rw [show -((t k - t j) * z) = -t k * z + t j * z by ring,
        show -((t k - t (j - 1)) * z) = -t k * z + t (j - 1) * z by ring,
        Real.exp_add, Real.exp_add, ← mul_sub]
    rw [hexp]
    have hτ : gridStep t j ≠ 0 := (gridStep_pos ht hj).ne'
    field_simp
  have hton' : (∫ x in Ioi (0 : ℝ), x ^ (-α) * (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x) =
      (Real.Gamma α)⁻¹ * ∫ z in Ioi (0 : ℝ), z ^ (α - 1) *
        ∫ x in Ioi (0 : ℝ), Real.exp (-(x * z)) * (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x := by
    simpa [show -α = -α by rfl] using hton
  rw [hlhs, hrhs] at hton'
  have hτ : gridStep t j ≠ 0 := (gridStep_pos ht hj).ne'
  have hΓα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
  have hΓ1 : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
  rw [eq_div_iff (mul_ne_zero hΓα hΓ1)]
  have hstep : gridStep t j * (l1Kernel α t k j * (Real.Gamma α * Real.Gamma (1 - α))) =
      gridStep t j * ∫ z in Ioi (0 : ℝ), z ^ (α - 1) *
        (Real.exp (-t k * z) * (Real.exp (t j * z) - Real.exp (t (j - 1) * z)) /
          (gridStep t j * z)) := by
    have hmul := congrArg (Real.Gamma α * ·) hton'
    rw [mul_inv_cancel_left₀ hΓα] at hmul
    linarith
  exact mul_left_cancel₀ hτ hstep

private lemma integrableOn_finset_sum_Ioi {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Ioi (0 : ℝ))) :
    IntegrableOn (fun z ↦ ∑ i ∈ s, f i z) (Ioi (0 : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum_Ioi {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Ioi (0 : ℝ))) :
    (∫ z in Ioi (0 : ℝ), ∑ i ∈ s, f i z) = ∑ i ∈ s, ∫ z in Ioi (0 : ℝ), f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum_Ioi s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
    rw [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma quad_rankOne_lowerTri_nonneg (a b w : ℕ → ℝ)
    (ha : ∀ k, 1 ≤ k → 0 < a k) (hb : ∀ k, 1 ≤ k → 0 < b k)
    (hmono : ∀ k, 1 ≤ k → b (k + 1) / a (k + 1) ≤ b k / a k) (n : ℕ) :
    0 ≤ ∑ k ∈ Finset.Icc 1 n, w k * ∑ j ∈ Finset.Icc 1 k, (b k * a j) * w j := by
  let S : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.Icc 1 k, a j * w j
  have hS0 : S 0 = 0 := by simp [S]
  have hS_succ : ∀ k, S (k + 1) = S k + a (k + 1) * w (k + 1) := by
    intro k
    have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    dsimp [S]
    rw [hsp, Finset.sum_insert hnot, add_comm]
  have hid : ∀ m, ∑ k ∈ Finset.Icc 1 m, w k * ∑ j ∈ Finset.Icc 1 k, (b k * a j) * w j =
      (1 / 2) * (b m / a m) * (S m) ^ 2 +
        (1 / 2) * ∑ k ∈ Finset.Icc 1 (m - 1), (b k / a k - b (k + 1) / a (k + 1)) * (S k) ^ 2 +
        (1 / 2) * ∑ k ∈ Finset.Icc 1 m, (b k / a k) * (S k - S (k - 1)) ^ 2 := by
    intro m
    induction m with
    | zero => simp [S]
    | succ k ih =>
      have hsp1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hsp1, Finset.sum_insert hnot1, ih, Finset.sum_insert hnot1]
      have hinner : ∑ j ∈ Finset.Icc 1 (k + 1), (b (k + 1) * a j) * w j =
          b (k + 1) * S (k + 1) := by
        dsimp [S]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      have ha1 : a (k + 1) ≠ 0 := (ha (k + 1) (by omega)).ne'
      have hw1 : w (k + 1) = (S (k + 1) - S k) / a (k + 1) := by
        rw [hS_succ k]; field_simp; ring
      rw [hinner, hw1]
      rcases k with _ | k'
      · simp [hS0]
        field_simp
        ring
      · have hsp2 : Finset.Icc 1 (k' + 1) = insert (k' + 1) (Finset.Icc 1 k') := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot2 : k' + 1 ∉ Finset.Icc 1 k' := by simp
        have hsub : k' + 1 - 1 = k' := by omega
        have hsub2 : k' + 1 + 1 - 1 = k' + 1 := by omega
        rw [hsub, hsub2]
        have hsplit : ∑ x ∈ Finset.Icc 1 (k' + 1), (b x / a x - b (x + 1) / a (x + 1)) * S x ^ 2 =
            (b (k' + 1) / a (k' + 1) - b (k' + 1 + 1) / a (k' + 1 + 1)) * S (k' + 1) ^ 2 +
              ∑ x ∈ Finset.Icc 1 k', (b x / a x - b (x + 1) / a (x + 1)) * S x ^ 2 := by
          rw [hsp2, Finset.sum_insert hnot2]
        rw [hsplit]
        field_simp
        ring
  rw [hid n]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · rcases n with _ | m
    · simp [hS0]
    · exact mul_nonneg (mul_nonneg (by norm_num) (div_pos (hb _ (by omega)) (ha _ (by omega))).le)
        (sq_nonneg _)
  · refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk
    exact mul_nonneg (sub_nonneg.mpr (hmono k hk.1)) (sq_nonneg _)
  · refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk
    exact mul_nonneg (div_pos (hb k hk.1) (ha k hk.1)).le (sq_nonneg _)

private lemma l1Kernel_laplace_double_sum {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) (n : ℕ) (u v : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 n, u k * ∑ j ∈ Finset.Icc 1 k, l1Kernel α t k j * v j) =
      (∫ z in Ioi (0 : ℝ), z ^ (α - 1) *
        ∑ k ∈ Finset.Icc 1 n, u k * ∑ j ∈ Finset.Icc 1 k,
          (Real.exp (-t k * z) *
            ((Real.exp (t j * z) - Real.exp (t (j - 1) * z)) / (gridStep t j * z))) * v j) /
        (Real.Gamma α * Real.Gamma (1 - α)) := by
  let g : ℕ → ℕ → ℝ → ℝ := fun k j z ↦
    z ^ (α - 1) * (Real.exp (-t k * z) * (Real.exp (t j * z) - Real.exp (t (j - 1) * z)) /
      (gridStep t j * z))
  have hint : ∀ k ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 k,
      IntegrableOn (fun z ↦ (u k * v j) * g k j z) (Ioi 0) := by
    intro k _ j hj
    rw [Finset.mem_Icc] at hj
    exact (l1Kernel_laplace_integrand_integrable hα0 hα1 ht hj.2).const_mul _
  have h1 : (∑ k ∈ Finset.Icc 1 n, u k * ∑ j ∈ Finset.Icc 1 k, l1Kernel α t k j * v j) =
      ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 k,
        (∫ z in Ioi (0 : ℝ), (u k * v j) * g k j z) / (Real.Gamma α * Real.Gamma (1 - α)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [l1Kernel_eq_laplace hα0 hα1 ht hj.1 hj.2, integral_const_mul]
    ring
  have h2 :
      (∫ z in Ioi (0 : ℝ),
          ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 k, (u k * v j) * g k j z) =
      ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 k, ∫ z in Ioi (0 : ℝ), (u k * v j) * g k j z := by
    rw [setIntegral_finset_sum_Ioi _ _ fun k hk ↦
      integrableOn_finset_sum_Ioi _ _ fun j hj ↦ hint k hk j hj]
    exact Finset.sum_congr rfl fun k hk ↦
      setIntegral_finset_sum_Ioi _ _ fun j hj ↦ hint k hk j hj
  rw [h1]
  simp_rw [← Finset.sum_div]
  rw [← h2]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [g]; ring

/-- **Positive semidefiniteness of the nonuniform $L1$ convolution kernel** (Liao–Li–Zhang):
for $0 < \alpha < 1$, any strictly increasing grid $t$, any $n \in \mathbb{N}$, and any real
sequence $w : \mathbb{N} \to \mathbb{R}$,
$0 \le \sum_{k=1}^n w_k \sum_{j=1}^k A_{k-j}^{(k)} w_j$. -/
theorem l1Kernel_inner_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) (n : ℕ) (w : ℕ → ℝ) :
    0 ≤ ∑ k ∈ Finset.Icc 1 n, w k * ∑ j ∈ Finset.Icc 1 k, l1Kernel α t k j * w j := by
  rw [l1Kernel_laplace_double_sum hα0 hα1 ht n w w]
  have hΓ : 0 < Real.Gamma α * Real.Gamma (1 - α) :=
    mul_pos (Real.Gamma_pos_of_pos hα0) (Real.Gamma_pos_of_pos (sub_pos.mpr hα1))
  refine div_nonneg (setIntegral_nonneg measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_) hΓ.le
  refine mul_nonneg (Real.rpow_pos_of_pos hz _).le ?_
  let a : ℕ → ℝ := fun j ↦ (Real.exp (t j * z) - Real.exp (t (j - 1) * z)) / (gridStep t j * z)
  let b : ℕ → ℝ := fun k ↦ Real.exp (-t k * z)
  have ha_pos : ∀ k, 1 ≤ k → 0 < a k := by
    intro k hk
    have hlt : t (k - 1) < t k := ht (Nat.sub_lt hk one_pos)
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hlt hz)))
      (mul_pos (gridStep_pos ht hk) hz)
  have hb_pos : ∀ k, 1 ≤ k → 0 < b k := fun k _ ↦ Real.exp_pos _
  have hmono : ∀ k, 1 ≤ k → b (k + 1) / a (k + 1) ≤ b k / a k := by
    intro k hk
    have hlt1 : t (k - 1) < t k := ht (Nat.sub_lt hk one_pos)
    have hlt2 : t k < t (k + 1) := ht (Nat.lt_succ_self k)
    have hderiv : ∀ x : ℝ,
        HasDerivAt (fun s : ℝ ↦ Real.exp (s * z)) (Real.exp (x * z) * z) x := by
      intro x
      have hlin : HasDerivAt (fun s : ℝ ↦ s * z) z x := by
        simpa using (hasDerivAt_id' x).mul_const z
      exact (Real.hasDerivAt_exp (x * z)).comp x hlin
    obtain ⟨ξ₁, hξ₁, hmvt1⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ Real.exp (s * z))
      (fun s ↦ Real.exp (s * z) * z) hlt1
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hderiv x)
    obtain ⟨ξ₂, hξ₂, hmvt2⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ Real.exp (s * z))
      (fun s ↦ Real.exp (s * z) * z) hlt2
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hderiv x)
    have ha_eq : a k = Real.exp (ξ₁ * z) := by
      dsimp only [a]
      rw [gridStep_def, div_mul_eq_div_div, ← hmvt1, mul_div_cancel_right₀ _ hz.ne']
    have ha1_eq : a (k + 1) = Real.exp (ξ₂ * z) := by
      dsimp only [a]
      rw [gridStep_def, Nat.add_sub_cancel, div_mul_eq_div_div, ← hmvt2,
        mul_div_cancel_right₀ _ hz.ne']
    have hratio1 : b k / a k = Real.exp (-(t k + ξ₁) * z) := by
      dsimp [b]; rw [ha_eq, ← Real.exp_sub]; congr 1; ring
    have hratio2 : b (k + 1) / a (k + 1) = Real.exp (-(t (k + 1) + ξ₂) * z) := by
      dsimp [b]; rw [ha1_eq, ← Real.exp_sub]; congr 1; ring
    rw [hratio1, hratio2, Real.exp_le_exp]
    have hsum_lt : t k + ξ₁ < t (k + 1) + ξ₂ := by linarith [hξ₁.2, hξ₂.1, hlt2]
    nlinarith
  exact quad_rankOne_lowerTri_nonneg a b w ha_pos hb_pos hmono n

/-- **Positive semidefiniteness of the nonuniform $L1$ Caputo inner product**:
for $0 < \alpha < 1$, any strictly increasing grid $t$, any $n \in \mathbb{N}$, and any sequence
$w : \mathbb{N} \to \mathbb{R}$,
$0 \le \sum_{k=1}^n (w_k - w_{k-1}) (\mathbb{D}_\tau^\alpha w)^k$. -/
theorem l1Caputo_inner_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) (n : ℕ) (w : ℕ → ℝ) :
    0 ≤ ∑ k ∈ Finset.Icc 1 n, (w k - w (k - 1)) * l1Caputo α t w k := by
  simp_rw [l1Caputo_def]
  exact l1Kernel_inner_nonneg hα0 hα1 ht n (fun j ↦ w j - w (j - 1))

private lemma geom_lowerTri_diff_nonneg (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (w : ℕ → ℝ) (hw0 : w 0 = 0) (n : ℕ) :
    0 ≤ ∑ k ∈ Finset.Icc 1 n, w k * ∑ j ∈ Finset.Icc 1 k, r ^ (k - j) * (w j - w (j - 1)) := by
  let T : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.Icc 1 k, r ^ (k - j) * w j
  have hT0 : T 0 = 0 := by simp [T]
  have hT_rec : ∀ k, T (k + 1) = r * T k + w (k + 1) := by
    intro k
    have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    dsimp [T]
    rw [hsp, Finset.sum_insert hnot, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ']
    ring
  have hw_eq : ∀ k, 1 ≤ k → w k = T k - r * T (k - 1) := by
    intro k hk
    rcases k with _ | m
    · omega
    · rw [Nat.succ_sub_one, hT_rec m]; ring
  have hinner : ∀ k, 1 ≤ k →
      (∑ j ∈ Finset.Icc 1 k, r ^ (k - j) * (w j - w (j - 1))) = T k - T (k - 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp [T, hw0]
    | succ m hm ih =>
      have hsp : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hsp, Finset.sum_insert hnot, Nat.sub_self, pow_zero, one_mul]
      have hshift : (∑ j ∈ Finset.Icc 1 m, r ^ (m + 1 - j) * (w j - w (j - 1))) =
          r * ∑ j ∈ Finset.Icc 1 m, r ^ (m - j) * (w j - w (j - 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ']
        ring
      have hsub : m + 1 - 1 = m := by omega
      rw [hshift, ih, hsub, hw_eq (m + 1) (by omega), hw_eq m hm, hsub]
      ring
  have hid : ∀ m,
      (∑ k ∈ Finset.Icc 1 m, w k * ∑ j ∈ Finset.Icc 1 k, r ^ (k - j) * (w j - w (j - 1))) =
      ((1 + r) / 2) * ∑ k ∈ Finset.Icc 1 m, (T k - T (k - 1)) ^ 2 +
        ((1 - r) / 2) * (T m) ^ 2 := by
    intro m
    induction m with
    | zero => simp [T]
    | succ k ih =>
      have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      have hsub : k + 1 - 1 = k := by omega
      rw [hsp, Finset.sum_insert hnot, ih, Finset.sum_insert hnot,
        hw_eq (k + 1) (by omega), hinner (k + 1) (by omega), hsub]
      ring
  rw [hid n]
  exact add_nonneg
    (mul_nonneg (by linarith) (Finset.sum_nonneg fun k _ ↦ sq_nonneg _))
    (mul_nonneg (by linarith) (sq_nonneg _))

/-- On a **uniform** grid $t_k = t_0 + k \tau$ ($\tau > 0$) with $w_0 = 0$, the state-paired
$L1$ inner product $\sum_{k=1}^n w_k (\mathbb{D}_\tau^\alpha w)^k$ is also nonnegative. -/
theorem l1Caputo_uniform_inner_nonneg {α t₀ τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hτ : 0 < τ) (n : ℕ) {w : ℕ → ℝ} (hw0 : w 0 = 0) :
    0 ≤ ∑ k ∈ Finset.Icc 1 n, w k * l1Caputo α (fun k ↦ t₀ + k * τ) w k := by
  let t : ℕ → ℝ := fun k ↦ t₀ + k * τ
  have ht : StrictMono t := fun i j hij ↦ by
    dsimp [t]
    linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hτ]
  simp_rw [l1Caputo_def]
  rw [l1Kernel_laplace_double_sum hα0 hα1 ht n w (fun j ↦ w j - w (j - 1))]
  have hΓ : 0 < Real.Gamma α * Real.Gamma (1 - α) :=
    mul_pos (Real.Gamma_pos_of_pos hα0) (Real.Gamma_pos_of_pos (sub_pos.mpr hα1))
  refine div_nonneg (setIntegral_nonneg measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_) hΓ.le
  have hker_uni : ∀ k j, 1 ≤ j → j ≤ k →
      Real.exp (-t k * z) *
        ((Real.exp (t j * z) - Real.exp (t (j - 1) * z)) / (gridStep t j * z)) =
        ((1 - Real.exp (-(τ * z))) / (τ * z)) * (Real.exp (-(τ * z))) ^ (k - j) := by
    intro k j hj hjk
    have hstep : gridStep t j = τ := by
      rw [gridStep_def]; dsimp [t]
      rw [Nat.cast_sub hj]
      push_cast
      ring
    have hexp : Real.exp (-t k * z) * (Real.exp (t j * z) - Real.exp (t (j - 1) * z)) =
        (1 - Real.exp (-(τ * z))) * (Real.exp (-(τ * z))) ^ (k - j) := by
      dsimp [t]
      have h1 : -(t₀ + (k : ℝ) * τ) * z + (t₀ + (j : ℝ) * τ) * z =
          ((k - j : ℕ) : ℝ) * -(τ * z) := by
        rw [Nat.cast_sub hjk]; ring
      have h2 : -(t₀ + (k : ℝ) * τ) * z + (t₀ + ((j - 1 : ℕ) : ℝ) * τ) * z =
          -(τ * z) + ((k - j : ℕ) : ℝ) * -(τ * z) := by
        rw [Nat.cast_sub hj, Nat.cast_sub hjk]; push_cast; ring
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add, h1, h2, Real.exp_add, Real.exp_nat_mul]
      ring
    rw [hstep, ← mul_div_assoc, hexp]
    ring
  have hrew : (z ^ (α - 1) * ∑ k ∈ Finset.Icc 1 n, w k * ∑ j ∈ Finset.Icc 1 k,
      (Real.exp (-t k * z) *
        ((Real.exp (t j * z) - Real.exp (t (j - 1) * z)) / (gridStep t j * z))) *
        (w j - w (j - 1))) =
      z ^ (α - 1) * ((1 - Real.exp (-(τ * z))) / (τ * z)) *
        ∑ k ∈ Finset.Icc 1 n, w k * ∑ j ∈ Finset.Icc 1 k,
          (Real.exp (-(τ * z))) ^ (k - j) * (w j - w (j - 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [hker_uni k j hj.1 hj.2]
    ring
  rw [hrew]
  have hpref : 0 ≤ z ^ (α - 1) * ((1 - Real.exp (-(τ * z))) / (τ * z)) := by
    refine mul_nonneg (Real.rpow_pos_of_pos hz _).le ?_
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) (by nlinarith)
  exact mul_nonneg hpref
    (geom_lowerTri_diff_nonneg (Real.exp (-(τ * z))) (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by nlinarith)) w hw0 n)

/-- On a **nonuniform** grid, pairing $(\mathbb{D}_\tau^\alpha w)^k$ with $w_k$ (instead of
$w_k - w_{k-1}$) can fail to be nonnegative even when $w_0 = 0$: explicit counterexample at
$\alpha = 1/2$ on $t_0 = 0, t_1 = 1, t_2 = 101/100$ with $w = (0, 9/2, 1)$. -/
theorem exists_neg_l1Caputo_state_inner :
    ∃ (α : ℝ) (t w : ℕ → ℝ),
      0 < α ∧ α < 1 ∧ StrictMono t ∧ w 0 = 0 ∧
        ∑ k ∈ Finset.Icc 1 2, w k * l1Caputo α t w k < 0 := by
  let t : ℕ → ℝ := fun k ↦ if k = 0 then 0 else if k = 1 then 1 else 1 + (k - 1 : ℝ) / 100
  let w : ℕ → ℝ := fun k ↦ if k = 1 then 9 / 2 else if k = 2 then 1 else 0
  refine ⟨1 / 2, t, w, by norm_num, by norm_num, strictMono_nat_of_lt_succ ?_, ?_, ?_⟩
  · intro k
    rcases k with _ | _ | k
    · norm_num [t]
    · norm_num [t]
    · simp only [t, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        show k + 1 + 1 ≠ 1 by omega, show k + 1 + 1 + 1 ≠ 1 by omega]
      push_cast
      linarith
  · simp [w]
  · have hsp1 : Finset.Icc 1 1 = {1} := rfl
    have hsp2 : Finset.Icc 1 2 = {1, 2} := rfl
    have ht0 : t 0 = 0 := rfl
    have ht1 : t 1 = 1 := rfl
    have ht2 : t 2 = 101 / 100 := by norm_num [t]
    have hw0 : w 0 = 0 := rfl
    have hw1 : w 1 = 9 / 2 := rfl
    have hw2 : w 2 = 1 := rfl
    have hs1 : gridStep t 1 = 1 := by rw [gridStep_def]; simp [ht1, ht0]
    have hs2 : gridStep t 2 = 1 / 100 := by rw [gridStep_def]; simp [ht2, ht1]; norm_num
    have h10 : (1 / 100 : ℝ) ^ (1 / 2 : ℝ) = 1 / 10 := by norm_num
    have hk11 : l1Kernel (1 / 2) t 1 1 = 1 / Real.Gamma (3 / 2) := by
      rw [l1Kernel_def, hs1, ht1, ht0, sub_zero, sub_self, rlKernel_def, rlKernel_def]
      norm_num
    have hk21 : l1Kernel (1 / 2) t 2 1 =
        ((101 / 100 : ℝ) ^ (1 / 2 : ℝ) - 1 / 10) / Real.Gamma (3 / 2) := by
      rw [l1Kernel_def, hs1, ht2, ht0, ht1, sub_zero, rlKernel_def, rlKernel_def]
      norm_num [h10]
      ring
    have hk22 : l1Kernel (1 / 2) t 2 2 = 10 / Real.Gamma (3 / 2) := by
      rw [l1Kernel_def, hs2, ht2, ht1, sub_self, rlKernel_def, rlKernel_def]
      norm_num [h10]
      ring
    rw [hsp2, Finset.sum_pair (by decide), l1Caputo_def, l1Caputo_def, hsp1, hsp2,
      Finset.sum_singleton, Finset.sum_pair (by decide), hw0, hw1, hw2, hk11, hk21, hk22]
    have hsqrt : (101 / 100 : ℝ) ^ (1 / 2 : ℝ) < 11 / 10 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by norm_num)]
      norm_num
    have hΓ : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hnum : (9 / 2 : ℝ) * (9 / 2) +
        ((101 / 100 : ℝ) ^ (1 / 2 : ℝ) - 1 / 10) * (9 / 2) + 10 * (1 - 9 / 2) < 0 := by
      linarith
    have heq : (9 / 2 : ℝ) * (1 / Real.Gamma (3 / 2) * (9 / 2 - 0)) +
        1 * (((101 / 100 : ℝ) ^ (1 / 2 : ℝ) - 1 / 10) / Real.Gamma (3 / 2) * (9 / 2 - 0) +
          10 / Real.Gamma (3 / 2) * (1 - 9 / 2)) =
        ((9 / 2 : ℝ) * (9 / 2) +
          ((101 / 100 : ℝ) ^ (1 / 2 : ℝ) - 1 / 10) * (9 / 2) + 10 * (1 - 9 / 2)) /
          Real.Gamma (3 / 2) := by
      ring
    rw [heq]
    exact div_neg_of_neg_of_pos hnum hΓ

end L1PositiveSemidefinite

end NumericalAnalysis
