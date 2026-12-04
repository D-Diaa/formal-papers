module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Iterated Logarithms and Quadratic Decay Comparison Kernels

This module develops the iterated real logarithm `Real.iteratedLog` and iterated exponential
`Real.iteratedExp`, together with the iterated-logarithm product `Real.iteratedLogProduct`, the
quadratic decay comparison factor `Real.iteratedLogQuadFactor`, the shifted
Pigola–Rigoli–Setti (PRS) comparison kernel `Real.iteratedLogPRSKernel`, and smooth positive
approximation of positive continuous functions on $[0, \infty)$.

## Main declarations

* `Real.iteratedLog`, `Real.iteratedLog_def`, `Real.iteratedLog_zero`, `Real.iteratedLog_succ`,
  `Real.iteratedExp`, `Real.iteratedExp_def`, `Real.iteratedExp_zero`, `Real.iteratedExp_succ`,
  `Real.iteratedExp_pos`, `Real.strictMono_iteratedExp`, `Real.one_le_iteratedExp_one`,
  `Real.iteratedExp_one_lt_iteratedExp_succ`, `Real.iteratedLog_iteratedExp_of_le`,
  `Real.iteratedExp_iteratedLog_succ`, `Real.iteratedLog_pos`, `Real.one_le_iteratedLog`,
  `Real.hasDerivAt_iteratedLog`, `Real.contDiffOn_iteratedLog`,
  `Real.contDiffOn_iteratedLog_of_pos`, `Real.strictMonoOn_iteratedLog`,
  `Real.strictMonoOn_iteratedLog_of_pos`, `Real.tendsto_iteratedLog_atTop`: core iterated
  logarithm and exponential theory.
* `Real.iteratedLogProduct`, `Real.iteratedLogProduct_def`, `Real.one_le_iteratedLogProduct`,
  `Real.strictMonoOn_iteratedLogProduct`, `Real.contDiffOn_iteratedLogProduct`,
  `Real.continuousOn_iteratedLogProduct`, `Real.tendsto_iteratedLogProduct_atTop`: products
  $\prod_{j=1}^k \log^{(j)}(r)$.
* `Real.iteratedLogQuadFactor`, `Real.iteratedLogQuadFactor_def`,
  `Real.iteratedLogQuadFactor_pos`, `Real.one_le_iteratedLogQuadFactor`,
  `Real.strictMonoOn_iteratedLogQuadFactor`, `Real.contDiffOn_iteratedLogQuadFactor`,
  `Real.tendsto_iteratedLogQuadFactor_atTop`: quadratic iterated-log factors
  $r^2 \prod_{j=1}^k \log^{(j)}(r)$.
* `Real.iteratedLogPRSKernel`, `Real.iteratedLogPRSKernel_def`,
  `Real.iteratedLogPRSKernel_zero_pos`, `Real.one_le_iteratedLogPRSKernel_zero`,
  `Real.contDiffOn_iteratedLogPRSKernel_nhds`, `Real.contDiffOn_iteratedLogPRSKernel`,
  `Real.strictMonoOn_iteratedLogPRSKernel`, `Real.monotoneOn_iteratedLogPRSKernel`,
  `Real.hasDerivAt_iteratedLogPRSKernel`, `Real.deriv_iteratedLogPRSKernel_nonneg`,
  `Real.tendsto_integral_inv_sqrt_iteratedLogPRSKernel_atTop`,
  `Real.eventually_mul_iteratedLogPRSKernel_sqrt_div_le`: verification of all four
  Pigola–Rigoli–Setti comparison conditions for
  $G_k(t) = \mathrm{iteratedLogQuadFactor}(k, t + \exp^{(k)}(1))$.
* `Real.exists_contDiff_between_of_continuous_pos`: smooth approximation of a positive continuous
  function on $[0, \infty)$ within $[\sigma, 2\sigma]$.
* `Real.iteratedLog_two_iteratedExp`, `Real.iteratedLogProduct_pos_witness`,
  `Real.iteratedLogProduct_zero_at_one`, `Real.iteratedLogProduct_neg_witness`,
  `Real.not_strictMonoOn_iteratedLogProduct_zero`, `Real.iteratedLogPRSKernel_one_zero`: positive
  and negative boundary witnesses.
-/

@[expose] public section

noncomputable section

open Filter Finset Set
open scoped ContDiff Manifold Topology

namespace Real

/-! ### Iterated logarithms and iterated exponentials -/

/-- The `j`-fold iterated real natural logarithm: `iteratedLog 0 = id` and
`iteratedLog (j + 1) = Real.log ∘ iteratedLog j`. -/
def iteratedLog : ℕ → ℝ → ℝ
  | 0 => id
  | j + 1 => log ∘ iteratedLog j

/-- Pointwise iteration formula `Real.iteratedLog j x = Real.log^[j] x`. -/
theorem iteratedLog_def (j : ℕ) (x : ℝ) : iteratedLog j x = log^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih => simp [iteratedLog, Function.iterate_succ_apply', ih]

/-- Base case `Real.iteratedLog 0 x = x`. -/
@[simp, grind =]
theorem iteratedLog_zero (x : ℝ) : iteratedLog 0 x = x := rfl

/-- Recursive step `Real.iteratedLog (j + 1) x = Real.log (Real.iteratedLog j x)`. -/
@[simp, grind =]
theorem iteratedLog_succ (j : ℕ) (x : ℝ) : iteratedLog (j + 1) x = log (iteratedLog j x) := rfl

/-- Order-one iterated logarithm agrees with `Real.log`. -/
theorem iteratedLog_one (x : ℝ) : iteratedLog 1 x = log x := rfl

private lemma iteratedLog_one_eq : iteratedLog 1 = log :=
  funext iteratedLog_one

/-- Additive composition law:
`Real.iteratedLog (i + j) x = Real.iteratedLog i (Real.iteratedLog j x)`. -/
theorem iteratedLog_add (i j : ℕ) (x : ℝ) :
    iteratedLog (i + j) x = iteratedLog i (iteratedLog j x) := by
  induction i with
  | zero => simp
  | succ i ih => simp [Nat.succ_add, ih]

/-- The `j`-fold iterated real exponential: `iteratedExp 0 = id` and
`iteratedExp (j + 1) = Real.exp ∘ iteratedExp j`. -/
def iteratedExp : ℕ → ℝ → ℝ
  | 0 => id
  | j + 1 => exp ∘ iteratedExp j

/-- Pointwise iteration formula `Real.iteratedExp j x = Real.exp^[j] x`. -/
theorem iteratedExp_def (j : ℕ) (x : ℝ) : iteratedExp j x = exp^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih => simp [iteratedExp, Function.iterate_succ_apply', ih]

/-- Base case `Real.iteratedExp 0 x = x`. -/
@[simp, grind =]
theorem iteratedExp_zero (x : ℝ) : iteratedExp 0 x = x := rfl

/-- Recursive step `Real.iteratedExp (j + 1) x = Real.exp (Real.iteratedExp j x)`. -/
@[simp, grind =]
theorem iteratedExp_succ (j : ℕ) (x : ℝ) : iteratedExp (j + 1) x = exp (iteratedExp j x) := rfl

/-- Order-one iterated exponential agrees with `Real.exp`. -/
theorem iteratedExp_one (x : ℝ) : iteratedExp 1 x = exp x := rfl

/-- Additive composition law:
`Real.iteratedExp (i + j) x = Real.iteratedExp i (Real.iteratedExp j x)`. -/
theorem iteratedExp_add (i j : ℕ) (x : ℝ) :
    iteratedExp (i + j) x = iteratedExp i (iteratedExp j x) := by
  induction i with
  | zero => simp
  | succ i ih => simp [Nat.succ_add, ih]

/-- Shift identity at zero: `Real.iteratedExp (j + 1) 0 = Real.iteratedExp j 1`. -/
theorem iteratedExp_succ_zero (j : ℕ) : iteratedExp (j + 1) 0 = iteratedExp j 1 := by
  induction j with
  | zero => simp
  | succ j ih => rw [iteratedExp_succ, ih, iteratedExp_succ]

/-- For every `j ≥ 1` and `x : ℝ`, `Real.iteratedExp j x` is strictly positive. -/
theorem iteratedExp_pos {j : ℕ} (hj : 1 ≤ j) (x : ℝ) : 0 < iteratedExp j x := by
  cases j with
  | zero => omega
  | succ m => exact exp_pos _

/-- If `0 < x`, then `Real.iteratedExp j x` is strictly positive for every `j : ℕ`. -/
theorem iteratedExp_pos_of_pos (j : ℕ) {x : ℝ} (hx : 0 < x) : 0 < iteratedExp j x := by
  cases j with
  | zero => exact hx
  | succ m => exact exp_pos _

/-- Each `Real.iteratedExp j` is strictly monotone on `ℝ`. -/
theorem strictMono_iteratedExp (j : ℕ) : StrictMono (iteratedExp j) := by
  induction j with
  | zero => exact strictMono_id
  | succ j ih => exact fun a b hab ↦ exp_lt_exp.mpr (ih hab)

/-- For every `j : ℕ`, `1 ≤ Real.iteratedExp j 1`. -/
theorem one_le_iteratedExp_one (j : ℕ) : 1 ≤ iteratedExp j 1 := by
  induction j with
  | zero => simp
  | succ j ih => exact one_le_exp (by linarith)

/-- Stepwise linear growth lower bound `Real.iteratedExp j x + 1 ≤ Real.iteratedExp (j + 1) x`. -/
theorem iteratedExp_add_one_le_succ (j : ℕ) (x : ℝ) :
    iteratedExp j x + 1 ≤ iteratedExp (j + 1) x := by
  rw [iteratedExp_succ]
  exact add_one_le_exp _

/-- Strict growth in the iteration count: `Real.iteratedExp j x < Real.iteratedExp (j + 1) x`. -/
theorem iteratedExp_lt_iteratedExp_succ (j : ℕ) (x : ℝ) :
    iteratedExp j x < iteratedExp (j + 1) x := by
  linarith [iteratedExp_add_one_le_succ j x]

/-- Strict growth at `1`: `Real.iteratedExp j 1 < Real.iteratedExp (j + 1) 1`. -/
theorem iteratedExp_one_lt_iteratedExp_succ (j : ℕ) :
    iteratedExp j 1 < iteratedExp (j + 1) 1 :=
  iteratedExp_lt_iteratedExp_succ j 1

/-- Monotonicity of `Real.iteratedExp · x` with respect to the iteration count. -/
theorem iteratedExp_le_of_le {i j : ℕ} (hij : i ≤ j) (x : ℝ) :
    iteratedExp i x ≤ iteratedExp j x := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (iteratedExp_lt_iteratedExp_succ _ x).le

/-- Strict monotonicity of `Real.iteratedExp · x` with respect to strict inequalities of
indices. -/
theorem iteratedExp_lt_of_lt {i j : ℕ} (hij : i < j) (x : ℝ) :
    iteratedExp i x < iteratedExp j x :=
  (iteratedExp_lt_iteratedExp_succ i x).trans_le (iteratedExp_le_of_le hij x)

/-- Gap at zero: `Real.iteratedExp j 0 + 1 ≤ Real.iteratedExp j 1`. -/
theorem iteratedExp_zero_add_one_le_one (j : ℕ) :
    iteratedExp j 0 + 1 ≤ iteratedExp j 1 := by
  rw [← iteratedExp_succ_zero]
  exact iteratedExp_add_one_le_succ j 0

/-- Strict separation `Real.iteratedExp j 0 < Real.iteratedExp j 1`. -/
theorem iteratedExp_zero_lt_one (j : ℕ) : iteratedExp j 0 < iteratedExp j 1 := by
  linarith [iteratedExp_zero_add_one_le_one j]

/-- Left cancellation: for `j ≤ k`, `Real.iteratedLog j (Real.iteratedExp k x) =
Real.iteratedExp (k - j) x`. -/
theorem iteratedLog_iteratedExp_of_le {j k : ℕ} (hjk : j ≤ k) (x : ℝ) :
    iteratedLog j (iteratedExp k x) = iteratedExp (k - j) x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj : j ≤ k := Nat.le_of_succ_le hjk
    have hk : k - j = (k - (j + 1)) + 1 := by omega
    rw [iteratedLog_succ, ih hj, hk, iteratedExp_succ, log_exp]

/-- Exact cancellation `Real.iteratedLog k (Real.iteratedExp k x) = x`. -/
theorem iteratedLog_iteratedExp (k : ℕ) (x : ℝ) :
    iteratedLog k (iteratedExp k x) = x := by
  simpa using iteratedLog_iteratedExp_of_le (le_refl k) x

/-- Right-side step identity `Real.iteratedExp (j + 1) x = Real.iteratedExp j (Real.exp x)`. -/
theorem iteratedExp_succ_apply (j : ℕ) (x : ℝ) :
    iteratedExp (j + 1) x = iteratedExp j (exp x) := by
  simpa [iteratedExp_one] using iteratedExp_add j 1 x

/-- Propagation of strict lower bounds under `Real.iteratedLog`: if `i ≤ j` and
`Real.iteratedExp j 0 < r`, then `Real.iteratedExp (j - i) 0 < Real.iteratedLog i r`. -/
theorem iteratedExp_sub_lt_iteratedLog {i j : ℕ} (hij : i ≤ j) {r : ℝ}
    (hr : iteratedExp j 0 < r) : iteratedExp (j - i) 0 < iteratedLog i r := by
  induction i with
  | zero => simpa using hr
  | succ i ih =>
    have hpos : 0 < iteratedExp (j - i) 0 := iteratedExp_pos (by omega) 0
    have h1 : iteratedExp (j - i) 0 < iteratedLog i r := ih (Nat.le_of_succ_le hij)
    have hstep : j - i = (j - (i + 1)) + 1 := by omega
    rw [iteratedLog_succ]
    calc
      iteratedExp (j - (i + 1)) 0 = log (exp (iteratedExp (j - (i + 1)) 0)) := (log_exp _).symm
      _ = log (iteratedExp (j - i) 0) := by rw [hstep, iteratedExp_succ]
      _ < log (iteratedLog i r) := log_lt_log hpos h1

/-- Propagation of weak lower bounds under `Real.iteratedLog`: if `i ≤ j` and
`Real.iteratedExp j 0 ≤ r`, then `Real.iteratedExp (j - i) 0 ≤ Real.iteratedLog i r`. -/
theorem iteratedExp_sub_le_iteratedLog {i j : ℕ} (hij : i ≤ j) {r : ℝ}
    (hr : iteratedExp j 0 ≤ r) : iteratedExp (j - i) 0 ≤ iteratedLog i r := by
  induction i with
  | zero => simpa using hr
  | succ i ih =>
    have hpos : 0 < iteratedExp (j - i) 0 := iteratedExp_pos (by omega) 0
    have h1 : iteratedExp (j - i) 0 ≤ iteratedLog i r := ih (Nat.le_of_succ_le hij)
    have hstep : j - i = (j - (i + 1)) + 1 := by omega
    rw [iteratedLog_succ]
    calc
      iteratedExp (j - (i + 1)) 0 = log (exp (iteratedExp (j - (i + 1)) 0)) := (log_exp _).symm
      _ = log (iteratedExp (j - i) 0) := by rw [hstep, iteratedExp_succ]
      _ ≤ log (iteratedLog i r) := log_le_log hpos h1

/-- Positivity of `Real.iteratedLog j r` whenever `j ≤ k` and `Real.iteratedExp k 0 < r`. -/
theorem iteratedLog_pos_of_iteratedExp_lt {j k : ℕ} (hjk : j ≤ k) {r : ℝ}
    (hr : iteratedExp k 0 < r) : 0 < iteratedLog j r := by
  have h := iteratedExp_sub_lt_iteratedLog hjk hr
  by_cases hkj : k = j
  · subst hkj; simpa using h
  · exact lt_trans (iteratedExp_pos (by omega) 0) h

/-- Right cancellation: `Real.iteratedExp (j + 1) (Real.iteratedLog (j + 1) r) = r` whenever
`Real.iteratedExp j 0 < r`. -/
theorem iteratedExp_iteratedLog_succ {j : ℕ} {r : ℝ} (hr : iteratedExp j 0 < r) :
    iteratedExp (j + 1) (iteratedLog (j + 1) r) = r := by
  induction j with
  | zero => exact exp_log (by simpa using hr)
  | succ j ih =>
    have hpos : 0 < iteratedLog (j + 1) r := iteratedLog_pos_of_iteratedExp_lt le_rfl hr
    rw [iteratedLog_succ, iteratedExp_succ_apply, exp_log hpos]
    exact ih ((iteratedExp_lt_iteratedExp_succ j 0).trans hr)

/-- Positivity `0 < Real.iteratedLog j r` whenever `j ≤ k` and `Real.iteratedExp k 1 ≤ r`. -/
theorem iteratedLog_pos {j k : ℕ} (hjk : j ≤ k) {r : ℝ} (hr : iteratedExp k 1 ≤ r) :
    0 < iteratedLog j r := by
  apply iteratedLog_pos_of_iteratedExp_lt hjk
  exact (iteratedExp_zero_lt_one k).trans_le hr

/-- Lower bound `1 ≤ Real.iteratedLog j r` whenever `j ≤ k` and `Real.iteratedExp k 1 ≤ r`. -/
theorem one_le_iteratedLog {j k : ℕ} (hjk : j ≤ k) {r : ℝ} (hr : iteratedExp k 1 ≤ r) :
    1 ≤ iteratedLog j r := by
  have hr' : iteratedExp (k + 1) 0 ≤ r := by rwa [iteratedExp_succ_zero]
  have h := iteratedExp_sub_le_iteratedLog (by omega : j ≤ k + 1) hr'
  have hk : k + 1 - j = (k - j) + 1 := by omega
  rw [hk, iteratedExp_succ_zero] at h
  exact (one_le_iteratedExp_one (k - j)).trans h

/-- Strict monotonicity of `Real.iteratedLog (j + 1)` on `(Real.iteratedExp j 0, ∞)`. -/
theorem strictMonoOn_iteratedLog_succ (j : ℕ) :
    StrictMonoOn (iteratedLog (j + 1)) (Set.Ioi (iteratedExp j 0)) := by
  induction j with
  | zero =>
    rw [iteratedLog_one_eq]
    simpa using strictMonoOn_log
  | succ j ih =>
    intro x hx y hy hxy
    have hx' : iteratedExp j 0 < x := lt_trans (iteratedExp_lt_iteratedExp_succ j 0) hx
    have hy' : iteratedExp j 0 < y := lt_trans (iteratedExp_lt_iteratedExp_succ j 0) hy
    have hpos : 0 < iteratedLog (j + 1) x := iteratedLog_pos_of_iteratedExp_lt le_rfl hx
    exact log_lt_log hpos (ih hx' hy' hxy)

/-- Strict monotonicity of `Real.iteratedLog j` on `(Real.iteratedExp j 0, ∞)`. -/
theorem strictMonoOn_iteratedLog (j : ℕ) :
    StrictMonoOn (iteratedLog j) (Set.Ioi (iteratedExp j 0)) := by
  cases j with
  | zero => exact fun _ _ _ _ hxy ↦ hxy
  | succ j =>
    exact (strictMonoOn_iteratedLog_succ j).mono fun _ hx ↦
      (iteratedExp_lt_iteratedExp_succ j 0).trans hx

/-- Strict monotonicity of `Real.iteratedLog j` on `(Real.iteratedExp (j - 1) 0, ∞)` when
`1 ≤ j`. -/
theorem strictMonoOn_iteratedLog_of_pos {j : ℕ} (hj : 1 ≤ j) :
    StrictMonoOn (iteratedLog j) (Set.Ioi (iteratedExp (j - 1) 0)) := by
  cases j with
  | zero => omega
  | succ m => exact strictMonoOn_iteratedLog_succ m

/-- Monotonicity of `Real.iteratedLog j` on `(Real.iteratedExp j 0, ∞)`. -/
theorem monotoneOn_iteratedLog (j : ℕ) :
    MonotoneOn (iteratedLog j) (Set.Ioi (iteratedExp j 0)) :=
  (strictMonoOn_iteratedLog j).monotoneOn

/-- Derivative of `Real.iteratedLog (j + 1)` at any `r > Real.iteratedExp j 0`. -/
theorem hasDerivAt_iteratedLog (j : ℕ) {r : ℝ} (hr : iteratedExp j 0 < r) :
    HasDerivAt (iteratedLog (j + 1))
      (∏ i ∈ Finset.range (j + 1), (iteratedLog i r)⁻¹) r := by
  induction j with
  | zero =>
    have hr0 : r ≠ 0 := ne_of_gt (by simpa using hr)
    rw [iteratedLog_one_eq]
    simpa [Finset.prod_range_one] using hasDerivAt_log hr0
  | succ j ih =>
    have hrj : iteratedExp j 0 < r := (iteratedExp_lt_iteratedExp_succ j 0).trans hr
    have hpos : 0 < iteratedLog (j + 1) r := iteratedLog_pos_of_iteratedExp_lt le_rfl hr
    have hd := (ih hrj).log hpos.ne'
    have hfn : iteratedLog (j + 2) = fun y ↦ log (iteratedLog (j + 1) y) := rfl
    rw [hfn]
    convert hd using 1
    rw [Finset.prod_range_succ, div_eq_mul_inv]

/-- Derivative of `Real.iteratedLog (j + 1)` whenever `j ≤ k` and `Real.iteratedExp k 1 ≤ r`. -/
theorem hasDerivAt_iteratedLog_of_iteratedExp_one_le {j k : ℕ} (hjk : j ≤ k) {r : ℝ}
    (hr : iteratedExp k 1 ≤ r) :
    HasDerivAt (iteratedLog (j + 1)) (∏ i ∈ Finset.range (j + 1), (iteratedLog i r)⁻¹) r :=
  hasDerivAt_iteratedLog j
    (((iteratedExp_le_of_le hjk 0).trans_lt (iteratedExp_zero_lt_one k)).trans_le hr)

/-- Pointwise derivative value of `Real.iteratedLog (j + 1)` on `(Real.iteratedExp j 0, ∞)`. -/
theorem deriv_iteratedLog (j : ℕ) {r : ℝ} (hr : iteratedExp j 0 < r) :
    deriv (iteratedLog (j + 1)) r = ∏ i ∈ Finset.range (j + 1), (iteratedLog i r)⁻¹ :=
  (hasDerivAt_iteratedLog j hr).deriv

/-- `C^n` smoothness of `Real.iteratedLog (j + 1)` on `(Real.iteratedExp j 0, ∞)` for any
`n : ℕ∞ω`. -/
theorem contDiffOn_iteratedLog_succ {n : ℕ∞ω} (j : ℕ) :
    ContDiffOn ℝ n (iteratedLog (j + 1)) (Set.Ioi (iteratedExp j 0)) := by
  induction j with
  | zero =>
    rw [iteratedLog_one_eq]
    exact contDiffOn_log.mono fun _ hx ↦ ne_of_gt (by simpa using hx)
  | succ j ih =>
    have hsub : Set.Ioi (iteratedExp (j + 1) 0) ⊆ Set.Ioi (iteratedExp j 0) := fun _ hx ↦
      (iteratedExp_lt_iteratedExp_succ j 0).trans hx
    exact (ih.mono hsub).log fun _ hx ↦ (iteratedLog_pos_of_iteratedExp_lt le_rfl hx).ne'

/-- `C^n` smoothness of `Real.iteratedLog j` on `(Real.iteratedExp j 0, ∞)` for any
`n : ℕ∞ω`. -/
theorem contDiffOn_iteratedLog {n : ℕ∞ω} (j : ℕ) :
    ContDiffOn ℝ n (iteratedLog j) (Set.Ioi (iteratedExp j 0)) := by
  cases j with
  | zero => exact contDiff_id.contDiffOn
  | succ j =>
    exact (contDiffOn_iteratedLog_succ j).mono fun _ hx ↦
      (iteratedExp_lt_iteratedExp_succ j 0).trans hx

/-- `C^n` smoothness of `Real.iteratedLog j` on `(Real.iteratedExp (j - 1) 0, ∞)` when
`1 ≤ j`. -/
theorem contDiffOn_iteratedLog_of_pos {n : ℕ∞ω} {j : ℕ} (hj : 1 ≤ j) :
    ContDiffOn ℝ n (iteratedLog j) (Set.Ioi (iteratedExp (j - 1) 0)) := by
  cases j with
  | zero => omega
  | succ m => exact contDiffOn_iteratedLog_succ m

/-- Divergence of `Real.iteratedLog j` to `+∞` as `r → +∞`. -/
theorem tendsto_iteratedLog_atTop (j : ℕ) : Tendsto (iteratedLog j) atTop atTop := by
  induction j with
  | zero => exact tendsto_id
  | succ j ih => exact tendsto_log_atTop.comp ih

/-! ### Iterated-logarithm products and quadratic comparison factors -/

/-- The product of the first `k` iterated logarithms:
`iteratedLogProduct k r = ∏ j ∈ Finset.Icc 1 k, iteratedLog j r`. -/
def iteratedLogProduct (k : ℕ) (r : ℝ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 k, iteratedLog j r

/-- Definitional expansion of `Real.iteratedLogProduct`. -/
theorem iteratedLogProduct_def (k : ℕ) (r : ℝ) :
    iteratedLogProduct k r = ∏ j ∈ Finset.Icc 1 k, iteratedLog j r := rfl

/-- Empty-product value `Real.iteratedLogProduct 0 r = 1`. -/
@[simp, grind =]
theorem iteratedLogProduct_zero (r : ℝ) : iteratedLogProduct 0 r = 1 := by
  simp [iteratedLogProduct]

/-- Order-one product value `Real.iteratedLogProduct 1 r = Real.log r`. -/
@[simp, grind =]
theorem iteratedLogProduct_one (r : ℝ) : iteratedLogProduct 1 r = log r := by
  simp [iteratedLogProduct]

/-- Recursive factorization `Real.iteratedLogProduct (k + 1) r =
Real.iteratedLogProduct k r * Real.iteratedLog (k + 1) r`. -/
@[grind =]
theorem iteratedLogProduct_succ (k : ℕ) (r : ℝ) :
    iteratedLogProduct (k + 1) r = iteratedLogProduct k r * iteratedLog (k + 1) r := by
  rw [iteratedLogProduct_def, Finset.prod_Icc_succ_top (by omega), iteratedLogProduct_def]

/-- Algebraic identity equating `∏ i ∈ Finset.range (k + 1), (iteratedLog i r)⁻¹` with
`(r * iteratedLogProduct k r)⁻¹`. -/
theorem prod_range_inv_iteratedLog_eq (k : ℕ) (r : ℝ) :
    (∏ i ∈ Finset.range (k + 1), (iteratedLog i r)⁻¹) =
      (r * iteratedLogProduct k r)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, iteratedLogProduct_succ]
    simp only [mul_inv, mul_assoc]

/-- Positivity of `Real.iteratedLogProduct k r` on `(Real.iteratedExp k 0, ∞)`. -/
theorem iteratedLogProduct_pos (k : ℕ) {r : ℝ} (hr : iteratedExp k 0 < r) :
    0 < iteratedLogProduct k r := by
  rw [iteratedLogProduct_def]
  refine Finset.prod_pos fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  exact iteratedLog_pos_of_iteratedExp_lt hj.2 hr

/-- Lower bound `1 ≤ Real.iteratedLogProduct k r` for `Real.iteratedExp k 1 ≤ r`. -/
theorem one_le_iteratedLogProduct (k : ℕ) {r : ℝ} (hr : iteratedExp k 1 ≤ r) :
    1 ≤ iteratedLogProduct k r := by
  rw [iteratedLogProduct_def]
  refine Finset.one_le_prod₀ fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  exact one_le_iteratedLog hj.2 hr

/-- Monotonicity of `Real.iteratedLogProduct k` on `(Real.iteratedExp k 0, ∞)`. -/
theorem monotoneOn_iteratedLogProduct (k : ℕ) :
    MonotoneOn (iteratedLogProduct k) (Set.Ioi (iteratedExp k 0)) := by
  intro x hx y hy hxy
  rw [iteratedLogProduct_def, iteratedLogProduct_def]
  refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · rw [Finset.mem_Icc] at hj
    exact (iteratedLog_pos_of_iteratedExp_lt hj.2 hx).le
  · rw [Finset.mem_Icc] at hj
    have hxj : iteratedExp j 0 < x := (iteratedExp_le_of_le hj.2 0).trans_lt hx
    have hyj : iteratedExp j 0 < y := (iteratedExp_le_of_le hj.2 0).trans_lt hy
    exact monotoneOn_iteratedLog j hxj hyj hxy

/-- Strict monotonicity of `Real.iteratedLogProduct k` on `(Real.iteratedExp k 0, ∞)` for
`1 ≤ k`. -/
theorem strictMonoOn_iteratedLogProduct {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (iteratedLogProduct k) (Set.Ioi (iteratedExp k 0)) := by
  intro x hx y hy hxy
  rw [iteratedLogProduct_def, iteratedLogProduct_def]
  refine Finset.prod_lt_prod₀ (fun j hj ↦ ?_) (fun j hj ↦ ?_) ?_
  · rw [Finset.mem_Icc] at hj
    exact iteratedLog_pos_of_iteratedExp_lt hj.2 hx
  · rw [Finset.mem_Icc] at hj
    have hxj : iteratedExp j 0 < x := (iteratedExp_le_of_le hj.2 0).trans_lt hx
    have hyj : iteratedExp j 0 < y := (iteratedExp_le_of_le hj.2 0).trans_lt hy
    exact (strictMonoOn_iteratedLog j hxj hyj hxy).le
  · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, ?_⟩
    have hx1 : iteratedExp 1 0 < x := (iteratedExp_le_of_le hk 0).trans_lt hx
    have hy1 : iteratedExp 1 0 < y := (iteratedExp_le_of_le hk 0).trans_lt hy
    exact strictMonoOn_iteratedLog 1 hx1 hy1 hxy

/-- `C^n` smoothness of `Real.iteratedLogProduct k` on `(Real.iteratedExp k 0, ∞)` for any
`n : ℕ∞ω`. -/
theorem contDiffOn_iteratedLogProduct {n : ℕ∞ω} (k : ℕ) :
    ContDiffOn ℝ n (iteratedLogProduct k) (Set.Ioi (iteratedExp k 0)) := by
  unfold iteratedLogProduct
  refine contDiffOn_prod fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  exact (contDiffOn_iteratedLog j).mono fun _ hx ↦ (iteratedExp_le_of_le hj.2 0).trans_lt hx

/-- Continuity of `Real.iteratedLogProduct k` on `(Real.iteratedExp k 0, ∞)`. -/
theorem continuousOn_iteratedLogProduct (k : ℕ) :
    ContinuousOn (iteratedLogProduct k) (Set.Ioi (iteratedExp k 0)) :=
  (contDiffOn_iteratedLogProduct (n := 0) k).continuousOn

/-- Derivative of `Real.iteratedLogProduct k` on `(Real.iteratedExp k 0, ∞)`. -/
theorem hasDerivAt_iteratedLogProduct (k : ℕ) {r : ℝ} (hr : iteratedExp k 0 < r) :
    HasDerivAt (iteratedLogProduct k)
      (∑ j ∈ Finset.Icc 1 k,
        (∏ l ∈ (Finset.Icc 1 k).erase j, iteratedLog l r) *
          (∏ i ∈ Finset.range j, (iteratedLog i r)⁻¹)) r := by
  unfold iteratedLogProduct
  refine HasDerivAt.fun_finsetProd fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  cases j with
  | zero => omega
  | succ m =>
    have hrm : iteratedExp m 0 < r :=
      ((iteratedExp_lt_iteratedExp_succ m 0).trans_le (iteratedExp_le_of_le hj.2 0)).trans hr
    exact hasDerivAt_iteratedLog m hrm

/-- Nonnegativity of `deriv (Real.iteratedLogProduct k)` on `(Real.iteratedExp k 0, ∞)`. -/
theorem deriv_iteratedLogProduct_nonneg (k : ℕ) {r : ℝ} (hr : iteratedExp k 0 < r) :
    0 ≤ deriv (iteratedLogProduct k) r := by
  rw [(hasDerivAt_iteratedLogProduct k hr).deriv]
  refine Finset.sum_nonneg fun j hj ↦ mul_nonneg ?_ ?_
  · refine Finset.prod_nonneg fun l hl ↦ ?_
    exact (iteratedLog_pos_of_iteratedExp_lt (Finset.mem_Icc.mp (Finset.mem_erase.mp hl).2).2 hr).le
  · refine Finset.prod_nonneg fun i hi ↦ inv_nonneg.mpr ?_
    have hik : i ≤ k := (Finset.mem_range.mp hi).le.trans (Finset.mem_Icc.mp hj).2
    exact (iteratedLog_pos_of_iteratedExp_lt hik hr).le

/-- Divergence of `Real.iteratedLogProduct k` to `+∞` as `r → +∞` when `1 ≤ k`. -/
theorem tendsto_iteratedLogProduct_atTop {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (iteratedLogProduct k) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_iteratedLog_atTop 1)
  filter_upwards [eventually_ge_atTop (iteratedExp k 1)] with r hr
  have h1 : iteratedLog 1 r ≤
      iteratedLog 1 r * ∏ j ∈ (Finset.Icc 1 k).erase 1, iteratedLog j r := by
    refine le_mul_of_one_le_right (iteratedLog_pos hk hr).le ?_
    refine Finset.one_le_prod₀ fun j hj ↦ ?_
    exact one_le_iteratedLog (Finset.mem_Icc.mp (Finset.mem_erase.mp hj).2).2 hr
  simpa [iteratedLogProduct_def, ← Finset.mul_prod_erase (Finset.Icc 1 k) (iteratedLog · r)
    (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)] using h1

/-- The quadratic iterated-logarithm factor:
`iteratedLogQuadFactor k r = r ^ 2 * iteratedLogProduct k r`. -/
def iteratedLogQuadFactor (k : ℕ) (r : ℝ) : ℝ :=
  r ^ 2 * iteratedLogProduct k r

/-- Definitional expansion of `Real.iteratedLogQuadFactor`. -/
theorem iteratedLogQuadFactor_def (k : ℕ) (r : ℝ) :
    iteratedLogQuadFactor k r = r ^ 2 * iteratedLogProduct k r := rfl

/-- Order-zero specialization `Real.iteratedLogQuadFactor 0 r = r ^ 2`. -/
@[simp, grind =]
theorem iteratedLogQuadFactor_zero (r : ℝ) : iteratedLogQuadFactor 0 r = r ^ 2 := by
  simp [iteratedLogQuadFactor]

/-- Positivity of `Real.iteratedLogQuadFactor k r` on `(Real.iteratedExp k 0, ∞)`. -/
theorem iteratedLogQuadFactor_pos (k : ℕ) {r : ℝ} (hr : iteratedExp k 0 < r) :
    0 < iteratedLogQuadFactor k r := by
  have hr0 : 0 < r := (iteratedExp_le_of_le (Nat.zero_le k) 0).trans_lt hr
  exact mul_pos (sq_pos_of_pos hr0) (iteratedLogProduct_pos k hr)

/-- Lower bound `1 ≤ Real.iteratedLogQuadFactor k r` for `Real.iteratedExp k 1 ≤ r`. -/
theorem one_le_iteratedLogQuadFactor (k : ℕ) {r : ℝ} (hr : iteratedExp k 1 ≤ r) :
    1 ≤ iteratedLogQuadFactor k r := by
  have hr1 : 1 ≤ r := (one_le_iteratedExp_one k).trans hr
  have hp : 1 ≤ iteratedLogProduct k r := one_le_iteratedLogProduct k hr
  calc
    (1 : ℝ) = 1 * 1 := (one_mul 1).symm
    _ ≤ r ^ 2 * iteratedLogProduct k r :=
      mul_le_mul (by nlinarith) hp zero_le_one (sq_nonneg r)

/-- Strict monotonicity of `Real.iteratedLogQuadFactor k` on `(Real.iteratedExp k 0, ∞)`. -/
theorem strictMonoOn_iteratedLogQuadFactor (k : ℕ) :
    StrictMonoOn (iteratedLogQuadFactor k) (Set.Ioi (iteratedExp k 0)) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := (iteratedExp_le_of_le (Nat.zero_le k) 0).trans_lt hx
  have hsq : x ^ 2 < y ^ 2 := sq_lt_sq' (by linarith) hxy
  have hpx : 0 < iteratedLogProduct k x := iteratedLogProduct_pos k hx
  have hple : iteratedLogProduct k x ≤ iteratedLogProduct k y :=
    monotoneOn_iteratedLogProduct k hx hy hxy.le
  calc
    x ^ 2 * iteratedLogProduct k x < y ^ 2 * iteratedLogProduct k x :=
      mul_lt_mul_of_pos_right hsq hpx
    _ ≤ y ^ 2 * iteratedLogProduct k y :=
      mul_le_mul_of_nonneg_left hple (sq_nonneg y)

/-- Monotonicity of `Real.iteratedLogQuadFactor k` on `(Real.iteratedExp k 0, ∞)`. -/
theorem monotoneOn_iteratedLogQuadFactor (k : ℕ) :
    MonotoneOn (iteratedLogQuadFactor k) (Set.Ioi (iteratedExp k 0)) :=
  (strictMonoOn_iteratedLogQuadFactor k).monotoneOn

/-- `C^n` smoothness of `Real.iteratedLogQuadFactor k` on `(Real.iteratedExp k 0, ∞)` for any
`n : ℕ∞ω`. -/
theorem contDiffOn_iteratedLogQuadFactor {n : ℕ∞ω} (k : ℕ) :
    ContDiffOn ℝ n (iteratedLogQuadFactor k) (Set.Ioi (iteratedExp k 0)) :=
  (contDiff_id.pow 2).contDiffOn.mul (contDiffOn_iteratedLogProduct k)

/-- Explicit derivative of `Real.iteratedLogQuadFactor k` at `r > Real.iteratedExp k 0`. -/
theorem hasDerivAt_iteratedLogQuadFactor (k : ℕ) {r : ℝ} (hr : iteratedExp k 0 < r) :
    HasDerivAt (iteratedLogQuadFactor k)
      ((2 * r) * iteratedLogProduct k r +
        r ^ 2 * ∑ j ∈ Finset.Icc 1 k,
          (∏ l ∈ (Finset.Icc 1 k).erase j, iteratedLog l r) *
            (∏ i ∈ Finset.range j, (iteratedLog i r)⁻¹)) r := by
  unfold iteratedLogQuadFactor
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  exact hsq.mul (hasDerivAt_iteratedLogProduct k hr)

/-- Strict positivity of `deriv (Real.iteratedLogQuadFactor k)` on `(Real.iteratedExp k 0, ∞)`. -/
theorem deriv_iteratedLogQuadFactor_pos (k : ℕ) {r : ℝ} (hr : iteratedExp k 0 < r) :
    0 < deriv (iteratedLogQuadFactor k) r := by
  have hr0 : 0 < r := (iteratedExp_le_of_le (Nat.zero_le k) 0).trans_lt hr
  have hd := hasDerivAt_iteratedLogQuadFactor k hr
  have hprod : 0 < iteratedLogProduct k r := iteratedLogProduct_pos k hr
  have hsum : 0 ≤ ∑ j ∈ Finset.Icc 1 k,
      (∏ l ∈ (Finset.Icc 1 k).erase j, iteratedLog l r) *
        (∏ i ∈ Finset.range j, (iteratedLog i r)⁻¹) := by
    simpa [(hasDerivAt_iteratedLogProduct k hr).deriv] using deriv_iteratedLogProduct_nonneg k hr
  rw [hd.deriv]
  positivity

/-- Divergence of `Real.iteratedLogQuadFactor k` to `+∞` as `r → +∞`. -/
theorem tendsto_iteratedLogQuadFactor_atTop (k : ℕ) :
    Tendsto (iteratedLogQuadFactor k) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_pow_atTop (two_ne_zero))
  filter_upwards [eventually_ge_atTop (iteratedExp k 1)] with r hr
  exact le_mul_of_one_le_right (sq_nonneg r) (one_le_iteratedLogProduct k hr)

/-! ### Pigola–Rigoli–Setti (PRS) comparison kernel verification -/

/-- The shifted Pigola–Rigoli–Setti comparison kernel
`iteratedLogPRSKernel k t = iteratedLogQuadFactor k (t + iteratedExp k 1)`. -/
def iteratedLogPRSKernel (k : ℕ) (t : ℝ) : ℝ :=
  iteratedLogQuadFactor k (t + iteratedExp k 1)

/-- Definitional expansion of `Real.iteratedLogPRSKernel`. -/
theorem iteratedLogPRSKernel_def (k : ℕ) (t : ℝ) :
    iteratedLogPRSKernel k t = iteratedLogQuadFactor k (t + iteratedExp k 1) := rfl

/-- Order-zero kernel `Real.iteratedLogPRSKernel 0 t = (t + 1) ^ 2`. -/
@[simp, grind =]
theorem iteratedLogPRSKernel_zero_order (t : ℝ) :
    iteratedLogPRSKernel 0 t = (t + 1) ^ 2 := by
  simp [iteratedLogPRSKernel]

private lemma iteratedExp_add_gt_iteratedExp_zero (k : ℕ) {t : ℝ} (ht : -1 < t) :
    iteratedExp k 0 < t + iteratedExp k 1 := by
  linarith [iteratedExp_zero_add_one_le_one k]

/-- Positivity of `Real.iteratedLogPRSKernel k t` for all `t > -1`. -/
theorem iteratedLogPRSKernel_pos (k : ℕ) {t : ℝ} (ht : -1 < t) :
    0 < iteratedLogPRSKernel k t :=
  iteratedLogQuadFactor_pos k (iteratedExp_add_gt_iteratedExp_zero k ht)

/-- Lower bound `1 ≤ Real.iteratedLogPRSKernel k t` for all `t ≥ 0`. -/
theorem one_le_iteratedLogPRSKernel (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ iteratedLogPRSKernel k t :=
  one_le_iteratedLogQuadFactor k (by linarith)

/-- PRS condition (i): strict positivity `0 < Real.iteratedLogPRSKernel k 0`. -/
theorem iteratedLogPRSKernel_zero_pos (k : ℕ) : 0 < iteratedLogPRSKernel k 0 :=
  iteratedLogPRSKernel_pos k (by norm_num)

/-- PRS condition (i) strengthened: `1 ≤ Real.iteratedLogPRSKernel k 0`. -/
theorem one_le_iteratedLogPRSKernel_zero (k : ℕ) : 1 ≤ iteratedLogPRSKernel k 0 :=
  one_le_iteratedLogPRSKernel k le_rfl

/-- PRS condition (ii) on an open neighborhood of `[0, ∞)`: `C^∞` smoothness on `(-1 / 2, ∞)`. -/
theorem contDiffOn_iteratedLogPRSKernel_nhds (k : ℕ) :
    ContDiffOn ℝ ∞ (iteratedLogPRSKernel k) (Set.Ioi (-1 / 2 : ℝ)) := by
  refine (contDiffOn_iteratedLogQuadFactor k).comp
    (contDiff_id.add contDiff_const).contDiffOn fun t ht ↦ ?_
  exact iteratedExp_add_gt_iteratedExp_zero k (by linarith [Set.mem_Ioi.mp ht])

/-- PRS condition (ii): `C^∞` smoothness of `Real.iteratedLogPRSKernel k` on `[0, ∞)`. -/
theorem contDiffOn_iteratedLogPRSKernel (k : ℕ) :
    ContDiffOn ℝ ∞ (iteratedLogPRSKernel k) (Set.Ici 0) :=
  (contDiffOn_iteratedLogPRSKernel_nhds k).mono fun _ ht ↦
    Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp ht])

/-- Strict monotonicity of `Real.iteratedLogPRSKernel k` on `[0, ∞)`. -/
theorem strictMonoOn_iteratedLogPRSKernel (k : ℕ) :
    StrictMonoOn (iteratedLogPRSKernel k) (Set.Ici 0) := by
  intro x hx y hy hxy
  exact strictMonoOn_iteratedLogQuadFactor k
    (iteratedExp_add_gt_iteratedExp_zero k (by linarith [Set.mem_Ici.mp hx]))
    (iteratedExp_add_gt_iteratedExp_zero k (by linarith [Set.mem_Ici.mp hy]))
    (by gcongr)

/-- PRS condition (ii): monotonicity of `Real.iteratedLogPRSKernel k` on `[0, ∞)`. -/
theorem monotoneOn_iteratedLogPRSKernel (k : ℕ) :
    MonotoneOn (iteratedLogPRSKernel k) (Set.Ici 0) :=
  (strictMonoOn_iteratedLogPRSKernel k).monotoneOn

/-- Derivative of `Real.iteratedLogPRSKernel k` at any `t > -1 / 2`. -/
theorem hasDerivAt_iteratedLogPRSKernel (k : ℕ) {t : ℝ} (ht : -1 / 2 < t) :
    HasDerivAt (iteratedLogPRSKernel k)
      ((2 * (t + iteratedExp k 1)) * iteratedLogProduct k (t + iteratedExp k 1) +
        (t + iteratedExp k 1) ^ 2 * ∑ j ∈ Finset.Icc 1 k,
          (∏ l ∈ (Finset.Icc 1 k).erase j, iteratedLog l (t + iteratedExp k 1)) *
            (∏ i ∈ Finset.range j, (iteratedLog i (t + iteratedExp k 1))⁻¹)) t := by
  have hshift : HasDerivAt (fun u : ℝ ↦ u + iteratedExp k 1) 1 t := by
    simpa using (hasDerivAt_id t).add_const (iteratedExp k 1)
  have hd := (hasDerivAt_iteratedLogQuadFactor k
    (iteratedExp_add_gt_iteratedExp_zero k (by linarith))).comp t hshift
  have hfn : iteratedLogPRSKernel k = iteratedLogQuadFactor k ∘ (· + iteratedExp k 1) := rfl
  rw [hfn]
  simpa using hd

/-- Strict positivity of `deriv (Real.iteratedLogPRSKernel k)` on `(-1 / 2, ∞)`. -/
theorem deriv_iteratedLogPRSKernel_pos (k : ℕ) {t : ℝ} (ht : -1 / 2 < t) :
    0 < deriv (iteratedLogPRSKernel k) t := by
  rw [(hasDerivAt_iteratedLogPRSKernel k ht).deriv]
  have hrad := iteratedExp_add_gt_iteratedExp_zero k (by linarith : -1 < t)
  have hpos := deriv_iteratedLogQuadFactor_pos k hrad
  rwa [(hasDerivAt_iteratedLogQuadFactor k hrad).deriv] at hpos

/-- PRS condition (ii): nonnegativity of `deriv (Real.iteratedLogPRSKernel k)` on `[0, ∞)`. -/
theorem deriv_iteratedLogPRSKernel_nonneg (k : ℕ) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    0 ≤ deriv (iteratedLogPRSKernel k) t :=
  (deriv_iteratedLogPRSKernel_pos k (by linarith [Set.mem_Ici.mp ht])).le

/-- Pointwise reciprocal comparison `(r * iteratedLogProduct k r)⁻¹ ≤
(Real.sqrt (iteratedLogQuadFactor k r))⁻¹` for `Real.iteratedExp k 1 ≤ r`. -/
theorem inv_mul_iteratedLogProduct_le_inv_sqrt_iteratedLogQuadFactor (k : ℕ) {r : ℝ}
    (hr : iteratedExp k 1 ≤ r) :
    (r * iteratedLogProduct k r)⁻¹ ≤ (√(iteratedLogQuadFactor k r))⁻¹ := by
  have hr_pos : 0 < r := zero_lt_one.trans_le ((one_le_iteratedExp_one k).trans hr)
  have hprod : 1 ≤ iteratedLogProduct k r := one_le_iteratedLogProduct k hr
  have hsqrt_le : √(iteratedLogProduct k r) ≤ iteratedLogProduct k r := by
    have h1 : 1 ≤ √(iteratedLogProduct k r) := Real.one_le_sqrt.mpr hprod
    calc
      √(iteratedLogProduct k r) = √(iteratedLogProduct k r) * 1 := (mul_one _).symm
      _ ≤ √(iteratedLogProduct k r) * √(iteratedLogProduct k r) := by gcongr
      _ = iteratedLogProduct k r := Real.mul_self_sqrt (by linarith)
  have hsqrt_pos : 0 < √(iteratedLogQuadFactor k r) :=
    Real.sqrt_pos.mpr (zero_lt_one.trans_le (one_le_iteratedLogQuadFactor k hr))
  refine inv_anti₀ hsqrt_pos ?_
  calc
    √(iteratedLogQuadFactor k r) = √(r ^ 2 * iteratedLogProduct k r) := rfl
    _ = √(r ^ 2) * √(iteratedLogProduct k r) := Real.sqrt_mul (sq_nonneg r) _
    _ = r * √(iteratedLogProduct k r) := by rw [Real.sqrt_sq hr_pos.le]
    _ ≤ r * iteratedLogProduct k r := by gcongr

/-- Lower bound for the reciprocal-square-root integral of `Real.iteratedLogPRSKernel k` over
`[0, R]`. -/
theorem integral_inv_sqrt_iteratedLogPRSKernel_ge (k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    iteratedLog (k + 1) (R + iteratedExp k 1) - iteratedLog (k + 1) (iteratedExp k 1) ≤
      ∫ t in (0 : ℝ)..R, (√(iteratedLogPRSKernel k t))⁻¹ := by
  set c : ℝ := iteratedExp k 1
  let f : ℝ → ℝ := fun t ↦ iteratedLog (k + 1) (t + c)
  let f' : ℝ → ℝ := fun t ↦ ((t + c) * iteratedLogProduct k (t + c))⁻¹
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) R, HasDerivAt f (f' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hR] at ht
    have hshift : HasDerivAt (fun u : ℝ ↦ u + c) 1 t := by
      simpa using (hasDerivAt_id t).add_const c
    have hd := (hasDerivAt_iteratedLog_of_iteratedExp_one_le (le_refl k)
      (by linarith [ht.1] : iteratedExp k 1 ≤ t + c)).comp t hshift
    rw [prod_range_inv_iteratedLog_eq] at hd
    simpa only [f, f', Function.comp_def, one_mul, mul_comm] using hd
  have hf'_cont : ContinuousOn f' (Set.Icc 0 R) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ t + c) (Set.Icc 0 R) :=
      (continuous_id.add continuous_const).continuousOn
    have h2 : ContinuousOn (fun t : ℝ ↦ iteratedLogProduct k (t + c)) (Set.Icc 0 R) :=
      (continuousOn_iteratedLogProduct k).comp h1 fun t ht ↦
        iteratedExp_add_gt_iteratedExp_zero k (by linarith [ht.1])
    refine (h1.mul h2).inv₀ fun t ht ↦ ?_
    have htc_pos : 0 < t + c :=
      zero_lt_one.trans_le ((one_le_iteratedExp_one k).trans (by linarith [ht.1]))
    have hprod_pos : 0 < iteratedLogProduct k (t + c) :=
      iteratedLogProduct_pos k (iteratedExp_add_gt_iteratedExp_zero k (by linarith [ht.1]))
    exact mul_ne_zero htc_pos.ne' hprod_pos.ne'
  have hg_cont :
      ContinuousOn (fun t : ℝ ↦ (√(iteratedLogPRSKernel k t))⁻¹) (Set.Icc 0 R) := by
    have hG : ContinuousOn (iteratedLogPRSKernel k) (Set.Icc 0 R) :=
      (contDiffOn_iteratedLogPRSKernel k).continuousOn.mono fun t ht ↦ ht.1
    refine hG.sqrt.inv₀ fun t ht ↦ ?_
    exact (Real.sqrt_pos.mpr (iteratedLogPRSKernel_pos k (by linarith [ht.1]))).ne'
  have hftc : ∫ t in (0 : ℝ)..R, f' t = f R - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Set.uIcc_of_le hR).symm ▸ hf'_cont).intervalIntegrable
  have hmono : ∫ t in (0 : ℝ)..R, f' t ≤
      ∫ t in (0 : ℝ)..R, (√(iteratedLogPRSKernel k t))⁻¹ := by
    refine intervalIntegral.integral_mono_on hR
      ((Set.uIcc_of_le hR).symm ▸ hf'_cont).intervalIntegrable
      ((Set.uIcc_of_le hR).symm ▸ hg_cont).intervalIntegrable fun t ht ↦ ?_
    exact inv_mul_iteratedLogProduct_le_inv_sqrt_iteratedLogQuadFactor k (by linarith [ht.1])
  simpa [f, c] using hftc.symm.trans_le hmono

/-- PRS condition (iii): non-integrability of `(Real.sqrt (Real.iteratedLogPRSKernel k t))⁻¹`
over `[0, ∞)`. -/
theorem tendsto_integral_inv_sqrt_iteratedLogPRSKernel_atTop (k : ℕ) :
    Tendsto
      (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, (√(iteratedLogPRSKernel k t))⁻¹) atTop atTop := by
  have hlim : Tendsto
      (fun R : ℝ ↦
        iteratedLog (k + 1) (R + iteratedExp k 1) - iteratedLog (k + 1) (iteratedExp k 1))
      atTop atTop := by
    refine tendsto_atTop_add_const_right atTop _ ?_
    exact (tendsto_iteratedLog_atTop (k + 1)).comp
      (tendsto_atTop_add_const_right atTop _ tendsto_id)
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact integral_inv_sqrt_iteratedLogPRSKernel_ge k hR

/-- Explicit threshold form of PRS condition (iv): for `16 * (Real.iteratedExp k 1) ^ 2 ≤ t`,
`t * Real.iteratedLogPRSKernel k (√t) / Real.iteratedLogPRSKernel k t ≤ 2`. -/
theorem mul_iteratedLogPRSKernel_sqrt_div_le (k : ℕ) {t : ℝ}
    (ht : 16 * (iteratedExp k 1) ^ 2 ≤ t) :
    t * iteratedLogPRSKernel k √t / iteratedLogPRSKernel k t ≤ 2 := by
  set c : ℝ := iteratedExp k 1
  have hc1 : 1 ≤ c := one_le_iteratedExp_one k
  have ht1 : 1 ≤ t := by nlinarith
  have hsqrt_le : √t ≤ t := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have h4c_le : 4 * c ≤ √t := Real.le_sqrt_of_sq_le (by linarith)
  have hadd_le : √t + c ≤ (5 / 4 : ℝ) * √t := by linarith
  have hsq_le : (√t + c) ^ 2 ≤ (25 / 16 : ℝ) * t := by
    have h1 : (√t + c) ^ 2 ≤ ((5 / 4 : ℝ) * √t) ^ 2 := by
      have h0 : 0 ≤ √t + c := by positivity
      nlinarith
    calc
      (√t + c) ^ 2 ≤ (25 / 16 : ℝ) * (√t) ^ 2 := by linarith
      _ = (25 / 16 : ℝ) * t := by rw [Real.sq_sqrt (by linarith)]
  have hquad_le : t * (√t + c) ^ 2 ≤ 2 * (t + c) ^ 2 := by
    have ht0 : 0 ≤ t := by linarith
    have htc : t ^ 2 ≤ (t + c) ^ 2 := by nlinarith
    nlinarith
  have hprod_le : iteratedLogProduct k (√t + c) ≤ iteratedLogProduct k (t + c) := by
    refine monotoneOn_iteratedLogProduct k ?_ ?_ (by linarith)
    · exact iteratedExp_add_gt_iteratedExp_zero k (by linarith [Real.sqrt_nonneg t])
    · exact iteratedExp_add_gt_iteratedExp_zero k (by linarith)
  have hprod_nonneg : 0 ≤ iteratedLogProduct k (√t + c) :=
    (iteratedLogProduct_pos k
      (iteratedExp_add_gt_iteratedExp_zero k (by linarith [Real.sqrt_nonneg t]))).le
  have hG_pos : 0 < iteratedLogPRSKernel k t := iteratedLogPRSKernel_pos k (by linarith)
  rw [div_le_iff₀ hG_pos]
  calc
    t * iteratedLogPRSKernel k √t
        = (t * (√t + c) ^ 2) * iteratedLogProduct k (√t + c) := by
          simp only [iteratedLogPRSKernel_def, iteratedLogQuadFactor_def, c]; ring
    _ ≤ (2 * (t + c) ^ 2) * iteratedLogProduct k (t + c) :=
          mul_le_mul hquad_le hprod_le hprod_nonneg (by positivity)
    _ = 2 * iteratedLogPRSKernel k t := by
          simp only [iteratedLogPRSKernel_def, iteratedLogQuadFactor_def, c]; ring

/-- PRS condition (iv): eventually as `t → +∞`,
`t * Real.iteratedLogPRSKernel k (√t) / Real.iteratedLogPRSKernel k t ≤ 2`. -/
theorem eventually_mul_iteratedLogPRSKernel_sqrt_div_le (k : ℕ) :
    ∀ᶠ t in atTop, t * iteratedLogPRSKernel k √t / iteratedLogPRSKernel k t ≤ 2 := by
  filter_upwards [eventually_ge_atTop (16 * (iteratedExp k 1) ^ 2)] with t ht
  exact mul_iteratedLogPRSKernel_sqrt_div_le k ht

/-! ### Smooth approximation of positive continuous functions -/

/-- Any strictly positive continuous function `σ` on `[0, ∞)` can be sandwiched between `σ` and
`2 * σ` by a globally `C^∞` strictly positive function on `ℝ`. -/
theorem exists_contDiff_between_of_continuous_pos {σ : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (Set.Ici 0)) (hσ_pos : ∀ t ≥ 0, 0 < σ t) :
    ∃ σ_sm : ℝ → ℝ, ContDiff ℝ ∞ σ_sm ∧
      ∀ t ≥ 0, 0 < σ_sm t ∧ σ t ≤ σ_sm t ∧ σ_sm t ≤ 2 * σ t := by
  let σ' : ℝ → ℝ := fun t ↦ σ (max t 0)
  have hσ'_cont : Continuous σ' := continuousOn_univ.mp <|
    hσ_cont.comp (continuous_id.max continuous_const).continuousOn fun _ _ ↦ le_max_right _ _
  have hσ'_pos : ∀ t : ℝ, 0 < σ' t := fun t ↦ hσ_pos _ (le_max_right t 0)
  obtain ⟨g, hg⟩ :=
    exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ, ℝ) (n := ⊤)
      (t := fun y ↦ Set.Icc (σ' y) (2 * σ' y))
      (fun y ↦ convex_Icc (σ' y) (2 * σ' y))
      fun x ↦ by
        refine ⟨(4 / 3 : ℝ) * σ' x, ?_⟩
        have hx0 : 0 < σ' x := hσ'_pos x
        have hmem : σ' x ∈ Set.Ioo ((2 / 3 : ℝ) * σ' x) ((4 / 3 : ℝ) * σ' x) :=
          ⟨by linarith, by linarith⟩
        filter_upwards [hσ'_cont.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hmem)]
          with y hy
        exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  refine ⟨g, g.contMDiff.contDiff, fun t ht ↦ ?_⟩
  have hσt : σ' t = σ t := by simp [σ', max_eq_left ht]
  have hgt := hg t
  rw [hσt] at hgt
  exact ⟨lt_of_lt_of_le (hσ_pos t ht) hgt.1, hgt.1, hgt.2⟩

/-! ### Positive and negative boundary witnesses -/

/-- Positive cancellation witness: `Real.iteratedLog 2 (Real.exp (Real.exp x)) = x` for every
`x : ℝ`. -/
theorem iteratedLog_two_iteratedExp (x : ℝ) : iteratedLog 2 (exp (exp x)) = x := by
  simp

/-- Positive product witness:
`Real.iteratedLogProduct 2 (Real.exp (Real.exp 1)) = Real.exp 1 > 0`. -/
theorem iteratedLogProduct_pos_witness : 0 < iteratedLogProduct 2 (exp (exp 1)) := by
  have hval : iteratedLogProduct 2 (exp (exp 1)) = exp 1 := by
    rw [iteratedLogProduct_succ, iteratedLogProduct_one]
    simp [iteratedLog_succ, log_exp]
  rw [hval]
  exact exp_pos 1

/-- Boundary vanishing witness: `Real.iteratedLogProduct k 1 = 0` for every `k ≥ 1`. -/
theorem iteratedLogProduct_zero_at_one {k : ℕ} (hk : 1 ≤ k) : iteratedLogProduct k 1 = 0 := by
  rw [iteratedLogProduct_def]
  exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩) (by simp)

/-- Negative product witness showing `Real.iteratedExp 1 0 < r` is insufficient for positivity of
`Real.iteratedLogProduct 2 r`: at `r = Real.exp (1 / 2) > 1`, `Real.iteratedLogProduct 2 r < 0`. -/
theorem iteratedLogProduct_neg_witness : iteratedLogProduct 2 (exp (1 / 2)) < 0 := by
  rw [iteratedLogProduct_succ, iteratedLogProduct_one, iteratedLog_succ, iteratedLog_one, log_exp]
  have hneg : log (1 / 2 : ℝ) < 0 := log_neg (by norm_num) (by norm_num)
  nlinarith

/-- Sharpness witness for strict monotonicity of `Real.iteratedLogProduct k`: when `k = 0`,
`Real.iteratedLogProduct 0` is constant and hence not strictly monotone on `(0, ∞)`. -/
theorem not_strictMonoOn_iteratedLogProduct_zero :
    ¬ StrictMonoOn (iteratedLogProduct 0) (Set.Ioi (iteratedExp 0 0)) := by
  intro h
  have hlt := h (by norm_num : (1 : ℝ) ∈ Set.Ioi (iteratedExp 0 0))
    (by norm_num : (2 : ℝ) ∈ Set.Ioi (iteratedExp 0 0)) (by norm_num)
  simp at hlt

/-- Explicit order-one PRS kernel origin value:
`Real.iteratedLogPRSKernel 1 0 = (Real.exp 1) ^ 2`. -/
theorem iteratedLogPRSKernel_one_zero : iteratedLogPRSKernel 1 0 = (exp 1) ^ 2 := by
  simp [iteratedLogPRSKernel, iteratedLogQuadFactor, iteratedLogProduct_one]

end Real
