module

public import PaperLib.Probability.Coupling.RosenthalDrift
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.MarkovChain.Coupling.Basic

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Kernel.Matrix.Basic

/-!
# Unbiased Markov Chain Monte Carlo Estimators via Lag-1 Couplings

General Jacob–O'Leary–Atchadé (JOA) coupled Markov chain Monte Carlo unbiased estimation theory
on arbitrary measurable spaces under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), covering:
1. **Path-level JOA estimators and lag-1 meeting time**: `joaMeetingTime`, `joaTruncEstimator`,
   `joaEstimator`, and `joaTimeAvgEstimator` into any Banach space `E`, with time-average weights.
2. **Tail-moment $L^l$ integrability and convergence**: polynomial tail theorem under the sharp
   exponent condition $\beta (1/l - 1/p) > 1$ for $p > l \ge 1$ with uniform $L^p$ bounds on
   $f(Y_t)$ and $f(Z_t)$, plus exponential tail corollaries for all $1 \le l < p$.
3. **Unbiasedness via telescoping and $L^1$ convergence**: exact expectation identity
   $\mathbb{E}[H_k] = \int f \, \mathrm{d}\pi$ under marginal equality, faithfulness, and
   converging marginal expectations, plus stationary, total-variation, and time-averaged versions.
4. **Canonical lag-1 coupled Markov chain law**: `joaChainMeasure` on `Ω × (ℕ → Ω × Ω)` with
   identical marginals $(P^t) \circ_m \pi_0$ and almost-sure faithfulness.
5. **Exponential meeting-time tails under Foster–Lyapunov drift and diagonal minorization**:
   single-Lyapunov contraction bound yielding geometric tails $\mathbb{P}(\tau > n) \le K \rho^n$,
   with specialization to `Kernel.smallSetCouplingKernel` and concrete 3-state witnesses into `ℝ`
   and `Fin 2 → ℝ`.
-/

public section
noncomputable section

open MeasureTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Path-Level JOA Estimators and Lag-1 Meeting Time -/

section PathEstimators

variable {Ω Ω' E : Type*}
/-- Lag-1 JOA meeting time $\tau(Y, Z) = \inf\{t \ge 1 : Y_t = Z_{t-1}\} \in
\mathrm{WithTop}\,\mathbb{N}$. -/
def joaMeetingTime (Y Z : ℕ → Ω) : WithTop ℕ :=
  hittingAfter (fun t (_ : Unit) ↦ (Y t, Z (t - 1))) (Set.diagonal Ω) 1 ()
/-- Definitional expansion of `ProbabilityTheory.joaMeetingTime`. -/
theorem joaMeetingTime_def (Y Z : ℕ → Ω) : joaMeetingTime Y Z =
    hittingAfter (fun t (_ : Unit) ↦ (Y t, Z (t - 1))) (Set.diagonal Ω) 1 () := by
  rw [joaMeetingTime]
/-- The lag-1 meeting time is always at least `1`. -/
theorem one_le_joaMeetingTime (Y Z : ℕ → Ω) : (1 : WithTop ℕ) ≤ joaMeetingTime Y Z := by
  rw [joaMeetingTime_def, show (1 : WithTop ℕ) = WithTop.some 1 from rfl]
  exact le_hittingAfter (u := fun t (_ : Unit) ↦ (Y t, Z (t - 1))) (s := Set.diagonal Ω) ()
/-- `joaMeetingTime Y Z ≤ n` iff `Y t = Z (t - 1)` for some `1 ≤ t ≤ n`. -/
@[simp, grind =] theorem joaMeetingTime_le_coe_iff (Y Z : ℕ → Ω) (n : ℕ) :
    joaMeetingTime Y Z ≤ (n : WithTop ℕ) ↔ ∃ t ∈ Set.Icc 1 n, Y t = Z (t - 1) := by
  rw [joaMeetingTime_def, Nat.cast_withTop, hittingAfter_le_iff]; simp only [Set.mem_diagonal_iff]
/-- `joaMeetingTime Y Z < n` iff `Y t = Z (t - 1)` for some `1 ≤ t < n`. -/
@[simp, grind =] theorem joaMeetingTime_lt_coe_iff (Y Z : ℕ → Ω) (n : ℕ) :
    joaMeetingTime Y Z < (n : WithTop ℕ) ↔ ∃ t ∈ Set.Ico 1 n, Y t = Z (t - 1) := by
  rw [joaMeetingTime_def, Nat.cast_withTop, hittingAfter_lt_iff]; simp only [Set.mem_diagonal_iff]
/-- `n < joaMeetingTime Y Z` iff `Y t ≠ Z (t - 1)` for all `1 ≤ t ≤ n`. -/
@[simp, grind =] theorem coe_lt_joaMeetingTime_iff (Y Z : ℕ → Ω) (n : ℕ) :
    (n : WithTop ℕ) < joaMeetingTime Y Z ↔ ∀ t ∈ Set.Icc 1 n, Y t ≠ Z (t - 1) := by
  rw [← not_le, joaMeetingTime_le_coe_iff]; push Not; rfl
/-- `joaMeetingTime Y Z = ⊤` iff `Y t ≠ Z (t - 1)` for all `t ≥ 1`. -/
@[simp, grind =] theorem joaMeetingTime_eq_top_iff (Y Z : ℕ → Ω) :
    joaMeetingTime Y Z = ⊤ ↔ ∀ t : ℕ, 1 ≤ t → Y t ≠ Z (t - 1) := by
  rw [joaMeetingTime_def, hittingAfter_eq_top_iff]; simp only [Set.mem_diagonal_iff]
private lemma one_add_some_eq_coe (k : ℕ) :
    (1 : WithTop ℕ) + WithTop.some k = ((k + 1 : ℕ) : WithTop ℕ) := by
  rw [← Nat.cast_withTop, ← Nat.cast_one, ← Nat.cast_add, add_comm]
/-- Lag-1 meeting time expressed via `hittingAfter` on `W t = (Y (t + 1), Z t)`. -/
theorem joaMeetingTime_eq_one_add_hittingAfter {Y Z : ℕ → Ω} {W : ℕ → Ω × Ω}
    (hW : ∀ t : ℕ, W t = (Y (t + 1), Z t)) : joaMeetingTime Y Z =
      1 + hittingAfter (fun t (_ : Unit) ↦ W t) (Set.diagonal Ω) 0 () := by
  set h := hittingAfter (fun t (_ : Unit) ↦ W t) (Set.diagonal Ω) 0 ()
  have hle : ∀ n : ℕ, joaMeetingTime Y Z ≤ (n : WithTop ℕ) ↔ 1 + h ≤ (n : WithTop ℕ) := fun n ↦ by
    cases n with
    | zero =>
      rw [Nat.cast_zero, ← Nat.cast_zero (R := WithTop ℕ), joaMeetingTime_le_coe_iff]
      exact ⟨fun ⟨t, ht, _⟩ ↦ by simp only [Set.mem_Icc] at ht; omega,
        fun h0 ↦ absurd (le_trans le_self_add h0) (not_le_of_gt (by simp : (0 : WithTop ℕ) < 1))⟩
    | succ m =>
      have hsub : 1 + h ≤ ((m + 1 : ℕ) : WithTop ℕ) ↔ h ≤ (m : WithTop ℕ) := by
        cases h with
        | top => simp
        | coe k =>
          rw [one_add_some_eq_coe]; simp only [Nat.cast_withTop, WithTop.coe_le_coe]; omega
      rw [joaMeetingTime_le_coe_iff, hsub, Nat.cast_withTop, hittingAfter_le_iff]
      refine ⟨fun ⟨t, ⟨ht1, htm⟩, hteq⟩ ↦ ⟨t - 1, ⟨Nat.zero_le _, by omega⟩, ?_⟩,
        fun ⟨s, ⟨_, hsm⟩, hseq⟩ ↦ ⟨s + 1, ⟨by omega, by omega⟩, ?_⟩⟩
      · rw [Set.mem_diagonal_iff, hW, Nat.sub_add_cancel ht1]; exact hteq
      · rw [Set.mem_diagonal_iff, hW] at hseq; simpa [Nat.add_sub_cancel] using hseq
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne h ⊤ with ht | hne
    · simp [ht]
    · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
      have h1m : 1 + h = ((m + 1 : ℕ) : WithTop ℕ) := by rw [← hm, one_add_some_eq_coe]
      exact ((hle (m + 1)).mpr h1m.le).trans_eq h1m.symm
  · rcases eq_or_ne (joaMeetingTime Y Z) ⊤ with ht | hne
    · simp [ht]
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
      have hτn : joaMeetingTime Y Z = (n : WithTop ℕ) := by rw [← hn, Nat.cast_withTop]
      exact ((hle n).mp hτn.le).trans_eq hτn.symm
/-- Measurability of `{ω | (n : WithTop ℕ) < joaMeetingTime (Y · ω) (Z · ω)}`. -/
theorem measurableSet_coe_lt_joaMeetingTime [MeasurableSpace Ω'] [MeasurableSpace Ω]
    [MeasurableEq Ω] {Y Z : ℕ → Ω' → Ω} (hY : ∀ t, Measurable (Y t))
    (hZ : ∀ t, Measurable (Z t)) (n : ℕ) :
    MeasurableSet {ω | (n : WithTop ℕ) < joaMeetingTime (fun t ↦ Y t ω) (fun t ↦ Z t ω)} := by
  rw [show {ω | (n : WithTop ℕ) < joaMeetingTime (fun t ↦ Y t ω) (fun t ↦ Z t ω)} =
      ⋂ t ∈ Finset.Icc 1 n, {ω | Y t ω ≠ Z (t - 1) ω} from by
    ext ω; simp [coe_lt_joaMeetingTime_iff]]
  exact Finset.measurableSet_biInter _ fun t _ ↦ (measurableSet_eq_fun (hY t) (hZ (t - 1))).compl
/-- Measurability of `{ω | joaMeetingTime (Y · ω) (Z · ω) = ⊤}`. -/
theorem measurableSet_joaMeetingTime_eq_top [MeasurableSpace Ω'] [MeasurableSpace Ω]
    [MeasurableEq Ω] {Y Z : ℕ → Ω' → Ω} (hY : ∀ t, Measurable (Y t))
    (hZ : ∀ t, Measurable (Z t)) :
    MeasurableSet {ω | joaMeetingTime (fun t ↦ Y t ω) (fun t ↦ Z t ω) = ⊤} := by
  rw [show {ω | joaMeetingTime (fun t ↦ Y t ω) (fun t ↦ Z t ω) = ⊤} =
      ⋂ n : ℕ, {ω | (n : WithTop ℕ) < joaMeetingTime (fun t ↦ Y t ω) (fun t ↦ Z t ω)} from by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, joaMeetingTime_eq_top_iff,
      coe_lt_joaMeetingTime_iff, Set.mem_Icc]
    exact ⟨fun h n t ht ↦ h t ht.1, fun h t ht ↦ h t t ⟨ht, le_rfl⟩⟩]
  exact MeasurableSet.iInter fun n ↦ measurableSet_coe_lt_joaMeetingTime hY hZ n

section EstimatorDefs
variable [AddCommGroup E]
/-- Finite-horizon truncated JOA estimator
$H_k^{(n)}(Y, Z; f) = f(Y_k) + \sum_{i = k + 1}^{n} \mathbf{1}_{\{i < \tau\}}
(f(Y_i) - f(Z_{i-1}))$. -/
def joaTruncEstimator (f : Ω → E) (k : ℕ) (τ : WithTop ℕ) (Y Z : ℕ → Ω) (n : ℕ) : E := f (Y k) +
    ∑ i ∈ Finset.Ico (k + 1) (n + 1), if (i : WithTop ℕ) < τ then f (Y i) - f (Z (i - 1)) else 0
/-- Definitional expansion of `ProbabilityTheory.joaTruncEstimator`. -/
theorem joaTruncEstimator_def (f : Ω → E) (k : ℕ) (τ : WithTop ℕ) (Y Z : ℕ → Ω) (n : ℕ) :
    joaTruncEstimator f k τ Y Z n = f (Y k) + ∑ i ∈ Finset.Ico (k + 1) (n + 1),
      if (i : WithTop ℕ) < τ then f (Y i) - f (Z (i - 1)) else 0 := by rw [joaTruncEstimator]
/-- For `n ≤ k`, `joaTruncEstimator f k τ Y Z n = f (Y k)`. -/
@[simp, grind =] theorem joaTruncEstimator_of_le (f : Ω → E) {k n : ℕ} (hnk : n ≤ k)
    (τ : WithTop ℕ) (Y Z : ℕ → Ω) : joaTruncEstimator f k τ Y Z n = f (Y k) := by
  rw [joaTruncEstimator_def, Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, add_zero]
/-- Increment formula for `joaTruncEstimator` from horizon `n` to `n + 1` when `k ≤ n`. -/
theorem joaTruncEstimator_succ (f : Ω → E) {k n : ℕ} (hkn : k ≤ n) (τ : WithTop ℕ)
    (Y Z : ℕ → Ω) : joaTruncEstimator f k τ Y Z (n + 1) = joaTruncEstimator f k τ Y Z n +
      if ((n + 1 : ℕ) : WithTop ℕ) < τ then f (Y (n + 1)) - f (Z n) else 0 := by
  rw [joaTruncEstimator_def, joaTruncEstimator_def, Finset.sum_Ico_succ_top (by omega)]
  simp only [Nat.add_sub_cancel]; abel
/-- Difference between truncated JOA estimators at horizons `m ≥ n`. -/
theorem joaTruncEstimator_sub_eq (f : Ω → E) (k : ℕ) (τ : WithTop ℕ) (Y Z : ℕ → Ω)
    {n m : ℕ} (hnm : n ≤ m) : joaTruncEstimator f k τ Y Z m - joaTruncEstimator f k τ Y Z n =
      ∑ i ∈ Finset.Ico (max (k + 1) (n + 1)) (m + 1),
        if (i : WithTop ℕ) < τ then f (Y i) - f (Z (i - 1)) else 0 := by
  rw [joaTruncEstimator_def, joaTruncEstimator_def, add_sub_add_left_eq_sub]
  rcases le_or_gt (n + 1) (k + 1) with hnk | hkn
  · rw [Finset.Ico_eq_empty_of_le hnk, Finset.sum_empty, sub_zero, max_eq_left hnk]
  · rw [← Finset.Ico_union_Ico_eq_Ico hkn.le (Nat.succ_le_succ hnm),
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
      add_sub_cancel_left, max_eq_right hkn.le]
/-- Under faithfulness `Y t = Z (t - 1)` for `t ≥ τ`, `joaTruncEstimator` drops its indicator. -/
theorem joaTruncEstimator_eq_sum_of_faithful (f : Ω → E) (k : ℕ) (τ : WithTop ℕ) (Y Z : ℕ → Ω)
    (n : ℕ) (hfaith : ∀ t : ℕ, τ ≤ (t : WithTop ℕ) → Y t = Z (t - 1)) :
    joaTruncEstimator f k τ Y Z n =
      f (Y k) + ∑ i ∈ Finset.Ico (k + 1) (n + 1), (f (Y i) - f (Z (i - 1))) := by
  rw [joaTruncEstimator_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi <;> [rfl; rw [hfaith i (not_lt.mp hi), sub_self]]
end EstimatorDefs

section InfiniteEstimator
variable [AddCommGroup E] [TopologicalSpace E]
/-- The Jacob–O'Leary–Atchadé (JOA) unbiased MCMC estimator
$H_k(Y, Z; f) = f(Y_k) + \sum_{i = k + 1}^{\infty} \mathbf{1}_{\{i < \tau\}}
(f(Y_i) - f(Z_{i-1}))$. -/
def joaEstimator (f : Ω → E) (k : ℕ) (τ : WithTop ℕ) (Y Z : ℕ → Ω) : E :=
  f (Y k) + ∑' i : ℕ, if k + 1 ≤ i ∧ (i : WithTop ℕ) < τ then f (Y i) - f (Z (i - 1)) else 0
/-- Definitional expansion of `ProbabilityTheory.joaEstimator`. -/
theorem joaEstimator_def (f : Ω → E) (k : ℕ) (τ : WithTop ℕ) (Y Z : ℕ → Ω) :
    joaEstimator f k τ Y Z = f (Y k) + ∑' i : ℕ,
      if k + 1 ≤ i ∧ (i : WithTop ℕ) < τ then f (Y i) - f (Z (i - 1)) else 0 := by
  rw [joaEstimator]
/-- When `τ ≤ n + 1`, the truncated estimator agrees identically with `joaEstimator`. -/
theorem joaTruncEstimator_eq_joaEstimator_of_le (f : Ω → E)
    (k : ℕ) {τ : WithTop ℕ} (Y Z : ℕ → Ω) {n : ℕ} (hτ : τ ≤ ((n + 1 : ℕ) : WithTop ℕ)) :
    joaTruncEstimator f k τ Y Z n = joaEstimator f k τ Y Z := by
  rw [joaTruncEstimator_def, joaEstimator_def]; congr 1
  rw [tsum_eq_sum (s := Finset.Ico (k + 1) (n + 1)) fun i hi ↦ ?_]
  · exact (Finset.sum_congr rfl fun i hi ↦ by simp only [(Finset.mem_Ico.mp hi).1, true_and]).symm
  · rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hi; rw [ite_eq_right_iff]
    rintro ⟨h1, h2⟩; rcases hi with hlt | hle
    · exact absurd h1 hlt.not_ge
    · exact absurd (h2.trans_le (hτ.trans (by
        simpa only [Nat.cast_withTop, WithTop.coe_le_coe] using hle))) (lt_irrefl _)
/-- When `τ < ⊤`, `joaEstimator` equals the finite sum over `Finset.Ico (k + 1) (τ.untopD 0)`. -/
theorem joaEstimator_eq_sum_of_lt_top (f : Ω → E) (k : ℕ)
    {τ : WithTop ℕ} (hτ : τ < ⊤) (Y Z : ℕ → Ω) : joaEstimator f k τ Y Z =
      f (Y k) + ∑ i ∈ Finset.Ico (k + 1) (τ.untopD 0), (f (Y i) - f (Z (i - 1))) := by
  obtain ⟨t, rfl⟩ := WithTop.ne_top_iff_exists.mp (WithTop.lt_top_iff_ne_top.mp hτ)
  rw [← joaTruncEstimator_eq_joaEstimator_of_le f k Y Z (n := t)
      (by rw [Nat.cast_withTop, WithTop.coe_le_coe]; omega),
    joaTruncEstimator_def, WithTop.untopD_coe]
  congr 1; cases t with
  | zero => simp
  | succ m =>
    rw [← Finset.sum_subset (Finset.Ico_subset_Ico_right (Nat.le_succ _))]
    · refine Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd (by
        simpa only [Nat.cast_withTop, WithTop.coe_lt_coe] using (Finset.mem_Ico.mp hi).2) h
    · intro i hi hni; rw [Finset.mem_Ico] at hi hni
      have : i = m + 1 := by omega
      subst this; rw [ite_eq_right_iff]; intro hlt; rw [← Nat.cast_withTop] at hlt
      exact absurd hlt (lt_irrefl _)
/-- If `τ ≤ k + 1`, the correction series vanishes and `joaEstimator f k τ Y Z = f (Y k)`. -/
theorem joaEstimator_eq_of_le (f : Ω → E) {k : ℕ}
    {τ : WithTop ℕ} (hτ : τ ≤ ((k + 1 : ℕ) : WithTop ℕ)) (Y Z : ℕ → Ω) :
    joaEstimator f k τ Y Z = f (Y k) := by
  rw [← joaTruncEstimator_eq_joaEstimator_of_le f k Y Z hτ, joaTruncEstimator_of_le f le_rfl]
/-- On the event `τ < ⊤`, the truncated JOA estimators converge pointwise to `joaEstimator`. -/
theorem tendsto_joaTruncEstimator_of_lt_top (f : Ω → E) (k : ℕ)
    {τ : WithTop ℕ} (hτ : τ < ⊤) (Y Z : ℕ → Ω) :
    Tendsto (joaTruncEstimator f k τ Y Z) atTop (𝓝 (joaEstimator f k τ Y Z)) := by
  obtain ⟨t, rfl⟩ := WithTop.ne_top_iff_exists.mp (WithTop.lt_top_iff_ne_top.mp hτ)
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop t).mono fun n hn ↦ ?_)
  exact (joaTruncEstimator_eq_joaEstimator_of_le f k Y Z (by
    rw [Nat.cast_withTop, WithTop.coe_le_coe]; omega)).symm
end InfiniteEstimator

section TimeAvg
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The time-averaged JOA estimator $H_{k:m} = \frac{1}{m - k + 1} \sum_{j = k}^m H_j$. -/
def joaTimeAvgEstimator (f : Ω → E) (k m : ℕ) (τ : WithTop ℕ) (Y Z : ℕ → Ω) : E :=
  ((m - k + 1 : ℕ) : ℝ)⁻¹ • ∑ j ∈ Finset.Icc k m, joaEstimator f j τ Y Z
/-- Definitional expansion of `ProbabilityTheory.joaTimeAvgEstimator`. -/
theorem joaTimeAvgEstimator_def (f : Ω → E) (k m : ℕ) (τ : WithTop ℕ) (Y Z : ℕ → Ω) :
    joaTimeAvgEstimator f k m τ Y Z = ((m - k + 1 : ℕ) : ℝ)⁻¹ •
      ∑ j ∈ Finset.Icc k m, joaEstimator f j τ Y Z := by rw [joaTimeAvgEstimator]
/-- When `m = k`, `joaTimeAvgEstimator` reduces to `joaEstimator`. -/
@[simp, grind =] theorem joaTimeAvgEstimator_self (f : Ω → E) (k : ℕ) (τ : WithTop ℕ)
    (Y Z : ℕ → Ω) : joaTimeAvgEstimator f k k τ Y Z = joaEstimator f k τ Y Z := by
  simp [joaTimeAvgEstimator_def]
/-- Explicit JOA time-averaged weight formula when `k ≤ m` and `τ < ⊤`. -/
theorem joaTimeAvgEstimator_eq_of_lt_top (f : Ω → E) {k m : ℕ} (hkm : k ≤ m)
    {τ : WithTop ℕ} (hτ : τ < ⊤) (Y Z : ℕ → Ω) : joaTimeAvgEstimator f k m τ Y Z =
      ((m - k + 1 : ℕ) : ℝ)⁻¹ • ∑ j ∈ Finset.Icc k m, f (Y j) +
        ∑ i ∈ Finset.Ico (k + 1) (τ.untopD 0),
          min (1 : ℝ) (((i - k : ℕ) : ℝ) / ((m - k + 1 : ℕ) : ℝ)) •
            (f (Y i) - f (Z (i - 1))) := by
  classical
  let t := τ.untopD 0
  have hsum : ∑ j ∈ Finset.Icc k m, joaEstimator f j τ Y Z = (∑ j ∈ Finset.Icc k m, f (Y j)) +
      ∑ j ∈ Finset.Icc k m, ∑ i ∈ Finset.Ico (j + 1) t, (f (Y i) - f (Z (i - 1))) := by
    simp_rw [joaEstimator_eq_sum_of_lt_top f _ hτ Y Z, Finset.sum_add_distrib]; rfl
  have hswap : (∑ j ∈ Finset.Icc k m, ∑ i ∈ Finset.Ico (j + 1) t, (f (Y i) - f (Z (i - 1)))) =
      ∑ i ∈ Finset.Ico (k + 1) t,
        ((Finset.Icc k (min m (i - 1))).card : ℝ) • (f (Y i) - f (Z (i - 1))) := by
    have hinner : ∀ j ∈ Finset.Icc k m, (∑ i ∈ Finset.Ico (j + 1) t, (f (Y i) - f (Z (i - 1)))) =
        ∑ i ∈ Finset.Ico (k + 1) t, if j + 1 ≤ i then f (Y i) - f (Z (i - 1)) else 0 :=
      fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext i; simp only [Finset.mem_Ico, Finset.mem_filter]; omega)
          fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi; rw [← Finset.sum_filter,
      show (Finset.Icc k m).filter (fun j ↦ j + 1 ≤ i) = Finset.Icc k (min m (i - 1)) from by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega,
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [joaTimeAvgEstimator_def, hsum, smul_add, hswap]; congr 1; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Ico] at hi; rw [smul_smul, Nat.card_Icc]; congr 1
  have hden : (0 : ℝ) < ((m - k + 1 : ℕ) : ℝ) := by positivity
  rcases le_or_gt i m with him | hmi
  · rw [show min m (i - 1) + 1 - k = i - k by omega, min_eq_right ((div_le_one hden).mpr
      (by exact_mod_cast (by omega : i - k ≤ m - k + 1)))]; ring
  · rw [show min m (i - 1) + 1 - k = m - k + 1 by omega, min_eq_left ((one_le_div hden).mpr
      (by exact_mod_cast (by omega : m - k + 1 ≤ i - k)))]; field_simp
end TimeAvg
end PathEstimators

/-! ### 2. Tail-Moment $L^l$ Integrability and Convergence -/

section TailMoment
variable {Ω Ω' E : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma holderTriple_of_sub {l p : ℝ} (hl : 0 < l) (hlp : l < p) :
    ENNReal.HolderTriple (ENNReal.ofReal (p * l / (p - l))) (ENNReal.ofReal p)
      (ENNReal.ofReal l) := by
  have hp0 : 0 < p := hl.trans hlp
  have hq0 : 0 < p * l / (p - l) := div_pos (mul_pos hp0 hl) (sub_pos.mpr hlp)
  have hsub : p - l ≠ 0 := (sub_pos.mpr hlp).ne'
  refine ⟨?_⟩; rw [← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos hp0,
    ← ENNReal.ofReal_inv_of_pos hl, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; field_simp; ring
omit [IsProbabilityMeasure P] [NormedSpace ℝ E] in
private lemma eLpNorm_of_integral_rpow_le {g : Ω' → E} {p D : ℝ} (hp : 0 < p)
    (hg : MemLp g (ENNReal.ofReal p) P) (hbd : ∫ ω, ‖g ω‖ ^ p ∂P ≤ D) :
    eLpNorm g (ENNReal.ofReal p) P ≤ ENNReal.ofReal (D ^ (1 / p)) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  have hint := hg.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hint
  have hnonneg : 0 ≤ ∫ ω, ‖g ω‖ ^ p ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  rw [show (∫⁻ ω, ‖g ω‖ₑ ^ p ∂P) = ENNReal.ofReal (∫ ω, ‖g ω‖ ^ p ∂P) from by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    exact lintegral_congr fun ω ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le],
    ENNReal.ofReal_rpow_of_nonneg hnonneg (by positivity)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hnonneg hbd (by positivity))
private lemma eLpNorm_indicator_sub_le {f : Ω → E} {Y Z : ℕ → Ω' → Ω} {τ : Ω' → WithTop ℕ}
    {l p D c : ℝ} (hl : 1 ≤ l) (hlp : l < p) (hc : 0 ≤ c) (hD : 0 ≤ D) {i : ℕ}
    (hτi : MeasurableSet {ω | (i : WithTop ℕ) < τ ω})
    (hPτ : P.real {ω | (i : WithTop ℕ) < τ ω} ≤ c)
    (hYi : MemLp (fun ω ↦ f (Y i ω)) (ENNReal.ofReal p) P)
    (hZi : MemLp (fun ω ↦ f (Z (i - 1) ω)) (ENNReal.ofReal p) P)
    (hYbd : ∫ ω, ‖f (Y i ω)‖ ^ p ∂P ≤ D) (hZbd : ∫ ω, ‖f (Z (i - 1) ω)‖ ^ p ∂P ≤ D) :
    eLpNorm (fun ω ↦ if (i : WithTop ℕ) < τ ω then f (Y i ω) - f (Z (i - 1) ω) else 0)
      (ENNReal.ofReal l) P ≤ ENNReal.ofReal (2 * D ^ (1 / p) * c ^ (1 / (p * l / (p - l)))) := by
  have hl0 : 0 < l := zero_lt_one.trans_le hl; have hp0 : 0 < p := hl0.trans hlp
  let q := p * l / (p - l); have hq0 : 0 < q := div_pos (mul_pos hp0 hl0) (sub_pos.mpr hlp)
  let A : Set Ω' := {ω | (i : WithTop ℕ) < τ ω}
  rw [show (fun ω ↦ if (i : WithTop ℕ) < τ ω then f (Y i ω) - f (Z (i - 1) ω) else 0) =
      (A.indicator (fun _ ↦ (1 : ℝ))) • (fun ω ↦ f (Y i ω) - f (Z (i - 1) ω)) from by
    ext ω; by_cases hω : (i : WithTop ℕ) < τ ω <;> simp [A, hω]]
  have htriple := holderTriple_of_sub hl0 hlp
  have hholder := eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal q) (q := ENNReal.ofReal p)
    (r := ENNReal.ofReal l) (measurable_const.indicator hτi).aestronglyMeasurable
    (hYi.sub hZi).aestronglyMeasurable (φ := A.indicator (fun _ ↦ (1 : ℝ)))
    (f := fun ω ↦ f (Y i ω) - f (Z (i - 1) ω))
  have h1norm : eLpNorm (A.indicator (fun _ ↦ (1 : ℝ))) (ENNReal.ofReal q) P = P A ^ (1 / q) := by
    rw [eLpNorm_indicator_const hτi.nullMeasurableSet (by simp [hq0]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq0.le, eNorm_one, one_mul]
  have hP_le : P A ^ (1 / q) ≤ ENNReal.ofReal (c ^ (1 / q)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hc (by positivity),
      ← ENNReal.ofReal_toReal (measure_ne_top P A)]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hPτ) (by positivity)
  have hgnorm : eLpNorm (fun ω ↦ f (Y i ω) - f (Z (i - 1) ω)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (2 * D ^ (1 / p)) := by
    have hp1 : 1 ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hl.trans hlp.le)
    exact (eLpNorm_sub_le hp1).trans ((add_le_add (eLpNorm_of_integral_rpow_le hp0 hYi hYbd)
      (eLpNorm_of_integral_rpow_le hp0 hZi hZbd)).trans_eq (by
        rw [← ENNReal.ofReal_add (Real.rpow_nonneg hD _) (Real.rpow_nonneg hD _), two_mul]))
  refine hholder.trans ((h1norm ▸ mul_le_mul' hP_le hgnorm).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc _), mul_comm (c ^ (1 / q))]
/-- Almost-sure finiteness of `τ` under a polynomial tail bound with `β > 0`. -/
theorem ae_lt_top_of_polyTail {τ : Ω' → WithTop ℕ} {K β : ℝ} (hβ : 0 < β)
    (hτ : ∀ n : ℕ, 1 ≤ n → P.real {ω | (n : WithTop ℕ) < τ ω} ≤ K * (n : ℝ) ^ (-β)) :
    ∀ᵐ ω ∂P, τ ω < ⊤ := by
  have hnull : P {ω | τ ω = ⊤} = 0 := by
    refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := K)).mul
        ((tendsto_rpow_neg_atTop hβ).comp tendsto_natCast_atTop_atTop))) ?_) bot_le
    filter_upwards [eventually_ge_atTop 1] with n hn
    calc P {ω | τ ω = ⊤} ≤ P {ω | (n : WithTop ℕ) < τ ω} := measure_mono fun ω hω ↦ by
          rw [Set.mem_ofPred_eq] at hω ⊢; rw [hω, Nat.cast_withTop]; exact WithTop.coe_lt_top n
      _ = ENNReal.ofReal (P.real {ω | (n : WithTop ℕ) < τ ω}) :=
          (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
      _ ≤ ENNReal.ofReal (K * (n : ℝ) ^ (-β)) := ENNReal.ofReal_le_ofReal (hτ n hn)
  filter_upwards [compl_mem_ae_iff.mpr hnull] with ω hω; exact lt_top_iff_ne_top.mpr hω
omit [IsProbabilityMeasure P] [NormedSpace ℝ E] in
/-- Measurability of the truncated JOA estimator under $L^p$ assumptions on the increments. -/
theorem aestronglyMeasurable_joaTruncEstimator {f : Ω → E} (k : ℕ) {τ : Ω' → WithTop ℕ}
    {Y Z : ℕ → Ω' → Ω} (hτ_meas : ∀ i : ℕ, 1 ≤ i → MeasurableSet {ω | (i : WithTop ℕ) < τ ω})
    {p : ℝ≥0∞} (hY : ∀ t, MemLp (fun ω ↦ f (Y t ω)) p P)
    (hZ : ∀ t, MemLp (fun ω ↦ f (Z t ω)) p P) (n : ℕ) : AEStronglyMeasurable
      (fun ω ↦ joaTruncEstimator f k (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω) n) P := by
  simp only [joaTruncEstimator_def]
  refine (hY k).aestronglyMeasurable.add (Finset.aestronglyMeasurable_fun_sum _ fun i hi ↦ ?_)
  rw [show (fun ω ↦ if (i : WithTop ℕ) < τ ω then f (Y i ω) - f (Z (i - 1) ω) else 0) =
      {ω | (i : WithTop ℕ) < τ ω}.indicator (fun ω ↦ f (Y i ω) - f (Z (i - 1) ω)) from by
    ext ω; by_cases hω : (i : WithTop ℕ) < τ ω <;> simp [hω]]
  exact ((hY i).sub (hZ (i - 1))).aestronglyMeasurable.indicator
    (hτ_meas i (by rw [Finset.mem_Ico] at hi; omega))
omit [NormedSpace ℝ E] in
/-- `MemLp` of the truncated JOA estimator in $L^l(P)$ for any $l \le p$. -/
theorem memLp_joaTruncEstimator {f : Ω → E} (k : ℕ) {τ : Ω' → WithTop ℕ}
    {Y Z : ℕ → Ω' → Ω} (hτ_meas : ∀ i : ℕ, 1 ≤ i → MeasurableSet {ω | (i : WithTop ℕ) < τ ω})
    {l p : ℝ≥0∞} (hlp : l ≤ p) (hY : ∀ t, MemLp (fun ω ↦ f (Y t ω)) p P)
    (hZ : ∀ t, MemLp (fun ω ↦ f (Z t ω)) p P) (n : ℕ) :
    MemLp (fun ω ↦ joaTruncEstimator f k (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω) n) l P := by
  simp only [joaTruncEstimator_def]
  refine ((hY k).mono_exponent hlp).add (memLp_finsetSum _ fun i hi ↦ ?_)
  rw [show (fun ω ↦ if (i : WithTop ℕ) < τ ω then f (Y i ω) - f (Z (i - 1) ω) else 0) =
      {ω | (i : WithTop ℕ) < τ ω}.indicator (fun ω ↦ f (Y i ω) - f (Z (i - 1) ω)) from by
    ext ω; by_cases hω : (i : WithTop ℕ) < τ ω <;> simp [hω]]
  exact (((hY i).sub (hZ (i - 1))).mono_exponent hlp).indicator
    (hτ_meas i (by rw [Finset.mem_Ico] at hi; omega)).nullMeasurableSet
section TailTheorems

variable {f : Ω → E} {τ : Ω' → WithTop ℕ} {Y Z : ℕ → Ω' → Ω} {l p β K γ D : ℝ}
  (hτ_meas : ∀ i : ℕ, 1 ≤ i → MeasurableSet {ω | (i : WithTop ℕ) < τ ω})
  (hY : ∀ t, MemLp (fun ω ↦ f (Y t ω)) (ENNReal.ofReal p) P)
  (hZ : ∀ t, MemLp (fun ω ↦ f (Z t ω)) (ENNReal.ofReal p) P)
  (hYbd : ∀ t, ∫ ω, ‖f (Y t ω)‖ ^ p ∂P ≤ D) (hZbd : ∀ t, ∫ ω, ‖f (Z t ω)‖ ^ p ∂P ≤ D)

include hτ_meas hY hZ hYbd hZbd

/-- **Tail-moment $L^l$ convergence (`lem:joa-tail-moment`)**:
if $\mathbb{P}(\tau > n) \le K n^{-\beta}$ ($n \ge 1$) with $p > l \ge 1$ and the sharp condition
$\beta (1/l - 1/p) > 1$, and $f(Y_t), f(Z_t)$ satisfy uniform $L^p$ bounds
$\mathbb{E}[\|f(Y_t)\|^p] \le D$ and $\mathbb{E}[\|f(Z_t)\|^p] \le D$, then the truncated
estimators $H_k^{(n)}$ converge to $H_k$ in $L^l(P)$ and $H_k \in L^l(P)$. -/
theorem tendsto_eLpNorm_joaTruncEstimator_of_polyTail (k : ℕ) (hl : 1 ≤ l) (hlp : l < p)
    (hβ : 1 < β * (1 / l - 1 / p))
    (hτ : ∀ n : ℕ, 1 ≤ n → P.real {ω | (n : WithTop ℕ) < τ ω} ≤ K * (n : ℝ) ^ (-β)) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦
        joaTruncEstimator f k (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω) n -
          joaEstimator f k (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω)) (ENNReal.ofReal l) P)
      atTop (𝓝 0) ∧ MemLp (fun ω ↦ joaEstimator f k (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω))
      (ENNReal.ofReal l) P := by
  let F : ℕ → Ω' → E := fun n ω ↦ joaTruncEstimator f k (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω) n
  let H : Ω' → E := fun ω ↦ joaEstimator f k (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω)
  have hl0 : 0 < l := zero_lt_one.trans_le hl; have hp0 : 0 < p := hl0.trans hlp
  have hsub_pos : 0 < 1 / l - 1 / p := sub_pos.mpr (one_div_lt_one_div_of_lt hl0 hlp)
  have hβ_pos : 0 < β := by
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonpos_of_nonneg hle hsub_pos.le]
  have hD : 0 ≤ D := (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p).trans (hYbd 0)
  have hK : 0 ≤ K := by
    simpa using (measureReal_nonneg : 0 ≤ P.real {ω | ((1 : ℕ) : WithTop ℕ) < τ ω}).trans
      (hτ 1 le_rfl)
  have h_ae_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n ↦ F n ω) atTop (𝓝 (H ω)) :=
    (ae_lt_top_of_polyTail hβ_pos hτ).mono fun _ hω ↦
      tendsto_joaTruncEstimator_of_lt_top f k hω _ _
  have hH_meas : AEStronglyMeasurable H P := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ aestronglyMeasurable_joaTruncEstimator k hτ_meas hY hZ n) h_ae_tendsto
  let q : ℝ := p * l / (p - l); have hsub_ne : p - l ≠ 0 := (sub_pos.mpr hlp).ne'
  have hq_inv : 1 / q = 1 / l - 1 / p := by dsimp [q]; field_simp
  let C : ℝ := 2 * D ^ (1 / p) * K ^ (1 / q); let a : ℕ → ℝ := fun i ↦ C * (i : ℝ) ^ (-β / q)
  have ha_nonneg : ∀ i, 0 ≤ a i := fun i ↦ by dsimp [a, C]; positivity
  have ha_summable : Summable a := by
    have hpow_gt : 1 < β / q := by rw [div_eq_mul_inv, ← one_div, hq_inv]; exact hβ
    exact Summable.mul_left C ((Real.summable_nat_rpow_inv.mpr hpow_gt).congr fun i ↦ by
      rw [show (-β / q) = -(β / q) from by ring, Real.rpow_neg (Nat.cast_nonneg i),
        inv_eq_one_div, one_div])
  have hl1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal l := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hl
  have h_term_le : ∀ i : ℕ, 1 ≤ i →
      eLpNorm (fun ω ↦ if (i : WithTop ℕ) < τ ω then f (Y i ω) - f (Z (i - 1) ω) else 0)
        (ENNReal.ofReal l) P ≤ ENNReal.ofReal (a i) := fun i hi ↦
    (eLpNorm_indicator_sub_le hl hlp (by positivity) hD (hτ_meas i hi) (hτ i hi)
      (hY i) (hZ (i - 1)) (hYbd i) (hZbd (i - 1))).trans_eq (by
        congr 1; rw [show p * l / (p - l) = q from rfl,
          Real.mul_rpow hK (Real.rpow_nonneg (Nat.cast_nonneg i) _),
          ← Real.rpow_mul (Nat.cast_nonneg i)]; dsimp [a, C]; ring_nf)
  have h_diff_le : ∀ n m : ℕ, n ≤ m → eLpNorm (fun ω ↦ F m ω - F n ω) (ENNReal.ofReal l) P ≤
      ENNReal.ofReal (∑' j : ℕ, a (j + (n + 1))) := fun n m hnm ↦ by
    rw [show (fun ω ↦ F m ω - F n ω) = ∑ i ∈ Finset.Ico (max (k + 1) (n + 1)) (m + 1),
        (fun ω ↦ if (i : WithTop ℕ) < τ ω then f (Y i ω) - f (Z (i - 1) ω) else 0) from by
      ext ω; simpa using joaTruncEstimator_sub_eq f k (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω) hnm]
    refine (eLpNorm_sum_le hl1).trans ((Finset.sum_le_sum fun i hi ↦
      h_term_le i (by rw [Finset.mem_Ico] at hi; omega)).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ ha_nonneg i)]
    refine ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico_left (le_max_right _ _)) fun i _ _ ↦ ha_nonneg i).trans ?_)
    rw [Finset.sum_Ico_eq_sum_range]; simp_rw [add_comm (n + 1)]
    exact (ha_summable.comp_injective (fun _ _ h ↦ by omega)).sum_le_tsum _ fun _ _ ↦ ha_nonneg _
  have h_lim_diff : ∀ n : ℕ, eLpNorm (fun ω ↦ F n ω - H ω) (ENNReal.ofReal l) P ≤
      ENNReal.ofReal (∑' j : ℕ, a (j + (n + 1))) := fun n ↦ by
    rw [show (fun ω ↦ F n ω - H ω) = -(fun ω ↦ H ω - F n ω) from by ext ω; simp [neg_sub],
      eLpNorm_neg]
    exact Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun m ω ↦ F m ω - F n ω)
      (eventually_ge_atTop n |>.mono fun m hm ↦ h_diff_le n m hm)
      (fun m ↦ (aestronglyMeasurable_joaTruncEstimator k hτ_meas hY hZ m).sub
        (aestronglyMeasurable_joaTruncEstimator k hτ_meas hY hZ n))
      (hH_meas.sub (aestronglyMeasurable_joaTruncEstimator k hτ_meas hY hZ n))
      (h_ae_tendsto.mono fun _ hω ↦ hω.sub tendsto_const_nhds)
  have htail_zero : Tendsto (fun n : ℕ ↦ ∑' j : ℕ, a (j + (n + 1))) atTop (𝓝 0) := by
    simp_rw [fun n ↦ eq_sub_of_add_eq' (ha_summable.sum_add_tsum_nat_add (n + 1))]
    simpa [sub_self] using (tendsto_const_nhds (x := ∑' i : ℕ, a i)).sub
      (ha_summable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal htail_zero) (fun _ ↦ bot_le) h_lim_diff, ?_⟩
  change MemLp H (ENNReal.ofReal l) P
  rw [show H = F 0 - (fun ω ↦ F 0 ω - H ω) from by ext ω; exact (sub_sub_cancel _ _).symm]
  exact (memLp_joaTruncEstimator k hτ_meas (ENNReal.ofReal_le_ofReal hlp.le) hY hZ 0).sub
    ((h_lim_diff 0).trans_lt ENNReal.ofReal_lt_top)

/-- Polynomial-tail $L^l$ integrability (`MemLp`) under `1 < β * (1 / l - 1 / p)`. -/
theorem memLp_joaEstimator_of_polyTail (k : ℕ) (hl : 1 ≤ l) (hlp : l < p)
    (hβ : 1 < β * (1 / l - 1 / p))
    (hτ : ∀ n : ℕ, 1 ≤ n → P.real {ω | (n : WithTop ℕ) < τ ω} ≤ K * (n : ℝ) ^ (-β)) :
    MemLp (fun ω ↦ joaEstimator f k (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω)) (ENNReal.ofReal l) P :=
  (tendsto_eLpNorm_joaTruncEstimator_of_polyTail hτ_meas hY hZ hYbd hZbd k hl hlp hβ hτ).2

/-- Polynomial-tail $L^l$ integrability (`MemLp`) under the $(n + 1)^{-\beta}$ tail bound. -/
theorem memLp_joaEstimator_of_polyTail_succ (k : ℕ) (hl : 1 ≤ l) (hlp : l < p)
    (hβ : 1 < β * (1 / l - 1 / p))
    (hτ : ∀ n : ℕ, P.real {ω | (n : WithTop ℕ) < τ ω} ≤ K * ((n : ℝ) + 1) ^ (-β)) :
    MemLp (fun ω ↦ joaEstimator f k (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω))
      (ENNReal.ofReal l) P := by
  have hsub_pos : 0 < 1 / l - 1 / p := sub_pos.mpr (one_div_lt_one_div_of_lt (by linarith) hlp)
  have hβ_pos : 0 < β := by
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonpos_of_nonneg hle hsub_pos.le]
  have hK : 0 ≤ K := by
    simpa using (measureReal_nonneg : 0 ≤ P.real {ω | ((0 : ℕ) : WithTop ℕ) < τ ω}).trans (hτ 0)
  refine memLp_joaEstimator_of_polyTail hτ_meas hY hZ hYbd hZbd k (K := K) hl hlp hβ
    (fun n hn ↦ (hτ n).trans (mul_le_mul_of_nonneg_left ?_ hK))
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (Nat.cast_nonneg n)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by exact_mod_cast hn) β)
    (Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith) hβ_pos.le)

omit hτ_meas hY hZ hYbd hZbd in
private lemma exists_poly_bound_of_pow {γ β : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ : 0 < β) :
    ∃ C ≥ 0, ∀ n : ℕ, 1 ≤ n → γ ^ n ≤ C * (n : ℝ) ^ (-β) := by
  rcases eq_or_lt_of_le hγ0 with rfl | _
  · exact ⟨1, (zero_le_one : (0 : ℝ) ≤ 1), fun n hn ↦ by rw [zero_pow (by omega)]; positivity⟩
  have h10 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hfrac : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
    refine h10.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hpow : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / (n : ℝ)) ^ β) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 β (Or.inl one_ne_zero)).tendsto.comp hfrac
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_const_nhds (x := γ)).mul hpow |>.eventually (Iic_mem_nhds (by simpa using hγ1)))
  let N₀ := max N 1
  have hstep : ∀ n : ℕ, N₀ ≤ n →
      γ ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ β ≤ γ ^ n * (n : ℝ) ^ β := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    calc γ ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ β
        = (γ ^ n * (n : ℝ) ^ β) * (γ * (((n : ℝ) + 1) / (n : ℝ)) ^ β) := by
          rw [pow_succ, Real.div_rpow (by positivity) hn_pos.le]; push_cast; field_simp
      _ ≤ (γ ^ n * (n : ℝ) ^ β) * 1 :=
          mul_le_mul_of_nonneg_left (hN n ((le_max_left N 1).trans hn)) (by positivity)
      _ = γ ^ n * (n : ℝ) ^ β := mul_one _
  have hbound : ∀ n : ℕ, 1 ≤ n → γ ^ n * (n : ℝ) ^ β ≤ (N₀ : ℝ) ^ β := fun n hn ↦ by
    rcases le_or_gt n N₀ with hnle | hngt
    · exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hγ0 hγ1.le)
        (Real.rpow_nonneg (Nat.cast_nonneg n) β)).trans (by
          simpa using Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnle) hβ.le)
    · have hrec : ∀ d : ℕ, γ ^ (N₀ + d) * ((N₀ + d : ℕ) : ℝ) ^ β ≤ γ ^ N₀ * (N₀ : ℝ) ^ β := by
        intro d; induction d with
        | zero => simp
        | succ d ih => rw [← add_assoc]; exact (hstep (N₀ + d) (by omega)).trans ih
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hngt
      simpa [add_assoc] using (hrec (d + 1)).trans (by
        simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hγ0 hγ1.le)
          (Real.rpow_nonneg (Nat.cast_nonneg N₀) β))
  refine ⟨(N₀ : ℝ) ^ β, Real.rpow_nonneg (Nat.cast_nonneg N₀) β, fun n hn ↦ ?_⟩
  rw [Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hn) β)]
  exact hbound n hn

/-- **Exponential-tail $L^l$ convergence and integrability**: if
$\mathbb{P}(\tau > n) \le K \gamma^n$ with $\gamma \in [0, 1)$, $p > l \ge 1$, and uniform $L^p$
bounds on $f(Y_t)$ and $f(Z_t)$, then $H_k^{(n)} \to H_k$ in $L^l(P)$ and $H_k \in L^l(P)$. -/
theorem tendsto_eLpNorm_joaTruncEstimator_of_expTail (k : ℕ) (hl : 1 ≤ l) (hlp : l < p)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hτ : ∀ n : ℕ, P.real {ω | (n : WithTop ℕ) < τ ω} ≤ K * γ ^ n) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦
        joaTruncEstimator f k (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω) n -
          joaEstimator f k (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω)) (ENNReal.ofReal l) P)
      atTop (𝓝 0) ∧ MemLp (fun ω ↦ joaEstimator f k (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω))
      (ENNReal.ofReal l) P := by
  have hsub_pos : 0 < 1 / l - 1 / p := sub_pos.mpr (one_div_lt_one_div_of_lt (by linarith) hlp)
  have hK : 0 ≤ K := by
    simpa using (measureReal_nonneg : 0 ≤ P.real {ω | ((0 : ℕ) : WithTop ℕ) < τ ω}).trans (hτ 0)
  obtain ⟨C, _, hC⟩ := exists_poly_bound_of_pow hγ0 hγ1 (div_pos two_pos hsub_pos)
  refine tendsto_eLpNorm_joaTruncEstimator_of_polyTail hτ_meas hY hZ hYbd hZbd k (K := K * C)
    hl hlp (by rw [div_mul_cancel₀ _ hsub_pos.ne']; norm_num)
    (fun n hn ↦ (hτ n).trans ((mul_le_mul_of_nonneg_left (hC n hn) hK).trans_eq
      (mul_assoc K C _).symm))

/-- Exponential-tail $L^l$ integrability (`MemLp`) of `joaEstimator`. -/
theorem memLp_joaEstimator_of_expTail (k : ℕ) (hl : 1 ≤ l) (hlp : l < p)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hτ : ∀ n : ℕ, P.real {ω | (n : WithTop ℕ) < τ ω} ≤ K * γ ^ n) :
    MemLp (fun ω ↦ joaEstimator f k (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω)) (ENNReal.ofReal l) P :=
  (tendsto_eLpNorm_joaTruncEstimator_of_expTail hτ_meas hY hZ hYbd hZbd k hl hlp hγ0 hγ1 hτ).2

/-- Exponential-tail $L^l$ integrability (`MemLp`) of `joaTimeAvgEstimator`. -/
theorem memLp_joaTimeAvgEstimator_of_expTail (k m : ℕ) (hl : 1 ≤ l) (hlp : l < p)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hτ : ∀ n : ℕ, P.real {ω | (n : WithTop ℕ) < τ ω} ≤ K * γ ^ n) :
    MemLp (fun ω ↦ joaTimeAvgEstimator f k m (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω))
      (ENNReal.ofReal l) P := by
  rw [show (fun ω ↦ joaTimeAvgEstimator f k m (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω)) =
      ((m - k + 1 : ℕ) : ℝ)⁻¹ • ∑ j ∈ Finset.Icc k m,
        (fun ω ↦ joaEstimator f j (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω)) from by
    ext ω; simp [joaTimeAvgEstimator_def]]
  exact (memLp_finsetSum' _ fun j _ ↦
    memLp_joaEstimator_of_expTail hτ_meas hY hZ hYbd hZbd j hl hlp hγ0 hγ1 hτ).const_smul _

end TailTheorems
end TailMoment

/-! ### 3. Telescoping and Unbiasedness of JOA Estimators -/

section Unbiasedness

variable {Ω Ω' E : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Ω → E} {τ : Ω' → WithTop ℕ} {Y Z : ℕ → Ω' → Ω}
  (hfaith : ∀ᵐ ω ∂P, ∀ t : ℕ, τ ω ≤ (t : WithTop ℕ) → Y t ω = Z (t - 1) ω)
  (hY : ∀ t, Integrable (fun ω ↦ f (Y t ω)) P) (hZ : ∀ t, Integrable (fun ω ↦ f (Z t ω)) P)
  (hmarg : ∀ t, ∫ ω, f (Z t ω) ∂P = ∫ ω, f (Y t ω) ∂P)

include hfaith hY hZ hmarg

/-- Telescoping expectation identity for truncated JOA estimators:
$\mathbb{E}[H_k^{(n)}] = \mathbb{E}[f(Y_n)]$ for every $n \ge k$. -/
theorem integral_joaTruncEstimator_eq {k n : ℕ} (hkn : k ≤ n) :
    ∫ ω, joaTruncEstimator f k (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω) n ∂P =
      ∫ ω, f (Y n ω) ∂P := by
  have hsub : ∀ i : ℕ, Integrable (fun ω ↦ f (Y i ω) - f (Z (i - 1) ω)) P :=
    fun i ↦ (hY i).sub (hZ (i - 1))
  rw [integral_congr_ae (hfaith.mono fun _ hω ↦
      joaTruncEstimator_eq_sum_of_faithful f k _ _ _ n hω),
    integral_add (hY k) (integrable_finsetSum _ fun i _ ↦ hsub i),
    integral_finsetSum _ fun i _ ↦ hsub i,
    Finset.sum_congr rfl fun i _ ↦ by rw [integral_sub (hY i) (hZ (i - 1)), hmarg (i - 1)],
    show Finset.Ico (k + 1) (n + 1) = (Finset.Ico k n).map ⟨Nat.succ, Nat.succ_injective⟩ from by
      ext i; simp only [Finset.mem_Ico, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun hi ↦ ⟨i - 1, ⟨by omega, by omega⟩, by omega⟩, fun ⟨_, _, hji⟩ ↦ by omega⟩,
    Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have htel : ∀ d : ℕ, ∑ i ∈ Finset.Ico k (k + d), (∫ ω, f (Y (i + 1) ω) ∂P - ∫ ω, f (Y i ω) ∂P) =
        ∫ ω, f (Y (k + d) ω) ∂P - ∫ ω, f (Y k ω) ∂P := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih => rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih]; abel
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn; rw [htel d, add_sub_cancel]

/-- **General JOA unbiasedness (`thm:joa-unbiasedness`)**: if $H_k^{(n)} \to H_k$ in $L^1(P)$,
$Y_t = Z_{t-1}$ a.s. for $t \ge \tau$, $\mathbb{E}[f(Z_t)] = \mathbb{E}[f(Y_t)]$, and
$\mathbb{E}[f(Y_n)] \to \int_\Omega f \, \mathrm{d}\pi$, then
$\mathbb{E}[H_k] = \int_\Omega f \, \mathrm{d}\pi$. -/
theorem integral_joaEstimator_eq [MeasurableSpace Ω] {k : ℕ} {π : Measure Ω}
    (hTrunc_int : ∀ n, Integrable
      (fun ω ↦ joaTruncEstimator f k (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω) n) P)
    (hL1 : Tendsto (fun n ↦ eLpNorm (fun ω ↦
      joaTruncEstimator f k (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω) n -
        joaEstimator f k (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω)) 1 P) atTop (𝓝 0))
    (hconv : Tendsto (fun n ↦ ∫ ω, f (Y n ω) ∂P) atTop (𝓝 (∫ x, f x ∂π))) :
    ∫ ω, joaEstimator f k (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω) ∂P = ∫ x, f x ∂π :=
  tendsto_nhds_unique (tendsto_integral_of_L1' _ (Eventually.of_forall hTrunc_int) hL1)
    (hconv.congr' ((eventually_ge_atTop k).mono fun _ hn ↦
      (integral_joaTruncEstimator_eq hfaith hY hZ hmarg hn).symm))

/-- Stationary specialization of JOA unbiasedness. -/
theorem integral_joaEstimator_eq_of_stationary [MeasurableSpace Ω] {k : ℕ} {π : Measure Ω}
    (hstat : ∀ t, ∫ ω, f (Y t ω) ∂P = ∫ x, f x ∂π) (hTrunc_int : ∀ n, Integrable
      (fun ω ↦ joaTruncEstimator f k (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω) n) P)
    (hL1 : Tendsto (fun n ↦ eLpNorm (fun ω ↦
      joaTruncEstimator f k (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω) n -
        joaEstimator f k (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω)) 1 P) atTop (𝓝 0)) :
    ∫ ω, joaEstimator f k (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω) ∂P = ∫ x, f x ∂π :=
  integral_joaEstimator_eq hfaith hY hZ hmarg hTrunc_int hL1
    (tendsto_const_nhds.congr fun n ↦ (hstat n).symm)

omit hfaith hY hZ hmarg in
/-- Total-variation bound on the difference of Bochner integrals of a bounded strongly measurable
Banach-space-valued function. -/
theorem norm_integral_sub_integral_le_mul_tvDist [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : Ω → E}
    (hf : StronglyMeasurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    ‖(∫ x, f x ∂μ) - ∫ x, f x ∂ν‖ ≤ C * tvDist μ ν := by
  have : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  have hint : ∀ (m : Measure Ω) [IsFiniteMeasure m], Integrable f m := fun _ _ ↦
    Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  have hbd : ∀ (m : Measure Ω) [IsFiniteMeasure m], ‖∫ x, f x ∂m‖ ≤ C * m.real Set.univ :=
    fun _ _ ↦ norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hC)
  have hdec : ∀ {a b : Measure Ω} [IsFiniteMeasure a] [IsFiniteMeasure b], b ≤ a →
      ∫ x, f x ∂a = (∫ x, f x ∂(a - b)) + ∫ x, f x ∂b := fun {a b} _ _ hle ↦ by
    conv_lhs => rw [← Measure.sub_add_cancel_of_le hle]
    exact integral_add_measure (hint _) (hint _)
  rw [hdec (inf_le_left (a := μ) (b := ν)), hdec (inf_le_right (a := μ) (b := ν)),
    add_sub_add_right_eq_sub, tvDist_eq_sub_inf_real_univ_add, mul_add]
  exact (norm_sub_le _ _).trans (add_le_add (hbd _) (hbd _))

omit hY hZ hmarg in
/-- Unbiasedness of `joaEstimator` under total-variation convergence of the marginal laws of `Y_n`
to `π` and bounded strongly measurable `f : Ω → E`. -/
theorem integral_joaEstimator_eq_of_tendsto_tvDist [MeasurableSpace Ω]
    (hf : StronglyMeasurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    {k : ℕ} {μ_law : ℕ → Measure Ω}
    {π : Measure Ω} [∀ n, IsProbabilityMeasure (μ_law n)] [IsProbabilityMeasure π]
    (hYlaw : ∀ t, HasLaw (Y t) (μ_law t) P) (hZlaw : ∀ t, HasLaw (Z t) (μ_law t) P)
    (hTrunc_int : ∀ n, Integrable
      (fun ω ↦ joaTruncEstimator f k (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω) n) P)
    (hL1 : Tendsto (fun n ↦ eLpNorm (fun ω ↦
      joaTruncEstimator f k (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω) n -
        joaEstimator f k (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω)) 1 P) atTop (𝓝 0))
    (htv : Tendsto (fun n ↦ tvDist (μ_law n) π) atTop (𝓝 0)) :
    ∫ ω, joaEstimator f k (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω) ∂P = ∫ x, f x ∂π := by
  have hYint : ∀ t, Integrable (fun ω ↦ f (Y t ω)) P := fun t ↦ (hYlaw t).integrable_fun_comp
    (Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC))
  have hZint : ∀ t, Integrable (fun ω ↦ f (Z t ω)) P := fun t ↦ (hZlaw t).integrable_fun_comp
    (Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC))
  have hmarg : ∀ t, ∫ ω, f (Z t ω) ∂P = ∫ ω, f (Y t ω) ∂P := fun t ↦ by
    rw [show (fun ω ↦ f (Z t ω)) = f ∘ Z t from rfl, show (fun ω ↦ f (Y t ω)) = f ∘ Y t from rfl,
      (hZlaw t).integral_comp hf.aestronglyMeasurable,
      (hYlaw t).integral_comp hf.aestronglyMeasurable]
  have hconv : Tendsto (fun n ↦ ∫ ω, f (Y n ω) ∂P) atTop (𝓝 (∫ x, f x ∂π)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := C)).mul htv) (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [show (fun ω ↦ f (Y n ω)) = f ∘ Y n from rfl,
      (hYlaw n).integral_comp hf.aestronglyMeasurable]
    exact norm_integral_sub_integral_le_mul_tvDist hf hC
  exact integral_joaEstimator_eq hfaith hYint hZint hmarg hTrunc_int hL1 hconv

/-- Unbiasedness of the time-averaged JOA estimator `joaTimeAvgEstimator` when `k ≤ m`. -/
theorem integral_joaTimeAvgEstimator_eq [MeasurableSpace Ω] {k m : ℕ} (hkm : k ≤ m)
    {π : Measure Ω}
    (hTrunc_int : ∀ j ∈ Finset.Icc k m, ∀ n, Integrable
      (fun ω ↦ joaTruncEstimator f j (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω) n) P)
    (hL1 : ∀ j ∈ Finset.Icc k m, Tendsto (fun n ↦ eLpNorm (fun ω ↦
      joaTruncEstimator f j (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω) n -
        joaEstimator f j (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω)) 1 P) atTop (𝓝 0))
    (hH_int : ∀ j ∈ Finset.Icc k m, Integrable
      (fun ω ↦ joaEstimator f j (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω)) P)
    (hconv : Tendsto (fun n ↦ ∫ ω, f (Y n ω) ∂P) atTop (𝓝 (∫ x, f x ∂π))) :
    ∫ ω, joaTimeAvgEstimator f k m (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω) ∂P = ∫ x, f x ∂π := by
  rw [show (fun ω ↦ joaTimeAvgEstimator f k m (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω)) =
      fun ω ↦ ((m - k + 1 : ℕ) : ℝ)⁻¹ •
        ∑ j ∈ Finset.Icc k m, joaEstimator f j (τ ω) (fun t ↦ Y t ω) (fun t ↦ Z t ω) from by
      ext ω; simp [joaTimeAvgEstimator_def], integral_smul, integral_finsetSum _ hH_int,
    Finset.sum_congr rfl fun j hj ↦
      integral_joaEstimator_eq hfaith hY hZ hmarg (hTrunc_int j hj) (hL1 j hj) hconv,
    Finset.sum_const, Nat.card_Icc, show m + 1 - k = m - k + 1 by omega,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

end Unbiasedness

/-! ### 4. Canonical Lag-1 Coupled Markov Chain Construction -/

section CanonicalCoupledChain
section Coords
variable {Ω : Type*}
/-- First chain coordinate $Y_t$ extracted from `(y₀, W) : Ω × (ℕ → Ω × Ω)`. -/
def joaChainY (q : Ω × (ℕ → Ω × Ω)) : ℕ → Ω
  | 0 => q.1
  | n + 1 => (q.2 n).1
/-- Second chain coordinate $Z_t$ extracted from `(y₀, W) : Ω × (ℕ → Ω × Ω)`. -/
def joaChainZ (q : Ω × (ℕ → Ω × Ω)) (n : ℕ) : Ω := (q.2 n).2
/-- Value of `joaChainY` at time `0`. -/
@[simp, grind =] theorem joaChainY_zero (q : Ω × (ℕ → Ω × Ω)) : joaChainY q 0 = q.1 := by
  rw [joaChainY]
/-- Value of `joaChainY` at time `n + 1`. -/
@[simp, grind =] theorem joaChainY_succ (q : Ω × (ℕ → Ω × Ω)) (n : ℕ) :
    joaChainY q (n + 1) = (q.2 n).1 := by rw [joaChainY]
/-- Value of `joaChainZ` at time `n`. -/
@[simp, grind =] theorem joaChainZ_apply (q : Ω × (ℕ → Ω × Ω)) (n : ℕ) :
    joaChainZ q n = (q.2 n).2 := by rw [joaChainZ]
/-- Lag-1 meeting time on `joaChainMeasure` expressed via `hittingAfter` on `q.2`. -/
theorem joaMeetingTime_joaChain_eq (q : Ω × (ℕ → Ω × Ω)) :
    joaMeetingTime (joaChainY q) (joaChainZ q) =
      1 + hittingAfter (fun t (_ : Unit) ↦ q.2 t) (Set.diagonal Ω) 0 () :=
  joaMeetingTime_eq_one_add_hittingAfter fun _ ↦ rfl
end Coords

variable {Ω : Type*} [MeasurableSpace Ω] (π₀ : Measure Ω) [IsProbabilityMeasure π₀]
  (P : Kernel Ω Ω) [IsMarkovKernel P] (PBar : Kernel (Ω × Ω) (Ω × Ω)) [IsMarkovKernel PBar]
omit [IsProbabilityMeasure π₀] [IsMarkovKernel P] PBar in
/-- Initial joint distribution of `(Y₀, (Y₁, Z₀))` for the lag-1 JOA coupling:
$Y_0 \sim \pi_0$, $Y_1 \sim P(Y_0, \cdot)$, and $Z_0 \sim \pi_0$ independent of $(Y_0, Y_1)$. -/
def joaInitLaw : Measure (Ω × (Ω × Ω)) := ((π₀ ⊗ₘ P).prod π₀).map (fun q ↦ (q.1.1, (q.1.2, q.2)))
omit [IsProbabilityMeasure π₀] [IsMarkovKernel P] PBar in
/-- Definitional expansion of `ProbabilityTheory.joaInitLaw`. -/
theorem joaInitLaw_def : joaInitLaw π₀ P =
    ((π₀ ⊗ₘ P).prod π₀).map (fun q ↦ (q.1.1, (q.1.2, q.2))) := by rw [joaInitLaw]
omit [IsProbabilityMeasure π₀] [IsMarkovKernel P] in
/-- Canonical lag-1 coupled Markov chain law on `Ω × (ℕ → Ω × Ω)`, tracking `(Y₀, (Y_{t+1}, Z_t))`
with initial distribution `joaInitLaw π₀ P` and coupled transition kernel `PBar`. -/
def joaChainMeasure : Measure (Ω × (ℕ → Ω × Ω)) :=
  ((joaInitLaw π₀ P) ⊗ₘ (PBar.markovChainKernel.comap Prod.snd measurable_snd)).map
    (fun q ↦ (q.1.1, q.2))
omit [IsProbabilityMeasure π₀] [IsMarkovKernel P] in
/-- Definitional expansion of `ProbabilityTheory.joaChainMeasure`. -/
theorem joaChainMeasure_def : joaChainMeasure π₀ P PBar =
    ((joaInitLaw π₀ P) ⊗ₘ (PBar.markovChainKernel.comap Prod.snd measurable_snd)).map
      (fun q ↦ (q.1.1, q.2)) := by rw [joaChainMeasure]
omit π₀ P PBar in
/-- Measurability of `q ↦ joaChainY q t`. -/
theorem measurable_joaChainY (t : ℕ) : Measurable (fun q : Ω × (ℕ → Ω × Ω) ↦ joaChainY q t) := by
  cases t with
  | zero => exact measurable_fst
  | succ n => exact measurable_fst.comp ((measurable_pi_apply n).comp measurable_snd)
omit π₀ P PBar in
/-- Measurability of `q ↦ joaChainZ q t`. -/
theorem measurable_joaChainZ (t : ℕ) : Measurable (fun q : Ω × (ℕ → Ω × Ω) ↦ joaChainZ q t) :=
  measurable_snd.comp ((measurable_pi_apply t).comp measurable_snd)
omit PBar in
instance instIsProbabilityMeasureJoaInitLaw : IsProbabilityMeasure (joaInitLaw π₀ P) := by
  rw [joaInitLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
instance instIsProbabilityMeasureJoaChainMeasure :
    IsProbabilityMeasure (joaChainMeasure π₀ P PBar) := by
  rw [joaChainMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
omit PBar in
/-- The second marginal `(Y₁, Z₀)` of `joaInitLaw π₀ P` is `(P ∘ₘ π₀).prod π₀`. -/
theorem map_snd_joaInitLaw : (joaInitLaw π₀ P).map Prod.snd = (P ∘ₘ π₀).prod π₀ := by
  rw [joaInitLaw_def, Measure.map_map measurable_snd (by fun_prop),
    show Prod.snd ∘ (fun q : (Ω × Ω) × Ω ↦ (q.1.1, (q.1.2, q.2))) = Prod.map Prod.snd id from rfl,
    ← Measure.map_prod_map (π₀ ⊗ₘ P) π₀ measurable_snd measurable_id,
    ← Measure.snd, Measure.snd_compProd, Measure.map_id]
omit PBar in
/-- The first marginal `Y₀` of `joaInitLaw π₀ P` is `π₀`. -/
theorem map_fst_joaInitLaw : (joaInitLaw π₀ P).map Prod.fst = π₀ := by
  rw [joaInitLaw_def, Measure.map_map measurable_fst (by fun_prop),
    show Prod.fst ∘ (fun q : (Ω × Ω) × Ω ↦ (q.1.1, (q.1.2, q.2))) = Prod.fst ∘ Prod.fst from rfl,
    ← Measure.map_map measurable_fst measurable_fst]
  change (((π₀ ⊗ₘ P).prod π₀).fst).fst = π₀; rw [Measure.fst_prod, Measure.fst_compProd]
/-- Under `joaChainMeasure π₀ P PBar`, `(Y_{t+1}, Z_t)_{t ≥ 0}` has law
`markovChainLaw ((P ∘ₘ π₀).prod π₀) PBar`. -/
theorem hasLaw_snd_joaChainMeasure : HasLaw (Prod.snd : Ω × (ℕ → Ω × Ω) → ℕ → Ω × Ω)
      (markovChainLaw ((P ∘ₘ π₀).prod π₀) PBar) (joaChainMeasure π₀ P PBar) := by
  refine ⟨measurable_snd.aemeasurable, ?_⟩
  rw [joaChainMeasure_def, Measure.map_map measurable_snd (by fun_prop),
    show Prod.snd ∘ (fun q : (Ω × (Ω × Ω)) × (ℕ → Ω × Ω) ↦ (q.1.1, q.2)) = Prod.snd from rfl,
    ← Measure.snd, Measure.snd_compProd, Measure.markovChainLaw_eq_comp,
    ← map_snd_joaInitLaw π₀ P]
  ext A hA; rw [Measure.bind_apply hA (Kernel.aemeasurable _),
    Measure.bind_apply hA (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hA) measurable_snd]; simp [Kernel.comap_apply]
/-- Under `joaChainMeasure π₀ P PBar`, `Y₀` has law `π₀`. -/
theorem hasLaw_fst_joaChainMeasure :
    HasLaw (Prod.fst : Ω × (ℕ → Ω × Ω) → Ω) π₀ (joaChainMeasure π₀ P PBar) := by
  refine ⟨measurable_fst.aemeasurable, ?_⟩
  rw [joaChainMeasure_def, Measure.map_map measurable_fst (by fun_prop),
    show Prod.fst ∘ (fun q : (Ω × (Ω × Ω)) × (ℕ → Ω × Ω) ↦ (q.1.1, q.2)) =
      Prod.fst ∘ Prod.fst from rfl, ← Measure.map_map measurable_fst measurable_fst]
  change ((joaInitLaw π₀ P ⊗ₘ PBar.markovChainKernel.comap Prod.snd measurable_snd).fst).fst = π₀
  rw [Measure.fst_compProd]; exact map_fst_joaInitLaw π₀ P
/-- Every coordinate `joaChainY · t` has marginal law `(P ^ t) ∘ₘ π₀`. -/
theorem hasLaw_joaChainY (hPBar : ∀ p, IsCoupling (PBar p) (P p.1) (P p.2)) (t : ℕ) :
    HasLaw (fun q ↦ joaChainY q t) ((P ^ t : Kernel Ω Ω) ∘ₘ π₀) (joaChainMeasure π₀ P PBar) := by
  cases t with
  | zero =>
    simpa [joaChainY_zero, pow_zero, Kernel.one_def] using hasLaw_fst_joaChainMeasure π₀ P PBar
  | succ n =>
    have hcoord : HasLaw (fun ω : ℕ → Ω × Ω ↦ (ω n).1)
        ((P ^ n : Kernel Ω Ω) ∘ₘ (P ∘ₘ π₀)) (markovChainLaw ((P ∘ₘ π₀).prod π₀) PBar) := by
      refine ⟨(measurable_fst.comp (measurable_pi_apply n)).aemeasurable, ?_⟩
      rw [show (fun ω : ℕ → Ω × Ω ↦ (ω n).1) = (fun x : ℕ → Ω ↦ x n) ∘ (fun ω k ↦ (ω k).1)
          from rfl, ← Measure.map_map (measurable_pi_apply n) (by fun_prop),
        Measure.markovChainLaw_map_fst_of_isCoupling _ hPBar, Measure.fst_prod,
        Measure.markovChainLaw_map_eval]
    rw [Measure.comp_assoc, show (P ^ n : Kernel Ω Ω) ∘ₖ P = P ^ (n + 1) from by
      rw [Kernel.pow_add, pow_one]] at hcoord
    exact hcoord.comp (hasLaw_snd_joaChainMeasure π₀ P PBar)
/-- Every coordinate `joaChainZ · t` has marginal law `(P ^ t) ∘ₘ π₀`. -/
theorem hasLaw_joaChainZ (hPBar : ∀ p, IsCoupling (PBar p) (P p.1) (P p.2)) (t : ℕ) :
    HasLaw (fun q ↦ joaChainZ q t) ((P ^ t : Kernel Ω Ω) ∘ₘ π₀) (joaChainMeasure π₀ P PBar) := by
  have hcoord : HasLaw (fun ω : ℕ → Ω × Ω ↦ (ω t).2)
      ((P ^ t : Kernel Ω Ω) ∘ₘ π₀) (markovChainLaw ((P ∘ₘ π₀).prod π₀) PBar) := by
    refine ⟨(measurable_snd.comp (measurable_pi_apply t)).aemeasurable, ?_⟩
    rw [show (fun ω : ℕ → Ω × Ω ↦ (ω t).2) = (fun x : ℕ → Ω ↦ x t) ∘ (fun ω k ↦ (ω k).2)
        from rfl, ← Measure.map_map (measurable_pi_apply t) (by fun_prop),
      Measure.markovChainLaw_map_snd_of_isCoupling _ hPBar, Measure.snd_prod,
      Measure.markovChainLaw_map_eval]
  exact hcoord.comp (hasLaw_snd_joaChainMeasure π₀ P PBar)
omit π₀ P in
/-- Almost-sure faithfulness on `markovChainLaw ρ₀ PBar` when `PBar` preserves the diagonal. -/
theorem ae_diagonal_preserve_markovChainLaw [MeasurableEq Ω] (ρ₀ : Measure (Ω × Ω))
    [IsProbabilityMeasure ρ₀] (hdiag : ∀ x : Ω, PBar (x, x) (Set.diagonal Ω)ᶜ = 0) :
    ∀ᵐ ω ∂(markovChainLaw ρ₀ PBar), ∀ k m : ℕ, k ≤ m → (ω k).1 = (ω k).2 → (ω m).1 = (ω m).2 := by
  have hstep : ∀ n : ℕ, markovChainLaw ρ₀ PBar
      {ω : ℕ → Ω × Ω | (ω n).1 = (ω n).2 ∧ (ω (n + 1)).1 ≠ (ω (n + 1)).2} = 0 := fun n ↦ by
    let S : Set ((Ω × Ω) × (Ω × Ω)) := Set.diagonal Ω ×ˢ (Set.diagonal Ω)ᶜ
    have hS : MeasurableSet S := measurableSet_diagonal.prod measurableSet_diagonal.compl
    rw [show {ω : ℕ → Ω × Ω | (ω n).1 = (ω n).2 ∧ (ω (n + 1)).1 ≠ (ω (n + 1)).2} =
        (fun ω : ℕ → Ω × Ω ↦ (ω n, ω (n + 1))) ⁻¹' S from by
      ext ω; simp [S, Set.mem_diagonal_iff],
      ← Measure.map_apply (by fun_prop) hS, markovChainLaw_map_pair_succ,
      Measure.compProd_apply hS]
    refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS)).mpr
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp; by_cases hp : p ∈ Set.diagonal Ω
    · obtain ⟨x, rfl⟩ : ∃ x, p = (x, x) := ⟨p.1, Prod.ext rfl hp.symm⟩
      rw [show Prod.mk (x, x) ⁻¹' S = (Set.diagonal Ω)ᶜ from by ext q; simp [S], hdiag x]
    · rw [show Prod.mk p ⁻¹' S = ∅ from by ext q; simp [S, hp], measure_empty]
  have hae_step : ∀ᵐ ω ∂(markovChainLaw ρ₀ PBar),
      ∀ n : ℕ, (ω n).1 = (ω n).2 → (ω (n + 1)).1 = (ω (n + 1)).2 := by
    rw [ae_all_iff]; intro n; rw [ae_iff]; simpa [not_imp] using hstep n
  refine hae_step.mono fun ω hω k m hkm hkeq ↦ ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simpa using hkeq
  | succ d ih => exact hω (k + d) (ih (Nat.le_add_right k d))
/-- Almost-sure faithfulness of the canonical JOA chain when `PBar` is diagonal-preserving. -/
theorem ae_faithful_joaChainMeasure [MeasurableEq Ω]
    (hdiag : ∀ x : Ω, PBar (x, x) (Set.diagonal Ω)ᶜ = 0) :
    ∀ᵐ q ∂(joaChainMeasure π₀ P PBar),
      ∀ t : ℕ, joaMeetingTime (joaChainY q) (joaChainZ q) ≤ (t : WithTop ℕ) →
        joaChainY q t = joaChainZ q (t - 1) := by
  have hsnd := hasLaw_snd_joaChainMeasure π₀ P PBar
  have hae := ae_diagonal_preserve_markovChainLaw PBar ((P ∘ₘ π₀).prod π₀) hdiag
  rw [← hsnd.map_eq] at hae
  refine (ae_of_ae_map hsnd.aemeasurable hae).mono fun q hqω t ht ↦ ?_
  obtain ⟨s, ⟨hs1, hst⟩, hseq⟩ := (joaMeetingTime_le_coe_iff _ _ _).mp ht
  have h1 : (q.2 (s - 1)).1 = (q.2 (s - 1)).2 := by
    rw [← joaChainY_succ q (s - 1), ← joaChainZ_apply q (s - 1), Nat.sub_add_cancel hs1]
    exact hseq
  have h2 := hqω (s - 1) (t - 1) (Nat.sub_le_sub_right hst 1) h1
  rwa [← joaChainY_succ q (t - 1), ← joaChainZ_apply q (t - 1),
    Nat.sub_add_cancel (hs1.trans hst)] at h2
end CanonicalCoupledChain

/-! ### 5. Exponential Meeting-Time Tail from Foster–Lyapunov Drift & Minorization -/

section ExponentialTail
section DriftParams
variable {Ω : Type*}
/-- Drift-minorization offset parameter $c = 4 \max(0, \lambda M_S + b) / \varepsilon + 1$. -/
def joaDriftC (lam b M_S ε : ℝ) : ℝ := 4 * max 0 (lam * M_S + b) / ε + 1
/-- Definitional expansion of `ProbabilityTheory.joaDriftC`. -/
theorem joaDriftC_def (lam b M_S ε : ℝ) :
    joaDriftC lam b M_S ε = 4 * max 0 (lam * M_S + b) / ε + 1 := by rw [joaDriftC]
/-- Contraction rate $\rho = \max(1 - \varepsilon / 2,\; 1 - (1 - \theta) / (1 + c))$ where
$\theta = \lambda + b / (1 + L)$ and $c = \mathrm{joaDriftC}(\lambda, b, M_S, \varepsilon)$. -/
def joaDriftRho (lam b M_S L ε : ℝ) : ℝ :=
  max (1 - ε / 2) (1 - (1 - (lam + b / (1 + L))) / (1 + joaDriftC lam b M_S ε))
/-- Definitional expansion of `ProbabilityTheory.joaDriftRho`. -/
theorem joaDriftRho_def (lam b M_S L ε : ℝ) : joaDriftRho lam b M_S L ε =
    max (1 - ε / 2) (1 - (1 - (lam + b / (1 + L))) / (1 + joaDriftC lam b M_S ε)) := by
  rw [joaDriftRho]
/-- Lower bound `1 ≤ joaDriftC lam b M_S ε` when `0 < ε`. -/
theorem one_le_joaDriftC {lam b M_S ε : ℝ} (hε0 : 0 < ε) : 1 ≤ joaDriftC lam b M_S ε := by
  rw [joaDriftC_def]
  linarith [div_nonneg (mul_nonneg zero_le_four (le_max_left 0 (lam * M_S + b))) hε0.le]
/-- Positivity of `joaDriftRho lam b M_S L ε` when `ε ≤ 1`. -/
theorem joaDriftRho_pos {lam b M_S L ε : ℝ} (hε1 : ε ≤ 1) : 0 < joaDriftRho lam b M_S L ε := by
  rw [joaDriftRho_def]; exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
private lemma joaDriftTheta_lt_one {lam b L : ℝ} (hlam1 : lam < 1) (hb : 0 ≤ b)
    (hL : b / (1 - lam) - 1 < L) : 0 < 1 + L ∧ lam + b / (1 + L) < 1 := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have h1L : 0 < 1 + L := by linarith [div_nonneg hb h1lam.le]
  have hb_lt : b < (1 - lam) * (1 + L) := by
    have h : b / (1 - lam) < 1 + L := by linarith
    rwa [div_lt_iff₀ h1lam, mul_comm] at h
  exact ⟨h1L, by linarith [(div_lt_iff₀ h1L).mpr hb_lt]⟩
/-- Strict contraction `joaDriftRho lam b M_S L ε < 1` under the drift threshold condition. -/
theorem joaDriftRho_lt_one {lam b M_S L ε : ℝ} (hlam1 : lam < 1) (hb : 0 ≤ b)
    (hL : b / (1 - lam) - 1 < L) (hε0 : 0 < ε) : joaDriftRho lam b M_S L ε < 1 := by
  have hθ1 := (joaDriftTheta_lt_one hlam1 hb hL).2
  have hc1 := one_le_joaDriftC (lam := lam) (b := b) (M_S := M_S) hε0
  rw [joaDriftRho_def]
  exact max_lt (by linarith) (sub_lt_self _ (div_pos (sub_pos.mpr hθ1) (by linarith)))
/-- Single-step contraction Lyapunov function
$G_c(x, y) = \mathbf{1}_{\{x \ne y\}} ((V(x) + V(y))/2 + c)$. -/
def joaDriftLyapunov (V : Ω → ℝ) (c : ℝ) (p : Ω × Ω) : ℝ :=
  (Set.diagonal Ω)ᶜ.indicator (fun q ↦ (V q.1 + V q.2) / 2 + c) p
/-- Definitional expansion of `ProbabilityTheory.joaDriftLyapunov`. -/
theorem joaDriftLyapunov_def (V : Ω → ℝ) (c : ℝ) (p : Ω × Ω) : joaDriftLyapunov V c p =
    (Set.diagonal Ω)ᶜ.indicator (fun q ↦ (V q.1 + V q.2) / 2 + c) p := by rw [joaDriftLyapunov]
/-- Vanishing of `joaDriftLyapunov` on the diagonal `(x, x)`. -/
@[simp, grind =] theorem joaDriftLyapunov_diag (V : Ω → ℝ) (c : ℝ) (x : Ω) :
    joaDriftLyapunov V c (x, x) = 0 := by
  rw [joaDriftLyapunov_def, Set.indicator_of_notMem (by simp)]
/-- Value of `joaDriftLyapunov` off the diagonal (`x ≠ y`). -/
theorem joaDriftLyapunov_of_ne (V : Ω → ℝ) (c : ℝ) {x y : Ω} (hne : x ≠ y) :
    joaDriftLyapunov V c (x, y) = (V x + V y) / 2 + c := by
  rw [joaDriftLyapunov_def, Set.indicator_of_mem hne]
/-- Nonnegativity of `joaDriftLyapunov V c` when `1 ≤ V` and `0 ≤ c`. -/
theorem joaDriftLyapunov_nonneg {V : Ω → ℝ} (hV1 : ∀ x, 1 ≤ V x) {c : ℝ} (hc : 0 ≤ c)
    (p : Ω × Ω) : 0 ≤ joaDriftLyapunov V c p := by
  rw [joaDriftLyapunov_def]
  exact Set.indicator_nonneg (fun q _ ↦ by linarith [hV1 q.1, hV1 q.2]) p
/-- Pointwise domination `joaDriftLyapunov V c p ≤ (V p.1 + V p.2) / 2 + c`. -/
theorem joaDriftLyapunov_le_add {V : Ω → ℝ} (hV1 : ∀ x, 1 ≤ V x) {c : ℝ} (hc : 0 ≤ c)
    (p : Ω × Ω) : joaDriftLyapunov V c p ≤ (V p.1 + V p.2) / 2 + c := by
  rw [joaDriftLyapunov_def]
  exact Set.indicator_le_self' (fun q _ ↦ by linarith [hV1 q.1, hV1 q.2]) p
end DriftParams

variable {Ω : Type*} [MeasurableSpace Ω]
/-- Measurability of `joaDriftLyapunov V c`. -/
theorem measurable_joaDriftLyapunov [MeasurableEq Ω] {V : Ω → ℝ} (hV : Measurable V) (c : ℝ) :
    Measurable (joaDriftLyapunov V c) := by
  rw [show joaDriftLyapunov V c = (Set.diagonal Ω)ᶜ.indicator (fun q ↦ (V q.1 + V q.2) / 2 + c)
    from funext (joaDriftLyapunov_def V c)]
  exact (((hV.comp measurable_fst).add (hV.comp measurable_snd)).div_const 2 |>.add
    measurable_const).indicator measurableSet_diagonal.compl
private lemma integrable_comp_of_drift {P : Kernel Ω Ω} {S : Set Ω} {V : Ω → ℝ}
    {lam b : ℝ} (hdrift : SatisfiesUnivariateDrift P S V lam b) {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hμ : Integrable V μ) : Integrable V (P ∘ₘ μ) := by
  have hnonneg : ∀ x, 0 ≤ V x := fun x ↦ zero_le_one.trans (hdrift.one_le x)
  refine ⟨hdrift.measurable.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]; change ∫⁻ y, ‖V y‖ₑ ∂(P ∘ₘ μ) < ∞
  rw [Measure.lintegral_bind P.aemeasurable hdrift.measurable.eNorm.aemeasurable]
  have hstep : ∀ x, ∫⁻ y, ‖V y‖ₑ ∂(P x) ≤ ENNReal.ofReal (lam * V x + b) := fun x ↦ by
    rw [show (∫⁻ y, ‖V y‖ₑ ∂(P x)) = ENNReal.ofReal (∫ y, V y ∂(P x)) from by
      rw [ofReal_integral_eq_lintegral_ofReal (hdrift.integrable x)
        (Eventually.of_forall hnonneg)]
      exact lintegral_congr fun y ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (hnonneg y)]]
    exact ENNReal.ofReal_le_ofReal (hdrift.integral_le_add x)
  refine (lintegral_mono hstep).trans_lt ?_
  have hlin : Integrable (fun x ↦ lam * V x + b) μ := (hμ.const_mul lam).add (integrable_const b)
  rw [← ofReal_integral_eq_lintegral_ofReal hlin (Eventually.of_forall fun x ↦
    add_nonneg (mul_nonneg hdrift.lam_nonneg (hnonneg x)) hdrift.b_nonneg)]
  exact ENNReal.ofReal_lt_top
private lemma isCoupling_comp_of_forall {P : Kernel Ω Ω} {PBar : Kernel (Ω × Ω) (Ω × Ω)}
    (hPBar : ∀ p, IsCoupling (PBar p) (P p.1) (P p.2))
    (μ : Measure (Ω × Ω)) : IsCoupling (PBar ∘ₘ μ) (P ∘ₘ μ.fst) (P ∘ₘ μ.snd) := by
  refine ⟨?_, ?_⟩ <;> ext A hA
  · rw [Measure.fst_apply hA, Measure.bind_apply (measurable_fst hA) PBar.aemeasurable,
      Measure.bind_apply hA P.aemeasurable, Measure.fst,
      lintegral_map (P.measurable_coe hA) measurable_fst]
    exact lintegral_congr fun p ↦ by rw [← Measure.fst_apply hA, (hPBar p).fst_eq]
  · rw [Measure.snd_apply hA, Measure.bind_apply (measurable_snd hA) PBar.aemeasurable,
      Measure.bind_apply hA P.aemeasurable, Measure.snd,
      lintegral_map (P.measurable_coe hA) measurable_snd]
    exact lintegral_congr fun p ↦ by rw [← Measure.snd_apply hA, (hPBar p).snd_eq]
private lemma integrable_driftLyapunov_pow_comp [MeasurableEq Ω] {P : Kernel Ω Ω}
    {PBar : Kernel (Ω × Ω) (Ω × Ω)} [IsMarkovKernel PBar]
    (hPBar : ∀ p, IsCoupling (PBar p) (P p.1) (P p.2)) {S : Set Ω} {V : Ω → ℝ} {lam b c : ℝ}
    (hc : 0 ≤ c) (hdrift : SatisfiesUnivariateDrift P S V lam b) {ρ₀ : Measure (Ω × Ω)}
    [IsProbabilityMeasure ρ₀] (hV1 : Integrable (fun p : Ω × Ω ↦ V p.1) ρ₀)
    (hV2 : Integrable (fun p : Ω × Ω ↦ V p.2) ρ₀) (m : ℕ) :
    Integrable (joaDriftLyapunov V c) ((PBar ^ m : Kernel (Ω × Ω) (Ω × Ω)) ∘ₘ ρ₀) := by
  have hV_int : ∀ k : ℕ,
      Integrable (fun p : Ω × Ω ↦ V p.1) ((PBar ^ k : Kernel (Ω × Ω) (Ω × Ω)) ∘ₘ ρ₀) ∧
      Integrable (fun p : Ω × Ω ↦ V p.2) ((PBar ^ k : Kernel (Ω × Ω) (Ω × Ω)) ∘ₘ ρ₀) := fun k ↦ by
    induction k with
    | zero => simpa [Kernel.one_def] using ⟨hV1, hV2⟩
    | succ k ih =>
      rw [add_comm k 1, Kernel.pow_add, pow_one, ← Measure.comp_assoc]
      have hC := isCoupling_comp_of_forall hPBar ((PBar ^ k : Kernel (Ω × Ω) (Ω × Ω)) ∘ₘ ρ₀)
      exact ⟨hC.integrable_comp_fst (integrable_comp_of_drift hdrift ((integrable_map_measure
          hdrift.measurable.aestronglyMeasurable measurable_fst.aemeasurable).mpr ih.1)),
        hC.integrable_comp_snd (integrable_comp_of_drift hdrift ((integrable_map_measure
          hdrift.measurable.aestronglyMeasurable measurable_snd.aemeasurable).mpr ih.2))⟩
  exact Integrable.mono' ((((hV_int m).1.add (hV_int m).2).div_const 2).add (integrable_const c))
    (measurable_joaDriftLyapunov hdrift.measurable c).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (joaDriftLyapunov_nonneg hdrift.one_le hc p)]
      exact joaDriftLyapunov_le_add hdrift.one_le hc p)

section DriftTheorems
variable [MeasurableEq Ω] {P : Kernel Ω Ω} [IsMarkovKernel P]
  {PBar : Kernel (Ω × Ω) (Ω × Ω)} [IsMarkovKernel PBar]
  (hPBar : ∀ p, IsCoupling (PBar p) (P p.1) (P p.2))
  (hdiag : ∀ x : Ω, PBar (x, x) (Set.diagonal Ω)ᶜ = 0) {S : Set Ω} {V : Ω → ℝ}
  {lam b M_S L ε : ℝ} (hdrift : SatisfiesUnivariateDrift P S V lam b)
  (hS_ub : ∀ x ∈ S, V x ≤ M_S) (hS_lb : ∀ x ∉ S, L ≤ V x) (hL : b / (1 - lam) - 1 < L)
  (hε0 : 0 < ε) (hε1 : ε ≤ 1)
  (hmin : ∀ x ∈ S, ∀ y ∈ S, ENNReal.ofReal ε ≤ PBar (x, y) (Set.diagonal Ω))
include hPBar hdiag hdrift hS_ub hS_lb hL hε0 hε1 hmin
omit [IsMarkovKernel P] in
/-- **Single-Lyapunov one-step contraction** under univariate Foster–Lyapunov drift for `P`
and diagonal minorization for a Markovian coupling `PBar` on `S × S`. -/
theorem integral_joaDriftLyapunov_le (p : Ω × Ω) :
    ∫ q, joaDriftLyapunov V (joaDriftC lam b M_S ε) q ∂(PBar p) ≤
      joaDriftRho lam b M_S L ε * joaDriftLyapunov V (joaDriftC lam b M_S ε) p := by
  rcases p with ⟨x, y⟩
  let M₀ := max 0 (lam * M_S + b); let c := joaDriftC lam b M_S ε
  let θ := lam + b / (1 + L); let ρ := joaDriftRho lam b M_S L ε
  obtain ⟨h1L, hθ1⟩ := joaDriftTheta_lt_one hdrift.lam_lt_one hdrift.b_nonneg hL
  have hc1 : 1 ≤ c := one_le_joaDriftC hε0; have hc0 : 0 < c := zero_lt_one.trans_le hc1
  have hρ_pos : 0 < ρ := joaDriftRho_pos hε1
  have hρ_lt1 : ρ < 1 := joaDriftRho_lt_one hdrift.lam_lt_one hdrift.b_nonneg hL hε0
  let W : Ω × Ω → ℝ := fun q ↦ (V q.1 + V q.2) / 2
  have hW_int : Integrable W (PBar (x, y)) :=
    (((hPBar (x, y)).integrable_comp_fst (hdrift.integrable x)).add
      ((hPBar (x, y)).integrable_comp_snd (hdrift.integrable y))).div_const 2
  have hG_int : Integrable (joaDriftLyapunov V c) (PBar (x, y)) :=
    Integrable.mono' (hW_int.add (integrable_const c))
      (measurable_joaDriftLyapunov hdrift.measurable c).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ by
        rw [Real.norm_of_nonneg (joaDriftLyapunov_nonneg hdrift.one_le hc0.le q)]
        exact joaDriftLyapunov_le_add hdrift.one_le hc0.le q)
  have hW_eq : ∫ q, W q ∂(PBar (x, y)) = (∫ z, V z ∂(P x) + ∫ w, V w ∂(P y)) / 2 := by
    dsimp [W]
    rw [integral_div, integral_add ((hPBar _).integrable_comp_fst (hdrift.integrable x))
      ((hPBar _).integrable_comp_snd (hdrift.integrable y)),
      (hPBar _).integral_comp_fst hdrift.measurable.aestronglyMeasurable,
      (hPBar _).integral_comp_snd hdrift.measurable.aestronglyMeasurable]
  by_cases hxy : x = y
  · subst hxy
    have hae0 : ∀ᵐ q ∂(PBar (x, x)), joaDriftLyapunov V c q = 0 :=
      (ae_iff.mpr (measure_mono_null (fun _ hq ↦ by simpa using hq) (hdiag x))).mono fun _ hq ↦ by
        rw [joaDriftLyapunov_def, Set.indicator_of_notMem (not_not.mpr hq)]
    rw [integral_congr_ae hae0, integral_zero, joaDriftLyapunov_diag, mul_zero]
  · rw [joaDriftLyapunov_of_ne V c hxy]; by_cases hSxy : x ∈ S ∧ y ∈ S
    · have hW_le : ∫ q, W q ∂(PBar (x, y)) ≤ M₀ := by
        rw [hW_eq]; have hx := (hdrift.integral_le_of_mem hSxy.1).trans
          (add_le_add (mul_le_mul_of_nonneg_left (hS_ub x hSxy.1) hdrift.lam_nonneg) le_rfl)
        have hy := (hdrift.integral_le_of_mem hSxy.2).trans
          (add_le_add (mul_le_mul_of_nonneg_left (hS_ub y hSxy.2) hdrift.lam_nonneg) le_rfl)
        exact le_trans (by linarith) (le_max_right _ _)
      have hind_int : Integrable (fun q ↦ c * (Set.diagonal Ω)ᶜ.indicator (fun _ ↦ (1 : ℝ)) q)
          (PBar (x, y)) :=
        ((integrable_const (1 : ℝ)).indicator measurableSet_diagonal.compl).const_mul c
      have hcompl_le : (PBar (x, y)).real (Set.diagonal Ω)ᶜ ≤ 1 - ε := by
        have hsum := measureReal_add_measureReal_compl measurableSet_diagonal (μ := PBar (x, y))
        have hdiag_real : ε ≤ (PBar (x, y)).real (Set.diagonal Ω) := by
          rw [Measure.real_def, ← ENNReal.toReal_ofReal hε0.le]
          exact ENNReal.toReal_mono (measure_ne_top _ _) (hmin x hSxy.1 y hSxy.2)
        rw [probReal_univ] at hsum; linarith
      have hM₀_le : M₀ ≤ (ε / 4) * c := by
        have : 4 * M₀ = ε * (4 * M₀ / ε) := by field_simp
        have : c - 1 = 4 * M₀ / ε := by dsimp [c]; rw [joaDriftC_def]; ring
        nlinarith
      have h1ε_le : 1 - ε / 2 ≤ ρ := by dsimp [ρ]; rw [joaDriftRho_def]; exact le_max_left _ _
      have hW1 : 1 ≤ W (x, y) := by dsimp [W]; linarith [hdrift.one_le x, hdrift.one_le y]
      calc ∫ q, joaDriftLyapunov V c q ∂(PBar (x, y))
          ≤ ∫ q, (W q + c * (Set.diagonal Ω)ᶜ.indicator (fun _ ↦ (1 : ℝ)) q) ∂(PBar (x, y)) :=
            integral_mono hG_int (hW_int.add hind_int) fun q ↦ by
              rw [joaDriftLyapunov_def]; by_cases hq : q ∈ (Set.diagonal Ω)ᶜ <;> simp [hq, W]
              linarith [hdrift.one_le q.1, hdrift.one_le q.2]
        _ = ∫ q, W q ∂(PBar (x, y)) + c * (PBar (x, y)).real (Set.diagonal Ω)ᶜ := by
            rw [integral_add hW_int hind_int, integral_const_mul,
              integral_indicator measurableSet_diagonal.compl, setIntegral_const, smul_eq_mul,
              mul_one, Measure.real_def]
        _ ≤ M₀ + c * (1 - ε) := add_le_add hW_le (mul_le_mul_of_nonneg_left hcompl_le hc0.le)
        _ ≤ ρ * (W (x, y) + c) := by nlinarith
    · have hW_le : ∫ q, W q ∂(PBar (x, y)) ≤ θ * W (x, y) := by
        rw [hW_eq]
        have hsum_le : ∫ z, V z ∂(P x) + ∫ w, V w ∂(P y) ≤ lam * V x + lam * V y + b := by
          by_cases hx : x ∈ S
          · linarith [hdrift.integral_le_of_mem hx,
              hdrift.integral_le_of_notMem (fun hy ↦ hSxy ⟨hx, hy⟩)]
          · linarith [hdrift.integral_le_of_notMem hx, hdrift.integral_le_add y]
        have hV_ge : 1 + L ≤ V x + V y := by
          by_cases hx : x ∈ S
          · linarith [hdrift.one_le x, hS_lb y (fun hy ↦ hSxy ⟨hx, hy⟩)]
          · linarith [hS_lb x hx, hdrift.one_le y]
        have hb_step : b / 2 ≤ b / (1 + L) * W (x, y) :=
          (mul_one (b / 2)).symm.trans_le ((mul_le_mul_of_nonneg_left ((one_le_div h1L).mpr hV_ge)
            (div_nonneg hdrift.b_nonneg zero_le_two)).trans_eq (by dsimp [W]; ring))
        dsimp [θ, W] at hb_step ⊢; linarith
      have hρ_theta : 1 - (1 - θ) / (1 + c) ≤ ρ := by
        dsimp [ρ, θ, c]; rw [joaDriftRho_def]; exact le_max_right _ _
      have hlin : (1 - ρ) * c ≤ ρ - θ := by
        have h2 : (1 - ρ) * (1 + c) ≤ 1 - θ :=
          (le_div_iff₀ (by positivity)).mp (sub_le_comm.mp hρ_theta)
        rw [mul_one_add] at h2; linarith
      have hW_ge1 : 1 ≤ W (x, y) := by dsimp [W]; linarith [hdrift.one_le x, hdrift.one_le y]
      have hρ_ge_θ : θ ≤ ρ := by nlinarith [mul_nonneg (sub_nonneg.mpr hρ_lt1.le) hc0.le]
      calc ∫ q, joaDriftLyapunov V c q ∂(PBar (x, y)) ≤ ∫ q, (W q + c) ∂(PBar (x, y)) :=
            integral_mono hG_int (hW_int.add (integrable_const c))
              (joaDriftLyapunov_le_add hdrift.one_le hc0.le)
        _ = ∫ q, W q ∂(PBar (x, y)) + c := by
            rw [integral_add hW_int (integrable_const c), integral_const, probReal_univ, one_smul]
        _ ≤ ρ * (W (x, y) + c) := by nlinarith
omit [IsMarkovKernel P] in
/-- Multi-step contraction of `joaDriftLyapunov` under `((PBar ^ n) ∘ₘ ρ₀)`. -/
theorem integral_pow_joaDriftLyapunov_le {ρ₀ : Measure (Ω × Ω)} [IsProbabilityMeasure ρ₀]
    (hV1 : Integrable (fun p : Ω × Ω ↦ V p.1) ρ₀)
    (hV2 : Integrable (fun p : Ω × Ω ↦ V p.2) ρ₀) (n : ℕ) :
    ∫ p, joaDriftLyapunov V (joaDriftC lam b M_S ε) p
        ∂((PBar ^ n : Kernel (Ω × Ω) (Ω × Ω)) ∘ₘ ρ₀) ≤ joaDriftRho lam b M_S L ε ^ n *
        (∫ p, (V p.1 + V p.2) / 2 ∂ρ₀ + joaDriftC lam b M_S ε) := by
  let c := joaDriftC lam b M_S ε; let ρ := joaDriftRho lam b M_S L ε
  have hc0 : 0 ≤ c := zero_le_one.trans (one_le_joaDriftC hε0)
  have hG_int := integrable_driftLyapunov_pow_comp hPBar hc0 hdrift hV1 hV2
  induction n with
  | zero =>
    simp only [pow_zero, Kernel.one_def, Measure.id_comp, one_mul]
    have hW : Integrable (fun p : Ω × Ω ↦ (V p.1 + V p.2) / 2) ρ₀ := (hV1.add hV2).div_const 2
    refine (integral_mono
      (by simpa only [pow_zero, Kernel.one_def, Measure.id_comp] using hG_int 0)
      (hW.add (integrable_const c)) (joaDriftLyapunov_le_add hdrift.one_le hc0)).trans_eq ?_
    simp only [Pi.add_apply, integral_add hW (integrable_const c), integral_const,
      probReal_univ, one_smul]; rfl
  | succ m ih =>
    have hpow : (PBar ^ (m + 1) : Kernel (Ω × Ω) (Ω × Ω)) ∘ₘ ρ₀ =
        PBar ∘ₘ ((PBar ^ m : Kernel (Ω × Ω) (Ω × Ω)) ∘ₘ ρ₀) := by
      rw [add_comm m 1, Kernel.pow_add, pow_one, ← Measure.comp_assoc]
    set μ := (PBar ^ m : Kernel (Ω × Ω) (Ω × Ω)) ∘ₘ ρ₀
    have hG_comp : Integrable (joaDriftLyapunov V c) ((PBar ∘ₖ Kernel.const Unit μ) ()) := by
      rw [← Measure.comp_eq_comp_const_apply, ← hpow]; exact hG_int (m + 1)
    rw [hpow, Measure.comp_eq_comp_const_apply, Kernel.integral_comp hG_comp, Kernel.const_apply]
    calc ∫ p, (∫ q, joaDriftLyapunov V c q ∂(PBar p)) ∂μ
        ≤ ∫ p, ρ * joaDriftLyapunov V c p ∂μ := integral_mono
          (by simpa [Kernel.const_apply] using hG_comp.integral_comp) ((hG_int m).const_mul ρ)
          (integral_joaDriftLyapunov_le hPBar hdiag hdrift hS_ub hS_lb hL hε0 hε1 hmin)
      _ = ρ * ∫ p, joaDriftLyapunov V c p ∂μ := integral_const_mul _ _
      _ ≤ ρ ^ (m + 1) * (∫ p, (V p.1 + V p.2) / 2 ∂ρ₀ + c) := by
          rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left ih (joaDriftRho_pos hε1).le
omit [IsMarkovKernel P] in
/-- **Exponential tail for the hitting time of the diagonal** on `markovChainLaw ρ₀ PBar`
under univariate Foster–Lyapunov drift for `P` and diagonal minorization on `S × S`. -/
theorem markovChainLaw_hittingAfter_diag_gt_le_exp {ρ₀ : Measure (Ω × Ω)}
    [IsProbabilityMeasure ρ₀] (hV1 : Integrable (fun p : Ω × Ω ↦ V p.1) ρ₀)
    (hV2 : Integrable (fun p : Ω × Ω ↦ V p.2) ρ₀) (n : ℕ) :
    (markovChainLaw ρ₀ PBar).real {ω : ℕ → Ω × Ω |
        (n : WithTop ℕ) < hittingAfter (fun t (_ : Unit) ↦ ω t) (Set.diagonal Ω) 0 ()} ≤
      ((∫ p, (V p.1 + V p.2) / 2 ∂ρ₀ + joaDriftC lam b M_S ε) / (1 + joaDriftC lam b M_S ε)) *
        joaDriftRho lam b M_S L ε ^ n := by
  let c := joaDriftC lam b M_S ε
  have hc0 : 0 ≤ c := zero_le_one.trans (one_le_joaDriftC hε0)
  have hc1 : 0 < 1 + c := by linarith
  have hsub : {ω : ℕ → Ω × Ω | (n : WithTop ℕ) <
      hittingAfter (fun t (_ : Unit) ↦ ω t) (Set.diagonal Ω) 0 ()} ⊆
      {ω : ℕ → Ω × Ω | (ω n).1 ≠ (ω n).2} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq, ← not_le, Nat.cast_withTop, hittingAfter_le_iff] at hω
    push Not at hω; simpa [Set.mem_diagonal_iff] using hω n ⟨Nat.zero_le n, le_rfl⟩
  have hle_eval : (markovChainLaw ρ₀ PBar).real {ω : ℕ → Ω × Ω | (n : WithTop ℕ) <
        hittingAfter (fun t (_ : Unit) ↦ ω t) (Set.diagonal Ω) 0 ()} ≤
      ((PBar ^ n : Kernel (Ω × Ω) (Ω × Ω)) ∘ₘ ρ₀).real (Set.diagonal Ω)ᶜ := by
    refine (measureReal_mono hsub).trans_eq ?_
    rw [← Measure.markovChainLaw_map_eval,
      map_measureReal_apply (measurable_pi_apply n) measurableSet_diagonal.compl]; rfl
  set μ := (PBar ^ n : Kernel (Ω × Ω) (Ω × Ω)) ∘ₘ ρ₀
  have hmarkov : (1 + c) * μ.real (Set.diagonal Ω)ᶜ ≤ ∫ p, joaDriftLyapunov V c p ∂μ :=
    (mul_le_mul_of_nonneg_left (measureReal_mono fun p hp ↦ by
      rw [Set.mem_compl_iff, Set.mem_diagonal_iff] at hp
      rw [Set.mem_ofPred_eq, joaDriftLyapunov_of_ne V c hp]
      linarith [hdrift.one_le p.1, hdrift.one_le p.2]) hc1.le).trans
      (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall
        (joaDriftLyapunov_nonneg hdrift.one_le hc0))
        (integrable_driftLyapunov_pow_comp hPBar hc0 hdrift hV1 hV2 n) _)
  refine hle_eval.trans ?_; rw [div_mul_eq_mul_div, le_div_iff₀ hc1, mul_comm _ (1 + c)]
  exact hmarkov.trans ((integral_pow_joaDriftLyapunov_le hPBar hdiag hdrift hS_ub hS_lb hL hε0 hε1
    hmin hV1 hV2 n).trans_eq (mul_comm _ _))
/-- **Exponential meeting-time tail for the canonical JOA coupled chain
(`prop:joa-exponential-tail`)**: under univariate Foster–Lyapunov drift, diagonal minorization on
`S × S`, and `Integrable V π₀`, $\mathbb{P}(\tau > n) \le K \rho^n$ for all $n \in \mathbb{N}$
with explicit $K > 0$ and $\rho \in (0, 1)$. -/
theorem joaChainMeasure_meetingTime_gt_le_exp {π₀ : Measure Ω} [IsProbabilityMeasure π₀]
    (hπ₀ : Integrable V π₀) (n : ℕ) :
    let ρ₀ := (P ∘ₘ π₀).prod π₀; let c := joaDriftC lam b M_S ε
    let ρ := joaDriftRho lam b M_S L ε; (joaChainMeasure π₀ P PBar).real
        {q : Ω × (ℕ → Ω × Ω) | (n : WithTop ℕ) < joaMeetingTime (joaChainY q) (joaChainZ q)} ≤
      (((∫ p, (V p.1 + V p.2) / 2 ∂ρ₀ + c) / (1 + c)) / ρ) * ρ ^ n := by
  let ρ₀ := (P ∘ₘ π₀).prod π₀; let c := joaDriftC lam b M_S ε; let ρ := joaDriftRho lam b M_S L ε
  have hρ_pos : 0 < ρ := joaDriftRho_pos hε1
  have hρ_lt1 : ρ < 1 := joaDriftRho_lt_one hdrift.lam_lt_one hdrift.b_nonneg hL hε0
  have hc0 : 0 ≤ c := zero_le_one.trans (one_le_joaDriftC hε0)
  have hc1 : 0 < 1 + c := by linarith
  have hV1 : Integrable (fun p : Ω × Ω ↦ V p.1) ρ₀ :=
    (integrable_comp_of_drift hdrift hπ₀).comp_fst π₀
  have hV2 : Integrable (fun p : Ω × Ω ↦ V p.2) ρ₀ := hπ₀.comp_snd (P ∘ₘ π₀)
  have hW_ge1 : 1 ≤ ∫ p, (V p.1 + V p.2) / 2 ∂ρ₀ := by
    simpa [probReal_univ] using integral_mono (integrable_const 1) ((hV1.add hV2).div_const 2)
      fun p ↦ by dsimp; linarith [hdrift.one_le p.1, hdrift.one_le p.2]
  cases n with
  | zero =>
    refine measureReal_le_one.trans ?_; rw [pow_zero, mul_one]
    exact ((one_le_div hc1).mpr (by linarith)).trans
      (le_div_self (by positivity) hρ_pos hρ_lt1.le)
  | succ m =>
    have hset : {q : Ω × (ℕ → Ω × Ω) | ((m + 1 : ℕ) : WithTop ℕ) <
          joaMeetingTime (joaChainY q) (joaChainZ q)} =
        Prod.snd ⁻¹' {ω : ℕ → Ω × Ω | (m : WithTop ℕ) <
          hittingAfter (fun t (_ : Unit) ↦ ω t) (Set.diagonal Ω) 0 ()} := by
      ext q; simp only [Set.mem_preimage, Set.mem_ofPred_eq, joaMeetingTime_joaChain_eq q]
      rw [← not_le, ← not_le]; refine not_congr ?_
      cases hittingAfter (fun t (_ : Unit) ↦ q.2 t) (Set.diagonal Ω) 0 () with
      | top => simp
      | coe k => rw [one_add_some_eq_coe]; simp only [Nat.cast_withTop, WithTop.coe_le_coe]; omega
    rw [hset, ← map_measureReal_apply measurable_snd,
      (hasLaw_snd_joaChainMeasure π₀ P PBar).map_eq]
    · refine (markovChainLaw_hittingAfter_diag_gt_le_exp hPBar hdiag hdrift hS_ub hS_lb hL hε0
        hε1 hmin hV1 hV2 m).trans_eq ?_
      change ((∫ p, (V p.1 + V p.2) / 2 ∂ρ₀ + c) / (1 + c)) * ρ ^ m =
        (((∫ p, (V p.1 + V p.2) / 2 ∂ρ₀ + c) / (1 + c)) / ρ) * ρ ^ (m + 1)
      rw [pow_succ', ← mul_assoc, div_mul_cancel₀ _ hρ_pos.ne']
    · rw [show {ω : ℕ → Ω × Ω | (m : WithTop ℕ) <
          hittingAfter (fun t (_ : Unit) ↦ ω t) (Set.diagonal Ω) 0 ()} =
          ⋂ t ∈ Finset.Iic m, {ω : ℕ → Ω × Ω | (ω t).1 ≠ (ω t).2} from by
        ext ω; rw [Set.mem_ofPred_eq, ← not_le, Nat.cast_withTop, hittingAfter_le_iff]
        push Not; simp [Set.mem_diagonal_iff, Finset.mem_Iic]]
      exact Finset.measurableSet_biInter _ fun t _ ↦ (measurableSet_eq_fun
        (measurable_fst.comp (measurable_pi_apply t))
        (measurable_snd.comp (measurable_pi_apply t))).compl
/-- Combined $L^l$-integrability and unbiasedness of `joaEstimator` on `joaChainMeasure`
from univariate Foster–Lyapunov drift, diagonal minorization on `S × S`, and invariance of `π`
for bounded strongly measurable `f : Ω → E`. -/
theorem integral_joaEstimator_of_drift_minorization
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {π₀ π : Measure Ω} [IsProbabilityMeasure π₀] [IsProbabilityMeasure π]
    (hπ : P.Invariant π) (hπ₀ : Integrable V π₀) (hπ_V : Integrable V π)
    {f : Ω → E} (hf : StronglyMeasurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    (k : ℕ) {l : ℝ} (hl : 1 ≤ l) :
    MemLp (fun q ↦ joaEstimator f k (joaMeetingTime (joaChainY q) (joaChainZ q))
        (joaChainY q) (joaChainZ q)) (ENNReal.ofReal l) (joaChainMeasure π₀ P PBar) ∧
    ∫ q, joaEstimator f k (joaMeetingTime (joaChainY q) (joaChainZ q))
        (joaChainY q) (joaChainZ q) ∂(joaChainMeasure π₀ P PBar) = ∫ x, f x ∂π := by
  let P_law := joaChainMeasure π₀ P PBar; let p := l + 1
  have hlp : l < p := by dsimp [p]; linarith
  have hp0 : 0 < p := by dsimp [p]; linarith
  have hτ_meas : ∀ i : ℕ, 1 ≤ i →
      MeasurableSet {q | (i : WithTop ℕ) < joaMeetingTime (joaChainY q) (joaChainZ q)} :=
    fun i _ ↦ measurableSet_coe_lt_joaMeetingTime (Y := fun t q ↦ joaChainY q t)
      (Z := fun t q ↦ joaChainZ q t) (measurable_joaChainY (Ω := Ω))
      (measurable_joaChainZ (Ω := Ω)) i
  have hfb : ∀ t, MemLp f (ENNReal.ofReal p) ((P ^ t : Kernel Ω Ω) ∘ₘ π₀) := fun t ↦
    MemLp.of_bound (p := ENNReal.ofReal p) (μ := ((P ^ t : Kernel Ω Ω) ∘ₘ π₀))
      hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  have hYlp : ∀ t, MemLp (fun q ↦ f (joaChainY q t)) (ENNReal.ofReal p) P_law :=
    fun t ↦ (hasLaw_joaChainY π₀ P PBar hPBar t).memLp_fun_comp (hfb t)
  have hZlp : ∀ t, MemLp (fun q ↦ f (joaChainZ q t)) (ENNReal.ofReal p) P_law :=
    fun t ↦ (hasLaw_joaChainZ π₀ P PBar hPBar t).memLp_fun_comp (hfb t)
  have hbd : ∀ {X : ℕ → Ω × (ℕ → Ω × Ω) → Ω},
      (∀ t, MemLp (fun q ↦ f (X t q)) (ENNReal.ofReal p) P_law) →
      ∀ t, ∫ q, ‖f (X t q)‖ ^ p ∂P_law ≤ C ^ p := fun hX t ↦ by
    have hXi := (hX t).integrable_norm_rpow (by simp [hp0]) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at hXi
    exact (integral_mono hXi (integrable_const _) fun q ↦
      Real.rpow_le_rpow (norm_nonneg _) (hC _) hp0.le).trans_eq (by simp [probReal_univ])
  have ⟨hL1_eLp, hLl⟩ := tendsto_eLpNorm_joaTruncEstimator_of_expTail hτ_meas hYlp hZlp
    (hbd hYlp) (hbd hZlp) k hl hlp (joaDriftRho_pos hε1).le
    (joaDriftRho_lt_one hdrift.lam_lt_one hdrift.b_nonneg hL hε0)
    (joaChainMeasure_meetingTime_gt_le_exp hPBar hdiag hdrift hS_ub hS_lb hL hε0 hε1 hmin hπ₀)
  have h1le_l : (1 : ℝ≥0∞) ≤ ENNReal.ofReal l := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hl
  have hlim0 : Tendsto (fun n ↦ 2 * ((∫ q, (V q.1 + V q.2) / 2 ∂(π₀.prod π) +
      joaDriftC lam b M_S ε) / (1 + joaDriftC lam b M_S ε)) *
      joaDriftRho lam b M_S L ε ^ n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one
      (joaDriftRho_pos hε1).le (joaDriftRho_lt_one hdrift.lam_lt_one hdrift.b_nonneg hL hε0))
  have htv : Tendsto (fun n ↦ tvDist ((P ^ n : Kernel Ω Ω) ∘ₘ π₀) π) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
      (fun _ ↦ tvDist_nonneg) fun n ↦ ?_
    conv_lhs => rw [← hπ.pow_comp n]
    have hc := Kernel.tvDist_pow_comp_le_of_isCoupling P hPBar (isCoupling_prod π₀ π) n
    have hsub : {ω : ℕ → Ω × Ω | ∀ k ≤ n, (ω k).1 ≠ (ω k).2} ⊆ {ω : ℕ → Ω × Ω | (n : WithTop ℕ) <
          hittingAfter (fun t (_ : Unit) ↦ ω t) (Set.diagonal Ω) 0 ()} := fun ω hω ↦ by
      rw [Set.mem_ofPred_eq, ← not_le, Nat.cast_withTop, hittingAfter_le_iff]
      rintro ⟨t, ⟨_, htn⟩, ht⟩; exact hω t htn (Set.mem_diagonal_iff.mp ht)
    linarith [(measureReal_mono hsub).trans (markovChainLaw_hittingAfter_diag_gt_le_exp hPBar
      hdiag hdrift hS_ub hS_lb hL hε0 hε1 hmin (hπ₀.comp_fst π) (hπ_V.comp_snd π₀) n)]
  refine ⟨hLl, integral_joaEstimator_eq_of_tendsto_tvDist
    (ae_faithful_joaChainMeasure π₀ P PBar hdiag) hf hC
    (hasLaw_joaChainY π₀ P PBar hPBar) (hasLaw_joaChainZ π₀ P PBar hPBar)
    (fun n ↦ memLp_one_iff_integrable.mp (memLp_joaTruncEstimator k hτ_meas
      (h1le_l.trans (ENNReal.ofReal_le_ofReal hlp.le)) hYlp hZlp n))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1_eLp (fun _ ↦ bot_le) fun _ ↦
      eLpNorm_le_eLpNorm_of_exponent_le h1le_l) htv⟩
end DriftTheorems

/-- Specialization of `integral_joaEstimator_of_drift_minorization` to
`Kernel.smallSetCouplingKernel`. -/
theorem integral_joaEstimator_of_smallSetCouplingKernel [MeasurableEq Ω]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Kernel Ω Ω} [IsMarkovKernel P] {S : Set Ω} (hS : MeasurableSet S) (hSne : S.Nonempty)
    {V : Ω → ℝ} {lam b M_S L ε : ℝ} {ν : Measure Ω} [IsProbabilityMeasure ν]
    (hdrift : SatisfiesUnivariateDrift P S V lam b)
    (hS_ub : ∀ x ∈ S, V x ≤ M_S) (hS_lb : ∀ x ∉ S, L ≤ V x) (hL : b / (1 - lam) - 1 < L)
    (hε0 : 0 < ε) (hmin : IsSmallSetDoeblinMinorized P S ε ν) {π₀ π : Measure Ω}
    [IsProbabilityMeasure π₀] [IsProbabilityMeasure π] (hπ : P.Invariant π)
    (hπ₀ : Integrable V π₀) (hπ_V : Integrable V π) {f : Ω → E} (hf : StronglyMeasurable f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (k : ℕ) {l : ℝ} (hl : 1 ≤ l) :
    let PBar := Kernel.smallSetCouplingKernel P S hS ε ν hmin
    have : IsMarkovKernel PBar := Kernel.isMarkovKernel_smallSetCouplingKernel P S hS ε ν hmin
    MemLp (fun q ↦ joaEstimator f k (joaMeetingTime (joaChainY q) (joaChainZ q))
        (joaChainY q) (joaChainZ q)) (ENNReal.ofReal l) (joaChainMeasure π₀ P PBar) ∧
    ∫ q, joaEstimator f k (joaMeetingTime (joaChainY q) (joaChainZ q))
        (joaChainY q) (joaChainZ q) ∂(joaChainMeasure π₀ P PBar) = ∫ x, f x ∂π := by
  let PBar := Kernel.smallSetCouplingKernel P S hS ε ν hmin
  have : IsMarkovKernel PBar := Kernel.isMarkovKernel_smallSetCouplingKernel P S hS ε ν hmin
  have hε1 : ε ≤ 1 := hmin.eps_le_one hSne
  refine integral_joaEstimator_of_drift_minorization
    (Kernel.isCoupling_smallSetCouplingKernel_apply P S hS ε ν hmin) (fun x ↦ ?_) hdrift hS_ub
    hS_lb hL hε0 hε1 (fun x hx y hy ↦ ?_) hπ hπ₀ hπ_V hf hC k hl
  · rw [Kernel.smallSetCouplingKernel_apply_diag, (P x).measurePreserving_diagonal.map_eq,
      Measure.diagonalCoupling_apply (P x) measurableSet_diagonal.compl]; simp
  · have hcompl := Kernel.smallSetCouplingKernel_compl_diagonal_le_of_mem P S hS ε ν hmin hx hy
    have hsum := measure_add_measure_compl measurableSet_diagonal (μ := PBar (x, y))
    rw [measure_univ, ← show ENNReal.ofReal ε + ENNReal.ofReal (1 - ε) = 1 from by
      rw [← ENNReal.ofReal_add hε0.le (sub_nonneg.mpr hε1), add_sub_cancel, ENNReal.ofReal_one]]
      at hsum
    exact ENNReal.le_of_add_le_add_right (measure_ne_top _ _) (by rw [hsum]; gcongr)
end ExponentialTail

/-! ### 6. Concrete Non-Vacuous 3-State Witnesses -/

section Witnesses
private def joaWitnessMatrix : Matrix (Fin 3) (Fin 3) ℝ≥0 := Matrix.of fun i j ↦
    if i.val = 2 then (if j.val = 0 then 0 else if j.val = 1 then 3 / 4 else 1 / 4)
    else (if j.val = 0 then 1 / 2 else if j.val = 1 then 1 / 3 else 1 / 6)
private lemma joaWitnessMatrix_mem : joaWitnessMatrix ∈ Matrix.rowStochastic ℝ≥0 (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]; exact ⟨fun _ _ ↦ zero_le, fun i ↦ by
    fin_cases i <;> simp [joaWitnessMatrix, Fin.sum_univ_three] <;> norm_num⟩
/-- Concrete 3-state ergodic Markov kernel witnessing drift, minorization, and unbiasedness. -/
def joaWitnessKernel : Kernel (Fin 3) (Fin 3) :=
  Matrix.rowStochastic.toKernel ⟨joaWitnessMatrix, joaWitnessMatrix_mem⟩
instance instIsMarkovKernelJoaWitnessKernel : IsMarkovKernel joaWitnessKernel := by
  rw [joaWitnessKernel]; infer_instance
private lemma joaWitnessKernel_apply (i j : Fin 3) :
    joaWitnessKernel i {j} = (joaWitnessMatrix i j : ℝ≥0∞) := by
  rw [joaWitnessKernel, Matrix.rowStochastic.toKernel_apply_singleton]
private lemma joaWitnessKernel_real (i j : Fin 3) : (joaWitnessKernel i {j}).toReal =
      if i.val = 2 then (if j.val = 0 then 0 else if j.val = 1 then 3 / 4 else 1 / 4)
      else (if j.val = 0 then 1 / 2 else if j.val = 1 then 1 / 3 else 1 / 6) := by
  fin_cases i <;> fin_cases j <;> simp [joaWitnessKernel_apply, joaWitnessMatrix]
/-- Stationary probability measure $(9/22, 9/22, 4/22)$ for `joaWitnessKernel`. -/
def joaWitnessStatMeasure : Measure (Fin 3) := (((9 : ℝ≥0) / 22 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0 +
    (((9 : ℝ≥0) / 22 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 1 +
    (((4 : ℝ≥0) / 22 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 2
instance instIsProbabilityMeasureJoaWitnessStatMeasure :
    IsProbabilityMeasure joaWitnessStatMeasure := ⟨by
  simp only [joaWitnessStatMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]; norm_cast; norm_num⟩
/-- Invariance of `joaWitnessStatMeasure` under `joaWitnessKernel`. -/
theorem invariant_joaWitnessKernel : joaWitnessKernel.Invariant joaWitnessStatMeasure := by
  refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton b) joaWitnessKernel.aemeasurable]
  simp only [joaWitnessStatMeasure, lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac, smul_eq_mul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    joaWitnessKernel_apply, Measure.dirac_apply' _ (measurableSet_singleton b)]
  fin_cases b <;> (simp [joaWitnessMatrix, Set.indicator_of_mem, Set.indicator_of_notMem,
    -ENNReal.coe_div, -ENNReal.coe_inv, -ENNReal.coe_ofNat]; norm_cast; norm_num)
/-- Foster–Lyapunov drift function `V(0) = V(1) = 1`, `V(2) = 4` for `joaWitnessKernel`. -/
def joaWitnessLyap : Fin 3 → ℝ | 0 => 1 | 1 => 1 | 2 => 4
/-- Small sublevel set `{0, 1}` for `joaWitnessKernel`. -/
def joaWitnessSmallSet : Set (Fin 3) := {x | joaWitnessLyap x ≤ 2}
/-- Foster–Lyapunov drift certificate for `joaWitnessKernel` on `joaWitnessSmallSet`. -/
theorem joaWitness_drift :
    SatisfiesUnivariateDrift joaWitnessKernel joaWitnessSmallSet joaWitnessLyap (1 / 2) 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, measurable_of_finite _,
    fun x ↦ by fin_cases x <;> norm_num [joaWitnessLyap], fun _ ↦ Integrable.of_finite, ?_, ?_⟩
  all_goals intro x hx; rw [integral_fintype Integrable.of_finite]
  all_goals simp only [joaWitnessSmallSet, Set.mem_ofPred_eq, joaWitnessLyap, Fin.sum_univ_three,
    Measure.real_def, smul_eq_mul, joaWitnessKernel_real] at hx ⊢
  · fin_cases x <;> [norm_num; norm_num; norm_num at hx]
  · fin_cases x <;> [simp at hx; simp at hx; norm_num]
/-- Small-set Doeblin minorization for `joaWitnessKernel` with `ε = 1/2` and `dirac 0`. -/
theorem joaWitness_minorized :
    IsSmallSetDoeblinMinorized joaWitnessKernel joaWitnessSmallSet (1 / 2) (Measure.dirac 0) := by
  rw [isSmallSetDoeblinMinorized_iff]; refine ⟨by norm_num, inferInstance, fun x hx A hA ↦ ?_⟩
  by_cases h0 : (0 : Fin 3) ∈ A
  · rw [Measure.dirac_apply' _ hA, Set.indicator_of_mem h0, Pi.one_apply, mul_one]
    refine le_trans ?_ (measure_mono (Set.singleton_subset_iff.mpr h0))
    fin_cases x <;> simp only [joaWitnessSmallSet, Set.mem_ofPred_eq, joaWitnessLyap] at hx
    · simp [joaWitnessKernel_apply, joaWitnessMatrix]
    · simp [joaWitnessKernel_apply, joaWitnessMatrix]
    · norm_num at hx
  · simp [Measure.dirac_apply' _ hA, h0]
/-- Small-set maximal coupling kernel for `joaWitnessKernel` on `joaWitnessSmallSet`. -/
def joaWitnessCoupling : Kernel (Fin 3 × Fin 3) (Fin 3 × Fin 3) :=
  Kernel.smallSetCouplingKernel joaWitnessKernel joaWitnessSmallSet MeasurableSet.of_discrete
    (1 / 2) (Measure.dirac 0) joaWitness_minorized
instance instIsMarkovKernelJoaWitnessCoupling : IsMarkovKernel joaWitnessCoupling :=
  Kernel.isMarkovKernel_smallSetCouplingKernel joaWitnessKernel joaWitnessSmallSet
    MeasurableSet.of_discrete (1 / 2) (Measure.dirac 0) joaWitness_minorized
private lemma joaWitness_ub (x : Fin 3) (hx : x ∈ joaWitnessSmallSet) : joaWitnessLyap x ≤ 2 := hx
private lemma joaWitness_lb (x : Fin 3) (hx : x ∉ joaWitnessSmallSet) : 2 ≤ joaWitnessLyap x := by
  fin_cases x <;> simp only [joaWitnessSmallSet, Set.mem_ofPred_eq, joaWitnessLyap] at hx ⊢ <;>
    [linarith; linarith; norm_num]
/-- Concrete real-valued unbiased JOA witness on `Fin 3` starting outside the small set at `2`,
with `L^2` integrability and exact target expectation `17 / 22`. -/
theorem joaWitness_unbiased_real (k : ℕ) :
    let f : Fin 3 → ℝ := fun i ↦ (i : ℝ)
    MemLp (fun q ↦ joaEstimator f k (joaMeetingTime (joaChainY q) (joaChainZ q))
        (joaChainY q) (joaChainZ q)) (ENNReal.ofReal 2)
      (joaChainMeasure (Measure.dirac 2) joaWitnessKernel joaWitnessCoupling) ∧
    ∫ q, joaEstimator f k (joaMeetingTime (joaChainY q) (joaChainZ q)) (joaChainY q) (joaChainZ q)
        ∂(joaChainMeasure (Measure.dirac 2) joaWitnessKernel joaWitnessCoupling) = 17 / 22 := by
  have hres := integral_joaEstimator_of_smallSetCouplingKernel (π₀ := Measure.dirac 2)
    MeasurableSet.of_discrete ⟨0, by simp [joaWitnessSmallSet, joaWitnessLyap]⟩
    joaWitness_drift joaWitness_ub joaWitness_lb
    (by norm_num : (1 : ℝ) / (1 - 1 / 2) - 1 < 2) (by norm_num) joaWitness_minorized
    invariant_joaWitnessKernel Integrable.of_finite Integrable.of_finite
    (f := fun i : Fin 3 ↦ (i : ℝ)) (measurable_of_finite _).stronglyMeasurable (C := 2)
    (fun x ↦ by fin_cases x <;> norm_num) k (l := 2) (by norm_num)
  refine ⟨hres.1, hres.2.trans ?_⟩; rw [integral_fintype Integrable.of_finite]
  simp only [joaWitnessStatMeasure, Measure.real_def, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
    Measure.dirac_apply' _ (measurableSet_singleton _)]; norm_num
/-- Vector-valued unbiased JOA witness into `Fin 2 → ℝ` on `Fin 3`. -/
theorem joaWitness_unbiased_vec (k : ℕ) (f : Fin 3 → Fin 2 → ℝ) :
    MemLp (fun q ↦ joaEstimator f k (joaMeetingTime (joaChainY q) (joaChainZ q))
        (joaChainY q) (joaChainZ q)) (ENNReal.ofReal 2)
      (joaChainMeasure (Measure.dirac 2) joaWitnessKernel joaWitnessCoupling) ∧
    ∫ q, joaEstimator f k (joaMeetingTime (joaChainY q) (joaChainZ q)) (joaChainY q) (joaChainZ q)
        ∂(joaChainMeasure (Measure.dirac 2) joaWitnessKernel joaWitnessCoupling) =
      ∫ x, f x ∂joaWitnessStatMeasure :=
  integral_joaEstimator_of_smallSetCouplingKernel (π₀ := Measure.dirac 2)
    MeasurableSet.of_discrete ⟨0, by simp [joaWitnessSmallSet, joaWitnessLyap]⟩
    joaWitness_drift joaWitness_ub joaWitness_lb
    (by norm_num : (1 : ℝ) / (1 - 1 / 2) - 1 < 2) (by norm_num) joaWitness_minorized
    invariant_joaWitnessKernel Integrable.of_finite Integrable.of_finite
    (measurable_of_finite _).stronglyMeasurable (C := ∑ x : Fin 3, ‖f x‖)
    (fun x ↦ Finset.single_le_sum (fun y _ ↦ norm_nonneg (f y)) (Finset.mem_univ x))
    k (l := 2) (by norm_num)
end Witnesses
end ProbabilityTheory
