module

public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Stochastic Gradient Descent under the Łojasiewicz Inequality

Single-point convergence of bounded discrete-time stochastic gradient trajectories under the
compact-set Łojasiewicz gradient inequality and power-weighted unit-window noise attenuation along
cumulative algorithmic clocks, together with `μ = 2` verification for symmetric quadratic
potentials, measure-space eventwise corollaries, and step-noise index-alignment sharpness witnesses.

## Main declarations

* `ProbabilityTheory.stepClockHorizon`,
  `ProbabilityTheory.stepClock_sub_le_iff_le_stepClockHorizon`: step-clock horizon `ã(n, T)` and
  its order equivalence with `stepClock` increments.
* `ProbabilityTheory.eventually_norm_sum_smul_le_stepClock_rpow_neg`,
  `ProbabilityTheory.exists_eventually_norm_sum_stepClock_rpow_le_of_tendsto`: summation-by-parts
  unit-window noise decay and Cauchy/convergence criteria.
* `ProbabilityTheory.SatisfiesLojasiewiczOn`,
  `ProbabilityTheory.satisfiesLojasiewiczOn_quadratic_of_isSymm`: compact-set Łojasiewicz gradient
  condition and `μ = 2` verification for symmetric quadratic potentials.
* `ProbabilityTheory.tendsto_and_grad_eq_zero_of_lojasiewicz_gradient`,
  `ProbabilityTheory.ae_exists_tendsto_and_grad_eq_zero_of_lojasiewicz_gradient`: discrete and
  almost-everywhere Łojasiewicz stochastic gradient convergence in proper real Hilbert spaces.
* `ProbabilityTheory.exists_shifted_step_lojasiewicz_quadratic_not_tendsto`: sharpness witness for
  step-noise index alignment on `EuclideanSpace ℝ (Fin 1)`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped NNReal ENNReal Topology InnerProductSpace Matrix

namespace ProbabilityTheory

/-! ### Step-clock horizon -/

/-- Step-clock horizon `ã(n, T)` associated with `a : ℕ → ℝ`, starting index `n : ℕ`, and window
length `T : ℝ`: when `0 < T` and `∃ m ≥ n, T < stepClock a m - stepClock a n`, this is one less
than the least such `m`; otherwise `n`. -/
noncomputable def stepClockHorizon (a : ℕ → ℝ) (n : ℕ) (T : ℝ) : ℕ := by
  classical
  exact if h : 0 < T ∧ ∃ m ≥ n, T < stepClock a m - stepClock a n then Nat.find h.2 - 1 else n

/-- Definitional characterization of `ProbabilityTheory.stepClockHorizon` via `Nat.find`. -/
lemma stepClockHorizon_def (a : ℕ → ℝ) (n : ℕ) (T : ℝ) : stepClockHorizon a n T =
    (by
      classical
      exact if h : 0 < T ∧ ∃ m ≥ n, T < stepClock a m - stepClock a n then
        Nat.find h.2 - 1 else n) := by rfl

@[simp, grind =]
lemma stepClockHorizon_of_nonpos {a : ℕ → ℝ} {n : ℕ} {T : ℝ} (hT : T ≤ 0) :
    stepClockHorizon a n T = n := by
  classical rw [stepClockHorizon_def, dite_eq_right_iff]; exact fun h ↦ (not_lt_of_ge hT h.1).elim

@[simp high, grind =]
lemma stepClockHorizon_zero (a : ℕ → ℝ) (n : ℕ) : stepClockHorizon a n 0 = n :=
  stepClockHorizon_of_nonpos le_rfl

/-- The step-clock horizon `stepClockHorizon a n T` is always at least `n`. -/
lemma le_stepClockHorizon (a : ℕ → ℝ) (n : ℕ) (T : ℝ) : n ≤ stepClockHorizon a n T := by
  classical rw [stepClockHorizon_def]; split_ifs with h
  · obtain ⟨hn_le, hT_lt⟩ := Nat.find_spec h.2
    refine Nat.le_sub_one_of_lt (lt_of_le_of_ne hn_le fun heq ↦ ?_)
    rw [← heq, sub_self] at hT_lt; exact lt_irrefl 0 (h.1.trans hT_lt)
  · exact le_rfl

private lemma exists_stepClock_sub_gt {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (ha_div : ¬ Summable a)
    (n : ℕ) {T : ℝ} : ∃ m ≥ n, T < stepClock a m - stepClock a n := by
  have htop := (tendsto_stepClock_atTop_iff_not_summable ha).mpr ha_div
  obtain ⟨m, hm_ge, hm_gt⟩ :=
    ((eventually_ge_atTop n).and (htop.eventually_gt_atTop (stepClock a n + T))).exists
  exact ⟨m, hm_ge, by linarith⟩

/-- For any `T > 0`, `stepClock a (stepClockHorizon a n T) - stepClock a n ≤ T`. -/
theorem stepClock_stepClockHorizon_sub_le {a : ℕ → ℝ} (n : ℕ) {T : ℝ} (hT : 0 < T) :
    stepClock a (stepClockHorizon a n T) - stepClock a n ≤ T := by
  classical rw [stepClockHorizon_def]; split_ifs with h
  · obtain ⟨hn_le, hT_lt⟩ := Nat.find_spec h.2
    have hlt_n : n < Nat.find h.2 := lt_of_le_of_ne hn_le fun heq ↦ by
      rw [← heq, sub_self] at hT_lt; exact lt_irrefl 0 (hT.trans hT_lt)
    have hmin := Nat.find_min h.2 (Nat.sub_one_lt (Nat.ne_of_gt (Nat.zero_lt_of_lt hlt_n)))
    push Not at hmin; exact hmin (Nat.le_sub_one_of_lt hlt_n)
  · rw [sub_self]; exact hT.le

/-- For nonnegative non-summable `a` and `T > 0`, stepping one index past `stepClockHorizon a n T`
strictly exceeds the clock increment `T`. -/
theorem lt_stepClock_stepClockHorizon_succ {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (ha_div : ¬ Summable a) (n : ℕ) {T : ℝ} (hT : 0 < T) :
    T < stepClock a (stepClockHorizon a n T + 1) - stepClock a n := by
  classical have hex := exists_stepClock_sub_gt ha ha_div n (T := T)
  rw [stepClockHorizon_def]; split_ifs with h
  · obtain ⟨hn_le, hT_lt⟩ := Nat.find_spec h.2
    have hlt_n : n < Nat.find h.2 := lt_of_le_of_ne hn_le fun heq ↦ by
      rw [← heq, sub_self] at hT_lt; exact lt_irrefl 0 (hT.trans hT_lt)
    rwa [Nat.sub_add_cancel (Nat.zero_lt_of_lt hlt_n)]
  · exact (h ⟨hT, hex⟩).elim

/-- Order characterization of `ProbabilityTheory.stepClockHorizon`: when `a` is nonnegative and not
summable and `T > 0`, `stepClock a k - stepClock a n ≤ T ↔ k ≤ stepClockHorizon a n T`. -/
theorem stepClock_sub_le_iff_le_stepClockHorizon {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (ha_div : ¬ Summable a) {n k : ℕ} {T : ℝ} (hT : 0 < T) :
    stepClock a k - stepClock a n ≤ T ↔ k ≤ stepClockHorizon a n T := by
  have hmono := stepClock_mono ha
  refine ⟨fun hle ↦ by_contra fun hk_gt ↦ ?_, fun hk_le ↦ ?_⟩
  · push Not at hk_gt; linarith [lt_stepClock_stepClockHorizon_succ ha ha_div n hT, hmono hk_gt]
  · linarith [stepClock_stepClockHorizon_sub_le (a := a) n hT, hmono hk_le]

/-! ### Summation-by-parts unit-window noise decay -/

private lemma add_sum_Ico_sub_succ (w : ℕ → ℝ) {n k : ℕ} (hnk : n ≤ k) :
    w k + ∑ i ∈ Finset.Ico n k, (w i - w (i + 1)) = w n := by
  induction k, hnk using Nat.le_induction with
  | base => simp
  | succ m hnm ih => rw [Finset.sum_Ico_succ_top hnm]; linarith

private lemma sum_Ico_sub_succ (w : ℕ → ℝ) {n k : ℕ} (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ico n k, (w i - w (i + 1)) = w n - w k := by linarith [add_sum_Ico_sub_succ w hnk]

private lemma sum_Ico_succ_sub (w : ℕ → ℝ) {n k : ℕ} (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ico n k, (w (i + 1) - w i) = w k - w n := by
  have h := sum_Ico_sub_succ (fun i ↦ -w i) hnk
  have hc : ∑ i ∈ Finset.Ico n k, (-w i - -w (i + 1)) = ∑ i ∈ Finset.Ico n k, (w (i + 1) - w i) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma sum_range_sub_succ (w : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, (w i - w (i + 1)) = w 0 - w N := by
  induction N with | zero => simp | succ _ ih => rw [Finset.sum_range_succ, ih]; ring

section WeightedWindowNoise

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `∑ i ∈ range m, (a i * stepClock a i ^ r) • β i` is Cauchy in `E`, then the unit-window sums
over `[n, k]` for `n ≤ k < stepClockHorizon a n 1` are eventually uniformly bounded in norm. -/
theorem exists_eventually_norm_sum_stepClock_rpow_le_of_cauchySeq {a : ℕ → ℝ} {r : ℝ} {β : ℕ → E}
    (hc : CauchySeq (fun m ↦ ∑ i ∈ Finset.range m, (a i * stepClock a i ^ r) • β i)) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ∀ k, n ≤ k → k < stepClockHorizon a n 1 →
      ‖∑ i ∈ Finset.Ico n (k + 1), (a i * stepClock a i ^ r) • β i‖ ≤ B := by
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc 1 zero_lt_one
  refine ⟨1, eventually_atTop.mpr ⟨N, fun n hn k hnk _ ↦ ?_⟩⟩
  rw [show ∑ i ∈ Finset.Ico n (k + 1), (a i * stepClock a i ^ r) • β i =
      (∑ i ∈ Finset.range (k + 1), (a i * stepClock a i ^ r) • β i) -
        ∑ i ∈ Finset.range n, (a i * stepClock a i ^ r) • β i by
    rw [← Finset.sum_range_add_sum_Ico _ (h := Nat.le_succ_of_le hnk), add_sub_cancel_left],
    ← dist_eq_norm]
  exact (hN (k + 1) (hn.trans (Nat.le_succ_of_le hnk)) n hn).le

/-- If `∑ i ∈ range m, (a i * stepClock a i ^ r) • β i` converges in `E`, then the unit-window sums
over `[n, k]` for `n ≤ k < stepClockHorizon a n 1` are eventually uniformly bounded in norm. -/
theorem exists_eventually_norm_sum_stepClock_rpow_le_of_tendsto {a : ℕ → ℝ} {r : ℝ} {β : ℕ → E}
    {s : E}
    (ht : Tendsto (fun m ↦ ∑ i ∈ Finset.range m, (a i * stepClock a i ^ r) • β i) atTop (𝓝 s)) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ∀ k, n ≤ k → k < stepClockHorizon a n 1 →
      ‖∑ i ∈ Finset.Ico n (k + 1), (a i * stepClock a i ^ r) • β i‖ ≤ B :=
  exists_eventually_norm_sum_stepClock_rpow_le_of_cauchySeq ht.cauchySeq

/-- If `‖(a i * stepClock a i ^ r) • β i‖` is summable, all weighted unit-window sums are
bounded. -/
theorem exists_eventually_norm_sum_stepClock_rpow_le_of_summable_norm {a : ℕ → ℝ} {r : ℝ}
    {β : ℕ → E} (hs : Summable fun i ↦ ‖(a i * stepClock a i ^ r) • β i‖) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ∀ k, n ≤ k → k < stepClockHorizon a n 1 →
      ‖∑ i ∈ Finset.Ico n (k + 1), (a i * stepClock a i ^ r) • β i‖ ≤ B :=
  ⟨∑' i, ‖(a i * stepClock a i ^ r) • β i‖, Eventually.of_forall fun _ _ _ _ ↦
    (norm_sum_le _ _).trans (hs.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)⟩

private lemma sum_Ico_smul_sub_eq_abel {w : ℕ → ℝ} {S : ℕ → E} {n k : ℕ} (hSn : S n = 0)
    (hnk : n ≤ k) : ∑ i ∈ Finset.Ico n k, w i • (S (i + 1) - S i) =
      w k • S k + ∑ i ∈ Finset.Ico n k, (w i - w (i + 1)) • S (i + 1) := by
  induction k, hnk using Nat.le_induction with
  | base => simp [hSn]
  | succ m hnm ih =>
    rw [Finset.sum_Ico_succ_top hnm, Finset.sum_Ico_succ_top hnm, ih, smul_sub, sub_smul]; abel

/-- Summation-by-parts unit-window noise bound: if `a` is positive and non-summable, `0 ≤ r`, and
the `stepClock a ^ r`-weighted partial sums over `[n, k]` (`n ≤ k < stepClockHorizon a n 1`) are
eventually bounded by `B`, then there exists `C ≥ 0` such that eventually in `n`, every unweighted
window sum `∑ i ∈ Finset.Ico n k, a i • β i` with `k ≥ n` and `stepClock a k - stepClock a n ≤ 1`
has norm at most `C * stepClock a n ^ (-r)`. -/
theorem eventually_norm_sum_smul_le_stepClock_rpow_neg {a : ℕ → ℝ} (ha_pos : ∀ i, 0 < a i)
    (ha_div : ¬ Summable a) {r : ℝ} (hr : 0 ≤ r) {β : ℕ → E}
    (h_noise : ∃ B : ℝ, ∀ᶠ n in atTop, ∀ k, n ≤ k → k < stepClockHorizon a n 1 →
      ‖∑ i ∈ Finset.Ico n (k + 1), (a i * stepClock a i ^ r) • β i‖ ≤ B) :
    ∃ C ≥ 0, ∀ᶠ n in atTop, ∀ k ≥ n, stepClock a k - stepClock a n ≤ 1 →
      ‖∑ i ∈ Finset.Ico n k, a i • β i‖ ≤ C * stepClock a n ^ (-r) := by
  obtain ⟨B, hB_ev⟩ := h_noise; have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ (ha_pos i).le
  let C : ℝ := max B 0; refine ⟨C, le_max_right B 0, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hB_ev] with n hn1 hBn k hnk hk_win
  let w : ℕ → ℝ := fun i ↦ stepClock a i ^ (-r)
  let S : ℕ → E := fun m ↦ ∑ i ∈ Finset.Ico n m, (a i * stepClock a i ^ r) • β i
  have hclock_pos : ∀ i ≥ 1, 0 < stepClock a i := fun i hi ↦
    (ha_pos 0).trans_le ((stepClock_one a).symm.le.trans (stepClock_mono ha_nn hi))
  have hw_nn : ∀ i ≥ 1, 0 ≤ w i := fun i hi ↦ Real.rpow_nonneg (hclock_pos i hi).le (-r)
  have hw_anti : ∀ i ≥ 1, w (i + 1) ≤ w i := fun i hi ↦ Real.rpow_le_rpow_of_nonpos
    (hclock_pos i hi) (stepClock_mono ha_nn (Nat.le_succ i)) (neg_nonpos.mpr hr)
  have hS_bound : ∀ m ∈ Finset.Icc n k, ‖S m‖ ≤ C := fun m hm ↦ by
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hm).1 with rfl | hlt
    · simp only [S, Finset.Ico_self, Finset.sum_empty, norm_zero]; exact le_max_right B 0
    · obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, (Nat.sub_add_cancel (Nat.one_le_of_lt hlt)).symm⟩
      have hl_hor : l < stepClockHorizon a n 1 := Nat.lt_iff_add_one_le.mpr <|
        (stepClock_sub_le_iff_le_stepClockHorizon ha_nn ha_div zero_lt_one).mp
          (by linarith [stepClock_mono ha_nn (Finset.mem_Icc.mp hm).2])
      exact (hBn l (Nat.lt_succ_iff.mp hlt) hl_hor).trans (le_max_left B 0)
  have hterm : ∀ i ∈ Finset.Ico n k, a i • β i = w i • (S (i + 1) - S i) := fun i hi ↦ by
    have hni : n ≤ i := (Finset.mem_Ico.mp hi).1
    simp only [S, Finset.sum_Ico_succ_top hni, add_sub_cancel_left, smul_smul]; congr 1
    have hci : 0 < stepClock a i := hclock_pos i (hn1.trans hni)
    exact (by simp : a i = a i * stepClock a i ^ (-r + r)).trans (by rw [Real.rpow_add hci]; ring)
  rw [Finset.sum_congr rfl hterm, sum_Ico_smul_sub_eq_abel (by simp [S]) hnk]
  have hwk_nn : 0 ≤ w k := hw_nn k (hn1.trans hnk)
  have h1 := (norm_add_le (w k • S k) (∑ i ∈ Finset.Ico n k, (w i - w (i + 1)) • S (i + 1))).trans
    (add_le_add le_rfl (norm_sum_le _ _))
  have h2 : ‖w k • S k‖ + ∑ i ∈ Finset.Ico n k, ‖(w i - w (i + 1)) • S (i + 1)‖ ≤
      w k * C + ∑ i ∈ Finset.Ico n k, (w i - w (i + 1)) * C := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hwk_nn]
    refine add_le_add (mul_le_mul_of_nonneg_left
      (hS_bound k (Finset.mem_Icc.mpr ⟨hnk, le_rfl⟩)) hwk_nn) (Finset.sum_le_sum fun i hi ↦ ?_)
    have hd_nn := sub_nonneg.mpr (hw_anti i (hn1.trans (Finset.mem_Ico.mp hi).1))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd_nn]
    exact mul_le_mul_of_nonneg_left (hS_bound (i + 1) (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Ico.mp hi).1.trans (Nat.le_succ i), (Finset.mem_Ico.mp hi).2⟩)) hd_nn
  exact (h1.trans h2).trans_eq
    (by rw [← Finset.sum_mul, ← add_mul, add_sum_Ico_sub_succ w hnk, mul_comm])

end WeightedWindowNoise

/-! ### Compact-set Łojasiewicz gradient condition and symmetric quadratic potentials -/

/-- Compact-set Łojasiewicz gradient condition on `Q : Set E`: for every `c ∈ f '' Q`, there exist
`δ ∈ (0, 1]`, `M ≥ 1`, and `μ > 1` such that `|f x - c| ≤ M * ‖g x‖ ^ μ` whenever `x ∈ Q` satisfies
`|f x - c| ≤ δ`. -/
def SatisfiesLojasiewiczOn {E : Type*} [SeminormedAddCommGroup E] (f : E → ℝ) (g : E → E)
    (Q : Set E) : Prop :=
  ∀ c ∈ f '' Q, ∃ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ M ≥ (1 : ℝ), ∃ μ > (1 : ℝ),
    ∀ x ∈ Q, |f x - c| ≤ δ → |f x - c| ≤ M * ‖g x‖ ^ μ

/-- Definitional expansion of `ProbabilityTheory.SatisfiesLojasiewiczOn`. -/
lemma satisfiesLojasiewiczOn_def {E : Type*} [SeminormedAddCommGroup E] (f : E → ℝ) (g : E → E)
    (Q : Set E) : SatisfiesLojasiewiczOn f g Q =
      (∀ c ∈ f '' Q, ∃ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ M ≥ (1 : ℝ), ∃ μ > (1 : ℝ),
        ∀ x ∈ Q, |f x - c| ≤ δ → |f x - c| ≤ M * ‖g x‖ ^ μ) := by rfl

/-- Equivalence characterization of `ProbabilityTheory.SatisfiesLojasiewiczOn`. -/
lemma satisfiesLojasiewiczOn_iff {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ} {g : E → E}
    {Q : Set E} : SatisfiesLojasiewiczOn f g Q ↔
      ∀ c ∈ f '' Q, ∃ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ M ≥ (1 : ℝ), ∃ μ > (1 : ℝ),
        ∀ x ∈ Q, |f x - c| ≤ δ → |f x - c| ≤ M * ‖g x‖ ^ μ := by rfl

private lemma isHermitian_of_isSymm_real {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by ext i j; simpa using congrFun (congrFun hA i) j

section SymmetricQuadratic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For any symmetric real matrix `A` and shift `b`, the quadratic potential
`x ↦ (1 / 2) * ⟪x, A.toEuclideanLin x⟫_ℝ - ⟪b, x⟫_ℝ` has Fréchet derivative
`innerSL ℝ (A.toEuclideanLin x - b)` at every `x`. -/
theorem hasFDerivAt_quadratic_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (b x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦
      (1 / 2 : ℝ) * inner ℝ y (A.toEuclideanLin y) - inner ℝ b y)
      (innerSL ℝ (A.toEuclideanLin x - b)) x := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := A.toEuclideanLin.toContinuousLinearMap
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_of_isSymm_real hA)
  have hquad : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ inner ℝ y (L y))
      ((innerSL ℝ x).comp L + innerSL ℝ (L x)) x := by
    refine (HasFDerivAt.inner ℝ (hasFDerivAt_id x) L.hasFDerivAt).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply, add_apply, innerSL_apply_apply,
      real_inner_comm (L x) v]
  refine ((hquad.const_mul (1 / 2 : ℝ)).fun_sub (innerSL ℝ b).hasFDerivAt).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, L, LinearMap.coe_toContinuousLinearMap']
  rw [(hsymm x v).symm, inner_sub_left]; ring

/-- For any `A : Matrix ι ι ℝ` and `b : EuclideanSpace ℝ ι`, `x ↦ A.toEuclideanLin x - b` is
globally Lipschitz continuous. -/
theorem lipschitzWith_quadraticGrad (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x : EuclideanSpace ℝ ι ↦ A.toEuclideanLin x - b) := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := A.toEuclideanLin.toContinuousLinearMap
  exact ⟨‖L‖₊, fun u v ↦ by simpa only [edist_dist, dist_eq_norm, sub_sub_sub_cancel_right, L,
    LinearMap.coe_toContinuousLinearMap'] using L.lipschitzWith u v⟩

private lemma toEuclideanLin_eigenvectorBasis {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    A.toEuclideanLin (hA.eigenvectorBasis i) = (hA.eigenvalues i) • (hA.eigenvectorBasis i) := by
  change WithLp.toLp 2 (A.mulVec (hA.eigenvectorBasis i).ofLp) = _
  rw [hA.mulVec_eigenvectorBasis i]; rfl

/-- Every symmetric quadratic potential `f x = (1 / 2) * ⟪x, A.toEuclideanLin x⟫_ℝ - ⟪b, x⟫_ℝ` on
`EuclideanSpace ℝ ι` with affine gradient `g x = A.toEuclideanLin x - b` satisfies
`ProbabilityTheory.SatisfiesLojasiewiczOn f g Q` on every subset `Q` with exponent `μ = 2`. -/
theorem satisfiesLojasiewiczOn_quadratic_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (b : EuclideanSpace ℝ ι) (Q : Set (EuclideanSpace ℝ ι)) :
    SatisfiesLojasiewiczOn
      (fun x : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * inner ℝ x (A.toEuclideanLin x) - inner ℝ b x)
      (fun x : EuclideanSpace ℝ ι ↦ A.toEuclideanLin x - b) Q := by
  let f : EuclideanSpace ℝ ι → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * inner ℝ x (A.toEuclideanLin x) - inner ℝ b x
  let g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun x ↦ A.toEuclideanLin x - b
  have hAh := isHermitian_of_isSymm_real hA
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hAh
  let e := hAh.eigenvectorBasis; let lam := hAh.eigenvalues
  have hinter_L : ∀ i w, inner ℝ (e i) (A.toEuclideanLin w) = lam i * inner ℝ (e i) w := by
    intro i w
    rw [← hsymm (e i) w, toEuclideanLin_eigenvectorBasis hAh i, inner_smul_left,
      RCLike.conj_to_real]
  have hparseval : ∀ u, ∑ i : ι, inner ℝ (e i) u ^ 2 = ‖u‖ ^ 2 := fun u ↦ by
    simpa only [RCLike.norm_of_nonneg (abs_nonneg _), Real.norm_eq_abs, sq_abs] using
      e.sum_sq_norm_inner_right u
  by_cases hbad : ∃ i : ι, lam i = 0 ∧ inner ℝ (e i) b ≠ 0
  · obtain ⟨i₀, hlam0, hbi0⟩ := hbad; intro c _
    refine ⟨1, ⟨zero_lt_one, le_rfl⟩, max 1 ((inner ℝ (e i₀) b ^ 2)⁻¹), le_max_left _ _,
      2, one_lt_two, fun x _ hfx ↦ ?_⟩
    rw [Real.rpow_two]
    have hnorm_ge : inner ℝ (e i₀) b ^ 2 ≤ ‖g x‖ ^ 2 := by
      rw [← hparseval (g x), show inner ℝ (e i₀) b ^ 2 = inner ℝ (e i₀) (g x) ^ 2 by
        simp [g, inner_sub_right, hinter_L i₀ x, hlam0]]
      exact Finset.single_le_sum (f := fun i ↦ inner ℝ (e i) (g x) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
    have hb_pos : 0 < inner ℝ (e i₀) b ^ 2 := sq_pos_of_ne_zero hbi0
    exact (hfx.trans_eq (inv_mul_cancel₀ hb_pos.ne').symm).trans
      (mul_le_mul (le_max_right _ _) hnorm_ge hb_pos.le (zero_le_one.trans (le_max_left 1 _)))
  · push Not at hbad
    let x₀ : EuclideanSpace ℝ ι :=
      ∑ i : ι, (if lam i = 0 then (0 : ℝ) else inner ℝ (e i) b / lam i) • e i
    have hx0_eq : A.toEuclideanLin x₀ = b := by
      conv_rhs => rw [← e.sum_repr' b]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, toEuclideanLin_eigenvectorBasis hAh i, smul_smul]; congr 1
      split_ifs with h0; · rw [zero_mul, hbad i h0]
      · exact div_mul_cancel₀ _ h0
    let κ : ℝ := ∑ j ∈ Finset.univ.filter (fun j ↦ lam j ≠ 0), |lam j|⁻¹
    let C₀ : ℝ := max 1 (κ / 2)
    have hglobal : ∀ x : EuclideanSpace ℝ ι, |f x - f x₀| ≤ C₀ * ‖g x‖ ^ 2 := fun x ↦ by
      let w : EuclideanSpace ℝ ι := x - x₀
      have hfw : f x - f x₀ = (1 / 2 : ℝ) * inner ℝ w (A.toEuclideanLin w) := by
        have hx_split : x = x₀ + w := (add_sub_cancel x₀ x).symm
        simp only [f, hx_split, map_add, ← hx0_eq, inner_add_left, inner_add_right]
        linarith [(hsymm x₀ w).symm, real_inner_comm (A.toEuclideanLin x₀) w]
      have hinter_sum : inner ℝ w (A.toEuclideanLin w) = ∑ i : ι, lam i * inner ℝ (e i) w ^ 2 := by
        conv_lhs => arg 2; rw [← e.sum_repr' w]
        rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_left, RCLike.conj_to_real, hinter_L i w]; ring
      have hnorm_sum : ‖A.toEuclideanLin w‖ ^ 2 = ∑ i : ι, lam i ^ 2 * inner ℝ (e i) w ^ 2 := by
        rw [← hparseval (A.toEuclideanLin w)]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hinter_L i w, mul_pow]
      have habs_inner : |inner ℝ w (A.toEuclideanLin w)| ≤ κ * ‖A.toEuclideanLin w‖ ^ 2 := by
        rw [hinter_sum, hnorm_sum, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (sq_nonneg (inner ℝ (e i) w))]
        by_cases h0 : lam i = 0; · simp [h0]
        · have hinv_le : |lam i|⁻¹ ≤ κ := Finset.single_le_sum (f := fun j ↦ |lam j|⁻¹)
            (fun _ _ ↦ inv_nonneg.mpr (abs_nonneg _))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
          rw [show |lam i| * inner ℝ (e i) w ^ 2 = |lam i|⁻¹ * (lam i ^ 2 * inner ℝ (e i) w ^ 2) by
            rw [(sq_abs (lam i)).symm]; field_simp [abs_ne_zero.mpr h0]]
          exact mul_le_mul_of_nonneg_right hinv_le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      rw [hfw, show g x = A.toEuclideanLin w by simp [g, w, map_sub, hx0_eq], abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact ((mul_le_mul_of_nonneg_left habs_inner (by positivity)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    intro c _; by_cases hc : c = f x₀
    · subst hc; exact ⟨1, ⟨zero_lt_one, le_rfl⟩, C₀, le_max_left _ _, 2, one_lt_two, fun x _ _ ↦ by
        rw [Real.rpow_two]; exact hglobal x⟩
    · have hΔ : 0 < |c - f x₀| := abs_pos.mpr (sub_ne_zero.mpr hc)
      refine ⟨min 1 (|c - f x₀| / 2), ⟨lt_min zero_lt_one (half_pos hΔ), min_le_left _ _⟩,
        C₀, le_max_left _ _, 2, one_lt_two, fun x _ hfx ↦ ?_⟩
      rw [Real.rpow_two]
      have htri : |c - f x₀| ≤ |f x - c| + |f x - f x₀| := by
        simpa only [abs_sub_comm c (f x)] using abs_sub_le c (f x) (f x₀)
      exact (hfx.trans (min_le_right _ _)).trans
        ((by linarith [hfx.trans (min_le_right 1 (|c - f x₀| / 2))] :
          |c - f x₀| / 2 ≤ |f x - f x₀|).trans (hglobal x))

end SymmetricQuadratic

/-! ### Discrete Łojasiewicz stochastic gradient convergence -/

section LojasiewiczHelpers

private lemma sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) {u v : ι → ℝ}
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : ∑ i ∈ s, u i ^ 2 ≤ A) (h2 : ∑ i ∈ s, v i ^ 2 ≤ B) :
    ∑ i ∈ s, u i * v i ≤ √A * √B := by
  have hnn : 0 ≤ ∑ i ∈ s, u i * v i := Finset.sum_nonneg fun i hi ↦ mul_nonneg (hu i hi) (hv i hi)
  have hrhs : 0 ≤ √A * √B := by positivity
  rw [← Real.sqrt_sq hnn, ← Real.sqrt_sq hrhs, Real.sqrt_le_sqrt_iff (sq_nonneg _), mul_pow,
    Real.sq_sqrt hA, Real.sq_sqrt hB]
  exact (Finset.sum_mul_sq_le_sq_mul_sq s u v).trans
    (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hA)

private lemma abs_sub_inner_le_of_lipschitzOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} {Q : Set E} (hQ_conv : Convex ℝ Q)
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ u ∈ Q, ∀ v ∈ Q, ‖g u - g v‖ ≤ L * ‖u - v‖) {u v : E} (hu : u ∈ Q) (hv : v ∈ Q) :
    |f u - f v - inner ℝ (g v) (u - v)| ≤ L * ‖u - v‖ ^ 2 := by
  let h : E → ℝ := fun y ↦ f y - inner ℝ (g v) y
  have hh_deriv : ∀ y ∈ segment ℝ v u,
      HasFDerivWithinAt h (innerSL ℝ (g y - g v)) (segment ℝ v u) y := fun y _ ↦ by
    refine ((hf y).fun_sub (innerSL ℝ (g v)).hasFDerivAt).hasFDerivWithinAt.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro w; simp [sub_apply]
  have hh_bound : ∀ y ∈ segment ℝ v u, ‖innerSL ℝ (g y - g v)‖ ≤ L * ‖u - v‖ := fun y hy ↦ by
    have hyQ : y ∈ Q := hQ_conv.segment_subset hv hu hy; obtain ⟨a, b, _, hb0, hab, rfl⟩ := hy
    have hnorm_yv : ‖a • v + b • u - v‖ ≤ ‖u - v‖ := by
      rw [show a • v + b • u - v = b • (u - v) by
        rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg hb0]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    rw [innerSL_apply_norm]; exact (hg _ hyQ v hv).trans (mul_le_mul_of_nonneg_left hnorm_yv hL)
  have hmvt := (convex_segment v u).norm_image_sub_le_of_norm_hasFDerivWithin_le hh_deriv hh_bound
    (left_mem_segment ℝ v u) (right_mem_segment ℝ v u)
  simpa only [show h u - h v = f u - f v - inner ℝ (g v) (u - v) by
    simp only [h, inner_sub_right]; ring, Real.norm_eq_abs, mul_assoc, ← sq] using hmvt

private lemma rpow_mvt_lower {p a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ ξ ∈ Ioo a b, b ^ p - a ^ p = p * ξ ^ (p - 1) * (b - a) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Icc a b) := fun t ht ↦
    (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (ha.trans_le ht.1).ne')
      ).continuousWithinAt
  have hder : ∀ t ∈ Ioo a b, HasDerivAt (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1)) t :=
    fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (ha.trans ht.1).ne')
  obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ p)
    (fun t ↦ p * t ^ (p - 1)) hab hcont hder
  exact ⟨ξ, hξ, ((eq_div_iff (sub_pos.mpr hab).ne').mp hsl).symm⟩

private lemma exists_tail_tsum_sq_bound {e : ℕ → ℝ} (he_nn : ∀ m, 0 ≤ e m) {C_e r : ℝ}
    (hCe_pos : 0 < C_e) (hr : 1 < r) (he_decay : ∀ m, e m ≤ C_e * ((m : ℝ) + 1) ^ (-r)) :
    Summable e ∧ ∃ (R : ℕ → ℝ) (C_R : ℝ), 0 < C_R ∧ (∀ m, 0 ≤ R m) ∧
      (∀ m, R m = e m ^ 2 + R (m + 1)) ∧ Antitone R ∧ Tendsto R atTop (𝓝 0) ∧
      ∀ m, R m ≤ C_R * ((m : ℝ) + 1) ^ (1 - 2 * r) := by
  have he_sum : Summable e := Summable.of_nonneg_of_le he_nn he_decay <|
    ((summable_polyStepSize_iff hCe_pos zero_lt_one (p := r)).mpr hr).congr fun m ↦ by
      rw [polyStepSize_apply, div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
  have he2_maj : Summable fun m : ℕ ↦ C_e ^ 2 * ((m : ℝ) + 1) ^ (-2 * r) :=
    ((summable_polyStepSize_iff (sq_pos_of_pos hCe_pos) zero_lt_one
      (p := 2 * r)).mpr (by linarith)).congr fun m ↦ by
      rw [polyStepSize_apply, div_eq_mul_inv, ← Real.rpow_neg (by positivity), neg_mul]
  have he2_le : ∀ m : ℕ, e m ^ 2 ≤ C_e ^ 2 * ((m : ℝ) + 1) ^ (-2 * r) := fun m ↦ by
    have hsq := pow_le_pow_left₀ (he_nn m) (he_decay m) 2
    rw [mul_pow, ← Real.rpow_two (((m : ℝ) + 1) ^ (-r)), ← Real.rpow_mul (by positivity)] at hsq
    simpa only [show -r * (2 : ℝ) = -2 * r by ring] using hsq
  have he2_sum := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) he2_le he2_maj
  let R : ℕ → ℝ := fun m ↦ ∑' j : ℕ, e (j + m) ^ 2
  have hR_succ : ∀ m, R m = e m ^ 2 + R (m + 1) := fun m ↦ by
    dsimp only [R]; rw [((summable_nat_add_iff m).mpr he2_sum).tsum_eq_zero_add, zero_add]
    exact congrArg _ (tsum_congr fun j ↦ by rw [Nat.succ_add, Nat.add_succ])
  let s : ℝ := 2 * r - 1; have hs : 0 < s := by dsimp [s]; linarith
  let C_R : ℝ := C_e ^ 2 * (2 ^ (2 * r) / s) + 1
  have hCR_pos : 0 < C_R := add_pos_of_nonneg_of_pos
    (mul_nonneg (sq_nonneg _) (div_nonneg (by positivity) hs.le)) zero_lt_one
  refine ⟨he_sum, R, C_R, hCR_pos, fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _, hR_succ,
    antitone_nat_of_succ_le fun m ↦ by rw [hR_succ m]; linarith [sq_nonneg (e m)],
    tendsto_sum_nat_add fun j ↦ e j ^ 2, fun m ↦ ?_⟩
  have htsum_rpow : ∑' j : ℕ, ((m : ℝ) + (j : ℝ) + 1) ^ (-2 * r) ≤
      (2 ^ (2 * r) / s) * ((m : ℝ) + 1) ^ (1 - 2 * r) := by
    refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ ?_
    let w : ℕ → ℝ := fun j ↦ ((m : ℝ) + (j : ℝ) + 1) ^ (-s)
    have hsum_le : ∑ j ∈ Finset.range N, ((m : ℝ) + (j : ℝ) + 1) ^ (-2 * r) ≤
        ∑ j ∈ Finset.range N, (2 ^ (2 * r) / s) * (w j - w (j + 1)) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      let u : ℝ := (m : ℝ) + (j : ℝ) + 1
      have hu1 : 1 ≤ u := by
        dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) j]
      have hu0 : 0 < u := zero_lt_one.trans_le hu1
      obtain ⟨ξ, hξ, hsl⟩ := rpow_mvt_lower (p := -s) hu0 (by linarith : u < u + 1)
      have hξ_b := Real.rpow_le_rpow_of_nonpos (z := -2 * r) (hu0.trans hξ.1) hξ.2.le (by linarith)
      rw [show -s - 1 = -2 * r by dsimp [s]; ring, show (u + 1) - u = 1 by ring, mul_one] at hsl
      have hmvt : (u + 1) ^ (-2 * r) ≤ (u ^ (-s) - (u + 1) ^ (-s)) / s :=
        hξ_b.trans ((le_div_iff₀ hs).mpr (by linarith))
      have h1 : (2 : ℝ) ^ (-2 * r) * u ^ (-2 * r) ≤ (u + 1) ^ (-2 * r) := by
        rw [← Real.mul_rpow zero_le_two hu0.le]
        exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      have hinv : (2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ (-2 * r) = 1 := by
        rw [← Real.rpow_add zero_lt_two]; simp
      have hrp : u ^ (-2 * r) ≤ 2 ^ (2 * r) * (u + 1) ^ (-2 * r) := by
        rw [show u ^ (-2 * r) = 2 ^ (2 * r) * ((2 : ℝ) ^ (-2 * r) * u ^ (-2 * r)) by
          rw [← mul_assoc, hinv, one_mul]]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have hw_succ : w (j + 1) = (u + 1) ^ (-s) := by dsimp [w, u]; push_cast; ring_nf
      rw [hw_succ]
      exact (hrp.trans (mul_le_mul_of_nonneg_left hmvt (by positivity))).trans_eq (by ring)
    rw [← Finset.mul_sum, sum_range_sub_succ w N] at hsum_le
    exact (hsum_le.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by dsimp [w]; positivity))
      (by positivity))).trans_eq (by
        dsimp [w]; rw [Nat.cast_zero, add_zero, show -s = 1 - 2 * r by dsimp [s]; ring])
  have hs1 : Summable fun j ↦ e (j + m) ^ 2 := (summable_nat_add_iff m).mpr he2_sum
  have hs2 : Summable fun j : ℕ ↦ C_e ^ 2 * ((m : ℝ) + (j : ℝ) + 1) ^ (-2 * r) :=
    ((summable_nat_add_iff m).mpr he2_maj).congr fun j ↦ by push_cast; ring_nf
  have hle1 := hs1.tsum_le_tsum
    (fun j ↦ by simpa [add_comm, add_left_comm, add_assoc] using he2_le (j + m)) hs2
  rw [tsum_mul_left] at hle1
  exact (hle1.trans (mul_le_mul_of_nonneg_left htsum_rpow (sq_nonneg _))).trans (by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by dsimp [C_R]; linarith) (by positivity))

private lemma mul_rpow_sub_one_mul_sub_le_rpow_sub_rpow {θ u v : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hv0 : 0 ≤ v) (hvu : v ≤ u) (hu0 : 0 < u) :
    θ * u ^ (θ - 1) * (u - v) ≤ u ^ θ - v ^ θ := by
  rcases eq_or_lt_of_le hvu with rfl | hv_lt_u; · simp
  rcases eq_or_lt_of_le hv0 with rfl | hv_pos
  · rw [sub_zero, Real.zero_rpow hθ0.ne', sub_zero, mul_assoc, ← Real.rpow_add_one hu0.ne',
      sub_add_cancel]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hu0.le θ) hθ1.le
  · obtain ⟨ξ, hξ, hsl⟩ := rpow_mvt_lower (p := θ) hv_pos hv_lt_u
    rw [hsl]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (hv_pos.trans hξ.1) hξ.2.le (by linarith)) hθ0.le)
      (sub_pos.mpr hv_lt_u).le

private lemma tendsto_of_milestone_tendsto {F : Type*} [SeminormedAddCommGroup F] {τ : ℕ → ℕ}
    (hτ_mono : ∀ m, τ m ≤ τ (m + 1)) (hτ_top : Tendsto τ atTop atTop) {y : ℕ → F} {yStar : F}
    (hy_sub : Tendsto (fun m ↦ y (τ m)) atTop (𝓝 yStar)) {osc : ℕ → ℝ}
    (hosc_zero : Tendsto osc atTop (𝓝 0))
    (hosc_le : ∀ m, ∀ k ∈ Finset.Ico (τ m) (τ (m + 1)), ‖y k - y (τ m)‖ ≤ osc m) :
    Tendsto y atTop (𝓝 yStar) := by
  classical
  have hτ_le_of_le : ∀ {a b : ℕ}, a ≤ b → τ a ≤ τ b := fun {a b} hab ↦ by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl | succ j _ ih => exact ih.trans (hτ_mono j)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := ((hy_sub.eventually (Metric.ball_mem_nhds yStar (half_pos hε))).and
    (hosc_zero.eventually (gt_mem_nhds (half_pos hε)))).exists_forall_of_atTop
  refine ⟨τ M, fun k hk ↦ ?_⟩
  have hex : ∃ m', k < τ m' := (hτ_top.eventually_gt_atTop k).exists
  let m' : ℕ := Nat.find hex; have hk_lt : k < τ m' := Nat.find_spec hex
  have hm'_gt : M < m' := by
    by_contra hle; push Not at hle; exact not_lt_of_ge ((hτ_le_of_le hle).trans hk) hk_lt
  let m : ℕ := m' - 1
  have hm_succ : m + 1 = m' := Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.zero_lt_of_lt hm'_gt))
  have hm_ge : M ≤ m := Nat.le_sub_one_of_lt hm'_gt
  have hk_mem : k ∈ Finset.Ico (τ m) (τ (m + 1)) := by
    rw [hm_succ]; exact Finset.mem_Ico.mpr ⟨not_lt.mp (Nat.find_min hex (by omega)), hk_lt⟩
  have h1 : ‖y k - y (τ m)‖ < ε / 2 := (hosc_le m k hk_mem).trans_lt (hM m hm_ge).2
  have h2 : dist (y (τ m)) yStar < ε / 2 := Metric.mem_ball.mp (hM m hm_ge).1
  rw [dist_eq_norm] at h2 ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add h1 h2).trans_eq (add_halves ε))

private lemma sum_Ico_two_pow_dyadic (f : ℕ → ℝ) {k₀ K : ℕ} (hk : k₀ ≤ K) :
    ∑ m ∈ Finset.Ico (2 ^ k₀) (2 ^ K), f m =
      ∑ k ∈ Finset.Ico k₀ K, ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f m := by
  induction K, hk using Nat.le_induction with
  | base => simp
  | succ j hkj ih =>
    rw [Finset.sum_Ico_succ_top hkj, ← ih, Finset.sum_Ico_consecutive f
      (Nat.pow_le_pow_right zero_lt_two hkj) (Nat.pow_le_pow_right zero_lt_two (Nat.le_succ j))]

private lemma exists_lojasiewicz_telescoping_bound {D e R fτ : ℕ → ℝ} {cStar C₂ C₃ M_loj μ : ℝ}
    {m₂ : ℕ} (hD_nn : ∀ m, 0 ≤ D m) (he_nn : ∀ m, 0 ≤ e m) (hR_nn : ∀ m, 0 ≤ R m)
    (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hM_loj : 1 ≤ M_loj) (hμ1 : 1 < μ)
    (hPsi_nn : ∀ m ≥ m₂, 0 ≤ (fτ m - cStar) + C₂ * R m)
    (hPsi_step : ∀ m ≥ m₂,
      (1 / 8 : ℝ) * D m ≤ ((fτ m - cStar) + C₂ * R m) - ((fτ (m + 1) - cStar) + C₂ * R (m + 1)))
    (hLoj_bound : ∀ m ≥ m₂, |fτ m - cStar| ≤ M_loj * (C₃ * (√(D m) + e m)) ^ μ) :
    ∃ (g_tel : ℕ → ℝ), (∀ m, 0 ≤ g_tel m) ∧ Summable g_tel ∧
      ∀ m ≥ m₂, C₂ * R m < fτ m - cStar → √(D m) ≤ e m + g_tel m := by
  let Ψ : ℕ → ℝ := fun m ↦ (fτ m - cStar) + C₂ * R m
  have hPsi_anti : ∀ m ≥ m₂, Ψ (m + 1) ≤ Ψ m := fun m hm ↦ by linarith [hPsi_step m hm, hD_nn m]
  let θ : ℝ := 1 - 1 / μ
  have hθ0 : 0 < θ := by dsimp [θ]; rw [sub_pos, div_lt_one (by linarith)]; exact hμ1
  have hθ1 : θ < 1 := by dsimp [θ]; linarith [div_pos zero_lt_one (zero_lt_one.trans hμ1)]
  let C₅ : ℝ := 2 * M_loj * (2 * C₃) ^ μ; have hC₅_pos : 0 < C₅ := by dsimp [C₅]; positivity
  let C₆ : ℝ := 8 / (θ * C₅ ^ (-1 / μ)); have hC₆_pos : 0 < C₆ := by dsimp [C₆]; positivity
  let g₀ : ℕ → ℝ := fun m ↦ if m ≥ m₂ then Ψ m ^ θ - Ψ (m + 1) ^ θ else 0
  have hg₀_nn : ∀ m, 0 ≤ g₀ m := fun m ↦ by
    dsimp [g₀]; split_ifs with hm
    · exact sub_nonneg.mpr (Real.rpow_le_rpow (hPsi_nn (m + 1) (hm.trans (Nat.le_succ m)))
        (hPsi_anti m hm) hθ0.le)
    · exact le_rfl
  have hg₀_sum : Summable g₀ := (summable_nat_add_iff m₂).mp <|
    summable_of_sum_range_le (fun j ↦ hg₀_nn (j + m₂)) (c := Ψ m₂ ^ θ) fun N ↦ by
      rw [show ∑ j ∈ Finset.range N, g₀ (j + m₂) =
          ∑ j ∈ Finset.range N, (Ψ (j + m₂) ^ θ - Ψ ((j + 1) + m₂) ^ θ) from
        Finset.sum_congr rfl fun j _ ↦ by
          simp only [g₀, ge_iff_le, Nat.le_add_left, ↓reduceIte, Nat.add_right_comm j 1 m₂],
        sum_range_sub_succ (fun j ↦ Ψ (j + m₂) ^ θ) N, zero_add]
      linarith [Real.rpow_nonneg (hPsi_nn (N + m₂) (Nat.le_add_left m₂ N)) θ]
  refine ⟨fun m ↦ C₆ * g₀ m, fun m ↦ mul_nonneg hC₆_pos.le (hg₀_nn m), hg₀_sum.mul_left C₆,
    fun m hm hgt ↦ ?_⟩
  by_cases hDe : D m ≤ e m ^ 2
  · have hle : √(D m) ≤ e m := by rw [← Real.sqrt_sq (he_nn m)]; exact Real.sqrt_le_sqrt hDe
    linarith [mul_nonneg hC₆_pos.le (hg₀_nn m)]
  · push Not at hDe
    have hDm_pos : 0 < D m := (sq_nonneg (e m)).trans_lt hDe
    have hem_lt : e m < √(D m) := by
      rw [← Real.sqrt_sq (he_nn m)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hDe
    have hf_pos : 0 < fτ m - cStar := (mul_nonneg hC₂.le (hR_nn m)).trans_lt hgt
    have hPsi_pos : 0 < Ψ m := by dsimp [Ψ]; linarith [mul_nonneg hC₂.le (hR_nn m)]
    have h1 : Ψ m ≤ 2 * |fτ m - cStar| := by dsimp [Ψ]; rw [abs_of_pos hf_pos]; linarith
    have h2 : (C₃ * (√(D m) + e m)) ^ μ ≤ (2 * C₃) ^ μ * D m ^ (μ / 2) :=
      (Real.rpow_le_rpow (y := (2 * C₃) * √(D m))
        (mul_nonneg hC₃.le (add_nonneg (Real.sqrt_nonneg _) (he_nn m))) (by nlinarith)
        (zero_lt_one.trans hμ1).le).trans_eq (by
          rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
            ← Real.rpow_mul hDm_pos.le, one_div_mul_eq_div])
    have hPsi_le : Ψ m ≤ C₅ * D m ^ (μ / 2) :=
      ((h1.trans (mul_le_mul_of_nonneg_left (hLoj_bound m hm) zero_le_two)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hM_loj))
          zero_le_two)).trans_eq (by dsimp [C₅]; ring)
    have hPsi_inv : C₅ ^ (-1 / μ) * D m ^ (-(1 / 2 : ℝ)) ≤ Ψ m ^ (θ - 1) := by
      rw [show θ - 1 = -1 / μ by dsimp [θ]; ring]
      have hrp := Real.rpow_le_rpow_of_nonpos (z := -1 / μ) hPsi_pos hPsi_le
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (zero_lt_one.trans hμ1).le)
      rwa [Real.mul_rpow hC₅_pos.le (Real.rpow_nonneg hDm_pos.le _), ← Real.rpow_mul hDm_pos.le,
        show μ / 2 * (-1 / μ) = -(1 / 2 : ℝ) by field_simp [(zero_lt_one.trans hμ1).ne']] at hrp
    have hmvt := mul_rpow_sub_one_mul_sub_le_rpow_sub_rpow hθ0 hθ1
      (hPsi_nn (m + 1) (hm.trans (Nat.le_succ m))) (hPsi_anti m hm) hPsi_pos
    have hsqrt_eq : D m ^ (-(1 / 2 : ℝ)) * D m = √(D m) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hDm_pos.ne']; norm_num
    have hprod_le : (θ * C₅ ^ (-1 / μ) / 8) * √(D m) ≤ g₀ m := by
      rw [show g₀ m = Ψ m ^ θ - Ψ (m + 1) ^ θ by simp [g₀, hm],
        show (θ * C₅ ^ (-1 / μ) / 8) * √(D m) =
          θ * (C₅ ^ (-1 / μ) * D m ^ (-(1 / 2 : ℝ))) * ((1 / 8 : ℝ) * D m) by
          rw [← hsqrt_eq]; ring]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hPsi_inv hθ0.le) (hPsi_step m hm)
        (by positivity) (mul_nonneg hθ0.le (Real.rpow_nonneg hPsi_pos.le _))).trans hmvt
    have hmul := mul_le_mul_of_nonneg_left hprod_le hC₆_pos.le
    have hc_pos : 0 < θ * C₅ ^ (-1 / μ) := by positivity
    rw [← mul_assoc, show C₆ * (θ * C₅ ^ (-1 / μ) / 8) = 1 by
      dsimp [C₆]; field_simp [hc_pos.ne'], one_mul] at hmul
    linarith [he_nn m]

private lemma summable_sqrt_of_dyadic_lojasiewicz {D e R fτ : ℕ → ℝ} {cStar C₂ C_R C₃ M_loj μ : ℝ}
    {m₂ : ℕ} (hD_nn : ∀ m, 0 ≤ D m) (he_nn : ∀ m, 0 ≤ e m) (he_sum : Summable e)
    (hR_nn : ∀ m, 0 ≤ R m) (hR_anti : Antitone R) {r : ℝ} (hr : 1 < r) (hCR : 0 < C_R)
    (hR_bound : ∀ m, R m ≤ C_R * ((m : ℝ) + 1) ^ (1 - 2 * r))
    (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hM_loj : 1 ≤ M_loj) (hμ1 : 1 < μ)
    (hPsi_nn : ∀ m ≥ m₂, 0 ≤ (fτ m - cStar) + C₂ * R m)
    (hPsi_step : ∀ m ≥ m₂,
      (1 / 8 : ℝ) * D m ≤ ((fτ m - cStar) + C₂ * R m) - ((fτ (m + 1) - cStar) + C₂ * R (m + 1)))
    (hLoj_bound : ∀ m ≥ m₂, |fτ m - cStar| ≤ M_loj * (C₃ * (√(D m) + e m)) ^ μ) :
    Summable fun m ↦ √(D m) := by
  classical
  obtain ⟨g_tel, hgtel_nn, hgtel_sum, hpre_m⟩ := exists_lojasiewicz_telescoping_bound hD_nn he_nn
    hR_nn hC₂ hC₃ hM_loj hμ1 hPsi_nn hPsi_step hLoj_bound
  let Ψ : ℕ → ℝ := fun m ↦ (fτ m - cStar) + C₂ * R m
  let C₇ : ℝ := √(16 * C₂ * C_R); let q : ℝ := (2 : ℝ) ^ (1 - r)
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hblock : ∀ k ≥ m₂, ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), √(D m) ≤
      (∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (e m + g_tel m)) + C₇ * q ^ k := fun k hk ↦ by
    have hm₂_le : m₂ ≤ 2 ^ k := hk.trans Nat.lt_two_pow_self.le
    let S_k := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter fun m ↦ fτ m - cStar ≤ C₂ * R (2 ^ k)
    by_cases hS : S_k.Nonempty
    · let mStar : ℕ := S_k.min' hS
      obtain ⟨hmStar_Ico, hmStar_le⟩ := Finset.mem_filter.mp (Finset.min'_mem S_k hS)
      obtain ⟨h2k_le, hmStar_lt⟩ := Finset.mem_Ico.mp hmStar_Ico
      rw [← Finset.sum_Ico_consecutive (fun m ↦ √(D m)) h2k_le hmStar_lt.le]
      have hfirst : ∑ m ∈ Finset.Ico (2 ^ k) mStar, √(D m) ≤
          ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (e m + g_tel m) :=
        (Finset.sum_le_sum fun m hm ↦ by
          obtain ⟨hge, hlt⟩ := Finset.mem_Ico.mp hm
          have hnot_mem : m ∉ S_k := fun hmem ↦ not_le_of_gt hlt (Finset.min'_le S_k m hmem)
          have hgt_2k : C₂ * R (2 ^ k) < fτ m - cStar := not_le.mp fun hle ↦
            hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hge, hlt.trans hmStar_lt⟩, hle⟩)
          exact hpre_m m (hm₂_le.trans hge)
            ((mul_le_mul_of_nonneg_left (hR_anti hge) hC₂.le).trans_lt hgt_2k)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hmStar_lt.le)
            fun m _ _ ↦ add_nonneg (he_nn m) (hgtel_nn m))
      have hsum_D : ∑ m ∈ Finset.Ico mStar (2 ^ (k + 1)), D m ≤ 16 * C₂ * R (2 ^ k) := by
        have hstep_s := Finset.sum_le_sum fun m (hm : m ∈ Finset.Ico mStar (2 ^ (k + 1))) ↦
          hPsi_step m (hm₂_le.trans (h2k_le.trans (Finset.mem_Ico.mp hm).1))
        rw [← Finset.mul_sum, sum_Ico_sub_succ Ψ hmStar_lt.le] at hstep_s
        have hPsi_end := hPsi_nn _ (hm₂_le.trans (Nat.pow_le_pow_right zero_lt_two (Nat.le_succ k)))
        have hRm : R mStar ≤ R (2 ^ k) := hR_anti h2k_le
        dsimp [Ψ] at hstep_s hPsi_end; nlinarith
      let J := Finset.Ico mStar (2 ^ (k + 1))
      have hR_2k : R (2 ^ k) ≤ C_R * ((2 : ℝ) ^ k) ^ (1 - 2 * r) :=
        (hR_bound (2 ^ k)).trans <| mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith))
          hCR.le
      have hprod_qk : ((2 : ℝ) ^ k) * (((2 : ℝ) ^ k) ^ (1 - 2 * r)) = (q ^ k) ^ 2 := by
        dsimp [q]; rw [← Real.rpow_natCast 2 k, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_add zero_lt_two, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ k,
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul zero_le_two]
        congr 1; push_cast; ring
      have hcs := sum_mul_le_sqrt_mul_sqrt J (u := fun _ ↦ (1 : ℝ)) (v := fun m ↦ √(D m))
        (fun _ _ ↦ zero_le_one) (fun _ _ ↦ Real.sqrt_nonneg _) (by positivity : 0 ≤ (2 : ℝ) ^ k)
        (by positivity : 0 ≤ 16 * C₂ * C_R * ((2 : ℝ) ^ k) ^ (1 - 2 * r))
        (by simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast
          (show J.card ≤ 2 ^ k by rw [Nat.card_Ico]; omega))
        (by rw [show ∑ m ∈ J, √(D m) ^ 2 = ∑ m ∈ J, D m from
          Finset.sum_congr rfl fun m _ ↦ Real.sq_sqrt (hD_nn m), mul_assoc]
            exact hsum_D.trans (mul_le_mul_of_nonneg_left hR_2k (by positivity)))
      simp only [one_mul] at hcs
      have hrhs_eq :
          √((2 : ℝ) ^ k) * √(16 * C₂ * C_R * ((2 : ℝ) ^ k) ^ (1 - 2 * r)) = C₇ * q ^ k := by
        rw [← Real.sqrt_mul (by positivity), show (2 : ℝ) ^ k * (16 * C₂ * C_R * ((2 : ℝ) ^ k) ^
          (1 - 2 * r)) = (C₇ * q ^ k) ^ 2 by rw [show (2 : ℝ) ^ k * (16 * C₂ * C_R *
            ((2 : ℝ) ^ k) ^ (1 - 2 * r)) = (16 * C₂ * C_R) * (((2 : ℝ) ^ k) *
              (((2 : ℝ) ^ k) ^ (1 - 2 * r))) by ring, hprod_qk, mul_pow,
            Real.sq_sqrt (by positivity)],
          Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hq0 k))]
      rw [hrhs_eq] at hcs; linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hfirst : ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), √(D m) ≤
          ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (e m + g_tel m) :=
        Finset.sum_le_sum fun m hm ↦ by
          have hnot_mem : m ∉ S_k := by rw [hS]; exact Finset.notMem_empty m
          have hgt_2k : C₂ * R (2 ^ k) < fτ m - cStar :=
            not_le.mp fun hle ↦ hnot_mem (Finset.mem_filter.mpr ⟨hm, hle⟩)
          exact hpre_m m (hm₂_le.trans (Finset.mem_Ico.mp hm).1)
            ((mul_le_mul_of_nonneg_left (hR_anti (Finset.mem_Ico.mp hm).1) hC₂.le).trans_lt hgt_2k)
      linarith [mul_nonneg (Real.sqrt_nonneg (16 * C₂ * C_R)) (pow_nonneg hq0 k)]
  have hg_comb_sum : Summable fun m ↦ e m + g_tel m := he_sum.add hgtel_sum
  have hgeom_sum : Summable fun k : ℕ ↦ C₇ * q ^ k :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C₇
  let B_tot : ℝ := (∑ m ∈ Finset.range (2 ^ m₂), √(D m)) +
    (∑' m, (e m + g_tel m)) + (∑' k, C₇ * q ^ k)
  refine summable_of_sum_range_le (fun _ ↦ Real.sqrt_nonneg _) (c := B_tot) fun N ↦ ?_
  let K : ℕ := max m₂ N; have hm₂K : m₂ ≤ K := le_max_left m₂ N
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m ↦ √(D m))
    (Finset.range_mono ((le_max_right m₂ N).trans Nat.lt_two_pow_self.le))
    fun _ _ _ ↦ Real.sqrt_nonneg _
  have hsplit := (Finset.sum_range_add_sum_Ico (fun m ↦ √(D m))
    (Nat.pow_le_pow_right zero_lt_two hm₂K)).symm
  have hdyad : ∑ m ∈ Finset.Ico (2 ^ m₂) (2 ^ K), √(D m) ≤
      (∑ m ∈ Finset.Ico (2 ^ m₂) (2 ^ K), (e m + g_tel m)) +
        ∑ k ∈ Finset.Ico m₂ K, C₇ * q ^ k := by
    rw [sum_Ico_two_pow_dyadic _ hm₂K, sum_Ico_two_pow_dyadic _ hm₂K, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k hk ↦ hblock k (Finset.mem_Ico.mp hk).1
  have htsum1 := hg_comb_sum.sum_le_tsum (Finset.Ico (2 ^ m₂) (2 ^ K))
    fun m _ ↦ add_nonneg (he_nn m) (hgtel_nn m)
  have htsum2 := hgeom_sum.sum_le_tsum (Finset.Ico m₂ K)
    fun k _ ↦ mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hq0 k)
  dsimp [B_tot]; linarith

section ShadowHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma shadow_osc_and_grad_sq {g : E → E} {Q : Set E} {L T₀ : ℝ} (hL_pos : 1 ≤ L)
    (hT₀_def : T₀ = 1 / (4 * (L + 1))) (hg_on : ∀ u ∈ Q, ∀ v ∈ Q, ‖g u - g v‖ ≤ L * ‖u - v‖)
    {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) {x β : ℕ → E}
    (hrec : ∀ n, x (n + 1) = x n - a n • (g (x n) + β n)) (hx_mem_Q : ∀ n, x n ∈ Q)
    {τ : ℕ → ℕ} (hτ_mono : ∀ m, τ m ≤ τ (m + 1))
    (hτ_upper : ∀ m, stepClock a (τ (m + 1)) - stepClock a (τ m) ≤ T₀)
    (hτ_lower : ∀ m, T₀ / 2 < stepClock a (τ (m + 1)) - stepClock a (τ m))
    {e : ℕ → ℝ} (he_bound_k : ∀ m, ∀ k ∈ Finset.Icc (τ m) (τ (m + 1)),
      ‖∑ i ∈ Finset.Ico k (τ (m + 1)), a i • β i‖ ≤ e m) :
    let D : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.Ico (τ m) (τ (m + 1)), a k * ‖g (x k)‖ ^ 2
    let z : ℕ → ℕ → E := fun m k ↦ x k - ∑ i ∈ Finset.Ico k (τ (m + 1)), a i • β i
    (∀ m, ∀ k ∈ Finset.Ico (τ m) (τ (m + 1)), z m (k + 1) - z m k = -(a k • g (x k))) ∧
    (∀ m, ∀ k ∈ Finset.Icc (τ m) (τ (m + 1)), ‖x k - x (τ m)‖ ≤ √T₀ * √(D m) + 2 * e m) ∧
    (∀ m, ‖g (x (τ m))‖ ^ 2 ≤ (6 / T₀) * D m + (8 * L / T₀) * e m ^ 2) := by
  intro D z
  have hL0 : 0 < L := zero_lt_one.trans_le hL_pos
  have hT₀_pos : 0 < T₀ := by rw [hT₀_def]; positivity
  have hD_nn : ∀ m, 0 ≤ D m := fun _ ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha_nn k) (sq_nonneg _)
  have hz_step : ∀ m, ∀ k ∈ Finset.Ico (τ m) (τ (m + 1)),
      z m (k + 1) - z m k = -(a k • g (x k)) := fun m k hk ↦ by
    have hsum_split : ∑ i ∈ Finset.Ico k (τ (m + 1)), a i • β i =
        a k • β k + ∑ i ∈ Finset.Ico (k + 1) (τ (m + 1)), a i • β i := by
      rw [← Finset.sum_Ico_consecutive _ (Nat.le_succ k) (Finset.mem_Ico.mp hk).2,
        Nat.Ico_succ_singleton, Finset.sum_singleton]
    dsimp [z]; rw [hrec k, hsum_split, smul_add]; abel
  have hz_diff : ∀ m k, τ m ≤ k → k ≤ τ (m + 1) →
      z m k - z m (τ m) = -∑ j ∈ Finset.Ico (τ m) k, a j • g (x j) := by
    intro m k hτk hkτ1; revert hkτ1
    induction k, hτk using Nat.le_induction with
    | base => intro _; simp
    | succ j hτj ih =>
      intro hj1; have hst := hz_step m j (Finset.mem_Ico.mpr ⟨hτj, hj1⟩)
      have ih' := ih (Nat.le_of_succ_le hj1)
      rw [Finset.sum_Ico_succ_top hτj, show z m (j + 1) - z m (τ m) =
        (z m (j + 1) - z m j) + (z m j - z m (τ m)) by abel, hst, ih']; abel
  have hx_osc : ∀ m, ∀ k ∈ Finset.Icc (τ m) (τ (m + 1)),
      ‖x k - x (τ m)‖ ≤ √T₀ * √(D m) + 2 * e m := fun m k hk ↦ by
    obtain ⟨hτk, hkτ1⟩ := Finset.mem_Icc.mp hk
    have hz_norm : ‖z m k - z m (τ m)‖ ≤ √T₀ * √(D m) := by
      rw [hz_diff m k hτk hkτ1, norm_neg]
      refine ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ show ‖a j • g (x j)‖ ≤
          √(a j) * (√(a j) * ‖g (x j)‖) by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha_nn j), ← mul_assoc,
          Real.mul_self_sqrt (ha_nn j)]).trans <|
        sum_mul_le_sqrt_mul_sqrt (Finset.Ico (τ m) k) (fun _ _ ↦ Real.sqrt_nonneg _)
          (fun _ _ ↦ by positivity) hT₀_pos.le (hD_nn m)
          (by rw [show ∑ j ∈ Finset.Ico (τ m) k, √(a j) ^ 2 = ∑ j ∈ Finset.Ico (τ m) k, a j from
                Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (ha_nn j)]
              exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hkτ1)
                fun j _ _ ↦ ha_nn j).trans
                ((stepClock_sub_of_le (hτ_mono m)).symm.le.trans (hτ_upper m)))
          (by rw [show ∑ j ∈ Finset.Ico (τ m) k, (√(a j) * ‖g (x j)‖) ^ 2 =
                ∑ j ∈ Finset.Ico (τ m) k, a j * ‖g (x j)‖ ^ 2 from
                Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (ha_nn j)]]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hkτ1)
                fun j _ _ ↦ mul_nonneg (ha_nn j) (sq_nonneg _))
    rw [show x k - x (τ m) = (z m k - z m (τ m)) +
      (∑ i ∈ Finset.Ico k (τ (m + 1)), a i • β i) -
      (∑ i ∈ Finset.Ico (τ m) (τ (m + 1)), a i • β i) by dsimp [z]; abel]
    have htri := (norm_sub_le ((z m k - z m (τ m)) + ∑ i ∈ Finset.Ico k (τ (m + 1)), a i • β i)
      (∑ i ∈ Finset.Ico (τ m) (τ (m + 1)), a i • β i)).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith [he_bound_k m k hk, he_bound_k m (τ m) (Finset.mem_Icc.mpr ⟨le_rfl, hτ_mono m⟩)]
  refine ⟨hz_step, hx_osc, fun m ↦ ?_⟩
  have hpt : ∀ k ∈ Finset.Ico (τ m) (τ (m + 1)), a k * ‖g (x (τ m))‖ ^ 2 ≤
      2 * (a k * ‖g (x k)‖ ^ 2) + a k * (4 * L ^ 2 * T₀ * D m + 16 * L ^ 2 * e m ^ 2) := by
    intro k hk
    have hk_Icc : k ∈ Finset.Icc (τ m) (τ (m + 1)) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2.le⟩
    have htri_g : ‖g (x (τ m))‖ ≤ ‖g (x k)‖ + ‖g (x k) - g (x (τ m))‖ := by
      simpa only [norm_sub_rev] using norm_le_insert' (g (x (τ m))) (g (x k))
    have hlip_k := htri_g.trans (add_le_add le_rfl ((hg_on _ (hx_mem_Q _) _ (hx_mem_Q _)).trans
      (mul_le_mul_of_nonneg_left (hx_osc m k hk_Icc) hL0.le)))
    have hsq_k : ‖g (x (τ m))‖ ^ 2 ≤
        2 * ‖g (x k)‖ ^ 2 + 4 * L ^ 2 * T₀ * D m + 16 * L ^ 2 * e m ^ 2 := by
      have h0 := pow_le_pow_left₀ (norm_nonneg _) hlip_k 2
      have h3 : (√T₀ * √(D m)) ^ 2 = T₀ * D m := by
        rw [mul_pow, Real.sq_sqrt hT₀_pos.le, Real.sq_sqrt (hD_nn m)]
      nlinarith [sq_nonneg (‖g (x k)‖ - L * (√T₀ * √(D m) + 2 * e m)),
        sq_nonneg (√T₀ * √(D m) - 2 * e m)]
    linarith [mul_le_mul_of_nonneg_left hsq_k (ha_nn k)]
  have hsum_pt := Finset.sum_le_sum hpt
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← stepClock_sub_of_le (hτ_mono m), mul_add] at hsum_pt
  set Δm := stepClock a (τ (m + 1)) - stepClock a (τ m)
  have hLT₀ : L * T₀ ≤ 1 / 4 := by
    rw [hT₀_def, mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hLΔ : L * Δm ≤ 1 / 4 := (mul_le_mul_of_nonneg_left (hτ_upper m) hL0.le).trans hLT₀
  have hcoef1 : Δm * (4 * L ^ 2 * T₀ * D m) ≤ D m := by
    have h4 : 4 * (L * T₀) * (L * Δm) ≤ 1 := by
      have h1 : 0 ≤ L * T₀ := by positivity
      have h2 : 0 ≤ L * Δm := mul_nonneg hL0.le ((half_pos hT₀_pos).le.trans (hτ_lower m).le)
      nlinarith
    exact (show Δm * (4 * L ^ 2 * T₀ * D m) = (4 * (L * T₀) * (L * Δm)) * D m by ring).le.trans
      ((mul_le_mul_of_nonneg_right h4 (hD_nn m)).trans_eq (one_mul _))
  have hcoef2 : Δm * (16 * L ^ 2 * e m ^ 2) ≤ 4 * L * e m ^ 2 := by
    rw [show Δm * (16 * L ^ 2 * e m ^ 2) = 16 * L * (L * Δm) * e m ^ 2 by ring]
    nlinarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLΔ (by positivity : 0 ≤ 16 * L)) (sq_nonneg (e m))]
  have hT2 : (T₀ / 2) * ‖g (x (τ m))‖ ^ 2 ≤ 3 * D m + 4 * L * e m ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right (hτ_lower m).le (sq_nonneg ‖g (x (τ m))‖)]
  exact (show ‖g (x (τ m))‖ ^ 2 = (2 / T₀) * ((T₀ / 2) * ‖g (x (τ m))‖ ^ 2) by
    field_simp [hT₀_pos.ne']).le.trans
    ((mul_le_mul_of_nonneg_left hT2 (by positivity)).trans_eq (by ring))

private lemma shadow_osc_and_descent {f : E → ℝ} {g : E → E} {Q : Set E} (hQ_conv : Convex ℝ Q)
    (hf_deriv : ∀ y, HasFDerivAt f (innerSL ℝ (g y)) y) {L T₀ : ℝ} (hL_pos : 1 ≤ L)
    (hT₀_def : T₀ = 1 / (4 * (L + 1))) (hg_on : ∀ u ∈ Q, ∀ v ∈ Q, ‖g u - g v‖ ≤ L * ‖u - v‖)
    {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) (ha_zero : Tendsto a atTop (𝓝 0))
    {x β : ℕ → E} (hrec : ∀ n, x (n + 1) = x n - a n • (g (x n) + β n))
    (hx_mem_Q : ∀ n, x n ∈ Q) {τ : ℕ → ℕ} (hτ_mono : ∀ m, τ m ≤ τ (m + 1))
    (hτ_top : Tendsto τ atTop atTop)
    (hτ_upper : ∀ m, stepClock a (τ (m + 1)) - stepClock a (τ m) ≤ T₀)
    (hτ_lower : ∀ m, T₀ / 2 < stepClock a (τ (m + 1)) - stepClock a (τ m))
    {e : ℕ → ℝ} (he_nn : ∀ m, 0 ≤ e m)
    (he_bound_k : ∀ m, ∀ k ∈ Finset.Icc (τ m) (τ (m + 1)),
      ‖∑ i ∈ Finset.Ico k (τ (m + 1)), a i • β i‖ ≤ e m)
    (hz_mem_Q : ∀ m, ∀ k ∈ Finset.Icc (τ m) (τ (m + 1)),
      x k - ∑ i ∈ Finset.Ico k (τ (m + 1)), a i • β i ∈ Q) :
    let D : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.Ico (τ m) (τ (m + 1)), a k * ‖g (x k)‖ ^ 2
    (∀ m, ∀ k ∈ Finset.Icc (τ m) (τ (m + 1)), ‖x k - x (τ m)‖ ≤ √T₀ * √(D m) + 2 * e m) ∧
    ∃ C₃ > 0, (∀ m, ‖g (x (τ m))‖ ≤ C₃ * (√(D m) + e m)) ∧
    ∃ C₂ > 0, ∃ m₁ : ℕ, ∀ m ≥ m₁,
      f (x (τ (m + 1))) - f (x (τ m)) ≤ -(1 / 8 : ℝ) * D m + C₂ * e m ^ 2 := by
  intro D
  have hL0 : 0 < L := zero_lt_one.trans_le hL_pos
  have hT₀_pos : 0 < T₀ := by rw [hT₀_def]; positivity
  have hD_nn : ∀ m, 0 ≤ D m := fun _ ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha_nn k) (sq_nonneg _)
  let z : ℕ → ℕ → E := fun m k ↦ x k - ∑ i ∈ Finset.Ico k (τ (m + 1)), a i • β i
  obtain ⟨hz_step, hx_osc, hg_τ_sq⟩ := shadow_osc_and_grad_sq (T₀ := T₀) hL_pos hT₀_def hg_on
    ha_nn hrec hx_mem_Q hτ_mono hτ_upper hτ_lower he_bound_k
  let C₃ : ℝ := √(6 / T₀ + 8 * L / T₀) + 1; have hC₃_pos : 0 < C₃ := by dsimp [C₃]; positivity
  have hg_τ_le : ∀ m, ‖g (x (τ m))‖ ≤ C₃ * (√(D m) + e m) := fun m ↦ by
    have hc_nn : 0 ≤ 6 / T₀ + 8 * L / T₀ := by positivity
    have hde : D m + e m ^ 2 ≤ (√(D m) + e m) ^ 2 := by
      rw [add_sq, Real.sq_sqrt (hD_nn m)]; linarith [mul_nonneg (Real.sqrt_nonneg (D m)) (he_nn m)]
    have h1 : (6 / T₀) * D m + (8 * L / T₀) * e m ^ 2 ≤
        (6 / T₀ + 8 * L / T₀) * (D m + e m ^ 2) := by
      linarith [show 0 ≤ (6 / T₀) * e m ^ 2 by positivity,
        show 0 ≤ (8 * L / T₀) * D m by have := hD_nn m; positivity]
    have h2 : 6 / T₀ + 8 * L / T₀ ≤ C₃ ^ 2 := by
      dsimp [C₃]; rw [add_sq, Real.sq_sqrt hc_nn]; linarith [Real.sqrt_nonneg (6 / T₀ + 8 * L / T₀)]
    have hsq : ‖g (x (τ m))‖ ^ 2 ≤ (C₃ * (√(D m) + e m)) ^ 2 := by
      rw [mul_pow]; exact ((hg_τ_sq m).trans h1).trans
        (mul_le_mul h2 hde (add_nonneg (hD_nn m) (sq_nonneg _)) (sq_nonneg _))
    have hrhs_nn : 0 ≤ C₃ * (√(D m) + e m) :=
      mul_nonneg hC₃_pos.le (add_nonneg (Real.sqrt_nonneg _) (he_nn m))
    rwa [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hrhs_nn,
      Real.sqrt_le_sqrt_iff (sq_nonneg _)]
  obtain ⟨N₂, hN₂⟩ := (ha_zero.eventually (gt_mem_nhds
    (show 0 < 1 / (2 * L) by positivity))).exists_forall_of_atTop
  obtain ⟨m₁, hm₁⟩ := (hτ_top.eventually_ge_atTop N₂).exists_forall_of_atTop
  let C₂ : ℝ := T₀ * L ^ 2 + L / 6 + 12 / T₀ + L + 1
  refine ⟨hx_osc, C₃, hC₃_pos, hg_τ_le, C₂, by dsimp [C₂]; positivity, m₁, fun m hm ↦ ?_⟩
  have hz_step_f : ∀ k ∈ Finset.Ico (τ m) (τ (m + 1)),
      f (z m (k + 1)) - f (z m k) ≤ -(1 / 4 : ℝ) * (a k * ‖g (x k)‖ ^ 2) +
        a k * (L ^ 2 * e m ^ 2) := fun k hk ↦ by
    obtain ⟨hτk, hkτ1⟩ := Finset.mem_Ico.mp hk
    have hzk_Q : z m k ∈ Q := hz_mem_Q m k (Finset.mem_Icc.mpr ⟨hτk, hkτ1.le⟩)
    have hzk1_Q : z m (k + 1) ∈ Q :=
      hz_mem_Q m (k + 1) (Finset.mem_Icc.mpr ⟨hτk.trans (Nat.le_succ k), hkτ1⟩)
    have hdesc := abs_sub_inner_le_of_lipschitzOn hQ_conv hf_deriv hL0.le hg_on hzk1_Q hzk_Q
    have h1 : f (z m (k + 1)) - f (z m k) ≤
        inner ℝ (g (z m k)) (z m (k + 1) - z m k) + L * ‖z m (k + 1) - z m k‖ ^ 2 := by
      linarith [(abs_le.mp hdesc).2]
    rw [hz_step m k hk, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (ha_nn k), mul_pow] at h1
    have hzk_xk : ‖z m k - x k‖ ≤ e m := by
      dsimp [z]; rw [sub_sub_cancel_left, norm_neg]
      exact he_bound_k m k (Finset.mem_Icc.mpr ⟨hτk, hkτ1.le⟩)
    have hg_diff := (hg_on _ hzk_Q _ (hx_mem_Q k)).trans (mul_le_mul_of_nonneg_left hzk_xk hL0.le)
    have hin_split : -inner ℝ (g (z m k)) (g (x k)) ≤
        -(3 / 4 : ℝ) * ‖g (x k)‖ ^ 2 + L ^ 2 * e m ^ 2 := by
      have hdecomp : inner ℝ (g (z m k)) (g (x k)) =
          ‖g (x k)‖ ^ 2 + inner ℝ (g (z m k) - g (x k)) (g (x k)) := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
      have hcs := (neg_le_abs (inner ℝ (g (z m k) - g (x k)) (g (x k)))).trans
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hg_diff (norm_nonneg _)))
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * ‖g (x k)‖ - L * e m)]
    have hLa : L * a k ≤ 1 / 2 := by
      have hmul := mul_lt_mul_of_pos_left (hN₂ k ((hm₁ m hm).trans hτk)) hL0
      rw [show L * (1 / (2 * L)) = 1 / 2 by field_simp [hL0.ne']] at hmul; exact hmul.le
    have hquad_ak : L * (a k ^ 2 * ‖g (x k)‖ ^ 2) ≤ (1 / 2 : ℝ) * (a k * ‖g (x k)‖ ^ 2) := by
      rw [show L * (a k ^ 2 * ‖g (x k)‖ ^ 2) = (L * a k) * (a k * ‖g (x k)‖ ^ 2) by ring]
      exact mul_le_mul_of_nonneg_right hLa (mul_nonneg (ha_nn k) (sq_nonneg _))
    nlinarith [mul_le_mul_of_nonneg_left hin_split (ha_nn k)]
  have hsum_z := Finset.sum_le_sum hz_step_f
  rw [sum_Ico_succ_sub (fun k ↦ f (z m k)) (hτ_mono m), show z m (τ (m + 1)) = x (τ (m + 1)) by
    simp [z], Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← stepClock_sub_of_le (a := a) (hτ_mono m)] at hsum_z
  have hpart1 : f (x (τ (m + 1))) - f (z m (τ m)) ≤ -(1 / 4 : ℝ) * D m + T₀ * L ^ 2 * e m ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right (hτ_upper m) (mul_nonneg (sq_nonneg L) (sq_nonneg (e m)))]
  have hpart2 : f (z m (τ m)) - f (x (τ m)) ≤
      (1 / 8 : ℝ) * D m + (L / 6 + 12 / T₀ + L) * e m ^ 2 := by
    have hz0_Q : z m (τ m) ∈ Q := hz_mem_Q m (τ m) (Finset.mem_Icc.mpr ⟨le_rfl, hτ_mono m⟩)
    have hdesc0 := abs_sub_inner_le_of_lipschitzOn hQ_conv hf_deriv hL0.le hg_on
      hz0_Q (hx_mem_Q (τ m))
    have hd0 : ‖z m (τ m) - x (τ m)‖ ≤ e m := by
      dsimp [z]; rw [sub_sub_cancel_left, norm_neg]
      exact he_bound_k m (τ m) (Finset.mem_Icc.mpr ⟨le_rfl, hτ_mono m⟩)
    have hin0 := (le_abs_self (inner ℝ (g (x (τ m))) (z m (τ m) - x (τ m)))).trans
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hd0 (norm_nonneg _)))
    have hsq0 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd0 2) hL0.le
    have hyoung0 : ‖g (x (τ m))‖ * e m ≤ (T₀ / 48) * ‖g (x (τ m))‖ ^ 2 + (12 / T₀) * e m ^ 2 := by
      have hy := div_nonneg (sq_nonneg (T₀ * ‖g (x (τ m))‖ - 24 * e m))
        (show 0 ≤ 48 * T₀ by positivity)
      field_simp [hT₀_pos.ne'] at hy ⊢; linarith
    have hsub_g := mul_le_mul_of_nonneg_left (hg_τ_sq m) (show 0 ≤ T₀ / 48 by positivity)
    rw [show (T₀ / 48) * ((6 / T₀) * D m + (8 * L / T₀) * e m ^ 2) =
      (1 / 8 : ℝ) * D m + (L / 6) * e m ^ 2 by field_simp [hT₀_pos.ne']; ring] at hsub_g
    linarith [(abs_le.mp hdesc0).2]
  have hC₂_ge : T₀ * L ^ 2 + (L / 6 + 12 / T₀ + L) ≤ C₂ := by dsimp [C₂]; linarith
  nlinarith [sq_nonneg (e m)]

end ShadowHelpers

private lemma exists_greedy_milestones {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_zero : Tendsto a atTop (𝓝 0)) (ha_div : ¬ Summable a)
    {r C₁ T₀ : ℝ} (hr : 1 < r) (hC₁_pos : 0 < C₁) (hT₀_pos : 0 < T₀) (hT₀_le1 : T₀ ≤ 1)
    {β : ℕ → E} {N₀ : ℕ} (hN₀ : ∀ n ≥ N₀, 1 ≤ n ∧ ∀ k ≥ n, stepClock a k - stepClock a n ≤ 1 →
      ‖∑ i ∈ Finset.Ico n k, a i • β i‖ ≤ (C₁ - 1) * stepClock a n ^ (-r)) :
    ∃ (τ : ℕ → ℕ) (e : ℕ → ℝ) (C_e : ℝ), 0 < C_e ∧ (∀ m, τ m ≤ τ (m + 1)) ∧
      Tendsto τ atTop atTop ∧ (∀ m, stepClock a (τ (m + 1)) - stepClock a (τ m) ≤ T₀) ∧
      (∀ m, T₀ / 2 < stepClock a (τ (m + 1)) - stepClock a (τ m)) ∧ (∀ m, 0 ≤ e m) ∧
      (∀ m, e m ≤ C₁ * a 0 ^ (-r)) ∧ (∀ m, e m ≤ C_e * ((m : ℝ) + 1) ^ (-r)) ∧
      ∀ m, ∀ k ∈ Finset.Icc (τ m) (τ (m + 1)),
        ‖∑ i ∈ Finset.Ico k (τ (m + 1)), a i • β i‖ ≤ e m := by
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ (ha_pos n).le
  obtain ⟨N₁, hN₁⟩ := ((eventually_ge_atTop N₀).and
    (ha_zero.eventually (gt_mem_nhds (half_pos hT₀_pos)))).exists_forall_of_atTop
  let τ : ℕ → ℕ := fun m ↦ Nat.rec N₁ (fun _ prev ↦ stepClockHorizon a prev T₀) m
  have hτ_mono : ∀ m, τ m ≤ τ (m + 1) := fun m ↦ le_stepClockHorizon a (τ m) T₀
  have hτ_ge_N₁ : ∀ m, N₁ ≤ τ m := fun m ↦ by
    induction m with | zero => exact le_rfl | succ k ih => exact ih.trans (hτ_mono k)
  have hτ_upper : ∀ m, stepClock a (τ (m + 1)) - stepClock a (τ m) ≤ T₀ :=
    fun m ↦ stepClock_stepClockHorizon_sub_le (τ m) hT₀_pos
  have hτ_lower : ∀ m, T₀ / 2 < stepClock a (τ (m + 1)) - stepClock a (τ m) := fun m ↦ by
    have hgt := lt_stepClock_stepClockHorizon_succ ha_nn ha_div (τ m) hT₀_pos
    change T₀ < stepClock a (τ (m + 1) + 1) - stepClock a (τ m) at hgt
    rw [stepClock_succ] at hgt; linarith [(hN₁ (τ (m + 1)) (hτ_ge_N₁ (m + 1))).2]
  have hτ_top : Tendsto τ atTop atTop := (strictMono_nat_of_lt_succ fun m ↦ by
    by_contra hle; push Not at hle
    have hlow := hτ_lower m; rw [le_antisymm hle (hτ_mono m), sub_self] at hlow
    linarith).tendsto_atTop
  let c₀ : ℝ := min (a 0) (T₀ / 2); have hc₀_pos : 0 < c₀ := lt_min (ha_pos 0) (half_pos hT₀_pos)
  have hclock_τ : ∀ m : ℕ, c₀ * ((m : ℝ) + 1) ≤ stepClock a (τ m) := fun m ↦ by
    induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_add, mul_one]
      exact (min_le_left _ _).trans
        ((stepClock_one a).symm.le.trans (stepClock_mono ha_nn (hN₀ N₁ (hN₁ N₁ le_rfl).1).1))
    | succ k ih =>
      have hlow := (hτ_lower k).le; have hc_le : c₀ ≤ T₀ / 2 := min_le_right _ _; push_cast
      nlinarith
  let efn : ℕ → ℕ → ℝ := fun m k ↦ ‖∑ i ∈ Finset.Ico k (τ (m + 1)), a i • β i‖
  let e : ℕ → ℝ := fun m ↦ ((Finset.Icc (τ m) (τ (m + 1))).image (efn m)).max'
    (Finset.image_nonempty.mpr ⟨τ (m + 1), Finset.mem_Icc.mpr ⟨hτ_mono m, le_rfl⟩⟩)
  have he_bound_k : ∀ m, ∀ k ∈ Finset.Icc (τ m) (τ (m + 1)), efn m k ≤ e m :=
    fun m k hk ↦ Finset.le_max' _ (efn m k) (Finset.mem_image_of_mem (efn m) hk)
  have he_nn : ∀ m, 0 ≤ e m := fun m ↦ by
    simpa [efn] using he_bound_k m (τ (m + 1)) (Finset.mem_Icc.mpr ⟨hτ_mono m, le_rfl⟩)
  have he_clock : ∀ m, e m ≤ C₁ * stepClock a (τ m) ^ (-r) := fun m ↦
    Finset.max'_le _ _ _ fun v hv ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv; obtain ⟨hτk, hkτ1⟩ := Finset.mem_Icc.mp hk
      have h1 := (hN₀ k ((hN₁ N₁ le_rfl).1.trans ((hτ_ge_N₁ m).trans hτk))).2 (τ (m + 1)) hkτ1
        (by linarith [hτ_upper m, stepClock_mono ha_nn hτk, hT₀_le1])
      have hclock_pos : 0 < stepClock a (τ m) :=
        (mul_pos hc₀_pos (by positivity)).trans_le (hclock_τ m)
      have hck_pos : 0 < stepClock a k := hclock_pos.trans_le (stepClock_mono ha_nn hτk)
      have hrp := Real.rpow_le_rpow_of_nonpos (z := -r) hclock_pos
        (stepClock_mono ha_nn hτk) (by linarith)
      exact h1.trans (mul_le_mul (by linarith) hrp (Real.rpow_nonneg hck_pos.le _) hC₁_pos.le)
  let C_e : ℝ := C₁ * c₀ ^ (-r)
  refine ⟨τ, e, C_e, by dsimp [C_e]; positivity, hτ_mono, hτ_top, hτ_upper, hτ_lower, he_nn,
    fun m ↦ (he_clock m).trans <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (z := -r) (ha_pos 0)
        ((stepClock_one a).symm.le.trans
          (stepClock_mono ha_nn ((hN₀ N₁ (hN₁ N₁ le_rfl).1).1.trans (hτ_ge_N₁ m))))
        (by linarith)) hC₁_pos.le,
    fun m ↦ ?_, he_bound_k⟩
  have hrp := Real.rpow_le_rpow_of_nonpos (z := -r) (mul_pos hc₀_pos (by positivity))
    (hclock_τ m) (by linarith)
  rw [Real.mul_rpow hc₀_pos.le (show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity)] at hrp
  have hmul_c := mul_le_mul_of_nonneg_left hrp hC₁_pos.le
  rw [← mul_assoc] at hmul_c; exact (he_clock m).trans hmul_c

end LojasiewiczHelpers

/-- Discrete Łojasiewicz stochastic gradient convergence theorem: in any proper real Hilbert space
`E` (in particular `EuclideanSpace ℝ ι` for `[Fintype ι]`), if `a` is a positive vanishing
non-summable step-size schedule, `f` has Fréchet gradient `g` which is Lipschitz on compact sets,
`(f, g)` satisfies `ProbabilityTheory.SatisfiesLojasiewiczOn` on every compact set, `x` satisfies
`x (n + 1) = x n - a n • (g (x n) + β n)` and is bounded in norm, and there exist `r > 1` and `B`
bounding all weighted unit-window noise sums `∑ i ∈ Ico n (k + 1), (a i * stepClock a i ^ r) • β i`
for `n ≤ k < stepClockHorizon a n 1` eventually in `n`, then `x` converges to some stationary point
`xStar` with `g xStar = 0`. -/
theorem tendsto_and_grad_eq_zero_of_lojasiewicz_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {f : E → ℝ} {g : E → E} {a : ℕ → ℝ}
    {x β : ℕ → E} (ha_pos : ∀ n, 0 < a n) (ha_zero : Tendsto a atTop (𝓝 0))
    (ha_div : ¬ Summable a) (hf_deriv : ∀ y, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hg_lip : ∀ K : Set E, IsCompact K → ∃ L : ℝ≥0, LipschitzOnWith L g K)
    (h_loj : ∀ Q : Set E, IsCompact Q → SatisfiesLojasiewiczOn f g Q)
    (hrec : ∀ n, x (n + 1) = x n - a n • (g (x n) + β n))
    (hx_bdd : BddAbove (Set.range fun n ↦ ‖x n‖))
    (h_noise : ∃ r > (1 : ℝ), ∃ B : ℝ, ∀ᶠ n in atTop, ∀ k, n ≤ k → k < stepClockHorizon a n 1 →
      ‖∑ i ∈ Finset.Ico n (k + 1), (a i * stepClock a i ^ r) • β i‖ ≤ B) :
    ∃ xStar : E, Tendsto x atTop (𝓝 xStar) ∧ g xStar = 0 := by
  classical
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ (ha_pos n).le
  obtain ⟨r, hr, B_raw, hB_raw⟩ := h_noise
  obtain ⟨C₀, hC₀_nn, hwin_ev⟩ := eventually_norm_sum_smul_le_stepClock_rpow_neg ha_pos ha_div
    (zero_lt_one.trans hr).le ⟨B_raw, hB_raw⟩
  let C₁ : ℝ := C₀ + 1; have hC₁_pos : 0 < C₁ := by dsimp [C₁]; linarith
  obtain ⟨N₀, hN₀⟩ := ((eventually_ge_atTop 1).and hwin_ev).exists_forall_of_atTop
  obtain ⟨M_raw, hM_raw⟩ := hx_bdd; let M_x : ℝ := max M_raw 0
  have hx_norm : ∀ n, ‖x n‖ ≤ M_x := fun n ↦ (hM_raw ⟨n, rfl⟩).trans (le_max_left _ _)
  let R_Q : ℝ := M_x + C₁ * a 0 ^ (-r) + 1; let Q : Set E := Metric.closedBall 0 R_Q
  have hQ_comp : IsCompact Q := isCompact_closedBall 0 R_Q
  have hQ_conv : Convex ℝ Q := convex_closedBall 0 R_Q
  obtain ⟨L₀, hL₀_lip⟩ := hg_lip Q hQ_comp; let L : ℝ := (L₀ : ℝ) + 1
  have hL_pos : 1 ≤ L := by dsimp [L]; exact le_add_of_nonneg_left L₀.coe_nonneg
  have hg_on : ∀ u ∈ Q, ∀ v ∈ Q, ‖g u - g v‖ ≤ L * ‖u - v‖ := fun u hu v hv ↦ by
    have h0 := hL₀_lip.dist_le_mul u hu v hv; rw [dist_eq_norm, dist_eq_norm] at h0
    exact h0.trans (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _))
  let T₀ : ℝ := 1 / (4 * (L + 1)); have hT₀_pos : 0 < T₀ := by dsimp [T₀]; positivity
  have hT₀_le1 : T₀ ≤ 1 := by dsimp [T₀]; rw [div_le_one (by linarith)]; linarith
  obtain ⟨τ, e, C_e, hCe_pos, hτ_mono, hτ_top, hτ_upper, hτ_lower, he_nn, he_le_a0, he_decay,
    he_bound_k⟩ := exists_greedy_milestones ha_pos ha_zero ha_div hr hC₁_pos hT₀_pos hT₀_le1
      fun n hn ↦ ⟨(hN₀ n hn).1, fun k hnk hkw ↦ by simpa [C₁] using (hN₀ n hn).2 k hnk hkw⟩
  obtain ⟨he_sum, R, C_R, hCR_pos, hR_nn, hR_succ, hR_anti, hR_zero, hR_bound⟩ :=
    exists_tail_tsum_sq_bound he_nn hCe_pos hr he_decay
  have hx_mem_Q : ∀ n, x n ∈ Q := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have : 0 ≤ C₁ * a 0 ^ (-r) := by have := ha_pos 0; positivity
    dsimp [R_Q]; linarith [hx_norm n]
  have hz_mem_Q : ∀ m, ∀ k ∈ Finset.Icc (τ m) (τ (m + 1)),
      x k - ∑ i ∈ Finset.Ico k (τ (m + 1)), a i • β i ∈ Q := fun m k hk ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hzn := (norm_sub_le (x k) (∑ i ∈ Finset.Ico k (τ (m + 1)), a i • β i)).trans
      (add_le_add (hx_norm k) (he_bound_k m k hk))
    dsimp [R_Q]; linarith [he_le_a0 m]
  let D : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.Ico (τ m) (τ (m + 1)), a k * ‖g (x k)‖ ^ 2
  have hD_nn : ∀ m, 0 ≤ D m := fun _ ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha_nn k) (sq_nonneg _)
  obtain ⟨hx_osc, C₃, hC₃_pos, hg_τ_le, C₂, hC₂_pos, m₁, hf_descent⟩ :=
    shadow_osc_and_descent (T₀ := T₀) hQ_conv hf_deriv hL_pos rfl hg_on ha_nn ha_zero hrec hx_mem_Q
      hτ_mono hτ_top hτ_upper hτ_lower he_nn he_bound_k hz_mem_Q
  have hf_cont : Continuous f := Differentiable.continuous fun y ↦ (hf_deriv y).differentiableAt
  obtain ⟨B_f, hB_f⟩ : ∃ B_f : ℝ, ∀ y ∈ Q, B_f ≤ f y :=
    let ⟨B_f, hB_f⟩ := (hQ_comp.image hf_cont).bddBelow; ⟨B_f, fun y hy ↦ hB_f ⟨y, hy, rfl⟩⟩
  let Φ : ℕ → ℝ := fun m ↦ f (x (τ m)) + C₂ * R m
  have hΦ_step : ∀ m ≥ m₁, (1 / 8 : ℝ) * D m ≤ Φ m - Φ (m + 1) := fun m hm ↦ by
    dsimp [Φ]; rw [hR_succ m]; linarith [hf_descent m hm]
  have hΦ_anti : Antitone fun j ↦ Φ (j + m₁) := antitone_nat_of_succ_le fun j ↦ by
    rw [Nat.succ_add]; linarith [hΦ_step (j + m₁) (Nat.le_add_left m₁ j), hD_nn (j + m₁)]
  have hΦ_bdd : BddBelow (Set.range fun j ↦ Φ (j + m₁)) := ⟨B_f, by
    rintro _ ⟨j, rfl⟩; dsimp [Φ]
    linarith [hB_f _ (hx_mem_Q (τ (j + m₁))), mul_nonneg hC₂_pos.le (hR_nn (j + m₁))]⟩
  let cStar : ℝ := ⨅ j : ℕ, Φ (j + m₁)
  have hΦ_tendsto : Tendsto Φ atTop (𝓝 cStar) :=
    (tendsto_add_atTop_iff_nat m₁).mp (tendsto_atTop_ciInf hΦ_anti hΦ_bdd)
  have hcStar_le_Φ : ∀ m ≥ m₁, cStar ≤ Φ m := fun m hm ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm; rw [add_comm]; exact ciInf_le hΦ_bdd j
  have hfτ_tendsto : Tendsto (fun m ↦ f (x (τ m))) atTop (𝓝 cStar) := by
    have hsub := hΦ_tendsto.sub (show Tendsto (fun m ↦ C₂ * R m) atTop (𝓝 0) by
      simpa using hR_zero.const_mul C₂)
    rw [sub_zero] at hsub; exact hsub.congr fun _ ↦ add_sub_cancel_right _ _
  have hD_sum : Summable D := (summable_nat_add_iff m₁).mp <|
    summable_of_sum_range_le (fun j ↦ hD_nn (j + m₁)) (c := 8 * (Φ m₁ - B_f)) fun N ↦ by
      have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range N) ↦
        (by simpa only [Nat.add_right_comm j 1 m₁] using hΦ_step (j + m₁) (Nat.le_add_left m₁ j) :
          (1 / 8 : ℝ) * D (j + m₁) ≤ Φ (j + m₁) - Φ ((j + 1) + m₁))
      rw [← Finset.mul_sum, sum_range_sub_succ (fun j ↦ Φ (j + m₁)) N, zero_add] at h1
      have hlow : B_f ≤ Φ (N + m₁) := by
        dsimp [Φ]; linarith [hB_f _ (hx_mem_Q (τ (N + m₁))), mul_nonneg hC₂_pos.le (hR_nn (N + m₁))]
      linarith
  have hsqrtD_zero : Tendsto (fun m ↦ √(D m)) atTop (𝓝 0) := by
    have hc := (Real.continuous_sqrt.tendsto 0).comp hD_sum.tendsto_atTop_zero
    rwa [Real.sqrt_zero] at hc
  have he_zero : Tendsto e atTop (𝓝 0) := he_sum.tendsto_atTop_zero
  have hosc_zero : Tendsto (fun m ↦ √T₀ * √(D m) + 2 * e m) atTop (𝓝 0) := by
    simpa using (hsqrtD_zero.const_mul √T₀).add (he_zero.const_mul 2)
  have hde_zero : Tendsto (fun m ↦ C₃ * (√(D m) + e m)) atTop (𝓝 0) := by
    simpa using (hsqrtD_zero.add he_zero).const_mul C₃
  have hgτ_zero := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) hg_τ_le hde_zero)
  have hg_zero : Tendsto (fun n ↦ g (x n)) atTop (𝓝 0) :=
    tendsto_of_milestone_tendsto hτ_mono hτ_top hgτ_zero
      (by simpa only [mul_zero] using hosc_zero.const_mul L) fun m k hk ↦
      (hg_on _ (hx_mem_Q k) _ (hx_mem_Q (τ m))).trans (mul_le_mul_of_nonneg_left
        (hx_osc m k (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2.le⟩))
        (by linarith))
  have hcStar_mem : cStar ∈ f '' Q := by
    obtain ⟨y₀, hy₀_Q, φ, hφ_mono, hφ_lim⟩ := hQ_comp.isSeqCompact fun m ↦ hx_mem_Q (τ m)
    exact ⟨y₀, hy₀_Q, tendsto_nhds_unique ((hf_cont.tendsto y₀).comp hφ_lim)
      (hfτ_tendsto.comp hφ_mono.tendsto_atTop)⟩
  obtain ⟨δ, ⟨hδ0, _⟩, M_loj, hM_loj, μ₀, hμ₀, hLoj_Q⟩ := h_loj Q hQ_comp cStar hcStar_mem
  let μ : ℝ := min μ₀ 2; have hμ1 : 1 < μ := lt_min hμ₀ one_lt_two
  obtain ⟨m₂, hm₂⟩ := ((eventually_ge_atTop m₁).and
    (((by simpa using (hfτ_tendsto.sub_const cStar).abs :
      Tendsto (fun m ↦ |f (x (τ m)) - cStar|) atTop (𝓝 0)).eventually (gt_mem_nhds hδ0)).and
      (hde_zero.eventually (gt_mem_nhds zero_lt_one)))).exists_forall_of_atTop
  have hsqrtD_sum : Summable fun m ↦ √(D m) := by
    refine summable_sqrt_of_dyadic_lojasiewicz (fτ := fun m ↦ f (x (τ m))) (cStar := cStar)
      (m₂ := m₂) hD_nn he_nn he_sum hR_nn hR_anti hr hCR_pos
      hR_bound hC₂_pos hC₃_pos hM_loj hμ1 ?_ ?_ ?_
    · intro m hm; have hge := hcStar_le_Φ m (hm₂ m hm).1; dsimp [Φ] at hge; linarith
    · intro m hm; have hst := hΦ_step m (hm₂ m hm).1; dsimp [Φ] at hst; linarith
    · intro m hm; obtain ⟨_, hf_lt, hde_lt⟩ := hm₂ m hm
      have h1 := Real.rpow_le_rpow (norm_nonneg _) (hg_τ_le m) (zero_lt_one.trans hμ₀).le
      have h2 := Real.rpow_le_rpow_of_exponent_ge'
        (mul_nonneg hC₃_pos.le (add_nonneg (Real.sqrt_nonneg _) (he_nn m)))
        hde_lt.le (zero_lt_one.trans hμ1).le (min_le_left _ _)
      exact (hLoj_Q (x (τ m)) (hx_mem_Q (τ m)) hf_lt.le).trans
        (mul_le_mul_of_nonneg_left (h1.trans h2) (zero_le_one.trans hM_loj))
  have hdist_sum : Summable fun m ↦ dist (x (τ m)) (x (τ (m + 1))) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (fun m ↦ ?_)
      ((hsqrtD_sum.mul_left √T₀).add (he_sum.mul_left 2))
    rw [dist_comm, dist_eq_norm]
    exact hx_osc m (τ (m + 1)) (Finset.mem_Icc.mpr ⟨hτ_mono m, le_rfl⟩)
  obtain ⟨xStar, hxτ_lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdist_sum)
  have hx_lim : Tendsto x atTop (𝓝 xStar) :=
    tendsto_of_milestone_tendsto hτ_mono hτ_top hxτ_lim hosc_zero fun m k hk ↦
      hx_osc m k (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2.le⟩)
  have hxStar_Q : xStar ∈ Q :=
    Metric.isClosed_closedBall.mem_of_tendsto hx_lim (Eventually.of_forall hx_mem_Q)
  have hg_lim_star : Tendsto (fun n ↦ g (x n)) atTop (𝓝 (g xStar)) :=
    (hL₀_lip.continuousOn.continuousWithinAt hxStar_Q).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hx_lim, Eventually.of_forall hx_mem_Q⟩)
  exact ⟨xStar, hx_lim, tendsto_nhds_unique hg_lim_star hg_zero⟩

/-! ### Eventwise almost-everywhere corollary and step-noise alignment witness -/

/-- Eventwise almost-everywhere Łojasiewicz stochastic gradient convergence: on any measure space
`(Ω, mΩ, μ)`, if `X_{n+1}(ω) = X_n(ω) - a_n • (g(X_n(ω)) + β_n(ω))` holds `μ`-almost everywhere and
there exists `r > 1` such that `μ`-almost everywhere on `{ω | BddAbove (range fun n ↦ ‖X n ω‖)}`
the `stepClock a ^ r`-weighted unit-window noise sums are eventually bounded, then `μ`-almost
everywhere on `{ω | BddAbove (range fun n ↦ ‖X n ω‖)}` the trajectory `n ↦ X n ω` converges to a
stationary point `xStar` with `g xStar = 0`. -/
theorem ae_exists_tendsto_and_grad_eq_zero_of_lojasiewicz_gradient {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {f : E → ℝ} {g : E → E} {a : ℕ → ℝ} {X β : ℕ → Ω → E}
    (ha_pos : ∀ n, 0 < a n) (ha_zero : Tendsto a atTop (𝓝 0)) (ha_div : ¬ Summable a)
    (hf_deriv : ∀ y, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hg_lip : ∀ K : Set E, IsCompact K → ∃ L : ℝ≥0, LipschitzOnWith L g K)
    (h_loj : ∀ Q : Set E, IsCompact Q → SatisfiesLojasiewiczOn f g Q)
    (hrec : ∀ᵐ ω ∂μ, ∀ n, X (n + 1) ω = X n ω - a n • (g (X n ω) + β n ω))
    {r : ℝ} (hr : 1 < r)
    (h_noise : ∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ ‖X n ω‖) →
      ∃ B : ℝ, ∀ᶠ n in atTop, ∀ k, n ≤ k → k < stepClockHorizon a n 1 →
        ‖∑ i ∈ Finset.Ico n (k + 1), (a i * stepClock a i ^ r) • β i ω‖ ≤ B) :
    ∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ ‖X n ω‖) →
      ∃ xStar : E, Tendsto (fun n ↦ X n ω) atTop (𝓝 xStar) ∧ g xStar = 0 := by
  filter_upwards [hrec, h_noise] with ω hω_rec hω_noise hω_bdd
  exact tendsto_and_grad_eq_zero_of_lojasiewicz_gradient ha_pos ha_zero ha_div hf_deriv hg_lip
    h_loj hω_rec hω_bdd ⟨r, hr, hω_noise hω_bdd⟩

/-- Sharpness of step-noise index alignment under the Łojasiewicz inequality: on
`EuclideanSpace ℝ (Fin 1)` with `f x = (1 / 2) * ‖x‖ ^ 2` (`g x = x`), there exist a positive
vanishing non-summable step-size schedule `a`, noise `β` satisfying
`Summable fun i ↦ ‖(a i * stepClock a i ^ 2) • β i‖`, and a bounded sequence `x` starting at
`x 0 = 0` governed by `x (n + 1) = x n - a (n + 1) • (x n + β n)` that fails to converge. -/
theorem exists_shifted_step_lojasiewicz_quadratic_not_tendsto :
    ∃ (a : ℕ → ℝ) (β x : ℕ → EuclideanSpace ℝ (Fin 1)),
      (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧ ¬ Summable a ∧
      Summable (fun i ↦ ‖(a i * stepClock a i ^ 2) • β i‖) ∧
      x 0 = 0 ∧ (∀ n, x (n + 1) = x n - a (n + 1) • (x n + β n)) ∧
      BddAbove (Set.range fun n ↦ ‖x n‖) ∧
      ¬ ∃ xStar : EuclideanSpace ℝ (Fin 1), Tendsto x atTop (𝓝 xStar) := by
  let a : ℕ → ℝ := fun n ↦
    if n % 2 = 0 then 1 / (((n / 2 : ℕ) : ℝ) + 2) else 1 / (((n / 2 : ℕ) : ℝ) + 2) ^ 5
  let u : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else if n % 2 = 0 then (-1 : ℝ) ^ (n / 2)
    else (1 - a n) * (if n - 1 = 0 then 0 else (-1 : ℝ) ^ ((n - 1) / 2))
  let b_sc : ℕ → ℝ := fun n ↦
    if n % 2 = 0 then 0
    else (((n / 2 : ℕ) : ℝ) + 2) * u n - (((n / 2 : ℕ) : ℝ) + 3) * (-1 : ℝ) ^ (n / 2 + 1)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let β : ℕ → EuclideanSpace ℝ (Fin 1) := fun n ↦ b_sc n • e₀
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun n ↦ u n • e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have ha_even : ∀ k : ℕ, a (2 * k) = 1 / ((k : ℝ) + 2) := fun k ↦ by
    simp [a, Nat.mul_mod_right, Nat.mul_div_right _ zero_lt_two]
  have ha_odd : ∀ k : ℕ, a (2 * k + 1) = 1 / ((k : ℝ) + 2) ^ 5 := fun k ↦ by
    simp [a, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by dsimp [a]; split_ifs <;> positivity
  have ha_le_half : ∀ n, a n ≤ 1 / 2 := fun n ↦ by
    dsimp [a]; split_ifs
    · exact one_div_le_one_div_of_le zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) (n / 2)])
    · have h2 : (2 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) (n / 2)]
      exact one_div_le_one_div_of_le zero_lt_two
        (h2.trans (le_self_pow₀ (by linarith) (by norm_num)))
  have ha_zero : Tendsto a atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (ha_pos n).le) (fun n ↦ by
      have hn_le : (n : ℝ) + 1 ≤ 2 * (((n / 2 : ℕ) : ℝ) + 2) := by
        exact_mod_cast (show n + 1 ≤ 2 * (n / 2 + 2) by omega)
      have ha_le1 : a n ≤ 1 / (((n / 2 : ℕ) : ℝ) + 2) := by
        dsimp [a]; split_ifs; · exact le_rfl
        · exact one_div_le_one_div_of_le (by positivity)
            (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (n / 2)]) (by norm_num))
      rw [polyStepSize_apply, Real.rpow_one]
      exact ha_le1.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)))
      (isRobbinsMonroStepSize_polyStepSize_one zero_lt_two zero_lt_one).tendsto_zero
  have ha_div : ¬ Summable a := fun hs ↦ by
    have heven : Summable fun k : ℕ ↦ a (2 * k) :=
      hs.comp_injective fun _ _ h ↦ Nat.mul_left_cancel zero_lt_two h
    rw [show (fun k : ℕ ↦ a (2 * k)) = polyStepSize 1 2 1 by
      ext k; rw [ha_even k, polyStepSize_apply, Real.rpow_one],
      summable_polyStepSize_iff zero_lt_one zero_lt_two] at heven
    exact lt_irrefl 1 heven
  have hu_even_pos : ∀ k : ℕ, u (2 * (k + 1)) = (-1 : ℝ) ^ (k + 1) := fun k ↦ by
    simp [u, show 2 * (k + 1) ≠ 0 by omega, Nat.mul_mod_right, Nat.mul_div_right _ zero_lt_two]
  have hu_odd : ∀ k : ℕ, u (2 * k + 1) = (1 - a (2 * k + 1)) * u (2 * k) := fun k ↦ by
    by_cases hk0 : k = 0; · subst hk0; simp [u]
    · simp [u, show (2 * k + 1) % 2 = 1 by omega, show 2 * k ≠ 0 by omega, Nat.mul_mod_right]
  have hu_rec : ∀ n, u (n + 1) = u n - a (n + 1) * (u n + b_sc n) := fun n ↦ by
    by_cases hmod : n % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      rw [hu_odd k, show b_sc (2 * k) = 0 by simp [b_sc, Nat.mul_mod_right], add_zero]; ring
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, hu_even_pos k, ha_even (k + 1)]
      simp only [b_sc, show (2 * k + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte,
        show (2 * k + 1) / 2 = k by omega]; push_cast
      have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
      field_simp [hk3]; ring
  have hu_abs : ∀ n, |u n| ≤ 1 := fun n ↦ by
    by_cases hn0 : n = 0; · subst hn0; simp [u]
    · by_cases hmod : n % 2 = 0; · simp [u, hn0, hmod]
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
        rw [hu_odd k, abs_mul, abs_of_nonneg (by linarith [ha_le_half (2 * k + 1)])]
        have huk : |u (2 * k)| ≤ 1 := by
          by_cases hk0 : k = 0; · subst hk0; simp [u]
          · simp [u, show 2 * k ≠ 0 by omega, Nat.mul_mod_right]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ha_pos (2 * k + 1)])).trans huk
  have hnoise_sum : Summable fun i ↦ ‖(a i * stepClock a i ^ 2) • β i‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      ((summable_polyStepSize_iff (by norm_num : (0 : ℝ) < 12) zero_lt_one (p := 2)).mpr
        one_lt_two)
    rw [polyStepSize_apply, Real.rpow_two]
    by_cases hmod : i % 2 = 0
    · simp only [β, b_sc, hmod, ↓reduceIte, zero_smul, smul_zero, norm_zero]; positivity
    · obtain ⟨k, rfl⟩ : ∃ k, i = 2 * k + 1 := ⟨i / 2, by omega⟩
      have hclock_sq : stepClock a (2 * k + 1) ^ 2 ≤ ((k : ℝ) + 2) ^ 2 := by
        have hsum := Finset.sum_le_card_nsmul (Finset.range (2 * k + 1)) a (1 / 2)
          fun j _ ↦ ha_le_half j
        rw [Finset.card_range, nsmul_eq_mul, ← stepClock_def] at hsum; push_cast at hsum
        exact pow_le_pow_left₀ (stepClock_nonneg (fun j ↦ (ha_pos j).le) _) (by linarith) 2
      have hb_le : |b_sc (2 * k + 1)| ≤ 3 * ((k : ℝ) + 2) := by
        simp only [b_sc, show (2 * k + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte,
          show (2 * k + 1) / 2 = k by omega]
        have h1 : |((k : ℝ) + 2) * u (2 * k + 1)| ≤ (k : ℝ) + 2 := by
          rw [abs_mul, abs_of_pos (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (hu_abs _)
        have h2 : |((k : ℝ) + 3) * (-1 : ℝ) ^ (k + 1)| = (k : ℝ) + 3 := by
          rw [abs_mul, abs_of_pos (by positivity), abs_pow, abs_neg, abs_one, one_pow, mul_one]
        linarith [abs_sub (((k : ℝ) + 2) * u (2 * k + 1)) (((k : ℝ) + 3) * (-1 : ℝ) ^ (k + 1)),
          Nat.cast_nonneg (α := ℝ) k]
      rw [norm_smul, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (ha_pos _).le (sq_nonneg _)), ha_odd k]
      have h3k2 : 1 / ((k : ℝ) + 2) ^ 5 * stepClock a (2 * k + 1) ^ 2 * |b_sc (2 * k + 1)| ≤
          3 / ((k : ℝ) + 2) ^ 2 := by
        calc
          1 / ((k : ℝ) + 2) ^ 5 * stepClock a (2 * k + 1) ^ 2 * |b_sc (2 * k + 1)|
            ≤ 1 / ((k : ℝ) + 2) ^ 5 * ((k : ℝ) + 2) ^ 2 * (3 * ((k : ℝ) + 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hclock_sq (by positivity)) hb_le
                (abs_nonneg _) (by positivity)
          _ = 3 / ((k : ℝ) + 2) ^ 2 := by
              have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
              field_simp [hk2]
      refine h3k2.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hx_rec : ∀ n, x (n + 1) = x n - a (n + 1) • (x n + β n) := fun n ↦ by
    dsimp [x, β]; rw [hu_rec n, ← add_smul, smul_smul, sub_smul]
  have hx_bdd : BddAbove (Set.range fun n ↦ ‖x n‖) := ⟨1, by
    rintro _ ⟨n, rfl⟩; simp only [x, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
    exact hu_abs n⟩
  have hx_not_tendsto : ¬ ∃ xStar, Tendsto x atTop (𝓝 xStar) := by
    rintro ⟨xStar, hx_lim⟩
    have h_even : Tendsto (fun m : ℕ ↦ x (2 * (2 * m + 2))) atTop (𝓝 xStar) :=
      hx_lim.comp (strictMono_nat_of_lt_succ fun _ ↦ by omega).tendsto_atTop
    have h_odd : Tendsto (fun m : ℕ ↦ x (2 * (2 * m + 1))) atTop (𝓝 xStar) :=
      hx_lim.comp (strictMono_nat_of_lt_succ fun _ ↦ by omega).tendsto_atTop
    rw [show (fun m : ℕ ↦ x (2 * (2 * m + 2))) = fun _ ↦ e₀ from funext fun m ↦ by
      dsimp [x]; rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, hu_even_pos (2 * m + 1),
        Even.neg_one_pow ⟨m + 1, by omega⟩, one_smul]] at h_even
    rw [show (fun m : ℕ ↦ x (2 * (2 * m + 1))) = fun _ ↦ -e₀ from funext fun m ↦ by
      dsimp [x]; rw [hu_even_pos (2 * m), Odd.neg_one_pow ⟨m, rfl⟩, neg_one_smul]] at h_odd
    have heq_pm : e₀ = -e₀ := (tendsto_nhds_unique tendsto_const_nhds h_even).trans
      (tendsto_nhds_unique h_odd tendsto_const_nhds)
    have h2 : ‖e₀ - -e₀‖ = 0 := by rw [← heq_pm, sub_self, norm_zero]
    rw [sub_neg_eq_add, ← two_smul ℝ e₀, norm_smul, he₀_norm] at h2; norm_num at h2
  exact ⟨a, β, x, ha_pos, ha_zero, ha_div, hnoise_sum, by simp [x, u], hx_rec, hx_bdd,
    hx_not_tendsto⟩

end ProbabilityTheory

