module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Single-Server Lindley Recursions, Reich's Formula, and Kingman's Approximation

Deterministic and random calculus of single-server FIFO queueing recursions (Lindley's equation):
iterated waiting and server idle-time sequences, exact conservation and complementarity, the
shift-semigroup law, Reich's partial-sum supremum formula, monotonicity, $\ell^1$-Lipschitz
stability, shift invariance, positive homogeneity, subadditivity and convexity, measurability and
integrability on arbitrary measure spaces, deterministic $D/D/1$ fluid regimes, scheduled arrival
counts, traffic intensity, idle fraction, Kingman's $GI/G/1$ waiting-time approximation with exact
$D/G/1$ algebraic reduction, antitonicity, and strict convexity, and sharpness witnesses on `ℝ`.

## Main declarations

- `ProbabilityTheory.lindleyWait`, `ProbabilityTheory.lindleyIdle`,
  `ProbabilityTheory.lindleyPartialSum`: waiting times, idle times, and partial net-work sums.
- `ProbabilityTheory.lindleyWait_succ_sub_lindleyIdle_succ`,
  `ProbabilityTheory.lindleyWait_mul_lindleyIdle_eq_zero`,
  `ProbabilityTheory.lindleyWait_sub_sum_lindleyIdle`, `ProbabilityTheory.lindleyWait_add`:
  one-step and cumulative conservation, complementarity, and shift-semigroup law.
- `ProbabilityTheory.lindleyWait_eq_sup'_partialSum`,
  `ProbabilityTheory.lindleyWait_zero_eq_sup'_partialSum`,
  `ProbabilityTheory.lindleyWait_eq_max_sup'_partialSum`: Reich's partial-sum supremum formula.
- `ProbabilityTheory.lindleyWait_mono`, `ProbabilityTheory.lindleyIdle_anti`,
  `ProbabilityTheory.abs_lindleyWait_sub_le`, `ProbabilityTheory.lindleyWait_add_const`,
  `ProbabilityTheory.lindleyWait_const_mul`, `ProbabilityTheory.lindleyWait_add_le`,
  `ProbabilityTheory.convexOn_lindleyWait`: structural properties of the Lindley map.
- `ProbabilityTheory.measurable_lindleyWait`, `ProbabilityTheory.aemeasurable_lindleyWait`,
  `ProbabilityTheory.integrable_lindleyWait`, `ProbabilityTheory.integrable_lindleyIdle`,
  `ProbabilityTheory.integral_lindleyWait_succ_sub_integral_lindleyIdle_succ`: measurability,
  integrability, and expectation balance.
- `ProbabilityTheory.lindleyWait_const_of_le`, `ProbabilityTheory.lindleyIdle_const_of_le`,
  `ProbabilityTheory.strictMono_lindleyWait_const_of_lt`,
  `ProbabilityTheory.lindleyWait_const_self`, `ProbabilityTheory.lindleyIdle_const_self`,
  `ProbabilityTheory.lindleyWait_const_of_ge`, `ProbabilityTheory.lindleyIdle_const_succ_of_ge`:
  deterministic $D/D/1$ fluid regimes.
- `ProbabilityTheory.scheduledArrivalCount`, `ProbabilityTheory.singleServerTrafficIntensity`,
  `ProbabilityTheory.singleServerIdleFraction`, `ProbabilityTheory.kingmanWaitingApprox`,
  `ProbabilityTheory.dg1KingmanWaiting`, `ProbabilityTheory.kingmanWaitingApprox_dg1_eq`,
  `ProbabilityTheory.strictAntiOn_dg1KingmanWaiting`,
  `ProbabilityTheory.strictConvexOn_dg1KingmanWaiting`: utilization and Kingman's approximation.
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

/-! ### Iterated Lindley Waiting and Idle Recursions -/

section IteratedLindleyRecursions

/-- Single-server FIFO Lindley waiting-time sequence: $W_0 = w_0$ and
$W_{n+1} = \max(0, W_n + S_n - A_n)$. -/
noncomputable def lindleyWait (w₀ : ℝ) (S A : ℕ → ℝ) : ℕ → ℝ
  | 0 => w₀
  | n + 1 => max 0 (lindleyWait w₀ S A n + S n - A n)

/-- Single-server FIFO Lindley server idle-time sequence: $I_0 = 0$ and
$I_{n+1} = \max(0, A_n - (W_n + S_n))$. -/
noncomputable def lindleyIdle (w₀ : ℝ) (S A : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => max 0 (A n - (lindleyWait w₀ S A n + S n))

/-- Definitional case split for `ProbabilityTheory.lindleyWait`. -/
lemma lindleyWait_def (w₀ : ℝ) (S A : ℕ → ℝ) (n : ℕ) :
    lindleyWait w₀ S A n = match n with
      | 0 => w₀ | k + 1 => max 0 (lindleyWait w₀ S A k + S k - A k) := by cases n <;> rfl

@[simp, grind =] lemma lindleyWait_zero (w₀ : ℝ) (S A : ℕ → ℝ) : lindleyWait w₀ S A 0 = w₀ := rfl

@[simp, grind =] lemma lindleyWait_succ (w₀ : ℝ) (S A : ℕ → ℝ) (n : ℕ) :
    lindleyWait w₀ S A (n + 1) = max 0 (lindleyWait w₀ S A n + S n - A n) := rfl

/-- Definitional case split for `ProbabilityTheory.lindleyIdle`. -/
lemma lindleyIdle_def (w₀ : ℝ) (S A : ℕ → ℝ) (n : ℕ) :
    lindleyIdle w₀ S A n = match n with
      | 0 => 0 | k + 1 => max 0 (A k - (lindleyWait w₀ S A k + S k)) := by cases n <;> rfl

@[simp, grind =] lemma lindleyIdle_zero (w₀ : ℝ) (S A : ℕ → ℝ) : lindleyIdle w₀ S A 0 = 0 := rfl

@[simp, grind =] lemma lindleyIdle_succ (w₀ : ℝ) (S A : ℕ → ℝ) (n : ℕ) :
    lindleyIdle w₀ S A (n + 1) = max 0 (A n - (lindleyWait w₀ S A n + S n)) := rfl

/-- Unconditional nonnegativity of `lindleyWait w₀ S A (n + 1)`. -/
theorem lindleyWait_succ_nonneg (w₀ : ℝ) (S A : ℕ → ℝ) (n : ℕ) :
    0 ≤ lindleyWait w₀ S A (n + 1) := le_max_left 0 _

/-- Nonnegativity of `lindleyWait w₀ S A n` whenever `0 ≤ w₀`. -/
theorem lindleyWait_nonneg {w₀ : ℝ} (hw₀ : 0 ≤ w₀) (S A : ℕ → ℝ) :
    ∀ n : ℕ, 0 ≤ lindleyWait w₀ S A n
  | 0 => hw₀
  | n + 1 => lindleyWait_succ_nonneg w₀ S A n

/-- Unconditional nonnegativity of `lindleyIdle w₀ S A n` for all `n`. -/
theorem lindleyIdle_nonneg (w₀ : ℝ) (S A : ℕ → ℝ) : ∀ n : ℕ, 0 ≤ lindleyIdle w₀ S A n
  | 0 => le_rfl
  | _ + 1 => le_max_left 0 _

/-- Lower bound $W_n + S_n - A_n \le W_{n+1}$. -/
theorem le_lindleyWait_succ (w₀ : ℝ) (S A : ℕ → ℝ) (n : ℕ) :
    lindleyWait w₀ S A n + S n - A n ≤ lindleyWait w₀ S A (n + 1) := le_max_right 0 _

/-- Zero-wait characterization: $W_{n+1} = 0 \iff W_n + S_n \le A_n$. -/
theorem lindleyWait_succ_eq_zero_iff (w₀ : ℝ) (S A : ℕ → ℝ) (n : ℕ) :
    lindleyWait w₀ S A (n + 1) = 0 ↔ lindleyWait w₀ S A n + S n ≤ A n := by
  rw [lindleyWait_succ, max_eq_left_iff, sub_nonpos]

/-- Zero-idle characterization: $I_{n+1} = 0 \iff A_n \le W_n + S_n$. -/
theorem lindleyIdle_succ_eq_zero_iff (w₀ : ℝ) (S A : ℕ → ℝ) (n : ℕ) :
    lindleyIdle w₀ S A (n + 1) = 0 ↔ A n ≤ lindleyWait w₀ S A n + S n := by
  rw [lindleyIdle_succ, max_eq_left_iff, sub_nonpos]

/-- Exact one-step work conservation identity: $W_{n+1} - I_{n+1} = W_n + S_n - A_n$. -/
theorem lindleyWait_succ_sub_lindleyIdle_succ (w₀ : ℝ) (S A : ℕ → ℝ) (n : ℕ) :
    lindleyWait w₀ S A (n + 1) - lindleyIdle w₀ S A (n + 1) =
      lindleyWait w₀ S A n + S n - A n := by
  rw [lindleyWait_succ, lindleyIdle_succ]
  rcases le_total (lindleyWait w₀ S A n + S n) (A n) with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]; ring
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]; ring

/-- Exact complementarity identity: $W_{n+1} I_{n+1} = 0$. -/
theorem lindleyWait_mul_lindleyIdle_eq_zero (w₀ : ℝ) (S A : ℕ → ℝ) (n : ℕ) :
    lindleyWait w₀ S A (n + 1) * lindleyIdle w₀ S A (n + 1) = 0 := by
  rcases le_total (lindleyWait w₀ S A n + S n) (A n) with h | h
  · rw [(lindleyWait_succ_eq_zero_iff w₀ S A n).mpr h, zero_mul]
  · rw [(lindleyIdle_succ_eq_zero_iff w₀ S A n).mpr h, mul_zero]

/-- Complementarity identity $W_n I_n = 0$ for all `n : ℕ`. -/
theorem lindleyWait_mul_lindleyIdle_eq_zero_all (w₀ : ℝ) (S A : ℕ → ℝ) :
    ∀ n : ℕ, lindleyWait w₀ S A n * lindleyIdle w₀ S A n = 0
  | 0 => by simp
  | n + 1 => lindleyWait_mul_lindleyIdle_eq_zero w₀ S A n

/-- Cumulative Skorokhod reflection balance:
$W_n - w_0 = \sum_{j=0}^{n-1} (S_j - A_j) + \sum_{j=0}^{n-1} I_{j+1}$. -/
theorem lindleyWait_sub_sum_lindleyIdle (w₀ : ℝ) (S A : ℕ → ℝ) (n : ℕ) :
    lindleyWait w₀ S A n - w₀ = (∑ j ∈ Finset.range n, (S j - A j)) +
      ∑ j ∈ Finset.range n, lindleyIdle w₀ S A (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [ih, lindleyWait_succ_sub_lindleyIdle_succ w₀ S A n]

/-- Prefix dependence of `lindleyWait`: $W_n$ depends only on `(S j, A j)` for `j < n`. -/
theorem lindleyWait_congr_of_lt {w₀ : ℝ} {S₁ S₂ A₁ A₂ : ℕ → ℝ} {n : ℕ}
    (hS : ∀ j < n, S₁ j = S₂ j) (hA : ∀ j < n, A₁ j = A₂ j) :
    lindleyWait w₀ S₁ A₁ n = lindleyWait w₀ S₂ A₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [lindleyWait_succ]
    rw [ih (fun j hj ↦ hS j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hA j (Nat.lt_succ_of_lt hj)),
      hS n (Nat.lt_succ_self n), hA n (Nat.lt_succ_self n)]

/-- Shift-semigroup (Markov) composition law for `lindleyWait`. -/
theorem lindleyWait_add (w₀ : ℝ) (S A : ℕ → ℝ) (m n : ℕ) :
    lindleyWait w₀ S A (m + n) =
      lindleyWait (lindleyWait w₀ S A m) (fun k ↦ S (m + k)) (fun k ↦ A (m + k)) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, lindleyWait_succ, lindleyWait_succ, ih]

end IteratedLindleyRecursions

/-! ### Reich's Partial-Sum Supremum Formula -/

section ReichPartialSumFormula

/-- Partial net-work sum $\sum_{j=k}^{n-1} (S_j - A_j)$ over `[k, n)`. -/
noncomputable def lindleyPartialSum (S A : ℕ → ℝ) (k n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico k n, (S j - A j)

/-- Definitional formula for `ProbabilityTheory.lindleyPartialSum`. -/
lemma lindleyPartialSum_def (S A : ℕ → ℝ) (k n : ℕ) :
    lindleyPartialSum S A k n = ∑ j ∈ Finset.Ico k n, (S j - A j) := rfl

@[simp, grind =] lemma lindleyPartialSum_self (S A : ℕ → ℝ) (n : ℕ) :
    lindleyPartialSum S A n n = 0 := by simp [lindleyPartialSum_def]

/-- `lindleyPartialSum S A k n = 0` whenever `n ≤ k`. -/
theorem lindleyPartialSum_eq_zero_of_le (S A : ℕ → ℝ) {k n : ℕ} (h : n ≤ k) :
    lindleyPartialSum S A k n = 0 := by
  rw [lindleyPartialSum_def, Finset.Ico_eq_empty_of_le h, Finset.sum_empty]

/-- Extending the right endpoint of `lindleyPartialSum` by one step adds `S n - A n`. -/
theorem lindleyPartialSum_succ_right (S A : ℕ → ℝ) {k n : ℕ} (h : k ≤ n) :
    lindleyPartialSum S A k (n + 1) = lindleyPartialSum S A k n + (S n - A n) := by
  rw [lindleyPartialSum_def, lindleyPartialSum_def, Finset.sum_Ico_succ_top h]

/-- Cocycle additivity of `lindleyPartialSum` on contiguous windows `k ≤ m ≤ n`. -/
theorem lindleyPartialSum_add_eq (S A : ℕ → ℝ) {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    lindleyPartialSum S A k m + lindleyPartialSum S A m n = lindleyPartialSum S A k n := by
  rw [lindleyPartialSum_def, lindleyPartialSum_def, lindleyPartialSum_def,
    Finset.sum_Ico_consecutive _ hkm hmn]

private lemma sup'_add_const {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) (c : ℝ) :
    s.sup' hs f + c = s.sup' hs (fun x ↦ f x + c) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun x hx ↦ add_le_add (Finset.le_sup' f hx) le_rfl)
  rw [← le_sub_iff_add_le, Finset.sup'_le_iff]
  exact fun x hx ↦ le_sub_iff_add_le.mpr (Finset.le_sup' (fun y ↦ f y + c) hx)

/-- **Reich's Theorem (general initial wait)**: for every `w₀ : ℝ` and `n : ℕ`,
$W_n = \max_{0 \le k \le n} (\mathbf{1}_{k = 0}\,w_0 + \sum_{j=k}^{n-1}(S_j - A_j))$. -/
theorem lindleyWait_eq_sup'_partialSum (w₀ : ℝ) (S A : ℕ → ℝ) (n : ℕ) :
    lindleyWait w₀ S A n = (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k ↦ (if k = 0 then w₀ else 0) + lindleyPartialSum S A k n) := by
  let t (m k : ℕ) : ℝ := (if k = 0 then w₀ else 0) + lindleyPartialSum S A k m
  change lindleyWait w₀ S A n = (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (t n)
  induction n with
  | zero => simp [t, Finset.range_one]
  | succ n ih =>
    have hsplit : Finset.range (n + 2) = insert (n + 1) (Finset.range (n + 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert]; omega
    rw [lindleyWait_succ, ih, show (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (t n)
      + S n - A n = (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (t n) +
        (S n - A n) by ring, sup'_add_const]
    have hcongr : (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ t n k + (S n - A n)) =
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (t (n + 1)) :=
      Finset.sup'_congr Finset.nonempty_range_add_one rfl fun k hk ↦ by
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        dsimp only [t]; rw [add_assoc, lindleyPartialSum_succ_right S A hkn]
    rw [hcongr]
    refine le_antisymm (max_le ?_ ?_) (Finset.sup'_le _ _ fun k hk ↦ ?_)
    · have hval := Finset.le_sup' (t (n + 1)) (Finset.mem_range.mpr (Nat.lt_succ_self (n + 1)))
      simp only [t, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add,
        lindleyPartialSum_self] at hval; exact hval
    · exact Finset.sup'_le _ _ fun k hk ↦ Finset.le_sup' (t (n + 1))
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
    · rw [hsplit, Finset.mem_insert] at hk
      rcases hk with rfl | hk
      · simp [t]
      · exact (Finset.le_sup' (t (n + 1)) hk).trans (le_max_right _ _)

/-- **Reich's Theorem ($w_0 = 0$)**: $W_n(0) = \max_{0 \le k \le n} \sum_{j=k}^{n-1}(S_j - A_j)$. -/
theorem lindleyWait_zero_eq_sup'_partialSum (S A : ℕ → ℝ) (n : ℕ) :
    lindleyWait 0 S A n = (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k ↦ lindleyPartialSum S A k n) := by
  rw [lindleyWait_eq_sup'_partialSum]
  exact Finset.sup'_congr Finset.nonempty_range_add_one rfl fun _ _ ↦ by simp

/-- Initial-wait decomposition for `w₀ ≥ 0`:
$W_n(w_0) = \max\bigl(w_0 + \sum_{j=0}^{n-1}(S_j - A_j),\, W_n(0)\bigr)$. -/
theorem lindleyWait_eq_max_sup'_partialSum {w₀ : ℝ} (hw₀ : 0 ≤ w₀) (S A : ℕ → ℝ) (n : ℕ) :
    lindleyWait w₀ S A n = max (w₀ + lindleyPartialSum S A 0 n) (lindleyWait 0 S A n) := by
  rw [lindleyWait_eq_sup'_partialSum, lindleyWait_zero_eq_sup'_partialSum]
  refine le_antisymm (Finset.sup'_le _ _ fun k hk ↦ ?_)
    (max_le ?_ (Finset.sup'_le _ _ fun k hk ↦ ?_))
  · by_cases hk0 : k = 0
    · subst hk0; simp
    · simp only [hk0, ↓reduceIte, zero_add]
      exact (Finset.le_sup' (fun j ↦ lindleyPartialSum S A j n) hk).trans (le_max_right _ _)
  · have hval := Finset.le_sup'
      (fun k ↦ (if k = 0 then w₀ else 0) + lindleyPartialSum S A k n)
      (Finset.mem_range.mpr (Nat.succ_pos n))
    simp only [↓reduceIte] at hval; exact hval
  · have hterm : lindleyPartialSum S A k n ≤
        (if k = 0 then w₀ else 0) + lindleyPartialSum S A k n := by
      by_cases hk0 : k = 0 <;> simp [hk0, hw₀]
    exact hterm.trans (Finset.le_sup'
      (fun j ↦ (if j = 0 then w₀ else 0) + lindleyPartialSum S A j n) hk)

/-- Every suffix partial sum `lindleyPartialSum S A k n` (`k ≤ n`) is at most `lindleyWait`. -/
theorem lindleyPartialSum_le_lindleyWait {w₀ : ℝ} (hw₀ : 0 ≤ w₀) (S A : ℕ → ℝ)
    {k n : ℕ} (hk : k ≤ n) : lindleyPartialSum S A k n ≤ lindleyWait w₀ S A n := by
  rw [lindleyWait_eq_max_sup'_partialSum hw₀, lindleyWait_zero_eq_sup'_partialSum]
  exact (Finset.le_sup' (fun j ↦ lindleyPartialSum S A j n)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_right _ _)

/-- The full shifted walk `w₀ + ∑_{j=0}^{n-1} (S_j - A_j)` is unconditionally at most `W_n`. -/
theorem add_lindleyPartialSum_le_lindleyWait (w₀ : ℝ) (S A : ℕ → ℝ) (n : ℕ) :
    w₀ + lindleyPartialSum S A 0 n ≤ lindleyWait w₀ S A n := by
  rw [lindleyWait_eq_sup'_partialSum]
  have hval := Finset.le_sup' (fun k ↦ (if k = 0 then w₀ else 0) + lindleyPartialSum S A k n)
    (Finset.mem_range.mpr (Nat.succ_pos n))
  simp only [↓reduceIte] at hval; exact hval

/-- Upper-bound characterization of `lindleyWait 0 S A n` via partial sums. -/
theorem lindleyWait_zero_le_iff (S A : ℕ → ℝ) (n : ℕ) (b : ℝ) :
    lindleyWait 0 S A n ≤ b ↔ ∀ k ≤ n, lindleyPartialSum S A k n ≤ b := by
  rw [lindleyWait_zero_eq_sup'_partialSum, Finset.sup'_le_iff]; simp [Finset.mem_range]

/-- Existence of a maximizing renewal index `k ≤ n` achieving `lindleyWait 0 S A n`. -/
theorem exists_eq_lindleyPartialSum_of_zero (S A : ℕ → ℝ) (n : ℕ) :
    ∃ k ≤ n, lindleyWait 0 S A n = lindleyPartialSum S A k n := by
  obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
    (fun k ↦ lindleyPartialSum S A k n)
  exact ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), by
    rw [lindleyWait_zero_eq_sup'_partialSum, hmax]⟩

end ReichPartialSumFormula

/-! ### Structural Properties of the Lindley Reflection Map -/

section StructuralProperties

/-- Joint monotonicity of `lindleyWait`: nondecreasing in `w₀` and `S`, nonincreasing in `A`. -/
theorem lindleyWait_mono {w₁ w₂ : ℝ} {S₁ S₂ A₁ A₂ : ℕ → ℝ} {n : ℕ}
    (hw : w₁ ≤ w₂) (hS : ∀ j < n, S₁ j ≤ S₂ j) (hA : ∀ j < n, A₂ j ≤ A₁ j) :
    lindleyWait w₁ S₁ A₁ n ≤ lindleyWait w₂ S₂ A₂ n := by
  induction n with
  | zero => exact hw
  | succ n ih =>
    simp only [lindleyWait_succ]; refine max_le_max_left 0 ?_
    have hW := ih (fun j hj ↦ hS j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hA j (Nat.lt_succ_of_lt hj))
    linarith [hS n (Nat.lt_succ_self n), hA n (Nat.lt_succ_self n)]

/-- `lindleyWait` is monotone in its initial wait `w₀`. -/
theorem lindleyWait_mono_init (S A : ℕ → ℝ) (n : ℕ) : Monotone (fun w₀ ↦ lindleyWait w₀ S A n) :=
  fun _ _ hw ↦ lindleyWait_mono hw (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)

/-- `lindleyWait` is monotone in the service-time sequence `S`. -/
theorem lindleyWait_mono_service (w₀ : ℝ) (A : ℕ → ℝ) (n : ℕ) :
    Monotone (fun S ↦ lindleyWait w₀ S A n) :=
  fun _ _ hS ↦ lindleyWait_mono le_rfl (fun j _ ↦ hS j) (fun _ _ ↦ le_rfl)

/-- `lindleyWait` is antitone in the inter-arrival sequence `A`. -/
theorem lindleyWait_anti_interarrival (w₀ : ℝ) (S : ℕ → ℝ) (n : ℕ) :
    Antitone (fun A ↦ lindleyWait w₀ S A n) :=
  fun _ _ hA ↦ lindleyWait_mono le_rfl (fun _ _ ↦ le_rfl) (fun j _ ↦ hA j)

/-- Joint antitonicity of `lindleyIdle`: nonincreasing in `w₀` and `S`, nondecreasing in `A`. -/
theorem lindleyIdle_anti {w₁ w₂ : ℝ} {S₁ S₂ A₁ A₂ : ℕ → ℝ} {n : ℕ}
    (hw : w₁ ≤ w₂) (hS : ∀ j < n, S₁ j ≤ S₂ j) (hA : ∀ j < n, A₂ j ≤ A₁ j) :
    lindleyIdle w₂ S₂ A₂ n ≤ lindleyIdle w₁ S₁ A₁ n := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    simp only [lindleyIdle_succ]; refine max_le_max_left 0 ?_
    have hW := lindleyWait_mono hw (fun j hj ↦ hS j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hA j (Nat.lt_succ_of_lt hj))
    linarith [hS n (Nat.lt_succ_self n), hA n (Nat.lt_succ_self n)]

private lemma abs_max_zero_sub_le (x y : ℝ) : |max 0 x - max 0 y| ≤ |x - y| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy,
      abs_of_nonpos (by linarith)]; linarith
  · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _

/-- Quantitative $\ell^1$-Lipschitz stability of `lindleyWait` in `(w₀, S, A)`. -/
theorem abs_lindleyWait_sub_le (w₁ w₂ : ℝ) (S₁ S₂ A₁ A₂ : ℕ → ℝ) (n : ℕ) :
    |lindleyWait w₁ S₁ A₁ n - lindleyWait w₂ S₂ A₂ n| ≤
      |w₁ - w₂| + ∑ j ∈ Finset.range n, (|S₁ j - S₂ j| + |A₁ j - A₂ j|) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, lindleyWait_succ, lindleyWait_succ]
    have hstep := abs_max_zero_sub_le
      (lindleyWait w₁ S₁ A₁ n + S₁ n - A₁ n) (lindleyWait w₂ S₂ A₂ n + S₂ n - A₂ n)
    have hre : (lindleyWait w₁ S₁ A₁ n + S₁ n - A₁ n) - (lindleyWait w₂ S₂ A₂ n + S₂ n - A₂ n) =
        (lindleyWait w₁ S₁ A₁ n - lindleyWait w₂ S₂ A₂ n) + (S₁ n - S₂ n) - (A₁ n - A₂ n) := by
      ring
    rw [hre] at hstep
    linarith [abs_sub ((lindleyWait w₁ S₁ A₁ n - lindleyWait w₂ S₂ A₂ n) + (S₁ n - S₂ n))
      (A₁ n - A₂ n), abs_add_le (lindleyWait w₁ S₁ A₁ n - lindleyWait w₂ S₂ A₂ n) (S₁ n - S₂ n)]

/-- Non-expansiveness ($1$-Lipschitz stability) of `lindleyWait` in `w₀`. -/
theorem abs_lindleyWait_sub_le_init (w₁ w₂ : ℝ) (S A : ℕ → ℝ) (n : ℕ) :
    |lindleyWait w₁ S A n - lindleyWait w₂ S A n| ≤ |w₁ - w₂| := by
  simpa using abs_lindleyWait_sub_le w₁ w₂ S S A A n

/-- Shift invariance of `lindleyWait` under adding a common sequence `c : ℕ → ℝ`. -/
theorem lindleyWait_add_const (w₀ : ℝ) (S A c : ℕ → ℝ) (n : ℕ) :
    lindleyWait w₀ (fun j ↦ S j + c j) (fun j ↦ A j + c j) n = lindleyWait w₀ S A n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [lindleyWait_succ, ih]; congr 1; ring

/-- Shift invariance of `lindleyIdle` under adding a common sequence `c : ℕ → ℝ`. -/
theorem lindleyIdle_add_const (w₀ : ℝ) (S A c : ℕ → ℝ) (n : ℕ) :
    lindleyIdle w₀ (fun j ↦ S j + c j) (fun j ↦ A j + c j) n = lindleyIdle w₀ S A n := by
  cases n with
  | zero => rfl
  | succ n => simp only [lindleyIdle_succ, lindleyWait_add_const]; congr 1; ring

/-- Scalar shift invariance of `lindleyWait` (`S + c`, `A + c` for constant `c : ℝ`). -/
theorem lindleyWait_add_scalar (w₀ : ℝ) (S A : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    lindleyWait w₀ (fun j ↦ S j + c) (fun j ↦ A j + c) n = lindleyWait w₀ S A n :=
  lindleyWait_add_const w₀ S A (fun _ ↦ c) n

/-- Scalar shift invariance of `lindleyIdle` (`S + c`, `A + c` for constant `c : ℝ`). -/
theorem lindleyIdle_add_scalar (w₀ : ℝ) (S A : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    lindleyIdle w₀ (fun j ↦ S j + c) (fun j ↦ A j + c) n = lindleyIdle w₀ S A n :=
  lindleyIdle_add_const w₀ S A (fun _ ↦ c) n

/-- Positive homogeneity of `lindleyWait` for `c ≥ 0`. -/
theorem lindleyWait_const_mul {c : ℝ} (hc : 0 ≤ c) (w₀ : ℝ) (S A : ℕ → ℝ) (n : ℕ) :
    lindleyWait (c * w₀) (fun j ↦ c * S j) (fun j ↦ c * A j) n = c * lindleyWait w₀ S A n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [lindleyWait_succ, ih]; rw [mul_max_of_nonneg _ _ hc, mul_zero]; congr 1; ring

/-- Positive homogeneity of `lindleyIdle` for `c ≥ 0`. -/
theorem lindleyIdle_const_mul {c : ℝ} (hc : 0 ≤ c) (w₀ : ℝ) (S A : ℕ → ℝ) (n : ℕ) :
    lindleyIdle (c * w₀) (fun j ↦ c * S j) (fun j ↦ c * A j) n = c * lindleyIdle w₀ S A n := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [lindleyIdle_succ, lindleyWait_const_mul hc]
    rw [mul_max_of_nonneg _ _ hc, mul_zero]; congr 1; ring

/-- Unconditional subadditivity of `lindleyWait` in `(w₀, S, A)`. -/
theorem lindleyWait_add_le (w₁ w₂ : ℝ) (S₁ S₂ A₁ A₂ : ℕ → ℝ) (n : ℕ) :
    lindleyWait (w₁ + w₂) (S₁ + S₂) (A₁ + A₂) n ≤
      lindleyWait w₁ S₁ A₁ n + lindleyWait w₂ S₂ A₂ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [lindleyWait_succ, Pi.add_apply]
    refine max_le (add_nonneg (le_max_left _ _) (le_max_left _ _)) ?_
    linarith [le_max_right (0 : ℝ) (lindleyWait w₁ S₁ A₁ n + S₁ n - A₁ n),
      le_max_right (0 : ℝ) (lindleyWait w₂ S₂ A₂ n + S₂ n - A₂ n)]

/-- Conic sublinearity / convex combination inequality for `lindleyWait` (`0 ≤ a`, `0 ≤ b`). -/
theorem lindleyWait_convex_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (w₁ w₂ : ℝ) (S₁ S₂ A₁ A₂ : ℕ → ℝ) (n : ℕ) :
    lindleyWait (a * w₁ + b * w₂) (a • S₁ + b • S₂) (a • A₁ + b • A₂) n ≤
      a * lindleyWait w₁ S₁ A₁ n + b * lindleyWait w₂ S₂ A₂ n := by
  calc lindleyWait (a * w₁ + b * w₂) (a • S₁ + b • S₂) (a • A₁ + b • A₂) n
      ≤ lindleyWait (a * w₁) (a • S₁) (a • A₁) n +
          lindleyWait (b * w₂) (b • S₂) (b • A₂) n := lindleyWait_add_le _ _ _ _ _ _ n
    _ = a * lindleyWait w₁ S₁ A₁ n + b * lindleyWait w₂ S₂ A₂ n := by
        rw [show a • S₁ = fun j ↦ a * S₁ j from rfl, show a • A₁ = fun j ↦ a * A₁ j from rfl,
          show b • S₂ = fun j ↦ b * S₂ j from rfl, show b • A₂ = fun j ↦ b * A₂ j from rfl,
          lindleyWait_const_mul ha, lindleyWait_const_mul hb]

/-- `lindleyWait` is jointly convex on `ℝ × (ℕ → ℝ) × (ℕ → ℝ)` for every `n : ℕ`. -/
theorem convexOn_lindleyWait (n : ℕ) :
    ConvexOn ℝ (Set.univ : Set (ℝ × (ℕ → ℝ) × (ℕ → ℝ)))
      (fun x ↦ lindleyWait x.1 x.2.1 x.2.2 n) :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    simpa [smul_eq_mul] using lindleyWait_convex_le ha hb x.1 y.1 x.2.1 y.2.1 x.2.2 y.2.2 n⟩

end StructuralProperties

/-! ### Measurability, Integrability, and Expectation Balance -/

section MeasurabilityAndIntegrability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Measurability of `lindleyWait` driven by measurable random `w₀` and `(S_k, A_k)_{k < n}`. -/
theorem measurable_lindleyWait {w₀ : Ω → ℝ} {S A : ℕ → Ω → ℝ} {n : ℕ}
    (hw₀ : Measurable w₀) (hS : ∀ k < n, Measurable (S k)) (hA : ∀ k < n, Measurable (A k)) :
    Measurable (fun ω ↦ lindleyWait (w₀ ω) (fun j ↦ S j ω) (fun j ↦ A j ω) n) := by
  induction n with
  | zero => exact hw₀
  | succ n ih =>
    simp only [lindleyWait_succ]
    exact measurable_const.max (((ih (fun k hk ↦ hS k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hA k (Nat.lt_succ_of_lt hk))).add (hS n (Nat.lt_succ_self n))).sub
      (hA n (Nat.lt_succ_self n)))

/-- Measurability of `lindleyIdle` driven by measurable random `w₀` and `(S_k, A_k)_{k < n}`. -/
theorem measurable_lindleyIdle {w₀ : Ω → ℝ} {S A : ℕ → Ω → ℝ} {n : ℕ}
    (hw₀ : Measurable w₀) (hS : ∀ k < n, Measurable (S k)) (hA : ∀ k < n, Measurable (A k)) :
    Measurable (fun ω ↦ lindleyIdle (w₀ ω) (fun j ↦ S j ω) (fun j ↦ A j ω) n) := by
  cases n with
  | zero => exact measurable_const
  | succ n =>
    simp only [lindleyIdle_succ]
    exact measurable_const.max ((hA n (Nat.lt_succ_self n)).sub
      ((measurable_lindleyWait hw₀ (fun k hk ↦ hS k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hA k (Nat.lt_succ_of_lt hk))).add (hS n (Nat.lt_succ_self n))))

/-- Almost-everywhere measurability of `lindleyWait`. -/
theorem aemeasurable_lindleyWait {μ : Measure Ω} {w₀ : Ω → ℝ} {S A : ℕ → Ω → ℝ} {n : ℕ}
    (hw₀ : AEMeasurable w₀ μ) (hS : ∀ k < n, AEMeasurable (S k) μ)
    (hA : ∀ k < n, AEMeasurable (A k) μ) :
    AEMeasurable (fun ω ↦ lindleyWait (w₀ ω) (fun j ↦ S j ω) (fun j ↦ A j ω) n) μ := by
  induction n with
  | zero => exact hw₀
  | succ n ih =>
    simp only [lindleyWait_succ]
    exact aemeasurable_const.max (((ih (fun k hk ↦ hS k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hA k (Nat.lt_succ_of_lt hk))).add (hS n (Nat.lt_succ_self n))).sub
      (hA n (Nat.lt_succ_self n)))

/-- Almost-everywhere measurability of `lindleyIdle`. -/
theorem aemeasurable_lindleyIdle {μ : Measure Ω} {w₀ : Ω → ℝ} {S A : ℕ → Ω → ℝ} {n : ℕ}
    (hw₀ : AEMeasurable w₀ μ) (hS : ∀ k < n, AEMeasurable (S k) μ)
    (hA : ∀ k < n, AEMeasurable (A k) μ) :
    AEMeasurable (fun ω ↦ lindleyIdle (w₀ ω) (fun j ↦ S j ω) (fun j ↦ A j ω) n) μ := by
  cases n with
  | zero => exact aemeasurable_const
  | succ n =>
    simp only [lindleyIdle_succ]
    exact aemeasurable_const.max ((hA n (Nat.lt_succ_self n)).sub
      ((aemeasurable_lindleyWait hw₀ (fun k hk ↦ hS k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hA k (Nat.lt_succ_of_lt hk))).add (hS n (Nat.lt_succ_self n))))

private lemma integrable_max_zero {μ : Measure Ω} {f : Ω → ℝ} (hf : Integrable f μ) :
    Integrable (fun ω ↦ max (0 : ℝ) (f ω)) μ := by
  refine hf.mono ((aemeasurable_const.max hf.aemeasurable).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
  exact max_le (abs_nonneg _) (le_abs_self _)

/-- Integrability of `lindleyWait` on an arbitrary measure space `(Ω, μ)`. -/
theorem integrable_lindleyWait {μ : Measure Ω} {w₀ : Ω → ℝ} {S A : ℕ → Ω → ℝ} {n : ℕ}
    (hw₀ : Integrable w₀ μ) (hS : ∀ k < n, Integrable (S k) μ)
    (hA : ∀ k < n, Integrable (A k) μ) :
    Integrable (fun ω ↦ lindleyWait (w₀ ω) (fun j ↦ S j ω) (fun j ↦ A j ω) n) μ := by
  induction n with
  | zero => exact hw₀
  | succ n ih =>
    simp only [lindleyWait_succ]
    exact integrable_max_zero (((ih (fun k hk ↦ hS k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hA k (Nat.lt_succ_of_lt hk))).add (hS n (Nat.lt_succ_self n))).sub
      (hA n (Nat.lt_succ_self n)))

/-- Integrability of `lindleyWait 0` on an arbitrary measure space `(Ω, μ)`. -/
theorem integrable_lindleyWait_zero {μ : Measure Ω} {S A : ℕ → Ω → ℝ} {n : ℕ}
    (hS : ∀ k < n, Integrable (S k) μ) (hA : ∀ k < n, Integrable (A k) μ) :
    Integrable (fun ω ↦ lindleyWait 0 (fun j ↦ S j ω) (fun j ↦ A j ω) n) μ :=
  integrable_lindleyWait (integrable_zero Ω ℝ μ) hS hA

/-- Integrability of `lindleyWait w₀` with constant `w₀ : ℝ` on a finite measure space. -/
theorem integrable_lindleyWait_const {μ : Measure Ω} [IsFiniteMeasure μ] (w₀ : ℝ)
    {S A : ℕ → Ω → ℝ} {n : ℕ} (hS : ∀ k < n, Integrable (S k) μ)
    (hA : ∀ k < n, Integrable (A k) μ) :
    Integrable (fun ω ↦ lindleyWait w₀ (fun j ↦ S j ω) (fun j ↦ A j ω) n) μ :=
  integrable_lindleyWait (integrable_const w₀) hS hA

/-- Integrability of `lindleyIdle` on an arbitrary measure space `(Ω, μ)`. -/
theorem integrable_lindleyIdle {μ : Measure Ω} {w₀ : Ω → ℝ} {S A : ℕ → Ω → ℝ} {n : ℕ}
    (hw₀ : Integrable w₀ μ) (hS : ∀ k < n, Integrable (S k) μ)
    (hA : ∀ k < n, Integrable (A k) μ) :
    Integrable (fun ω ↦ lindleyIdle (w₀ ω) (fun j ↦ S j ω) (fun j ↦ A j ω) n) μ := by
  cases n with
  | zero => exact integrable_zero Ω ℝ μ
  | succ n =>
    simp only [lindleyIdle_succ]
    exact integrable_max_zero ((hA n (Nat.lt_succ_self n)).sub
      ((integrable_lindleyWait hw₀ (fun k hk ↦ hS k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hA k (Nat.lt_succ_of_lt hk))).add (hS n (Nat.lt_succ_self n))))

/-- One-step expectation conservation law:
$\int W_{n+1} - \int I_{n+1} = \int W_n + \int S_n - \int A_n$. -/
theorem integral_lindleyWait_succ_sub_integral_lindleyIdle_succ {μ : Measure Ω}
    {w₀ : Ω → ℝ} {S A : ℕ → Ω → ℝ} {n : ℕ} (hw₀ : Integrable w₀ μ)
    (hS : ∀ k ≤ n, Integrable (S k) μ) (hA : ∀ k ≤ n, Integrable (A k) μ) :
    (∫ ω, lindleyWait (w₀ ω) (fun j ↦ S j ω) (fun j ↦ A j ω) (n + 1) ∂μ) -
      (∫ ω, lindleyIdle (w₀ ω) (fun j ↦ S j ω) (fun j ↦ A j ω) (n + 1) ∂μ) =
      (∫ ω, lindleyWait (w₀ ω) (fun j ↦ S j ω) (fun j ↦ A j ω) n ∂μ) +
        (∫ ω, S n ω ∂μ) - ∫ ω, A n ω ∂μ := by
  let W (m : ℕ) (ω : Ω) : ℝ := lindleyWait (w₀ ω) (fun j ↦ S j ω) (fun j ↦ A j ω) m
  let I (m : ℕ) (ω : Ω) : ℝ := lindleyIdle (w₀ ω) (fun j ↦ S j ω) (fun j ↦ A j ω) m
  have hS_lt : ∀ k < n + 1, Integrable (S k) μ := fun k hk ↦ hS k (Nat.lt_succ_iff.mp hk)
  have hA_lt : ∀ k < n + 1, Integrable (A k) μ := fun k hk ↦ hA k (Nat.lt_succ_iff.mp hk)
  have hWn : Integrable (W n) μ := integrable_lindleyWait hw₀
    (fun k hk ↦ hS k (Nat.le_of_lt hk)) (fun k hk ↦ hA k (Nat.le_of_lt hk))
  have hadd : Integrable (fun ω ↦ W n ω + S n ω) μ := hWn.add (hS n le_rfl)
  change (∫ ω, W (n + 1) ω ∂μ) - (∫ ω, I (n + 1) ω ∂μ) =
    (∫ ω, W n ω ∂μ) + (∫ ω, S n ω ∂μ) - ∫ ω, A n ω ∂μ
  rw [← integral_sub (integrable_lindleyWait hw₀ hS_lt hA_lt)
    (integrable_lindleyIdle hw₀ hS_lt hA_lt)]
  have hpt : (fun ω ↦ W (n + 1) ω - I (n + 1) ω) = fun ω ↦ (W n ω + S n ω) - A n ω :=
    funext fun ω ↦ lindleyWait_succ_sub_lindleyIdle_succ (w₀ ω) (fun j ↦ S j ω) (fun j ↦ A j ω) n
  rw [hpt, integral_sub hadd (hA n le_rfl), integral_add hWn (hS n le_rfl)]

end MeasurabilityAndIntegrability

/-! ### Deterministic $D/D/1$ Fluid Regimes -/

section DeterministicFluidRegimes

/-- Overload $D/D/1$ regime (`Δ ≤ L`, `0 ≤ w₀`): $W_n = w_0 + n(L - \Delta)$. -/
theorem lindleyWait_const_of_le {w₀ L Δ : ℝ} (hw₀ : 0 ≤ w₀) (hΔL : Δ ≤ L) (n : ℕ) :
    lindleyWait w₀ (fun _ ↦ L) (fun _ ↦ Δ) n = w₀ + (n : ℝ) * (L - Δ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lindleyWait_succ, ih, max_eq_right]
    · push_cast; ring
    · have := mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hΔL); linarith

/-- Overload $D/D/1$ regime with zero initial wait (`Δ ≤ L`): $W_n = n(L - \Delta)$. -/
theorem lindleyWait_zero_const_of_le {L Δ : ℝ} (hΔL : Δ ≤ L) (n : ℕ) :
    lindleyWait 0 (fun _ ↦ L) (fun _ ↦ Δ) n = (n : ℝ) * (L - Δ) := by
  simpa using lindleyWait_const_of_le le_rfl hΔL n

/-- Overload $D/D/1$ regime (`Δ ≤ L`, `0 ≤ w₀`): server idle time vanishes identically. -/
theorem lindleyIdle_const_of_le {w₀ L Δ : ℝ} (hw₀ : 0 ≤ w₀) (hΔL : Δ ≤ L) (n : ℕ) :
    lindleyIdle w₀ (fun _ ↦ L) (fun _ ↦ Δ) n = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [lindleyIdle_succ_eq_zero_iff, lindleyWait_const_of_le hw₀ hΔL n]
    have := mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hΔL); linarith

/-- Strict overload $D/D/1$ regime (`Δ < L`, `0 ≤ w₀`): waiting times strictly increase. -/
theorem strictMono_lindleyWait_const_of_lt {w₀ L Δ : ℝ} (hw₀ : 0 ≤ w₀) (hΔL : Δ < L) :
    StrictMono (lindleyWait w₀ (fun _ ↦ L) (fun _ ↦ Δ)) := fun m n hmn ↦ by
  rw [lindleyWait_const_of_le hw₀ hΔL.le m, lindleyWait_const_of_le hw₀ hΔL.le n]
  have : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn; nlinarith

/-- Critical $D/D/1$ regime (`Δ = L`, `0 ≤ w₀`): waiting time stays constant at `w₀`. -/
theorem lindleyWait_const_self_of_nonneg {w₀ : ℝ} (hw₀ : 0 ≤ w₀) (L : ℝ) (n : ℕ) :
    lindleyWait w₀ (fun _ ↦ L) (fun _ ↦ L) n = w₀ := by
  simpa using lindleyWait_const_of_le hw₀ (le_refl L) n

/-- Critical $D/D/1$ regime (`Δ = L`, `w₀ = 0`): waiting time vanishes identically. -/
theorem lindleyWait_const_self (L : ℝ) (n : ℕ) : lindleyWait 0 (fun _ ↦ L) (fun _ ↦ L) n = 0 :=
  lindleyWait_const_self_of_nonneg le_rfl L n

/-- Critical $D/D/1$ regime (`Δ = L`, `0 ≤ w₀`): server idle time vanishes identically. -/
theorem lindleyIdle_const_self {w₀ : ℝ} (hw₀ : 0 ≤ w₀) (L : ℝ) (n : ℕ) :
    lindleyIdle w₀ (fun _ ↦ L) (fun _ ↦ L) n = 0 := lindleyIdle_const_of_le hw₀ (le_refl L) n

/-- Underload $D/D/1$ draining formula (`L ≤ Δ`, `0 ≤ w₀`):
$W_n = \max\bigl(0, w_0 - n(\Delta - L)\bigr)$. -/
theorem lindleyWait_const_of_ge_of_nonneg {w₀ L Δ : ℝ} (hw₀ : 0 ≤ w₀) (hLΔ : L ≤ Δ) (n : ℕ) :
    lindleyWait w₀ (fun _ ↦ L) (fun _ ↦ Δ) n = max 0 (w₀ - (n : ℝ) * (Δ - L)) := by
  induction n with
  | zero => simp [max_eq_right hw₀]
  | succ n ih =>
    rw [lindleyWait_succ, ih]
    rcases le_total 0 (w₀ - (n : ℝ) * (Δ - L)) with h | h
    · rw [max_eq_right h]; congr 1; push_cast; ring
    · rw [max_eq_left h, max_eq_left (by linarith), max_eq_left (by push_cast; linarith)]

/-- Underload $D/D/1$ regime (`L ≤ Δ`, `w₀ = 0`): waiting time vanishes identically. -/
theorem lindleyWait_const_of_ge {L Δ : ℝ} (hLΔ : L ≤ Δ) (n : ℕ) :
    lindleyWait 0 (fun _ ↦ L) (fun _ ↦ Δ) n = 0 := by
  rw [lindleyWait_const_of_ge_of_nonneg le_rfl hLΔ n, max_eq_left]
  have := mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hLΔ); linarith

/-- Underload $D/D/1$ regime (`L ≤ Δ`, `w₀ = 0`): every post-initial cycle has idle `Δ - L`. -/
theorem lindleyIdle_const_succ_of_ge {L Δ : ℝ} (hLΔ : L ≤ Δ) (n : ℕ) :
    lindleyIdle 0 (fun _ ↦ L) (fun _ ↦ Δ) (n + 1) = Δ - L := by
  rw [lindleyIdle_succ, lindleyWait_const_of_ge hLΔ n, zero_add, max_eq_right (sub_nonneg.mpr hLΔ)]

/-- Strict underload $D/D/1$ regime (`L < Δ`, `w₀ = 0`): strictly positive idle time. -/
theorem lindleyIdle_const_succ_pos_of_gt {L Δ : ℝ} (hLΔ : L < Δ) (n : ℕ) :
    0 < lindleyIdle 0 (fun _ ↦ L) (fun _ ↦ Δ) (n + 1) := by
  rw [lindleyIdle_const_succ_of_ge hLΔ.le n]; exact sub_pos.mpr hLΔ

/-- Eventual emptying in the underloaded $D/D/1$ queue once `w₀ ≤ n * (Δ - L)`. -/
theorem lindleyWait_const_eq_zero_of_le_mul {w₀ L Δ : ℝ} (hw₀ : 0 ≤ w₀) (hLΔ : L ≤ Δ)
    {n : ℕ} (hn : w₀ ≤ (n : ℝ) * (Δ - L)) : lindleyWait w₀ (fun _ ↦ L) (fun _ ↦ Δ) n = 0 := by
  rw [lindleyWait_const_of_ge_of_nonneg hw₀ hLΔ n, max_eq_left (sub_nonpos.mpr hn)]

end DeterministicFluidRegimes

/-! ### Scheduled Arrival Count, Traffic Intensity, Idle Fraction, and Kingman's Approximation -/

section TrafficIntensityAndKingman

/-- Number of regularly scheduled arrivals $N(T, \Delta) = \lfloor T / \Delta \rfloor$. -/
noncomputable def scheduledArrivalCount (T Δ : ℝ) : ℕ := Nat.floor (T / Δ)

/-- Definitional formula for `ProbabilityTheory.scheduledArrivalCount`. -/
lemma scheduledArrivalCount_def (T Δ : ℝ) : scheduledArrivalCount T Δ = Nat.floor (T / Δ) := rfl

@[simp, grind =] lemma scheduledArrivalCount_zero_left (Δ : ℝ) :
    scheduledArrivalCount 0 Δ = 0 := by simp [scheduledArrivalCount_def]

@[simp, grind =] lemma scheduledArrivalCount_zero_right (T : ℝ) :
    scheduledArrivalCount T 0 = 0 := by simp [scheduledArrivalCount_def]

/-- Lower-bound floor property: `N(T, Δ) * Δ ≤ T` for `0 ≤ T` and `0 ≤ Δ`. -/
theorem scheduledArrivalCount_mul_le {T Δ : ℝ} (hT : 0 ≤ T) (hΔ : 0 ≤ Δ) :
    (scheduledArrivalCount T Δ : ℝ) * Δ ≤ T := by
  rw [scheduledArrivalCount_def]
  rcases hΔ.eq_or_lt with rfl | hpos
  · simp [hT]
  · exact (le_div_iff₀ hpos).mp (Nat.floor_le (div_nonneg hT hpos.le))

/-- Upper-bound floor property: `T < (N(T, Δ) + 1) * Δ` for `0 < Δ`. -/
theorem lt_succ_scheduledArrivalCount_mul (T : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    T < ((scheduledArrivalCount T Δ + 1 : ℕ) : ℝ) * Δ := by
  rw [scheduledArrivalCount_def, Nat.cast_add, Nat.cast_one]
  exact (div_lt_iff₀ hΔ).mp (Nat.lt_floor_add_one (T / Δ))

/-- Antitonicity of `scheduledArrivalCount` in the inter-arrival spacing `Δ > 0` (`0 ≤ T`). -/
theorem scheduledArrivalCount_anti {T Δ₁ Δ₂ : ℝ} (hT : 0 ≤ T) (hΔ₁ : 0 < Δ₁) (hΔ : Δ₁ ≤ Δ₂) :
    scheduledArrivalCount T Δ₂ ≤ scheduledArrivalCount T Δ₁ := by
  rw [scheduledArrivalCount_def, scheduledArrivalCount_def]
  exact Nat.floor_mono (div_le_div_of_nonneg_left hT hΔ₁ hΔ)

/-- Monotonicity of `scheduledArrivalCount` in the horizon `T` (`0 ≤ Δ`). -/
theorem scheduledArrivalCount_mono {T₁ T₂ Δ : ℝ} (hΔ : 0 ≤ Δ) (hT : T₁ ≤ T₂) :
    scheduledArrivalCount T₁ Δ ≤ scheduledArrivalCount T₂ Δ := by
  rw [scheduledArrivalCount_def, scheduledArrivalCount_def]
  exact Nat.floor_mono (div_le_div_of_nonneg_right hT hΔ)

/-- Exact bracket characterization of `scheduledArrivalCount T Δ = k` for `0 < Δ`, `0 ≤ T`. -/
theorem scheduledArrivalCount_eq_iff {T Δ : ℝ} {k : ℕ} (hΔ : 0 < Δ) (hT : 0 ≤ T) :
    scheduledArrivalCount T Δ = k ↔ (k : ℝ) * Δ ≤ T ∧ T < ((k + 1 : ℕ) : ℝ) * Δ := by
  rw [scheduledArrivalCount_def, Nat.floor_eq_iff (div_nonneg hT hΔ.le),
    le_div_iff₀ hΔ, div_lt_iff₀ hΔ, Nat.cast_add, Nat.cast_one]

/-- Single-server traffic intensity (utilization) $\rho(L, \Delta) = L / \Delta$. -/
noncomputable def singleServerTrafficIntensity (L Δ : ℝ) : ℝ := L / Δ

/-- Definitional formula for `ProbabilityTheory.singleServerTrafficIntensity`. -/
lemma singleServerTrafficIntensity_def (L Δ : ℝ) :
    singleServerTrafficIntensity L Δ = L / Δ := rfl

@[simp, grind =] lemma singleServerTrafficIntensity_zero_left (Δ : ℝ) :
    singleServerTrafficIntensity 0 Δ = 0 := by simp [singleServerTrafficIntensity_def]

@[simp, grind =] lemma singleServerTrafficIntensity_zero_right (L : ℝ) :
    singleServerTrafficIntensity L 0 = 0 := by simp [singleServerTrafficIntensity_def]

@[simp, grind =] lemma singleServerTrafficIntensity_one_right (L : ℝ) :
    singleServerTrafficIntensity L 1 = L := by simp [singleServerTrafficIntensity_def]

/-- Nonnegativity of traffic intensity for `0 ≤ L` and `0 ≤ Δ`. -/
theorem singleServerTrafficIntensity_nonneg {L Δ : ℝ} (hL : 0 ≤ L) (hΔ : 0 ≤ Δ) :
    0 ≤ singleServerTrafficIntensity L Δ := div_nonneg hL hΔ

/-- Strict positivity of traffic intensity for `0 < L` and `0 < Δ`. -/
theorem singleServerTrafficIntensity_pos {L Δ : ℝ} (hL : 0 < L) (hΔ : 0 < Δ) :
    0 < singleServerTrafficIntensity L Δ := div_pos hL hΔ

/-- Stability threshold: for `0 < Δ`, $\rho(L, \Delta) < 1 \iff L < \Delta$. -/
theorem singleServerTrafficIntensity_lt_one_iff {L Δ : ℝ} (hΔ : 0 < Δ) :
    singleServerTrafficIntensity L Δ < 1 ↔ L < Δ := by
  rw [singleServerTrafficIntensity_def, div_lt_one hΔ]

/-- At `Δ = L ≠ 0`, traffic intensity equals `1`. -/
theorem singleServerTrafficIntensity_self {L : ℝ} (hL : L ≠ 0) :
    singleServerTrafficIntensity L L = 1 := div_self hL

/-- Exact utilization factor reduction: $\rho / (1 - \rho) = L / (\Delta - L)$ (`Δ ≠ 0, Δ ≠ L`). -/
theorem singleServerTrafficIntensity_div_sub_eq {L Δ : ℝ} (hΔ : Δ ≠ 0) (hΔL : Δ ≠ L) :
    singleServerTrafficIntensity L Δ / (1 - singleServerTrafficIntensity L Δ) = L / (Δ - L) := by
  rw [singleServerTrafficIntensity_def]; have hsub : Δ - L ≠ 0 := sub_ne_zero.mpr hΔL
  field_simp [hΔ, hsub]

/-- Traffic intensity is strictly antitone in `Δ > 0` when `0 < L`. -/
theorem strictAntiOn_singleServerTrafficIntensity {L : ℝ} (hL : 0 < L) :
    StrictAntiOn (singleServerTrafficIntensity L) (Set.Ioi 0) :=
  fun _ hΔ₁ _ _ hlt ↦ div_lt_div_of_pos_left hL hΔ₁ hlt

/-- Long-run single-server idle fraction $1 - \rho(L, \Delta) = 1 - L / \Delta$. -/
noncomputable def singleServerIdleFraction (L Δ : ℝ) : ℝ := 1 - singleServerTrafficIntensity L Δ

/-- Definitional formula for `ProbabilityTheory.singleServerIdleFraction`. -/
lemma singleServerIdleFraction_def (L Δ : ℝ) :
    singleServerIdleFraction L Δ = 1 - singleServerTrafficIntensity L Δ := rfl

@[simp, grind =] lemma singleServerIdleFraction_zero_left (Δ : ℝ) :
    singleServerIdleFraction 0 Δ = 1 := by simp [singleServerIdleFraction_def]

@[simp, grind =] lemma singleServerIdleFraction_zero_right (L : ℝ) :
    singleServerIdleFraction L 0 = 1 := by simp [singleServerIdleFraction_def]

/-- Fraction form `1 - L / Δ = (Δ - L) / Δ` for `Δ ≠ 0`. -/
theorem singleServerIdleFraction_eq_sub_div {L Δ : ℝ} (hΔ : Δ ≠ 0) :
    singleServerIdleFraction L Δ = (Δ - L) / Δ := by
  rw [singleServerIdleFraction_def, singleServerTrafficIntensity_def]; field_simp [hΔ]

/-- For `0 < Δ`, the idle fraction is strictly positive iff `L < Δ`. -/
theorem singleServerIdleFraction_pos_iff {L Δ : ℝ} (hΔ : 0 < Δ) :
    0 < singleServerIdleFraction L Δ ↔ L < Δ := by
  rw [singleServerIdleFraction_def, sub_pos, singleServerTrafficIntensity_lt_one_iff hΔ]

/-- Strict positivity of the idle fraction when `0 < Δ` and `L < Δ`. -/
theorem singleServerIdleFraction_pos {L Δ : ℝ} (hΔ : 0 < Δ) (hLΔ : L < Δ) :
    0 < singleServerIdleFraction L Δ := (singleServerIdleFraction_pos_iff hΔ).mpr hLΔ

/-- Strict monotonicity of the idle fraction `Δ ↦ 1 - L / Δ` on `(0, ∞)` when `0 < L`. -/
theorem strictMonoOn_singleServerIdleFraction {L : ℝ} (hL : 0 < L) :
    StrictMonoOn (singleServerIdleFraction L) (Set.Ioi 0) := fun _ hΔ₁ _ _ hlt ↦ by
  rw [singleServerIdleFraction_def, singleServerIdleFraction_def]
  linarith [strictAntiOn_singleServerTrafficIntensity hL hΔ₁ (hΔ₁.trans hlt) hlt]

/-- Partition-of-unity identity: traffic intensity plus idle fraction equals `1`. -/
theorem singleServerTrafficIntensity_add_idleFraction (L Δ : ℝ) :
    singleServerTrafficIntensity L Δ + singleServerIdleFraction L Δ = 1 := by
  rw [singleServerIdleFraction_def, add_sub_cancel]

/-- Kingman's VUT waiting-time approximation for a $GI/G/1$ queue:
$W_q \approx \frac{\rho}{1 - \rho}\,\frac{c_a^2 + c_s^2}{2}\,L$. -/
noncomputable def kingmanWaitingApprox (ρ caSq csSq L : ℝ) : ℝ :=
  (ρ / (1 - ρ)) * ((caSq + csSq) / 2) * L

/-- Definitional formula for `ProbabilityTheory.kingmanWaitingApprox`. -/
lemma kingmanWaitingApprox_def (ρ caSq csSq L : ℝ) :
    kingmanWaitingApprox ρ caSq csSq L = (ρ / (1 - ρ)) * ((caSq + csSq) / 2) * L := rfl

@[simp, grind =] lemma kingmanWaitingApprox_zero_rho (caSq csSq L : ℝ) :
    kingmanWaitingApprox 0 caSq csSq L = 0 := by simp [kingmanWaitingApprox_def]

@[simp, grind =] lemma kingmanWaitingApprox_zero_mean (ρ caSq csSq : ℝ) :
    kingmanWaitingApprox ρ caSq csSq 0 = 0 := by simp [kingmanWaitingApprox_def]

/-- Nonnegativity of `kingmanWaitingApprox` under standard queueing parameter ranges. -/
theorem kingmanWaitingApprox_nonneg {ρ caSq csSq L : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hca : 0 ≤ caSq) (hcs : 0 ≤ csSq) (hL : 0 ≤ L) : 0 ≤ kingmanWaitingApprox ρ caSq csSq L := by
  rw [kingmanWaitingApprox_def]; have h1 : 0 < 1 - ρ := sub_pos.mpr hρ1; positivity

/-- Strict positivity of `kingmanWaitingApprox` when `0 < ρ < 1`, `0 < caSq + csSq`, `0 < L`. -/
theorem kingmanWaitingApprox_pos {ρ caSq csSq L : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hvar : 0 < caSq + csSq) (hL : 0 < L) : 0 < kingmanWaitingApprox ρ caSq csSq L := by
  rw [kingmanWaitingApprox_def]; have h1 : 0 < 1 - ρ := sub_pos.mpr hρ1; positivity

/-- Exact $M/M/1$ specialization ($c_a^2 = c_s^2 = 1$): Pollaczek–Khinchin mean waiting time. -/
theorem kingmanWaitingApprox_mm1_eq (ρ L : ℝ) :
    kingmanWaitingApprox ρ 1 1 L = (ρ / (1 - ρ)) * L := by rw [kingmanWaitingApprox_def]; norm_num

/-- Kingman's $D/G/1$ waiting-time formula $W_q(\Delta) = \frac{\sigma^2}{2(\Delta - L)}$. -/
noncomputable def dg1KingmanWaiting (L σ Δ : ℝ) : ℝ := σ ^ 2 / (2 * (Δ - L))

/-- Definitional formula for `ProbabilityTheory.dg1KingmanWaiting`. -/
lemma dg1KingmanWaiting_def (L σ Δ : ℝ) : dg1KingmanWaiting L σ Δ = σ ^ 2 / (2 * (Δ - L)) := rfl

@[simp, grind =] lemma dg1KingmanWaiting_zero_sigma (L Δ : ℝ) :
    dg1KingmanWaiting L 0 Δ = 0 := by simp [dg1KingmanWaiting_def]

@[simp, grind =] lemma dg1KingmanWaiting_self (L σ : ℝ) :
    dg1KingmanWaiting L σ L = 0 := by simp [dg1KingmanWaiting_def]

/-- First algebraic reduction of Kingman's $D/G/1$ formula ($c_a^2 = 0$, $c_s^2 = \sigma^2 / L^2$)
for `L ≠ 0`, `Δ ≠ 0`, and `Δ ≠ L`. -/
theorem kingmanWaitingApprox_dg1_eq_mul_div {L Δ : ℝ} (σ : ℝ)
    (hL : L ≠ 0) (hΔ : Δ ≠ 0) (hΔL : Δ ≠ L) :
    kingmanWaitingApprox (singleServerTrafficIntensity L Δ) 0 (σ ^ 2 / L ^ 2) L =
      (L / (Δ - L)) * (σ ^ 2 / (2 * L)) := by
  rw [kingmanWaitingApprox_def, singleServerTrafficIntensity_div_sub_eq hΔ hΔL, zero_add,
    mul_assoc]
  congr 1; field_simp [hL]

/-- Second algebraic reduction canceling `L` for `L ≠ 0` and `Δ ≠ L`. -/
theorem dg1_mul_div_eq_dg1KingmanWaiting {L Δ : ℝ} (σ : ℝ) (hL : L ≠ 0) (hΔL : Δ ≠ L) :
    (L / (Δ - L)) * (σ ^ 2 / (2 * L)) = dg1KingmanWaiting L σ Δ := by
  rw [dg1KingmanWaiting_def]; have hsub : Δ - L ≠ 0 := sub_ne_zero.mpr hΔL; field_simp [hL, hsub]

/-- Exact algebraic bridge from `kingmanWaitingApprox` at $c_a^2 = 0, c_s^2 = \sigma^2 / L^2$
to `dg1KingmanWaiting` for `L ≠ 0`, `Δ ≠ 0`, and `Δ ≠ L`. -/
theorem kingmanWaitingApprox_dg1_eq {L Δ : ℝ} (σ : ℝ)
    (hL : L ≠ 0) (hΔ : Δ ≠ 0) (hΔL : Δ ≠ L) :
    kingmanWaitingApprox (singleServerTrafficIntensity L Δ) 0 (σ ^ 2 / L ^ 2) L =
      dg1KingmanWaiting L σ Δ :=
  (kingmanWaitingApprox_dg1_eq_mul_div σ hL hΔ hΔL).trans
    (dg1_mul_div_eq_dg1KingmanWaiting σ hL hΔL)

/-- Nonnegativity of `dg1KingmanWaiting` in the underload region `L < Δ`. -/
theorem dg1KingmanWaiting_nonneg {L Δ : ℝ} (σ : ℝ) (hLΔ : L < Δ) :
    0 ≤ dg1KingmanWaiting L σ Δ := by
  rw [dg1KingmanWaiting_def]; have hsub : 0 < Δ - L := sub_pos.mpr hLΔ; positivity

/-- Strict positivity of `dg1KingmanWaiting` when `L < Δ` and `σ ≠ 0`. -/
theorem dg1KingmanWaiting_pos {L σ Δ : ℝ} (hLΔ : L < Δ) (hσ : σ ≠ 0) :
    0 < dg1KingmanWaiting L σ Δ := by
  rw [dg1KingmanWaiting_def]
  exact div_pos (sq_pos_of_ne_zero hσ) (mul_pos two_pos (sub_pos.mpr hLΔ))

/-- Strict antitonicity of `dg1KingmanWaiting L σ` on `(L, ∞)` when `σ ≠ 0`. -/
theorem strictAntiOn_dg1KingmanWaiting {L σ : ℝ} (hσ : σ ≠ 0) :
    StrictAntiOn (dg1KingmanWaiting L σ) (Set.Ioi L) := fun _ hΔ₁ _ _ hlt ↦ by
  rw [dg1KingmanWaiting_def, dg1KingmanWaiting_def]
  exact div_lt_div_of_pos_left (sq_pos_of_ne_zero hσ)
    (mul_pos two_pos (sub_pos.mpr hΔ₁)) (by linarith)

/-- Strict convexity of `dg1KingmanWaiting L σ` on `(L, ∞)` when `σ ≠ 0`. -/
theorem strictConvexOn_dg1KingmanWaiting {L σ : ℝ} (hσ : σ ≠ 0) :
    StrictConvexOn ℝ (Set.Ioi L) (dg1KingmanWaiting L σ) := by
  refine ⟨convex_Ioi L, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [dg1KingmanWaiting_def, smul_eq_mul]
  set u : ℝ := x - L; set v : ℝ := y - L
  have hu : 0 < u := sub_pos.mpr hx; have hv : 0 < v := sub_pos.mpr hy
  have huv : u ≠ v := fun h ↦ hxy (by linarith)
  rw [show a * x + b * y - L = a * u + b * v by linear_combination L * hab]
  have hauv : 0 < a * u + b * v := by positivity
  have hinv : 1 / (a * u + b * v) < a * (1 / u) + b * (1 / v) := by
    have hdiff : a * (1 / u) + b * (1 / v) - 1 / (a * u + b * v) =
        a * b * (u - v) ^ 2 / (u * v * (a * u + b * v)) := by
      field_simp [hu.ne', hv.ne', hauv.ne']; linear_combination u * v * (a + b + 1) * hab
    have hpos : 0 < a * b * (u - v) ^ 2 / (u * v * (a * u + b * v)) :=
      div_pos (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr huv))) (by positivity)
    linarith
  have hL : σ ^ 2 / (2 * (a * u + b * v)) = (σ ^ 2 / 2) * (1 / (a * u + b * v)) := by
    field_simp [hauv.ne']
  have hR : a * (σ ^ 2 / (2 * u)) + b * (σ ^ 2 / (2 * v)) =
      (σ ^ 2 / 2) * (a * (1 / u) + b * (1 / v)) := by field_simp [hu.ne', hv.ne']
  rw [hL, hR]; exact mul_lt_mul_of_pos_left hinv (div_pos (sq_pos_of_ne_zero hσ) two_pos)

/-- Convexity of `dg1KingmanWaiting L σ` on `(L, ∞)` for arbitrary `σ : ℝ`. -/
theorem convexOn_dg1KingmanWaiting (L σ : ℝ) :
    ConvexOn ℝ (Set.Ioi L) (dg1KingmanWaiting L σ) := by
  by_cases hσ : σ = 0
  · subst hσ; exact ⟨convex_Ioi L, fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩
  · exact (strictConvexOn_dg1KingmanWaiting hσ).convexOn

end TrafficIntensityAndKingman

/-! ### Non-Vacuity and Sharpness Witnesses -/

section NonVacuityAndSharpnessWitnesses

/-- Concrete overload regime witness (`L = 3, Δ = 2, w₀ = 0`). -/
theorem lindley_overload_witness :
    (∀ n : ℕ, lindleyWait 0 (fun _ ↦ 3) (fun _ ↦ 2) n = (n : ℝ)) ∧
      (∀ n : ℕ, lindleyIdle 0 (fun _ ↦ 3) (fun _ ↦ 2) n = 0) ∧
      singleServerTrafficIntensity 3 2 = 3 / 2 ∧ singleServerIdleFraction 3 2 = -(1 / 2) := by
  refine ⟨fun n ↦ ?_, fun n ↦ lindleyIdle_const_of_le le_rfl (by norm_num : (2 : ℝ) ≤ 3) n,
    by rw [singleServerTrafficIntensity_def],
    by rw [singleServerIdleFraction_def, singleServerTrafficIntensity_def]; norm_num⟩
  rw [lindleyWait_zero_const_of_le (by norm_num)]; ring

/-- Concrete critical regime witness (`L = 2, Δ = 2, w₀ = 0`). -/
theorem lindley_critical_witness :
    (∀ n : ℕ, lindleyWait 0 (fun _ ↦ 2) (fun _ ↦ 2) n = 0) ∧
      (∀ n : ℕ, lindleyIdle 0 (fun _ ↦ 2) (fun _ ↦ 2) n = 0) ∧
      singleServerTrafficIntensity 2 2 = 1 ∧ singleServerIdleFraction 2 2 = 0 :=
  ⟨lindleyWait_const_self 2, lindleyIdle_const_self le_rfl 2,
    singleServerTrafficIntensity_self (by norm_num),
    by rw [singleServerIdleFraction_def, singleServerTrafficIntensity_self (by norm_num), sub_self]⟩

/-- Concrete underload regime witness (`L = 2, Δ = 3, w₀ = 0`). -/
theorem lindley_underload_witness :
    (∀ n : ℕ, lindleyWait 0 (fun _ ↦ 2) (fun _ ↦ 3) n = 0) ∧
      (∀ n : ℕ, lindleyIdle 0 (fun _ ↦ 2) (fun _ ↦ 3) (n + 1) = 1) ∧
      singleServerTrafficIntensity 2 3 = 2 / 3 ∧ singleServerIdleFraction 2 3 = 1 / 3 := by
  refine ⟨lindleyWait_const_of_ge (by norm_num), fun n ↦ ?_,
    by rw [singleServerTrafficIntensity_def],
    by rw [singleServerIdleFraction_def, singleServerTrafficIntensity_def]; norm_num⟩
  rw [lindleyIdle_const_succ_of_ge (by norm_num : (2 : ℝ) ≤ 3) n]; norm_num

/-- Concrete positive witness for `dg1KingmanWaiting` (`L = 2, σ = 1, Δ = 3` gives `1 / 2`). -/
theorem dg1KingmanWaiting_pos_witness :
    dg1KingmanWaiting 2 1 3 = 1 / 2 ∧ 0 < dg1KingmanWaiting 2 1 3 := by
  rw [dg1KingmanWaiting_def]; norm_num

/-- Sharpness witness for `σ ≠ 0`: at `σ = 0`, `dg1KingmanWaiting 2 0` vanishes identically and
is neither strictly antitone nor strictly convex on `(2, ∞)`. -/
theorem dg1KingmanWaiting_zero_sigma_witness :
    dg1KingmanWaiting 2 0 3 = 0 ∧ ¬ StrictAntiOn (dg1KingmanWaiting 2 0) (Set.Ioi 2) ∧
      ¬ StrictConvexOn ℝ (Set.Ioi 2) (dg1KingmanWaiting 2 0) := by
  refine ⟨dg1KingmanWaiting_zero_sigma 2 3, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlt := h (by norm_num : (3 : ℝ) ∈ Set.Ioi 2) (by norm_num : (4 : ℝ) ∈ Set.Ioi 2)
      (by norm_num : (3 : ℝ) < 4); simp at hlt
  · have hlt := h.2 (by norm_num : (3 : ℝ) ∈ Set.Ioi 2) (by norm_num : (4 : ℝ) ∈ Set.Ioi 2)
      (by norm_num : (3 : ℝ) ≠ 4) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1); simp at hlt

/-- Sharpness witness for `0 ≤ w₀` in `lindleyWait_nonneg`. -/
theorem lindleyWait_neg_init_witness :
    lindleyWait (-1) (fun _ ↦ 2) (fun _ ↦ 2) 0 < 0 ∧
      0 ≤ lindleyWait (-1) (fun _ ↦ 2) (fun _ ↦ 2) 1 :=
  ⟨by simp, lindleyWait_succ_nonneg (-1) (fun _ ↦ 2) (fun _ ↦ 2) 0⟩

/-- Strict subadditivity witness showing `lindleyWait_add_le` can be strict (`0 < 1`). -/
theorem lindleyWait_strict_subadditive_witness :
    lindleyWait (0 + 0) ((fun _ ↦ (0 : ℝ)) + (fun _ ↦ 1)) ((fun _ ↦ (1 : ℝ)) + (fun _ ↦ 0)) 1 <
      lindleyWait 0 (fun _ ↦ 0) (fun _ ↦ 1) 1 + lindleyWait 0 (fun _ ↦ 1) (fun _ ↦ 0) 1 := by
  simp only [lindleyWait_succ, lindleyWait_zero, Pi.add_apply]; norm_num

end NonVacuityAndSharpnessWitnesses

end ProbabilityTheory
