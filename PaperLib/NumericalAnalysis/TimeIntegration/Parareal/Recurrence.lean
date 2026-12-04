module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Discrete Parareal Error Recurrence and Generating-Function Binomial Bounds

General discrete two-parameter Parareal error recurrence, comparison principles, negative-binomial
power series identities, finite Mean Value Theorem binomial coefficient estimates, and closed-form
binomial-plus-defect recurrence bounds.

## Main declarations

- `NumericalAnalysis.Parareal.pararealRecurrence`,
  `NumericalAnalysis.Parareal.pararealRecurrence_nonneg`,
  `NumericalAnalysis.Parareal.le_pararealRecurrence_of_le`,
  `NumericalAnalysis.Parareal.le_pararealRecurrence`.
- `NumericalAnalysis.Parareal.inv_one_sub_pow_hasSum`,
  `NumericalAnalysis.Parareal.inv_one_sub_pow_eq_tsum`,
  `NumericalAnalysis.Parareal.binomial_bound_one`,
  `NumericalAnalysis.Parareal.sum_choose_mul_pow_le_mvt`,
  `NumericalAnalysis.Parareal.binomial_bound_two`,
  `NumericalAnalysis.Parareal.pararealRecurrence_le_self`,
  `NumericalAnalysis.Parareal.pararealRecurrence_le`.
-/

@[expose] public section

namespace NumericalAnalysis.Parareal

/-! ### Discrete Parareal Recurrence -/

section Recurrence

/-- Discrete two-parameter Parareal error recurrence `e n k` at slice `n` and iteration `k`. -/
def pararealRecurrence (α β γ δ : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, 0 => γ + β * pararealRecurrence α β γ δ n 0
  | n + 1, k + 1 =>
    α * pararealRecurrence α β γ δ n k + β * pararealRecurrence α β γ δ n (k + 1) + δ

lemma pararealRecurrence_def (α β γ δ : ℝ) (n k : ℕ) :
    pararealRecurrence α β γ δ n k =
      match n, k with
      | 0, _ => 0
      | m + 1, 0 => γ + β * pararealRecurrence α β γ δ m 0
      | m + 1, j + 1 =>
        α * pararealRecurrence α β γ δ m j + β * pararealRecurrence α β γ δ m (j + 1) + δ := by
  cases n <;> cases k <;> rfl

@[simp, grind =] lemma pararealRecurrence_zero_left (α β γ δ : ℝ) (k : ℕ) :
    pararealRecurrence α β γ δ 0 k = 0 := rfl

@[simp, grind =] lemma pararealRecurrence_succ_zero (α β γ δ : ℝ) (n : ℕ) :
    pararealRecurrence α β γ δ (n + 1) 0 = γ + β * pararealRecurrence α β γ δ n 0 := rfl

@[simp, grind =] lemma pararealRecurrence_succ_succ (α β γ δ : ℝ) (n k : ℕ) :
    pararealRecurrence α β γ δ (n + 1) (k + 1) =
      α * pararealRecurrence α β γ δ n k + β * pararealRecurrence α β γ δ n (k + 1) + δ := rfl

/-- Nonnegativity of `pararealRecurrence` under nonnegative parameters `α, β, γ, δ ≥ 0`. -/
theorem pararealRecurrence_nonneg {α β γ δ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (n k : ℕ) : 0 ≤ pararealRecurrence α β γ δ n k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => simp only [pararealRecurrence_succ_zero]; exact add_nonneg hγ (mul_nonneg hβ (ih 0))
    | succ k =>
      simp only [pararealRecurrence_succ_succ]
      exact add_nonneg (add_nonneg (mul_nonneg hα (ih k)) (mul_nonneg hβ (ih (k + 1)))) hδ

/-- Finite-horizon comparison principle for `pararealRecurrence` up to horizon `N`. -/
theorem le_pararealRecurrence_of_le {α β γ δ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {e : ℕ → ℕ → ℝ}
    {N : ℕ} (h0 : ∀ k, e 0 k ≤ 0) (hk0 : ∀ n < N, e (n + 1) 0 ≤ γ + β * e n 0)
    (hstep : ∀ n < N, ∀ k, e (n + 1) (k + 1) ≤ α * e n k + β * e n (k + 1) + δ)
    {n : ℕ} (hn : n ≤ N) (k : ℕ) :
    e n k ≤ pararealRecurrence α β γ δ n k := by
  induction n generalizing k with
  | zero => simpa using h0 k
  | succ n ih =>
    have hn_lt : n < N := Nat.lt_of_succ_le hn
    cases k with
    | zero =>
      refine (hk0 n hn_lt).trans ?_; rw [pararealRecurrence_succ_zero]; gcongr; exact ih hn_lt.le 0
    | succ k =>
      refine (hstep n hn_lt k).trans ?_; rw [pararealRecurrence_succ_succ]
      gcongr <;> exact ih hn_lt.le _

/-- Global comparison principle for `pararealRecurrence` for all `n, k : ℕ`. -/
theorem le_pararealRecurrence {α β γ δ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {e : ℕ → ℕ → ℝ}
    (h0 : ∀ k, e 0 k ≤ 0) (hk0 : ∀ n, e (n + 1) 0 ≤ γ + β * e n 0)
    (hstep : ∀ n k, e (n + 1) (k + 1) ≤ α * e n k + β * e n (k + 1) + δ) (n k : ℕ) :
    e n k ≤ pararealRecurrence α β γ δ n k :=
  le_pararealRecurrence_of_le hα hβ h0 (fun m _ ↦ hk0 m) (fun m _ ↦ hstep m) le_rfl k

end Recurrence

/-! ### Generating-Function and Binomial Recurrence Bounds -/

section GeneratingFunctions

private lemma choose_add_eq_choose_right (k j : ℕ) : (k + j).choose j = (j + k).choose k := by
  have h := Nat.choose_symm (Nat.le_add_left k j)
  rw [Nat.add_sub_cancel] at h
  rw [add_comm k j, h]

/-- Negative-binomial power series `HasSum` identity for `(1 - x)⁻¹ ^ (k + 1)` when `|x| < 1`. -/
theorem inv_one_sub_pow_hasSum {x : ℝ} (hx : |x| < 1) (k : ℕ) :
    HasSum (fun j ↦ ((k + j).choose j : ℝ) * x ^ j) ((1 - x)⁻¹ ^ (k + 1)) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one (r := x) k
    (by simpa [Real.norm_eq_abs] using hx)
  simp_rw [← choose_add_eq_choose_right] at h
  simpa [one_div, inv_pow] using h

/-- Negative-binomial `tsum` formula `(1 - x)⁻¹ ^ (k + 1) = ∑' j, ((k + j).choose j : ℝ) * x ^ j`
for `|x| < 1`. -/
theorem inv_one_sub_pow_eq_tsum {x : ℝ} (hx : |x| < 1) (k : ℕ) :
    (1 - x)⁻¹ ^ (k + 1) = ∑' j, ((k + j).choose j : ℝ) * x ^ j :=
  (inv_one_sub_pow_hasSum hx k).tsum_eq.symm

private lemma hasSum_shifted_choose_mul_pow {c β ζ : ℝ} (hβ : 1 ≤ β)
    (hζ : 0 < ζ) (hβζ : β * ζ < 1) (r : ℕ) :
    HasSum
      (fun j ↦ if r + 1 ≤ j then (j.choose (r + 1) : ℝ) * c * β ^ (j - r - 1) * ζ ^ j else 0)
      (c * ζ ^ (r + 1) * (1 - β * ζ)⁻¹ ^ (r + 2)) := by
  let f : ℕ → ℝ := fun j ↦
    if r + 1 ≤ j then (j.choose (r + 1) : ℝ) * c * β ^ (j - r - 1) * ζ ^ j else 0
  have habs : |β * ζ| < 1 := (abs_of_pos (mul_pos (by linarith) hζ)).trans_lt hβζ
  have hs := (inv_one_sub_pow_hasSum habs (r + 1)).mul_left (c * ζ ^ (r + 1))
  have hrange : ∑ i ∈ Finset.range (r + 1), f i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
      absurd h (by rw [Finset.mem_range] at hi; omega)
  change HasSum f _
  rw [← add_zero (c * ζ ^ (r + 1) * (1 - β * ζ)⁻¹ ^ (r + 2)), ← hrange,
    ← hasSum_nat_add_iff (f := f) (r + 1)]
  refine hs.congr_fun fun m ↦ ?_
  dsimp only [f]
  rw [ite_eq_left_iff.mpr (fun h ↦ (h (Nat.le_add_left (r + 1) m)).elim),
    show m + (r + 1) - r - 1 = m by omega, ← choose_add_eq_choose_right (r + 1) m,
    mul_pow, pow_add]
  ring

/-- First generating-function binomial bound for `1 ≤ β`, `0 < ζ`, `β * ζ < 1`, `0 ≤ γ`,
`0 ≤ α`. -/
theorem binomial_bound_one {α β γ ζ : ℝ} (hβ : 1 ≤ β) (hζ : 0 < ζ) (hβζ : β * ζ < 1)
    (hγ : 0 ≤ γ) (hα : 0 ≤ α) (k : ℕ) :
    γ * α ^ k * ζ ^ (k + 1) / ((1 - ζ) * (1 - β * ζ) ^ (k + 1)) ≤
      ∑' j, if k + 1 ≤ j then
        (j.choose (k + 1) : ℝ) * γ * α ^ k * β ^ (j - k - 1) * ζ ^ j else 0 := by
  have hζ_le : ζ ≤ β * ζ := le_mul_of_one_le_left hζ.le hβ
  have h1mβζ : 0 < 1 - β * ζ := sub_pos.mpr hβζ
  have hden_pos : 0 < (1 - β * ζ) * (1 - β * ζ) ^ (k + 1) :=
    mul_pos h1mβζ (pow_pos h1mβζ (k + 1))
  have hden_le : (1 - β * ζ) * (1 - β * ζ) ^ (k + 1) ≤ (1 - ζ) * (1 - β * ζ) ^ (k + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h1mβζ.le (k + 1))
  have hs := hasSum_shifted_choose_mul_pow (c := γ * α ^ k) hβ hζ hβζ k
  calc γ * α ^ k * ζ ^ (k + 1) / ((1 - ζ) * (1 - β * ζ) ^ (k + 1))
      ≤ γ * α ^ k * ζ ^ (k + 1) / ((1 - β * ζ) * (1 - β * ζ) ^ (k + 1)) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    _ = γ * α ^ k * ζ ^ (k + 1) * (1 - β * ζ)⁻¹ ^ (k + 2) := by
        rw [inv_pow, ← pow_succ', div_eq_mul_inv]
    _ = _ := by simpa [mul_assoc] using hs.tsum_eq.symm

/-- Finite Mean Value Theorem coefficient bound: for `0 ≤ α`, `1 ≤ β`, and `n k : ℕ`, there
exists `α₀ ∈ Set.Icc 0 (α / β)` (hence `α₀ ∈ Set.Icc 0 α` and `β * (1 + α₀) ≤ β + α`) bounding
the truncated binomial sum by `n * β ^ (n - 1) * (1 + α₀) ^ (n - 1)`. -/
theorem sum_choose_mul_pow_le_mvt {α β : ℝ} (hα : 0 ≤ α) (hβ : 1 ≤ β) (n k : ℕ) :
    ∃ α₀ ∈ Set.Icc 0 (α / β),
      ∑ r ∈ Finset.range (min k n), (n.choose (r + 1) : ℝ) * α ^ r * β ^ (n - 1 - r) ≤
        (n : ℝ) * β ^ (n - 1) * (1 + α₀) ^ (n - 1) := by
  have hβ_pos : 0 < β := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact ⟨0, ⟨le_rfl, div_nonneg hα hβ_pos.le⟩, by simp⟩
  · have hsub_le :
        ∑ r ∈ Finset.range (min k n), (n.choose (r + 1) : ℝ) * α ^ r * β ^ (n - 1 - r) ≤
          ∑ r ∈ Finset.range n, (n.choose (r + 1) : ℝ) * α ^ r * β ^ (n - 1 - r) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_right k n))
        (fun _ _ _ ↦ by positivity)
    rcases hα.eq_or_lt with rfl | hα_pos
    · refine ⟨0, ⟨le_rfl, by simp⟩, hsub_le.trans_eq ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      rw [Finset.sum_range_succ']
      have htail : ∑ x ∈ Finset.range m,
          (((m + 1).choose (x + 2) : ℝ) * (0 : ℝ) ^ (x + 1) * β ^ (m - (x + 1))) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp [pow_succ]
      simp
    · have hcont : ContinuousOn (fun t : ℝ ↦ (β + t) ^ n) (Set.Icc 0 α) := by fun_prop
      have hderiv : ∀ t ∈ Set.Ioo 0 α,
          HasDerivAt (fun x : ℝ ↦ (β + x) ^ n) ((n : ℝ) * (β + t) ^ (n - 1)) t := by
        intro t _
        have hb : HasDerivAt (fun x : ℝ ↦ β + x) 1 t := (hasDerivAt_id' t).const_add β
        convert hb.pow n using 1; simp
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ (β + t) ^ n)
        (fun t : ℝ ↦ (n : ℝ) * (β + t) ^ (n - 1)) hα_pos hcont hderiv
      have hbinom : (β + α) ^ n - β ^ n =
          α * ∑ r ∈ Finset.range n, (n.choose (r + 1) : ℝ) * α ^ r * β ^ (n - 1 - r) := by
        rw [add_comm β α, add_pow α β n, Finset.sum_range_succ']
        have h0 : α ^ 0 * β ^ (n - 0) * (n.choose 0 : ℝ) = β ^ n := by simp
        rw [h0, add_sub_cancel_right, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [show n - (r + 1) = n - 1 - r by omega, pow_succ']; ring
      have hsum_eq :
          ∑ r ∈ Finset.range n, (n.choose (r + 1) : ℝ) * α ^ r * β ^ (n - 1 - r) =
            (n : ℝ) * (β + c) ^ (n - 1) := by
        rw [add_zero, sub_zero] at hc_eq
        have hmul : α * ((n : ℝ) * (β + c) ^ (n - 1)) = (β + α) ^ n - β ^ n := by
          rw [hc_eq, mul_div_cancel₀ _ hα_pos.ne']
        rw [hbinom] at hmul
        exact (mul_left_cancel₀ hα_pos.ne' hmul).symm
      refine ⟨c / β, ⟨div_nonneg hc_mem.1.le hβ_pos.le,
        div_le_div_of_nonneg_right hc_mem.2.le hβ_pos.le⟩, hsub_le.trans_eq ?_⟩
      rw [hsum_eq, mul_assoc, ← mul_pow, mul_add, mul_one, mul_div_cancel₀ _ hβ_pos.ne']

/-- Second generating-function binomial bound under the sharp summability guards
`β * ζ < 1` and `α * ζ / (1 - β * ζ) < 1` (with `1 ≤ β`, `0 < ζ`, `0 ≤ α`, `0 ≤ δ`). -/
theorem binomial_bound_two {α β δ ζ : ℝ} (hβ : 1 ≤ β) (hζ : 0 < ζ)
    (hβζ : β * ζ < 1) (hαζ : α * ζ / (1 - β * ζ) < 1) (hα : 0 ≤ α) (hδ : 0 ≤ δ) (k : ℕ) :
    ∃ α₀ : ℕ → ℝ, (∀ n, α₀ n ∈ Set.Icc 0 α) ∧
      δ * ζ / (1 - ζ) * ∑ r ∈ Finset.range k, (α * ζ) ^ r / (1 - β * ζ) ^ (r + 1) ≤
        ∑' n : ℕ, if 1 ≤ n then
          (n : ℝ) * δ * β ^ (n - 1) * (1 + α₀ n) ^ (n - 1) * ζ ^ n else 0 := by
  classical
  have hβ_pos : 0 < β := by linarith
  have h1mβζ : 0 < 1 - β * ζ := sub_pos.mpr hβζ
  have hβαζ : (β + α) * ζ < 1 := by
    have hlt : α * ζ < 1 - β * ζ := (div_lt_one h1mβζ).mp hαζ
    linarith
  have hinv_le : (1 - ζ)⁻¹ ≤ (1 - β * ζ)⁻¹ :=
    inv_anti₀ h1mβζ (by linarith [le_mul_of_one_le_left hζ.le hβ])
  let g : ℕ → ℕ → ℝ := fun r n ↦
    if r + 1 ≤ n then (n.choose (r + 1) : ℝ) * (δ * α ^ r) * β ^ (n - r - 1) * ζ ^ n else 0
  have hg_hasSum : ∀ r : ℕ,
      HasSum (g r) (δ * α ^ r * ζ ^ (r + 1) * (1 - β * ζ)⁻¹ ^ (r + 2)) :=
    fun r ↦ hasSum_shifted_choose_mul_pow (c := δ * α ^ r) hβ hζ hβζ r
  have hg_summable : ∀ r : ℕ, Summable (g r) := fun r ↦ (hg_hasSum r).summable
  have hchoose := fun n ↦ sum_choose_mul_pow_le_mvt hα hβ n k
  let α₀ : ℕ → ℝ := fun n ↦ (hchoose n).choose
  have hα₀_div : ∀ n, α₀ n ∈ Set.Icc 0 (α / β) := fun n ↦ (hchoose n).choose_spec.1
  have hα₀_mem : ∀ n, α₀ n ∈ Set.Icc 0 α := fun n ↦
    ⟨(hα₀_div n).1, (hα₀_div n).2.trans (div_le_self hα hβ)⟩
  have hα₀_le : ∀ n,
      ∑ r ∈ Finset.range (min k n), (n.choose (r + 1) : ℝ) * α ^ r * β ^ (n - 1 - r) ≤
        (n : ℝ) * β ^ (n - 1) * (1 + α₀ n) ^ (n - 1) :=
    fun n ↦ (hchoose n).choose_spec.2
  let rhs : ℕ → ℝ := fun n ↦
    if 1 ≤ n then (n : ℝ) * δ * β ^ (n - 1) * (1 + α₀ n) ^ (n - 1) * ζ ^ n else 0
  let dom : ℕ → ℝ := fun n ↦
    if 1 ≤ n then (n : ℝ) * δ * (β + α) ^ (n - 1) * ζ ^ n else 0
  have hdom_summable : Summable dom := by
    have habs : |(β + α) * ζ| < 1 := (abs_of_nonneg (by positivity)).trans_lt hβαζ
    rw [← summable_nat_add_iff 1]
    refine ((inv_one_sub_pow_hasSum habs 1).summable.mul_left (δ * ζ)).congr fun m ↦ ?_
    have hm_choose : ((1 + m).choose m : ℝ) = ((m + 1 : ℕ) : ℝ) := by
      rw [choose_add_eq_choose_right, Nat.choose_one_right]
    simp only [dom, le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel, hm_choose]
    rw [mul_pow, pow_succ]; ring
  have hrhs_summable : Summable rhs := by
    refine hdom_summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    · by_cases hn : 1 ≤ n
      · have h0 : 0 ≤ α₀ n := (hα₀_mem n).1; simp only [rhs, hn, ↓reduceIte]; positivity
      · simp [rhs, hn]
    · by_cases hn : 1 ≤ n
      · have hmem := hα₀_div n; simp only [rhs, dom, hn, ↓reduceIte]
        have hmul_le : β * (1 + α₀ n) ≤ β + α := by
          have hle := mul_le_mul_of_nonneg_left hmem.2 hβ_pos.le
          rw [mul_div_cancel₀ _ hβ_pos.ne'] at hle
          linarith
        have hpow : β ^ (n - 1) * (1 + α₀ n) ^ (n - 1) ≤ (β + α) ^ (n - 1) := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (mul_nonneg hβ_pos.le (by linarith [hmem.1])) hmul_le (n - 1)
        calc (n : ℝ) * δ * β ^ (n - 1) * (1 + α₀ n) ^ (n - 1) * ζ ^ n
            = (n : ℝ) * δ * (β ^ (n - 1) * (1 + α₀ n) ^ (n - 1)) * ζ ^ n := by ring
          _ ≤ (n : ℝ) * δ * (β + α) ^ (n - 1) * ζ ^ n := by gcongr
      · simp [rhs, dom, hn]
  have hpt : ∀ n, ∑ r ∈ Finset.range k, g r n ≤ rhs n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp [g, rhs]
    · have hfilter : ∑ r ∈ Finset.range k, g r n =
          δ * ζ ^ n * ∑ r ∈ Finset.range (min k n),
            (n.choose (r + 1) : ℝ) * α ^ r * β ^ (n - 1 - r) := by
        have hrew : ∀ r ∈ Finset.range k,
            g r n = if r < n then
              δ * ζ ^ n * ((n.choose (r + 1) : ℝ) * α ^ r * β ^ (n - 1 - r)) else 0 := by
          intro r _
          by_cases hrn : r + 1 ≤ n
          · have hr_lt : r < n := hrn
            simp only [g, hrn, hr_lt, ↓reduceIte, show n - r - 1 = n - 1 - r by omega]; ring
          · have hnot : ¬ r < n := by omega
            simp [g, hnot]
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter, Finset.mul_sum]
        congr 1; ext r; simp [Finset.mem_filter, Finset.mem_range, lt_min_iff]
      have hn1 : 1 ≤ n := hn_pos
      rw [hfilter]; simp only [rhs, hn1, ↓reduceIte]
      exact (mul_le_mul_of_nonneg_left (hα₀_le n) (by positivity)).trans_eq (by ring)
  refine ⟨α₀, hα₀_mem, ?_⟩
  have hsum_le :
      δ * ζ / (1 - ζ) * ∑ r ∈ Finset.range k, (α * ζ) ^ r / (1 - β * ζ) ^ (r + 1) ≤
        ∑ r ∈ Finset.range k, ∑' n, g r n := by
    have hsum_nn : 0 ≤ ∑ r ∈ Finset.range k, (α * ζ) ^ r / (1 - β * ζ) ^ (r + 1) :=
      Finset.sum_nonneg fun _ _ ↦ div_nonneg (by positivity) (by positivity)
    calc δ * ζ / (1 - ζ) * ∑ r ∈ Finset.range k, (α * ζ) ^ r / (1 - β * ζ) ^ (r + 1)
        = (δ * ζ) * (1 - ζ)⁻¹ * ∑ r ∈ Finset.range k, (α * ζ) ^ r / (1 - β * ζ) ^ (r + 1) := by
          rw [div_eq_mul_inv]
      _ ≤ (δ * ζ) * (1 - β * ζ)⁻¹ *
            ∑ r ∈ Finset.range k, (α * ζ) ^ r / (1 - β * ζ) ^ (r + 1) := by gcongr
      _ = ∑ r ∈ Finset.range k, (δ * α ^ r * ζ ^ (r + 1) * (1 - β * ζ)⁻¹ ^ (r + 2)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [div_eq_mul_inv, mul_pow, ← inv_pow, pow_succ' ζ r,
            show (1 - β * ζ)⁻¹ ^ (r + 2) = (1 - β * ζ)⁻¹ * (1 - β * ζ)⁻¹ ^ (r + 1) by
              rw [← pow_succ']]; ring
      _ = ∑ r ∈ Finset.range k, ∑' n, g r n :=
          Finset.sum_congr rfl fun r _ ↦ (hg_hasSum r).tsum_eq.symm
  have hswap : ∑ r ∈ Finset.range k, ∑' n, g r n = ∑' n, ∑ r ∈ Finset.range k, g r n :=
    (Summable.tsum_finsetSum (fun r _ ↦ hg_summable r)).symm
  have hfin_sum : Summable (fun n ↦ ∑ r ∈ Finset.range k, g r n) :=
    summable_sum fun r _ ↦ hg_summable r
  exact hsum_le.trans (hswap ▸ hfin_sum.tsum_le_tsum hpt hrhs_summable)

private lemma delta_recurrence_step {α β δ : ℝ} (hα : 0 ≤ α) (hβ : 1 ≤ β) (hδ : 0 ≤ δ) (m : ℕ) :
    α * ((m : ℝ) * δ * β ^ (m - 1) * (1 + α) ^ (m - 1)) +
      β * ((m : ℝ) * δ * β ^ (m - 1) * (1 + α) ^ (m - 1)) + δ ≤
      ((m + 1 : ℕ) : ℝ) * δ * β ^ m * (1 + α) ^ m := by
  have h1pα : 1 ≤ 1 + α := le_add_of_nonneg_right hα
  rcases m with _ | m
  · simp
  · have hαpβ : α + β ≤ β * (1 + α) := by nlinarith
    have h1_le : 1 ≤ β ^ (m + 1) * (1 + α) ^ (m + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hβ) (one_le_pow₀ h1pα)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    calc α * ((m + 1 : ℝ) * δ * β ^ m * (1 + α) ^ m) +
          β * ((m + 1 : ℝ) * δ * β ^ m * (1 + α) ^ m) + δ
        = (α + β) * ((m + 1 : ℝ) * δ * β ^ m * (1 + α) ^ m) + δ * 1 := by ring
      _ ≤ (β * (1 + α)) * ((m + 1 : ℝ) * δ * β ^ m * (1 + α) ^ m) +
            δ * (β ^ (m + 1) * (1 + α) ^ (m + 1)) := by gcongr
      _ = (m + 1 + 1 : ℝ) * δ * β ^ (m + 1) * (1 + α) ^ (m + 1) := by
          rw [pow_succ' β m, pow_succ' (1 + α) m]; ring

/-- Explicit binomial-plus-defect upper bound on `pararealRecurrence α β γ δ n k` with `α₀ = α`
for all `0 ≤ α`, `1 ≤ β`, `0 ≤ γ`, `0 ≤ δ`, and `n k : ℕ`. -/
theorem pararealRecurrence_le_self {α β γ δ : ℝ} (hα : 0 ≤ α) (hβ : 1 ≤ β) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (n k : ℕ) :
    pararealRecurrence α β γ δ n k ≤
      (n.choose (k + 1) : ℝ) * γ * α ^ k * β ^ (n - k - 1) +
        (n : ℝ) * δ * β ^ (n - 1) * (1 + α) ^ (n - 1) := by
  induction n generalizing k with
  | zero => simp
  | succ m ih =>
    have hβ_pos : 0 ≤ β := by linarith
    have h1pα : 1 ≤ 1 + α := le_add_of_nonneg_right hα
    cases k with
    | zero =>
      rw [pararealRecurrence_succ_zero]
      rcases m with _ | m
      · simp only [pararealRecurrence_zero_left, mul_zero, add_zero, zero_add, Nat.choose_self,
          Nat.cast_one, one_mul, pow_zero, mul_one, tsub_zero, tsub_self]
        exact le_add_of_nonneg_right (by positivity)
      · have hβ_pow : 1 ≤ β ^ (m + 1) := one_le_pow₀ hβ
        have hγ_part : γ + β * (((m + 1).choose 1 : ℝ) * γ * α ^ 0 * β ^ (m + 1 - 0 - 1)) ≤
            ((m + 2).choose 1 : ℝ) * γ * α ^ 0 * β ^ (m + 2 - 0 - 1) := by
          simp only [Nat.choose_one_right, pow_zero, mul_one, Nat.add_sub_cancel, Nat.sub_zero,
            Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
          calc γ + β * ((m + 1 : ℝ) * γ * β ^ m)
              = γ * 1 + (m + 1 : ℝ) * γ * (β * β ^ m) := by ring
            _ ≤ γ * β ^ (m + 1) + (m + 1 : ℝ) * γ * β ^ (m + 1) := by
                rw [← pow_succ']; gcongr
            _ = (m + 2 : ℝ) * γ * β ^ (m + 1) := by ring
        have hδ_part : β * (((m + 1 : ℕ) : ℝ) * δ * β ^ (m + 1 - 1) * (1 + α) ^ (m + 1 - 1)) ≤
            ((m + 2 : ℕ) : ℝ) * δ * β ^ (m + 1) * (1 + α) ^ (m + 1) := by
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
          calc β * ((m + 1 : ℝ) * δ * β ^ m * (1 + α) ^ m)
              = (m + 1 : ℝ) * δ * (β * β ^ m) * (1 + α) ^ m := by ring
            _ ≤ (m + 2 : ℝ) * δ * β ^ (m + 1) * ((1 + α) ^ m * (1 + α)) := by
                rw [← pow_succ']
                refine mul_le_mul ?_ (le_mul_of_one_le_right (by positivity) h1pα) (by positivity)
                  (by positivity)
                gcongr; linarith
            _ = (m + 2 : ℝ) * δ * β ^ (m + 1) * (1 + α) ^ (m + 1) := by rw [← pow_succ]
        calc γ + β * pararealRecurrence α β γ δ (m + 1) 0
            ≤ γ + β * (((m + 1).choose 1 : ℝ) * γ * α ^ 0 * β ^ (m + 1 - 0 - 1) +
                ((m + 1 : ℕ) : ℝ) * δ * β ^ (m + 1 - 1) * (1 + α) ^ (m + 1 - 1)) := by
              gcongr; exact ih 0
          _ = (γ + β * (((m + 1).choose 1 : ℝ) * γ * α ^ 0 * β ^ (m + 1 - 0 - 1))) +
                β * (((m + 1 : ℕ) : ℝ) * δ * β ^ (m + 1 - 1) * (1 + α) ^ (m + 1 - 1)) := by ring
          _ ≤ ((m + 2).choose 1 : ℝ) * γ * α ^ 0 * β ^ (m + 2 - 0 - 1) +
                ((m + 2 : ℕ) : ℝ) * δ * β ^ (m + 1) * (1 + α) ^ (m + 1) :=
              add_le_add hγ_part hδ_part
    | succ j =>
      rw [pararealRecurrence_succ_succ]
      have hγ_part :
          α * ((m.choose (j + 1) : ℝ) * γ * α ^ j * β ^ (m - j - 1)) +
            β * ((m.choose (j + 2) : ℝ) * γ * α ^ (j + 1) * β ^ (m - (j + 1) - 1)) ≤
            ((m + 1).choose (j + 2) : ℝ) * γ * α ^ (j + 1) * β ^ (m + 1 - (j + 1) - 1) := by
        rcases lt_trichotomy m (j + 1) with hm_lt | rfl | hm_gt
        · rw [Nat.choose_eq_zero_of_lt hm_lt, Nat.choose_eq_zero_of_lt (by omega)]
          simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]; positivity
        · rw [Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_self]
          simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, mul_zero, add_zero,
            show j + 1 - j - 1 = 0 by omega, show j + 1 + 1 - (j + 1) - 1 = 0 by omega,
            pow_zero, mul_one]
          rw [pow_succ']; linarith
        · have hpow_β : β * β ^ (m - (j + 1) - 1) = β ^ (m - j - 1) := by
            rw [← pow_succ', show m - (j + 1) - 1 + 1 = m - j - 1 by omega]
          rw [show m + 1 - (j + 1) - 1 = m - j - 1 by omega]
          refine le_of_eq ?_
          calc α * ((m.choose (j + 1) : ℝ) * γ * α ^ j * β ^ (m - j - 1)) +
                β * ((m.choose (j + 2) : ℝ) * γ * α ^ (j + 1) * β ^ (m - (j + 1) - 1))
              = (m.choose (j + 1) : ℝ) * γ * (α * α ^ j) * β ^ (m - j - 1) +
                  (m.choose (j + 2) : ℝ) * γ * α ^ (j + 1) *
                    (β * β ^ (m - (j + 1) - 1)) := by ring
            _ = ((m.choose (j + 1) + m.choose (j + 2) : ℕ) : ℝ) * γ * α ^ (j + 1) *
                  β ^ (m - j - 1) := by rw [← pow_succ', hpow_β, Nat.cast_add]; ring
            _ = ((m + 1).choose (j + 2) : ℝ) * γ * α ^ (j + 1) * β ^ (m - j - 1) := by
                rw [Nat.choose_succ_succ m (j + 1)]
      have hδ_part := delta_recurrence_step hα hβ hδ m
      calc α * pararealRecurrence α β γ δ m j + β * pararealRecurrence α β γ δ m (j + 1) + δ
          ≤ α * ((m.choose (j + 1) : ℝ) * γ * α ^ j * β ^ (m - j - 1) +
                (m : ℝ) * δ * β ^ (m - 1) * (1 + α) ^ (m - 1)) +
              β * ((m.choose (j + 2) : ℝ) * γ * α ^ (j + 1) * β ^ (m - (j + 1) - 1) +
                (m : ℝ) * δ * β ^ (m - 1) * (1 + α) ^ (m - 1)) + δ := by
            gcongr
            · exact ih j
            · exact ih (j + 1)
        _ = (α * ((m.choose (j + 1) : ℝ) * γ * α ^ j * β ^ (m - j - 1)) +
                β * ((m.choose (j + 2) : ℝ) * γ * α ^ (j + 1) * β ^ (m - (j + 1) - 1))) +
              (α * ((m : ℝ) * δ * β ^ (m - 1) * (1 + α) ^ (m - 1)) +
                β * ((m : ℝ) * δ * β ^ (m - 1) * (1 + α) ^ (m - 1)) + δ) := by ring
        _ ≤ ((m + 1).choose (j + 2) : ℝ) * γ * α ^ (j + 1) * β ^ (m + 1 - (j + 1) - 1) +
              ((m + 1 : ℕ) : ℝ) * δ * β ^ (m + 1 - 1) * (1 + α) ^ (m + 1 - 1) := by
            simpa only [Nat.add_sub_cancel] using add_le_add hγ_part hδ_part

/-- Explicit binomial-plus-defect upper bound on `pararealRecurrence α β γ δ n k` with
existential `α₀ ∈ Set.Icc 0 α` for all `0 ≤ α`, `1 ≤ β`, `0 ≤ γ`, `0 ≤ δ`, and `n k : ℕ`. -/
theorem pararealRecurrence_le {α β γ δ : ℝ} (hα : 0 ≤ α) (hβ : 1 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (n k : ℕ) :
    ∃ α₀ ∈ Set.Icc 0 α,
      pararealRecurrence α β γ δ n k ≤
        (n.choose (k + 1) : ℝ) * γ * α ^ k * β ^ (n - k - 1) +
          (n : ℝ) * δ * β ^ (n - 1) * (1 + α₀) ^ (n - 1) :=
  ⟨α, ⟨hα, le_rfl⟩, pararealRecurrence_le_self hα hβ hγ hδ n k⟩

/-- Binomial-plus-defect recurrence comparison when a direct bound `e n 0 ≤ γ₀ * β ^ n` on the
`k = 0` initial rollout is available (producing `(n.choose k) * γ₀ * α ^ k * β ^ (n - k)`). -/
theorem le_parareal_binomial_of_zero_bound {α β γ₀ δ : ℝ} (hα : 0 ≤ α) (hβ : 1 ≤ β)
    (hγ₀ : 0 ≤ γ₀) (hδ : 0 ≤ δ) {e : ℕ → ℕ → ℝ} {N : ℕ}
    (h0 : ∀ k, e 0 k ≤ 0) (hk0 : ∀ m ≤ N, e m 0 ≤ γ₀ * β ^ m)
    (hstep : ∀ m < N, ∀ k, e (m + 1) (k + 1) ≤ α * e m k + β * e m (k + 1) + δ)
    {n : ℕ} (hn : n ≤ N) (k : ℕ) :
    e n k ≤
      (n.choose k : ℝ) * γ₀ * α ^ k * β ^ (n - k) +
        (n : ℝ) * δ * β ^ (n - 1) * (1 + α) ^ (n - 1) := by
  have hβ_pos : 0 ≤ β := by linarith
  induction n generalizing k with
  | zero =>
    refine (h0 k).trans ?_
    have : 0 ≤ ((0 : ℕ).choose k : ℝ) * γ₀ * α ^ k * β ^ (0 - k) := by positivity
    simpa using this
  | succ m ih =>
    have hm_le : m ≤ N := (Nat.le_succ m).trans hn
    have hm_lt : m < N := Nat.lt_of_succ_le hn
    cases k with
    | zero =>
      refine (hk0 (m + 1) hn).trans ?_
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one, Nat.sub_zero]
      exact le_add_of_nonneg_right (by positivity)
    | succ j =>
      have hγ_part :
          α * ((m.choose j : ℝ) * γ₀ * α ^ j * β ^ (m - j)) +
            β * ((m.choose (j + 1) : ℝ) * γ₀ * α ^ (j + 1) * β ^ (m - (j + 1))) ≤
            ((m + 1).choose (j + 1) : ℝ) * γ₀ * α ^ (j + 1) * β ^ (m + 1 - (j + 1)) := by
        rcases lt_trichotomy m j with hm_lt_j | rfl | hm_gt_j
        · rw [Nat.choose_eq_zero_of_lt hm_lt_j, Nat.choose_eq_zero_of_lt (by omega)]
          simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]; positivity
        · rw [Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_self]
          simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, mul_zero, add_zero,
            tsub_self, pow_zero, mul_one]
          rw [pow_succ']; linarith
        · have hpow_β : β * β ^ (m - (j + 1)) = β ^ (m - j) := by
            rw [← pow_succ', show m - (j + 1) + 1 = m - j by omega]
          rw [show m + 1 - (j + 1) = m - j by omega]
          refine le_of_eq ?_
          calc α * ((m.choose j : ℝ) * γ₀ * α ^ j * β ^ (m - j)) +
                β * ((m.choose (j + 1) : ℝ) * γ₀ * α ^ (j + 1) * β ^ (m - (j + 1)))
              = (m.choose j : ℝ) * γ₀ * (α * α ^ j) * β ^ (m - j) +
                  (m.choose (j + 1) : ℝ) * γ₀ * α ^ (j + 1) * (β * β ^ (m - (j + 1))) := by ring
            _ = ((m.choose j + m.choose (j + 1) : ℕ) : ℝ) * γ₀ * α ^ (j + 1) * β ^ (m - j) := by
                rw [← pow_succ', hpow_β, Nat.cast_add]; ring
            _ = ((m + 1).choose (j + 1) : ℝ) * γ₀ * α ^ (j + 1) * β ^ (m - j) := by
                rw [Nat.choose_succ_succ m j]
      have hδ_part := delta_recurrence_step hα hβ hδ m
      calc e (m + 1) (j + 1)
          ≤ α * e m j + β * e m (j + 1) + δ := hstep m hm_lt j
        _ ≤ α * ((m.choose j : ℝ) * γ₀ * α ^ j * β ^ (m - j) +
                (m : ℝ) * δ * β ^ (m - 1) * (1 + α) ^ (m - 1)) +
              β * ((m.choose (j + 1) : ℝ) * γ₀ * α ^ (j + 1) * β ^ (m - (j + 1)) +
                (m : ℝ) * δ * β ^ (m - 1) * (1 + α) ^ (m - 1)) + δ := by
            gcongr
            · exact ih hm_le j
            · exact ih hm_le (j + 1)
        _ = (α * ((m.choose j : ℝ) * γ₀ * α ^ j * β ^ (m - j)) +
                β * ((m.choose (j + 1) : ℝ) * γ₀ * α ^ (j + 1) * β ^ (m - (j + 1)))) +
              (α * ((m : ℝ) * δ * β ^ (m - 1) * (1 + α) ^ (m - 1)) +
                β * ((m : ℝ) * δ * β ^ (m - 1) * (1 + α) ^ (m - 1)) + δ) := by ring
        _ ≤ ((m + 1).choose (j + 1) : ℝ) * γ₀ * α ^ (j + 1) * β ^ (m + 1 - (j + 1)) +
              ((m + 1 : ℕ) : ℝ) * δ * β ^ (m + 1 - 1) * (1 + α) ^ (m + 1 - 1) := by
            simpa only [Nat.add_sub_cancel] using add_le_add hγ_part hδ_part

end GeneratingFunctions

end NumericalAnalysis.Parareal
