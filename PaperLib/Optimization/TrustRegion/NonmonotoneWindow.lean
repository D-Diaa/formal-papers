module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.PSeries

/-!
# Nonmonotone Convex-Window Descent and Slowly Decreasing Filter Envelopes

Discrete recurrence and convergence theory for nonmonotone trust-region and Levenberg--Marquardt
methods with convex-window reference values and Ulbrich--Ulbrich slowly decreasing filter
envelopes:

1. **Convex-window schedules, references, and maxima**: effective window offset bound
   `Optimization.windowOffsetBound`, $\mu$-admissible convex-window weight schedules
   `Optimization.IsConvexWindowSchedule`, canonical uniform schedule
   `Optimization.uniformWindowSchedule`, weighted window average `Optimization.convexWindowAvg`,
   nonmonotone reference `Optimization.convexWindowRef`, and history-window maximum
   `Optimization.convexWindowMax`, with range/interval bridges matching $\nu_j = \min(j + 1, \nu)$.
2. **Impulse-response superposition bound and windowed summability**: exact discrete impulse
   superposition yielding partial-sum bounds with $\mu^{\min(j - r, \nu - 1)}$,
   $\mu^{\min(j - r, \nu)}$, $\mu^{\nu - 1}$, and $\mu^\nu$ weights, uniform partial-sum bounds,
   summability $\sum_r d_r < \infty$, and $d_r \to 0$.
3. **Slowly decreasing filter envelopes and canonical power-law witness**: $(\alpha_0, \eta)$-slowly
   decreasing envelopes `Optimization.IsSlowlyDecreasingEnvelope`, abstract filter-envelope
   dynamics `Optimization.IsFilterEnvelopeRecurrence`, the canonical witness
   `Optimization.powerEnvelope` ($a_0 (k + 1)^{-1/2}$) for $\eta \in (4/3, 2]$, strict
   antitonicity, $p$-power divergence for $p \le \eta$, and divergence along slow counters
   $k_{j + 1} \le k_j + 1$.
4. **Filter-counter permanent trapping and vanishing**: permanent window-and-tail bound
   $u_{j'} \le a_{k_j}^2 / \mu$ after an increment $k_{j + 1} = k_j + 1$, positive-counter bound
   $u_j \le a_{k_j}^2 / (\mu \alpha_0^2)$, and $k_j \to \infty$, $u_j \to 0$ under infinitely many
   relaxed filter activations.
5. **Separation and active witnesses**: separation and active witnesses for
   `Optimization.IsConvexWindowSchedule`, `Optimization.IsSlowlyDecreasingEnvelope`, and
   `Optimization.IsFilterEnvelopeRecurrence`.

## Main declarations

- **Convex-window primitives**: `Optimization.windowOffsetBound`,
  `Optimization.windowOffsetBound_def`, `Optimization.windowOffsetBound_add_one`,
  `Optimization.windowOffsetBound_zero_add_one`, `Optimization.Iic_windowOffsetBound_eq_range`,
  `Optimization.Iic_windowOffsetBound_zero_eq_range`,
  `Optimization.image_sub_Iic_windowOffsetBound`, `Optimization.IsConvexWindowSchedule`,
  `Optimization.isConvexWindowSchedule_def`, `Optimization.isConvexWindowSchedule_iff`,
  `Optimization.uniformWindowSchedule`, `Optimization.uniformWindowSchedule_def`,
  `Optimization.uniformWindowSchedule_apply`,
  `Optimization.isConvexWindowSchedule_uniformWindowSchedule`, `Optimization.convexWindowAvg`,
  `Optimization.convexWindowAvg_def`, `Optimization.convexWindowRef`,
  `Optimization.convexWindowRef_def`, `Optimization.convexWindowMax`,
  `Optimization.convexWindowMax_def`, `Optimization.le_convexWindowMax`,
  `Optimization.convexWindowMax_le_iff`, `Optimization.convexWindowMax_le_iff_Icc`.
- **Impulse-response superposition & summability**:
  `Optimization.le_convexWindowMax_sub_sum_pow_min_pred_of_nonmonotone_decrease`,
  `Optimization.le_convexWindowMax_sub_sum_pow_min_of_nonmonotone_decrease`,
  `Optimization.le_convexWindowMax_sub_pow_pred_mul_sum_of_nonmonotone_decrease`,
  `Optimization.le_convexWindowMax_sub_pow_mul_sum_of_nonmonotone_decrease`,
  `Optimization.le_bound_sub_sum_pow_min_pred_of_nonmonotone_decrease`,
  `Optimization.le_bound_sub_pow_mul_sum_of_nonmonotone_decrease`,
  `Optimization.sum_le_div_pow_pred_of_nonmonotone_decrease`,
  `Optimization.sum_le_div_pow_of_nonmonotone_decrease`,
  `Optimization.summable_of_nonmonotone_decrease`,
  `Optimization.tendsto_zero_of_nonmonotone_decrease`.
- **Slowly decreasing envelopes & power-law witness**:
  `Optimization.IsSlowlyDecreasingEnvelope`, `Optimization.isSlowlyDecreasingEnvelope_def`,
  `Optimization.isSlowlyDecreasingEnvelope_iff`,
  `Optimization.IsSlowlyDecreasingEnvelope.strictAnti`,
  `Optimization.IsSlowlyDecreasingEnvelope.not_summable_rpow_of_le`,
  `Optimization.IsSlowlyDecreasingEnvelope.not_summable`,
  `Optimization.IsSlowlyDecreasingEnvelope.not_summable_comp_of_succ_le`,
  `Optimization.IsFilterEnvelopeRecurrence`,
  `Optimization.isFilterEnvelopeRecurrence_def`,
  `Optimization.isFilterEnvelopeRecurrence_iff`, `Optimization.powerEnvelope`,
  `Optimization.powerEnvelope_def`, `Optimization.powerEnvelope_apply`,
  `Optimization.powerEnvelope_eq_div_sqrt`, `Optimization.isSlowlyDecreasingEnvelope_powerEnvelope`,
  `Optimization.isSlowlyDecreasingEnvelope_powerEnvelope_rpow`,
  `Optimization.isSlowlyDecreasingEnvelope_powerEnvelope_two`.
- **Filter-counter trapping & vanishing**:
  `Optimization.le_div_of_counter_succ_eq`, `Optimization.sqrt_le_div_of_counter_succ_eq`,
  `Optimization.le_div_mul_sq_of_one_le_counter`,
  `Optimization.sqrt_le_div_mul_of_one_le_counter`, `Optimization.counter_succ_eq_of_max_ne`,
  `Optimization.tendsto_counter_atTop_of_infinite_relaxed`,
  `Optimization.tendsto_zero_of_infinite_relaxed`,
  `Optimization.tendsto_sqrt_zero_of_infinite_relaxed`.
- **Witnesses**: `Optimization.exists_isConvexWindowSchedule_separation`,
  `Optimization.exists_isSlowlyDecreasingEnvelope_separation`,
  `Optimization.exists_isFilterEnvelopeRecurrence_active_witness`,
  `Optimization.exists_isFilterEnvelopeRecurrence_separation`.
-/

@[expose] public section

namespace Optimization

open Filter Set
open scoped Topology

/-! ### Convex-window offset bounds, admissible weight schedules, references, and maxima -/

/-- Effective window offset bound `min (j - j₀) (ν - 1)` from initial iteration `j₀` with window
cap `ν`. -/
def windowOffsetBound (j₀ ν j : ℕ) : ℕ := min (j - j₀) (ν - 1)

theorem windowOffsetBound_def (j₀ ν j : ℕ) :
    windowOffsetBound j₀ ν j = min (j - j₀) (ν - 1) := rfl

@[simp, grind =] theorem windowOffsetBound_self (j₀ ν : ℕ) : windowOffsetBound j₀ ν j₀ = 0 := by
  simp [windowOffsetBound_def]

@[simp, grind =] theorem windowOffsetBound_zero_cap (j₀ j : ℕ) : windowOffsetBound j₀ 0 j = 0 := by
  simp [windowOffsetBound_def]

@[simp, grind =] theorem windowOffsetBound_one_cap (j₀ j : ℕ) : windowOffsetBound j₀ 1 j = 0 := by
  simp [windowOffsetBound_def]

theorem windowOffsetBound_eq_zero_of_le {j₀ ν j : ℕ} (hj : j ≤ j₀) :
    windowOffsetBound j₀ ν j = 0 := by
  rw [windowOffsetBound_def, Nat.sub_eq_zero_of_le hj, zero_min]

theorem windowOffsetBound_zero_init (ν j : ℕ) : windowOffsetBound 0 ν j = min j (ν - 1) := by
  simp [windowOffsetBound_def]

theorem windowOffsetBound_le_sub (j₀ ν j : ℕ) : windowOffsetBound j₀ ν j ≤ j - j₀ := min_le_left _ _

theorem windowOffsetBound_le_pred (j₀ ν j : ℕ) : windowOffsetBound j₀ ν j ≤ ν - 1 :=
  min_le_right _ _

theorem windowOffsetBound_le_self (j₀ ν j : ℕ) : windowOffsetBound j₀ ν j ≤ j :=
  (windowOffsetBound_le_sub j₀ ν j).trans (Nat.sub_le j j₀)

theorem windowOffsetBound_lt_cap {j₀ ν j : ℕ} (hν : 1 ≤ ν) : windowOffsetBound j₀ ν j < ν := by
  rw [windowOffsetBound_def]; omega

/-- Bridge from the inclusive maximum offset `windowOffsetBound j₀ ν j` to the active window
cardinality `min (j - j₀ + 1) ν` when `1 ≤ ν`. -/
theorem windowOffsetBound_add_one {j₀ ν j : ℕ} (hν : 1 ≤ ν) :
    windowOffsetBound j₀ ν j + 1 = min (j - j₀ + 1) ν := by
  rw [windowOffsetBound_def]; omega

/-- Bridge at `j₀ = 0`: `windowOffsetBound 0 ν j + 1 = min (j + 1) ν` for `1 ≤ ν`, matching the
effective window length `ν_j = min(j + 1, ν)`. -/
theorem windowOffsetBound_zero_add_one {ν j : ℕ} (hν : 1 ≤ ν) :
    windowOffsetBound 0 ν j + 1 = min (j + 1) ν := by
  simpa using windowOffsetBound_add_one (j₀ := 0) (j := j) hν

/-- Equivalence between `Finset.Iic (windowOffsetBound j₀ ν j)` and
`Finset.range (min (j - j₀ + 1) ν)` when `1 ≤ ν`. -/
theorem Iic_windowOffsetBound_eq_range {j₀ ν j : ℕ} (hν : 1 ≤ ν) :
    Finset.Iic (windowOffsetBound j₀ ν j) = Finset.range (min (j - j₀ + 1) ν) := by
  ext k
  simp only [Finset.mem_Iic, Finset.mem_range, ← windowOffsetBound_add_one hν]
  omega

/-- Equivalence between `Finset.Iic (windowOffsetBound 0 ν j)` and `Finset.range (min (j + 1) ν)`
when `1 ≤ ν`. -/
theorem Iic_windowOffsetBound_zero_eq_range {ν j : ℕ} (hν : 1 ≤ ν) :
    Finset.Iic (windowOffsetBound 0 ν j) = Finset.range (min (j + 1) ν) := by
  simpa using Iic_windowOffsetBound_eq_range (j₀ := 0) (j := j) hν

/-- Equivalence between `Finset.Icc 0 (windowOffsetBound 0 ν j)` and
`Finset.range (min (j + 1) ν)` when `1 ≤ ν`. -/
theorem Icc_zero_windowOffsetBound_eq_range {ν j : ℕ} (hν : 1 ≤ ν) :
    Finset.Icc 0 (windowOffsetBound 0 ν j) = Finset.range (min (j + 1) ν) := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_range, ← windowOffsetBound_zero_add_one hν]
  omega

/-- Unconditional identity `j - windowOffsetBound j₀ ν j = min j (max j₀ (j + 1 - ν))` in `ℕ`. -/
theorem sub_windowOffsetBound_eq (j₀ ν j : ℕ) :
    j - windowOffsetBound j₀ ν j = min j (max j₀ (j + 1 - ν)) := by
  rw [windowOffsetBound_def]; omega

/-- For `j₀ ≤ j` and `1 ≤ ν`, the earliest index in the active window is `max j₀ (j + 1 - ν)`. -/
theorem sub_windowOffsetBound_eq_max {j₀ ν j : ℕ} (hj : j₀ ≤ j) (hν : 1 ≤ ν) :
    j - windowOffsetBound j₀ ν j = max j₀ (j + 1 - ν) := by
  rw [windowOffsetBound_def]; omega

/-- For `j₀ ≤ j` and `1 ≤ ν`, the history indices `j - k` for `0 ≤ k ≤ windowOffsetBound j₀ ν j`
range precisely over `Finset.Icc (max j₀ (j + 1 - ν)) j`. -/
theorem image_sub_Iic_windowOffsetBound {j₀ ν j : ℕ} (hj : j₀ ≤ j) (hν : 1 ≤ ν) :
    (Finset.Iic (windowOffsetBound j₀ ν j)).image (fun k ↦ j - k) =
      Finset.Icc (max j₀ (j + 1 - ν)) j := by
  ext l
  simp only [Finset.mem_image, Finset.mem_Iic, Finset.mem_Icc, windowOffsetBound_def]
  exact ⟨fun ⟨k, hk, hkl⟩ ↦ by omega, fun hl ↦ ⟨j - l, by omega, by omega⟩⟩

/-- A weight schedule `w : ℕ → ℕ → ℝ` is a `μ`-admissible convex-window weight schedule starting
at `j₀` with cap `ν` if `1 ≤ ν`, `0 < μ ≤ 1`, and at every iteration `j ≥ j₀` all active weights
`w j k` (`k ≤ windowOffsetBound j₀ ν j`) are bounded below by `μ` and sum to `1`. -/
def IsConvexWindowSchedule (j₀ ν : ℕ) (μ : ℝ) (w : ℕ → ℕ → ℝ) : Prop :=
  1 ≤ ν ∧ 0 < μ ∧ μ ≤ 1 ∧ ∀ j ≥ j₀,
    (∀ k ≤ windowOffsetBound j₀ ν j, μ ≤ w j k) ∧
      ∑ k ∈ Finset.Iic (windowOffsetBound j₀ ν j), w j k = 1

theorem isConvexWindowSchedule_def (j₀ ν : ℕ) (μ : ℝ) (w : ℕ → ℕ → ℝ) :
    IsConvexWindowSchedule j₀ ν μ w ↔
      1 ≤ ν ∧ 0 < μ ∧ μ ≤ 1 ∧ ∀ j ≥ j₀,
        (∀ k ≤ windowOffsetBound j₀ ν j, μ ≤ w j k) ∧
          ∑ k ∈ Finset.Iic (windowOffsetBound j₀ ν j), w j k = 1 := Iff.rfl

theorem isConvexWindowSchedule_iff {j₀ ν : ℕ} {μ : ℝ} {w : ℕ → ℕ → ℝ} :
    IsConvexWindowSchedule j₀ ν μ w ↔
      1 ≤ ν ∧ 0 < μ ∧ μ ≤ 1 ∧ ∀ j ≥ j₀,
        (∀ k ≤ windowOffsetBound j₀ ν j, μ ≤ w j k) ∧
          ∑ k ∈ Finset.Iic (windowOffsetBound j₀ ν j), w j k = 1 := Iff.rfl

namespace IsConvexWindowSchedule

variable {j₀ ν : ℕ} {μ : ℝ} {w : ℕ → ℕ → ℝ}

theorem one_le_cap (hw : IsConvexWindowSchedule j₀ ν μ w) : 1 ≤ ν := hw.1

theorem cap_pos (hw : IsConvexWindowSchedule j₀ ν μ w) : 0 < ν := hw.1

theorem mu_pos (hw : IsConvexWindowSchedule j₀ ν μ w) : 0 < μ := hw.2.1

theorem mu_nonneg (hw : IsConvexWindowSchedule j₀ ν μ w) : 0 ≤ μ := hw.2.1.le

theorem mu_le_one (hw : IsConvexWindowSchedule j₀ ν μ w) : μ ≤ 1 := hw.2.2.1

theorem le_weight (hw : IsConvexWindowSchedule j₀ ν μ w) {j k : ℕ} (hj : j₀ ≤ j)
    (hk : k ≤ windowOffsetBound j₀ ν j) : μ ≤ w j k := (hw.2.2.2 j hj).1 k hk

theorem weight_pos (hw : IsConvexWindowSchedule j₀ ν μ w) {j k : ℕ} (hj : j₀ ≤ j)
    (hk : k ≤ windowOffsetBound j₀ ν j) : 0 < w j k := hw.mu_pos.trans_le (hw.le_weight hj hk)

theorem weight_nonneg (hw : IsConvexWindowSchedule j₀ ν μ w) {j k : ℕ} (hj : j₀ ≤ j)
    (hk : k ≤ windowOffsetBound j₀ ν j) : 0 ≤ w j k := (hw.weight_pos hj hk).le

theorem sum_eq_one (hw : IsConvexWindowSchedule j₀ ν μ w) {j : ℕ} (hj : j₀ ≤ j) :
    ∑ k ∈ Finset.Iic (windowOffsetBound j₀ ν j), w j k = 1 := (hw.2.2.2 j hj).2

theorem sum_range_eq_one (hw : IsConvexWindowSchedule 0 ν μ w) (j : ℕ) :
    ∑ k ∈ Finset.range (min (j + 1) ν), w j k = 1 := by
  rw [← Iic_windowOffsetBound_zero_eq_range hw.one_le_cap]
  exact hw.sum_eq_one (Nat.zero_le j)

/-- Every active weight in a `μ`-admissible convex-window schedule is at most `1`. -/
theorem weight_le_one (hw : IsConvexWindowSchedule j₀ ν μ w) {j k : ℕ} (hj : j₀ ≤ j)
    (hk : k ≤ windowOffsetBound j₀ ν j) : w j k ≤ 1 := by
  rw [← hw.sum_eq_one hj]
  exact Finset.single_le_sum (fun r hr ↦ hw.weight_nonneg hj (Finset.mem_Iic.mp hr))
    (Finset.mem_Iic.mpr hk)

private lemma Iic_zero_nat : Finset.Iic (0 : ℕ) = {0} := by decide

/-- Whenever `windowOffsetBound j₀ ν j = 0` at `j ≥ j₀`, the sole active weight `w j 0` is `1`. -/
theorem weight_zero_eq_one_of_offset_zero (hw : IsConvexWindowSchedule j₀ ν μ w) {j : ℕ}
    (hj : j₀ ≤ j) (hm : windowOffsetBound j₀ ν j = 0) : w j 0 = 1 := by
  have hsum := hw.sum_eq_one hj
  simpa [hm, Iic_zero_nat] using hsum

/-- Uniform lower bound `μ` on all active weights forces `μ * (min (j + 1 - j₀) ν : ℝ) ≤ 1` for
every `j ≥ j₀`. -/
theorem mul_min_le_one (hw : IsConvexWindowSchedule j₀ ν μ w) {j : ℕ} (hj : j₀ ≤ j) :
    μ * (min (j + 1 - j₀) ν : ℝ) ≤ 1 := by
  have hcard : ((Finset.Iic (windowOffsetBound j₀ ν j)).card : ℝ) = (min (j + 1 - j₀) ν : ℝ) := by
    have h1 : (Finset.Iic (windowOffsetBound j₀ ν j)).card = min (j + 1 - j₀) ν := by
      rw [Nat.card_Iic, windowOffsetBound_add_one hw.one_le_cap]; congr 1; omega
    rw [h1, Nat.cast_min, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  calc
    μ * (min (j + 1 - j₀) ν : ℝ)
      = ∑ _k ∈ Finset.Iic (windowOffsetBound j₀ ν j), μ := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]
    _ ≤ ∑ k ∈ Finset.Iic (windowOffsetBound j₀ ν j), w j k :=
          Finset.sum_le_sum fun k hk ↦ hw.le_weight hj (Finset.mem_Iic.mp hk)
    _ = 1 := hw.sum_eq_one hj

/-- Every `μ`-admissible convex-window schedule with cap `ν` satisfies `μ * ν ≤ 1`. -/
theorem mul_cap_le_one (hw : IsConvexWindowSchedule j₀ ν μ w) : μ * (ν : ℝ) ≤ 1 := by
  have hν : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hw.one_le_cap
  have hj : j₀ ≤ j₀ + ν - 1 := by have := hw.one_le_cap; omega
  have h := hw.mul_min_le_one hj
  have hcast : ((j₀ + ν - 1 : ℕ) : ℝ) + 1 - (j₀ : ℝ) = (ν : ℝ) := by
    have h1 : 1 ≤ j₀ + ν := by have := hw.one_le_cap; omega
    rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_one]; ring
  rwa [hcast, min_self] at h

/-- Monotonicity of `IsConvexWindowSchedule` with respect to smaller positive lower bounds `μ'`. -/
theorem mono_mu (hw : IsConvexWindowSchedule j₀ ν μ w) {μ' : ℝ} (hμ'0 : 0 < μ') (hμ' : μ' ≤ μ) :
    IsConvexWindowSchedule j₀ ν μ' w :=
  ⟨hw.one_le_cap, hμ'0, hμ'.trans hw.mu_le_one, fun _ hj ↦
    ⟨fun _ hk ↦ hμ'.trans (hw.le_weight hj hk), hw.sum_eq_one hj⟩⟩

end IsConvexWindowSchedule

/-- Canonical uniform convex-window weight schedule assigning equal weight
`1 / (windowOffsetBound j₀ ν j + 1)` to every offset in the active window at iteration `j`. -/
noncomputable def uniformWindowSchedule (j₀ ν : ℕ) : ℕ → ℕ → ℝ :=
  fun j _ ↦ 1 / ((windowOffsetBound j₀ ν j : ℝ) + 1)

theorem uniformWindowSchedule_def (j₀ ν : ℕ) :
    uniformWindowSchedule j₀ ν = fun j _ ↦ 1 / ((windowOffsetBound j₀ ν j : ℝ) + 1) := rfl

@[simp, grind =] theorem uniformWindowSchedule_apply (j₀ ν j k : ℕ) :
    uniformWindowSchedule j₀ ν j k = 1 / ((windowOffsetBound j₀ ν j : ℝ) + 1) := rfl

/-- The canonical uniform schedule `uniformWindowSchedule j₀ ν` is `(1 / ν)`-admissible for every
`1 ≤ ν`. -/
theorem isConvexWindowSchedule_uniformWindowSchedule (j₀ : ℕ) {ν : ℕ} (hν : 1 ≤ ν) :
    IsConvexWindowSchedule j₀ ν (1 / (ν : ℝ)) (uniformWindowSchedule j₀ ν) := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by positivity
  have hν_ge : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  refine ⟨hν, by positivity, div_le_one_of_le₀ hν_ge hν_pos.le, fun j _ ↦ ⟨fun k _ ↦ ?_, ?_⟩⟩
  · rw [uniformWindowSchedule_apply]
    have hm_le : (windowOffsetBound j₀ ν j : ℝ) + 1 ≤ (ν : ℝ) := by
      exact_mod_cast windowOffsetBound_lt_cap (j₀ := j₀) (j := j) hν
    exact one_div_le_one_div_of_le (by positivity) hm_le
  · simp only [uniformWindowSchedule_apply, Finset.sum_const, Nat.card_Iic, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    exact mul_one_div_cancel (by positivity)

/-- Weighted convex-window average `∑ k ≤ windowOffsetBound j₀ ν j, w j k * u (j - k)` of recent
values of `u` at iteration `j`. -/
noncomputable def convexWindowAvg (j₀ ν : ℕ) (w : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Iic (windowOffsetBound j₀ ν j), w j k * u (j - k)

theorem convexWindowAvg_def (j₀ ν : ℕ) (w : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (j : ℕ) :
    convexWindowAvg j₀ ν w u j =
      ∑ k ∈ Finset.Iic (windowOffsetBound j₀ ν j), w j k * u (j - k) := rfl

@[simp, grind =] theorem convexWindowAvg_self (j₀ ν : ℕ) (w : ℕ → ℕ → ℝ) (u : ℕ → ℝ) :
    convexWindowAvg j₀ ν w u j₀ = w j₀ 0 * u j₀ := by
  simp [convexWindowAvg_def]

@[simp, grind =] theorem convexWindowAvg_one_cap (j₀ : ℕ) (w : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (j : ℕ) :
    convexWindowAvg j₀ 1 w u j = w j 0 * u j := by
  simp [convexWindowAvg_def]

@[simp, grind =] theorem convexWindowAvg_zero_cap (j₀ : ℕ) (w : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (j : ℕ) :
    convexWindowAvg j₀ 0 w u j = w j 0 * u j := by
  simp [convexWindowAvg_def]

/-- Range-indexed representation of `convexWindowAvg` when `1 ≤ ν`. -/
theorem convexWindowAvg_eq_sum_range {j₀ ν : ℕ} (hν : 1 ≤ ν) (w : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (j : ℕ) :
    convexWindowAvg j₀ ν w u j = ∑ k ∈ Finset.range (min (j - j₀ + 1) ν), w j k * u (j - k) := by
  rw [convexWindowAvg_def, Iic_windowOffsetBound_eq_range hν]

/-- Range-indexed representation of `convexWindowAvg 0 ν w u j` matching `ν_j = min (j + 1) ν`
when `1 ≤ ν`. -/
theorem convexWindowAvg_zero_init_eq_sum_range {ν : ℕ} (hν : 1 ≤ ν) (w : ℕ → ℕ → ℝ) (u : ℕ → ℝ)
    (j : ℕ) :
    convexWindowAvg 0 ν w u j = ∑ k ∈ Finset.range (min (j + 1) ν), w j k * u (j - k) := by
  simpa using convexWindowAvg_eq_sum_range (j₀ := 0) hν w u j

theorem convexWindowAvg_const {j₀ ν : ℕ} {μ : ℝ} {w : ℕ → ℕ → ℝ}
    (hw : IsConvexWindowSchedule j₀ ν μ w) (c : ℝ) {j : ℕ} (hj : j₀ ≤ j) :
    convexWindowAvg j₀ ν w (fun _ ↦ c) j = c := by
  rw [convexWindowAvg_def, ← Finset.sum_mul, hw.sum_eq_one hj, one_mul]

theorem convexWindowAvg_mono {j₀ ν : ℕ} {μ : ℝ} {w : ℕ → ℕ → ℝ}
    (hw : IsConvexWindowSchedule j₀ ν μ w) {u₁ u₂ : ℕ → ℝ} {j : ℕ} (hj : j₀ ≤ j)
    (hu : ∀ l ∈ Finset.Icc (max j₀ (j + 1 - ν)) j, u₁ l ≤ u₂ l) :
    convexWindowAvg j₀ ν w u₁ j ≤ convexWindowAvg j₀ ν w u₂ j := by
  rw [convexWindowAvg_def, convexWindowAvg_def]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hmem : j - k ∈ Finset.Icc (max j₀ (j + 1 - ν)) j := by
    rw [← image_sub_Iic_windowOffsetBound hj hw.one_le_cap]
    exact Finset.mem_image_of_mem _ hk
  exact mul_le_mul_of_nonneg_left (hu (j - k) hmem) (hw.weight_nonneg hj (Finset.mem_Iic.mp hk))

theorem convexWindowAvg_le_of_forall_le {j₀ ν : ℕ} {μ : ℝ} {w : ℕ → ℕ → ℝ}
    (hw : IsConvexWindowSchedule j₀ ν μ w) {u : ℕ → ℝ} {j : ℕ} {M : ℝ} (hj : j₀ ≤ j)
    (hM : ∀ l ∈ Finset.Icc (max j₀ (j + 1 - ν)) j, u l ≤ M) :
    convexWindowAvg j₀ ν w u j ≤ M :=
  (convexWindowAvg_mono hw hj hM).trans_eq (convexWindowAvg_const hw M hj)

theorem le_convexWindowAvg_of_forall_ge {j₀ ν : ℕ} {μ : ℝ} {w : ℕ → ℕ → ℝ}
    (hw : IsConvexWindowSchedule j₀ ν μ w) {u : ℕ → ℝ} {j : ℕ} {m : ℝ} (hj : j₀ ≤ j)
    (hm : ∀ l ∈ Finset.Icc (max j₀ (j + 1 - ν)) j, m ≤ u l) :
    m ≤ convexWindowAvg j₀ ν w u j :=
  (convexWindowAvg_const hw m hj).symm.trans_le (convexWindowAvg_mono hw hj hm)

/-- For nonnegative `u`, every active-window value `u l` satisfies
`μ * u l ≤ convexWindowAvg j₀ ν w u j`. -/
theorem mul_le_convexWindowAvg {j₀ ν : ℕ} {μ : ℝ} {w : ℕ → ℕ → ℝ}
    (hw : IsConvexWindowSchedule j₀ ν μ w) {u : ℕ → ℝ} (hu : ∀ l, 0 ≤ u l) {j l : ℕ}
    (hj : j₀ ≤ j) (hl : l ∈ Finset.Icc (max j₀ (j + 1 - ν)) j) :
    μ * u l ≤ convexWindowAvg j₀ ν w u j := by
  rw [← image_sub_Iic_windowOffsetBound hj hw.one_le_cap, Finset.mem_image] at hl
  rcases hl with ⟨k, hk, rfl⟩
  calc
    μ * u (j - k) ≤ w j k * u (j - k) :=
      mul_le_mul_of_nonneg_right (hw.le_weight hj (Finset.mem_Iic.mp hk)) (hu (j - k))
    _ ≤ convexWindowAvg j₀ ν w u j := by
      rw [convexWindowAvg_def]
      exact Finset.single_le_sum
        (fun r hr ↦ mul_nonneg (hw.weight_nonneg hj (Finset.mem_Iic.mp hr)) (hu (j - r))) hk

/-- Nonmonotone convex-window reference value `max (u j) (convexWindowAvg j₀ ν w u j)` at
iteration `j`. -/
noncomputable def convexWindowRef (j₀ ν : ℕ) (w : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  max (u j) (convexWindowAvg j₀ ν w u j)

theorem convexWindowRef_def (j₀ ν : ℕ) (w : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (j : ℕ) :
    convexWindowRef j₀ ν w u j = max (u j) (convexWindowAvg j₀ ν w u j) := rfl

theorem le_convexWindowRef_left (j₀ ν : ℕ) (w : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (j : ℕ) :
    u j ≤ convexWindowRef j₀ ν w u j := le_max_left _ _

theorem le_convexWindowRef_right (j₀ ν : ℕ) (w : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (j : ℕ) :
    convexWindowAvg j₀ ν w u j ≤ convexWindowRef j₀ ν w u j := le_max_right _ _

@[simp, grind =] theorem convexWindowRef_le_iff {j₀ ν : ℕ} {w : ℕ → ℕ → ℝ} {u : ℕ → ℝ} {j : ℕ}
    {c : ℝ} :
    convexWindowRef j₀ ν w u j ≤ c ↔ u j ≤ c ∧ convexWindowAvg j₀ ν w u j ≤ c := max_le_iff

theorem convexWindowRef_self_of_schedule {j₀ ν : ℕ} {μ : ℝ} {w : ℕ → ℕ → ℝ}
    (hw : IsConvexWindowSchedule j₀ ν μ w) (u : ℕ → ℝ) :
    convexWindowRef j₀ ν w u j₀ = u j₀ := by
  have hw0 : w j₀ 0 = 1 := hw.weight_zero_eq_one_of_offset_zero le_rfl (windowOffsetBound_self _ _)
  simp [convexWindowRef_def, hw0]

theorem convexWindowRef_one_cap_of_schedule {j₀ : ℕ} {μ : ℝ} {w : ℕ → ℕ → ℝ}
    (hw : IsConvexWindowSchedule j₀ 1 μ w) (u : ℕ → ℝ) {j : ℕ} (hj : j₀ ≤ j) :
    convexWindowRef j₀ 1 w u j = u j := by
  have hw0 : w j 0 = 1 := hw.weight_zero_eq_one_of_offset_zero hj (windowOffsetBound_one_cap _ _)
  simp [convexWindowRef_def, hw0]

/-- Maximum of `u` over the active history window `[j - windowOffsetBound j₀ ν j, j]`, which
equals `Finset.Icc (max j₀ (j + 1 - ν)) j` whenever `j₀ ≤ j` and `1 ≤ ν`. -/
noncomputable def convexWindowMax (j₀ ν : ℕ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  ((Finset.Icc (j - windowOffsetBound j₀ ν j) j).image u).max'
    (Finset.Nonempty.image ⟨j, Finset.mem_Icc.mpr ⟨Nat.sub_le _ _, le_rfl⟩⟩ u)

theorem convexWindowMax_def (j₀ ν : ℕ) (u : ℕ → ℝ) (j : ℕ) :
    convexWindowMax j₀ ν u j =
      ((Finset.Icc (j - windowOffsetBound j₀ ν j) j).image u).max'
        (Finset.Nonempty.image ⟨j, Finset.mem_Icc.mpr ⟨Nat.sub_le _ _, le_rfl⟩⟩ u) := rfl

/-- Explicit `Finset.max'` formula over `Finset.Icc (max j₀ (j + 1 - ν)) j` when `j₀ ≤ j` and
`1 ≤ ν`. -/
theorem convexWindowMax_eq_max'_Icc {j₀ ν j : ℕ} (hj : j₀ ≤ j) (hν : 1 ≤ ν) (u : ℕ → ℝ) :
    convexWindowMax j₀ ν u j =
      ((Finset.Icc (max j₀ (j + 1 - ν)) j).image u).max'
        (Finset.Nonempty.image ⟨j, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩ u) := by
  simp only [convexWindowMax_def, sub_windowOffsetBound_eq_max hj hν]

theorem le_convexWindowMax_of_mem_Icc {j₀ ν j l : ℕ} (u : ℕ → ℝ)
    (hl : l ∈ Finset.Icc (j - windowOffsetBound j₀ ν j) j) :
    u l ≤ convexWindowMax j₀ ν u j := by
  rw [convexWindowMax_def]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem u hl)

/-- Every history value `u l` with `l ∈ Finset.Icc (max j₀ (j + 1 - ν)) j` is bounded above by
`convexWindowMax j₀ ν u j`. -/
theorem le_convexWindowMax {j₀ ν j l : ℕ} (u : ℕ → ℝ)
    (hl : l ∈ Finset.Icc (max j₀ (j + 1 - ν)) j) :
    u l ≤ convexWindowMax j₀ ν u j := by
  refine le_convexWindowMax_of_mem_Icc u ?_
  rw [Finset.mem_Icc, sub_windowOffsetBound_eq]
  rw [Finset.mem_Icc] at hl
  exact ⟨(min_le_right _ _).trans hl.1, hl.2⟩

theorem self_le_convexWindowMax (j₀ ν : ℕ) (u : ℕ → ℝ) (j : ℕ) : u j ≤ convexWindowMax j₀ ν u j :=
  le_convexWindowMax_of_mem_Icc u (Finset.mem_Icc.mpr ⟨Nat.sub_le _ _, le_rfl⟩)

theorem convexWindowMax_le_iff {j₀ ν j : ℕ} {u : ℕ → ℝ} {c : ℝ} :
    convexWindowMax j₀ ν u j ≤ c ↔
      ∀ l ∈ Finset.Icc (j - windowOffsetBound j₀ ν j) j, u l ≤ c := by
  rw [convexWindowMax_def, Finset.max'_le_iff, Finset.forall_mem_image]

/-- Upper-bound characterization of `convexWindowMax j₀ ν u j` over
`Finset.Icc (max j₀ (j + 1 - ν)) j` when `j₀ ≤ j` and `1 ≤ ν`. -/
theorem convexWindowMax_le_iff_Icc {j₀ ν j : ℕ} (hj : j₀ ≤ j) (hν : 1 ≤ ν) {u : ℕ → ℝ} {c : ℝ} :
    convexWindowMax j₀ ν u j ≤ c ↔ ∀ l ∈ Finset.Icc (max j₀ (j + 1 - ν)) j, u l ≤ c := by
  rw [convexWindowMax_le_iff, sub_windowOffsetBound_eq_max hj hν]

theorem convexWindowAvg_le_convexWindowMax {j₀ ν : ℕ} {μ : ℝ} {w : ℕ → ℕ → ℝ}
    (hw : IsConvexWindowSchedule j₀ ν μ w) (u : ℕ → ℝ) {j : ℕ} (hj : j₀ ≤ j) :
    convexWindowAvg j₀ ν w u j ≤ convexWindowMax j₀ ν u j :=
  convexWindowAvg_le_of_forall_le hw hj fun _ hl ↦ le_convexWindowMax u hl

theorem convexWindowRef_le_convexWindowMax {j₀ ν : ℕ} {μ : ℝ} {w : ℕ → ℕ → ℝ}
    (hw : IsConvexWindowSchedule j₀ ν μ w) (u : ℕ → ℝ) {j : ℕ} (hj : j₀ ≤ j) :
    convexWindowRef j₀ ν w u j ≤ convexWindowMax j₀ ν u j :=
  convexWindowRef_le_iff.mpr
    ⟨self_le_convexWindowMax j₀ ν u j, convexWindowAvg_le_convexWindowMax hw u hj⟩

/-! ### Impulse-response superposition bound and windowed summability -/

private noncomputable def impulseResponse (j₀ ν : ℕ) (v : ℕ → ℕ → ℝ) (r : ℕ) : ℕ → ℝ
  | l =>
    if l ≤ r then 0
    else if l = r + 1 then 1
    else
      let s := l - 1
      ∑ k ∈ Finset.Iic (windowOffsetBound j₀ ν s), v s k * impulseResponse j₀ ν v r (s - k)
termination_by l => l
decreasing_by omega

private lemma impulseResponse_of_le (j₀ ν : ℕ) (v : ℕ → ℕ → ℝ) {r l : ℕ} (hl : l ≤ r) :
    impulseResponse j₀ ν v r l = 0 := by
  rw [impulseResponse]; simp [hl]

private lemma impulseResponse_succ_self (j₀ ν : ℕ) (v : ℕ → ℕ → ℝ) (r : ℕ) :
    impulseResponse j₀ ν v r (r + 1) = 1 := by
  have hnot : ¬ r + 1 ≤ r := by omega
  rw [impulseResponse]; simp [hnot]

private lemma impulseResponse_succ_of_gt (j₀ ν : ℕ) (v : ℕ → ℕ → ℝ) {r s : ℕ} (hs : r < s) :
    impulseResponse j₀ ν v r (s + 1) =
      ∑ k ∈ Finset.Iic (windowOffsetBound j₀ ν s), v s k * impulseResponse j₀ ν v r (s - k) := by
  have h1 : ¬ s + 1 ≤ r := by omega
  have h2 : s ≠ r := by omega
  rw [impulseResponse]; simp [h1, h2]

private lemma impulseResponse_nonneg {j₀ ν jHat : ℕ} {v : ℕ → ℕ → ℝ}
    (hv : ∀ s ≥ jHat, ∀ k ≤ windowOffsetBound j₀ ν s, 0 ≤ v s k) {r : ℕ} (hr : jHat ≤ r) :
    ∀ l : ℕ, 0 ≤ impulseResponse j₀ ν v r l := by
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    by_cases hl : l ≤ r
    · rw [impulseResponse_of_le j₀ ν v hl]
    · by_cases hl1 : l = r + 1
      · rw [hl1, impulseResponse_succ_self]; exact zero_le_one
      · obtain ⟨s, rfl⟩ : ∃ s, l = s + 1 := ⟨l - 1, by omega⟩
        have hrs : r < s := by omega
        rw [impulseResponse_succ_of_gt j₀ ν v hrs]
        exact Finset.sum_nonneg fun k hk ↦
          mul_nonneg (hv s (hr.trans hrs.le) k (Finset.mem_Iic.mp hk)) (ih (s - k) (by omega))

private lemma pow_min_le_impulseResponse {j₀ ν jHat : ℕ} {μ : ℝ} {v : ℕ → ℕ → ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hv_nonneg : ∀ s ≥ jHat, ∀ k ≤ windowOffsetBound j₀ ν s, 0 ≤ v s k)
    (hv_sum : ∀ s ≥ jHat, ∑ k ∈ Finset.Iic (windowOffsetBound j₀ ν s), v s k = 1)
    (hv_zero : ∀ s ≥ jHat, μ ≤ v s 0) {r : ℕ} (hr : jHat ≤ r) :
    ∀ n : ℕ, μ ^ min n (ν - 1) ≤ impulseResponse j₀ ν v r (r + n + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [impulseResponse_succ_self]
    · set s := r + n
      have hrs : r < s := by omega
      have hs_ge : jHat ≤ s := by omega
      rw [show r + n + 1 = s + 1 from rfl, impulseResponse_succ_of_gt j₀ ν v hrs]
      by_cases hcap : n ≤ ν - 1
      · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        have hmin1 : min (n' + 1) (ν - 1) = n' + 1 := Nat.min_eq_left hcap
        have hmin0 : min n' (ν - 1) = n' := Nat.min_eq_left (by omega)
        have hs_eq : s = r + n' + 1 := by omega
        have hsingle : v s 0 * impulseResponse j₀ ν v r s ≤
            ∑ k ∈ Finset.Iic (windowOffsetBound j₀ ν s),
              v s k * impulseResponse j₀ ν v r (s - k) := by
          simpa using Finset.single_le_sum
            (fun k hk ↦ mul_nonneg (hv_nonneg s hs_ge k (Finset.mem_Iic.mp hk))
              (impulseResponse_nonneg hv_nonneg hr (s - k)))
            (Finset.mem_Iic.mpr (Nat.zero_le _))
        have hih : μ ^ n' ≤ impulseResponse j₀ ν v r s := by
          simpa [hmin0, ← hs_eq] using ih n' (by omega)
        calc
          μ ^ min (n' + 1) (ν - 1) = μ * μ ^ n' := by rw [hmin1, pow_succ']
          _ ≤ v s 0 * impulseResponse j₀ ν v r s :=
            mul_le_mul (hv_zero s hs_ge) hih (pow_nonneg hμ0.le _)
              (hv_nonneg s hs_ge 0 (Nat.zero_le _))
          _ ≤ ∑ k ∈ Finset.Iic (windowOffsetBound j₀ ν s),
                v s k * impulseResponse j₀ ν v r (s - k) := hsingle
      · rw [Nat.min_eq_right (by omega : ν - 1 ≤ n)]
        calc
          μ ^ (ν - 1)
            = ∑ k ∈ Finset.Iic (windowOffsetBound j₀ ν s), v s k * μ ^ (ν - 1) := by
                rw [← Finset.sum_mul, hv_sum s hs_ge, one_mul]
          _ ≤ ∑ k ∈ Finset.Iic (windowOffsetBound j₀ ν s),
                v s k * impulseResponse j₀ ν v r (s - k) := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                have hk_le : k ≤ windowOffsetBound j₀ ν s := Finset.mem_Iic.mp hk
                have hk_cap : k ≤ ν - 1 := hk_le.trans (windowOffsetBound_le_pred j₀ ν s)
                have hsk : s - k = r + (n - k - 1) + 1 := by omega
                have hpow : μ ^ (ν - 1) ≤ μ ^ min (n - k - 1) (ν - 1) :=
                  pow_le_pow_of_le_one hμ0.le hμ1 (min_le_right _ _)
                have hih : μ ^ min (n - k - 1) (ν - 1) ≤ impulseResponse j₀ ν v r (s - k) := by
                  rw [hsk]; exact ih (n - k - 1) (by omega)
                exact mul_le_mul_of_nonneg_left (hpow.trans hih) (hv_nonneg s hs_ge k hk_le)

/-- **Impulse-response superposition bound (`μ ^ min (j - r) (ν - 1)` form)**: if `w` is a
`μ`-admissible convex-window schedule from `j₀` with cap `ν` and
`u (j + 1) ≤ convexWindowRef j₀ ν w u j - d j` holds with `d j ≥ 0` for all `j ≥ jHat ≥ j₀`, then
for every `j ≥ jHat`,
`u (j + 1) ≤ convexWindowMax j₀ ν u jHat - ∑ r ∈ Finset.Icc jHat j, μ ^ min (j - r) (ν - 1) * d r`.
-/
theorem le_convexWindowMax_sub_sum_pow_min_pred_of_nonmonotone_decrease
    {j₀ ν jHat : ℕ} {μ : ℝ} {w : ℕ → ℕ → ℝ} {u d : ℕ → ℝ}
    (hw : IsConvexWindowSchedule j₀ ν μ w) (hjHat : j₀ ≤ jHat) (hd : ∀ j ≥ jHat, 0 ≤ d j)
    (hdec : ∀ j ≥ jHat, u (j + 1) ≤ convexWindowRef j₀ ν w u j - d j) {j : ℕ} (hj : jHat ≤ j) :
    u (j + 1) ≤ convexWindowMax j₀ ν u jHat -
      ∑ r ∈ Finset.Icc jHat j, μ ^ min (j - r) (ν - 1) * d r := by
  classical
  let v : ℕ → ℕ → ℝ := fun s k ↦
    if convexWindowAvg j₀ ν w u s ≤ u s then (if k = 0 then 1 else 0) else w s k
  have hv_nonneg : ∀ s ≥ jHat, ∀ k ≤ windowOffsetBound j₀ ν s, 0 ≤ v s k := by
    intro s hs k hk
    by_cases h1 : convexWindowAvg j₀ ν w u s ≤ u s
    · by_cases h2 : k = 0 <;> simp [v, h1, h2]
    · simp [v, h1, hw.weight_nonneg (hjHat.trans hs) hk]
  have hv_sum : ∀ s ≥ jHat, ∑ k ∈ Finset.Iic (windowOffsetBound j₀ ν s), v s k = 1 := by
    intro s hs
    by_cases h1 : convexWindowAvg j₀ ν w u s ≤ u s
    · simp [v, h1]
    · simp [v, h1, hw.sum_eq_one (hjHat.trans hs)]
  have hv_zero : ∀ s ≥ jHat, μ ≤ v s 0 := by
    intro s hs
    by_cases h1 : convexWindowAvg j₀ ν w u s ≤ u s
    · simp [v, h1, hw.mu_le_one]
    · simp [v, h1, hw.le_weight (hjHat.trans hs) (Nat.zero_le _)]
  have hv_ref : ∀ s ≥ jHat,
      ∑ k ∈ Finset.Iic (windowOffsetBound j₀ ν s), v s k * u (s - k) =
        convexWindowRef j₀ ν w u s := by
    intro s _
    rw [convexWindowRef_def]
    by_cases h1 : convexWindowAvg j₀ ν w u s ≤ u s
    · rw [max_eq_left h1]; simp [v, h1, ite_mul]
    · rw [max_eq_right (le_of_not_ge h1), convexWindowAvg_def]; simp [v, h1]
  set MStar := convexWindowMax j₀ ν u jHat
  let U : ℕ → ℝ := fun l ↦ MStar - ∑ r ∈ Finset.Ico jHat l, impulseResponse j₀ ν v r l * d r
  have hU_step : ∀ s ≥ jHat,
      ∑ k ∈ Finset.Iic (windowOffsetBound j₀ ν s), v s k * U (s - k) - d s = U (s + 1) := by
    intro s hs
    have hinner : ∀ k ∈ Finset.Iic (windowOffsetBound j₀ ν s),
        ∑ r ∈ Finset.Ico jHat (s - k), impulseResponse j₀ ν v r (s - k) * d r =
          ∑ r ∈ Finset.Ico jHat s, impulseResponse j₀ ν v r (s - k) * d r := by
      intro k _
      refine Finset.sum_subset (Finset.Ico_subset_Ico_right (Nat.sub_le s k)) fun r hr hnot ↦ ?_
      rw [Finset.mem_Ico] at hr hnot
      rw [impulseResponse_of_le j₀ ν v (by omega : s - k ≤ r), zero_mul]
    have hsum1 :
        ∑ k ∈ Finset.Iic (windowOffsetBound j₀ ν s), v s k * U (s - k) =
          MStar - ∑ r ∈ Finset.Ico jHat s, impulseResponse j₀ ν v r (s + 1) * d r := by
      have hrewrite :
          ∑ k ∈ Finset.Iic (windowOffsetBound j₀ ν s), v s k * U (s - k) =
            ∑ k ∈ Finset.Iic (windowOffsetBound j₀ ν s),
              (v s k * MStar -
                ∑ r ∈ Finset.Ico jHat s, v s k * (impulseResponse j₀ ν v r (s - k) * d r)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        dsimp only [U]; rw [mul_sub, hinner k hk, Finset.mul_sum]
      rw [hrewrite, Finset.sum_sub_distrib, ← Finset.sum_mul, hv_sum s hs, one_mul,
        Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [impulseResponse_succ_of_gt j₀ ν v (Finset.mem_Ico.mp hr).2, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
    rw [hsum1]
    dsimp only [U]
    have hIco : Finset.Ico jHat (s + 1) = insert s (Finset.Ico jHat s) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), impulseResponse_succ_self, one_mul]
    ring
  have hu_le_U : ∀ l ≥ jHat - windowOffsetBound j₀ ν jHat, u l ≤ U l := by
    intro l
    induction l using Nat.strongRecOn with
    | ind l ih =>
      intro hl
      by_cases hle : l ≤ jHat
      · have hIco : Finset.Ico jHat l = ∅ := Finset.Ico_eq_empty (by omega)
        have hU0 : U l = MStar := by simp [U, hIco]
        rw [hU0]
        exact le_convexWindowMax_of_mem_Icc u (Finset.mem_Icc.mpr ⟨hl, hle⟩)
      · obtain ⟨s, rfl⟩ : ∃ s, l = s + 1 := ⟨l - 1, by omega⟩
        have hs : jHat ≤ s := by omega
        calc
          u (s + 1) ≤ convexWindowRef j₀ ν w u s - d s := hdec s hs
          _ = ∑ k ∈ Finset.Iic (windowOffsetBound j₀ ν s), v s k * u (s - k) - d s := by
                rw [hv_ref s hs]
          _ ≤ ∑ k ∈ Finset.Iic (windowOffsetBound j₀ ν s), v s k * U (s - k) - d s := by
                refine sub_le_sub_right (Finset.sum_le_sum fun k hk ↦ ?_) _
                have hk_le : k ≤ windowOffsetBound j₀ ν s := Finset.mem_Iic.mp hk
                have hsk : jHat - windowOffsetBound j₀ ν jHat ≤ s - k := by
                  rw [windowOffsetBound_def] at hk_le ⊢; omega
                exact mul_le_mul_of_nonneg_left (ih (s - k) (by omega) hsk) (hv_nonneg s hs k hk_le)
          _ = U (s + 1) := hU_step s hs
  have h1 : u (j + 1) ≤ U (j + 1) := hu_le_U (j + 1) (by omega)
  have hIco_eq : Finset.Ico jHat (j + 1) = Finset.Icc jHat j := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hsum_le :
      ∑ r ∈ Finset.Icc jHat j, μ ^ min (j - r) (ν - 1) * d r ≤
        ∑ r ∈ Finset.Ico jHat (j + 1), impulseResponse j₀ ν v r (j + 1) * d r := by
    rw [hIco_eq]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    have hresp : μ ^ min (j - r) (ν - 1) ≤ impulseResponse j₀ ν v r (j + 1) := by
      rw [show j + 1 = r + (j - r) + 1 by omega]
      exact pow_min_le_impulseResponse hw.mu_pos hw.mu_le_one hv_nonneg hv_sum hv_zero hr.1 (j - r)
    exact mul_le_mul_of_nonneg_right hresp (hd r hr.1)
  dsimp only [U] at h1
  linarith

/-- **Impulse-response superposition bound (`μ ^ min (j - r) ν` form)**. -/
theorem le_convexWindowMax_sub_sum_pow_min_of_nonmonotone_decrease
    {j₀ ν jHat : ℕ} {μ : ℝ} {w : ℕ → ℕ → ℝ} {u d : ℕ → ℝ}
    (hw : IsConvexWindowSchedule j₀ ν μ w) (hjHat : j₀ ≤ jHat) (hd : ∀ j ≥ jHat, 0 ≤ d j)
    (hdec : ∀ j ≥ jHat, u (j + 1) ≤ convexWindowRef j₀ ν w u j - d j) {j : ℕ} (hj : jHat ≤ j) :
    u (j + 1) ≤ convexWindowMax j₀ ν u jHat -
      ∑ r ∈ Finset.Icc jHat j, μ ^ min (j - r) ν * d r := by
  have hbase :=
    le_convexWindowMax_sub_sum_pow_min_pred_of_nonmonotone_decrease hw hjHat hd hdec hj
  have hsum :
      ∑ r ∈ Finset.Icc jHat j, μ ^ min (j - r) ν * d r ≤
        ∑ r ∈ Finset.Icc jHat j, μ ^ min (j - r) (ν - 1) * d r :=
    Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hw.mu_nonneg hw.mu_le_one (min_le_min_left _ (Nat.sub_le ν 1)))
      (hd r (Finset.mem_Icc.mp hr).1)
  linarith

/-- **Impulse-response superposition bound (`μ ^ (ν - 1)` uniform weight form)**. -/
theorem le_convexWindowMax_sub_pow_pred_mul_sum_of_nonmonotone_decrease
    {j₀ ν jHat : ℕ} {μ : ℝ} {w : ℕ → ℕ → ℝ} {u d : ℕ → ℝ}
    (hw : IsConvexWindowSchedule j₀ ν μ w) (hjHat : j₀ ≤ jHat) (hd : ∀ j ≥ jHat, 0 ≤ d j)
    (hdec : ∀ j ≥ jHat, u (j + 1) ≤ convexWindowRef j₀ ν w u j - d j) {j : ℕ} (hj : jHat ≤ j) :
    u (j + 1) ≤ convexWindowMax j₀ ν u jHat -
      μ ^ (ν - 1) * ∑ r ∈ Finset.Icc jHat j, d r := by
  have hbase :=
    le_convexWindowMax_sub_sum_pow_min_pred_of_nonmonotone_decrease hw hjHat hd hdec hj
  have hsum :
      μ ^ (ν - 1) * ∑ r ∈ Finset.Icc jHat j, d r ≤
        ∑ r ∈ Finset.Icc jHat j, μ ^ min (j - r) (ν - 1) * d r := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hw.mu_nonneg hw.mu_le_one (min_le_right _ _))
      (hd r (Finset.mem_Icc.mp hr).1)
  linarith

/-- **Impulse-response superposition bound (`μ ^ ν` uniform weight form)**. -/
theorem le_convexWindowMax_sub_pow_mul_sum_of_nonmonotone_decrease
    {j₀ ν jHat : ℕ} {μ : ℝ} {w : ℕ → ℕ → ℝ} {u d : ℕ → ℝ}
    (hw : IsConvexWindowSchedule j₀ ν μ w) (hjHat : j₀ ≤ jHat) (hd : ∀ j ≥ jHat, 0 ≤ d j)
    (hdec : ∀ j ≥ jHat, u (j + 1) ≤ convexWindowRef j₀ ν w u j - d j) {j : ℕ} (hj : jHat ≤ j) :
    u (j + 1) ≤ convexWindowMax j₀ ν u jHat - μ ^ ν * ∑ r ∈ Finset.Icc jHat j, d r := by
  have hbase :=
    le_convexWindowMax_sub_pow_pred_mul_sum_of_nonmonotone_decrease hw hjHat hd hdec hj
  have hmul : μ ^ ν * ∑ r ∈ Finset.Icc jHat j, d r ≤
      μ ^ (ν - 1) * ∑ r ∈ Finset.Icc jHat j, d r :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hw.mu_nonneg hw.mu_le_one (Nat.sub_le ν 1))
      (Finset.sum_nonneg fun r hr ↦ hd r (Finset.mem_Icc.mp hr).1)
  linarith

/-- Convenient ceiling corollary of the superposition bound when `u l ≤ M` holds across the
initial active window `Finset.Icc (max j₀ (jHat + 1 - ν)) jHat`. -/
theorem le_bound_sub_sum_pow_min_pred_of_nonmonotone_decrease
    {j₀ ν jHat : ℕ} {μ M : ℝ} {w : ℕ → ℕ → ℝ} {u d : ℕ → ℝ}
    (hw : IsConvexWindowSchedule j₀ ν μ w) (hjHat : j₀ ≤ jHat) (hd : ∀ j ≥ jHat, 0 ≤ d j)
    (hdec : ∀ j ≥ jHat, u (j + 1) ≤ convexWindowRef j₀ ν w u j - d j)
    (hM : ∀ l ∈ Finset.Icc (max j₀ (jHat + 1 - ν)) jHat, u l ≤ M) {j : ℕ} (hj : jHat ≤ j) :
    u (j + 1) ≤ M - ∑ r ∈ Finset.Icc jHat j, μ ^ min (j - r) (ν - 1) * d r := by
  have hmax : convexWindowMax j₀ ν u jHat ≤ M :=
    (convexWindowMax_le_iff_Icc hjHat hw.one_le_cap).mpr hM
  linarith [le_convexWindowMax_sub_sum_pow_min_pred_of_nonmonotone_decrease hw hjHat hd hdec hj]

/-- Convenient `μ ^ ν` ceiling corollary when `u l ≤ M` holds across
`Finset.Icc (max j₀ (jHat + 1 - ν)) jHat`. -/
theorem le_bound_sub_pow_mul_sum_of_nonmonotone_decrease
    {j₀ ν jHat : ℕ} {μ M : ℝ} {w : ℕ → ℕ → ℝ} {u d : ℕ → ℝ}
    (hw : IsConvexWindowSchedule j₀ ν μ w) (hjHat : j₀ ≤ jHat) (hd : ∀ j ≥ jHat, 0 ≤ d j)
    (hdec : ∀ j ≥ jHat, u (j + 1) ≤ convexWindowRef j₀ ν w u j - d j)
    (hM : ∀ l ∈ Finset.Icc (max j₀ (jHat + 1 - ν)) jHat, u l ≤ M) {j : ℕ} (hj : jHat ≤ j) :
    u (j + 1) ≤ M - μ ^ ν * ∑ r ∈ Finset.Icc jHat j, d r := by
  have hmax : convexWindowMax j₀ ν u jHat ≤ M :=
    (convexWindowMax_le_iff_Icc hjHat hw.one_le_cap).mpr hM
  linarith [le_convexWindowMax_sub_pow_mul_sum_of_nonmonotone_decrease hw hjHat hd hdec hj]

/-- **Uniform partial-sum bound (`μ ^ (ν - 1)` denominator)** under a lower bound `B ≤ u (j + 1)`
for all `j ≥ jHat`. -/
theorem sum_le_div_pow_pred_of_nonmonotone_decrease
    {j₀ ν jHat : ℕ} {μ B : ℝ} {w : ℕ → ℕ → ℝ} {u d : ℕ → ℝ}
    (hw : IsConvexWindowSchedule j₀ ν μ w) (hjHat : j₀ ≤ jHat) (hd : ∀ j ≥ jHat, 0 ≤ d j)
    (hdec : ∀ j ≥ jHat, u (j + 1) ≤ convexWindowRef j₀ ν w u j - d j)
    (hB : ∀ j ≥ jHat, B ≤ u (j + 1)) {J : ℕ} (hJ : jHat ≤ J) :
    ∑ r ∈ Finset.Icc jHat J, d r ≤ (convexWindowMax j₀ ν u jHat - B) / μ ^ (ν - 1) := by
  rw [le_div_iff₀ (pow_pos hw.mu_pos _), mul_comm]
  linarith [hB J hJ,
    le_convexWindowMax_sub_pow_pred_mul_sum_of_nonmonotone_decrease hw hjHat hd hdec hJ]

/-- **Uniform partial-sum bound (`μ ^ ν` comparison)** under `B ≤ u (j + 1)` for all `j ≥ jHat`:
`∑ r ∈ Finset.Icc jHat J, d r ≤ (M_* - B) / μ ^ (ν - 1) ≤ (M_* - B) / μ ^ ν`. -/
theorem sum_le_div_pow_of_nonmonotone_decrease
    {j₀ ν jHat : ℕ} {μ B : ℝ} {w : ℕ → ℕ → ℝ} {u d : ℕ → ℝ}
    (hw : IsConvexWindowSchedule j₀ ν μ w) (hjHat : j₀ ≤ jHat) (hd : ∀ j ≥ jHat, 0 ≤ d j)
    (hdec : ∀ j ≥ jHat, u (j + 1) ≤ convexWindowRef j₀ ν w u j - d j)
    (hB : ∀ j ≥ jHat, B ≤ u (j + 1)) {J : ℕ} (hJ : jHat ≤ J) :
    ∑ r ∈ Finset.Icc jHat J, d r ≤ (convexWindowMax j₀ ν u jHat - B) / μ ^ (ν - 1) ∧
      (convexWindowMax j₀ ν u jHat - B) / μ ^ (ν - 1) ≤
        (convexWindowMax j₀ ν u jHat - B) / μ ^ ν := by
  have h1 := sum_le_div_pow_pred_of_nonmonotone_decrease hw hjHat hd hdec hB hJ
  have hgap : 0 ≤ convexWindowMax j₀ ν u jHat - B := by
    have h0 := le_convexWindowMax_sub_pow_pred_mul_sum_of_nonmonotone_decrease hw hjHat hd hdec
      (le_refl jHat)
    have hnonneg : 0 ≤ μ ^ (ν - 1) * ∑ r ∈ Finset.Icc jHat jHat, d r :=
      mul_nonneg (pow_nonneg hw.mu_nonneg _) (by simpa using hd jHat le_rfl)
    linarith [hB jHat le_rfl]
  exact ⟨h1, div_le_div_of_nonneg_left hgap (pow_pos hw.mu_pos _)
    (pow_le_pow_of_le_one hw.mu_nonneg hw.mu_le_one (Nat.sub_le ν 1))⟩

/-- **Windowed summability**: nonmonotone decrease `u (j + 1) ≤ convexWindowRef j₀ ν w u j - d j`
with `d j ≥ 0` and lower bound `B ≤ u (j + 1)` for `j ≥ jHat` implies `Summable d`. -/
theorem summable_of_nonmonotone_decrease
    {j₀ ν jHat : ℕ} {μ B : ℝ} {w : ℕ → ℕ → ℝ} {u d : ℕ → ℝ}
    (hw : IsConvexWindowSchedule j₀ ν μ w) (hjHat : j₀ ≤ jHat) (hd : ∀ j ≥ jHat, 0 ≤ d j)
    (hdec : ∀ j ≥ jHat, u (j + 1) ≤ convexWindowRef j₀ ν w u j - d j)
    (hB : ∀ j ≥ jHat, B ≤ u (j + 1)) :
    Summable d := by
  rw [← summable_nat_add_iff jHat]
  refine summable_of_sum_range_le (fun k ↦ hd (k + jHat) (Nat.le_add_left _ _))
    (c := (convexWindowMax j₀ ν u jHat - B) / μ ^ (ν - 1)) fun N ↦ ?_
  rcases eq_or_ne N 0 with rfl | hN
  · simp only [Finset.range_zero, Finset.sum_empty]
    exact (Finset.sum_nonneg fun r hr ↦ hd r (Finset.mem_Icc.mp hr).1).trans
      (sum_le_div_pow_pred_of_nonmonotone_decrease hw hjHat hd hdec hB (le_refl jHat))
  · obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    have hbij : ∑ k ∈ Finset.range (m + 1), d (k + jHat) =
        ∑ r ∈ Finset.Icc jHat (jHat + m), d r := by
      refine Finset.sum_bij (fun k _ ↦ k + jHat) ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro k₁ _ k₂ _ h; omega
      · intro r hr
        rw [Finset.mem_Icc] at hr
        exact ⟨r - jHat, Finset.mem_range.mpr (by omega), by omega⟩
    rw [hbij]
    exact sum_le_div_pow_pred_of_nonmonotone_decrease hw hjHat hd hdec hB (Nat.le_add_right _ _)

/-- **Vanishing forcing term**: under the hypotheses of `summable_of_nonmonotone_decrease`,
`d r → 0` as `r → ∞`. -/
theorem tendsto_zero_of_nonmonotone_decrease
    {j₀ ν jHat : ℕ} {μ B : ℝ} {w : ℕ → ℕ → ℝ} {u d : ℕ → ℝ}
    (hw : IsConvexWindowSchedule j₀ ν μ w) (hjHat : j₀ ≤ jHat) (hd : ∀ j ≥ jHat, 0 ≤ d j)
    (hdec : ∀ j ≥ jHat, u (j + 1) ≤ convexWindowRef j₀ ν w u j - d j)
    (hB : ∀ j ≥ jHat, B ≤ u (j + 1)) :
    Tendsto d atTop (nhds 0) :=
  (summable_of_nonmonotone_decrease hw hjHat hd hdec hB).tendsto_atTop_zero

/-! ### Slowly decreasing filter envelopes and canonical power-law witness -/

/-- A sequence `a : ℕ → ℝ` is an `(α₀, η)`-slowly decreasing envelope if `0 < α₀ < 1`,
`4 / 3 < η < 4`, `a k > 0` and `α₀ ≤ a (k + 1) / a k < 1` for all `k`, `a k → 0`, and
`∑ k, a k ^ η` diverges. -/
def IsSlowlyDecreasingEnvelope (α₀ η : ℝ) (a : ℕ → ℝ) : Prop :=
  0 < α₀ ∧ α₀ < 1 ∧ 4 / 3 < η ∧ η < 4 ∧ (∀ k, 0 < a k) ∧
    (∀ k, α₀ ≤ a (k + 1) / a k ∧ a (k + 1) / a k < 1) ∧
    Tendsto a atTop (nhds 0) ∧ ¬ Summable (fun k ↦ a k ^ η)

theorem isSlowlyDecreasingEnvelope_def (α₀ η : ℝ) (a : ℕ → ℝ) :
    IsSlowlyDecreasingEnvelope α₀ η a ↔
      0 < α₀ ∧ α₀ < 1 ∧ 4 / 3 < η ∧ η < 4 ∧ (∀ k, 0 < a k) ∧
        (∀ k, α₀ ≤ a (k + 1) / a k ∧ a (k + 1) / a k < 1) ∧
        Tendsto a atTop (nhds 0) ∧ ¬ Summable (fun k ↦ a k ^ η) := Iff.rfl

theorem isSlowlyDecreasingEnvelope_iff {α₀ η : ℝ} {a : ℕ → ℝ} :
    IsSlowlyDecreasingEnvelope α₀ η a ↔
      0 < α₀ ∧ α₀ < 1 ∧ 4 / 3 < η ∧ η < 4 ∧ (∀ k, 0 < a k) ∧
        (∀ k, α₀ ≤ a (k + 1) / a k ∧ a (k + 1) / a k < 1) ∧
        Tendsto a atTop (nhds 0) ∧ ¬ Summable (fun k ↦ a k ^ η) := Iff.rfl

namespace IsSlowlyDecreasingEnvelope

variable {α₀ η : ℝ} {a : ℕ → ℝ}

theorem alpha_pos (ha : IsSlowlyDecreasingEnvelope α₀ η a) : 0 < α₀ := ha.1

theorem alpha_lt_one (ha : IsSlowlyDecreasingEnvelope α₀ η a) : α₀ < 1 := ha.2.1

theorem four_div_three_lt_eta (ha : IsSlowlyDecreasingEnvelope α₀ η a) : 4 / 3 < η := ha.2.2.1

theorem eta_lt_four (ha : IsSlowlyDecreasingEnvelope α₀ η a) : η < 4 := ha.2.2.2.1

theorem one_lt_eta (ha : IsSlowlyDecreasingEnvelope α₀ η a) : 1 < η := by linarith [ha.2.2.1]

theorem eta_pos (ha : IsSlowlyDecreasingEnvelope α₀ η a) : 0 < η := by linarith [ha.2.2.1]

theorem pos (ha : IsSlowlyDecreasingEnvelope α₀ η a) (k : ℕ) : 0 < a k := ha.2.2.2.2.1 k

theorem nonneg (ha : IsSlowlyDecreasingEnvelope α₀ η a) (k : ℕ) : 0 ≤ a k := (ha.pos k).le

theorem ratio_bounds (ha : IsSlowlyDecreasingEnvelope α₀ η a) (k : ℕ) :
    α₀ ≤ a (k + 1) / a k ∧ a (k + 1) / a k < 1 := ha.2.2.2.2.2.1 k

theorem le_div (ha : IsSlowlyDecreasingEnvelope α₀ η a) (k : ℕ) : α₀ ≤ a (k + 1) / a k :=
  (ha.ratio_bounds k).1

theorem div_lt_one (ha : IsSlowlyDecreasingEnvelope α₀ η a) (k : ℕ) : a (k + 1) / a k < 1 :=
  (ha.ratio_bounds k).2

theorem mul_le_succ (ha : IsSlowlyDecreasingEnvelope α₀ η a) (k : ℕ) : α₀ * a k ≤ a (k + 1) :=
  (le_div_iff₀ (ha.pos k)).mp (ha.le_div k)

theorem succ_lt (ha : IsSlowlyDecreasingEnvelope α₀ η a) (k : ℕ) : a (k + 1) < a k :=
  (_root_.div_lt_one (ha.pos k)).mp (ha.div_lt_one k)

theorem tendsto_zero (ha : IsSlowlyDecreasingEnvelope α₀ η a) : Tendsto a atTop (nhds 0) :=
  ha.2.2.2.2.2.2.1

theorem not_summable_rpow (ha : IsSlowlyDecreasingEnvelope α₀ η a) :
    ¬ Summable (fun k ↦ a k ^ η) := ha.2.2.2.2.2.2.2

/-- Every `(α₀, η)`-slowly decreasing envelope is strictly antitone (`a (k + 1) < a k`). -/
theorem strictAnti (ha : IsSlowlyDecreasingEnvelope α₀ η a) : StrictAnti a :=
  strictAnti_nat_of_succ_lt ha.succ_lt

theorem antitone (ha : IsSlowlyDecreasingEnvelope α₀ η a) : Antitone a := ha.strictAnti.antitone

/-- For every `(α₀, η)`-slowly decreasing envelope `a` and every exponent `p ≤ η`, the `p`-power
series `∑ k, a k ^ p` diverges. -/
theorem not_summable_rpow_of_le (ha : IsSlowlyDecreasingEnvelope α₀ η a) {p : ℝ} (hp : p ≤ η) :
    ¬ Summable (fun k ↦ a k ^ p) := by
  intro hsum
  have hev : ∀ᶠ k in atTop, a k ≤ 1 := ha.tendsto_zero.eventually (Iic_mem_nhds zero_lt_one)
  rcases eventually_atTop.mp hev with ⟨K, hK⟩
  have hsum_eta_shift : Summable (fun k ↦ a (k + K) ^ η) :=
    Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (ha.nonneg _) _)
      (fun k ↦ Real.rpow_le_rpow_of_exponent_ge (ha.pos (k + K))
        (hK (k + K) (Nat.le_add_left _ _)) hp)
      ((summable_nat_add_iff K).mpr hsum)
  exact ha.not_summable_rpow ((summable_nat_add_iff K).mp hsum_eta_shift)

/-- Every `(α₀, η)`-slowly decreasing envelope satisfies `¬ Summable a`. -/
theorem not_summable (ha : IsSlowlyDecreasingEnvelope α₀ η a) : ¬ Summable a := by
  simpa using ha.not_summable_rpow_of_le ha.one_lt_eta.le

/-- If `k : ℕ → ℕ` grows by at most `1` per step (`k (j + 1) ≤ k j + 1`), then `∑ j, a (k j) ^ p`
diverges for every `0 ≤ p ≤ η` and every `(α₀, η)`-slowly decreasing envelope `a`. -/
theorem not_summable_rpow_comp_of_succ_le (ha : IsSlowlyDecreasingEnvelope α₀ η a) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ η) {k : ℕ → ℕ} (hk : ∀ j, k (j + 1) ≤ k j + 1) :
    ¬ Summable (fun j ↦ a (k j) ^ p) := by
  have hk_le : ∀ j, k j ≤ j + k 0 := by
    intro j; induction j with
    | zero => simp
    | succ j ih => have := hk j; omega
  intro hsum
  have hshift : Summable (fun j ↦ a (j + k 0) ^ p) :=
    Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (ha.nonneg _) _)
      (fun j ↦ Real.rpow_le_rpow (ha.nonneg _) (ha.antitone (hk_le j)) hp0) hsum
  exact ha.not_summable_rpow_of_le hp ((summable_nat_add_iff (k 0)).mp hshift)

/-- If `k : ℕ → ℕ` grows by at most `1` per step (`k (j + 1) ≤ k j + 1`), then `∑ j, a (k j)`
diverges for every `(α₀, η)`-slowly decreasing envelope `a`. -/
theorem not_summable_comp_of_succ_le (ha : IsSlowlyDecreasingEnvelope α₀ η a) {k : ℕ → ℕ}
    (hk : ∀ j, k (j + 1) ≤ k j + 1) : ¬ Summable (fun j ↦ a (k j)) := by
  simpa using ha.not_summable_rpow_comp_of_succ_le zero_le_one ha.one_lt_eta.le hk

end IsSlowlyDecreasingEnvelope

/-- Abstract Ulbrich--Ulbrich filter-envelope recurrence starting at iteration `0` with cap `ν`
and weights `w`: `k 0 = 0`, and at every `j`, `u (j + 1) ≤ max (R j) (convexWindowAvg 0 ν w u j)`
with either the feasibility branch (`R j = u j` and `k (j + 1) = k j`) or the filter branch
(`u j ≤ R j ≤ a (k j) ^ 2` and `k (j + 1) = k j + 1` iff `convexWindowAvg 0 ν w u j ≤ R j`). -/
def IsFilterEnvelopeRecurrence (ν : ℕ) (w : ℕ → ℕ → ℝ) (u a R : ℕ → ℝ) (k : ℕ → ℕ) :
    Prop :=
  k 0 = 0 ∧ ∀ j : ℕ,
    u (j + 1) ≤ max (R j) (convexWindowAvg 0 ν w u j) ∧
      ((R j = u j ∧ k (j + 1) = k j) ∨
        (u j ≤ R j ∧ R j ≤ a (k j) ^ 2 ∧
          k (j + 1) = if convexWindowAvg 0 ν w u j ≤ R j then k j + 1 else k j))

theorem isFilterEnvelopeRecurrence_def (ν : ℕ) (w : ℕ → ℕ → ℝ) (u a R : ℕ → ℝ)
    (k : ℕ → ℕ) :
    IsFilterEnvelopeRecurrence ν w u a R k ↔
      k 0 = 0 ∧ ∀ j : ℕ,
        u (j + 1) ≤ max (R j) (convexWindowAvg 0 ν w u j) ∧
          ((R j = u j ∧ k (j + 1) = k j) ∨
            (u j ≤ R j ∧ R j ≤ a (k j) ^ 2 ∧
              k (j + 1) = if convexWindowAvg 0 ν w u j ≤ R j then k j + 1 else k j)) := Iff.rfl

theorem isFilterEnvelopeRecurrence_iff {ν : ℕ} {w : ℕ → ℕ → ℝ}
    {u a R : ℕ → ℝ} {k : ℕ → ℕ} :
    IsFilterEnvelopeRecurrence ν w u a R k ↔
      k 0 = 0 ∧ ∀ j : ℕ,
        u (j + 1) ≤ max (R j) (convexWindowAvg 0 ν w u j) ∧
          ((R j = u j ∧ k (j + 1) = k j) ∨
            (u j ≤ R j ∧ R j ≤ a (k j) ^ 2 ∧
              k (j + 1) = if convexWindowAvg 0 ν w u j ≤ R j then k j + 1 else k j)) := Iff.rfl

namespace IsFilterEnvelopeRecurrence

variable {ν : ℕ} {w : ℕ → ℕ → ℝ} {u a R : ℕ → ℝ} {k : ℕ → ℕ}

theorem init_zero (hrec : IsFilterEnvelopeRecurrence ν w u a R k) : k 0 = 0 := hrec.1

theorem succ_le_max (hrec : IsFilterEnvelopeRecurrence ν w u a R k) (j : ℕ) :
    u (j + 1) ≤ max (R j) (convexWindowAvg 0 ν w u j) := (hrec.2 j).1

theorem branch (hrec : IsFilterEnvelopeRecurrence ν w u a R k) (j : ℕ) :
    (R j = u j ∧ k (j + 1) = k j) ∨
      (u j ≤ R j ∧ R j ≤ a (k j) ^ 2 ∧
        k (j + 1) = if convexWindowAvg 0 ν w u j ≤ R j then k j + 1 else k j) := (hrec.2 j).2

theorem le_ref (hrec : IsFilterEnvelopeRecurrence ν w u a R k) (j : ℕ) : u j ≤ R j := by
  rcases hrec.branch j with ⟨hR, -⟩ | ⟨huR, -, -⟩
  · exact hR.symm.le
  · exact huR

theorem counter_le_succ (hrec : IsFilterEnvelopeRecurrence ν w u a R k) (j : ℕ) :
    k j ≤ k (j + 1) := by
  rcases hrec.branch j with ⟨-, hk⟩ | ⟨-, -, hk⟩
  · omega
  · rw [hk]; split_ifs <;> omega

theorem counter_succ_le (hrec : IsFilterEnvelopeRecurrence ν w u a R k) (j : ℕ) :
    k (j + 1) ≤ k j + 1 := by
  rcases hrec.branch j with ⟨-, hk⟩ | ⟨-, -, hk⟩
  · omega
  · rw [hk]; split_ifs <;> omega

theorem monotone_counter (hrec : IsFilterEnvelopeRecurrence ν w u a R k) : Monotone k :=
  monotone_nat_of_le_succ hrec.counter_le_succ

theorem counter_le_self (hrec : IsFilterEnvelopeRecurrence ν w u a R k) (j : ℕ) :
    k j ≤ j := by
  induction j with
  | zero => simp [hrec.init_zero]
  | succ j ih => have := hrec.counter_succ_le j; omega

theorem of_counter_succ_eq (hrec : IsFilterEnvelopeRecurrence ν w u a R k) {j : ℕ}
    (hk : k (j + 1) = k j + 1) :
    u j ≤ R j ∧ R j ≤ a (k j) ^ 2 ∧ convexWindowAvg 0 ν w u j ≤ R j := by
  rcases hrec.branch j with ⟨-, hk0⟩ | ⟨huR, hRa, hk1⟩
  · omega
  · refine ⟨huR, hRa, ?_⟩
    by_contra hlt
    simp only [hlt, ↓reduceIte] at hk1
    omega

end IsFilterEnvelopeRecurrence

/-- Canonical power-law filter envelope `a₀ * (k + 1) ^ (-1/2)`. -/
noncomputable def powerEnvelope (a₀ : ℝ) (k : ℕ) : ℝ :=
  a₀ * ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ))

theorem powerEnvelope_def (a₀ : ℝ) (k : ℕ) :
    powerEnvelope a₀ k = a₀ * ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := rfl

@[simp, grind =] theorem powerEnvelope_apply (a₀ : ℝ) (k : ℕ) :
    powerEnvelope a₀ k = a₀ * ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := rfl

/-- Equivalence between `powerEnvelope a₀ k` and `a₀ / Real.sqrt (k + 1)`. -/
theorem powerEnvelope_eq_div_sqrt (a₀ : ℝ) (k : ℕ) :
    powerEnvelope a₀ k = a₀ / Real.sqrt ((k : ℝ) + 1) := by
  rw [powerEnvelope_def, Real.sqrt_eq_rpow, one_div, Real.rpow_neg (by positivity), div_eq_mul_inv]

theorem powerEnvelope_sq (a₀ : ℝ) (k : ℕ) :
    powerEnvelope a₀ k ^ 2 = a₀ ^ 2 / ((k : ℝ) + 1) := by
  rw [powerEnvelope_eq_div_sqrt, div_pow, Real.sq_sqrt (by positivity)]

private lemma rpow_neg_half_two_eq_one_div_sqrt_two :
    (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt 2 := by
  rw [Real.sqrt_eq_rpow, one_div, Real.rpow_neg (by positivity), inv_eq_one_div]

/-- For every `a₀ > 0` and every `η ∈ (4 / 3, 2]`, `powerEnvelope a₀` is a
`(1 / √2, η)`-slowly decreasing envelope. -/
theorem isSlowlyDecreasingEnvelope_powerEnvelope {a₀ η : ℝ} (ha₀ : 0 < a₀)
    (hη : η ∈ Set.Ioc (4 / 3 : ℝ) 2) :
    IsSlowlyDecreasingEnvelope (1 / Real.sqrt 2) η (powerEnvelope a₀) := by
  rcases hη with ⟨hη_gt, hη_le⟩
  have hsqrt2_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hsqrt2_pos : 0 < Real.sqrt 2 := zero_lt_one.trans hsqrt2_gt
  refine ⟨by positivity, (div_lt_one hsqrt2_pos).mpr hsqrt2_gt, hη_gt, by linarith,
    fun k ↦ ?_, fun k ↦ ?_, ?_, ?_⟩
  · rw [powerEnvelope_eq_div_sqrt]
    exact div_pos ha₀ (Real.sqrt_pos.mpr (by positivity))
  · rw [powerEnvelope_eq_div_sqrt, powerEnvelope_eq_div_sqrt, Nat.cast_add, Nat.cast_one]
    have hs1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hs2 : 0 < Real.sqrt ((k : ℝ) + 1 + 1) := Real.sqrt_pos.mpr (by positivity)
    have hdiv : (a₀ / Real.sqrt ((k : ℝ) + 1 + 1)) / (a₀ / Real.sqrt ((k : ℝ) + 1)) =
        Real.sqrt ((k : ℝ) + 1) / Real.sqrt ((k : ℝ) + 1 + 1) := by
      field_simp [ha₀.ne', hs1.ne', hs2.ne']
    rw [hdiv]
    refine ⟨?_, (div_lt_one hs2).mpr (Real.sqrt_lt_sqrt (by positivity) (by linarith))⟩
    rw [div_le_div_iff₀ hsqrt2_pos hs2, one_mul, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) k])
  · have hsqrt_top : Tendsto (fun k : ℕ ↦ Real.sqrt ((k : ℝ) + 1)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨Nat.ceil (max 0 b ^ 2), fun k hk ↦ ?_⟩
      calc
        b ≤ max 0 b := le_max_right 0 b
        _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left 0 b)).symm
        _ ≤ Real.sqrt ((k : ℝ) + 1) := by
          refine Real.sqrt_le_sqrt ?_
          have hceil : max 0 b ^ 2 ≤ (k : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast hk)
          linarith
    have hdiv_zero : Tendsto (fun k : ℕ ↦ a₀ / Real.sqrt ((k : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    exact hdiv_zero.congr fun k ↦ (powerEnvelope_eq_div_sqrt a₀ k).symm
  · intro hsum
    have ha₀_eta_pos : 0 < a₀ ^ η := Real.rpow_pos_of_pos ha₀ η
    have hharm : Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        (hsum.mul_left (a₀ ^ η)⁻¹)
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      have hrpow_eq : powerEnvelope a₀ k ^ η = a₀ ^ η * ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ) * η) := by
        rw [powerEnvelope_def, Real.mul_rpow ha₀.le (Real.rpow_nonneg hk0 _), ← Real.rpow_mul hk0]
      rw [hrpow_eq, inv_mul_cancel_left₀ ha₀_eta_pos.ne', ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
    have hharm0 : Summable (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
      rw [← summable_nat_add_iff 1]
      simpa [Nat.cast_add, Nat.cast_one] using hharm
    exact Real.not_summable_natCast_inv hharm0

/-- Variant of `isSlowlyDecreasingEnvelope_powerEnvelope` with `α₀ = 2 ^ (-1/2)`. -/
theorem isSlowlyDecreasingEnvelope_powerEnvelope_rpow {a₀ η : ℝ} (ha₀ : 0 < a₀)
    (hη : η ∈ Set.Ioc (4 / 3 : ℝ) 2) :
    IsSlowlyDecreasingEnvelope ((2 : ℝ) ^ (-(1 / 2 : ℝ))) η (powerEnvelope a₀) := by
  rw [rpow_neg_half_two_eq_one_div_sqrt_two]
  exact isSlowlyDecreasingEnvelope_powerEnvelope ha₀ hη

/-- Canonical `η = 2` specialization: `powerEnvelope a₀` is a `(1 / √2, 2)`-slowly decreasing
envelope for every `a₀ > 0`. -/
theorem isSlowlyDecreasingEnvelope_powerEnvelope_two {a₀ : ℝ} (ha₀ : 0 < a₀) :
    IsSlowlyDecreasingEnvelope (1 / Real.sqrt 2) 2 (powerEnvelope a₀) :=
  isSlowlyDecreasingEnvelope_powerEnvelope ha₀ ⟨by norm_num, le_rfl⟩

/-! ### Filter-counter permanent trapping and vanishing under infinitely many relaxed activations -/

/-- **Permanent trapping after a filter increment**: if `k (j + 1) = k j + 1` at iteration `j`,
then `u j' ≤ a (k j) ^ 2 / μ` holds for all `j' ≥ j + 1 - ν` (including the backward window at `j`
and the entire future tail `j' ≥ j`). -/
theorem le_div_of_counter_succ_eq
    {ν : ℕ} {μ : ℝ} {w : ℕ → ℕ → ℝ} {u a R : ℕ → ℝ} {k : ℕ → ℕ}
    (hw : IsConvexWindowSchedule 0 ν μ w) (hrec : IsFilterEnvelopeRecurrence ν w u a R k)
    (hu : ∀ l, 0 ≤ u l) (ha_nonneg : ∀ m, 0 ≤ a m) (ha_anti : Antitone a)
    {j : ℕ} (hk : k (j + 1) = k j + 1) {j' : ℕ} (hj' : j + 1 - ν ≤ j') :
    u j' ≤ a (k j) ^ 2 / μ := by
  set B := a (k j) ^ 2 / μ
  have ha_sq_le_B : a (k j) ^ 2 ≤ B :=
    (le_div_iff₀ hw.mu_pos).mpr (mul_le_of_le_one_right (sq_nonneg _) hw.mu_le_one)
  have hall : ∀ m : ℕ, ∀ l, j + 1 - ν ≤ l → l ≤ j + m → u l ≤ B := by
    intro m
    induction m with
    | zero =>
      intro l hl₁ hl₂
      rw [Nat.add_zero] at hl₂
      rcases hrec.of_counter_succ_eq hk with ⟨-, hRa, havgR⟩
      have hmem : l ∈ Finset.Icc (max 0 (j + 1 - ν)) j :=
        Finset.mem_Icc.mpr ⟨by simpa using hl₁, hl₂⟩
      have hmul : μ * u l ≤ a (k j) ^ 2 :=
        (mul_le_convexWindowAvg hw hu (Nat.zero_le j) hmem).trans (havgR.trans hRa)
      exact (le_div_iff₀ hw.mu_pos).mpr (by linarith)
    | succ m ih =>
      intro l hl₁ hl₂
      by_cases hlt : l ≤ j + m
      · exact ih l hl₁ hlt
      · rw [show l = j + m + 1 by omega]
        set s := j + m
        have havg_le : convexWindowAvg 0 ν w u s ≤ B := by
          refine convexWindowAvg_le_of_forall_le hw (Nat.zero_le s) fun r hr ↦ ?_
          rw [Finset.mem_Icc] at hr; exact ih r (by omega) hr.2
        have hR_le : R s ≤ B := by
          rcases hrec.branch s with ⟨hRu, -⟩ | ⟨-, hRa, -⟩
          · rw [hRu]; have := hw.one_le_cap; exact ih s (by omega) le_rfl
          · have ha_le : a (k s) ≤ a (k j) := ha_anti (hrec.monotone_counter (Nat.le_add_right j m))
            have hsq_le : a (k s) ^ 2 ≤ a (k j) ^ 2 :=
              sq_le_sq' (by linarith [ha_nonneg (k s), ha_nonneg (k j)]) ha_le
            exact hRa.trans (hsq_le.trans ha_sq_le_B)
        exact (hrec.succ_le_max s).trans (max_le hR_le havg_le)
  exact hall (j' - j) j' hj' (by omega)

/-- Square-root form of `le_div_of_counter_succ_eq`: if `k (j + 1) = k j + 1`, then
`Real.sqrt (u j') ≤ a (k j) / Real.sqrt μ` for all `j' ≥ j + 1 - ν`. -/
theorem sqrt_le_div_of_counter_succ_eq
    {ν : ℕ} {μ : ℝ} {w : ℕ → ℕ → ℝ} {u a R : ℕ → ℝ} {k : ℕ → ℕ}
    (hw : IsConvexWindowSchedule 0 ν μ w) (hrec : IsFilterEnvelopeRecurrence ν w u a R k)
    (hu : ∀ l, 0 ≤ u l) (ha_nonneg : ∀ m, 0 ≤ a m) (ha_anti : Antitone a)
    {j : ℕ} (hk : k (j + 1) = k j + 1) {j' : ℕ} (hj' : j + 1 - ν ≤ j') :
    Real.sqrt (u j') ≤ a (k j) / Real.sqrt μ := by
  calc
    Real.sqrt (u j') ≤ Real.sqrt (a (k j) ^ 2 / μ) :=
      Real.sqrt_le_sqrt (le_div_of_counter_succ_eq hw hrec hu ha_nonneg ha_anti hk hj')
    _ = a (k j) / Real.sqrt μ := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (ha_nonneg (k j))]

private lemma exists_last_increment {k : ℕ → ℕ} (hk0 : k 0 = 0)
    (hle : ∀ t, k t ≤ k (t + 1)) (hstep : ∀ t, k (t + 1) ≤ k t + 1) {j : ℕ} (hj : 1 ≤ k j) :
    ∃ jStar < j, k (jStar + 1) = k jStar + 1 ∧ k jStar + 1 = k j := by
  induction j with
  | zero => omega
  | succ t ih =>
    have := hle t; have := hstep t
    by_cases heq : k (t + 1) = k t + 1
    · exact ⟨t, Nat.lt_succ_self t, heq, heq.symm⟩
    · have hkt_eq : k (t + 1) = k t := by omega
      rcases ih (by omega) with ⟨jStar, hjlt, hinc, hval⟩
      exact ⟨jStar, Nat.lt_succ_of_lt hjlt, hinc, hval.trans hkt_eq.symm⟩

/-- **Bound at positive counter values**: whenever `1 ≤ k j`, `u j ≤ a (k j) ^ 2 / (μ * α₀ ^ 2)`. -/
theorem le_div_mul_sq_of_one_le_counter
    {ν : ℕ} {μ α₀ : ℝ} {w : ℕ → ℕ → ℝ} {u a R : ℕ → ℝ} {k : ℕ → ℕ}
    (hw : IsConvexWindowSchedule 0 ν μ w) (hrec : IsFilterEnvelopeRecurrence ν w u a R k)
    (hu : ∀ l, 0 ≤ u l) (hα₀ : 0 < α₀) (ha_pos : ∀ m, 0 < a m)
    (ha_ratio : ∀ m, α₀ ≤ a (m + 1) / a m ∧ a (m + 1) / a m < 1) {j : ℕ} (hk : 1 ≤ k j) :
    u j ≤ a (k j) ^ 2 / (μ * α₀ ^ 2) := by
  have ha_anti : Antitone a :=
    (strictAnti_nat_of_succ_lt fun m ↦ (div_lt_one (ha_pos m)).mp (ha_ratio m).2).antitone
  rcases exists_last_increment hrec.init_zero hrec.counter_le_succ hrec.counter_succ_le hk with
    ⟨jStar, hjlt, hinc, hval⟩
  have huj : u j ≤ a (k jStar) ^ 2 / μ :=
    le_div_of_counter_succ_eq hw hrec hu (fun m ↦ (ha_pos m).le) ha_anti hinc (by omega)
  have hstep_a : α₀ * a (k jStar) ≤ a (k j) := by
    rw [← hval]; exact (le_div_iff₀ (ha_pos (k jStar))).mp (ha_ratio (k jStar)).1
  have ha_prev : a (k jStar) ≤ a (k j) / α₀ := (le_div_iff₀ hα₀).mpr (by linarith)
  have hsq : a (k jStar) ^ 2 ≤ (a (k j) / α₀) ^ 2 :=
    sq_le_sq' (by linarith [(ha_pos (k jStar)).le, div_pos (ha_pos (k j)) hα₀]) ha_prev
  calc
    u j ≤ a (k jStar) ^ 2 / μ := huj
    _ ≤ (a (k j) / α₀) ^ 2 / μ := div_le_div_of_nonneg_right hsq hw.mu_nonneg
    _ = a (k j) ^ 2 / (μ * α₀ ^ 2) := by rw [div_pow, div_div, mul_comm (α₀ ^ 2) μ]

/-- Square-root bound at positive counter values: whenever `1 ≤ k j`,
`Real.sqrt (u j) ≤ a (k j) / (Real.sqrt μ * α₀)`. -/
theorem sqrt_le_div_mul_of_one_le_counter
    {ν : ℕ} {μ α₀ : ℝ} {w : ℕ → ℕ → ℝ} {u a R : ℕ → ℝ} {k : ℕ → ℕ}
    (hw : IsConvexWindowSchedule 0 ν μ w) (hrec : IsFilterEnvelopeRecurrence ν w u a R k)
    (hu : ∀ l, 0 ≤ u l) (hα₀ : 0 < α₀) (ha_pos : ∀ m, 0 < a m)
    (ha_ratio : ∀ m, α₀ ≤ a (m + 1) / a m ∧ a (m + 1) / a m < 1) {j : ℕ} (hk : 1 ≤ k j) :
    Real.sqrt (u j) ≤ a (k j) / (Real.sqrt μ * α₀) := by
  calc
    Real.sqrt (u j) ≤ Real.sqrt (a (k j) ^ 2 / (μ * α₀ ^ 2)) :=
      Real.sqrt_le_sqrt (le_div_mul_sq_of_one_le_counter hw hrec hu hα₀ ha_pos ha_ratio hk)
    _ = a (k j) / (Real.sqrt μ * α₀) := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (ha_pos (k j)).le,
        Real.sqrt_mul hw.mu_nonneg, Real.sqrt_sq hα₀.le]

/-- Whenever the relaxed filter reference `max (R j) (convexWindowAvg 0 ν w u j)` differs from the
standard nonmonotone reference `max (u j) (convexWindowAvg 0 ν w u j)`, the filter counter
increments (`k (j + 1) = k j + 1`). -/
theorem counter_succ_eq_of_max_ne
    {ν : ℕ} {w : ℕ → ℕ → ℝ} {u a R : ℕ → ℝ} {k : ℕ → ℕ}
    (hrec : IsFilterEnvelopeRecurrence ν w u a R k) {j : ℕ}
    (hne : max (R j) (convexWindowAvg 0 ν w u j) ≠ max (u j) (convexWindowAvg 0 ν w u j)) :
    k (j + 1) = k j + 1 := by
  rcases hrec.branch j with ⟨hRu, -⟩ | ⟨huR, -, hk⟩
  · exact absurd (by rw [hRu]) hne
  · rw [hk]
    split_ifs with hge
    · rfl
    · have hlt : R j < convexWindowAvg 0 ν w u j := lt_of_not_ge hge
      exact absurd (by rw [max_eq_right hlt.le, max_eq_right (huR.trans hlt.le)]) hne

/-- Infinitely many iterations where `max (R j) (convexWindowAvg 0 ν w u j)` differs from
`max (u j) (convexWindowAvg 0 ν w u j)` force `k j → ∞`. -/
theorem tendsto_counter_atTop_of_infinite_relaxed
    {ν : ℕ} {w : ℕ → ℕ → ℝ} {u a R : ℕ → ℝ} {k : ℕ → ℕ}
    (hrec : IsFilterEnvelopeRecurrence ν w u a R k)
    (hinf : {j : ℕ | max (R j) (convexWindowAvg 0 ν w u j) ≠
      max (u j) (convexWindowAvg 0 ν w u j)}.Infinite) :
    Tendsto k atTop atTop := by
  have hS : {j : ℕ | k (j + 1) = k j + 1}.Infinite :=
    hinf.mono fun _ hj ↦ counter_succ_eq_of_max_ne hrec hj
  have hunbounded : ∀ m : ℕ, ∃ J : ℕ, m ≤ k J := by
    intro m
    induction m with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ m ih =>
      rcases ih with ⟨J, hJ⟩
      rcases hS.exists_gt J with ⟨j, hjS, hgt⟩
      have hmono : k J ≤ k j := hrec.monotone_counter hgt.le
      rw [Set.mem_ofPred_eq] at hjS
      exact ⟨j + 1, by omega⟩
  rw [tendsto_atTop_atTop]
  intro m
  rcases hunbounded m with ⟨J, hJ⟩
  exact ⟨J, fun n hn ↦ hJ.trans (hrec.monotone_counter hn)⟩

/-- **Vanishing under infinitely many relaxed filter activations**: if the relaxed filter reference
differs from the standard nonmonotone reference infinitely often, then `u j → 0`. -/
theorem tendsto_zero_of_infinite_relaxed
    {ν : ℕ} {μ α₀ : ℝ} {w : ℕ → ℕ → ℝ} {u a R : ℕ → ℝ} {k : ℕ → ℕ}
    (hw : IsConvexWindowSchedule 0 ν μ w) (hrec : IsFilterEnvelopeRecurrence ν w u a R k)
    (hu : ∀ l, 0 ≤ u l) (hα₀ : 0 < α₀) (ha_pos : ∀ m, 0 < a m)
    (ha_ratio : ∀ m, α₀ ≤ a (m + 1) / a m ∧ a (m + 1) / a m < 1)
    (ha_zero : Tendsto a atTop (nhds 0))
    (hinf : {j : ℕ | max (R j) (convexWindowAvg 0 ν w u j) ≠
      max (u j) (convexWindowAvg 0 ν w u j)}.Infinite) :
    Tendsto u atTop (nhds 0) := by
  have htk : Tendsto k atTop atTop := tendsto_counter_atTop_of_infinite_relaxed hrec hinf
  have hev1 : ∀ᶠ j in atTop, 1 ≤ k j := htk.eventually_ge_atTop 1
  have hta : Tendsto (fun j ↦ a (k j)) atTop (nhds 0) := ha_zero.comp htk
  have htupper : Tendsto (fun j ↦ a (k j) ^ 2 / (μ * α₀ ^ 2)) atTop (nhds 0) := by
    simpa using (hta.pow 2).div_const (μ * α₀ ^ 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htupper
    (Eventually.of_forall hu)
    (hev1.mono fun j hj ↦ le_div_mul_sq_of_one_le_counter hw hrec hu hα₀ ha_pos ha_ratio hj)

/-- Square-root corollary of `tendsto_zero_of_infinite_relaxed`: `Real.sqrt (u j) → 0`. -/
theorem tendsto_sqrt_zero_of_infinite_relaxed
    {ν : ℕ} {μ α₀ : ℝ} {w : ℕ → ℕ → ℝ} {u a R : ℕ → ℝ} {k : ℕ → ℕ}
    (hw : IsConvexWindowSchedule 0 ν μ w) (hrec : IsFilterEnvelopeRecurrence ν w u a R k)
    (hu : ∀ l, 0 ≤ u l) (hα₀ : 0 < α₀) (ha_pos : ∀ m, 0 < a m)
    (ha_ratio : ∀ m, α₀ ≤ a (m + 1) / a m ∧ a (m + 1) / a m < 1)
    (ha_zero : Tendsto a atTop (nhds 0))
    (hinf : {j : ℕ | max (R j) (convexWindowAvg 0 ν w u j) ≠
      max (u j) (convexWindowAvg 0 ν w u j)}.Infinite) :
    Tendsto (fun j ↦ Real.sqrt (u j)) atTop (nhds 0) := by
  have htu := tendsto_zero_of_infinite_relaxed hw hrec hu hα₀ ha_pos ha_ratio ha_zero hinf
  have hcomp := (Real.continuous_sqrt.tendsto 0).comp htu
  rwa [Real.sqrt_zero] at hcomp

/-- Convenience specialization of `tendsto_zero_of_infinite_relaxed` for any
`(α₀, η)`-slowly decreasing envelope `a`. -/
theorem IsSlowlyDecreasingEnvelope.tendsto_zero_of_infinite_relaxed
    {ν : ℕ} {μ α₀ η : ℝ} {w : ℕ → ℕ → ℝ} {u a R : ℕ → ℝ} {k : ℕ → ℕ}
    (ha : IsSlowlyDecreasingEnvelope α₀ η a) (hw : IsConvexWindowSchedule 0 ν μ w)
    (hrec : IsFilterEnvelopeRecurrence ν w u a R k) (hu : ∀ l, 0 ≤ u l)
    (hinf : {j : ℕ | max (R j) (convexWindowAvg 0 ν w u j) ≠
      max (u j) (convexWindowAvg 0 ν w u j)}.Infinite) :
    Tendsto u atTop (nhds 0) :=
  Optimization.tendsto_zero_of_infinite_relaxed hw hrec hu ha.alpha_pos ha.pos ha.ratio_bounds
    ha.tendsto_zero hinf

/-! ### Non-vacuity and sharpness witnesses -/

/-- A purely monotone weight schedule (`1` at offset `0`, `0` elsewhere) fails
`IsConvexWindowSchedule 0 2 μ` for every `μ`, separating genuine `ν ≥ 2` convex-window schedules
from monotone weights. -/
theorem not_isConvexWindowSchedule_concentrated_two (μ : ℝ) :
    ¬ IsConvexWindowSchedule 0 2 μ (fun _ k ↦ if k = 0 then 1 else 0) := by
  intro hw
  have hle := hw.le_weight (j := 1) (k := 1) (Nat.zero_le 1) (by simp [windowOffsetBound_def])
  simp only [one_ne_zero, ↓reduceIte] at hle
  linarith [hw.mu_pos]

/-- Positive and negative `[Nontrivial]` separation witness for `IsConvexWindowSchedule`. -/
theorem exists_isConvexWindowSchedule_separation :
    ∃ w₁ w₂ : ℕ → ℕ → ℝ, Nontrivial (ℕ → ℕ → ℝ) ∧
      IsConvexWindowSchedule 0 2 (1 / 2) w₁ ∧ ¬ IsConvexWindowSchedule 0 2 (1 / 2) w₂ := by
  refine ⟨uniformWindowSchedule 0 2, fun _ k ↦ if k = 0 then 1 else 0, inferInstance, ?_,
    not_isConvexWindowSchedule_concentrated_two (1 / 2)⟩
  simpa using isConvexWindowSchedule_uniformWindowSchedule 0 (by omega : 1 ≤ 2)

/-- The geometric sequence `(1 / 2) ^ k` is positive, strictly contracting with constant ratio
`1 / 2`, and vanishes at infinity, yet fails `IsSlowlyDecreasingEnvelope α₀ η` for all `α₀, η`
because its `η`-power series converges. -/
theorem not_isSlowlyDecreasingEnvelope_geometric_half (α₀ η : ℝ) :
    ¬ IsSlowlyDecreasingEnvelope α₀ η (fun k : ℕ ↦ ((1 / 2 : ℝ)) ^ k) := by
  intro ha
  have hr_nonneg : 0 ≤ (1 / 2 : ℝ) ^ η := Real.rpow_nonneg (by norm_num) η
  have hr_lt : (1 / 2 : ℝ) ^ η < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha.eta_pos
  have hsum : Summable (fun k : ℕ ↦ (((1 / 2 : ℝ)) ^ k) ^ η) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt).congr fun k ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
  exact ha.not_summable_rpow hsum

/-- Positive and negative `[Nontrivial]` separation witness for `IsSlowlyDecreasingEnvelope`. -/
theorem exists_isSlowlyDecreasingEnvelope_separation :
    ∃ a₁ a₂ : ℕ → ℝ, Nontrivial (ℕ → ℝ) ∧
      IsSlowlyDecreasingEnvelope (1 / Real.sqrt 2) 2 a₁ ∧
      ¬ IsSlowlyDecreasingEnvelope (1 / Real.sqrt 2) 2 a₂ :=
  ⟨powerEnvelope 1, fun k ↦ ((1 / 2 : ℝ)) ^ k, inferInstance,
    isSlowlyDecreasingEnvelope_powerEnvelope_two zero_lt_one,
    not_isSlowlyDecreasingEnvelope_geometric_half _ _⟩

/-- Active non-vacuity witness for `IsFilterEnvelopeRecurrence` and the infinite
relaxed-activation regime: `u j = 1 / (j + 2)`, `R j = 1 / (j + 1)`, `a = powerEnvelope 1`, and
`k = id` under `uniformWindowSchedule 0 2` satisfy the recurrence and activate the relaxed filter
branch at every iteration. -/
theorem exists_isFilterEnvelopeRecurrence_active_witness :
    ∃ (u R : ℕ → ℝ) (k : ℕ → ℕ),
      Nontrivial (ℕ → ℝ) ∧ (∀ j, 0 < u j) ∧
      IsFilterEnvelopeRecurrence 2 (uniformWindowSchedule 0 2) u (powerEnvelope 1) R k ∧
      {j : ℕ | max (R j) (convexWindowAvg 0 2 (uniformWindowSchedule 0 2) u j) ≠
        max (u j) (convexWindowAvg 0 2 (uniformWindowSchedule 0 2) u j)}.Infinite ∧
      Tendsto u atTop (nhds 0) := by
  let u : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2)
  let R : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1)
  have hw : IsConvexWindowSchedule 0 2 (1 / 2) (uniformWindowSchedule 0 2) := by
    simpa using isConvexWindowSchedule_uniformWindowSchedule 0 (by omega : 1 ≤ 2)
  have hu_pos : ∀ j, 0 < u j := fun j ↦ by dsimp only [u]; positivity
  have hu_lt_R : ∀ j, u j < R j := fun j ↦ by
    dsimp only [u, R]; exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have havg_lt_R : ∀ j, convexWindowAvg 0 2 (uniformWindowSchedule 0 2) u j < R j := by
    intro j
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [convexWindowAvg_self, uniformWindowSchedule_apply, windowOffsetBound_self,
        Nat.cast_zero, zero_add, div_one, one_mul, u, R]
      norm_num
    · have hm : windowOffsetBound 0 2 j = 1 := by rw [windowOffsetBound_def]; omega
      have hIic : Finset.Iic (1 : ℕ) = {0, 1} := by decide
      rw [convexWindowAvg_def, hm, hIic, Finset.sum_pair zero_ne_one]
      simp only [uniformWindowSchedule_apply, hm, Nat.cast_one, Nat.sub_zero]
      have hj1 : ((j - 1 : ℕ) : ℝ) + 2 = (j : ℝ) + 1 := by
        have : 1 ≤ j := by omega
        push_cast [this]; ring
      dsimp only [u, R]; rw [hj1]
      linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < (j : ℝ) + 1)
        (by linarith : (j : ℝ) + 1 < (j : ℝ) + 2)]
  have hrec : IsFilterEnvelopeRecurrence 2 (uniformWindowSchedule 0 2) u
      (powerEnvelope 1) R id := by
    refine ⟨rfl, fun j ↦ ⟨?_, Or.inr ⟨(hu_lt_R j).le, ?_, ?_⟩⟩⟩
    · rw [max_eq_left (havg_lt_R j).le]; dsimp only [u, R]; push_cast
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · rw [powerEnvelope_sq]; dsimp only [R, id]; norm_num
    · have hle := (havg_lt_R j).le; simp [hle]
  have hinf : {j : ℕ | max (R j) (convexWindowAvg 0 2 (uniformWindowSchedule 0 2) u j) ≠
      max (u j) (convexWindowAvg 0 2 (uniformWindowSchedule 0 2) u j)}.Infinite := by
    refine Set.infinite_univ.mono fun j _ ↦ ?_
    rw [Set.mem_ofPred_eq, max_eq_left (havg_lt_R j).le]
    exact (max_lt (hu_lt_R j) (havg_lt_R j)).ne'
  have ha := isSlowlyDecreasingEnvelope_powerEnvelope_two zero_lt_one
  exact ⟨u, R, id, inferInstance, hu_pos, hrec, hinf,
    ha.tendsto_zero_of_infinite_relaxed hw hrec (fun l ↦ (hu_pos l).le) hinf⟩

/-- Positive and negative `[Nontrivial]` separation witness for
`IsFilterEnvelopeRecurrence` (together with sharpness of infinite relaxed activations: the
constant trajectory `u = R = 1`, `k = 0` satisfies the recurrence via the feasibility branch with
empty relaxed-activation set and does not converge to `0`). -/
theorem exists_isFilterEnvelopeRecurrence_separation :
    ∃ (u₁ u₂ : ℕ → ℝ),
      Nontrivial (ℕ → ℝ) ∧
      IsFilterEnvelopeRecurrence 2 (uniformWindowSchedule 0 2) u₁ (powerEnvelope 1) u₁
        (fun _ ↦ 0) ∧
      ¬ Tendsto u₁ atTop (nhds 0) ∧
      ¬ IsFilterEnvelopeRecurrence 2 (uniformWindowSchedule 0 2) u₂ (powerEnvelope 1) u₂
        (fun _ ↦ 0) := by
  have hw : IsConvexWindowSchedule 0 2 (1 / 2) (uniformWindowSchedule 0 2) := by
    simpa using isConvexWindowSchedule_uniformWindowSchedule 0 (by omega : 1 ≤ 2)
  refine ⟨fun _ ↦ 1, fun j ↦ (j : ℝ) + 1, inferInstance, ?_, ?_, ?_⟩
  · refine ⟨rfl, fun j ↦ ⟨?_, Or.inl ⟨rfl, rfl⟩⟩⟩
    rw [convexWindowAvg_const hw 1 (Nat.zero_le j), max_self]
  · intro ht
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht
    norm_num at h10
  · intro hbad
    have hstep := hbad.succ_le_max 0
    rw [convexWindowAvg_self, uniformWindowSchedule_apply, windowOffsetBound_self] at hstep
    norm_num at hstep

end Optimization
