/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Poincaré's Theorem for Second-Order Difference Equations

This module develops the asymptotic ratio theory of second-order linear difference equations of
Poincaré type over arbitrary normed fields `K`, together with backward nonvanishing criteria, real
sign-definiteness for positive distinct characteristic roots, and concrete non-vacuity and
sharpness witnesses.

A second-order difference equation `u (n + 1) = β n * u n - γ n * u (n - 1)` is of *Poincaré
type* with limiting coefficients `(b, c)` (`LinearRecurrence.IsPoincareTypeTwo β γ b c`) when
`β n → b` and `γ n → c` as `n → ∞`. When the limiting characteristic polynomial
`X ^ 2 - b * X + c` has roots `lam₁, lam₂ : K` of distinct norms `‖lam₁‖ < ‖lam₂‖`, Poincaré's
theorem (`LinearRecurrence.tendsto_div_of_isPoincareTypeTwo`) shows that every solution `u` either
vanishes eventually or is eventually nonzero with `u (n + 1) / u n → lam` for some
`lam ∈ {lam₁, lam₂}`.

## Main declarations

* `LinearRecurrence.IsPoincareTypeTwo`, `LinearRecurrence.isPoincareTypeTwo_def`,
  `LinearRecurrence.isPoincareTypeTwo_iff`, `LinearRecurrence.IsPoincareTypeTwo.tendsto_fst`,
  `LinearRecurrence.IsPoincareTypeTwo.tendsto_snd`, `LinearRecurrence.isPoincareTypeTwo_const`,
  `LinearRecurrence.IsPoincareTypeTwo.shift`: Poincaré-type convergence predicate for second-order
  difference equations.
* `LinearRecurrence.forall_eq_zero_of_eventually_eq_zero`,
  `LinearRecurrence.not_eventually_eq_zero_of_nontrivial`: backward propagation of vanishing under
  `∀ n, 1 ≤ n → γ n ≠ 0` over an integral domain.
* `LinearRecurrence.tendsto_div_of_isPoincareTypeTwo`: Poincaré's second-order theorem over an
  arbitrary normed field `K` (without assuming `lam₁ ≠ 0` or `γ n ≠ 0`).
* `LinearRecurrence.tendsto_div_of_isPoincareTypeTwo_of_nontrivial`,
  `LinearRecurrence.eventually_ne_zero_of_nontrivial`: nontriviality corollaries when
  `∀ n, 1 ≤ n → γ n ≠ 0`.
* `LinearRecurrence.tendsto_div_real_of_isPoincareTypeTwo`,
  `LinearRecurrence.isEventuallySignDefinite_of_isPoincareTypeTwo`: real positive distinct-root
  ratio convergence and eventual sign-definiteness.
* `LinearRecurrence.poincare_witness_zero_root`,
  `LinearRecurrence.poincare_witness_zero_coeff_eventually_zero`,
  `LinearRecurrence.poincare_witness_nonconst_positive`,
  `LinearRecurrence.poincare_witness_equal_moduli_real`,
  `LinearRecurrence.poincare_witness_equal_moduli_complex`: non-vacuity and sharpness witnesses.
-/

@[expose] public section

open Filter Topology

namespace LinearRecurrence

/-! ### 1. Poincaré-type second-order difference equations -/

section TopologicalSpace

variable {K : Type*} [TopologicalSpace K]

/-- A second-order difference equation `u (n + 1) = β n * u n - γ n * u (n - 1)` is of
*Poincaré type* with limiting coefficients `(b, c)` if `β n → b` and `γ n → c` as `n → ∞`. -/
def IsPoincareTypeTwo (β γ : ℕ → K) (b c : K) : Prop :=
  Filter.Tendsto β Filter.atTop (𝓝 b) ∧ Filter.Tendsto γ Filter.atTop (𝓝 c)

/-- Definitional unfolding of `LinearRecurrence.IsPoincareTypeTwo`. -/
theorem isPoincareTypeTwo_def (β γ : ℕ → K) (b c : K) :
    IsPoincareTypeTwo β γ b c =
      (Filter.Tendsto β Filter.atTop (𝓝 b) ∧ Filter.Tendsto γ Filter.atTop (𝓝 c)) :=
  rfl

/-- Characterization of `LinearRecurrence.IsPoincareTypeTwo`. -/
@[simp, grind =]
theorem isPoincareTypeTwo_iff (β γ : ℕ → K) (b c : K) :
    IsPoincareTypeTwo β γ b c ↔
      Filter.Tendsto β Filter.atTop (𝓝 b) ∧ Filter.Tendsto γ Filter.atTop (𝓝 c) :=
  Iff.rfl

/-- The first coefficient sequence `β` of a Poincaré-type equation converges to `b`. -/
theorem IsPoincareTypeTwo.tendsto_fst {β γ : ℕ → K} {b c : K}
    (h : IsPoincareTypeTwo β γ b c) :
    Filter.Tendsto β Filter.atTop (𝓝 b) :=
  h.1

/-- The second coefficient sequence `γ` of a Poincaré-type equation converges to `c`. -/
theorem IsPoincareTypeTwo.tendsto_snd {β γ : ℕ → K} {b c : K}
    (h : IsPoincareTypeTwo β γ b c) :
    Filter.Tendsto γ Filter.atTop (𝓝 c) :=
  h.2

/-- Constant coefficient sequences `(fun _ ↦ b)` and `(fun _ ↦ c)` form a Poincaré-type
difference equation with limits `(b, c)`. -/
theorem isPoincareTypeTwo_const (b c : K) :
    IsPoincareTypeTwo (fun _ ↦ b) (fun _ ↦ c) b c :=
  ⟨tendsto_const_nhds, tendsto_const_nhds⟩

/-- Shifting both coefficient sequences of a Poincaré-type equation by `k` preserves the limits. -/
theorem IsPoincareTypeTwo.shift {β γ : ℕ → K} {b c : K}
    (h : IsPoincareTypeTwo β γ b c) (k : ℕ) :
    IsPoincareTypeTwo (fun n ↦ β (n + k)) (fun n ↦ γ (n + k)) b c :=
  ⟨(Filter.tendsto_add_atTop_iff_nat k).mpr h.1, (Filter.tendsto_add_atTop_iff_nat k).mpr h.2⟩

end TopologicalSpace

/-! ### 2. Backward nonvanishing for three-term recurrences -/

section Domain

variable {K : Type*} [Ring K] [IsDomain K]

/-- If `u : ℕ → K` solves `u (n + 1) = β n * u n - γ n * u (n - 1)` with `γ n ≠ 0` for all
`1 ≤ n`, and `u` vanishes eventually, then `u` is identically zero. -/
theorem forall_eq_zero_of_eventually_eq_zero {β γ u : ℕ → K}
    (hu : ∀ n : ℕ, 1 ≤ n → u (n + 1) = β n * u n - γ n * u (n - 1))
    (hγ : ∀ n : ℕ, 1 ≤ n → γ n ≠ 0) (hev : ∀ᶠ n in Filter.atTop, u n = 0) :
    ∀ n : ℕ, u n = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  suffices h : ∀ M : ℕ, (∀ n ≥ M, u n = 0) → ∀ n : ℕ, u n = 0 from h N hN
  intro M
  induction M with
  | zero => exact fun h0 n ↦ h0 n (Nat.zero_le n)
  | succ M ih =>
    intro hM
    refine ih fun n hn ↦ ?_
    rcases eq_or_lt_of_le hn with rfl | hgt
    · have hrec := hu (M + 1) (Nat.succ_pos M)
      have h1 : u (M + 1) = 0 := hM (M + 1) le_rfl
      have h2 : u (M + 2) = 0 := hM (M + 2) (Nat.le_succ (M + 1))
      rw [h2, h1, mul_zero, zero_sub, Nat.add_sub_cancel] at hrec
      have hmul : γ (M + 1) * u M = 0 := neg_eq_zero.mp hrec.symm
      exact (mul_eq_zero.mp hmul).resolve_left (hγ (M + 1) (Nat.succ_pos M))
    · exact hM n hgt

/-- If `u : ℕ → K` is a nontrivial solution of `u (n + 1) = β n * u n - γ n * u (n - 1)` with
`γ n ≠ 0` for all `1 ≤ n`, then `u` cannot vanish eventually. -/
theorem not_eventually_eq_zero_of_nontrivial {β γ u : ℕ → K}
    (hu : ∀ n : ℕ, 1 ≤ n → u (n + 1) = β n * u n - γ n * u (n - 1))
    (hγ : ∀ n : ℕ, 1 ≤ n → γ n ≠ 0) (hne : ∃ n : ℕ, u n ≠ 0) :
    ¬ ∀ᶠ n in Filter.atTop, u n = 0 := by
  intro hev
  obtain ⟨n, hn⟩ := hne
  exact hn (forall_eq_zero_of_eventually_eq_zero hu hγ hev n)

end Domain

/-! ### 3. Poincaré's second-order theorem over a normed field -/

section NormedField

private lemma one_sub_mul_geom_sum_le_one {θ : ℝ} (hθ0 : 0 ≤ θ) (k : ℕ) :
    (1 - θ) * ∑ i ∈ Finset.range k, θ ^ i ≤ 1 := by
  have hpow := pow_nonneg hθ0 k
  have hid : (1 - θ) * ∑ i ∈ Finset.range k, θ ^ i = 1 - θ ^ k := by
    rw [mul_comm, geom_sum_mul_neg]
  linarith

private lemma one_add_mul_geom_sum (θ : ℝ) (k : ℕ) :
    1 + θ * ∑ i ∈ Finset.range k, θ ^ i = ∑ i ∈ Finset.range (k + 1), θ ^ i := by
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_succ']

private lemma tendsto_zero_of_le_mul_add {s ε : ℕ → ℝ} {θ : ℝ} {N : ℕ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hs0 : ∀ n ≥ N, 0 ≤ s n)
    (hstep : ∀ n ≥ N, s (n + 1) ≤ θ * s n + ε n) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto s atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hδ : 0 < (1 - θ) * η / 2 := by positivity
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hε _ hδ
  set N₁ := max N M
  have hbound : ∀ k : ℕ, s (N₁ + k) ≤ θ ^ k * s N₁ +
      ((1 - θ) * η / 2) * ∑ i ∈ Finset.range k, θ ^ i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hεk : ε (N₁ + k) ≤ (1 - θ) * η / 2 := by
        have hdist := hM (N₁ + k) ((le_max_right N M).trans (Nat.le_add_right N₁ k))
        rw [Real.dist_eq, sub_zero] at hdist
        exact (le_abs_self _).trans hdist.le
      calc
        s (N₁ + (k + 1)) = s (N₁ + k + 1) := by ring_nf
        _ ≤ θ * s (N₁ + k) + ε (N₁ + k) :=
          hstep (N₁ + k) ((le_max_left N M).trans (Nat.le_add_right N₁ k))
        _ ≤ θ * (θ ^ k * s N₁ + ((1 - θ) * η / 2) * ∑ i ∈ Finset.range k, θ ^ i) +
            (1 - θ) * η / 2 := by gcongr
        _ = θ ^ (k + 1) * s N₁ +
            ((1 - θ) * η / 2) * (1 + θ * ∑ i ∈ Finset.range k, θ ^ i) := by ring
        _ = θ ^ (k + 1) * s N₁ +
            ((1 - θ) * η / 2) * ∑ i ∈ Finset.range (k + 1), θ ^ i := by
          rw [one_add_mul_geom_sum]
  have hpow : Tendsto (fun k : ℕ ↦ θ ^ k * s N₁) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const (s N₁)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hpow (η / 2) (half_pos hη)
  refine ⟨N₁ + K, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = N₁ + k := ⟨n - N₁, (Nat.add_sub_cancel' (by omega)).symm⟩
  have hsum := one_sub_mul_geom_sum_le_one hθ0 k
  have hpowk : θ ^ k * s N₁ < η / 2 := by
    have hdist := hK k (by omega)
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  have hle : s (N₁ + k) < η := by
    calc
      s (N₁ + k) ≤ θ ^ k * s N₁ + ((1 - θ) * η / 2) * ∑ i ∈ Finset.range k, θ ^ i := hbound k
      _ = θ ^ k * s N₁ + (η / 2) * ((1 - θ) * ∑ i ∈ Finset.range k, θ ^ i) := by ring
      _ ≤ θ ^ k * s N₁ + (η / 2) * 1 := by gcongr
      _ < η / 2 + η / 2 := by linarith
      _ = η := by ring
  have hnn : 0 ≤ s (N₁ + k) := hs0 (N₁ + k) ((le_max_left N M).trans (Nat.le_add_right N₁ k))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact hle

private lemma tendsto_zero_of_le_mul_succ_add {t ε : ℕ → ℝ} {θ : ℝ} {N : ℕ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (ht : ∀ n ≥ N, 0 ≤ t n ∧ t n < 1)
    (hstep : ∀ n ≥ N, t n ≤ θ * t (n + 1) + ε n) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto t atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hδ : 0 < (1 - θ) * η / 2 := by positivity
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hε _ hδ
  set N₁ := max N M
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1) (η / 2) (half_pos hη)
  have hθK : θ ^ K < η / 2 := by
    have hdist := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hθ0 K)] at hdist
    exact hdist
  refine ⟨N₁, fun n hn ↦ ?_⟩
  have hiter : ∀ k : ℕ, ∀ m ≥ N₁,
      t m ≤ θ ^ k * t (m + k) + ((1 - θ) * η / 2) * ∑ i ∈ Finset.range k, θ ^ i := by
    intro k
    induction k with
    | zero => intro m _; simp
    | succ k ih =>
      intro m hm
      have hεm : ε m ≤ (1 - θ) * η / 2 := by
        have hdist := hM m ((le_max_right N M).trans hm)
        rw [Real.dist_eq, sub_zero] at hdist
        exact (le_abs_self _).trans hdist.le
      have hrec := ih (m + 1) (by omega)
      have hidx : m + (k + 1) = m + 1 + k := by omega
      calc
        t m ≤ θ * t (m + 1) + ε m := hstep m ((le_max_left N M).trans hm)
        _ ≤ θ * (θ ^ k * t (m + 1 + k) + ((1 - θ) * η / 2) * ∑ i ∈ Finset.range k, θ ^ i) +
            (1 - θ) * η / 2 := by gcongr
        _ = θ ^ (k + 1) * t (m + (k + 1)) +
            ((1 - θ) * η / 2) * (1 + θ * ∑ i ∈ Finset.range k, θ ^ i) := by
          rw [hidx]; ring
        _ = θ ^ (k + 1) * t (m + (k + 1)) +
            ((1 - θ) * η / 2) * ∑ i ∈ Finset.range (k + 1), θ ^ i := by
          rw [one_add_mul_geom_sum]
  have hNn : N ≤ n := (le_max_left N M).trans hn
  have hsum := one_sub_mul_geom_sum_le_one hθ0 K
  have hlt : t n < η := by
    calc
      t n ≤ θ ^ K * t (n + K) + ((1 - θ) * η / 2) * ∑ i ∈ Finset.range K, θ ^ i :=
        hiter K n hn
      _ ≤ θ ^ K * 1 + (η / 2) * ((1 - θ) * ∑ i ∈ Finset.range K, θ ^ i) := by
        have := pow_nonneg hθ0 K
        nlinarith [ht (n + K) (by omega)]
      _ ≤ θ ^ K * 1 + (η / 2) * 1 := by gcongr
      _ < η / 2 + η / 2 := by rw [mul_one, mul_one]; linarith
      _ = η := by ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ht n hNn).1]
  exact hlt

private lemma poincare_dom_step {K : Type*} [NormedField K]
    {lam₁ lam₂ : K} {β γ u x y : ℕ → K} {b c : K} {r : ℕ → ℝ} {n : ℕ} {δ : ℝ}
    (hx_step : x (n + 1) = lam₂ * x n + ((β (n + 1) - b) * u (n + 1) - (γ (n + 1) - c) * u n))
    (hy_step : y (n + 1) = lam₁ * y n + ((β (n + 1) - b) * u (n + 1) - (γ (n + 1) - c) * u n))
    (hη_bound : ‖(β (n + 1) - b) * u (n + 1) - (γ (n + 1) - c) * u n‖ ≤ r n * max ‖x n‖ ‖y n‖)
    (hxy : ‖y n‖ ≤ ‖x n‖) (hrn : r n ≤ δ) :
    (‖lam₂‖ - δ) * ‖x n‖ ≤ ‖x (n + 1)‖ ∧
      ‖y (n + 1)‖ ≤ ‖lam₁‖ * ‖y n‖ + r n * ‖x n‖ ∧
      ‖y (n + 1)‖ ≤ (‖lam₁‖ + δ) * ‖x n‖ := by
  set err := (β (n + 1) - b) * u (n + 1) - (γ (n + 1) - c) * u n
  have herr : ‖err‖ ≤ r n * ‖x n‖ := (max_eq_left hxy) ▸ hη_bound
  have herrδ : ‖err‖ ≤ δ * ‖x n‖ := herr.trans (mul_le_mul_of_nonneg_right hrn (norm_nonneg _))
  have hx_succ : (‖lam₂‖ - δ) * ‖x n‖ ≤ ‖x (n + 1)‖ := by
    have htri : ‖lam₂ * x n‖ - ‖err‖ ≤ ‖lam₂ * x n + err‖ := by
      have := norm_sub_le (lam₂ * x n + err) err
      simp only [add_sub_cancel_right] at this
      linarith
    rw [hx_step, norm_mul] at *
    linarith
  have hy_succ1 : ‖y (n + 1)‖ ≤ ‖lam₁‖ * ‖y n‖ + r n * ‖x n‖ := by
    rw [hy_step]
    calc
      ‖lam₁ * y n + err‖ ≤ ‖lam₁ * y n‖ + ‖err‖ := norm_add_le _ _
      _ = ‖lam₁‖ * ‖y n‖ + ‖err‖ := by rw [norm_mul]
      _ ≤ ‖lam₁‖ * ‖y n‖ + r n * ‖x n‖ := by gcongr
  have hy_succ2 : ‖y (n + 1)‖ ≤ (‖lam₁‖ + δ) * ‖x n‖ := by
    calc
      ‖y (n + 1)‖ ≤ ‖lam₁‖ * ‖y n‖ + r n * ‖x n‖ := hy_succ1
      _ ≤ ‖lam₁‖ * ‖x n‖ + δ * ‖x n‖ := by gcongr
      _ = (‖lam₁‖ + δ) * ‖x n‖ := by ring
  exact ⟨hx_succ, hy_succ1, hy_succ2⟩

private lemma poincare_ratio_of_tendsto_div {K : Type*} [NormedField K]
    {a₁ a₂ : K} (hne_a : a₂ - a₁ ≠ 0) {u p q : ℕ → K} {M : ℕ}
    (hu_eq : ∀ n, u n = (p n - q n) / (a₂ - a₁))
    (hu1_eq : ∀ n, u (n + 1) = (a₂ * p n - a₁ * q n) / (a₂ - a₁))
    (hp_ne : ∀ n ≥ M, p n ≠ 0) (hq_div : Tendsto (fun n ↦ q n / p n) atTop (𝓝 0)) :
    (∀ᶠ n in Filter.atTop, u n ≠ 0) ∧
      Filter.Tendsto (fun n ↦ u (n + 1) / u n) Filter.atTop (𝓝 a₂) := by
  have h1w_tend : Tendsto (fun n ↦ 1 - q n / p n) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hq_div
  have h1w_ne : ∀ᶠ n in atTop, 1 - q n / p n ≠ 0 := by
    have hlt : ∀ᶠ n in atTop, ‖q n / p n‖ < 1 :=
      (tendsto_zero_iff_norm_tendsto_zero.mp hq_div).eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [hlt] with n hn h0
    have h1 : q n / p n = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at hn
    exact lt_irrefl 1 hn
  have hu_ne : ∀ᶠ n in atTop, u n ≠ 0 := by
    filter_upwards [eventually_ge_atTop M, h1w_ne] with n hn h1w
    have hpn_ne : p n ≠ 0 := hp_ne n hn
    have hfac : p n - q n = p n * (1 - q n / p n) := by field_simp [hpn_ne]
    rw [hu_eq n, hfac]
    exact div_ne_zero (mul_ne_zero hpn_ne h1w) hne_a
  refine ⟨hu_ne, ?_⟩
  have hratio_tend : Tendsto (fun n ↦ (a₂ - a₁ * (q n / p n)) / (1 - q n / p n))
      atTop (𝓝 a₂) := by
    have hnum : Tendsto (fun n ↦ a₂ - a₁ * (q n / p n)) atTop (𝓝 a₂) := by
      simpa only [mul_zero, sub_zero] using
        tendsto_const_nhds.sub (tendsto_const_nhds.mul hq_div)
    have hdiv := hnum.div h1w_tend one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr fun _ ↦ rfl
  refine hratio_tend.congr' ?_
  filter_upwards [eventually_ge_atTop M, h1w_ne] with n hn h1w
  have hpn_ne : p n ≠ 0 := hp_ne n hn
  rw [hu1_eq n, hu_eq n]
  field_simp [hne_a, hpn_ne, h1w]

private lemma poincare_case_dominant {K : Type*} [NormedField K]
    {lam₁ lam₂ : K} (hnorm : ‖lam₁‖ < ‖lam₂‖)
    {β γ u : ℕ → K} {b c : K} {x y : ℕ → K} {r : ℕ → ℝ} {N₀ : ℕ}
    (hu_eq : ∀ n, u n = (x n - y n) / (lam₂ - lam₁))
    (hu1_eq : ∀ n, u (n + 1) = (lam₂ * x n - lam₁ * y n) / (lam₂ - lam₁))
    (hx_step : ∀ n, x (n + 1) = lam₂ * x n + ((β (n + 1) - b) * u (n + 1) -
      (γ (n + 1) - c) * u n))
    (hy_step : ∀ n, y (n + 1) = lam₁ * y n + ((β (n + 1) - b) * u (n + 1) -
      (γ (n + 1) - c) * u n))
    (hη_bound : ∀ n, ‖(β (n + 1) - b) * u (n + 1) - (γ (n + 1) - c) * u n‖ ≤
      r n * max ‖x n‖ ‖y n‖)
    (hr_nonneg : ∀ n, 0 ≤ r n) (hr_tend : Tendsto r atTop (𝓝 0))
    (hr_small : ∀ n ≥ N₀, r n ≤ (‖lam₂‖ - ‖lam₁‖) / 4)
    {N : ℕ} (hN₀ : N₀ ≤ N) (hxyN : ‖y N‖ ≤ ‖x N‖) (hxN : x N ≠ 0) :
    (∀ᶠ n in Filter.atTop, u n ≠ 0) ∧
      Filter.Tendsto (fun n ↦ u (n + 1) / u n) Filter.atTop (𝓝 lam₂) := by
  have hdiff_ne : lam₂ - lam₁ ≠ 0 := by
    intro h0; rw [sub_eq_zero] at h0; rw [h0] at hnorm; exact lt_irrefl _ hnorm
  set δ : ℝ := (‖lam₂‖ - ‖lam₁‖) / 4
  have hlow_pos : 0 < ‖lam₂‖ - δ := by dsimp [δ]; have := norm_nonneg lam₁; linarith
  have hgap : ‖lam₁‖ + δ < ‖lam₂‖ - δ := by dsimp [δ]; linarith
  have hinv : ∀ n ≥ N, ‖y n‖ ≤ ‖x n‖ ∧ x n ≠ 0 := by
    have hstep : ∀ k : ℕ, ‖y (N + k)‖ ≤ ‖x (N + k)‖ ∧ x (N + k) ≠ 0 := by
      intro k
      induction k with
      | zero => exact ⟨hxyN, hxN⟩
      | succ k ih =>
        rw [show N + (k + 1) = N + k + 1 by omega]
        obtain ⟨hx_succ, _, hy_succ⟩ := poincare_dom_step (hx_step (N + k)) (hy_step (N + k))
          (hη_bound (N + k)) ih.1 (hr_small (N + k) (hN₀.trans (Nat.le_add_right N k)))
        have hx_succ_pos : 0 < ‖x (N + k + 1)‖ :=
          lt_of_lt_of_le (mul_pos hlow_pos (norm_pos_iff.mpr ih.2)) hx_succ
        refine ⟨?_, norm_pos_iff.mp hx_succ_pos⟩
        calc
          ‖y (N + k + 1)‖ ≤ (‖lam₁‖ + δ) * ‖x (N + k)‖ := hy_succ
          _ ≤ (‖lam₂‖ - δ) * ‖x (N + k)‖ := mul_le_mul_of_nonneg_right hgap.le (norm_nonneg _)
          _ ≤ ‖x (N + k + 1)‖ := hx_succ
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, (Nat.add_sub_cancel' hn).symm⟩
    exact hstep k
  let s : ℕ → ℝ := fun n ↦ ‖y n / x n‖
  let θ : ℝ := ‖lam₁‖ / (‖lam₂‖ - δ)
  have hθ0 : 0 ≤ θ := div_nonneg (norm_nonneg _) hlow_pos.le
  have hθ1 : θ < 1 := (div_lt_one hlow_pos).mpr (by linarith)
  have hs_step : ∀ n ≥ N, s (n + 1) ≤ θ * s n + r n / (‖lam₂‖ - δ) := by
    intro n hn
    have hxn_pos : 0 < ‖x n‖ := norm_pos_iff.mpr (hinv n hn).2
    have hrn0 : 0 ≤ r n := hr_nonneg n
    obtain ⟨hx_succ, hy_succ, _⟩ := poincare_dom_step (hx_step n) (hy_step n) (hη_bound n)
      (hinv n hn).1 (hr_small n (hN₀.trans hn))
    simp only [s, norm_div]
    calc
      ‖y (n + 1)‖ / ‖x (n + 1)‖
          ≤ (‖lam₁‖ * ‖y n‖ + r n * ‖x n‖) / ((‖lam₂‖ - δ) * ‖x n‖) :=
        div_le_div₀ (by positivity) hy_succ (mul_pos hlow_pos hxn_pos) hx_succ
      _ = θ * (‖y n‖ / ‖x n‖) + r n / (‖lam₂‖ - δ) := by
        dsimp [θ]; field_simp [hlow_pos.ne', hxn_pos.ne']
  have hs_tend : Tendsto s atTop (𝓝 0) :=
    tendsto_zero_of_le_mul_add hθ0 hθ1 (fun n _ ↦ norm_nonneg _) hs_step
      (by simpa only [zero_div] using hr_tend.div_const (‖lam₂‖ - δ))
  exact poincare_ratio_of_tendsto_div hdiff_ne hu_eq hu1_eq (fun n hn ↦ (hinv n hn).2)
    (tendsto_zero_iff_norm_tendsto_zero.mpr hs_tend)

private lemma poincare_case_subdominant {K : Type*} [NormedField K]
    {lam₁ lam₂ : K} (hnorm : ‖lam₁‖ < ‖lam₂‖)
    {β γ u : ℕ → K} {b c : K} {x y : ℕ → K} {r : ℕ → ℝ} {N₀ : ℕ}
    (hu_eq : ∀ n, u n = (x n - y n) / (lam₂ - lam₁))
    (hu1_eq : ∀ n, u (n + 1) = (lam₂ * x n - lam₁ * y n) / (lam₂ - lam₁))
    (hx_step : ∀ n, x (n + 1) = lam₂ * x n + ((β (n + 1) - b) * u (n + 1) -
      (γ (n + 1) - c) * u n))
    (hy_step : ∀ n, y (n + 1) = lam₁ * y n + ((β (n + 1) - b) * u (n + 1) -
      (γ (n + 1) - c) * u n))
    (hη_bound : ∀ n, ‖(β (n + 1) - b) * u (n + 1) - (γ (n + 1) - c) * u n‖ ≤
      r n * max ‖x n‖ ‖y n‖)
    (hr_tend : Tendsto r atTop (𝓝 0))
    (hr_small : ∀ n ≥ N₀, r n ≤ (‖lam₂‖ - ‖lam₁‖) / 4)
    (hsub : ∀ n ≥ N₀, ‖x n‖ < ‖y n‖) :
    (∀ᶠ n in Filter.atTop, u n ≠ 0) ∧
      Filter.Tendsto (fun n ↦ u (n + 1) / u n) Filter.atTop (𝓝 lam₁) := by
  have hlam₂_pos : 0 < ‖lam₂‖ := (norm_nonneg lam₁).trans_lt hnorm
  have hdiff_ne : lam₁ - lam₂ ≠ 0 := by
    intro h0; rw [sub_eq_zero] at h0; rw [h0] at hnorm; exact lt_irrefl _ hnorm
  set δ : ℝ := (‖lam₂‖ - ‖lam₁‖) / 4
  set θ : ℝ := (‖lam₁‖ + ‖lam₂‖) / (2 * ‖lam₂‖)
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hy_ne : ∀ n ≥ N₀, y n ≠ 0 := fun n hn ↦
    norm_pos_iff.mp ((norm_nonneg (x n)).trans_lt (hsub n hn))
  let t : ℕ → ℝ := fun n ↦ ‖x n / y n‖
  have ht_bounds : ∀ n ≥ N₀, 0 ≤ t n ∧ t n < 1 := fun n hn ↦ by
    refine ⟨norm_nonneg _, ?_⟩
    rw [show t n = ‖x n‖ / ‖y n‖ by simp only [t, norm_div]]
    exact (div_lt_one (norm_pos_iff.mpr (hy_ne n hn))).mpr (hsub n hn)
  have ht_step : ∀ n ≥ N₀, t n ≤ θ * t (n + 1) + r n / ‖lam₂‖ := by
    intro n hn
    have hyn_pos : 0 < ‖y n‖ := norm_pos_iff.mpr (hy_ne n hn)
    have hyn1_pos : 0 < ‖y (n + 1)‖ := norm_pos_iff.mpr (hy_ne (n + 1) (by omega))
    set err := (β (n + 1) - b) * u (n + 1) - (γ (n + 1) - c) * u n
    have herr : ‖err‖ ≤ r n * ‖y n‖ := (max_eq_right (hsub n hn).le) ▸ hη_bound n
    have hx_lower : ‖lam₂‖ * ‖x n‖ ≤ ‖x (n + 1)‖ + r n * ‖y n‖ := by
      have htri : ‖lam₂ * x n‖ ≤ ‖lam₂ * x n + err‖ + ‖err‖ := by
        have := norm_sub_le (lam₂ * x n + err) err
        simp only [add_sub_cancel_right] at this
        exact this
      rw [← hx_step n, norm_mul] at htri
      linarith
    have hy_upper : ‖y (n + 1)‖ ≤ (‖lam₁‖ + δ) * ‖y n‖ := by
      have herrδ : ‖err‖ ≤ δ * ‖y n‖ :=
        herr.trans (mul_le_mul_of_nonneg_right (hr_small n hn) (norm_nonneg _))
      rw [hy_step n]
      calc
        ‖lam₁ * y n + err‖ ≤ ‖lam₁ * y n‖ + ‖err‖ := norm_add_le _ _
        _ = ‖lam₁‖ * ‖y n‖ + ‖err‖ := by rw [norm_mul]
        _ ≤ ‖lam₁‖ * ‖y n‖ + δ * ‖y n‖ := by gcongr
        _ = (‖lam₁‖ + δ) * ‖y n‖ := by ring
    have hy_ratio : ‖y (n + 1)‖ / ‖y n‖ ≤ (‖lam₁‖ + ‖lam₂‖) / 2 := by
      rw [div_le_iff₀ hyn_pos]
      have hδ_le : ‖lam₁‖ + δ ≤ (‖lam₁‖ + ‖lam₂‖) / 2 := by dsimp [δ]; linarith
      exact hy_upper.trans (mul_le_mul_of_nonneg_right hδ_le hyn_pos.le)
    have hmul_le : ‖lam₂‖ * t n ≤ ((‖lam₁‖ + ‖lam₂‖) / 2) * t (n + 1) + r n := by
      simp only [t, norm_div]
      calc
        ‖lam₂‖ * (‖x n‖ / ‖y n‖) = (‖lam₂‖ * ‖x n‖) / ‖y n‖ := by ring
        _ ≤ (‖x (n + 1)‖ + r n * ‖y n‖) / ‖y n‖ :=
          div_le_div_of_nonneg_right hx_lower hyn_pos.le
        _ = (‖x (n + 1)‖ / ‖y (n + 1)‖) * (‖y (n + 1)‖ / ‖y n‖) + r n := by
          field_simp [hyn_pos.ne', hyn1_pos.ne']
        _ ≤ (‖x (n + 1)‖ / ‖y (n + 1)‖) * ((‖lam₁‖ + ‖lam₂‖) / 2) + r n := by gcongr
        _ = ((‖lam₁‖ + ‖lam₂‖) / 2) * (‖x (n + 1)‖ / ‖y (n + 1)‖) + r n := by ring
    calc
      t n = (‖lam₂‖ * t n) / ‖lam₂‖ := by field_simp [hlam₂_pos.ne']
      _ ≤ (((‖lam₁‖ + ‖lam₂‖) / 2) * t (n + 1) + r n) / ‖lam₂‖ :=
        div_le_div_of_nonneg_right hmul_le hlam₂_pos.le
      _ = θ * t (n + 1) + r n / ‖lam₂‖ := by dsimp [θ]; ring
  have ht_tend : Tendsto t atTop (𝓝 0) :=
    tendsto_zero_of_le_mul_succ_add hθ0 hθ1 ht_bounds ht_step
      (by simpa only [zero_div] using hr_tend.div_const ‖lam₂‖)
  refine poincare_ratio_of_tendsto_div hdiff_ne (fun n ↦ ?_) (fun n ↦ ?_) hy_ne
    (tendsto_zero_iff_norm_tendsto_zero.mpr ht_tend)
  · rw [hu_eq n, ← neg_div_neg_eq, neg_sub, neg_sub]
  · rw [hu1_eq n, ← neg_div_neg_eq, neg_sub, neg_sub]

/-- **Poincaré's theorem for second-order difference equations.**
Let `K` be a normed field, and let `u : ℕ → K` satisfy
`u (n + 1) = β n * u n - γ n * u (n - 1)` for all `1 ≤ n`, where `β n → b` and `γ n → c`.
If the limiting characteristic polynomial `X ^ 2 - b * X + c` factors as `(X - lam₁) * (X - lam₂)`
with `‖lam₁‖ < ‖lam₂‖`, then either `u` vanishes eventually or `u` is eventually nonzero and the
ratio `u (n + 1) / u n` converges to one of `lam₁` or `lam₂`. Neither `lam₁ ≠ 0` nor `γ n ≠ 0` is
assumed. -/
theorem tendsto_div_of_isPoincareTypeTwo {K : Type*} [NormedField K]
    {β γ u : ℕ → K} {b c lam₁ lam₂ : K}
    (hsum : lam₁ + lam₂ = b) (hmul : lam₁ * lam₂ = c) (hnorm : ‖lam₁‖ < ‖lam₂‖)
    (hP : IsPoincareTypeTwo β γ b c)
    (hu : ∀ n : ℕ, 1 ≤ n → u (n + 1) = β n * u n - γ n * u (n - 1)) :
    (∀ᶠ n in Filter.atTop, u n = 0) ∨
      ∃ lam ∈ ({lam₁, lam₂} : Set K),
        (∀ᶠ n in Filter.atTop, u n ≠ 0) ∧
          Filter.Tendsto (fun n ↦ u (n + 1) / u n) Filter.atTop (𝓝 lam) := by
  have hdiff_ne : lam₂ - lam₁ ≠ 0 := by
    intro h0; rw [sub_eq_zero] at h0; rw [h0] at hnorm; exact lt_irrefl _ hnorm
  have hdiff_norm_pos : 0 < ‖lam₂ - lam₁‖ := norm_pos_iff.mpr hdiff_ne
  let x : ℕ → K := fun n ↦ u (n + 1) - lam₁ * u n
  let y : ℕ → K := fun n ↦ u (n + 1) - lam₂ * u n
  let r : ℕ → ℝ := fun n ↦
    (‖β (n + 1) - b‖ * (‖lam₂‖ + ‖lam₁‖) + ‖γ (n + 1) - c‖ * 2) / ‖lam₂ - lam₁‖
  have hu_eq : ∀ n, u n = (x n - y n) / (lam₂ - lam₁) := fun n ↦ by
    dsimp [x, y]
    have hlin : (u (n + 1) - lam₁ * u n) - (u (n + 1) - lam₂ * u n) = (lam₂ - lam₁) * u n := by
      ring
    rw [hlin, mul_div_cancel_left₀ _ hdiff_ne]
  have hu1_eq : ∀ n, u (n + 1) = (lam₂ * x n - lam₁ * y n) / (lam₂ - lam₁) := fun n ↦ by
    dsimp [x, y]
    have hlin : lam₂ * (u (n + 1) - lam₁ * u n) - lam₁ * (u (n + 1) - lam₂ * u n) =
        (lam₂ - lam₁) * u (n + 1) := by ring
    rw [hlin, mul_div_cancel_left₀ _ hdiff_ne]
  have hx_step : ∀ n, x (n + 1) = lam₂ * x n + ((β (n + 1) - b) * u (n + 1) -
      (γ (n + 1) - c) * u n) := fun n ↦ by
    have hrec := hu (n + 1) (Nat.succ_pos n)
    rw [Nat.add_sub_cancel] at hrec
    dsimp [x]; rw [hrec, ← hsum, ← hmul]; ring
  have hy_step : ∀ n, y (n + 1) = lam₁ * y n + ((β (n + 1) - b) * u (n + 1) -
      (γ (n + 1) - c) * u n) := fun n ↦ by
    have hrec := hu (n + 1) (Nat.succ_pos n)
    rw [Nat.add_sub_cancel] at hrec
    dsimp [y]; rw [hrec, ← hsum, ← hmul]; ring
  have hη_bound : ∀ n, ‖(β (n + 1) - b) * u (n + 1) - (γ (n + 1) - c) * u n‖ ≤
      r n * max ‖x n‖ ‖y n‖ := fun n ↦ by
    set M := max ‖x n‖ ‖y n‖
    have hun_bound : ‖u n‖ ≤ 2 * M / ‖lam₂ - lam₁‖ := by
      rw [hu_eq n, norm_div]
      refine div_le_div_of_nonneg_right ?_ hdiff_norm_pos.le
      calc
        ‖x n - y n‖ ≤ ‖x n‖ + ‖y n‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * M := by ring
    have hu1_bound : ‖u (n + 1)‖ ≤ (‖lam₂‖ + ‖lam₁‖) * M / ‖lam₂ - lam₁‖ := by
      rw [hu1_eq n, norm_div]
      refine div_le_div_of_nonneg_right ?_ hdiff_norm_pos.le
      calc
        ‖lam₂ * x n - lam₁ * y n‖ ≤ ‖lam₂ * x n‖ + ‖lam₁ * y n‖ := norm_sub_le _ _
        _ = ‖lam₂‖ * ‖x n‖ + ‖lam₁‖ * ‖y n‖ := by rw [norm_mul, norm_mul]
        _ ≤ ‖lam₂‖ * M + ‖lam₁‖ * M := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
        _ = (‖lam₂‖ + ‖lam₁‖) * M := by ring
    calc
      ‖(β (n + 1) - b) * u (n + 1) - (γ (n + 1) - c) * u n‖
          ≤ ‖(β (n + 1) - b) * u (n + 1)‖ + ‖(γ (n + 1) - c) * u n‖ := norm_sub_le _ _
      _ = ‖β (n + 1) - b‖ * ‖u (n + 1)‖ + ‖γ (n + 1) - c‖ * ‖u n‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖β (n + 1) - b‖ * ((‖lam₂‖ + ‖lam₁‖) * M / ‖lam₂ - lam₁‖) +
          ‖γ (n + 1) - c‖ * (2 * M / ‖lam₂ - lam₁‖) := by gcongr
      _ = r n * M := by dsimp [r]; ring
  have hr_nonneg : ∀ n, 0 ≤ r n := fun n ↦ by dsimp [r]; positivity
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    have hβ_sub : Tendsto (fun n ↦ ‖β (n + 1) - b‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (by
        simpa only [sub_self] using ((tendsto_add_atTop_iff_nat 1).mpr hP.tendsto_fst).sub_const b)
    have hγ_sub : Tendsto (fun n ↦ ‖γ (n + 1) - c‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (by
        simpa only [sub_self] using ((tendsto_add_atTop_iff_nat 1).mpr hP.tendsto_snd).sub_const c)
    have hnum : Tendsto (fun n ↦ ‖β (n + 1) - b‖ * (‖lam₂‖ + ‖lam₁‖) + ‖γ (n + 1) - c‖ * 2)
        atTop (𝓝 0) := by
      simpa only [zero_mul, add_zero] using
        (hβ_sub.mul_const (‖lam₂‖ + ‖lam₁‖)).add (hγ_sub.mul_const 2)
    simpa only [zero_div] using hnum.div_const ‖lam₂ - lam₁‖
  have hδ_pos : 0 < (‖lam₂‖ - ‖lam₁‖) / 4 := by linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hr_tend.eventually (ge_mem_nhds hδ_pos))
  by_cases hdom : ∃ N ≥ N₀, ‖y N‖ ≤ ‖x N‖ ∧ x N ≠ 0
  · obtain ⟨N, hNN₀, hxyN, hxN⟩ := hdom
    obtain ⟨hne, hlim⟩ := poincare_case_dominant hnorm hu_eq hu1_eq hx_step hy_step
      hη_bound hr_nonneg hr_tend hN₀ hNN₀ hxyN hxN
    exact Or.inr ⟨lam₂, Set.mem_insert_of_mem lam₁ rfl, hne, hlim⟩
  · by_cases hzero : ∃ N ≥ N₀, x N = 0 ∧ y N = 0
    · obtain ⟨N, _, hxN, hyN⟩ := hzero
      refine Or.inl (eventually_atTop.mpr ⟨N, ?_⟩)
      have huN : u N = 0 := by
        have hlin : (lam₂ - lam₁) * u N = x N - y N := by dsimp [x, y]; ring
        rw [hxN, hyN, sub_zero, mul_eq_zero] at hlin
        exact hlin.resolve_left hdiff_ne
      have huN1 : u (N + 1) = 0 := by
        dsimp [x] at hxN; rw [huN, mul_zero, sub_zero] at hxN; exact hxN
      have htail : ∀ k : ℕ, u (N + k) = 0 := by
        intro k
        induction k using Nat.twoStepInduction with
        | zero => exact huN
        | one => exact huN1
        | more k ih0 ih1 =>
          have hidx : N + (k + 2) = (N + k + 1) + 1 := by omega
          have hidx1 : N + (k + 1) = N + k + 1 := by omega
          have hidx' : N + k + 1 - 1 = N + k := by omega
          rw [hidx1] at ih1
          rw [hidx, hu (N + k + 1) (by omega), hidx', ih1, ih0, mul_zero, mul_zero, sub_zero]
      intro n hn
      obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, (Nat.add_sub_cancel' hn).symm⟩
      exact htail k
    · have hsub : ∀ n ≥ N₀, ‖x n‖ < ‖y n‖ := by
        intro n hn
        by_contra hle
        push Not at hle
        by_cases hx0 : x n = 0
        · have hy0 : y n = 0 := by
            have : ‖y n‖ ≤ 0 := by simpa [hx0] using hle
            exact norm_eq_zero.mp (le_antisymm this (norm_nonneg _))
          exact hzero ⟨n, hn, hx0, hy0⟩
        · exact hdom ⟨n, hn, hle, hx0⟩
      obtain ⟨hne, hlim⟩ := poincare_case_subdominant hnorm hu_eq hu1_eq hx_step hy_step
        hη_bound hr_tend hN₀ hsub
      exact Or.inr ⟨lam₁, Set.mem_insert lam₁ {lam₂}, hne, hlim⟩

/-- **Poincaré's theorem for nontrivial solutions with nonzero subdiagonal coefficients.**
If `u : ℕ → K` solves a Poincaré-type second-order difference equation with `γ n ≠ 0` for all
`1 ≤ n` and `u` is not identically zero, then `u` is eventually nonzero and `u (n + 1) / u n`
converges to one of the two characteristic roots `lam₁` or `lam₂`. -/
theorem tendsto_div_of_isPoincareTypeTwo_of_nontrivial {K : Type*} [NormedField K]
    {β γ u : ℕ → K} {b c lam₁ lam₂ : K}
    (hsum : lam₁ + lam₂ = b) (hmul : lam₁ * lam₂ = c) (hnorm : ‖lam₁‖ < ‖lam₂‖)
    (hP : IsPoincareTypeTwo β γ b c)
    (hu : ∀ n : ℕ, 1 ≤ n → u (n + 1) = β n * u n - γ n * u (n - 1))
    (hγ : ∀ n : ℕ, 1 ≤ n → γ n ≠ 0) (hne : ∃ n : ℕ, u n ≠ 0) :
    ∃ lam ∈ ({lam₁, lam₂} : Set K),
      (∀ᶠ n in Filter.atTop, u n ≠ 0) ∧
        Filter.Tendsto (fun n ↦ u (n + 1) / u n) Filter.atTop (𝓝 lam) :=
  (tendsto_div_of_isPoincareTypeTwo hsum hmul hnorm hP hu).resolve_left
    (not_eventually_eq_zero_of_nontrivial hu hγ hne)

/-- Under the hypotheses of Poincaré's theorem together with `∀ n, 1 ≤ n → γ n ≠ 0` and
`∃ n, u n ≠ 0`, `u n` is eventually nonzero. -/
theorem eventually_ne_zero_of_nontrivial {K : Type*} [NormedField K]
    {β γ u : ℕ → K} {b c lam₁ lam₂ : K}
    (hsum : lam₁ + lam₂ = b) (hmul : lam₁ * lam₂ = c) (hnorm : ‖lam₁‖ < ‖lam₂‖)
    (hP : IsPoincareTypeTwo β γ b c)
    (hu : ∀ n : ℕ, 1 ≤ n → u (n + 1) = β n * u n - γ n * u (n - 1))
    (hγ : ∀ n : ℕ, 1 ≤ n → γ n ≠ 0) (hne : ∃ n : ℕ, u n ≠ 0) :
    ∀ᶠ n in Filter.atTop, u n ≠ 0 := by
  obtain ⟨_, _, hne', _⟩ :=
    tendsto_div_of_isPoincareTypeTwo_of_nontrivial hsum hmul hnorm hP hu hγ hne
  exact hne'

end NormedField

/-! ### 4. Real positive distinct-root sign-definiteness corollary -/

section Real

private lemma eventually_pos_or_eventually_neg_of_tendsto_div_pos {u : ℕ → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hne : ∀ᶠ n in Filter.atTop, u n ≠ 0)
    (hlim : Filter.Tendsto (fun n ↦ u (n + 1) / u n) Filter.atTop (𝓝 lam)) :
    (∀ᶠ n in Filter.atTop, 0 < u n) ∨ (∀ᶠ n in Filter.atTop, u n < 0) := by
  have hpos_ratio : ∀ᶠ n in Filter.atTop, 0 < u (n + 1) / u n :=
    hlim.eventually (lt_mem_nhds hlam)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hne.and hpos_ratio)
  have hstep : ∀ n ≥ N, (0 < u n → 0 < u (n + 1)) ∧ (u n < 0 → u (n + 1) < 0) := by
    intro n hn
    rcases div_pos_iff.mp (hN n hn).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun _ ↦ h1, fun hneg ↦ absurd hneg (not_lt.mpr h2.le)⟩
    · exact ⟨fun hpos ↦ absurd hpos (not_lt.mpr h2.le), fun _ ↦ h1⟩
  rcases lt_or_gt_of_ne (hN N le_rfl).1 with hnegN | hposN
  · right
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, (Nat.add_sub_cancel' hn).symm⟩
    have htail : ∀ k : ℕ, u (N + k) < 0 := fun k ↦ by
      induction k with
      | zero => exact hnegN
      | succ k ih => exact (hstep (N + k) (Nat.le_add_right N k)).2 ih
    exact htail k
  · left
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, (Nat.add_sub_cancel' hn).symm⟩
    have htail : ∀ k : ℕ, 0 < u (N + k) := fun k ↦ by
      induction k with
      | zero => exact hposN
      | succ k ih => exact (hstep (N + k) (Nat.le_add_right N k)).1 ih
    exact htail k

/-- **Real positive distinct-root ratio convergence.**
Over `ℝ`, if `0 < b`, `0 < c`, `4 * c < b ^ 2`, `IsPoincareTypeTwo β γ b c`, `γ n ≠ 0` for all
`1 ≤ n`, and `u` is a nontrivial solution of `u (n + 1) = β n * u n - γ n * u (n - 1)`, then `u`
is eventually nonzero and `u (n + 1) / u n` converges to `(b - √(b ^ 2 - 4 * c)) / 2` or
`(b + √(b ^ 2 - 4 * c)) / 2`. -/
theorem tendsto_div_real_of_isPoincareTypeTwo {β γ u : ℕ → ℝ} {b c : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hdisc : 4 * c < b ^ 2)
    (hP : IsPoincareTypeTwo β γ b c)
    (hu : ∀ n : ℕ, 1 ≤ n → u (n + 1) = β n * u n - γ n * u (n - 1))
    (hγ : ∀ n : ℕ, 1 ≤ n → γ n ≠ 0) (hne : ∃ n : ℕ, u n ≠ 0) :
    (∀ᶠ n in Filter.atTop, u n ≠ 0) ∧
      (Filter.Tendsto (fun n ↦ u (n + 1) / u n) Filter.atTop
          (𝓝 ((b - Real.sqrt (b ^ 2 - 4 * c)) / 2)) ∨
        Filter.Tendsto (fun n ↦ u (n + 1) / u n) Filter.atTop
          (𝓝 ((b + Real.sqrt (b ^ 2 - 4 * c)) / 2))) := by
  set s := Real.sqrt (b ^ 2 - 4 * c)
  set lam₁ : ℝ := (b - s) / 2
  set lam₂ : ℝ := (b + s) / 2
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hdisc)
  have hsq : s ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt (sub_nonneg.mpr hdisc.le)
  have hs_lt_b : s < b := by nlinarith [sq_nonneg (b - s)]
  have hlam₁_pos : 0 < lam₁ := by dsimp [lam₁]; linarith
  have hlam₁_lt_lam₂ : lam₁ < lam₂ := by dsimp [lam₁, lam₂]; linarith
  have hnorm : ‖lam₁‖ < ‖lam₂‖ := by
    rw [Real.norm_of_nonneg hlam₁_pos.le,
      Real.norm_of_nonneg (hlam₁_pos.trans hlam₁_lt_lam₂).le]
    exact hlam₁_lt_lam₂
  have hsum : lam₁ + lam₂ = b := by dsimp [lam₁, lam₂]; ring
  have hmul : lam₁ * lam₂ = c := by dsimp [lam₁, lam₂]; nlinarith
  obtain ⟨lam, hmem, hne', hlim⟩ :=
    tendsto_div_of_isPoincareTypeTwo_of_nontrivial hsum hmul hnorm hP hu hγ hne
  refine ⟨hne', ?_⟩
  rcases hmem with rfl | hmem2
  · exact Or.inl hlim
  · rw [Set.mem_singleton_iff.mp hmem2] at hlim
    exact Or.inr hlim

/-- **Real positive distinct-root sign-definiteness.**
Over `ℝ`, if `0 < b`, `0 < c`, `4 * c < b ^ 2`, `IsPoincareTypeTwo β γ b c`, `γ n ≠ 0` for all
`1 ≤ n`, and `u` is a nontrivial solution of `u (n + 1) = β n * u n - γ n * u (n - 1)`, then `u`
is eventually strictly positive or eventually strictly negative. -/
theorem isEventuallySignDefinite_of_isPoincareTypeTwo {β γ u : ℕ → ℝ} {b c : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hdisc : 4 * c < b ^ 2)
    (hP : IsPoincareTypeTwo β γ b c)
    (hu : ∀ n : ℕ, 1 ≤ n → u (n + 1) = β n * u n - γ n * u (n - 1))
    (hγ : ∀ n : ℕ, 1 ≤ n → γ n ≠ 0) (hne : ∃ n : ℕ, u n ≠ 0) :
    (∀ᶠ n in Filter.atTop, 0 < u n) ∨ (∀ᶠ n in Filter.atTop, u n < 0) := by
  obtain ⟨hne', hlim1 | hlim2⟩ :=
    tendsto_div_real_of_isPoincareTypeTwo hb hc hdisc hP hu hγ hne
  · have hs_lt_b : Real.sqrt (b ^ 2 - 4 * c) < b := by
      have hsq : Real.sqrt (b ^ 2 - 4 * c) ^ 2 = b ^ 2 - 4 * c :=
        Real.sq_sqrt (sub_nonneg.mpr hdisc.le)
      have hnn := Real.sqrt_nonneg (b ^ 2 - 4 * c)
      nlinarith
    exact eventually_pos_or_eventually_neg_of_tendsto_div_pos (by linarith) hne' hlim1
  · have hpos : 0 < (b + Real.sqrt (b ^ 2 - 4 * c)) / 2 := by
      have hnn := Real.sqrt_nonneg (b ^ 2 - 4 * c)
      linarith
    exact eventually_pos_or_eventually_neg_of_tendsto_div_pos hpos hne' hlim2

end Real

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness for the zero-root case (`lam₁ = 0`): `β = 2`, `γ = 0`, `u n = 2 ^ n`
satisfies all hypotheses of `tendsto_div_of_isPoincareTypeTwo` with `lam₁ = 0`, `lam₂ = 2`, and
ratio converging to `2`. -/
theorem poincare_witness_zero_root :
    IsPoincareTypeTwo (fun _ : ℕ ↦ (2 : ℝ)) (fun _ : ℕ ↦ (0 : ℝ)) 2 0 ∧
      ((0 : ℝ) + 2 = 2 ∧ (0 : ℝ) * 2 = 0 ∧ ‖(0 : ℝ)‖ < ‖(2 : ℝ)‖) ∧
      (∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n - 0 * (2 : ℝ) ^ (n - 1)) ∧
      Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) / (2 : ℝ) ^ n) Filter.atTop (𝓝 2) := by
  refine ⟨isPoincareTypeTwo_const 2 0, ⟨by norm_num, by norm_num, by norm_num⟩,
    fun n _ ↦ by rw [zero_mul, sub_zero, pow_succ'], ?_⟩
  have hconst : (fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) / (2 : ℝ) ^ n) = fun _ ↦ (2 : ℝ) := by
    ext n
    rw [pow_succ', mul_div_cancel_right₀ _ (pow_ne_zero n two_ne_zero)]
  rw [hconst]
  exact tendsto_const_nhds

/-- Sharpness witness for `∀ n, 1 ≤ n → γ n ≠ 0` in `eventually_ne_zero_of_nontrivial`: when
`β = 2` and `γ = 0`, the nontrivial sequence `u 0 = 1`, `u (n + 1) = 0` solves the recurrence yet
vanishes eventually. -/
theorem poincare_witness_zero_coeff_eventually_zero :
    ∃ u : ℕ → ℝ,
      IsPoincareTypeTwo (fun _ : ℕ ↦ (2 : ℝ)) (fun _ : ℕ ↦ (0 : ℝ)) 2 0 ∧
      (∀ n : ℕ, 1 ≤ n → u (n + 1) = 2 * u n - 0 * u (n - 1)) ∧
      (∃ n : ℕ, u n ≠ 0) ∧
      (∀ᶠ n in Filter.atTop, u n = 0) := by
  let u : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
  refine ⟨u, isPoincareTypeTwo_const 2 0, fun n hn ↦ ?_, ⟨0, by simp [u]⟩, ?_⟩
  · have hn0 : n ≠ 0 := by omega
    simp [u, hn0]
  · refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn0 : n ≠ 0 := by omega
    simp [u, hn0]

private noncomputable def nonconstPoincareSeq : ℕ → ℝ
  | 0 => 1
  | 1 => 2
  | n + 2 =>
    (3 + 1 / (((n + 1 : ℕ) : ℝ) + 1)) * nonconstPoincareSeq (n + 1) - 2 * nonconstPoincareSeq n

/-- Non-constant Poincaré-type positive witness: with `β n = 3 + 1 / (n + 1)` and `γ n = 2`
(limiting roots `1` and `2`), there exists a nontrivial solution `u` satisfying
`IsPoincareTypeTwo β γ 3 2`, eventual strict sign-definiteness (in fact `0 < u n` for all `n`),
and ratio convergence `u (n + 1) / u n → 2`. -/
theorem poincare_witness_nonconst_positive :
    let β : ℕ → ℝ := fun n ↦ 3 + 1 / ((n : ℝ) + 1)
    let γ : ℕ → ℝ := fun _ ↦ 2
    IsPoincareTypeTwo β γ 3 2 ∧
      ∃ u : ℕ → ℝ,
        (∀ n : ℕ, 1 ≤ n → u (n + 1) = β n * u n - γ n * u (n - 1)) ∧
        ((∀ᶠ n in Filter.atTop, 0 < u n) ∨ (∀ᶠ n in Filter.atTop, u n < 0)) ∧
        Filter.Tendsto (fun n ↦ u (n + 1) / u n) Filter.atTop (𝓝 2) := by
  intro β γ
  have hP : IsPoincareTypeTwo β γ 3 2 := by
    refine ⟨?_, tendsto_const_nhds⟩
    have h1 := (tendsto_const_nhds (x := (3 : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [add_zero] using h1
  have hrec : ∀ n : ℕ, 1 ≤ n →
      nonconstPoincareSeq (n + 1) =
        β n * nonconstPoincareSeq n - γ n * nonconstPoincareSeq (n - 1) := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
    simp only [Nat.add_sub_cancel, nonconstPoincareSeq, β, γ]
  have hgrow : ∀ n : ℕ, 0 < nonconstPoincareSeq n ∧
      2 * nonconstPoincareSeq n ≤ nonconstPoincareSeq (n + 1) := by
    intro n
    induction n with
    | zero => simp only [nonconstPoincareSeq]; norm_num
    | succ n ih =>
      refine ⟨by linarith [ih.1, ih.2], ?_⟩
      have hstep := hrec (n + 1) (Nat.succ_pos n)
      rw [Nat.add_sub_cancel] at hstep
      have hβ : (3 : ℝ) ≤ β (n + 1) := by
        dsimp [β]
        have hinv : (0 : ℝ) ≤ 1 / (((n + 1 : ℕ) : ℝ) + 1) := by positivity
        linarith
      rw [hstep]
      dsimp [γ]
      have hpos1 : 0 < nonconstPoincareSeq (n + 1) := by linarith [ih.1, ih.2]
      nlinarith [ih.2]
  have hsign := isEventuallySignDefinite_of_isPoincareTypeTwo (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (4 : ℝ) * 2 < 3 ^ 2) hP hrec
    (fun _ _ ↦ by norm_num) ⟨0, by simp [nonconstPoincareSeq]⟩
  refine ⟨hP, nonconstPoincareSeq, hrec, hsign, ?_⟩
  obtain ⟨_, hlim1 | hlim2⟩ := tendsto_div_real_of_isPoincareTypeTwo (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (4 : ℝ) * 2 < 3 ^ 2) hP hrec
    (fun _ _ ↦ by norm_num) ⟨0, by simp [nonconstPoincareSeq]⟩
  · exfalso
    have hsqrt : Real.sqrt ((3 : ℝ) ^ 2 - 4 * 2) = 1 := by norm_num
    rw [hsqrt] at hlim1
    norm_num at hlim1
    obtain ⟨n, hn⟩ := eventually_atTop.mp (hlim1.eventually (gt_mem_nhds
      (by norm_num : (1 : ℝ) < 3 / 2)))
    have hge : 2 ≤ nonconstPoincareSeq (n + 1) / nonconstPoincareSeq n := by
      rw [le_div_iff₀ (hgrow n).1]
      exact (hgrow n).2
    linarith [hn n le_rfl]
  · have hsqrt : Real.sqrt ((3 : ℝ) ^ 2 - 4 * 2) = 1 := by norm_num
    rw [hsqrt] at hlim2
    simpa [show ((3 : ℝ) + 1) / 2 = 2 by norm_num] using hlim2

private def oscSharpSeq : ℕ → ℝ := fun n ↦
  match n % 6 with
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | 3 => -1
  | 4 => -2
  | _ => -1

private lemma oscSharpSeq_rec (n : ℕ) :
    oscSharpSeq (n + 2) = oscSharpSeq (n + 1) - oscSharpSeq n := by
  have h1 : (n + 1) % 6 = (n % 6 + 1) % 6 := by omega
  have h2 : (n + 2) % 6 = (n % 6 + 2) % 6 := by omega
  have hcases : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨
      n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases hcases with h | h | h | h | h | h <;> simp [oscSharpSeq, h1, h2, h] <;> norm_num

private lemma oscSharpSeq_ne_zero (n : ℕ) : oscSharpSeq n ≠ 0 := by
  have hcases : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨
      n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases hcases with h | h | h | h | h | h <;> simp [oscSharpSeq, h]

private lemma oscSharpSeq_not_tendsto :
    ¬ ∃ lam : ℝ,
      Filter.Tendsto (fun n ↦ oscSharpSeq (n + 1) / oscSharpSeq n) Filter.atTop (𝓝 lam) := by
  rintro ⟨lam, hlim⟩
  have hm1 : Tendsto (fun k : ℕ ↦ 6 * k) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k : ℕ ↦ (by omega : k ≤ 6 * k)) tendsto_id
  have hm2 : Tendsto (fun k : ℕ ↦ 6 * k + 1) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k : ℕ ↦ (by omega : k ≤ 6 * k + 1)) tendsto_id
  have hsub1 : Tendsto (fun k ↦ oscSharpSeq (6 * k + 1) / oscSharpSeq (6 * k)) atTop (𝓝 lam) :=
    hlim.comp hm1
  have hsub2 : Tendsto (fun k ↦ oscSharpSeq (6 * k + 2) / oscSharpSeq (6 * k + 1))
      atTop (𝓝 lam) :=
    (hlim.comp hm2).congr fun _ ↦ rfl
  have hval1 : (fun k ↦ oscSharpSeq (6 * k + 1) / oscSharpSeq (6 * k)) = fun _ ↦ (2 : ℝ) := by
    ext k
    dsimp [oscSharpSeq]
    rw [show (6 * k + 1) % 6 = 1 by omega, show (6 * k) % 6 = 0 by omega]
    norm_num
  have hval2 : (fun k ↦ oscSharpSeq (6 * k + 2) / oscSharpSeq (6 * k + 1)) =
      fun _ ↦ (1 / 2 : ℝ) := by
    ext k
    dsimp [oscSharpSeq]
    rw [show (6 * k + 2) % 6 = 2 by omega, show (6 * k + 1) % 6 = 1 by omega]
    norm_num
  rw [hval1] at hsub1
  rw [hval2] at hsub2
  have hl1 : (2 : ℝ) = lam := tendsto_nhds_unique tendsto_const_nhds hsub1
  have hl2 : (1 / 2 : ℝ) = lam := tendsto_nhds_unique tendsto_const_nhds hsub2
  linarith

/-- Sharpness witness over `ℝ` (`β = 1`, `γ = 1`): `4 * c < b ^ 2` and `‖lam₁‖ < ‖lam₂‖` are
sharp. There exists a sequence `u : ℕ → ℝ` satisfying `u (n + 1) = u n - u (n - 1)` and
`u n ≠ 0` everywhere, yet `u` is neither eventually sign-definite nor ratio-convergent. -/
theorem poincare_witness_equal_moduli_real :
    IsPoincareTypeTwo (fun _ : ℕ ↦ (1 : ℝ)) (fun _ : ℕ ↦ (1 : ℝ)) 1 1 ∧
      ∃ u : ℕ → ℝ,
        (∀ n : ℕ, 1 ≤ n → u (n + 1) = 1 * u n - 1 * u (n - 1)) ∧
        (∀ n : ℕ, u n ≠ 0) ∧
        ¬ ((∀ᶠ n in Filter.atTop, 0 < u n) ∨ (∀ᶠ n in Filter.atTop, u n < 0)) ∧
        ¬ ∃ lam : ℝ, Filter.Tendsto (fun n ↦ u (n + 1) / u n) Filter.atTop (𝓝 lam) := by
  refine ⟨isPoincareTypeTwo_const 1 1, oscSharpSeq, fun n hn ↦ ?_, oscSharpSeq_ne_zero, ?_,
    oscSharpSeq_not_tendsto⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
    simpa [Nat.add_sub_cancel] using oscSharpSeq_rec m
  · rintro (hpos | hneg)
    · obtain ⟨N, hN⟩ := eventually_atTop.mp hpos
      have hval : oscSharpSeq (6 * N + 3) = -1 := by
        simp [oscSharpSeq, show (6 * N + 3) % 6 = 3 by omega]
      linarith [hN (6 * N + 3) (by omega)]
    · obtain ⟨N, hN⟩ := eventually_atTop.mp hneg
      have hval : oscSharpSeq (6 * N) = 1 := by
        simp [oscSharpSeq, show (6 * N) % 6 = 0 by omega]
      linarith [hN (6 * N) (by omega)]

/-- Sharpness witness over `ℂ` (`β = 1`, `γ = 1`): the limiting polynomial `X ^ 2 - X + 1` splits
into equal-modulus complex conjugate roots `lam₁, lam₂ : ℂ` with `‖lam₁‖ = ‖lam₂‖ = 1`, and there
exists a solution `u : ℕ → ℂ` that is nonzero everywhere yet admits no ratio limit. -/
theorem poincare_witness_equal_moduli_complex :
    ∃ (lam₁ lam₂ : ℂ) (u : ℕ → ℂ),
      lam₁ + lam₂ = 1 ∧ lam₁ * lam₂ = 1 ∧ ‖lam₁‖ = ‖lam₂‖ ∧
      IsPoincareTypeTwo (fun _ : ℕ ↦ (1 : ℂ)) (fun _ : ℕ ↦ (1 : ℂ)) 1 1 ∧
      (∀ n : ℕ, 1 ≤ n → u (n + 1) = 1 * u n - 1 * u (n - 1)) ∧
      (∀ n : ℕ, u n ≠ 0) ∧
      (¬ ∀ᶠ n in Filter.atTop, u n = 0) ∧
      ¬ ∃ lam : ℂ, Filter.Tendsto (fun n ↦ u (n + 1) / u n) Filter.atTop (𝓝 lam) := by
  let lam₁ : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩
  let lam₂ : ℂ := ⟨1 / 2, -(Real.sqrt 3 / 2)⟩
  let u : ℕ → ℂ := fun n ↦ (oscSharpSeq n : ℂ)
  refine ⟨lam₁, lam₂, u, ?_, ?_, ?_, isPoincareTypeTwo_const 1 1, fun n hn ↦ ?_, ?_, ?_, ?_⟩
  · apply Complex.ext <;> simp [lam₁, lam₂]
    norm_num
  · apply Complex.ext
    · simp only [lam₁, lam₂, Complex.mul_re, Complex.one_re]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    · simp only [lam₁, lam₂, Complex.mul_im, Complex.one_im]
      ring
  · have hnsq : Complex.normSq lam₁ = Complex.normSq lam₂ := by
      simp [lam₁, lam₂, Complex.normSq_apply]
    simp only [Complex.norm_def, hnsq]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
    have hr := oscSharpSeq_rec m
    have hcast : (oscSharpSeq (m + 2) : ℂ) = (oscSharpSeq (m + 1) : ℂ) - (oscSharpSeq m : ℂ) := by
      exact_mod_cast hr
    simpa [u, Nat.add_sub_cancel] using hcast
  · intro n
    exact Complex.ofReal_ne_zero.mpr (oscSharpSeq_ne_zero n)
  · intro hev
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    exact oscSharpSeq_ne_zero N (Complex.ofReal_eq_zero.mp (hN N le_rfl))
  · rintro ⟨lam, hlim⟩
    have hre : Tendsto (fun n ↦ oscSharpSeq (n + 1) / oscSharpSeq n) atTop (𝓝 lam.re) := by
      have h := (Complex.continuous_re.continuousAt.tendsto).comp hlim
      refine h.congr fun n ↦ ?_
      change ((oscSharpSeq (n + 1) : ℂ) / (oscSharpSeq n : ℂ)).re =
        oscSharpSeq (n + 1) / oscSharpSeq n
      rw [← Complex.ofReal_div, Complex.ofReal_re]
    exact oscSharpSeq_not_tendsto ⟨lam.re, hre⟩

end Witnesses

end LinearRecurrence
