module

public import PaperLib.Analysis.WaveletMRA.DiscreteHaar.Basic
public import PaperLib.Analysis.WaveletMRA.DiscreteHaar.MODWT
public import PaperLib.Statistics.Nonparametric.SampleMedian

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Causal Haar *À Trous* Transform, Local Band Energies, and Fluctuation-to-Trend Ratio

Foundational theory of the non-decimated causal Haar *à trous* wavelet transform on discrete-time
signals `x : ℕ → ℝ`, local causal scale and band wavelet energies, and the median-normalized
causal fluctuation-to-trend ratio:

* `Analysis.atrousApprox`, `Analysis.atrousDetail`: scale-`j` causal Haar *à trous* moving-average
  approximation and inter-scale detail operators on `x : ℕ → ℝ`.
* `Analysis.atrousApprox_succ_eq_avg`, `Analysis.atrousDetail_succ_eq_half_diff`,
  `Analysis.atrousApprox_succ_add_atrousDetail_succ`: two-scale dyadic recurrence and synthesis
  identities.
* `Analysis.atrous_exact_reconstruction`, `Analysis.atrous_exact_reconstruction_of_le`: exact
  pointwise causal reconstruction across $J$ resolution scales.
* `Analysis.atrousApprox_congr_window`, `Analysis.atrousDetail_congr_window`: strict causality of
  the approximation and detail operators on the `2 ^ j`-tap causal window.
* `Analysis.atrousApprox_eq_modwtApprox`, `Analysis.atrousDetail_eq_modwtDetail`,
  `Analysis.atrousApprox_eq_modwtApprox_oneBased`,
  `Analysis.atrousDetail_eq_modwtDetail_oneBased`: interior bridge identifying the causal Haar
  *à trous* transform with the periodic Haar MODWT away from the initial boundary.
* `Analysis.atrousCausalWindow`, `Analysis.atrousScaleEnergy`, `Analysis.atrousBandEnergy`,
  `Analysis.atrousWaveletVariance`: rolling causal window, scale energy, band energy, and wavelet
  variance with nonnegativity, disjoint union additivity, band monotonicity, and causal receptive
  field invariance (`Analysis.atrousBandEnergy_congr_window`).
* `Analysis.atrousRecentWindow`, `Analysis.atrousWindowMedian`, `Analysis.atrousFluctuationRatio`:
  causal sample-median trend baseline and fluctuation-to-trend ratio with positivity preservation,
  positive scale invariance (`Analysis.atrousFluctuationRatio_smul_pos`), constant vanishing, and
  concrete 4-point benchmarks (`Analysis.atrousFluctuationRatio_benchmark_increasing`,
  `Analysis.atrousFluctuationRatio_benchmark_oscillating`).
-/

@[expose] public section

namespace Analysis

/-! ### 1. Causal Haar *À Trous* Operator and Two-Scale Recurrence -/

/-- The scale-`j` causal Haar *à trous* (un-decimated moving-average) approximation of a discrete
signal `x : ℕ → ℝ` at time `t : ℕ`, averaging the `2 ^ j` causal samples `x (t - k)` for
`0 ≤ k < 2 ^ j`. -/
noncomputable def atrousApprox (x : ℕ → ℝ) (j t : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (2 ^ j), x (t - k)) / (2 ^ j : ℝ)

/-- Definitional formula for `Analysis.atrousApprox`. -/
theorem atrousApprox_def (x : ℕ → ℝ) (j t : ℕ) :
    atrousApprox x j t = (∑ k ∈ Finset.range (2 ^ j), x (t - k)) / (2 ^ j : ℝ) := rfl

/-- At scale `0`, `Analysis.atrousApprox x 0 t` recovers `x t` identically. -/
@[simp] theorem atrousApprox_zero (x : ℕ → ℝ) (t : ℕ) : atrousApprox x 0 t = x t := by
  simp [atrousApprox_def]

/-- On a constant signal `fun _ ↦ c`, `Analysis.atrousApprox` evaluates to `c` at every scale and
time index. -/
@[simp] theorem atrousApprox_const (c : ℝ) (j t : ℕ) :
    atrousApprox (fun _ ↦ c) j t = c := by
  rw [atrousApprox_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hne : (2 : ℝ) ^ j ≠ 0 := by positivity
  push_cast
  field_simp

/-- Additivity of `Analysis.atrousApprox` in the input signal. -/
theorem atrousApprox_add (x y : ℕ → ℝ) (j t : ℕ) :
    atrousApprox (x + y) j t = atrousApprox x j t + atrousApprox y j t := by
  simp only [atrousApprox_def, Pi.add_apply, Finset.sum_add_distrib, add_div]

/-- Homogeneity of `Analysis.atrousApprox` under scalar multiplication of the signal. -/
theorem atrousApprox_smul (c : ℝ) (x : ℕ → ℝ) (j t : ℕ) :
    atrousApprox (fun s ↦ c * x s) j t = c * atrousApprox x j t := by
  simp only [atrousApprox_def, ← Finset.mul_sum, mul_div_assoc]

/-- The scale-`j` causal Haar *à trous* detail coefficient of `x : ℕ → ℝ` at time `t : ℕ`,
defined as the inter-scale difference `atrousApprox x (j - 1) t - atrousApprox x j t`. -/
noncomputable def atrousDetail (x : ℕ → ℝ) (j t : ℕ) : ℝ :=
  atrousApprox x (j - 1) t - atrousApprox x j t

/-- Definitional formula for `Analysis.atrousDetail`. -/
theorem atrousDetail_def (x : ℕ → ℝ) (j t : ℕ) :
    atrousDetail x j t = atrousApprox x (j - 1) t - atrousApprox x j t := rfl

/-- At scale `0`, `Analysis.atrousDetail x 0 t` vanishes identically. -/
@[simp] theorem atrousDetail_zero (x : ℕ → ℝ) (t : ℕ) : atrousDetail x 0 t = 0 := by
  simp [atrousDetail_def]

/-- On a constant signal `fun _ ↦ c`, `Analysis.atrousDetail` vanishes at every scale and time
index. -/
@[simp] theorem atrousDetail_const (c : ℝ) (j t : ℕ) :
    atrousDetail (fun _ ↦ c) j t = 0 := by
  simp [atrousDetail_def]

/-- Step identity for `Analysis.atrousDetail` at scale `j + 1`. -/
@[simp] theorem atrousDetail_succ (x : ℕ → ℝ) (j t : ℕ) :
    atrousDetail x (j + 1) t = atrousApprox x j t - atrousApprox x (j + 1) t := by
  rw [atrousDetail_def, Nat.add_sub_cancel]

/-- Additivity of `Analysis.atrousDetail` in the input signal. -/
theorem atrousDetail_add (x y : ℕ → ℝ) (j t : ℕ) :
    atrousDetail (x + y) j t = atrousDetail x j t + atrousDetail y j t := by
  simp only [atrousDetail_def, atrousApprox_add]
  ring

/-- Homogeneity of `Analysis.atrousDetail` under scalar multiplication of the signal. -/
theorem atrousDetail_smul (c : ℝ) (x : ℕ → ℝ) (j t : ℕ) :
    atrousDetail (fun s ↦ c * x s) j t = c * atrousDetail x j t := by
  simp only [atrousDetail_def, atrousApprox_smul]
  ring

/-- Two-scale dyadic average recurrence for `Analysis.atrousApprox`: for `2 ^ (j + 1) ≤ t`,
`atrousApprox x (j + 1) t` equals the midpoint of `atrousApprox x j t` and
`atrousApprox x j (t - 2 ^ j)`. -/
theorem atrousApprox_succ_eq_avg (x : ℕ → ℝ) (j t : ℕ) (ht : 2 ^ (j + 1) ≤ t) :
    atrousApprox x (j + 1) t = (atrousApprox x j t + atrousApprox x j (t - 2 ^ j)) / 2 := by
  rw [atrousApprox_def, atrousApprox_def, atrousApprox_def]
  have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
  have hle : 2 ^ j ≤ t := by omega
  have hshift : ∑ k ∈ Finset.range (2 ^ j), x (t - (2 ^ j + k)) =
      ∑ k ∈ Finset.range (2 ^ j), x (t - 2 ^ j - k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    omega
  rw [hpow, Finset.sum_range_add, hshift, pow_succ]
  ring

/-- Two-scale dyadic half-difference recurrence for `Analysis.atrousDetail`: for `2 ^ (j + 1) ≤ t`,
`atrousDetail x (j + 1) t` equals half the difference between `atrousApprox x j t` and
`atrousApprox x j (t - 2 ^ j)`. -/
theorem atrousDetail_succ_eq_half_diff (x : ℕ → ℝ) (j t : ℕ) (ht : 2 ^ (j + 1) ≤ t) :
    atrousDetail x (j + 1) t = (atrousApprox x j t - atrousApprox x j (t - 2 ^ j)) / 2 := by
  rw [atrousDetail_succ, atrousApprox_succ_eq_avg x j t ht]
  ring

/-- Two-scale synthesis sum identity: for all `x : ℕ → ℝ` and `j t : ℕ`,
`atrousApprox x (j + 1) t + atrousDetail x (j + 1) t = atrousApprox x j t`. -/
theorem atrousApprox_succ_add_atrousDetail_succ (x : ℕ → ℝ) (j t : ℕ) :
    atrousApprox x (j + 1) t + atrousDetail x (j + 1) t = atrousApprox x j t := by
  rw [atrousDetail_succ]
  ring

/-- Two-scale synthesis difference identity: for `2 ^ (j + 1) ≤ t`,
`atrousApprox x (j + 1) t - atrousDetail x (j + 1) t = atrousApprox x j (t - 2 ^ j)`. -/
theorem atrousApprox_succ_sub_atrousDetail_succ (x : ℕ → ℝ) (j t : ℕ) (ht : 2 ^ (j + 1) ≤ t) :
    atrousApprox x (j + 1) t - atrousDetail x (j + 1) t = atrousApprox x j (t - 2 ^ j) := by
  rw [atrousApprox_succ_eq_avg x j t ht, atrousDetail_succ_eq_half_diff x j t ht]
  ring

/-- Closed-form two-block difference representation of `Analysis.atrousDetail`:
`atrousDetail x (j + 1) t` equals the difference between the recent `2 ^ j`-tap sum and the
preceding `2 ^ j`-tap sum divided by `2 ^ (j + 1)`. -/
theorem atrousDetail_succ_eq_sum_sub (x : ℕ → ℝ) (j t : ℕ) :
    atrousDetail x (j + 1) t =
      (∑ r ∈ Finset.range (2 ^ j), x (t - r) -
        ∑ r ∈ Finset.range (2 ^ j), x (t - (2 ^ j + r))) / (2 ^ (j + 1) : ℝ) := by
  rw [atrousDetail_succ, atrousApprox_def, atrousApprox_def]
  have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
  rw [hpow, Finset.sum_range_add, pow_succ]
  ring

/-! ### 2. Exact Causal Reconstruction, Strict Causality, and MODWT Bridge -/

/-- Exact pointwise causal reconstruction for the $J$-level Haar *à trous* transform: for all
`x : ℕ → ℝ` and all `J t : ℕ`,
`x t = atrousApprox x J t + ∑ j ∈ Finset.Icc 1 J, atrousDetail x j t`. -/
theorem atrous_exact_reconstruction (x : ℕ → ℝ) (J t : ℕ) :
    x t = atrousApprox x J t + ∑ j ∈ Finset.Icc 1 J, atrousDetail x j t := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ J + 1),
      add_left_comm (atrousApprox x (J + 1) t),
      atrousApprox_succ_add_atrousDetail_succ x J t, add_comm, ih]

/-- Away from the initial boundary (`2 ^ j ≤ t`), `Analysis.atrousApprox x j t` equals the
arithmetic mean of `x` over the causal interval `Finset.Icc (t + 1 - 2 ^ j) t`. -/
theorem atrousApprox_eq_sum_Icc (x : ℕ → ℝ) (j t : ℕ) (ht : 2 ^ j ≤ t) :
    atrousApprox x j t = (∑ s ∈ Finset.Icc (t + 1 - 2 ^ j) t, x s) / (2 ^ j : ℝ) := by
  rw [atrousApprox_def]
  congr 1
  refine Finset.sum_bij' (fun k _ ↦ t - k) (fun s _ ↦ t - s) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro s hs
    rw [Finset.mem_Icc] at hs
    rw [Finset.mem_range]
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    omega
  · intro s hs
    rw [Finset.mem_Icc] at hs
    omega
  · intro k _
    rfl

/-- Explicit interior causal reconstruction for `2 ^ J ≤ t`: `x t` equals the causal window
average `(∑ s ∈ Finset.Icc (t + 1 - 2 ^ J) t, x s) / (2 ^ J : ℝ)` plus the sum of detail
coefficients across scales `1 ≤ j ≤ J`. -/
theorem atrous_exact_reconstruction_of_le (x : ℕ → ℝ) (J t : ℕ) (ht : 2 ^ J ≤ t) :
    x t = (∑ s ∈ Finset.Icc (t + 1 - 2 ^ J) t, x s) / (2 ^ J : ℝ) +
      ∑ j ∈ Finset.Icc 1 J, atrousDetail x j t := by
  rw [← atrousApprox_eq_sum_Icc x J t ht]
  exact atrous_exact_reconstruction x J t

/-- Strict causality of `Analysis.atrousApprox`: for `2 ^ j ≤ t`, `atrousApprox x j t` depends
only on the values of `x` in the causal window `Finset.Icc (t + 1 - 2 ^ j) t`. -/
theorem atrousApprox_congr_window {x y : ℕ → ℝ} {j t : ℕ} (ht : 2 ^ j ≤ t)
    (h : ∀ s ∈ Finset.Icc (t + 1 - 2 ^ j) t, x s = y s) :
    atrousApprox x j t = atrousApprox y j t := by
  rw [atrousApprox_eq_sum_Icc x j t ht, atrousApprox_eq_sum_Icc y j t ht, Finset.sum_congr rfl h]

private lemma atrousDetail_congr_Icc {x y : ℕ → ℝ} {j t : ℕ}
    (h : ∀ s ∈ Finset.Icc (t + 1 - 2 ^ j) t, x s = y s) :
    atrousDetail x j t = atrousDetail y j t := by
  cases j with
  | zero => simp
  | succ j =>
    simp only [atrousDetail_succ, atrousApprox_def]
    have hpow : 2 ^ j ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : ∑ k ∈ Finset.range (2 ^ j), x (t - k) =
        ∑ k ∈ Finset.range (2 ^ j), y (t - k) := by
      refine Finset.sum_congr rfl fun k hk ↦ h _ (Finset.mem_Icc.mpr ?_)
      rw [Finset.mem_range] at hk
      omega
    have h2 : ∑ k ∈ Finset.range (2 ^ (j + 1)), x (t - k) =
        ∑ k ∈ Finset.range (2 ^ (j + 1)), y (t - k) := by
      refine Finset.sum_congr rfl fun k hk ↦ h _ (Finset.mem_Icc.mpr ?_)
      rw [Finset.mem_range] at hk
      omega
    rw [h1, h2]

/-- Strict causality of `Analysis.atrousDetail`: for `1 ≤ j` and `2 ^ j ≤ t`,
`atrousDetail x j t` depends only on the values of `x` in the causal window
`Finset.Icc (t + 1 - 2 ^ j) t`. -/
theorem atrousDetail_congr_window {x y : ℕ → ℝ} {j t : ℕ} (hj : 1 ≤ j) (ht : 2 ^ j ≤ t)
    (h : ∀ s ∈ Finset.Icc (t + 1 - 2 ^ j) t, x s = y s) :
    atrousDetail x j t = atrousDetail y j t := by
  have hpow : 2 ^ (j - 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
  have ht' : 2 ^ (j - 1) ≤ t := hpow.trans ht
  rw [atrousDetail_def, atrousDetail_def,
    atrousApprox_congr_window ht' fun s hs ↦ h s (Finset.mem_Icc.mpr ?_),
    atrousApprox_congr_window ht h]
  rw [Finset.mem_Icc] at hs
  omega

private lemma f_circShiftNegPerm_eq_zeroBased {N : ℕ} (f : Fin N → ℝ) (x : ℕ → ℝ)
    (hx : ∀ n : Fin N, x (n : ℕ) = f n) {t r : ℕ} (hrt : r ≤ t) (htN : t < N) :
    f (circShiftNegPerm N r ⟨t, htN⟩) = x (t - r) := by
  have hrN : r < N := lt_of_le_of_lt hrt htN
  have hidx : circShiftNegPerm N r ⟨t, htN⟩ = ⟨t - r, by omega⟩ := by
    ext
    rw [circShiftNegPerm_apply_val, Nat.mod_eq_of_lt hrN]
    have heq : t + (N - r) = (t - r) + N := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hidx, ← hx ⟨t - r, by omega⟩]

private lemma f_circShiftNegPerm_eq_oneBased {N : ℕ} (f : Fin N → ℝ) (x : ℕ → ℝ)
    (hx : ∀ n : Fin N, x ((n : ℕ) + 1) = f n) {t r : ℕ} (hrt : r + 1 ≤ t) (htN : t ≤ N) :
    f (circShiftNegPerm N r ⟨t - 1, by omega⟩) = x (t - r) := by
  have hrN : r < N := by omega
  have hidx : circShiftNegPerm N r ⟨t - 1, by omega⟩ = ⟨t - 1 - r, by omega⟩ := by
    ext
    rw [circShiftNegPerm_apply_val, Nat.mod_eq_of_lt hrN]
    have heq : (t - 1) + (N - r) = (t - 1 - r) + N := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hidx, ← hx ⟨t - 1 - r, by omega⟩]
  congr 1
  dsimp only
  omega

/-- Interior bridge between causal Haar *à trous* approximation and periodic Haar MODWT
approximation (0-based indexing): if `x` agrees with `f : Fin N → ℝ` on `0, ..., N - 1`, then for
all `j ≤ J` and all interior times `2 ^ J ≤ t < N`, `atrousApprox x j t` equals
`modwtApprox f j ⟨t, htN⟩`. -/
theorem atrousApprox_eq_modwtApprox {N : ℕ} (f : Fin N → ℝ) (x : ℕ → ℝ)
    (hx : ∀ n : Fin N, x (n : ℕ) = f n) {J j t : ℕ}
    (hj : j ≤ J) (htJ : 2 ^ J ≤ t) (htN : t < N) :
    atrousApprox x j t = modwtApprox f j ⟨t, htN⟩ := by
  rw [atrousApprox_def, modwtApprox_eq_sum_circShiftNegPerm]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have hpow : 2 ^ j ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hj
  exact (f_circShiftNegPerm_eq_zeroBased f x hx (by omega) htN).symm

/-- Interior bridge between causal Haar *à trous* detail and periodic Haar MODWT detail (0-based
indexing): if `x` agrees with `f : Fin N → ℝ` on `0, ..., N - 1`, then for all `j ≤ J` and all
interior times `2 ^ J ≤ t < N`, `atrousDetail x j t` equals `modwtDetail f j ⟨t, htN⟩`. -/
theorem atrousDetail_eq_modwtDetail {N : ℕ} (f : Fin N → ℝ) (x : ℕ → ℝ)
    (hx : ∀ n : Fin N, x (n : ℕ) = f n) {J j t : ℕ}
    (hj : j ≤ J) (htJ : 2 ^ J ≤ t) (htN : t < N) :
    atrousDetail x j t = modwtDetail f j ⟨t, htN⟩ := by
  cases j with
  | zero => simp
  | succ j =>
    rw [atrousDetail_succ_eq_sum_sub, modwtDetail_succ_eq_sum_circShiftNegPerm]
    have hpow : 2 ^ (j + 1) ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hj
    have hpow2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
    have hs1 : ∑ r ∈ Finset.range (2 ^ j), x (t - r) =
        ∑ r ∈ Finset.range (2 ^ j), f (circShiftNegPerm N r ⟨t, htN⟩) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      exact (f_circShiftNegPerm_eq_zeroBased f x hx (by omega) htN).symm
    have hs2 : ∑ r ∈ Finset.range (2 ^ j), x (t - (2 ^ j + r)) =
        ∑ r ∈ Finset.range (2 ^ j), f (circShiftNegPerm N (2 ^ j + r) ⟨t, htN⟩) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      exact (f_circShiftNegPerm_eq_zeroBased f x hx (by omega) htN).symm
    rw [hs1, hs2]

/-- Interior bridge between causal Haar *à trous* approximation and periodic Haar MODWT
approximation (1-based indexing): if `x ((n : ℕ) + 1) = f n` for all `n : Fin N`, then for all
`j ≤ J` and `2 ^ J ≤ t ≤ N`, `atrousApprox x j t` equals `modwtApprox f j ⟨t - 1, _⟩`. -/
theorem atrousApprox_eq_modwtApprox_oneBased {N : ℕ} (f : Fin N → ℝ) (x : ℕ → ℝ)
    (hx : ∀ n : Fin N, x ((n : ℕ) + 1) = f n) {J j t : ℕ}
    (hj : j ≤ J) (htJ : 2 ^ J ≤ t) (htN : t ≤ N) :
    atrousApprox x j t =
      modwtApprox f j ⟨t - 1, by have : 1 ≤ 2 ^ J := Nat.one_le_two_pow; omega⟩ := by
  rw [atrousApprox_def, modwtApprox_eq_sum_circShiftNegPerm]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have hpow : 2 ^ j ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hj
  exact (f_circShiftNegPerm_eq_oneBased f x hx (by omega) htN).symm

/-- Interior bridge between causal Haar *à trous* detail and periodic Haar MODWT detail (1-based
indexing): if `x ((n : ℕ) + 1) = f n` for all `n : Fin N`, then for all `j ≤ J` and
`2 ^ J ≤ t ≤ N`, `atrousDetail x j t` equals `modwtDetail f j ⟨t - 1, _⟩`. -/
theorem atrousDetail_eq_modwtDetail_oneBased {N : ℕ} (f : Fin N → ℝ) (x : ℕ → ℝ)
    (hx : ∀ n : Fin N, x ((n : ℕ) + 1) = f n) {J j t : ℕ}
    (hj : j ≤ J) (htJ : 2 ^ J ≤ t) (htN : t ≤ N) :
    atrousDetail x j t =
      modwtDetail f j ⟨t - 1, by have : 1 ≤ 2 ^ J := Nat.one_le_two_pow; omega⟩ := by
  cases j with
  | zero => simp
  | succ j =>
    rw [atrousDetail_succ_eq_sum_sub, modwtDetail_succ_eq_sum_circShiftNegPerm]
    have hpow : 2 ^ (j + 1) ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hj
    have hpow2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
    have hs1 : ∑ r ∈ Finset.range (2 ^ j), x (t - r) =
        ∑ r ∈ Finset.range (2 ^ j),
          f (circShiftNegPerm N r ⟨t - 1, by have : 1 ≤ 2 ^ J := Nat.one_le_two_pow; omega⟩) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      exact (f_circShiftNegPerm_eq_oneBased f x hx (by omega) htN).symm
    have hs2 : ∑ r ∈ Finset.range (2 ^ j), x (t - (2 ^ j + r)) =
        ∑ r ∈ Finset.range (2 ^ j),
          f (circShiftNegPerm N (2 ^ j + r)
            ⟨t - 1, by have : 1 ≤ 2 ^ J := Nat.one_le_two_pow; omega⟩) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      exact (f_circShiftNegPerm_eq_oneBased f x hx (by omega) htN).symm
    rw [hs1, hs2]

/-! ### 3. Local Scale Energies, Band Energies, and Wavelet Variance -/

/-- The causal rolling window of length `w : ℕ` ending at time `t : ℕ`, defined as the discrete
closed interval `Finset.Icc (t + 1 - w) t`. -/
def atrousCausalWindow (w t : ℕ) : Finset ℕ := Finset.Icc (t + 1 - w) t

/-- Definitional equation for `Analysis.atrousCausalWindow`. -/
theorem atrousCausalWindow_def (w t : ℕ) :
    atrousCausalWindow w t = Finset.Icc (t + 1 - w) t := rfl

/-- Membership characterization for `Analysis.atrousCausalWindow`. -/
@[simp] theorem mem_atrousCausalWindow {w t s : ℕ} :
    s ∈ atrousCausalWindow w t ↔ t + 1 - w ≤ s ∧ s ≤ t := Finset.mem_Icc

/-- A causal window of length `0` is empty. -/
@[simp] theorem atrousCausalWindow_zero (t : ℕ) : atrousCausalWindow 0 t = ∅ := by
  ext s
  simp

/-- A causal window of length `1` at time `t` is the singleton `{t}`. -/
@[simp] theorem atrousCausalWindow_one (t : ℕ) : atrousCausalWindow 1 t = {t} := by
  ext s
  simp only [mem_atrousCausalWindow, Nat.add_sub_cancel, Finset.mem_singleton]
  omega

/-- Cardinality of `Analysis.atrousCausalWindow`: for `w ≤ t`, `atrousCausalWindow w t` has
cardinality `w`. -/
@[simp] theorem card_atrousCausalWindow {w t : ℕ} (hw : w ≤ t) :
    (atrousCausalWindow w t).card = w := by
  rw [atrousCausalWindow_def, Nat.card_Icc]
  omega

/-- Local scale-`j` causal Haar *à trous* wavelet energy of `x : ℕ → ℝ` over the rolling window
of length `w : ℕ` ending at time `t : ℕ`. -/
noncomputable def atrousScaleEnergy (x : ℕ → ℝ) (j w t : ℕ) : ℝ :=
  ∑ s ∈ atrousCausalWindow w t, atrousDetail x j s ^ 2

/-- Definitional equation for `Analysis.atrousScaleEnergy`. -/
theorem atrousScaleEnergy_def (x : ℕ → ℝ) (j w t : ℕ) :
    atrousScaleEnergy x j w t = ∑ s ∈ atrousCausalWindow w t, atrousDetail x j s ^ 2 := rfl

/-- At scale `0`, `Analysis.atrousScaleEnergy` vanishes identically. -/
@[simp] theorem atrousScaleEnergy_zero_scale (x : ℕ → ℝ) (w t : ℕ) :
    atrousScaleEnergy x 0 w t = 0 := by
  simp [atrousScaleEnergy_def]

/-- Over a window of length `0`, `Analysis.atrousScaleEnergy` vanishes identically. -/
@[simp] theorem atrousScaleEnergy_zero_window (x : ℕ → ℝ) (j t : ℕ) :
    atrousScaleEnergy x j 0 t = 0 := by
  simp [atrousScaleEnergy_def]

/-- Over a window of length `1`, `Analysis.atrousScaleEnergy` reduces to `atrousDetail x j t ^ 2`.
-/
@[simp] theorem atrousScaleEnergy_one_window (x : ℕ → ℝ) (j t : ℕ) :
    atrousScaleEnergy x j 1 t = atrousDetail x j t ^ 2 := by
  simp [atrousScaleEnergy_def]

/-- On any constant signal `fun _ ↦ c`, `Analysis.atrousScaleEnergy` vanishes identically. -/
@[simp] theorem atrousScaleEnergy_const (c : ℝ) (j w t : ℕ) :
    atrousScaleEnergy (fun _ ↦ c) j w t = 0 := by
  simp [atrousScaleEnergy_def]

/-- Nonnegativity of `Analysis.atrousScaleEnergy`. -/
theorem atrousScaleEnergy_nonneg (x : ℕ → ℝ) (j w t : ℕ) :
    0 ≤ atrousScaleEnergy x j w t := by
  rw [atrousScaleEnergy_def]
  exact Finset.sum_nonneg fun s _ ↦ sq_nonneg _

/-- Strict causality of `Analysis.atrousScaleEnergy`: `atrousScaleEnergy x j w t` depends only on
the values of `x` in the causal receptive field `Finset.Icc (t + 2 - w - 2 ^ j) t`. -/
theorem atrousScaleEnergy_congr_window {x y : ℕ → ℝ} {j w t : ℕ}
    (h : ∀ s ∈ Finset.Icc (t + 2 - w - 2 ^ j) t, x s = y s) :
    atrousScaleEnergy x j w t = atrousScaleEnergy y j w t := by
  rw [atrousScaleEnergy_def, atrousScaleEnergy_def]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [mem_atrousCausalWindow] at hs
  congr 1
  refine atrousDetail_congr_Icc fun u hu ↦ h u (Finset.mem_Icc.mpr ?_)
  rw [Finset.mem_Icc] at hu
  omega

/-- Local band-limited causal Haar *à trous* wavelet energy of `x : ℕ → ℝ` summed across scales
`j ∈ B` over the rolling window of length `w : ℕ` ending at time `t : ℕ`. -/
noncomputable def atrousBandEnergy (x : ℕ → ℝ) (B : Finset ℕ) (w t : ℕ) : ℝ :=
  ∑ j ∈ B, atrousScaleEnergy x j w t

/-- Definitional equation for `Analysis.atrousBandEnergy`. -/
theorem atrousBandEnergy_def (x : ℕ → ℝ) (B : Finset ℕ) (w t : ℕ) :
    atrousBandEnergy x B w t = ∑ j ∈ B, atrousScaleEnergy x j w t := rfl

/-- Over an empty scale band `∅`, `Analysis.atrousBandEnergy` vanishes identically. -/
@[simp] theorem atrousBandEnergy_empty (x : ℕ → ℝ) (w t : ℕ) :
    atrousBandEnergy x ∅ w t = 0 := by
  simp [atrousBandEnergy_def]

/-- On a singleton scale band `{j}`, `Analysis.atrousBandEnergy` reduces to
`Analysis.atrousScaleEnergy`. -/
@[simp] theorem atrousBandEnergy_singleton (x : ℕ → ℝ) (j w t : ℕ) :
    atrousBandEnergy x {j} w t = atrousScaleEnergy x j w t := by
  simp [atrousBandEnergy_def]

/-- Over a window of length `0`, `Analysis.atrousBandEnergy` vanishes identically. -/
@[simp] theorem atrousBandEnergy_zero_window (x : ℕ → ℝ) (B : Finset ℕ) (t : ℕ) :
    atrousBandEnergy x B 0 t = 0 := by
  simp [atrousBandEnergy_def]

/-- On any constant signal `fun _ ↦ c`, `Analysis.atrousBandEnergy` vanishes identically. -/
@[simp] theorem atrousBandEnergy_const (c : ℝ) (B : Finset ℕ) (w t : ℕ) :
    atrousBandEnergy (fun _ ↦ c) B w t = 0 := by
  simp [atrousBandEnergy_def]

/-- Nonnegativity of `Analysis.atrousBandEnergy`. -/
theorem atrousBandEnergy_nonneg (x : ℕ → ℝ) (B : Finset ℕ) (w t : ℕ) :
    0 ≤ atrousBandEnergy x B w t := by
  rw [atrousBandEnergy_def]
  exact Finset.sum_nonneg fun j _ ↦ atrousScaleEnergy_nonneg x j w t

/-- Finite additivity of `Analysis.atrousBandEnergy` over disjoint scale bands `B₁` and `B₂`. -/
theorem atrousBandEnergy_union_disjoint (x : ℕ → ℝ) {B₁ B₂ : Finset ℕ}
    (h : Disjoint B₁ B₂) (w t : ℕ) :
    atrousBandEnergy x (B₁ ∪ B₂) w t =
      atrousBandEnergy x B₁ w t + atrousBandEnergy x B₂ w t := by
  rw [atrousBandEnergy_def, atrousBandEnergy_def, atrousBandEnergy_def, Finset.sum_union h]

/-- Monotonicity of `Analysis.atrousBandEnergy` under inclusion of scale bands `B₁ ⊆ B₂`. -/
theorem atrousBandEnergy_mono (x : ℕ → ℝ) {B₁ B₂ : Finset ℕ} (h : B₁ ⊆ B₂) (w t : ℕ) :
    atrousBandEnergy x B₁ w t ≤ atrousBandEnergy x B₂ w t := by
  rw [atrousBandEnergy_def, atrousBandEnergy_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun j _ _ ↦ atrousScaleEnergy_nonneg x j w t

/-- Exchange of summation order for `Analysis.atrousBandEnergy`, expressing band energy as the
window sum of per-time band energies. -/
theorem atrousBandEnergy_eq_sum_window (x : ℕ → ℝ) (B : Finset ℕ) (w t : ℕ) :
    atrousBandEnergy x B w t =
      ∑ s ∈ atrousCausalWindow w t, ∑ j ∈ B, atrousDetail x j s ^ 2 := by
  simp only [atrousBandEnergy_def, atrousScaleEnergy_def]
  exact Finset.sum_comm

/-- Strict causality of `Analysis.atrousBandEnergy`: if every scale `j ∈ B` satisfies `j ≤ J`, then
`atrousBandEnergy x B w t` depends only on `x` in the causal receptive field
`Finset.Icc (t + 2 - w - 2 ^ J) t`. -/
theorem atrousBandEnergy_congr_window {x y : ℕ → ℝ} {B : Finset ℕ} {J w t : ℕ}
    (hB : ∀ j ∈ B, j ≤ J)
    (h : ∀ s ∈ Finset.Icc (t + 2 - w - 2 ^ J) t, x s = y s) :
    atrousBandEnergy x B w t = atrousBandEnergy y B w t := by
  rw [atrousBandEnergy_def, atrousBandEnergy_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hpow : 2 ^ j ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) (hB j hj)
  exact atrousScaleEnergy_congr_window fun u hu ↦
    h u (Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hu; omega))

/-- Local scale-`j` causal Haar *à trous* wavelet variance of `x : ℕ → ℝ` over a rolling window of
length `w : ℕ` ending at time `t : ℕ`, defined as `atrousScaleEnergy x j w t / (w : ℝ)`. -/
noncomputable def atrousWaveletVariance (x : ℕ → ℝ) (j w t : ℕ) : ℝ :=
  atrousScaleEnergy x j w t / (w : ℝ)

/-- Definitional equation for `Analysis.atrousWaveletVariance`. -/
theorem atrousWaveletVariance_def (x : ℕ → ℝ) (j w t : ℕ) :
    atrousWaveletVariance x j w t = atrousScaleEnergy x j w t / (w : ℝ) := rfl

/-- At scale `0`, `Analysis.atrousWaveletVariance` vanishes identically. -/
@[simp] theorem atrousWaveletVariance_zero_scale (x : ℕ → ℝ) (w t : ℕ) :
    atrousWaveletVariance x 0 w t = 0 := by
  simp [atrousWaveletVariance_def]

/-- Over a window of length `0`, `Analysis.atrousWaveletVariance` vanishes identically. -/
@[simp] theorem atrousWaveletVariance_zero_window (x : ℕ → ℝ) (j t : ℕ) :
    atrousWaveletVariance x j 0 t = 0 := by
  simp [atrousWaveletVariance_def]

/-- Over a window of length `1`, `Analysis.atrousWaveletVariance` equals `atrousDetail x j t ^ 2`.
-/
@[simp] theorem atrousWaveletVariance_one_window (x : ℕ → ℝ) (j t : ℕ) :
    atrousWaveletVariance x j 1 t = atrousDetail x j t ^ 2 := by
  simp [atrousWaveletVariance_def]

/-- On any constant signal `fun _ ↦ c`, `Analysis.atrousWaveletVariance` vanishes identically. -/
@[simp] theorem atrousWaveletVariance_const (c : ℝ) (j w t : ℕ) :
    atrousWaveletVariance (fun _ ↦ c) j w t = 0 := by
  simp [atrousWaveletVariance_def]

/-- Nonnegativity of `Analysis.atrousWaveletVariance`. -/
theorem atrousWaveletVariance_nonneg (x : ℕ → ℝ) (j w t : ℕ) :
    0 ≤ atrousWaveletVariance x j w t := by
  rw [atrousWaveletVariance_def]
  exact div_nonneg (atrousScaleEnergy_nonneg x j w t) (Nat.cast_nonneg _)

/-! ### 4. Causal Fluctuation-to-Trend Ratio and Benchmarks -/

/-- The recent causal window of length `2 ^ i` ending at time `t : ℕ`, indexed as a tuple
`Fin (2 ^ i) → ℝ` sending `k` to `x (t + 1 - 2 ^ i + (k : ℕ))`. -/
def atrousRecentWindow (x : ℕ → ℝ) (i t : ℕ) : Fin (2 ^ i) → ℝ :=
  fun k ↦ x (t + 1 - 2 ^ i + (k : ℕ))

/-- Definitional equation for `Analysis.atrousRecentWindow`. -/
theorem atrousRecentWindow_def (x : ℕ → ℝ) (i t : ℕ) :
    atrousRecentWindow x i t = fun k : Fin (2 ^ i) ↦ x (t + 1 - 2 ^ i + (k : ℕ)) := rfl

/-- Coordinate evaluation of `Analysis.atrousRecentWindow`. -/
@[simp] theorem atrousRecentWindow_apply (x : ℕ → ℝ) (i t : ℕ) (k : Fin (2 ^ i)) :
    atrousRecentWindow x i t k = x (t + 1 - 2 ^ i + (k : ℕ)) := rfl

/-- The causal trend baseline of `x : ℕ → ℝ` at scale `i : ℕ` and time `t : ℕ`, defined as the
central order-statistic sample median of `Analysis.atrousRecentWindow x i t`. -/
noncomputable def atrousWindowMedian (x : ℕ → ℝ) (i t : ℕ) : ℝ :=
  ProbabilityTheory.centralSampleMedian (atrousRecentWindow x i t)

/-- Definitional equation for `Analysis.atrousWindowMedian`. -/
theorem atrousWindowMedian_def (x : ℕ → ℝ) (i t : ℕ) :
    atrousWindowMedian x i t =
      ProbabilityTheory.centralSampleMedian (atrousRecentWindow x i t) := rfl

/-- On any constant signal `fun _ ↦ c`, `Analysis.atrousWindowMedian` evaluates to `c`. -/
@[simp] theorem atrousWindowMedian_const (c : ℝ) (i t : ℕ) :
    atrousWindowMedian (fun _ ↦ c) i t = c := by
  rw [atrousWindowMedian_def]
  exact ProbabilityTheory.centralSampleMedian_const c

/-- At scale `0`, `Analysis.atrousWindowMedian x 0 t` recovers `x t`. -/
@[simp] theorem atrousWindowMedian_zero (x : ℕ → ℝ) (t : ℕ) :
    atrousWindowMedian x 0 t = x t := by
  rw [atrousWindowMedian_def]
  have h : atrousRecentWindow x 0 t = ![x t] := by
    ext k
    fin_cases k
    simp
  rw [h, ProbabilityTheory.centralSampleMedian_fin_one]

/-- The causal fluctuation-to-trend ratio of `x : ℕ → ℝ` across scales `1 ≤ j ≤ i` at time
`t : ℕ`, defined as
`(∑ j ∈ Finset.Icc 1 i, |atrousDetail x j t|) / |atrousWindowMedian x i t|`. -/
noncomputable def atrousFluctuationRatio (x : ℕ → ℝ) (i t : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 i, |atrousDetail x j t|) / |atrousWindowMedian x i t|

/-- Definitional equation for `Analysis.atrousFluctuationRatio`. -/
theorem atrousFluctuationRatio_def (x : ℕ → ℝ) (i t : ℕ) :
    atrousFluctuationRatio x i t =
      (∑ j ∈ Finset.Icc 1 i, |atrousDetail x j t|) / |atrousWindowMedian x i t| := rfl

/-- At scale `0`, the empty detail sum makes `Analysis.atrousFluctuationRatio x 0 t` vanish. -/
@[simp] theorem atrousFluctuationRatio_zero (x : ℕ → ℝ) (t : ℕ) :
    atrousFluctuationRatio x 0 t = 0 := by
  simp [atrousFluctuationRatio_def]

/-- Strict positivity of `Analysis.atrousWindowMedian`: if `2 ^ i ≤ t` and `x` is strictly positive
on `Finset.Icc (t + 1 - 2 ^ i) t`, then `0 < atrousWindowMedian x i t`. -/
theorem atrousWindowMedian_pos_of_pos {x : ℕ → ℝ} {i t : ℕ} (ht : 2 ^ i ≤ t)
    (hx : ∀ s ∈ Finset.Icc (t + 1 - 2 ^ i) t, 0 < x s) :
    0 < atrousWindowMedian x i t := by
  rw [atrousWindowMedian_def]
  refine ProbabilityTheory.centralSampleMedian_pos_of_forall_pos fun k ↦ ?_
  rw [atrousRecentWindow_apply]
  refine hx _ (Finset.mem_Icc.mpr ?_)
  have hk : (k : ℕ) < 2 ^ i := k.isLt
  have hpow : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  omega

/-- When `2 ^ i ≤ t` and `x` is strictly positive on `Finset.Icc (t + 1 - 2 ^ i) t`, the absolute
value around the median denominator drops out:
`atrousFluctuationRatio x i t =
  (∑ j ∈ Finset.Icc 1 i, |atrousDetail x j t|) / atrousWindowMedian x i t`. -/
theorem atrousFluctuationRatio_eq_div_of_pos {x : ℕ → ℝ} {i t : ℕ} (ht : 2 ^ i ≤ t)
    (hx : ∀ s ∈ Finset.Icc (t + 1 - 2 ^ i) t, 0 < x s) :
    atrousFluctuationRatio x i t =
      (∑ j ∈ Finset.Icc 1 i, |atrousDetail x j t|) / atrousWindowMedian x i t := by
  rw [atrousFluctuationRatio_def, abs_of_pos (atrousWindowMedian_pos_of_pos ht hx)]

/-- Nonnegativity of `Analysis.atrousFluctuationRatio` for all signals, scales, and times. -/
theorem atrousFluctuationRatio_nonneg (x : ℕ → ℝ) (i t : ℕ) :
    0 ≤ atrousFluctuationRatio x i t := by
  rw [atrousFluctuationRatio_def]
  exact div_nonneg (Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (abs_nonneg _)

/-- Positive scale invariance of `Analysis.atrousFluctuationRatio`: multiplying `x` by any
`c > 0` leaves `atrousFluctuationRatio x i t` unchanged. -/
theorem atrousFluctuationRatio_smul_pos {c : ℝ} (hc : 0 < c) (x : ℕ → ℝ) (i t : ℕ) :
    atrousFluctuationRatio (fun s ↦ c * x s) i t = atrousFluctuationRatio x i t := by
  rw [atrousFluctuationRatio_def, atrousFluctuationRatio_def]
  have hnum : ∑ j ∈ Finset.Icc 1 i, |atrousDetail (fun s ↦ c * x s) j t| =
      c * ∑ j ∈ Finset.Icc 1 i, |atrousDetail x j t| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [atrousDetail_smul, abs_mul, abs_of_pos hc]
  have hwin : atrousRecentWindow (fun s ↦ c * x s) i t =
      fun k ↦ c * atrousRecentWindow x i t k := rfl
  have hmed : |atrousWindowMedian (fun s ↦ c * x s) i t| =
      c * |atrousWindowMedian x i t| := by
    rw [atrousWindowMedian_def, hwin,
      ProbabilityTheory.centralSampleMedian_smul hc.le (atrousRecentWindow x i t),
      ← atrousWindowMedian_def, abs_mul, abs_of_pos hc]
  rw [hnum, hmed, mul_div_mul_left _ _ hc.ne']

/-- On any constant signal `fun _ ↦ c`, `Analysis.atrousFluctuationRatio` vanishes identically. -/
@[simp] theorem atrousFluctuationRatio_const (c : ℝ) (i t : ℕ) :
    atrousFluctuationRatio (fun _ ↦ c) i t = 0 := by
  simp [atrousFluctuationRatio_def]

/-- Strict causality of `Analysis.atrousFluctuationRatio`: for `2 ^ i ≤ t`,
`atrousFluctuationRatio x i t` depends only on the values of `x` in `Finset.Icc (t + 1 - 2 ^ i) t`.
-/
theorem atrousFluctuationRatio_congr_window {x y : ℕ → ℝ} {i t : ℕ} (ht : 2 ^ i ≤ t)
    (h : ∀ s ∈ Finset.Icc (t + 1 - 2 ^ i) t, x s = y s) :
    atrousFluctuationRatio x i t = atrousFluctuationRatio y i t := by
  rw [atrousFluctuationRatio_def, atrousFluctuationRatio_def]
  have hnum : ∑ j ∈ Finset.Icc 1 i, |atrousDetail x j t| =
      ∑ j ∈ Finset.Icc 1 i, |atrousDetail y j t| := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hpow : 2 ^ j ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hj.2
    congr 1
    exact atrousDetail_congr_window hj.1 (hpow.trans ht) fun s hs ↦
      h s (Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hs; omega))
  have hwin : atrousRecentWindow x i t = atrousRecentWindow y i t := by
    ext k
    rw [atrousRecentWindow_apply, atrousRecentWindow_apply]
    refine h _ (Finset.mem_Icc.mpr ?_)
    have hk : (k : ℕ) < 2 ^ i := k.isLt
    have hpow : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    omega
  rw [hnum, atrousWindowMedian_def, atrousWindowMedian_def, hwin]

private lemma orderStatistic_of_monotone {n : ℕ} (k : Fin n) {w : Fin n → ℝ} (hw : Monotone w) :
    TauCeti.orderStatistic k w = w k := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.orderStatistic_le_iff]
    have hsub : Finset.Iic k ⊆ Finset.univ.filter fun i : Fin n ↦ w i ≤ w k := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hw (Finset.mem_Iic.mp hi)⟩
    have hcard : (k : ℕ) + 1 ≤ Finset.card (Finset.univ.filter fun i : Fin n ↦ w i ≤ w k) := by
      simpa [Fin.card_Iic] using Finset.card_le_card hsub
    omega
  · refine not_lt.mp fun hlt ↦ ?_
    rw [TauCeti.orderStatistic_lt_iff] at hlt
    have hsub : (Finset.univ.filter fun i : Fin n ↦ w i < w k) ⊆ Finset.Iio k := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_Iio]
      exact lt_of_not_ge fun hki ↦ not_lt_of_ge (hw hki) hi.2
    have hcard : Finset.card (Finset.univ.filter fun i : Fin n ↦ w i < w k) ≤ (k : ℕ) := by
      simpa [Fin.card_Iio] using Finset.card_le_card hsub
    omega

/-- Closed-form 4-point evaluation of `Analysis.atrousFluctuationRatio x 2 t` at any time `t ≥ 3`
in terms of `x (t - 3), x (t - 2), x (t - 1), x t`. -/
theorem atrousFluctuationRatio_two_eq (x : ℕ → ℝ) {t : ℕ} (ht : 3 ≤ t) :
    atrousFluctuationRatio x 2 t =
      (|(x t - x (t - 1)) / 2| + |(x t + x (t - 1) - x (t - 2) - x (t - 3)) / 4|) /
        |ProbabilityTheory.centralSampleMedian ![x (t - 3), x (t - 2), x (t - 1), x t]| := by
  rw [atrousFluctuationRatio_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self,
    Finset.sum_singleton]
  have ha1 : atrousApprox x 1 t = (x t + x (t - 1)) / 2 := by
    rw [atrousApprox_def]
    simp [Finset.sum_range_succ]
  have ha2 : atrousApprox x 2 t = (x t + x (t - 1) + x (t - 2) + x (t - 3)) / 4 := by
    rw [atrousApprox_def]
    simp [Finset.sum_range_succ]
    ring
  have hd1 : atrousDetail x 1 t = (x t - x (t - 1)) / 2 := by
    rw [atrousDetail_succ, atrousApprox_zero, ha1]
    ring
  have hd2 : atrousDetail x 2 t = (x t + x (t - 1) - x (t - 2) - x (t - 3)) / 4 := by
    rw [atrousDetail_succ, ha1, ha2]
    ring
  have hwin : atrousRecentWindow x 2 t = ![x (t - 3), x (t - 2), x (t - 1), x t] := by
    ext k
    rw [atrousRecentWindow_apply]
    fin_cases k <;> dsimp <;> congr 1 <;> omega
  rw [hd1, hd2, atrousWindowMedian_def, hwin]

/-- Concrete 4-point increasing-trend benchmark: on the causal window `(100, 102, 106, 112)` at
scale `i = 2` and time `t = 3`, the detail magnitudes are `3` and `4` and the sample median is
`104`, yielding `atrousFluctuationRatio x 2 3 = 7 / 104`. -/
theorem atrousFluctuationRatio_benchmark_increasing :
    let x : ℕ → ℝ := fun n ↦ match n with
      | 0 => 100
      | 1 => 102
      | 2 => 106
      | 3 => 112
      | _ => 0
    atrousFluctuationRatio x 2 3 = 7 / 104 := by
  intro x
  rw [atrousFluctuationRatio_two_eq x (by omega)]
  have hwin : (![x (3 - 3), x (3 - 2), x (3 - 1), x 3] : Fin 4 → ℝ) = ![100, 102, 106, 112] := by
    ext k
    fin_cases k <;> simp [x]
  have hmono : Monotone (![100, 102, 106, 112] : Fin 4 → ℝ) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all <;> norm_num
  have hmed : ProbabilityTheory.centralSampleMedian (![100, 102, 106, 112] : Fin 4 → ℝ) =
      104 := by
    rw [ProbabilityTheory.centralSampleMedian_two_mul 2,
      orderStatistic_of_monotone ⟨1, by omega⟩ hmono,
      orderStatistic_of_monotone ⟨2, by omega⟩ hmono]
    norm_num
  rw [hwin, hmed]
  norm_num [x]

/-- Concrete 4-point oscillating benchmark: on the causal window `(100, 101, 100, 101)` at scale
`i = 2` and time `t = 3`, the detail magnitudes are `1 / 2` and `0` and the sample median is
`201 / 2`, yielding `atrousFluctuationRatio x 2 3 = 1 / 201`. -/
theorem atrousFluctuationRatio_benchmark_oscillating :
    let x : ℕ → ℝ := fun n ↦ match n with
      | 0 => 100
      | 1 => 101
      | 2 => 100
      | 3 => 101
      | _ => 0
    atrousFluctuationRatio x 2 3 = 1 / 201 := by
  intro x
  rw [atrousFluctuationRatio_two_eq x (by omega)]
  have hwin : (![x (3 - 3), x (3 - 2), x (3 - 1), x 3] : Fin 4 → ℝ) = ![100, 101, 100, 101] := by
    ext k
    fin_cases k <;> simp [x]
  have hperm : (![100, 101, 100, 101] : Fin 4 → ℝ) ∘ Equiv.swap (1 : Fin 4) 2 =
      ![100, 100, 101, 101] := by
    ext k
    fin_cases k <;> simp [Equiv.swap_apply_def]
  have hmono : Monotone (![100, 100, 101, 101] : Fin 4 → ℝ) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all <;> norm_num
  have hmed : ProbabilityTheory.centralSampleMedian (![100, 101, 100, 101] : Fin 4 → ℝ) =
      201 / 2 := by
    rw [← ProbabilityTheory.centralSampleMedian_comp_perm _ (Equiv.swap (1 : Fin 4) 2), hperm,
      ProbabilityTheory.centralSampleMedian_two_mul 2,
      orderStatistic_of_monotone ⟨1, by omega⟩ hmono,
      orderStatistic_of_monotone ⟨2, by omega⟩ hmono]
    norm_num
  rw [hwin, hmed]
  norm_num [x]

end Analysis
