/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
public import TauCeti.Analysis.Fourier.L2Multiplier

import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.BandLimited
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Dyadic Smooth Fourier Multipliers, Discrete Young Inequality, and Vishik Threshold Sums

This module develops three reusable harmonic-analysis and sequence-space pillars on
finite-dimensional real inner product spaces `E`, complex Banach or Hilbert spaces `F`, and
discrete `ℓ^r` spaces:

1. **Dyadic smooth shell cutoffs and Generalized Bernstein / Dyadic Fourier Multiplier Theorem**:
   Given a bump function `φ : ContDiffBump (0 : E)` generating the inhomogeneous Littlewood–Paley
   partition `φ.inhomogeneousLittlewoodPaley`, we construct the radial smooth shell cutoff
   `ContDiffBump.dyadicShellCutoff φ : E → ℝ` equal to `1` on `{ξ | φ.rIn / 2 ≤ ‖ξ‖ ≤ φ.rOut}` and
   supported in `{ξ | φ.rIn / 4 ≤ ‖ξ‖ ≤ 2 * φ.rOut}`. For any symbol `m : E → ℂ` smooth away from
   the origin (`ContDiffOn ℝ ∞ m {0}ᶜ`), its `j`-th dyadic localized Schwartz symbol
   `ContDiffBump.dyadicSymbolCutoff φ hm j : 𝓢(E, ℂ)` satisfies `η_j * ψ_j = ψ_j` for `j ≥ 1`.
   Whenever `m` obeys the dyadic annulus derivative bounds `‖D^k m ξ‖ ≤ A / 2^{jk}` for `k ≤ N`
   with `Module.finrank ℝ E < 2 * N` (in particular for `N = Module.finrank ℝ E + 1`), the kernel
   `𝓕⁻ (φ.dyadicSymbolCutoff hm j)` has `L¹` norm bounded by `C * A` uniformly in `j`, `m`, and `A`.
   Consequently, the localized multiplier maps any Littlewood–Paley block `Δ_j u` belonging to `L^p`
   (`1 ≤ p ≤ ∞`) into `L^p` with norm at most `C * A * ‖Δ_j u‖_p`. When `F` is a complex Hilbert
   space and `mLp : Lp ℂ ∞ volume` agrees a.e. with `m`, the `j`-th block of
   `Lp.fourierMultiplierCLM F mLp f` (`j ≥ 1`) coincides with this localized multiplier on `Δ_j f`,
   and the low-frequency block `Δ_0 (Lp.fourierMultiplierCLM F mLp f)` obeys the `L² → L^∞` bound
   `‖g‖_∞ ≤ C * ‖mLp‖_∞ * ‖f‖_2`.
2. **Discrete Young convolution inequality on `lp` (`ℤ` and `ℕ`)**:
   For `1 ≤ r ≤ ∞`, a nonnegative summable kernel `K : ℤ → ℝ`, and `b ∈ ℓ^r(ℤ)` or `b ∈ ℓ^r(ℕ)`,
   the discrete convolution `(K * b)_j = ∑' q, K (j - q) * b q` is summable at every index, belongs
   to `ℓ^r`, and satisfies `‖K * b‖_{ℓ^r} ≤ (∑' k : ℤ, K k) * ‖b‖_{ℓ^r}`, with a direct domination
   form for sequences `0 ≤ a j ≤ C * ∑' q : ℕ, K (j - q) * b q`.
3. **Vishik logarithmic threshold sum and sharp linear-growth witnesses**:
   For every `A : ℝ`, `q ↦ min 1 (Real.exp A * (2 : ℝ) ^ (-|q|))` is summable on `ℤ`; for `A ≥ 0`
   its sum satisfies the sharp two-sided linear bounds
   `(2 / Real.log 2) * A - 1 ≤ 2 * ⌊A / Real.log 2⌋₊ + 1 ≤ ∑' q : ℤ, min 1 (exp A * 2^{-|q|}) ≤
   (2 / Real.log 2) * A + 7` (in fact `+ 5`), equals `3` at `A = 0`, and admits no uniform upper
   bound in `A ≥ 0`.

## Main declarations

* `ContDiffBump.dyadicShellCutoff`: smooth radial annulus cutoff equal to `1` on
  `φ.rIn / 2 ≤ ‖ξ‖ ≤ φ.rOut` and supported in `φ.rIn / 4 ≤ ‖ξ‖ ≤ 2 * φ.rOut`.
* `ContDiffBump.dyadicSymbolCutoff`: localized Schwartz symbol `η(2^{-j} • ·) • m`.
* `ContDiffBump.exists_integral_norm_fourierInv_dyadicSymbolCutoff_le`,
  `ContDiffBump.exists_integral_norm_fourierInv_dyadicSymbolCutoff_le_succ_finrank`: scale-invariant
  `L¹` kernel bounds for dyadically localized smooth symbols.
* `TemperedDistribution.exists_fourierMultiplierCLM_dyadicSymbolCutoff_eq_and_norm_le`:
  generalized Bernstein / dyadic multiplier `L^p` bound on any complex Banach space `F`.
* `TemperedDistribution.littlewoodPaleyBlock_lpFourierMultiplierCLM_eq`,
  `TemperedDistribution.exists_littlewoodPaleyBlock_lpFourierMultiplierCLM_eq_and_norm_le`,
  `TemperedDistribution.exists_littlewoodPaleyBlock_lpFourierMultiplierCLM_eq_and_norm_le_succ`:
  identification and `L^p` bound for `Δ_j (T_m f)` (`j ≥ 1`) on complex Hilbert spaces `F`.
* `TemperedDistribution.exists_littlewoodPaleyBlock_zero_lpFourierMultiplierCLM_eq_and_norm_le`:
  low-frequency `L² → L^∞` bound for `Δ_0 (T_m f)`.
* `lp.memℓp_convInt`, `lp.norm_convInt_le`, `lp.memℓp_convNat`, `lp.norm_convNat_le`,
  `lp.memℓp_of_le_mul_convNat`, `lp.norm_le_of_le_mul_convNat`: discrete Young convolution bounds.
* `Real.summable_min_one_exp_mul_two_zpow_neg_abs`,
  `Real.tsum_min_one_exp_mul_two_zpow_neg_abs_le`,
  `Real.two_mul_floor_add_one_le_tsum_min_one_exp_mul_two_zpow_neg_abs`,
  `Real.linear_sub_one_le_tsum_min_one_exp_mul_two_zpow_neg_abs`: Vishik logarithmic threshold sum
  bounds and sharpness witnesses.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal FourierTransform LineDeriv NNReal SchwartzMap

/-! ### Smooth dyadic shell cutoffs and localized Schwartz symbols -/

namespace ContDiffBump

section ShellCutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  (φ : ContDiffBump (0 : E))

/-- The outer bump function of `ContDiffBump.dyadicShellCutoff`, equal to `1` on
`closedBall 0 φ.rOut` and supported in `ball 0 (2 * φ.rOut)`. -/
private def dyadicShellOuter : ContDiffBump (0 : E) :=
  ⟨φ.rOut, 2 * φ.rOut, φ.rOut_pos, by linarith [φ.rOut_pos]⟩

/-- The inner bump function of `ContDiffBump.dyadicShellCutoff`, equal to `1` on
`closedBall 0 (φ.rIn / 4)` and supported in `ball 0 (φ.rIn / 2)`. -/
private def dyadicShellInner : ContDiffBump (0 : E) :=
  ⟨φ.rIn / 4, φ.rIn / 2, by linarith [φ.rIn_pos], by linarith [φ.rIn_pos]⟩

/-- A smooth radial shell cutoff built from `φ`: it equals `1` on the annulus
`φ.rIn / 2 ≤ ‖ξ‖ ≤ φ.rOut` and vanishes for `‖ξ‖ ≤ φ.rIn / 4` and for `‖ξ‖ ≥ 2 * φ.rOut`.
Rescaling by `2^{-j}` gives a cutoff equal to `1` on the support of
`φ.inhomogeneousLittlewoodPaley j` for every `j ≥ 1`. -/
def dyadicShellCutoff (ξ : E) : ℝ :=
  φ.dyadicShellOuter ξ - φ.dyadicShellInner ξ

/-- Definitional unfolding of `ContDiffBump.dyadicShellCutoff`. -/
theorem dyadicShellCutoff_def (ξ : E) :
    φ.dyadicShellCutoff ξ =
      (⟨φ.rOut, 2 * φ.rOut, φ.rOut_pos, by linarith [φ.rOut_pos]⟩ : ContDiffBump (0 : E)) ξ -
        (⟨φ.rIn / 4, φ.rIn / 2, by linarith [φ.rIn_pos], by linarith [φ.rIn_pos]⟩ :
          ContDiffBump (0 : E)) ξ := by
  rfl

/-- The dyadic shell cutoff is smooth of every order. -/
@[fun_prop]
theorem contDiff_dyadicShellCutoff {n : ℕ∞} : ContDiff ℝ n φ.dyadicShellCutoff :=
  φ.dyadicShellOuter.contDiff.sub φ.dyadicShellInner.contDiff

/-- The dyadic shell cutoff vanishes on `closedBall 0 (φ.rIn / 4)`. -/
theorem dyadicShellCutoff_eq_zero_of_norm_le {ξ : E} (hξ : ‖ξ‖ ≤ φ.rIn / 4) :
    φ.dyadicShellCutoff ξ = 0 := by
  have hOut : φ.dyadicShellOuter ξ = 1 :=
    φ.dyadicShellOuter.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by
      change ‖ξ‖ ≤ φ.rOut
      linarith [φ.rIn_pos, φ.rIn_lt_rOut]))
  have hIn : φ.dyadicShellInner ξ = 1 :=
    φ.dyadicShellInner.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hξ)
  rw [dyadicShellCutoff, hOut, hIn, sub_self]

/-- The dyadic shell cutoff vanishes at the origin. -/
@[simp, grind =]
theorem dyadicShellCutoff_zero : φ.dyadicShellCutoff 0 = 0 :=
  φ.dyadicShellCutoff_eq_zero_of_norm_le (by rw [norm_zero]; linarith [φ.rIn_pos])

/-- The dyadic shell cutoff vanishes outside `ball 0 (2 * φ.rOut)`. -/
theorem dyadicShellCutoff_eq_zero_of_le_norm {ξ : E} (hξ : 2 * φ.rOut ≤ ‖ξ‖) :
    φ.dyadicShellCutoff ξ = 0 := by
  have hOut : φ.dyadicShellOuter ξ = 0 :=
    φ.dyadicShellOuter.zero_of_le_dist (by rwa [dist_zero_right])
  have hIn : φ.dyadicShellInner ξ = 0 :=
    φ.dyadicShellInner.zero_of_le_dist (by
      rw [dist_zero_right]
      change φ.rIn / 2 ≤ ‖ξ‖
      linarith [φ.rIn_pos, φ.rIn_lt_rOut])
  rw [dyadicShellCutoff, hOut, hIn, sub_self]

/-- The dyadic shell cutoff equals `1` on the annulus `φ.rIn / 2 ≤ ‖ξ‖ ≤ φ.rOut`. -/
theorem dyadicShellCutoff_eq_one {ξ : E} (hlo : φ.rIn / 2 ≤ ‖ξ‖) (hhi : ‖ξ‖ ≤ φ.rOut) :
    φ.dyadicShellCutoff ξ = 1 := by
  have hOut : φ.dyadicShellOuter ξ = 1 :=
    φ.dyadicShellOuter.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hhi)
  have hIn : φ.dyadicShellInner ξ = 0 :=
    φ.dyadicShellInner.zero_of_le_dist (by rwa [dist_zero_right])
  rw [dyadicShellCutoff, hOut, hIn, sub_zero]

/-- The topological support of `φ.dyadicShellCutoff` lies in the closed annulus
`φ.rIn / 4 ≤ ‖ξ‖ ≤ 2 * φ.rOut`. -/
theorem tsupport_dyadicShellCutoff_subset :
    tsupport φ.dyadicShellCutoff ⊆ {ξ | φ.rIn / 4 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 * φ.rOut} := by
  refine closure_minimal (fun ξ hξ ↦ ⟨?_, ?_⟩) ?_
  · by_contra h
    exact hξ (φ.dyadicShellCutoff_eq_zero_of_norm_le (not_le.1 h).le)
  · by_contra h
    exact hξ (φ.dyadicShellCutoff_eq_zero_of_le_norm (not_le.1 h).le)
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)

/-- For every `j ≥ 1`, the rescaled shell cutoff `ξ ↦ φ.dyadicShellCutoff (2^{-j} • ξ)` equals `1`
on the support of `φ.inhomogeneousLittlewoodPaley j`, hence multiplies it identically. -/
theorem dyadicShellCutoff_scale_mul_inhomogeneousLittlewoodPaley {j : ℕ} (hj : 1 ≤ j) (ξ : E) :
    φ.dyadicShellCutoff (((2 : ℝ) ^ j)⁻¹ • ξ) * φ.inhomogeneousLittlewoodPaley j ξ =
      φ.inhomogeneousLittlewoodPaley j ξ := by
  by_cases hξ : ξ ∈ tsupport (φ.inhomogeneousLittlewoodPaley j)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have hann := φ.tsupport_inhomogeneousLittlewoodPaley_succ_subset k hξ
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have hnorm : ‖((2 : ℝ) ^ (k + 1))⁻¹ • ξ‖ = ‖ξ‖ / (2 : ℝ) ^ (k + 1) := by
      rw [norm_smul, norm_inv, norm_pow, Real.norm_two, inv_mul_eq_div]
    have hlo : φ.rIn / 2 ≤ ‖((2 : ℝ) ^ (k + 1))⁻¹ • ξ‖ := by
      rw [hnorm, le_div_iff₀ h2]
      calc φ.rIn / 2 * (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * φ.rIn := by rw [pow_succ]; ring
        _ ≤ ‖ξ‖ := hann.1
    have hhi : ‖((2 : ℝ) ^ (k + 1))⁻¹ • ξ‖ ≤ φ.rOut := by
      rw [hnorm, div_le_iff₀ h2]
      linarith [hann.2]
    rw [φ.dyadicShellCutoff_eq_one hlo hhi, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hξ, mul_zero]

end ShellCutoff

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (φ : ContDiffBump (0 : E))

/-- The dyadic shell cutoff has compact support. -/
theorem hasCompactSupport_dyadicShellCutoff : HasCompactSupport φ.dyadicShellCutoff :=
  (isCompact_closedBall (0 : E) (2 * φ.rOut)).of_isClosed_subset (isClosed_tsupport _)
    (φ.tsupport_dyadicShellCutoff_subset.trans fun _ h ↦ mem_closedBall_zero_iff.2 h.2)

/-- Rescaled derivative bounds for `ξ ↦ φ.dyadicShellCutoff (2^{-j} • ξ)`: the `k`-th derivative is
bounded by `B / 2^{jk}` uniformly in `j : ℕ`. -/
theorem exists_norm_iteratedFDeriv_dyadicShellCutoff_scale_le (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (j : ℕ) (ξ : E),
      ‖iteratedFDeriv ℝ k (fun y ↦ φ.dyadicShellCutoff (((2 : ℝ) ^ j)⁻¹ • y)) ξ‖ ≤
        B / (2 ^ j : ℝ) ^ k := by
  obtain ⟨M, -, hM⟩ := φ.hasCompactSupport_dyadicShellCutoff.exists_bound_iteratedFDeriv
    (φ.contDiff_dyadicShellCutoff (n := ⊤)) k
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM k le_rfl 0)
  refine ⟨M, hM0, fun j ξ ↦ ?_⟩
  rw [iteratedFDeriv_comp_const_smul (((2 : ℝ) ^ j)⁻¹) (φ.contDiff_dyadicShellCutoff (n := k)),
    norm_smul, norm_pow, norm_inv, norm_pow, Real.norm_two, inv_pow, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (hM k le_rfl _) (by positivity)

private lemma contDiff_dyadicShellCutoff_scale_smul {m : E → ℂ} (hm : ContDiffOn ℝ ∞ m {0}ᶜ)
    (j : ℕ) : ContDiff ℝ ∞ (fun ξ ↦ φ.dyadicShellCutoff (((2 : ℝ) ^ j)⁻¹ • ξ) • m ξ) := by
  refine contDiff_iff_contDiffAt.2 fun ξ ↦ ?_
  rcases eq_or_ne ξ 0 with rfl | hξ
  · refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
    have hr : (0 : ℝ) < (φ.rIn / 4) * (2 : ℝ) ^ j := by
      have := φ.rIn_pos; positivity
    filter_upwards [ball_mem_nhds (0 : E) hr] with y hy
    have hnorm : ‖((2 : ℝ) ^ j)⁻¹ • y‖ ≤ φ.rIn / 4 := by
      rw [norm_smul, norm_inv, norm_pow, Real.norm_two, inv_mul_eq_div,
        div_le_iff₀ (by positivity)]
      exact (mem_ball_zero_iff.1 hy).le
    rw [φ.dyadicShellCutoff_eq_zero_of_norm_le hnorm, zero_smul]
  · exact ((φ.contDiff_dyadicShellCutoff (n := ⊤)).comp
      (contDiff_const_smul _)).contDiffAt.smul (hm.contDiffAt (isOpen_compl_singleton.mem_nhds hξ))

private lemma hasCompactSupport_dyadicShellCutoff_scale_smul (m : E → ℂ) (j : ℕ) :
    HasCompactSupport (fun ξ ↦ φ.dyadicShellCutoff (((2 : ℝ) ^ j)⁻¹ • ξ) • m ξ) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E) ((2 * φ.rOut) * (2 : ℝ) ^ j)) fun ξ hξ ↦ by
    have hlt : (2 * φ.rOut) * (2 : ℝ) ^ j < ‖ξ‖ := not_le.1 (by simpa [mem_closedBall_zero_iff]
      using hξ)
    have hnorm : 2 * φ.rOut ≤ ‖((2 : ℝ) ^ j)⁻¹ • ξ‖ := by
      rw [norm_smul, norm_inv, norm_pow, Real.norm_two, inv_mul_eq_div,
        le_div_iff₀ (by positivity)]
      exact hlt.le
    rw [φ.dyadicShellCutoff_eq_zero_of_le_norm hnorm, zero_smul]

/-- The **dyadic localized Schwartz symbol** `σ_j(ξ) = η(2^{-j} • ξ) • m(ξ)` associated to a bump
function `φ` and a symbol `m : E → ℂ` smooth away from the origin. It agrees with `m` on the
support of `φ.inhomogeneousLittlewoodPaley j` for `j ≥ 1`, and is supported in the dyadic annulus
`(φ.rIn / 4) * 2^j ≤ ‖ξ‖ ≤ (2 * φ.rOut) * 2^j`. -/
def dyadicSymbolCutoff {m : E → ℂ} (hm : ContDiffOn ℝ ∞ m {0}ᶜ) (j : ℕ) : 𝓢(E, ℂ) :=
  (φ.hasCompactSupport_dyadicShellCutoff_scale_smul m j).toSchwartzMap
    (φ.contDiff_dyadicShellCutoff_scale_smul hm j)

/-- Evaluation of `ContDiffBump.dyadicSymbolCutoff`. -/
@[simp, grind =]
theorem dyadicSymbolCutoff_apply {m : E → ℂ} (hm : ContDiffOn ℝ ∞ m {0}ᶜ) (j : ℕ) (ξ : E) :
    φ.dyadicSymbolCutoff hm j ξ = φ.dyadicShellCutoff (((2 : ℝ) ^ j)⁻¹ • ξ) • m ξ := by
  rfl

/-- Coercion of `ContDiffBump.dyadicSymbolCutoff` to a function `E → ℂ`. -/
theorem dyadicSymbolCutoff_def {m : E → ℂ} (hm : ContDiffOn ℝ ∞ m {0}ᶜ) (j : ℕ) :
    ⇑(φ.dyadicSymbolCutoff hm j) = fun ξ ↦ φ.dyadicShellCutoff (((2 : ℝ) ^ j)⁻¹ • ξ) • m ξ := by
  rfl

/-- The topological support of the rescaled shell cutoff lies in
`(φ.rIn / 4) * 2^j ≤ ‖ξ‖ ≤ (2 * φ.rOut) * 2^j`. -/
private lemma tsupport_dyadicShellCutoff_scale_subset (j : ℕ) :
    tsupport (fun ξ : E ↦ φ.dyadicShellCutoff (((2 : ℝ) ^ j)⁻¹ • ξ)) ⊆
      {ξ | (φ.rIn / 4) * (2 : ℝ) ^ j ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 * φ.rOut) * (2 : ℝ) ^ j} := by
  refine closure_minimal (fun ξ hξ ↦ ⟨?_, ?_⟩) ?_
  · by_contra h
    have hnorm : ‖((2 : ℝ) ^ j)⁻¹ • ξ‖ ≤ φ.rIn / 4 := by
      rw [norm_smul, norm_inv, norm_pow, Real.norm_two, inv_mul_eq_div,
        div_le_iff₀ (by positivity)]
      exact (not_le.1 h).le
    exact hξ (φ.dyadicShellCutoff_eq_zero_of_norm_le hnorm)
  · by_contra h
    have hnorm : 2 * φ.rOut ≤ ‖((2 : ℝ) ^ j)⁻¹ • ξ‖ := by
      rw [norm_smul, norm_inv, norm_pow, Real.norm_two, inv_mul_eq_div,
        le_div_iff₀ (by positivity)]
      exact (not_le.1 h).le
    exact hξ (φ.dyadicShellCutoff_eq_zero_of_le_norm hnorm)
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)

/-- The topological support of `φ.dyadicSymbolCutoff hm j` is contained in the dyadic annulus
`(φ.rIn / 4) * 2^j ≤ ‖ξ‖ ≤ (2 * φ.rOut) * 2^j`. -/
theorem tsupport_dyadicSymbolCutoff_subset {m : E → ℂ} (hm : ContDiffOn ℝ ∞ m {0}ᶜ) (j : ℕ) :
    tsupport (φ.dyadicSymbolCutoff hm j) ⊆
      {ξ | (φ.rIn / 4) * (2 : ℝ) ^ j ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 * φ.rOut) * (2 : ℝ) ^ j} := by
  rw [dyadicSymbolCutoff_def]
  exact (tsupport_smul_subset_left _ _).trans (φ.tsupport_dyadicShellCutoff_scale_subset j)

/-- The support of `φ.dyadicSymbolCutoff hm j` is contained in `closedBall 0 ((2 * φ.rOut) * 2^j)`.
-/
theorem support_dyadicSymbolCutoff_subset_closedBall {m : E → ℂ} (hm : ContDiffOn ℝ ∞ m {0}ᶜ)
    (j : ℕ) :
    Function.support (φ.dyadicSymbolCutoff hm j) ⊆
      closedBall 0 ((2 * φ.rOut) * (2 : ℝ) ^ j) :=
  (subset_tsupport _).trans
    ((φ.tsupport_dyadicSymbolCutoff_subset hm j).trans fun _ h ↦ mem_closedBall_zero_iff.2 h.2)

/-- Scale-invariant derivative bounds for `φ.dyadicSymbolCutoff hm j`: if `m` obeys
`‖D^k m ξ‖ ≤ A / 2^{jk}` for `k ≤ N` on the dyadic annulus `(φ.rIn / 4) * 2^j ≤ ‖ξ‖ ≤
(2 * φ.rOut) * 2^j`, then `‖D^k (φ.dyadicSymbolCutoff hm j) ξ‖ ≤ C * A / 2^{jk}` for all `k ≤ N`
and all `ξ : E`, with `C ≥ 0` depending only on `φ` and `N`. -/
theorem exists_norm_iteratedFDeriv_dyadicSymbolCutoff_le (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : E → ℂ} (hm : ContDiffOn ℝ ∞ m {0}ᶜ) {j : ℕ} {A : ℝ}, 0 ≤ A →
      (∀ k ≤ N, ∀ ξ : E, (φ.rIn / 4) * (2 : ℝ) ^ j ≤ ‖ξ‖ →
        ‖ξ‖ ≤ (2 * φ.rOut) * (2 : ℝ) ^ j →
          ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / (2 ^ j : ℝ) ^ k) →
      ∀ k ≤ N, ∀ ξ : E,
        ‖iteratedFDeriv ℝ k (φ.dyadicSymbolCutoff hm j) ξ‖ ≤ C * A / (2 ^ j : ℝ) ^ k := by
  choose B hB0 hB using φ.exists_norm_iteratedFDeriv_dyadicShellCutoff_scale_le
  let c : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B i
  have hc0 : ∀ k, 0 ≤ c k := fun k ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hB0 i)
  refine ⟨∑ k ∈ Finset.range (N + 1), c k, Finset.sum_nonneg fun k _ ↦ hc0 k,
    fun {m} hm {j} {A} hA hmA k hk ξ ↦ ?_⟩
  have hC0 : 0 ≤ ∑ r ∈ Finset.range (N + 1), c r := Finset.sum_nonneg fun r _ ↦ hc0 r
  rw [dyadicSymbolCutoff_def]
  by_cases hξ : ξ ∈ tsupport (fun y : E ↦ φ.dyadicShellCutoff (((2 : ℝ) ^ j)⁻¹ • y))
  · have hann := φ.tsupport_dyadicShellCutoff_scale_subset j hξ
    have hξ0 : 0 < ‖ξ‖ := (mul_pos (by linarith [φ.rIn_pos]) (by positivity)).trans_le hann.1
    have hU : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
    have hξU : ξ ∈ ({0}ᶜ : Set E) := norm_pos_iff.1 hξ0
    have hleib := norm_iteratedFDerivWithin_smul_le
      ((φ.contDiff_dyadicShellCutoff (n := ⊤)).comp
        (contDiff_const_smul (((2 : ℝ) ^ j)⁻¹))).contDiffOn hm
      hU.uniqueDiffOn hξU (n := k) (mod_cast le_top)
    simp only [iteratedFDerivWithin_of_isOpen _ hU hξU] at hleib
    refine hleib.trans ?_
    have hstep : ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun y : E ↦ φ.dyadicShellCutoff (((2 : ℝ) ^ j)⁻¹ • y)) ξ‖ *
          ‖iteratedFDeriv ℝ (k - i) m ξ‖ ≤ c k * A / (2 ^ j : ℝ) ^ k := by
      simp only [c, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hmξ := hmA (k - i) ((Nat.sub_le k i).trans hk) ξ hann.1 hann.2
      calc (k.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun y : E ↦ φ.dyadicShellCutoff (((2 : ℝ) ^ j)⁻¹ • y)) ξ‖ *
            ‖iteratedFDeriv ℝ (k - i) m ξ‖
          ≤ (k.choose i : ℝ) * (B i / (2 ^ j : ℝ) ^ i) * (A / (2 ^ j : ℝ) ^ (k - i)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hB i j ξ) (Nat.cast_nonneg _)) hmξ
              (norm_nonneg _) ?_
            have := hB0 i
            positivity
        _ = (k.choose i : ℝ) * B i * A / (2 ^ j : ℝ) ^ k := by
            rw [← Nat.add_sub_cancel' hik, pow_add]
            simp only [Nat.add_sub_cancel_left]
            field_simp
    refine hstep.trans ?_
    gcongr
    exact Finset.single_le_sum (fun r _ ↦ hc0 r) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  · have hzero : (fun y : E ↦ φ.dyadicShellCutoff (((2 : ℝ) ^ j)⁻¹ • y) • m y) =ᶠ[𝓝 ξ]
        fun _ ↦ (0 : ℂ) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hξ] with y hy
      simp [hy]
    rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hzero k).eq_of_nhds]
    rcases k with _ | k
    · simp only [norm_iteratedFDeriv_zero, norm_zero]
      positivity
    · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]
      positivity

end FiniteDimensional

section KernelL1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (φ : ContDiffBump (0 : E))

/-- **Scale-invariant `L¹` kernel estimate for dyadically localized smooth symbols.**
For any `N : ℕ` with `Module.finrank ℝ E < 2 * N`, there exists `C ≥ 0` (depending only on `E`,
`φ`, and `N`) such that for any `m : E → ℂ` smooth away from `0`, any `j : ℕ`, and any `A ≥ 0`
controlling `‖D^k m ξ‖ ≤ A / 2^{jk}` for `k ≤ N` on the dyadic annulus
`(φ.rIn / 4) * 2^j ≤ ‖ξ‖ ≤ (2 * φ.rOut) * 2^j`, the inverse Fourier transform of
`φ.dyadicSymbolCutoff hm j` satisfies `∫ x, ‖𝓕⁻ (φ.dyadicSymbolCutoff hm j) x‖ ≤ C * A`. -/
theorem exists_integral_norm_fourierInv_dyadicSymbolCutoff_le {N : ℕ}
    (hN : Module.finrank ℝ E < 2 * N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : E → ℂ} (hm : ContDiffOn ℝ ∞ m {0}ᶜ) {j : ℕ} {A : ℝ}, 0 ≤ A →
      (∀ k ≤ N, ∀ ξ : E, (φ.rIn / 4) * (2 : ℝ) ^ j ≤ ‖ξ‖ →
        ‖ξ‖ ≤ (2 * φ.rOut) * (2 : ℝ) ^ j →
          ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / (2 ^ j : ℝ) ^ k) →
      ∫ x, ‖𝓕⁻ (φ.dyadicSymbolCutoff hm j) x‖ ≤ C * A := by
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨C₀, hC₀, hK⟩ :=
    SchwartzMap.exists_integral_norm_fourierInv_le_of_support_subset (H := ℂ) b hN
  obtain ⟨D, hD, hderiv⟩ := φ.exists_norm_iteratedFDeriv_dyadicSymbolCutoff_le N
  set s : ℝ := max 1 ((2 * φ.rOut) ^ N)
  have hs : 0 ≤ s := zero_le_one.trans (le_max_left _ _)
  refine ⟨C₀ * (s * D), mul_nonneg hC₀ (mul_nonneg hs hD), fun {m} hm {j} {A} hA hmA ↦ ?_⟩
  set t : ℝ := (2 * φ.rOut) * (2 : ℝ) ^ j
  have ht : 0 < t := mul_pos (by linarith [φ.rOut_pos]) (by positivity)
  have hbound : ∫ x, ‖𝓕⁻ (φ.dyadicSymbolCutoff hm j) x‖ ≤ C₀ * (s * D * A) := by
    refine hK (φ.dyadicSymbolCutoff hm j) ht (φ.support_dyadicSymbolCutoff_subset_closedBall hm j)
      (fun ξ ↦ ?_) (fun i ξ ↦ ?_)
    · have h0 := hderiv hm hA hmA 0 (Nat.zero_le N) ξ
      rw [norm_iteratedFDeriv_zero, pow_zero, div_one] at h0
      calc ‖φ.dyadicSymbolCutoff hm j ξ‖ ≤ D * A := h0
        _ = 1 * (D * A) := (one_mul _).symm
        _ ≤ s * (D * A) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ = s * D * A := by ring
    · rw [← LineDeriv.iteratedLineDerivOp_const_eq_iter_lineDerivOp,
        SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
      have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
      have hop : ‖iteratedFDeriv ℝ N (φ.dyadicSymbolCutoff hm j : E → ℂ) ξ (fun _ ↦ b i)‖ ≤
          ‖iteratedFDeriv ℝ N (φ.dyadicSymbolCutoff hm j : E → ℂ) ξ‖ := by
        simpa [hbi] using
          (iteratedFDeriv ℝ N (φ.dyadicSymbolCutoff hm j : E → ℂ) ξ).le_opNorm (fun _ ↦ b i)
      refine hop.trans ((hderiv hm hA hmA N le_rfl ξ).trans ?_)
      have htN : t ^ N = (2 * φ.rOut) ^ N * (2 ^ j : ℝ) ^ N := mul_pow _ _ _
      have hrOut := φ.rOut_pos
      rw [htN, div_le_div_iff₀ (by positivity) (by positivity)]
      calc D * A * ((2 * φ.rOut) ^ N * (2 ^ j : ℝ) ^ N)
          = (2 * φ.rOut) ^ N * (D * A) * (2 ^ j : ℝ) ^ N := by ring
        _ ≤ s * (D * A) * (2 ^ j : ℝ) ^ N := by
            gcongr
            exact le_max_right _ _
        _ = s * D * A * (2 ^ j : ℝ) ^ N := by ring
  linarith

/-- Specialization of `ContDiffBump.exists_integral_norm_fourierInv_dyadicSymbolCutoff_le` to
`N = Module.finrank ℝ E + 1` (the `C^{d+1}` regularity threshold). -/
theorem exists_integral_norm_fourierInv_dyadicSymbolCutoff_le_succ_finrank :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : E → ℂ} (hm : ContDiffOn ℝ ∞ m {0}ᶜ) {j : ℕ} {A : ℝ}, 0 ≤ A →
      (∀ k ≤ Module.finrank ℝ E + 1, ∀ ξ : E, (φ.rIn / 4) * (2 : ℝ) ^ j ≤ ‖ξ‖ →
        ‖ξ‖ ≤ (2 * φ.rOut) * (2 : ℝ) ^ j →
          ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / (2 ^ j : ℝ) ^ k) →
      ∫ x, ‖𝓕⁻ (φ.dyadicSymbolCutoff hm j) x‖ ≤ C * A :=
  φ.exists_integral_norm_fourierInv_dyadicSymbolCutoff_le (N := Module.finrank ℝ E + 1) (by omega)

end KernelL1

end ContDiffBump

/-! ### Generalized Bernstein / dyadic smooth Fourier multiplier theorem -/

namespace TemperedDistribution

section Banach

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- For a temperate-growth symbol `m` smooth away from `0` and any `j ≥ 1`, applying the `j`-th
Littlewood–Paley block to `T_m u` equals applying the localized Schwartz multiplier
`φ.dyadicSymbolCutoff hm j` to `Δ_j u`. -/
theorem littlewoodPaleyBlock_fourierMultiplierCLM_eq_dyadicSymbolCutoff
    (φ : ContDiffBump (0 : E)) {m : E → ℂ} (hm : ContDiffOn ℝ ∞ m {0}ᶜ)
    (hmTG : m.HasTemperateGrowth) {j : ℕ} (hj : 1 ≤ j) (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ j (fourierMultiplierCLM F m u) =
      fourierMultiplierCLM F (φ.dyadicSymbolCutoff hm j) (littlewoodPaleyBlock F φ j u) := by
  rw [littlewoodPaleyBlock_apply, littlewoodPaleyBlock_apply,
    fourierMultiplierCLM_fourierMultiplierCLM_apply hmTG
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j),
    fourierMultiplierCLM_fourierMultiplierCLM_apply
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j)
      (φ.dyadicSymbolCutoff hm j).hasTemperateGrowth]
  congr 2
  funext ξ
  simp only [Pi.mul_apply, ContDiffBump.dyadicSymbolCutoff_apply, Complex.real_smul]
  have hmul := φ.dyadicShellCutoff_scale_mul_inhomogeneousLittlewoodPaley hj ξ
  calc m ξ * (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)
      = m ξ * ((φ.dyadicShellCutoff (((2 : ℝ) ^ j)⁻¹ • ξ) *
          φ.inhomogeneousLittlewoodPaley j ξ : ℝ) : ℂ) := by rw [hmul]
    _ = (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) *
          ((φ.dyadicShellCutoff (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ) * m ξ) := by push_cast; ring

variable [CompleteSpace F]

/-- **Generalized Bernstein / Dyadic Smooth Fourier Multiplier Theorem (Banach-space form).**
Let `φ : ContDiffBump (0 : E)` and `Module.finrank ℝ E < 2 * N`. There exists `C ≥ 0` (depending
only on `E`, `φ`, and `N`) such that for any `m : E → ℂ` smooth away from `0`, any `j ≥ 1`, any
`A ≥ 0` with `‖D^k m ξ‖ ≤ A / 2^{jk}` for `k ≤ N` on `(φ.rIn / 4) * 2^j ≤ ‖ξ‖ ≤
(2 * φ.rOut) * 2^j`, any `1 ≤ p ≤ ∞`, and any tempered distribution `u : 𝓢'(E, F)` whose `j`-th
Littlewood–Paley block is represented by `f_j : Lp F p volume`, the localized multiplier
`fourierMultiplierCLM F (φ.dyadicSymbolCutoff hm j) (Δ_j u)` is represented by `g : Lp F p volume`
with `‖g‖ ≤ C * A * ‖f_j‖`. -/
theorem exists_fourierMultiplierCLM_dyadicSymbolCutoff_eq_and_norm_le
    (φ : ContDiffBump (0 : E)) {N : ℕ} (hN : Module.finrank ℝ E < 2 * N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : E → ℂ} (hm : ContDiffOn ℝ ∞ m {0}ᶜ) {j : ℕ}, 1 ≤ j →
      ∀ {A : ℝ}, 0 ≤ A →
      (∀ k ≤ N, ∀ ξ : E, (φ.rIn / 4) * (2 : ℝ) ^ j ≤ ‖ξ‖ →
        ‖ξ‖ ≤ (2 * φ.rOut) * (2 : ℝ) ^ j →
          ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / (2 ^ j : ℝ) ^ k) →
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : 𝓢'(E, F)) (f_j : Lp F p (volume : Measure E)),
        littlewoodPaleyBlock F φ j u = f_j →
        ∃ g : Lp F p (volume : Measure E),
          fourierMultiplierCLM F (φ.dyadicSymbolCutoff hm j) (littlewoodPaleyBlock F φ j u) = g ∧
            ‖g‖ ≤ C * A * ‖f_j‖ := by
  obtain ⟨C, hC, hL1⟩ := φ.exists_integral_norm_fourierInv_dyadicSymbolCutoff_le hN
  refine ⟨C, hC, fun {m} hm {j} _ {A} hA hmA {p} _ u f_j hfj ↦ ?_⟩
  obtain ⟨g, hg, hgnorm⟩ := exists_fourierMultiplierCLM_eq_and_norm_le
    (φ.dyadicSymbolCutoff hm j) f_j
  refine ⟨g, hfj.symm ▸ hg, ?_⟩
  have hK : ∫ x, ‖𝓕⁻ (φ.dyadicSymbolCutoff hm j : E → ℂ) x‖ ≤ C * A := by
    simpa [SchwartzMap.fourierInv_coe] using hL1 hm hA hmA
  exact hgnorm.trans (mul_le_mul_of_nonneg_right hK (norm_nonneg f_j))

/-- Specialization of
`TemperedDistribution.exists_fourierMultiplierCLM_dyadicSymbolCutoff_eq_and_norm_le` to
`N = Module.finrank ℝ E + 1`. -/
theorem exists_fourierMultiplierCLM_dyadicSymbolCutoff_eq_and_norm_le_succ_finrank
    (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : E → ℂ} (hm : ContDiffOn ℝ ∞ m {0}ᶜ) {j : ℕ}, 1 ≤ j →
      ∀ {A : ℝ}, 0 ≤ A →
      (∀ k ≤ Module.finrank ℝ E + 1, ∀ ξ : E, (φ.rIn / 4) * (2 : ℝ) ^ j ≤ ‖ξ‖ →
        ‖ξ‖ ≤ (2 * φ.rOut) * (2 : ℝ) ^ j →
          ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / (2 ^ j : ℝ) ^ k) →
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : 𝓢'(E, F)) (f_j : Lp F p (volume : Measure E)),
        littlewoodPaleyBlock F φ j u = f_j →
        ∃ g : Lp F p (volume : Measure E),
          fourierMultiplierCLM F (φ.dyadicSymbolCutoff hm j) (littlewoodPaleyBlock F φ j u) = g ∧
            ‖g‖ ≤ C * A * ‖f_j‖ :=
  exists_fourierMultiplierCLM_dyadicSymbolCutoff_eq_and_norm_le (F := F) φ
    (N := Module.finrank ℝ E + 1) (by omega)

end Banach

section Hilbert

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

private lemma memLp_top_ofReal_inhomogeneousLittlewoodPaley (φ : ContDiffBump (0 : E)) (j : ℕ) :
    MemLp (fun ξ : E ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) (∞ : ℝ≥0∞) (volume : Measure E) :=
  memLp_top_of_bound
    (Complex.continuous_ofReal.comp
      (φ.contDiff_inhomogeneousLittlewoodPaley (n := ⊤) j).continuous).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun ξ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact φ.abs_inhomogeneousLittlewoodPaley_le_one j ξ)

/-- For a bounded multiplier symbol `mLp : Lp ℂ ∞ volume` agreeing a.e. with a symbol `m : E → ℂ`
smooth away from `0`, any `j ≥ 1`, and any `f ∈ L²(E, F)`, the `j`-th Littlewood–Paley block of
`Lp.fourierMultiplierCLM F mLp f` equals the localized Schwartz multiplier
`fourierMultiplierCLM F (φ.dyadicSymbolCutoff hm j)` applied to `Δ_j f`. -/
theorem littlewoodPaleyBlock_lpFourierMultiplierCLM_eq (φ : ContDiffBump (0 : E))
    {m : E → ℂ} (hm : ContDiffOn ℝ ∞ m {0}ᶜ) (mLp : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure E))
    (hmLp : (mLp : E → ℂ) =ᵐ[volume] m) {j : ℕ} (hj : 1 ≤ j) (f : Lp F 2 (volume : Measure E)) :
    littlewoodPaleyBlock F φ j (Lp.fourierMultiplierCLM F mLp f : 𝓢'(E, F)) =
      fourierMultiplierCLM F (φ.dyadicSymbolCutoff hm j)
        (littlewoodPaleyBlock F φ j (f : 𝓢'(E, F))) := by
  let ψ : E → ℂ := fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)
  have hψTG : ψ.HasTemperateGrowth := φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j
  have hψMem : MemLp ψ (∞ : ℝ≥0∞) (volume : Measure E) :=
    memLp_top_ofReal_inhomogeneousLittlewoodPaley φ j
  let σ : 𝓢(E, ℂ) := φ.dyadicSymbolCutoff hm j
  rw [littlewoodPaleyBlock_apply, littlewoodPaleyBlock_apply,
    Lp.fourierMultiplierCLM_toTemperedDistribution_eq _ hψTG hψMem,
    Lp.fourierMultiplierCLM_toTemperedDistribution_eq _ hψTG hψMem,
    Lp.fourierMultiplierCLM_toTemperedDistribution_eq _ σ.hasTemperateGrowth (σ.memLp (∞ : ℝ≥0∞)),
    Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply,
    Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply]
  congr 3
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := (∞ : ℝ≥0∞)) (hψMem.toLp ψ) mLp,
    Lp.coeFn_lpSMul (r := (∞ : ℝ≥0∞)) ((σ.memLp (∞ : ℝ≥0∞)).toLp σ) (hψMem.toLp ψ),
    hψMem.coeFn_toLp, (σ.memLp (∞ : ℝ≥0∞)).coeFn_toLp, hmLp] with ξ h1 h2 h3 h4 h5
  rw [h1, h2, Pi.smul_apply', Pi.smul_apply', h3, h4, h5]
  simp only [smul_eq_mul, ψ, σ, ContDiffBump.dyadicSymbolCutoff_apply, Complex.real_smul]
  have hmul := φ.dyadicShellCutoff_scale_mul_inhomogeneousLittlewoodPaley hj ξ
  calc (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) * m ξ
      = ((φ.dyadicShellCutoff (((2 : ℝ) ^ j)⁻¹ • ξ) *
          φ.inhomogeneousLittlewoodPaley j ξ : ℝ) : ℂ) * m ξ := by rw [hmul]
    _ = (φ.dyadicShellCutoff (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ) * m ξ *
          (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) := by push_cast; ring

/-- **Generalized Bernstein / Dyadic Smooth Fourier Multiplier Theorem (`L²`-multiplier form).**
Let `φ : ContDiffBump (0 : E)` and `Module.finrank ℝ E < 2 * N`. There exists `C ≥ 0` (depending
only on `E`, `φ`, and `N`) such that for any `m : E → ℂ` smooth away from `0`, any
`mLp : Lp ℂ ∞ volume` agreeing a.e. with `m`, any `j ≥ 1`, any `A ≥ 0` with
`‖D^k m ξ‖ ≤ A / 2^{jk}` for `k ≤ N` on `(φ.rIn / 4) * 2^j ≤ ‖ξ‖ ≤ (2 * φ.rOut) * 2^j`, any
`1 ≤ p ≤ ∞`, and any `f ∈ L²(E, F)` whose `j`-th block is represented by `f_j ∈ L^p(E, F)`, the
block `Δ_j (Lp.fourierMultiplierCLM F mLp f)` is represented by `g ∈ L^p(E, F)` with
`‖g‖ ≤ C * A * ‖f_j‖`. -/
theorem exists_littlewoodPaleyBlock_lpFourierMultiplierCLM_eq_and_norm_le
    (φ : ContDiffBump (0 : E)) {N : ℕ} (hN : Module.finrank ℝ E < 2 * N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : E → ℂ}, ContDiffOn ℝ ∞ m {0}ᶜ →
      ∀ (mLp : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure E)), (mLp : E → ℂ) =ᵐ[volume] m →
      ∀ {j : ℕ}, 1 ≤ j → ∀ {A : ℝ}, 0 ≤ A →
      (∀ k ≤ N, ∀ ξ : E, (φ.rIn / 4) * (2 : ℝ) ^ j ≤ ‖ξ‖ →
        ‖ξ‖ ≤ (2 * φ.rOut) * (2 : ℝ) ^ j →
          ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / (2 ^ j : ℝ) ^ k) →
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp F 2 (volume : Measure E))
        (f_j : Lp F p (volume : Measure E)),
        littlewoodPaleyBlock F φ j (f : 𝓢'(E, F)) = f_j →
        ∃ g : Lp F p (volume : Measure E),
          littlewoodPaleyBlock F φ j (Lp.fourierMultiplierCLM F mLp f : 𝓢'(E, F)) = g ∧
            ‖g‖ ≤ C * A * ‖f_j‖ := by
  obtain ⟨C, hC, hM⟩ := exists_fourierMultiplierCLM_dyadicSymbolCutoff_eq_and_norm_le (F := F) φ hN
  refine ⟨C, hC, fun {m} hm mLp hmLp {j} hj {A} hA hmA {p} _ f f_j hfj ↦ ?_⟩
  obtain ⟨g, hg, hgnorm⟩ := hM hm hj hA hmA (f : 𝓢'(E, F)) f_j hfj
  exact ⟨g, (littlewoodPaleyBlock_lpFourierMultiplierCLM_eq φ hm mLp hmLp hj f).trans hg, hgnorm⟩

/-- Specialization of
`TemperedDistribution.exists_littlewoodPaleyBlock_lpFourierMultiplierCLM_eq_and_norm_le` to
`N = Module.finrank ℝ E + 1`. -/
theorem exists_littlewoodPaleyBlock_lpFourierMultiplierCLM_eq_and_norm_le_succ
    (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : E → ℂ}, ContDiffOn ℝ ∞ m {0}ᶜ →
      ∀ (mLp : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure E)), (mLp : E → ℂ) =ᵐ[volume] m →
      ∀ {j : ℕ}, 1 ≤ j → ∀ {A : ℝ}, 0 ≤ A →
      (∀ k ≤ Module.finrank ℝ E + 1, ∀ ξ : E, (φ.rIn / 4) * (2 : ℝ) ^ j ≤ ‖ξ‖ →
        ‖ξ‖ ≤ (2 * φ.rOut) * (2 : ℝ) ^ j →
          ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / (2 ^ j : ℝ) ^ k) →
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp F 2 (volume : Measure E))
        (f_j : Lp F p (volume : Measure E)),
        littlewoodPaleyBlock F φ j (f : 𝓢'(E, F)) = f_j →
        ∃ g : Lp F p (volume : Measure E),
          littlewoodPaleyBlock F φ j (Lp.fourierMultiplierCLM F mLp f : 𝓢'(E, F)) = g ∧
            ‖g‖ ≤ C * A * ‖f_j‖ :=
  exists_littlewoodPaleyBlock_lpFourierMultiplierCLM_eq_and_norm_le (F := F) φ
    (N := Module.finrank ℝ E + 1) (by omega)

/-- **Low-frequency `L² → L^∞` Fourier multiplier estimate.**
There exists `C ≥ 0` (depending only on `E`, `F`, and `φ`) such that for any bounded multiplier
symbol `mLp : Lp ℂ ∞ volume` and any `f : Lp F 2 volume`, the low-frequency block
`Δ_0 (Lp.fourierMultiplierCLM F mLp f)` is represented by `g : Lp F ∞ volume` with
`‖g‖ ≤ C * ‖mLp‖ * ‖f‖`. -/
theorem exists_littlewoodPaleyBlock_zero_lpFourierMultiplierCLM_eq_and_norm_le
    (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (mLp : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure E))
      (f : Lp F 2 (volume : Measure E)),
      ∃ g : Lp F (∞ : ℝ≥0∞) (volume : Measure E),
        littlewoodPaleyBlock F φ 0 (Lp.fourierMultiplierCLM F mLp f : 𝓢'(E, F)) = g ∧
          ‖g‖ ≤ C * ‖mLp‖ * ‖f‖ := by
  obtain ⟨C, hC, hB⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le_of_le (F := F) φ
    (p := 2) (r := (∞ : ℝ≥0∞)) le_top
  refine ⟨C, hC, fun mLp f ↦ ?_⟩
  let ψ : E → ℂ := fun ξ ↦ (φ.inhomogeneousLittlewoodPaley 0 ξ : ℂ)
  have hψTG : ψ.HasTemperateGrowth := φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley 0
  have hψMem : MemLp ψ (∞ : ℝ≥0∞) (volume : Measure E) :=
    memLp_top_ofReal_inhomogeneousLittlewoodPaley φ 0
  let h : Lp F 2 (volume : Measure E) :=
    Lp.fourierMultiplierCLM F (hψMem.toLp ψ) (Lp.fourierMultiplierCLM F mLp f)
  have hh : littlewoodPaleyBlock F φ 0 (Lp.fourierMultiplierCLM F mLp f : 𝓢'(E, F)) = h := by
    rw [littlewoodPaleyBlock_apply, Lp.fourierMultiplierCLM_toTemperedDistribution_eq _ hψTG hψMem]
  obtain ⟨g, hg, hgnorm⟩ := hB 0 _ h hh
  refine ⟨g, hg, ?_⟩
  have hψNorm : ‖hψMem.toLp ψ‖ ≤ 1 := by
    rw [Lp.norm_toLp]
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
    rw [ENNReal.ofReal_one, eLpNorm_exponent_top hψMem.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (by simpa [ψ, Real.norm_eq_abs] using φ.abs_inhomogeneousLittlewoodPaley_le_one 0 ξ)
  have hhNorm : ‖h‖ ≤ ‖mLp‖ * ‖f‖ :=
    (Lp.norm_fourierMultiplierCLM_apply_le _ _).trans <|
      (mul_le_mul_of_nonneg_right hψNorm (norm_nonneg _)).trans <| by
        rw [one_mul]
        exact Lp.norm_fourierMultiplierCLM_apply_le mLp f
  calc ‖g‖ ≤ C * 2 ^ (Module.finrank ℝ E * ((2 : ℝ≥0∞).toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹) * (0 : ℕ)) *
          ‖h‖ := hgnorm
    _ = C * ‖h‖ := by simp
    _ ≤ C * (‖mLp‖ * ‖f‖) := mul_le_mul_of_nonneg_left hhNorm hC
    _ = C * ‖mLp‖ * ‖f‖ := by ring

end Hilbert

end TemperedDistribution

/-! ### Discrete Young convolution inequality on `lp` (`ℤ` and `ℕ`) -/

namespace lp

section DiscreteYoung

private lemma isAddLeftInvariant_count_int : (Measure.count : Measure ℤ).IsAddLeftInvariant :=
  ⟨fun a ↦ Measure.ext fun s _ ↦ by
    rw [Measure.map_apply (measurable_const_add a) .of_discrete,
      Measure.count_apply .of_discrete, Measure.count_apply .of_discrete]
    exact congrArg ENat.toENNReal (Set.encard_preimage_of_bijective (Equiv.addLeft a).bijective s)⟩

private lemma isNegInvariant_count_int : (Measure.count : Measure ℤ).IsNegInvariant :=
  ⟨Measure.ext fun s _ ↦ by
    rw [Measure.neg_apply, Measure.count_apply .of_discrete, Measure.count_apply .of_discrete]
    exact congrArg ENat.toENNReal (Set.encard_preimage_of_bijective (Equiv.neg ℤ).bijective s)⟩

private lemma lconvolution_count_int (f g : ℤ → ℝ≥0∞) (j : ℤ) :
    MeasureTheory.lconvolution f g Measure.count j = ∑' q : ℤ, f (j - q) * g q := by
  rw [MeasureTheory.lconvolution_def, lintegral_count,
    ← (Equiv.subLeft j).tsum_eq (fun q ↦ f (j - q) * g q)]
  congr 1
  ext a
  simp [Equiv.subLeft_apply, neg_add_eq_sub]

private lemma tsum_int_ennreal (f : ℤ → ℝ≥0∞) :
    ∑' k : ℤ, f k = (∑' n : ℕ, f (n : ℤ)) + ∑' n : ℕ, f (Int.negSucc n) := by
  have h1 : HasSum (fun n : ℕ ↦ f (n : ℤ)) (∑' n : ℕ, f (n : ℤ)) := CompleteLattice.summable.hasSum
  have h2 : HasSum (fun n : ℕ ↦ f (-(n + 1 : ℤ))) (∑' n : ℕ, f (Int.negSucc n)) := by
    have heq : (fun n : ℕ ↦ f (-(n + 1 : ℤ))) = fun n : ℕ ↦ f (Int.negSucc n) := by
      ext n; rfl
    rw [heq]
    exact CompleteLattice.summable.hasSum
  exact (HasSum.of_nat_of_neg_add_one (f := f) h1 h2).tsum_eq

private lemma enorm_apply_le_eLpNorm_count {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (f : α → ℝ≥0∞) (i : α) : f i ≤ eLpNorm f r Measure.count := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rcases eq_or_ne r (∞ : ℝ≥0∞) with rfl | hr_top
  · rw [eLpNorm_count_top]
    simpa only [eNorm_eq_self] using le_iSup f i
  · have hr' : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
    rw [eLpNorm_count_eq_tsum hr0 hr_top]
    have h1 : f i ^ r.toReal ≤ ∑' k, ‖f k‖ₑ ^ r.toReal := by
      simpa only [eNorm_eq_self] using le_tsum (fun k ↦ f k ^ r.toReal) i
    calc f i = (f i ^ r.toReal) ^ (1 / r.toReal) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hr'.ne', ENNReal.rpow_one]
      _ ≤ (∑' k, ‖f k‖ₑ ^ r.toReal) ^ (1 / r.toReal) :=
          ENNReal.rpow_le_rpow h1 (by positivity)

private lemma eLpNorm_lconvolution_int_le {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {K : ℤ → ℝ} (hK0 : ∀ k, 0 ≤ K k) (hK : Summable K) (b : lp (fun _ : ℤ ↦ ℝ) r) :
    eLpNorm (MeasureTheory.lconvolution (fun k ↦ ENNReal.ofReal (K k)) (fun q ↦ ‖b q‖ₑ)
      Measure.count) r Measure.count ≤ ENNReal.ofReal (∑' k : ℤ, K k) * ‖b‖ₑ := by
  have : (Measure.count : Measure ℤ).IsAddLeftInvariant := isAddLeftInvariant_count_int
  have : (Measure.count : Measure ℤ).IsNegInvariant := isNegInvariant_count_int
  have hY := MeasureTheory.eLpNorm_lconvolution_le (μ := (Measure.count : Measure ℤ))
    (f := fun k ↦ ENNReal.ofReal (K k)) (g := fun q ↦ ‖b q‖ₑ)
    (p := 1) (q := r) (r := r) le_rfl Fact.out (by rw [inv_one])
    AEMeasurable.of_discrete AEMeasurable.of_discrete
  have hK1 : eLpNorm (fun k : ℤ ↦ ENNReal.ofReal (K k)) 1 Measure.count =
      ENNReal.ofReal (∑' k : ℤ, K k) := by
    rw [eLpNorm_count_eq_tsum one_ne_zero ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, ENNReal.rpow_one, div_one, eNorm_eq_self]
    exact (ENNReal.ofReal_tsum_of_nonneg hK0 hK).symm
  have hb : eLpNorm (fun q : ℤ ↦ ‖b q‖ₑ) r Measure.count = ‖b‖ₑ := by
    rw [eLpNorm_eNorm (⇑b) AEStronglyMeasurable.of_discrete, lp.eLpNorm_count]
  rwa [hK1, hb] at hY

/-- **Summability of discrete `ℤ`-convolution.** If `K : ℤ → ℝ` is nonnegative and summable and
`b ∈ ℓ^r(ℤ)` (`1 ≤ r ≤ ∞`), then `q ↦ K (j - q) * b q` is summable for every `j : ℤ`. -/
theorem summable_convInt_mul {r : ℝ≥0∞} [Fact (1 ≤ r)] {K : ℤ → ℝ} (hK0 : ∀ k, 0 ≤ K k)
    (hK : Summable K) (b : lp (fun _ : ℤ ↦ ℝ) r) (j : ℤ) :
    Summable (fun q : ℤ ↦ K (j - q) * b q) := by
  refine Summable.of_norm ?_
  have hlt : MeasureTheory.lconvolution (fun k ↦ ENNReal.ofReal (K k)) (fun q ↦ ‖b q‖ₑ)
      Measure.count j < (∞ : ℝ≥0∞) :=
    (enorm_apply_le_eLpNorm_count _ j).trans_lt <|
      (eLpNorm_lconvolution_int_le hK0 hK b).trans_lt <|
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top
  rw [lconvolution_count_int] at hlt
  have hterm : ∀ q : ℤ, ENNReal.ofReal (K (j - q)) * ‖b q‖ₑ =
      ((‖K (j - q) * b q‖₊ : ℝ≥0) : ℝ≥0∞) := fun q ↦ by
    calc ENNReal.ofReal (K (j - q)) * ‖b q‖ₑ
        = ‖K (j - q)‖ₑ * ‖b q‖ₑ := by
            congr 1
            rw [← ofReal_norm, Real.norm_of_nonneg (hK0 (j - q))]
      _ = ((‖K (j - q) * b q‖₊ : ℝ≥0) : ℝ≥0∞) := by rw [← eNorm_mul, eNorm_eq_nnNorm]
  simp_rw [hterm] at hlt
  exact NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 hlt.ne)

private lemma enorm_convInt_le_lconvolution {r : ℝ≥0∞} {K : ℤ → ℝ} (hK0 : ∀ k, 0 ≤ K k)
    (b : lp (fun _ : ℤ ↦ ℝ) r) (j : ℤ) :
    ‖∑' q : ℤ, K (j - q) * b q‖ₑ ≤
      MeasureTheory.lconvolution (fun k ↦ ENNReal.ofReal (K k)) (fun q ↦ ‖b q‖ₑ)
        Measure.count j := by
  rw [lconvolution_count_int]
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun q ↦ ?_)
  rw [eNorm_mul, ← ofReal_norm, Real.norm_of_nonneg (hK0 _)]

/-- **Discrete Young convolution inequality on `ℤ` (`Memℓp`).** For `1 ≤ r ≤ ∞`, a nonnegative
summable kernel `K : ℤ → ℝ`, and `b ∈ ℓ^r(ℤ)`, the convolution `j ↦ ∑' q : ℤ, K (j - q) * b q`
belongs to `ℓ^r(ℤ)`. -/
theorem memℓp_convInt {r : ℝ≥0∞} [Fact (1 ≤ r)] {K : ℤ → ℝ} (hK0 : ∀ k, 0 ≤ K k)
    (hK : Summable K) (b : lp (fun _ : ℤ ↦ ℝ) r) :
    Memℓp (fun j : ℤ ↦ ∑' q : ℤ, K (j - q) * b q) r := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rw [memℓp_iff_eLpNorm_count_lt_top hr0]
  have hmono : eLpNorm (fun j : ℤ ↦ ∑' q : ℤ, K (j - q) * b q) r Measure.count ≤
      eLpNorm (MeasureTheory.lconvolution (fun k ↦ ENNReal.ofReal (K k)) (fun q ↦ ‖b q‖ₑ)
        Measure.count) r Measure.count :=
    eLpNorm_mono_eNorm .of_discrete fun j ↦ by
      simpa only [eNorm_eq_self] using enorm_convInt_le_lconvolution hK0 b j
  exact hmono.trans_lt <|
    (eLpNorm_lconvolution_int_le hK0 hK b).trans_lt <|
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top

/-- **Discrete Young convolution inequality on `ℤ` (norm bound).** For `1 ≤ r ≤ ∞`, a nonnegative
summable kernel `K : ℤ → ℝ`, and `b ∈ ℓ^r(ℤ)`,
`‖K * b‖_{ℓ^r(ℤ)} ≤ (∑' k : ℤ, K k) * ‖b‖_{ℓ^r(ℤ)}`. -/
theorem norm_convInt_le {r : ℝ≥0∞} [Fact (1 ≤ r)] {K : ℤ → ℝ} (hK0 : ∀ k, 0 ≤ K k)
    (hK : Summable K) (b : lp (fun _ : ℤ ↦ ℝ) r) :
    ‖(⟨fun j : ℤ ↦ ∑' q : ℤ, K (j - q) * b q, memℓp_convInt hK0 hK b⟩ :
        lp (fun _ : ℤ ↦ ℝ) r)‖ ≤ (∑' k : ℤ, K k) * ‖b‖ := by
  have hmono : eLpNorm (fun j : ℤ ↦ ∑' q : ℤ, K (j - q) * b q) r Measure.count ≤
      eLpNorm (MeasureTheory.lconvolution (fun k ↦ ENNReal.ofReal (K k)) (fun q ↦ ‖b q‖ₑ)
        Measure.count) r Measure.count :=
    eLpNorm_mono_eNorm .of_discrete fun j ↦ by
      simpa only [eNorm_eq_self] using enorm_convInt_le_lconvolution hK0 b j
  have hle : ‖(⟨fun j : ℤ ↦ ∑' q : ℤ, K (j - q) * b q, memℓp_convInt hK0 hK b⟩ :
        lp (fun _ : ℤ ↦ ℝ) r)‖ₑ ≤ ENNReal.ofReal (∑' k : ℤ, K k) * ‖b‖ₑ := by
    rw [← lp.eLpNorm_count]
    exact hmono.trans (eLpNorm_lconvolution_int_le hK0 hK b)
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (tsum_nonneg hK0)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (tsum_nonneg hK0) (norm_nonneg b))).1 hle

/-- Zero-extension of a sequence on `ℕ` to `ℤ`. -/
private def extendNatToInt (b : ℕ → ℝ) : ℤ → ℝ
  | Int.ofNat q => b q
  | Int.negSucc _ => 0

private lemma eLpNorm_extendNatToInt {r : ℝ≥0∞} [Fact (1 ≤ r)] (b : ℕ → ℝ) :
    eLpNorm (extendNatToInt b) r Measure.count = eLpNorm b r Measure.count := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rcases eq_or_ne r (∞ : ℝ≥0∞) with rfl | hr_top
  · rw [eLpNorm_count_top, eLpNorm_count_top]
    refine le_antisymm (iSup_le fun k ↦ ?_) (iSup_le fun q ↦ ?_)
    · cases k with
      | ofNat q => exact le_iSup (fun q : ℕ ↦ ‖b q‖ₑ) q
      | negSucc _ => simp [extendNatToInt]
    · exact le_iSup (fun k : ℤ ↦ ‖extendNatToInt b k‖ₑ) (Int.ofNat q)
  · have hr' : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
    rw [eLpNorm_count_eq_tsum hr0 hr_top, eLpNorm_count_eq_tsum hr0 hr_top]
    congr 1
    rw [tsum_int_ennreal]
    have hneg : (∑' n : ℕ, ‖extendNatToInt b (Int.negSucc n)‖ₑ ^ r.toReal) = 0 := by
      simp [extendNatToInt, ENNReal.zero_rpow_of_pos hr']
    rw [hneg, add_zero]
    rfl

private lemma memℓp_extendNatToInt {r : ℝ≥0∞} [Fact (1 ≤ r)] (b : lp (fun _ : ℕ ↦ ℝ) r) :
    Memℓp (extendNatToInt b) r := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rw [memℓp_iff_eLpNorm_count_lt_top hr0, eLpNorm_extendNatToInt]
  exact (memℓp_iff_eLpNorm_count_lt_top hr0).1 (lp.memℓp b)

private lemma norm_extendNatToInt {r : ℝ≥0∞} [Fact (1 ≤ r)] (b : lp (fun _ : ℕ ↦ ℝ) r) :
    ‖(⟨extendNatToInt b, memℓp_extendNatToInt b⟩ : lp (fun _ : ℤ ↦ ℝ) r)‖ = ‖b‖ := by
  have h : ‖(⟨extendNatToInt b, memℓp_extendNatToInt b⟩ : lp (fun _ : ℤ ↦ ℝ) r)‖ₑ = ‖b‖ₑ := by
    rw [← lp.eLpNorm_count, ← lp.eLpNorm_count]
    exact eLpNorm_extendNatToInt b
  simpa [toReal_eNorm] using congrArg ENNReal.toReal h

private lemma tsum_convNat_eq_convInt {r : ℝ≥0∞} [Fact (1 ≤ r)] {K : ℤ → ℝ}
    (hK0 : ∀ k, 0 ≤ K k) (hK : Summable K) (b : lp (fun _ : ℕ ↦ ℝ) r) (j : ℕ) :
    ∑' q : ℕ, K ((j : ℤ) - q) * b q =
      ∑' k : ℤ, K ((j : ℤ) - k) * extendNatToInt b k := by
  let bZ : lp (fun _ : ℤ ↦ ℝ) r := ⟨extendNatToInt b, memℓp_extendNatToInt b⟩
  have hS : Summable (fun k : ℤ ↦ K ((j : ℤ) - k) * extendNatToInt b k) :=
    summable_convInt_mul hK0 hK bZ (j : ℤ)
  have hSnat : Summable (fun q : ℕ ↦ K ((j : ℤ) - q) * b q) :=
    hS.comp_injective Int.ofNat_injective
  have h1 : HasSum (fun q : ℕ ↦ K ((j : ℤ) - (q : ℤ)) * extendNatToInt b (q : ℤ))
      (∑' q : ℕ, K ((j : ℤ) - q) * b q) := hSnat.hasSum
  have h2 :
      HasSum (fun n : ℕ ↦ K ((j : ℤ) - -(n + 1 : ℤ)) * extendNatToInt b (-(n + 1 : ℤ))) 0 := by
    have hzero : (fun n : ℕ ↦ K ((j : ℤ) - -(n + 1 : ℤ)) * extendNatToInt b (-(n + 1 : ℤ))) =
        fun _ ↦ 0 := by
      ext n
      have hneg : -(n + 1 : ℤ) = Int.negSucc n := rfl
      rw [hneg]
      simp [extendNatToInt]
    rw [hzero]
    exact hasSum_zero
  have htot := HasSum.of_nat_of_neg_add_one
    (f := fun k : ℤ ↦ K ((j : ℤ) - k) * extendNatToInt b k) h1 h2
  rw [add_zero] at htot
  exact htot.tsum_eq.symm

/-- **Summability of discrete `ℕ`-convolution.** If `K : ℤ → ℝ` is nonnegative and summable and
`b ∈ ℓ^r(ℕ)` (`1 ≤ r ≤ ∞`), then `q ↦ K (j - q) * b q` is summable over `ℕ` for every `j : ℕ`. -/
theorem summable_convNat_mul {r : ℝ≥0∞} [Fact (1 ≤ r)] {K : ℤ → ℝ} (hK0 : ∀ k, 0 ≤ K k)
    (hK : Summable K) (b : lp (fun _ : ℕ ↦ ℝ) r) (j : ℕ) :
    Summable (fun q : ℕ ↦ K ((j : ℤ) - q) * b q) := by
  let bZ : lp (fun _ : ℤ ↦ ℝ) r := ⟨extendNatToInt b, memℓp_extendNatToInt b⟩
  exact (summable_convInt_mul hK0 hK bZ (j : ℤ)).comp_injective Int.ofNat_injective

private lemma eLpNorm_convNat_le_convInt {r : ℝ≥0∞} [Fact (1 ≤ r)] {K : ℤ → ℝ}
    (hK0 : ∀ k, 0 ≤ K k) (hK : Summable K) (b : lp (fun _ : ℕ ↦ ℝ) r) :
    eLpNorm (fun j : ℕ ↦ ∑' q : ℕ, K ((j : ℤ) - q) * b q) r Measure.count ≤
      eLpNorm (fun k : ℤ ↦ ∑' q : ℤ, K (k - q) * extendNatToInt b q) r Measure.count := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rcases eq_or_ne r (∞ : ℝ≥0∞) with rfl | hr_top
  · rw [eLpNorm_count_top, eLpNorm_count_top]
    refine iSup_le fun j ↦ ?_
    rw [tsum_convNat_eq_convInt hK0 hK b j]
    exact le_iSup (fun k : ℤ ↦ ‖∑' q : ℤ, K (k - q) * extendNatToInt b q‖ₑ) (Int.ofNat j)
  · have hr' : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
    rw [eLpNorm_count_eq_tsum hr0 hr_top, eLpNorm_count_eq_tsum hr0 hr_top]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    rw [tsum_int_ennreal]
    refine le_add_of_le_of_nonneg (le_of_eq ?_) zero_le
    congr 1
    ext j
    rw [tsum_convNat_eq_convInt hK0 hK b j]

/-- **Discrete Young convolution inequality on `ℕ` (`Memℓp`).** For `1 ≤ r ≤ ∞`, a nonnegative
summable kernel `K : ℤ → ℝ`, and `b ∈ ℓ^r(ℕ)`, the convolution `j ↦ ∑' q : ℕ, K (j - q) * b q`
belongs to `ℓ^r(ℕ)`. -/
theorem memℓp_convNat {r : ℝ≥0∞} [Fact (1 ≤ r)] {K : ℤ → ℝ} (hK0 : ∀ k, 0 ≤ K k)
    (hK : Summable K) (b : lp (fun _ : ℕ ↦ ℝ) r) :
    Memℓp (fun j : ℕ ↦ ∑' q : ℕ, K ((j : ℤ) - q) * b q) r := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  let bZ : lp (fun _ : ℤ ↦ ℝ) r := ⟨extendNatToInt b, memℓp_extendNatToInt b⟩
  rw [memℓp_iff_eLpNorm_count_lt_top hr0]
  exact (eLpNorm_convNat_le_convInt hK0 hK b).trans_lt
    ((memℓp_iff_eLpNorm_count_lt_top hr0).1 (memℓp_convInt hK0 hK bZ))

/-- **Discrete Young convolution inequality on `ℕ` (norm bound).** For `1 ≤ r ≤ ∞`, a nonnegative
summable kernel `K : ℤ → ℝ`, and `b ∈ ℓ^r(ℕ)`,
`‖fun j ↦ ∑' q : ℕ, K (j - q) * b q‖_{ℓ^r(ℕ)} ≤ (∑' k : ℤ, K k) * ‖b‖_{ℓ^r(ℕ)}`. -/
theorem norm_convNat_le {r : ℝ≥0∞} [Fact (1 ≤ r)] {K : ℤ → ℝ} (hK0 : ∀ k, 0 ≤ K k)
    (hK : Summable K) (b : lp (fun _ : ℕ ↦ ℝ) r) :
    ‖(⟨fun j : ℕ ↦ ∑' q : ℕ, K ((j : ℤ) - q) * b q, memℓp_convNat hK0 hK b⟩ :
        lp (fun _ : ℕ ↦ ℝ) r)‖ ≤ (∑' k : ℤ, K k) * ‖b‖ := by
  let bZ : lp (fun _ : ℤ ↦ ℝ) r := ⟨extendNatToInt b, memℓp_extendNatToInt b⟩
  let cZ : lp (fun _ : ℤ ↦ ℝ) r :=
    ⟨fun k : ℤ ↦ ∑' q : ℤ, K (k - q) * bZ q, memℓp_convInt hK0 hK bZ⟩
  let cN : lp (fun _ : ℕ ↦ ℝ) r :=
    ⟨fun j : ℕ ↦ ∑' q : ℕ, K ((j : ℤ) - q) * b q, memℓp_convNat hK0 hK b⟩
  have hle : ‖cN‖ₑ ≤ ‖cZ‖ₑ := by
    rw [← lp.eLpNorm_count, ← lp.eLpNorm_count]
    exact eLpNorm_convNat_le_convInt hK0 hK b
  have hreal : ‖cN‖ ≤ ‖cZ‖ := by
    simpa [toReal_eNorm] using ENNReal.toReal_mono eNorm_ne_top hle
  exact hreal.trans <| (norm_convInt_le hK0 hK bZ).trans_eq <| by
    rw [norm_extendNatToInt]

/-- **Domination form of discrete Young's inequality on `ℕ` (`Memℓp`).**
If `0 ≤ a j ≤ C * ∑' q : ℕ, K (j - q) * b q` with `0 ≤ C`, `K ≥ 0` summable, and `b ∈ ℓ^r(ℕ)`
nonnegative, then `a ∈ ℓ^r(ℕ)`. -/
theorem memℓp_of_le_mul_convNat {r : ℝ≥0∞} [Fact (1 ≤ r)] {K : ℤ → ℝ} (hK0 : ∀ k, 0 ≤ K k)
    (hK : Summable K) {b : lp (fun _ : ℕ ↦ ℝ) r} (hb0 : ∀ q, 0 ≤ b q)
    {C : ℝ} (hC : 0 ≤ C) {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j)
    (ha : ∀ j, a j ≤ C * ∑' q : ℕ, K ((j : ℤ) - q) * b q) :
    Memℓp a r := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rw [memℓp_iff_eLpNorm_count_lt_top hr0]
  have hmono : eLpNorm a r Measure.count ≤
      eLpNorm (fun j : ℕ ↦ C * ∑' q : ℕ, K ((j : ℤ) - q) * b q) r Measure.count :=
    eLpNorm_mono .of_discrete fun j ↦ by
      rw [Real.norm_of_nonneg (ha0 j),
        Real.norm_of_nonneg (mul_nonneg hC (tsum_nonneg fun q ↦ mul_nonneg (hK0 _) (hb0 q)))]
      exact ha j
  exact hmono.trans_lt
    ((memℓp_iff_eLpNorm_count_lt_top hr0).1 ((memℓp_convNat hK0 hK b).const_smul C))

/-- **Domination form of discrete Young's inequality on `ℕ` (norm bound).**
If `0 ≤ a j ≤ C * ∑' q : ℕ, K (j - q) * b q` with `0 ≤ C`, `K ≥ 0` summable, and `b ∈ ℓ^r(ℕ)`
nonnegative, then `‖a‖_{ℓ^r(ℕ)} ≤ C * (∑' k : ℤ, K k) * ‖b‖_{ℓ^r(ℕ)}`. -/
theorem norm_le_of_le_mul_convNat {r : ℝ≥0∞} [Fact (1 ≤ r)] {K : ℤ → ℝ} (hK0 : ∀ k, 0 ≤ K k)
    (hK : Summable K) {b : lp (fun _ : ℕ ↦ ℝ) r} (hb0 : ∀ q, 0 ≤ b q)
    {C : ℝ} (hC : 0 ≤ C) {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j)
    (ha : ∀ j, a j ≤ C * ∑' q : ℕ, K ((j : ℤ) - q) * b q) :
    ‖(⟨a, memℓp_of_le_mul_convNat hK0 hK hb0 hC ha0 ha⟩ : lp (fun _ : ℕ ↦ ℝ) r)‖ ≤
      C * (∑' k : ℤ, K k) * ‖b‖ := by
  let cN : lp (fun _ : ℕ ↦ ℝ) r :=
    ⟨fun j : ℕ ↦ ∑' q : ℕ, K ((j : ℤ) - q) * b q, memℓp_convNat hK0 hK b⟩
  let aLp : lp (fun _ : ℕ ↦ ℝ) r := ⟨a, memℓp_of_le_mul_convNat hK0 hK hb0 hC ha0 ha⟩
  have hle : ‖aLp‖ₑ ≤ ‖C • cN‖ₑ := by
    rw [← lp.eLpNorm_count, ← lp.eLpNorm_count]
    refine eLpNorm_mono .of_discrete fun j ↦ ?_
    change ‖a j‖ ≤ ‖C * ∑' q : ℕ, K ((j : ℤ) - q) * b q‖
    rw [Real.norm_of_nonneg (ha0 j),
      Real.norm_of_nonneg (mul_nonneg hC (tsum_nonneg fun q ↦ mul_nonneg (hK0 _) (hb0 q)))]
    exact ha j
  have hreal : ‖aLp‖ ≤ ‖C • cN‖ := by
    simpa [toReal_eNorm] using ENNReal.toReal_mono eNorm_ne_top hle
  calc ‖aLp‖ ≤ ‖C • cN‖ := hreal
    _ = C * ‖cN‖ := by rw [norm_smul, Real.norm_of_nonneg hC]
    _ ≤ C * ((∑' k : ℤ, K k) * ‖b‖) := mul_le_mul_of_nonneg_left (norm_convNat_le hK0 hK b) hC
    _ = C * (∑' k : ℤ, K k) * ‖b‖ := by ring

end DiscreteYoung

end lp

/-! ### Vishik logarithmic threshold sum and sharpness witnesses -/

namespace Real

private lemma hasSum_two_zpow_neg_abs : HasSum (fun q : ℤ ↦ (2 : ℝ) ^ (-|q|)) 3 := by
  have h1 : HasSum (fun n : ℕ ↦ (2 : ℝ) ^ (-|(n : ℤ)|)) 2 := by
    have heq : (fun n : ℕ ↦ (2 : ℝ) ^ (-|(n : ℤ)|)) = fun n : ℕ ↦ (1 / 2 : ℝ) ^ n := by
      ext n
      rw [abs_of_nonneg (Int.natCast_nonneg n), zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [heq]
    exact hasSum_geometric_two
  have h2 : HasSum (fun n : ℕ ↦ (2 : ℝ) ^ (-|-(n + 1 : ℤ)|)) 1 := by
    have heq : (fun n : ℕ ↦ (2 : ℝ) ^ (-|-(n + 1 : ℤ)|)) =
        fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
      ext n
      have hpos : (0 : ℤ) ≤ (n + 1 : ℤ) := by omega
      rw [abs_neg, abs_of_nonneg hpos, zpow_neg,
        show (n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        one_div, ← inv_pow, pow_succ']
    rw [heq]
    simpa [mul_comm] using hasSum_geometric_two.mul_left (1 / 2 : ℝ)
  have hsum := HasSum.of_nat_of_neg_add_one (f := fun q : ℤ ↦ (2 : ℝ) ^ (-|q|)) h1 h2
  simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using hsum

/-- **Summability of the Vishik logarithmic threshold kernel.**
For every `A : ℝ`, `q ↦ min 1 (Real.exp A * (2 : ℝ) ^ (-|q|))` is summable on `ℤ`. -/
theorem summable_min_one_exp_mul_two_zpow_neg_abs (A : ℝ) :
    Summable (fun q : ℤ ↦ min (1 : ℝ) (Real.exp A * (2 : ℝ) ^ (-|q|))) := by
  refine Summable.of_nonneg_of_le (fun q ↦ le_min zero_le_one (by positivity))
    (fun q ↦ min_le_right _ _) ?_
  exact hasSum_two_zpow_neg_abs.summable.mul_left (Real.exp A)

/-- **Exact value of the Vishik threshold sum at `A = 0`.** -/
theorem tsum_min_one_exp_zero_mul_two_zpow_neg_abs :
    ∑' q : ℤ, min (1 : ℝ) (Real.exp 0 * (2 : ℝ) ^ (-|q|)) = 3 := by
  have hEq : (fun q : ℤ ↦ min (1 : ℝ) (Real.exp 0 * (2 : ℝ) ^ (-|q|))) =
      fun q : ℤ ↦ (2 : ℝ) ^ (-|q|) := by
    ext q
    rw [Real.exp_zero, one_mul, min_eq_right]
    have hle : (0 : ℤ) ≤ |q| := abs_nonneg q
    exact zpow_le_one_of_nonpos₀ one_le_two (neg_nonpos.2 hle)
  rw [hEq]
  exact hasSum_two_zpow_neg_abs.tsum_eq

/-- **Vishik logarithmic threshold sum upper bound.**
For every `A ≥ 0`,
`∑' q : ℤ, min 1 (Real.exp A * (2 : ℝ) ^ (-|q|)) ≤ (2 / Real.log 2) * A + 7`
(in fact `≤ (2 / Real.log 2) * A + 5`). -/
theorem tsum_min_one_exp_mul_two_zpow_neg_abs_le {A : ℝ} (hA : 0 ≤ A) :
    ∑' q : ℤ, min (1 : ℝ) (Real.exp A * (2 : ℝ) ^ (-|q|)) ≤ (2 / Real.log 2) * A + 7 := by
  set N : ℕ := ⌊A / Real.log 2⌋₊
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hN_le : (N : ℝ) ≤ A / Real.log 2 := Nat.floor_le (div_nonneg hA hlog2.le)
  have hN_lt : A / Real.log 2 < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hexp_lt : Real.exp A < (2 : ℝ) ^ (N + 1) := by
    have h1 : A < ((N + 1 : ℕ) : ℝ) * Real.log 2 := by
      push_cast
      exact (div_lt_iff₀ hlog2).1 hN_lt
    calc Real.exp A < Real.exp (((N + 1 : ℕ) : ℝ) * Real.log 2) := Real.exp_lt_exp.2 h1
      _ = (2 : ℝ) ^ (N + 1) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast]
  -- Bound the summand by `g q = 1` for `|q| ≤ N` and `2 ^ (N + 1 - |q|)` for `|q| > N`.
  let f : ℤ → ℝ := fun q ↦ min (1 : ℝ) (Real.exp A * (2 : ℝ) ^ (-|q|))
  let g : ℤ → ℝ := fun q ↦
    if |q| ≤ (N : ℤ) then 1 else (2 : ℝ) ^ ((N + 1 : ℤ) - |q|)
  have hfg : ∀ q : ℤ, f q ≤ g q := fun q ↦ by
    dsimp only [f, g]
    split_ifs with hq
    · exact min_le_left _ _
    · refine (min_le_right _ _).trans ?_
      calc Real.exp A * (2 : ℝ) ^ (-|q|)
          ≤ (2 : ℝ) ^ (N + 1) * (2 : ℝ) ^ (-|q|) := by
            gcongr
        _ = (2 : ℝ) ^ ((N + 1 : ℤ) - |q|) := by
            rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, Nat.cast_add, Nat.cast_one,
              ← sub_eq_add_neg]
  have hg_nat : HasSum (fun n : ℕ ↦ g (n : ℤ)) ((N : ℝ) + 3) := by
    let h : ℕ → ℝ := fun n ↦ if n ≤ N then (1 : ℝ) else (1 / 2 : ℝ) ^ (n - (N + 1))
    have hsplit : (fun n : ℕ ↦ g (n : ℤ)) = h := by
      ext n
      dsimp only [g, h]
      rw [abs_of_nonneg (Int.natCast_nonneg n)]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (Int.ofNat_le.1 h1) h2
      · exact absurd (Int.ofNat_le.2 h2) h1
      · push Not at h2
        have hsub : ((N + 1 : ℤ) - (n : ℤ)) = -((n - (N + 1) : ℕ) : ℤ) := by omega
        rw [hsub, zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [hsplit]
    have hshift : HasSum (fun k : ℕ ↦ h (k + (N + 1))) 2 := by
      have hEq : (fun k : ℕ ↦ h (k + (N + 1))) = fun k : ℕ ↦ (1 / 2 : ℝ) ^ k := by
        ext k
        simp only [h, ite_eq_right_iff, Nat.add_sub_cancel]
        intro hk
        omega
      rw [hEq]
      exact hasSum_geometric_two
    have htotal : HasSum h (2 + ∑ i ∈ Finset.range (N + 1), h i) :=
      (hasSum_nat_add_iff (f := h) (N + 1)).1 hshift
    have hfin : ∑ i ∈ Finset.range (N + 1), h i = (N : ℝ) + 1 := by
      have : ∀ i ∈ Finset.range (N + 1), h i = 1 := fun i hi ↦ by
        simp only [h, ite_eq_left_iff, not_le]
        intro hlt
        have := Finset.mem_range.1 hi
        omega
      rw [Finset.sum_congr rfl this]
      simp
    rw [hfin] at htotal
    have hring : 2 + ((N : ℝ) + 1) = (N : ℝ) + 3 := by ring
    rwa [hring] at htotal
  have hg_neg : HasSum (fun n : ℕ ↦ g (-(n + 1 : ℤ))) ((N : ℝ) + 2) := by
    let h : ℕ → ℝ := fun n ↦ if n < N then (1 : ℝ) else (1 / 2 : ℝ) ^ (n - N)
    have hsplit : (fun n : ℕ ↦ g (-(n + 1 : ℤ))) = h := by
      ext n
      dsimp only [g, h]
      have hpos : (0 : ℤ) ≤ (n + 1 : ℤ) := by omega
      rw [abs_neg, abs_of_nonneg hpos]
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · omega
      · push Not at h2
        have hsub : ((N + 1 : ℤ) - (n + 1 : ℤ)) = -((n - N : ℕ) : ℤ) := by omega
        rw [hsub, zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [hsplit]
    have hshift : HasSum (fun k : ℕ ↦ h (k + N)) 2 := by
      have hEq : (fun k : ℕ ↦ h (k + N)) = fun k : ℕ ↦ (1 / 2 : ℝ) ^ k := by
        ext k
        simp only [h, ite_eq_right_iff, Nat.add_sub_cancel]
        intro hk
        omega
      rw [hEq]
      exact hasSum_geometric_two
    have htotal : HasSum h (2 + ∑ i ∈ Finset.range N, h i) :=
      (hasSum_nat_add_iff (f := h) N).1 hshift
    have hfin : ∑ i ∈ Finset.range N, h i = (N : ℝ) := by
      have : ∀ i ∈ Finset.range N, h i = 1 := fun i hi ↦ by
        simp only [h, ite_eq_left_iff, not_lt]
        intro hle
        have := Finset.mem_range.1 hi
        omega
      rw [Finset.sum_congr rfl this]
      simp
    rw [hfin] at htotal
    have hring : 2 + (N : ℝ) = (N : ℝ) + 2 := by ring
    rwa [hring] at htotal
  have hg_sum : HasSum g (2 * (N : ℝ) + 5) := by
    have hsum := HasSum.of_nat_of_neg_add_one (f := g) hg_nat hg_neg
    have hring : (N : ℝ) + 3 + ((N : ℝ) + 2) = 2 * (N : ℝ) + 5 := by ring
    rwa [hring] at hsum
  have hle : ∑' q : ℤ, f q ≤ 2 * (N : ℝ) + 5 := by
    rw [← hg_sum.tsum_eq]
    exact (summable_min_one_exp_mul_two_zpow_neg_abs A).tsum_le_tsum hfg hg_sum.summable
  have hN_mul : 2 * (N : ℝ) ≤ (2 / Real.log 2) * A := by
    calc 2 * (N : ℝ) ≤ 2 * (A / Real.log 2) := mul_le_mul_of_nonneg_left hN_le zero_le_two
      _ = (2 / Real.log 2) * A := by ring
  linarith

/-- **Sharp lower bound for the Vishik logarithmic threshold sum.**
For every `A ≥ 0`, every integer `q` with `|q| ≤ ⌊A / Real.log 2⌋₊` contributes `1`, giving
`2 * ⌊A / Real.log 2⌋₊ + 1 ≤ ∑' q : ℤ, min 1 (Real.exp A * (2 : ℝ) ^ (-|q|))`. -/
theorem two_mul_floor_add_one_le_tsum_min_one_exp_mul_two_zpow_neg_abs {A : ℝ} (hA : 0 ≤ A) :
    2 * (⌊A / Real.log 2⌋₊ : ℝ) + 1 ≤
      ∑' q : ℤ, min (1 : ℝ) (Real.exp A * (2 : ℝ) ^ (-|q|)) := by
  set N : ℕ := ⌊A / Real.log 2⌋₊
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hN_le : (N : ℝ) ≤ A / Real.log 2 := Nat.floor_le (div_nonneg hA hlog2.le)
  have hexp_ge : (2 : ℝ) ^ N ≤ Real.exp A := by
    have h1 : (N : ℝ) * Real.log 2 ≤ A := (le_div_iff₀ hlog2).1 hN_le
    calc (2 : ℝ) ^ N = Real.exp ((N : ℝ) * Real.log 2) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast]
      _ ≤ Real.exp A := Real.exp_le_exp.2 h1
  let s : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hterm : ∀ q ∈ s, (1 : ℝ) ≤ min (1 : ℝ) (Real.exp A * (2 : ℝ) ^ (-|q|)) := fun q hq ↦ by
    refine le_min le_rfl ?_
    have habs : |q| ≤ (N : ℤ) := abs_le.2 (Finset.mem_Icc.1 hq)
    have h2le : (2 : ℝ) ^ |q| ≤ (2 : ℝ) ^ (N : ℤ) := zpow_le_zpow_right₀ one_le_two habs
    rw [zpow_natCast] at h2le
    rw [zpow_neg, ← div_eq_mul_inv, one_le_div (zpow_pos two_pos _)]
    exact h2le.trans hexp_ge
  have hcard : (s.card : ℝ) = 2 * (N : ℝ) + 1 := by
    rw [Int.card_Icc]
    have hsub : (N : ℤ) + 1 - -(N : ℤ) = ((2 * N + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hsub, Int.toNat_natCast]
    push_cast
    ring
  calc 2 * (N : ℝ) + 1 = ∑ _q ∈ s, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    _ ≤ ∑ q ∈ s, min (1 : ℝ) (Real.exp A * (2 : ℝ) ^ (-|q|)) := Finset.sum_le_sum hterm
    _ ≤ ∑' q : ℤ, min (1 : ℝ) (Real.exp A * (2 : ℝ) ^ (-|q|)) :=
        (summable_min_one_exp_mul_two_zpow_neg_abs A).sum_le_tsum s fun q _ ↦
          le_min zero_le_one (by positivity)

/-- **Linear lower bound for the Vishik logarithmic threshold sum.**
For every `A ≥ 0`, `(2 / Real.log 2) * A - 1 ≤ ∑' q : ℤ, min 1 (Real.exp A * (2 : ℝ) ^ (-|q|))`,
matching the slope `2 / Real.log 2` of `Real.tsum_min_one_exp_mul_two_zpow_neg_abs_le`. -/
theorem linear_sub_one_le_tsum_min_one_exp_mul_two_zpow_neg_abs {A : ℝ} (hA : 0 ≤ A) :
    (2 / Real.log 2) * A - 1 ≤
      ∑' q : ℤ, min (1 : ℝ) (Real.exp A * (2 : ℝ) ^ (-|q|)) := by
  have hlt : A / Real.log 2 < (⌊A / Real.log 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hfloor := two_mul_floor_add_one_le_tsum_min_one_exp_mul_two_zpow_neg_abs hA
  have hlin : (2 / Real.log 2) * A - 1 ≤ 2 * (⌊A / Real.log 2⌋₊ : ℝ) + 1 := by
    have : 2 * (A / Real.log 2) = (2 / Real.log 2) * A := by ring
    linarith
  exact hlin.trans hfloor

/-- **Sharpness witness (unboundedness in `A`).** The Vishik logarithmic threshold sum admits no
uniform upper bound over `A ≥ 0`. -/
theorem not_exists_uniform_bound_tsum_min_one_exp_mul_two_zpow_neg_abs :
    ¬ ∃ M : ℝ, ∀ A : ℝ, 0 ≤ A →
      ∑' q : ℤ, min (1 : ℝ) (Real.exp A * (2 : ℝ) ^ (-|q|)) ≤ M := by
  rintro ⟨M, hM⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set A : ℝ := max 0 ((M + 2) * Real.log 2 / 2)
  have hA : 0 ≤ A := le_max_left _ _
  have hlo := linear_sub_one_le_tsum_min_one_exp_mul_two_zpow_neg_abs hA
  have hhi := hM A hA
  have hbig : M + 2 ≤ (2 / Real.log 2) * A := by
    have h1 : (M + 2) * Real.log 2 / 2 ≤ A := le_max_right _ _
    calc M + 2 = (2 / Real.log 2) * ((M + 2) * Real.log 2 / 2) := by field_simp
      _ ≤ (2 / Real.log 2) * A := mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

end Real

/-! ### Non-vacuity positive and negative witnesses -/

section Witnesses

/-- **Positive and negative witnesses for `ContDiffBump.dyadicShellCutoff`.**
On any nontrivial real normed space with smooth bumps, `φ.dyadicShellCutoff` vanishes at `0` and
on `{ξ | 2 * φ.rOut ≤ ‖ξ‖}`, while taking the value `1` on `{ξ | ‖ξ‖ = φ.rOut}`. -/
theorem ContDiffBump.exists_dyadicShellCutoff_eq_one_and_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E] [Nontrivial E]
    (φ : ContDiffBump (0 : E)) :
    (∃ ξ : E, φ.dyadicShellCutoff ξ = 1) ∧ (∃ ξ : E, φ.dyadicShellCutoff ξ = 0) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  refine ⟨⟨(φ.rOut / ‖v‖) • v, φ.dyadicShellCutoff_eq_one ?_ ?_⟩, ⟨0, φ.dyadicShellCutoff_zero⟩⟩
  · rw [norm_smul, Real.norm_of_nonneg (div_nonneg φ.rOut_pos.le hv0.le), div_mul_cancel₀ _ hv0.ne']
    linarith [φ.rIn_pos, φ.rIn_lt_rOut]
  · rw [norm_smul, Real.norm_of_nonneg (div_nonneg φ.rOut_pos.le hv0.le), div_mul_cancel₀ _ hv0.ne']

/-- **Positive non-vacuity witness for the dyadic smooth multiplier hypotheses on `ℝ²`.**
For the constant unit symbol `m ≡ 1` on `EuclideanSpace ℝ (Fin 2)` and the standard bump
`⟨1 / 2, 1, ...⟩`, the dyadic annulus derivative bounds hold with `A = 1` at every order `k` and
every dyadic scale `j ≥ 1`, and the localized symbol `dyadicSymbolCutoff` is nonzero. -/
theorem ContDiffBump.witness_dyadicSymbolCutoff_const_one_plane (j : ℕ) :
    let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
      ⟨1 / 2, 1, by norm_num, by norm_num⟩
    let hm : ContDiffOn ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℂ)) {0}ᶜ := contDiffOn_const
    (∀ k ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1,
      ∀ ξ : EuclideanSpace ℝ (Fin 2), (φ.rIn / 4) * (2 : ℝ) ^ j ≤ ‖ξ‖ →
        ‖ξ‖ ≤ (2 * φ.rOut) * (2 : ℝ) ^ j →
          ‖iteratedFDeriv ℝ k (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℂ)) ξ‖ ≤
            1 / (2 ^ j : ℝ) ^ k) ∧
      ∃ ξ : EuclideanSpace ℝ (Fin 2), φ.dyadicSymbolCutoff hm j ξ = 1 := by
  intro φ hm
  refine ⟨fun k _ ξ _ _ ↦ ?_, ?_⟩
  · rcases k with _ | k
    · simp
    · simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
  · let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 ((2 : ℝ) ^ j)
    refine ⟨e₀, ?_⟩
    rw [ContDiffBump.dyadicSymbolCutoff_apply, Complex.real_smul, mul_one]
    have he0 : ‖e₀‖ = (2 : ℝ) ^ j := by
      simp [e₀]
    have hnorm : ‖((2 : ℝ) ^ j)⁻¹ • e₀‖ = 1 := by
      rw [norm_smul, norm_inv, norm_pow, Real.norm_two, he0, inv_mul_cancel₀ (by positivity)]
    have hone : φ.dyadicShellCutoff (((2 : ℝ) ^ j)⁻¹ • e₀) = 1 :=
      φ.dyadicShellCutoff_eq_one (by rw [hnorm]; norm_num [φ]) (by rw [hnorm])
    rw [hone, Complex.ofReal_one]

end Witnesses
