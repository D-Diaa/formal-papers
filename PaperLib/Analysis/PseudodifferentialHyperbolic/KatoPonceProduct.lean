module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.One

/-!
# Kato–Ponce Fractional Leibniz Product Estimate via Littlewood–Paley Paraproducts

This module proves the `L²` fractional Leibniz product estimate on Bessel-potential spaces
`H^s(E, ℂ)` (`s > 0`) for any finite-dimensional real inner product space `E`: there exists a
uniform constant `C_prod > 0` depending only on `E` and `s` such that for all `F, G ∈ H^s(E, ℂ)`
representing `f, g` with a.e. `L^∞` bounds `M_f, M_g`, their pointwise product lies in `H^s(E, ℂ)`
with `‖W‖ ≤ C_prod (M_f ‖G‖ + ‖F‖ M_g)`.

## Proof overview

Fix the standard radial bump `φ : ContDiffBump (0 : E)` with `rIn = 1`, `rOut = 2`, and let
`Δ_j` and `P_k = ∑_{j ≤ k} Δ_j` be the corresponding inhomogeneous Littlewood–Paley blocks and
low-pass projections on `L²(E, ℂ)`.

1. Each low-pass projection `P_k` is convolution with the `L¹`-normalized dilation of `𝓕⁻ φ`, so
   `‖P_k u‖_∞ ≤ K₀ ‖u‖_∞` uniformly in `k` (`ae_norm_lpPartial_le`).
2. For any `N`, Abel summation splits `(P_N u)(P_N v) = ∑_{k ≤ N} (P_k u) (Δ_k v) +
   ∑_{j < N} (Δ_{j+1} u) (P_j v)`.
3. Each summand at index `k` is a product of two band-limited `L²` functions whose Fourier
   transforms are integrable and vanish outside balls of radius `O(2^k)`, so its Fourier transform
   vanishes a.e. outside `closedBall 0 (R₀ 2^k)` (`fourier_mul_vanishes_outside_ball`).
4. For `s > 0`, finite Cauchy–Schwarz with geometric weights `2^{±sk/2}` bounds the `H^s` norm of
   any finite sum of such ball-localized functions by `C(s, R₀) (∑_k 2^{2sk} ‖r_k‖₂²)^{1/2}`
   (`eLpNorm_weighted_fourier_sum_le`), while finite overlap of the Littlewood–Paley partition gives
   `∑_k 2^{2sk} ‖Δ_k u‖₂² ≤ 4^s L ‖F‖_{H^s}²` (`sum_two_rpow_mul_norm_lpBlock_sq_le`).
5. Passing to `N → ∞`, `(P_N u)(P_N v) → u · v` in `L²`; taking an a.e.-convergent subsequence on
   the Fourier side and applying Fatou's lemma yields the uniform `H^s` bound for `u · v`.

## Main declarations

* `TauCeti.katoPonce_product_euclidean`: the `L²` Kato–Ponce fractional Leibniz product estimate
  on any finite-dimensional real inner product space `E` for `s > 0`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Real FourierTransform TemperedDistribution
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace Convolution

namespace TauCeti

section Helpers

/-- Standard smooth bump function on `E` equal to `1` on `closedBall 0 1` and supported in
`ball 0 2`. -/
private def lpBump (E : Type*) [Zero E] : ContDiffBump (0 : E) :=
  ⟨1, 2, one_pos, one_lt_two⟩

/-- The `j`-th piece `ψ_j` of the inhomogeneous Littlewood–Paley partition built from `lpBump E`,
packaged as a complex Schwartz function. -/
private def lpPieceSym (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (j : ℕ) : 𝓢(E, ℂ) :=
  (((lpBump E).hasCompactSupport_inhomogeneousLittlewoodPaley j).comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ((lpBump E).contDiff_inhomogeneousLittlewoodPaley j))

/-- The low-pass symbol `ξ ↦ φ(2^{-k} ξ)` for the partial sum `∑_{j ≤ k} ψ_j`, packaged as a
complex Schwartz function. -/
private def lpPartialSym (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℕ) : 𝓢(E, ℂ) :=
  ((((lpBump E).hasCompactSupport.comp_smul
    (inv_ne_zero (pow_ne_zero k (two_ne_zero : (2 : ℝ) ≠ 0)))).comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp
      ((lpBump E).contDiff.comp (contDiff_const_smul (((2 : ℝ) ^ k)⁻¹)))))

/-- The `j`-th Littlewood–Paley block `Δ_j` on `L²(E, ℂ)`. -/
private def lpBlock (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (j : ℕ) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  Lp.fourierMultiplierCLM ℂ ((lpPieceSym E j).toLp ∞ volume)

/-- The `k`-th low-pass projection `P_k = ∑_{j ≤ k} Δ_j` on `L²(E, ℂ)`. -/
private def lpPartial (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (k : ℕ) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  Lp.fourierMultiplierCLM ℂ ((lpPartialSym E k).toLp ∞ volume)

/-- The `L¹` norm of the convolution kernel `𝓕⁻ φ` of `P_0`. -/
private def lpKernelNorm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ :=
  ∫ z : E, ‖𝓕⁻ (lpPartialSym E 0 : E → ℂ) z‖

section SymbolLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma lpPieceSym_apply (j : ℕ) (ξ : E) :
    lpPieceSym E j ξ = ((lpBump E).inhomogeneousLittlewoodPaley j ξ : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ξ

private lemma lpPartialSym_apply (k : ℕ) (ξ : E) :
    lpPartialSym E k ξ = ((lpBump E) (((2 : ℝ) ^ k)⁻¹ • ξ) : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ξ

private lemma lpPieceSym_eq_zero_of_lt_norm (j : ℕ) {ξ : E}
    (hξ : 2 * (2 : ℝ) ^ j < ‖ξ‖) : lpPieceSym E j ξ = 0 := by
  rw [lpPieceSym_apply]
  have h0 : (lpBump E).inhomogeneousLittlewoodPaley j ξ = 0 :=
    (lpBump E).inhomogeneousLittlewoodPaley_eq_zero_of_le_norm (by
      change (2 : ℝ) ^ j * 2 ≤ ‖ξ‖
      linarith)
  simp [h0]

private lemma lpPartialSym_eq_zero_of_lt_norm (k : ℕ) {ξ : E}
    (hξ : 2 * (2 : ℝ) ^ k < ‖ξ‖) : lpPartialSym E k ξ = 0 := by
  rw [lpPartialSym_apply]
  have hdist : (lpBump E).rOut ≤ dist (((2 : ℝ) ^ k)⁻¹ • ξ) 0 := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (pow_pos two_pos k), inv_mul_eq_div, le_div_iff₀ (pow_pos two_pos k)]
    change (2 : ℝ) * (2 : ℝ) ^ k ≤ ‖ξ‖
    exact hξ.le
  simp [(lpBump E).zero_of_le_dist hdist]

end SymbolLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The sum of the first `k + 1` Littlewood–Paley blocks equals the low-pass projection `P_k`. -/
private lemma sum_lpBlock_eq_lpPartial (k : ℕ) (u : Lp ℂ 2 (volume : Measure E)) :
    ∑ j ∈ Finset.range (k + 1), lpBlock E j u = lpPartial E k u := by
  have hsym : ∑ j ∈ Finset.range (k + 1), (lpPieceSym E j).toLp ∞ (volume : Measure E) =
      (lpPartialSym E k).toLp ∞ volume := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range (k + 1)) fun j ↦
        (lpPieceSym E j).toLp ∞ (volume : Measure E),
      ae_all_iff.2 fun j ↦ (lpPieceSym E j).coeFn_toLp ∞ (volume : Measure E),
      (lpPartialSym E k).coeFn_toLp ∞ (volume : Measure E)] with ξ h₁ h₂ h₃
    rw [h₁, h₃, lpPartialSym_apply]
    simp only [h₂, lpPieceSym_apply, ← Complex.ofReal_sum,
      (lpBump E).sum_inhomogeneousLittlewoodPaley_range]
  simp only [lpBlock, lpPartial, ← sum_apply, ← Lp.fourierMultiplierCLM_sum, hsym]

/-- The low-pass projections `P_k u` converge to `u` in `L²(E, ℂ)`. -/
private lemma tendsto_lpPartial (u : Lp ℂ 2 (volume : Measure E)) :
    Tendsto (fun k ↦ lpPartial E k u) atTop (𝓝 u) := by
  have h1 : Lp.fourierMultiplierCLM ℂ (1 : Lp ℂ ∞ (volume : Measure E)) u = u := by
    rw [Lp.fourierMultiplierCLM_of_ae_eq_const (c := 1) Lp.coeFn_one]
    simp
  have h := Lp.tendsto_fourierMultiplierCLM_apply (F := ℂ) (l := atTop) (C := 1)
    (m := fun k ↦ (lpPartialSym E k).toLp ∞ (volume : Measure E))
    (m₀ := 1) (Eventually.of_forall fun k ↦ ?_) ?_ u
  · simpa only [lpPartial, h1] using h
  · rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one (eLpNormEssSup_le_of_ae_bound ?_)
    filter_upwards [(lpPartialSym E k).coeFn_toLp ∞ (volume : Measure E)] with ξ hξ
    rw [hξ, lpPartialSym_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (lpBump E).nonneg]
    exact (lpBump E).le_one
  · filter_upwards [ae_all_iff.2 fun k ↦ (lpPartialSym E k).coeFn_toLp ∞ (volume : Measure E),
      Lp.coeFn_one (E := ℂ) (μ := (volume : Measure E))] with ξ h₁ h₂
    simp only [h₁, h₂, Pi.one_apply, lpPartialSym_apply]
    have hsum := ((lpBump E).hasSum_inhomogeneousLittlewoodPaley ξ).tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)
    simp only [Function.comp_def, (lpBump E).sum_inhomogeneousLittlewoodPaley_range] at hsum
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp hsum

private lemma lpKernelNorm_nonneg : 0 ≤ lpKernelNorm E :=
  integral_nonneg fun _ ↦ norm_nonneg _

/-- Uniform `L^∞` bound for the low-pass projections: if `‖u‖ ≤ M` a.e., then
`‖P_k u‖ ≤ K₀ * M` a.e., with `K₀ = lpKernelNorm E` independent of `k`. -/
private lemma ae_norm_lpPartial_le {u : Lp ℂ 2 (volume : Measure E)} {M : ℝ}
    (hu : ∀ᵐ x ∂(volume : Measure E), ‖u x‖ ≤ M) (k : ℕ) :
    ∀ᵐ x ∂(volume : Measure E), ‖(lpPartial E k u) x‖ ≤ lpKernelNorm E * M := by
  filter_upwards [(lpPartialSym E k).coeFn_fourierMultiplierCLM_toLp u] with x hx
  rw [lpPartial, hx]
  have hK_int : Integrable (fun y : E ↦ ‖𝓕⁻ (lpPartialSym E k) (x - y)‖) volume :=
    ((𝓕⁻ (lpPartialSym E k)).integrable.norm).comp_sub_left x
  have hprod_int : Integrable (fun y : E ↦ ‖𝓕⁻ (lpPartialSym E k) (x - y) • u y‖) volume := by
    have hmeas : AEStronglyMeasurable (fun y : E ↦ 𝓕⁻ (lpPartialSym E k) (x - y) • u y) volume :=
      ((𝓕⁻ (lpPartialSym E k)).continuous.comp (continuous_const.sub continuous_id))
        |>.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u)
    refine (hK_int.mul_const M).mono' hmeas.norm (hu.mono fun y hy ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  have h1 : ‖∫ y : E, 𝓕⁻ (lpPartialSym E k) (x - y) • u y‖ ≤
      ∫ y : E, ‖𝓕⁻ (lpPartialSym E k) (x - y)‖ * M := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hprod_int (hK_int.mul_const M)
      (hu.mono fun y hy ↦ ?_))
    dsimp only
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  have h2 : ∫ y : E, ‖𝓕⁻ (lpPartialSym E k) (x - y)‖ = lpKernelNorm E := by
    rw [integral_sub_left_eq_self (fun z : E ↦ ‖𝓕⁻ (lpPartialSym E k) z‖) volume x]
    simp_rw [SchwartzMap.fourierInv_coe]
    have hscale : (lpPartialSym E k : E → ℂ) =
        fun ξ ↦ (lpPartialSym E 0 : E → ℂ) (((2 : ℝ) ^ k)⁻¹ • ξ) := by
      ext ξ
      simp [lpPartialSym_apply]
    rw [hscale, integral_norm_fourierInv_comp_smul (lpPartialSym E 0 : E → ℂ)
      (inv_ne_zero (pow_ne_zero k (two_ne_zero : (2 : ℝ) ≠ 0))), lpKernelNorm]
  rw [integral_mul_const, h2] at h1
  exact h1

/-- Product of two `L²` functions when the first is bounded a.e. by `M`. -/
private lemma memLp_mul_of_ae_norm_le_left {h₁ h₂ : Lp ℂ 2 (volume : Measure E)} {M : ℝ}
    (hh₁ : ∀ᵐ x ∂(volume : Measure E), ‖h₁ x‖ ≤ M) :
    MemLp (fun x ↦ h₁ x * h₂ x) 2 (volume : Measure E) :=
  (Lp.memLp h₂).of_le_mul (c := M)
    ((Lp.aestronglyMeasurable h₁).mul (Lp.aestronglyMeasurable h₂))
    (hh₁.mono fun x hx ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- Product of two `L²` functions when the second is bounded a.e. by `M`. -/
private lemma memLp_mul_of_ae_norm_le_right {h₁ h₂ : Lp ℂ 2 (volume : Measure E)} {M : ℝ}
    (hh₂ : ∀ᵐ x ∂(volume : Measure E), ‖h₂ x‖ ≤ M) :
    MemLp (fun x ↦ h₁ x * h₂ x) 2 (volume : Measure E) :=
  (Lp.memLp h₁).of_le_mul (c := M)
    ((Lp.aestronglyMeasurable h₁).mul (Lp.aestronglyMeasurable h₂))
    (hh₂.mono fun x hx ↦ by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- Fourier support localization for products of band-limited `L²` functions: if `h₁, h₂` are
obtained from `u, v ∈ L²` via Schwartz multipliers `σ₁, σ₂` vanishing outside balls of radii
`R₁, R₂`, then the `L²` Fourier transform of `h₁ * h₂` vanishes a.e. outside
`closedBall 0 (R₁ + R₂)`. -/
private lemma fourier_mul_vanishes_outside_ball {R₁ R₂ : ℝ} (σ₁ σ₂ : 𝓢(E, ℂ))
    (hσ₁ : ∀ ξ : E, R₁ < ‖ξ‖ → σ₁ ξ = 0) (hσ₂ : ∀ ξ : E, R₂ < ‖ξ‖ → σ₂ ξ = 0)
    (u v : Lp ℂ 2 (volume : Measure E)) (p : Lp ℂ 2 (volume : Measure E))
    (hp : (p : E → ℂ) =ᵐ[volume]
      fun x ↦ (Lp.fourierMultiplierCLM ℂ (σ₁.toLp ∞ volume) u : E → ℂ) x *
        (Lp.fourierMultiplierCLM ℂ (σ₂.toLp ∞ volume) v : E → ℂ) x) :
    ∀ᵐ ξ ∂(volume : Measure E), R₁ + R₂ < ‖ξ‖ → (𝓕 p : Lp ℂ 2 (volume : Measure E)) ξ = 0 := by
  set h₁ : Lp ℂ 2 (volume : Measure E) := Lp.fourierMultiplierCLM ℂ (σ₁.toLp ∞ volume) u
  set h₂ : Lp ℂ 2 (volume : Measure E) := Lp.fourierMultiplierCLM ℂ (σ₂.toLp ∞ volume) v
  set f₁ : E → ℂ := fun ξ ↦ σ₁ ξ * (𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ
  set f₂ : E → ℂ := fun ξ ↦ σ₂ ξ * (𝓕 v : Lp ℂ 2 (volume : Measure E)) ξ
  have hf₁_int : Integrable f₁ volume :=
    (σ₁.memLp 2 volume).integrable_mul (Lp.memLp (𝓕 u))
  have hf₂_int : Integrable f₂ volume :=
    (σ₂.memLp 2 volume).integrable_mul (Lp.memLp (𝓕 v))
  have hh₁_fourier : 𝓕 (h₁ : 𝓢'(E, ℂ)) = (hf₁_int.toL1 f₁ : Lp ℂ 1 (volume : Measure E)) := by
    rw [Lp.fourier_toTemperedDistribution_eq]
    ext φ
    rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (σ₁.toLp ∞ volume) (𝓕 u),
      σ₁.coeFn_toLp ∞ volume, hf₁_int.coeFn_toL1] with ξ h_smul h_σ h_L1
    have hFh₁ : (𝓕 h₁ : Lp ℂ 2 (volume : Measure E)) = (σ₁.toLp ∞ volume) • (𝓕 u) :=
      Lp.fourier_fourierMultiplierCLM _ _
    simp only [hFh₁, h_smul, Pi.smul_apply', h_σ, h_L1, f₁, smul_eq_mul]
  have hh₂_fourier : 𝓕 (h₂ : 𝓢'(E, ℂ)) = (hf₂_int.toL1 f₂ : Lp ℂ 1 (volume : Measure E)) := by
    rw [Lp.fourier_toTemperedDistribution_eq]
    ext φ
    rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (σ₂.toLp ∞ volume) (𝓕 v),
      σ₂.coeFn_toLp ∞ volume, hf₂_int.coeFn_toL1] with ξ h_smul h_σ h_L1
    have hFh₂ : (𝓕 h₂ : Lp ℂ 2 (volume : Measure E)) = (σ₂.toLp ∞ volume) • (𝓕 v) :=
      Lp.fourier_fourierMultiplierCLM _ _
    simp only [hFh₂, h_smul, Pi.smul_apply', h_σ, h_L1, f₂, smul_eq_mul]
  have hh₁_inv : (h₁ : E → ℂ) =ᵐ[volume] 𝓕⁻ f₁ := by
    filter_upwards [Lp.ae_eq_fourierInv_of_fourier_eq hh₁_fourier] with x hx
    rw [hx, Real.fourierInv_eq, Real.fourierInv_eq]
    exact integral_congr_ae (hf₁_int.coeFn_toL1.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have hh₂_inv : (h₂ : E → ℂ) =ᵐ[volume] 𝓕⁻ f₂ := by
    filter_upwards [Lp.ae_eq_fourierInv_of_fourier_eq hh₂_fourier] with x hx
    rw [hx, Real.fourierInv_eq, Real.fourierInv_eq]
    exact integral_congr_ae (hf₂_int.coeFn_toL1.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  set W : E → ℂ := f₁ ⋆[ContinuousLinearMap.mul ℂ ℂ] f₂
  have hW_int : Integrable W volume :=
    hf₁_int.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hf₂_int
  have hp_distr : (p : 𝓢'(E, ℂ)) =
      𝓕⁻ ((hW_int.toL1 W : Lp ℂ 1 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    ext φ
    rw [Lp.fourierInv_toTemperedDistribution_apply _ hW_int hW_int.coeFn_toL1,
      Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hp, hh₁_inv, hh₂_inv] with x hpx hx₁ hx₂
    rw [hpx, hx₁, hx₂, Real.fourierInv_mul_convolution_eq hf₁_int hf₂_int]
  have hFp_eq : ((𝓕 p : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      ((hW_int.toL1 W : Lp ℂ 1 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [← Lp.fourier_toTemperedDistribution_eq, hp_distr, FourierTransform.fourier_fourierInv_eq]
  have hFp_ae : (𝓕 p : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] W := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕 p) hW_int.locallyIntegrable fun φ ↦ ?_
    rw [hFp_eq, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hW_int.coeFn_toL1.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  filter_upwards [hFp_ae] with ξ hξ hnorm
  rw [hξ]
  change ∫ η : E, f₁ η * f₂ (ξ - η) = 0
  have hzero : ∀ η : E, f₁ η * f₂ (ξ - η) = 0 := fun η ↦ by
    by_cases hη : R₁ < ‖η‖
    · simp [f₁, hσ₁ η hη]
    · have hη_le : ‖η‖ ≤ R₁ := not_lt.mp hη
      have hsub : R₂ < ‖ξ - η‖ := by
        have htri : ‖ξ‖ ≤ ‖ξ - η‖ + ‖η‖ := norm_le_norm_sub_add ξ η
        linarith
      simp [f₂, hσ₂ (ξ - η) hsub]
  simp [hzero]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise finite Cauchy–Schwarz / geometric-series bound for a finite sum of ball-localized
frequency components when `s > 0`. -/
private lemma weighted_norm_sum_sq_le {s R₀ : ℝ} (hs : 0 < s) (hR₀ : 0 < R₀) (M : ℕ)
    (ξ : E) (z : ℕ → ℂ)
    (hsupp : ∀ k ∈ Finset.range M, R₀ * (2 : ℝ) ^ k < ‖ξ‖ → z k = 0) :
    (1 + ‖ξ‖ ^ 2) ^ s * ‖∑ k ∈ Finset.range M, z k‖ ^ 2 ≤
      ((1 + R₀ ^ 2) ^ s / (1 - (2 : ℝ) ^ (-s))) *
        ∑ k ∈ Finset.range M, (2 : ℝ) ^ (2 * s * (k : ℝ)) * ‖z k‖ ^ 2 := by
  have hr_lt : (2 : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs)
  have h1mr_pos : 0 < 1 - (2 : ℝ) ^ (-s) := sub_pos.mpr hr_lt
  set S : Finset ℕ := (Finset.range M).filter (fun k ↦ z k ≠ 0)
  have hsum_eq : ∑ k ∈ Finset.range M, z k = ∑ k ∈ S, z k :=
    (Finset.sum_filter_of_ne (fun k _ hk ↦ hk)).symm
  rw [hsum_eq]
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.sum_empty, norm_zero, zero_pow two_ne_zero, mul_zero]
    exact mul_nonneg (div_nonneg (by positivity) h1mr_pos.le)
      (Finset.sum_nonneg fun k _ ↦ by positivity)
  · set k₀ : ℕ := S.min' hS
    have hk₀_mem : k₀ ∈ S := S.min'_mem hS
    have hk₀_range : k₀ ∈ Finset.range M := (Finset.mem_filter.mp hk₀_mem).1
    have hk₀_ne : z k₀ ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2
    have hξ_le : ‖ξ‖ ≤ R₀ * (2 : ℝ) ^ k₀ :=
      not_lt.mp fun hlt ↦ hk₀_ne (hsupp k₀ hk₀_range hlt)
    have h1_le_pow : (1 : ℝ) ≤ ((2 : ℝ) ^ k₀) ^ 2 :=
      one_le_pow₀ (one_le_pow₀ one_le_two)
    have hbr_le : 1 + ‖ξ‖ ^ 2 ≤ (1 + R₀ ^ 2) * ((2 : ℝ) ^ k₀) ^ 2 := by
      have hsq : ‖ξ‖ ^ 2 ≤ R₀ ^ 2 * ((2 : ℝ) ^ k₀) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg ξ) hξ_le 2
      nlinarith
    have hbr_rpow : (1 + ‖ξ‖ ^ 2) ^ s ≤
        (1 + R₀ ^ 2) ^ s * (2 : ℝ) ^ (2 * s * (k₀ : ℝ)) := by
      calc (1 + ‖ξ‖ ^ 2) ^ s
          ≤ ((1 + R₀ ^ 2) * ((2 : ℝ) ^ k₀) ^ 2) ^ s :=
            Real.rpow_le_rpow (by positivity) hbr_le hs.le
        _ = (1 + R₀ ^ 2) ^ s * (((2 : ℝ) ^ k₀) ^ 2) ^ s :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (1 + R₀ ^ 2) ^ s * (2 : ℝ) ^ (2 * s * (k₀ : ℝ)) := by
            congr 1
            rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
            congr 1
            push_cast
            ring
    have htri : ‖∑ k ∈ S, z k‖ ^ 2 ≤ (∑ k ∈ S, ‖z k‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    have hcs : (∑ k ∈ S, ‖z k‖) ^ 2 ≤
        (∑ k ∈ S, (2 : ℝ) ^ (-s * (k : ℝ))) *
          (∑ k ∈ S, (2 : ℝ) ^ (s * (k : ℝ)) * ‖z k‖ ^ 2) := by
      have hsplit : ∑ k ∈ S, ‖z k‖ =
          ∑ k ∈ S, (2 : ℝ) ^ (-(s / 2) * (k : ℝ)) * ((2 : ℝ) ^ ((s / 2) * (k : ℝ)) * ‖z k‖) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_assoc, ← Real.rpow_add two_pos]
        have hexp : -(s / 2) * (k : ℝ) + s / 2 * (k : ℝ) = 0 := by ring
        rw [hexp, Real.rpow_zero, one_mul]
      rw [hsplit]
      refine (Finset.sum_mul_sq_le_sq_mul_sq S _ _).trans_eq ?_
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        congr 1
        push_cast
        ring
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        congr 2
        push_cast
        ring
    have hgeom : ∑ k ∈ S, (2 : ℝ) ^ (-s * (k : ℝ)) ≤
        (2 : ℝ) ^ (-s * (k₀ : ℝ)) / (1 - (2 : ℝ) ^ (-s)) := by
      have hfactor : ∑ k ∈ S, (2 : ℝ) ^ (-s * (k : ℝ)) =
          (2 : ℝ) ^ (-s * (k₀ : ℝ)) * ∑ k ∈ S, ((2 : ℝ) ^ (-s)) ^ (k - k₀) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk₀_le : k₀ ≤ k := S.min'_le k hk
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
        congr 1
        rw [Nat.cast_sub hk₀_le]
        ring
      rw [hfactor, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hinj : Set.InjOn (fun k : ℕ ↦ k - k₀) (S : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        have ha' : k₀ ≤ a := S.min'_le a ha
        have hb' : k₀ ≤ b := S.min'_le b hb
        omega
      have hsub_range : S.image (fun k : ℕ ↦ k - k₀) ⊆ Finset.range M := by
        intro m hm
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        have hkM : k < M := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        exact Finset.mem_range.mpr (by omega)
      calc ∑ k ∈ S, ((2 : ℝ) ^ (-s)) ^ (k - k₀)
          = ∑ m ∈ S.image (fun k : ℕ ↦ k - k₀), ((2 : ℝ) ^ (-s)) ^ m :=
            (Finset.sum_image (f := fun m : ℕ ↦ ((2 : ℝ) ^ (-s)) ^ m) hinj).symm
        _ ≤ ∑ m ∈ Finset.range M, ((2 : ℝ) ^ (-s)) ^ m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun _ _ _ ↦ by positivity
        _ = (((2 : ℝ) ^ (-s)) ^ M - 1) / ((2 : ℝ) ^ (-s) - 1) := geom_sum_eq hr_lt.ne M
        _ = (1 - ((2 : ℝ) ^ (-s)) ^ M) / (1 - (2 : ℝ) ^ (-s)) := by
            rw [← neg_sub 1 (((2 : ℝ) ^ (-s)) ^ M), ← neg_sub 1 ((2 : ℝ) ^ (-s)), neg_div_neg_eq]
        _ ≤ 1 / (1 - (2 : ℝ) ^ (-s)) := by
            refine div_le_div_of_nonneg_right ?_ h1mr_pos.le
            have : (0 : ℝ) ≤ ((2 : ℝ) ^ (-s)) ^ M := by positivity
            linarith
        _ = (1 - (2 : ℝ) ^ (-s))⁻¹ := one_div _
    have hweight : (2 : ℝ) ^ (s * (k₀ : ℝ)) *
        (∑ k ∈ S, (2 : ℝ) ^ (s * (k : ℝ)) * ‖z k‖ ^ 2) ≤
        ∑ k ∈ Finset.range M, (2 : ℝ) ^ (2 * s * (k : ℝ)) * ‖z k‖ ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ S, (2 : ℝ) ^ (s * (k₀ : ℝ)) * ((2 : ℝ) ^ (s * (k : ℝ)) * ‖z k‖ ^ 2)
          ≤ ∑ k ∈ S, (2 : ℝ) ^ (2 * s * (k : ℝ)) * ‖z k‖ ^ 2 := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk₀_le : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (S.min'_le k hk)
            rw [← mul_assoc, ← Real.rpow_add two_pos]
            refine mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)) (sq_nonneg _)
        _ ≤ ∑ k ∈ Finset.range M, (2 : ℝ) ^ (2 * s * (k : ℝ)) * ‖z k‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
              positivity
    have hpow_comb : (2 : ℝ) ^ (2 * s * (k₀ : ℝ)) * (2 : ℝ) ^ (-s * (k₀ : ℝ)) =
        (2 : ℝ) ^ (s * (k₀ : ℝ)) := by
      rw [← Real.rpow_add two_pos]
      congr 1
      ring
    calc (1 + ‖ξ‖ ^ 2) ^ s * ‖∑ k ∈ S, z k‖ ^ 2
        ≤ ((1 + R₀ ^ 2) ^ s * (2 : ℝ) ^ (2 * s * (k₀ : ℝ))) *
            ((∑ k ∈ S, (2 : ℝ) ^ (-s * (k : ℝ))) *
              (∑ k ∈ S, (2 : ℝ) ^ (s * (k : ℝ)) * ‖z k‖ ^ 2)) :=
          mul_le_mul hbr_rpow (htri.trans hcs) (sq_nonneg _) (by positivity)
      _ ≤ ((1 + R₀ ^ 2) ^ s * (2 : ℝ) ^ (2 * s * (k₀ : ℝ))) *
            (((2 : ℝ) ^ (-s * (k₀ : ℝ)) / (1 - (2 : ℝ) ^ (-s))) *
              (∑ k ∈ S, (2 : ℝ) ^ (s * (k : ℝ)) * ‖z k‖ ^ 2)) := by
          gcongr
      _ = ((1 + R₀ ^ 2) ^ s / (1 - (2 : ℝ) ^ (-s))) *
            (((2 : ℝ) ^ (2 * s * (k₀ : ℝ)) * (2 : ℝ) ^ (-s * (k₀ : ℝ))) *
              (∑ k ∈ S, (2 : ℝ) ^ (s * (k : ℝ)) * ‖z k‖ ^ 2)) := by ring
      _ = ((1 + R₀ ^ 2) ^ s / (1 - (2 : ℝ) ^ (-s))) *
            ((2 : ℝ) ^ (s * (k₀ : ℝ)) *
              (∑ k ∈ S, (2 : ℝ) ^ (s * (k : ℝ)) * ‖z k‖ ^ 2)) := by rw [hpow_comb]
      _ ≤ ((1 + R₀ ^ 2) ^ s / (1 - (2 : ℝ) ^ (-s))) *
            ∑ k ∈ Finset.range M, (2 : ℝ) ^ (2 * s * (k : ℝ)) * ‖z k‖ ^ 2 := by
          gcongr

/-- For `s > 0`, the `H^s` weighted Fourier `L²` norm of a finite sum of ball-localized `L²`
functions `r_k` (`supp(𝓕 r_k) ⊆ closedBall 0 (R₀ 2^k)`) is bounded by
`√C(s, R₀) * √(∑_k 2^{2sk} ‖r_k‖₂²)`. -/
private lemma eLpNorm_weighted_fourier_sum_le {s R₀ : ℝ} (hs : 0 < s) (hR₀ : 0 < R₀) (M : ℕ)
    (r : ℕ → Lp ℂ 2 (volume : Measure E))
    (hsupp : ∀ k ∈ Finset.range M,
      ∀ᵐ ξ ∂(volume : Measure E), R₀ * (2 : ℝ) ^ k < ‖ξ‖ →
        (𝓕 (r k) : Lp ℂ 2 (volume : Measure E)) ξ = 0) :
    eLpNorm (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        (𝓕 (∑ k ∈ Finset.range M, r k) : Lp ℂ 2 (volume : Measure E)) ξ) 2 volume ≤
      ENNReal.ofReal (Real.sqrt (((1 + R₀ ^ 2) ^ s / (1 - (2 : ℝ) ^ (-s))) *
        ∑ k ∈ Finset.range M, (2 : ℝ) ^ (2 * s * (k : ℝ)) * ‖r k‖ ^ 2)) := by
  set C : ℝ := (1 + R₀ ^ 2) ^ s / (1 - (2 : ℝ) ^ (-s))
  have hr_lt : (2 : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs)
  have hC_pos : 0 < C := div_pos (by positivity) (sub_pos.mpr hr_lt)
  set S_norm : ℝ := ∑ k ∈ Finset.range M, (2 : ℝ) ^ (2 * s * (k : ℝ)) * ‖r k‖ ^ 2
  have hS_nn : 0 ≤ S_norm := Finset.sum_nonneg fun k _ ↦ by positivity
  have hFsum : (𝓕 (∑ k ∈ Finset.range M, r k) : Lp ℂ 2 (volume : Measure E)) =
      ∑ k ∈ Finset.range M, (𝓕 (r k) : Lp ℂ 2 (volume : Measure E)) := by
    change Lp.fourierTransformₗᵢ E ℂ (∑ k ∈ Finset.range M, r k) = _
    exact map_sum (Lp.fourierTransformₗᵢ E ℂ) r (Finset.range M)
  have hae_supp : ∀ᵐ ξ ∂(volume : Measure E), ∀ k ∈ Finset.range M,
      R₀ * (2 : ℝ) ^ k < ‖ξ‖ → (𝓕 (r k) : Lp ℂ 2 (volume : Measure E)) ξ = 0 :=
    (ae_ball_iff (Finset.countable_toSet _)).2 hsupp
  have hlint_le : ∫⁻ ξ : E,
      ‖(((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        (𝓕 (∑ k ∈ Finset.range M, r k) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (C * S_norm) := by
    have hpt : ∀ᵐ ξ ∂(volume : Measure E),
        ‖(((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
          (𝓕 (∑ k ∈ Finset.range M, r k) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal C * ∑ k ∈ Finset.range M,
          ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (k : ℝ))) *
            ‖(𝓕 (r k) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ) := by
      filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range M)
          (fun k ↦ (𝓕 (r k) : Lp ℂ 2 (volume : Measure E))), hae_supp] with ξ hsum hξ_supp
      rw [hFsum, hsum]
      have hlhs : ‖(((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
            ∑ k ∈ Finset.range M, (𝓕 (r k) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s *
            ‖∑ k ∈ Finset.range M, (𝓕 (r k) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) := by
        rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 3
        ring
      have hrhs : ENNReal.ofReal C * ∑ k ∈ Finset.range M,
            ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (k : ℝ))) *
              ‖(𝓕 (r k) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (C * ∑ k ∈ Finset.range M,
            (2 : ℝ) ^ (2 * s * (k : ℝ)) *
              ‖(𝓕 (r k) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) := by
        rw [ENNReal.ofReal_mul hC_pos.le,
          ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity)]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ENNReal.ofReal_mul (by positivity)]
      rw [hlhs, hrhs]
      exact ENNReal.ofReal_le_ofReal (weighted_norm_sum_sq_le hs hR₀ M ξ _ hξ_supp)
    have hmeas_term : ∀ k ∈ Finset.range M,
        AEMeasurable (fun ξ : E ↦ ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (k : ℝ))) *
          ‖(𝓕 (r k) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ)) volume := fun k _ ↦
      aemeasurable_const.mul ((Lp.aestronglyMeasurable (𝓕 (r k))).eNorm.pow_const 2)
    have hlint_rk : ∀ k : ℕ,
        ∫⁻ ξ : E, ‖(𝓕 (r k) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (‖r k‖ ^ 2) := fun k ↦ by
      have heLp := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := (volume : Measure E))
        (f := (𝓕 (r k) : Lp ℂ 2 (volume : Measure E))) (p := 2) (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable _)
      have hsq : eLpNorm (𝓕 (r k) : Lp ℂ 2 (volume : Measure E)) 2 volume ^ (2 : ℝ) =
          ∫⁻ ξ : E, ‖(𝓕 (r k) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ) := by
        rw [heLp, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ two_ne_zero,
          ENNReal.rpow_one]
      rw [← hsq, ← MeasureTheory.Lp.eNorm_def, ← ofReal_norm, Lp.norm_fourier_eq, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (norm_nonneg _)]
    calc ∫⁻ ξ : E, ‖(((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
            (𝓕 (∑ k ∈ Finset.range M, r k) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ ξ : E, ENNReal.ofReal C * ∑ k ∈ Finset.range M,
            ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (k : ℝ))) *
              ‖(𝓕 (r k) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ) :=
          lintegral_mono_ae hpt
      _ = ENNReal.ofReal C * ∑ k ∈ Finset.range M,
            ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (k : ℝ))) *
              ∫⁻ ξ : E, ‖(𝓕 (r k) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finsetSum' (Finset.range M) hmeas_term]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (C * S_norm) := by
          simp_rw [hlint_rk]
          rw [ENNReal.ofReal_mul hC_pos.le,
            ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity)]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [ENNReal.ofReal_mul (by positivity)]
  have hmeas_lhs : AEStronglyMeasurable (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
      (𝓕 (∑ k ∈ Finset.range M, r k) : Lp ℂ 2 (volume : Measure E)) ξ) volume :=
    ((by fun_prop : Continuous fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
      |>.aestronglyMeasurable).mul (Lp.aestronglyMeasurable _)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas_lhs,
    ENNReal.toReal_ofNat]
  calc (∫⁻ ξ : E, ‖(((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
          (𝓕 (∑ k ∈ Finset.range M, r k) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ)) ^
          (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (C * S_norm)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hlint_le (by norm_num)
    _ = ENNReal.ofReal ((C * S_norm) ^ (1 / 2 : ℝ)) :=
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC_pos.le hS_nn) (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt (C * S_norm)) := by rw [Real.sqrt_eq_rpow]

/-- On the Fourier side, `𝓕 (F.toLp)` equals `(1 + ‖ξ‖^2)^{s/2} * 𝓕 ((inclusion F).toLp)` a.e. -/
private lemma coeFn_fourier_toLp_bessel {s : ℝ} (hs : 0 ≤ s) (F : H^{s}(E, ℂ)) :
    (𝓕 F.toLp : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        (𝓕 (BesselPotentialSpace.inclusion hs F).toLp : Lp ℂ 2 (volume : Measure E)) ξ := by
  set u : Lp ℂ 2 (volume : Measure E) := (BesselPotentialSpace.inclusion hs F).toLp
  have hdu : (u : 𝓢'(E, ℂ)) = F.toDistr := by
    rw [← (BesselPotentialSpace.inclusion hs F).bessel_toDistr_eq_toLp, besselPotential_zero,
      ContinuousLinearMap.id_apply, BesselPotentialSpace.toDistr_inclusion]
  have hwg : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hwc : Continuous fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) := hwg.1.continuous
  have hloc : LocallyIntegrable
      (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        (𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ) volume := by
    refine locallyIntegrable_iff.2 fun K hK ↦ ?_
    exact ((Lp.memLp (𝓕 u)).locallyIntegrable one_le_two).integrableOn_isCompact hK
      |>.continuousOn_smul hwc.continuousOn hK
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕 F.toLp) hloc fun φ ↦ ?_
  rw [← Lp.fourier_toTemperedDistribution_eq, ← F.bessel_toDistr_eq_toLp,
    fourier_besselPotential_eq_smulLeftCLM_fourier_apply, ← hdu,
    Lp.fourier_toTemperedDistribution_eq, Lp.smulLeftCLM_toTemperedDistribution_apply hwg]
  simp only [smul_eq_mul]

/-- The Littlewood–Paley square-sum upper bound for `H^s(E, ℂ)` (`s > 0`): there exists `L : ℕ`
depending only on `E` such that `∑_{k < M} 2^{2sk} ‖Δ_k u‖₂² ≤ 4^s * L * ‖F‖_{H^s}²`. -/
private lemma exists_sum_two_rpow_mul_norm_lpBlock_sq_le :
    ∃ L : ℕ, ∀ {s : ℝ} (hs : 0 < s) (F : H^{s}(E, ℂ)) (M : ℕ),
      ∑ k ∈ Finset.range M,
        (2 : ℝ) ^ (2 * s * (k : ℝ)) *
          ‖lpBlock E k (BesselPotentialSpace.inclusion hs.le F).toLp‖ ^ 2 ≤
        (4 : ℝ) ^ s * (L : ℝ) * ‖F‖ ^ 2 := by
  obtain ⟨L, hL⟩ := (lpBump E).exists_sum_sq_inhomogeneousLittlewoodPaley_le
  refine ⟨L, fun {s} hs F M ↦ ?_⟩
  set u : Lp ℂ 2 (volume : Measure E) := (BesselPotentialSpace.inclusion hs.le F).toLp
  have hterm_eq : ∀ k : ℕ,
      (2 : ℝ) ^ (2 * s * (k : ℝ)) * ‖lpBlock E k u‖ ^ 2 =
        ∫ ξ : E, (2 : ℝ) ^ (2 * s * (k : ℝ)) *
          ((lpBump E).inhomogeneousLittlewoodPaley k ξ) ^ 2 *
          ‖(𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := fun k ↦ by
    rw [← Lp.norm_fourier_eq (lpBlock E k u), ← Lp.integral_norm_sq_eq_norm_sq,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_lpSMul (r := 2) ((lpPieceSym E k).toLp ∞ volume) (𝓕 u),
      (lpPieceSym E k).coeFn_toLp ∞ volume] with ξ h_smul h_sym
    have hF : (𝓕 (lpBlock E k u) : Lp ℂ 2 (volume : Measure E)) =
        ((lpPieceSym E k).toLp ∞ volume) • (𝓕 u) :=
      Lp.fourier_fourierMultiplierCLM _ _
    rw [hF, h_smul, Pi.smul_apply', h_sym, lpPieceSym_apply, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hterm_int : ∀ k : ℕ,
      Integrable (fun ξ : E ↦ (2 : ℝ) ^ (2 * s * (k : ℝ)) *
        ((lpBump E).inhomogeneousLittlewoodPaley k ξ) ^ 2 *
        ‖(𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) volume := fun k ↦ by
    have h1 : Integrable (fun ξ : E ↦ (2 : ℝ) ^ (2 * s * (k : ℝ)) *
        ‖(𝓕 (lpBlock E k u) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) volume :=
      ((Lp.memLp (𝓕 (lpBlock E k u))).norm.integrable_sq).const_mul _
    refine h1.congr ?_
    filter_upwards [Lp.coeFn_lpSMul (r := 2) ((lpPieceSym E k).toLp ∞ volume) (𝓕 u),
      (lpPieceSym E k).coeFn_toLp ∞ volume] with ξ h_smul h_sym
    have hF : (𝓕 (lpBlock E k u) : Lp ℂ 2 (volume : Measure E)) =
        ((lpPieceSym E k).toLp ∞ volume) • (𝓕 u) :=
      Lp.fourier_fourierMultiplierCLM _ _
    rw [hF, h_smul, Pi.smul_apply', h_sym, lpPieceSym_apply, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hpt_weight : ∀ (k : ℕ) (ξ : E),
      (2 : ℝ) ^ (2 * s * (k : ℝ)) * ((lpBump E).inhomogeneousLittlewoodPaley k ξ) ^ 2 ≤
        (4 : ℝ) ^ s * (1 + ‖ξ‖ ^ 2) ^ s * ((lpBump E).inhomogeneousLittlewoodPaley k ξ) ^ 2 := by
    intro k ξ
    by_cases hψ : (lpBump E).inhomogeneousLittlewoodPaley k ξ = 0
    · simp [hψ]
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hbase : ((2 : ℝ) ^ k) ^ 2 ≤ 4 * (1 + ‖ξ‖ ^ 2) := by
        rcases k with _ | j
        · norm_num
          nlinarith [sq_nonneg ‖ξ‖]
        · have hgt : (2 : ℝ) ^ j * (lpBump E).rIn < ‖ξ‖ :=
            lt_of_not_ge fun hle ↦
              hψ ((lpBump E).inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le hle)
          have hgt' : (2 : ℝ) ^ j < ‖ξ‖ := by simpa [lpBump] using hgt
          have hsq : ((2 : ℝ) ^ j) ^ 2 ≤ ‖ξ‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) hgt'.le 2
          calc ((2 : ℝ) ^ (j + 1)) ^ 2 = 4 * ((2 : ℝ) ^ j) ^ 2 := by ring
            _ ≤ 4 * ‖ξ‖ ^ 2 := by linarith
            _ ≤ 4 * (1 + ‖ξ‖ ^ 2) := by linarith
      calc (2 : ℝ) ^ (2 * s * (k : ℝ))
          = (((2 : ℝ) ^ k) ^ 2) ^ s := by
            rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
            congr 1
            push_cast
            ring
        _ ≤ (4 * (1 + ‖ξ‖ ^ 2)) ^ s := Real.rpow_le_rpow (by positivity) hbase hs.le
        _ = (4 : ℝ) ^ s * (1 + ‖ξ‖ ^ 2) ^ s := Real.mul_rpow (by positivity) (by positivity)
  have hrhs_int : Integrable (fun ξ : E ↦
      (4 : ℝ) ^ s * (L : ℝ) * ‖(𝓕 F.toLp : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) volume :=
    ((Lp.memLp (𝓕 F.toLp)).norm.integrable_sq).const_mul _
  have hsum_eq : ∑ k ∈ Finset.range M, (2 : ℝ) ^ (2 * s * (k : ℝ)) * ‖lpBlock E k u‖ ^ 2 =
      ∫ ξ : E, ∑ k ∈ Finset.range M, (2 : ℝ) ^ (2 * s * (k : ℝ)) *
        ((lpBump E).inhomogeneousLittlewoodPaley k ξ) ^ 2 *
        ‖(𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
    simp_rw [hterm_eq]
    rw [integral_finsetSum _ fun k _ ↦ hterm_int k]
  rw [hsum_eq]
  have hmono : ∫ ξ : E, ∑ k ∈ Finset.range M, (2 : ℝ) ^ (2 * s * (k : ℝ)) *
        ((lpBump E).inhomogeneousLittlewoodPaley k ξ) ^ 2 *
        ‖(𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 ≤
      ∫ ξ : E, (4 : ℝ) ^ s * (L : ℝ) * ‖(𝓕 F.toLp : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
    refine integral_mono_ae (integrable_finsetSum _ fun k _ ↦ hterm_int k) hrhs_int ?_
    filter_upwards [coeFn_fourier_toLp_bessel hs.le F] with ξ hξ
    have hF_sq : ‖(𝓕 F.toLp : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 =
        (1 + ‖ξ‖ ^ 2) ^ s * ‖(𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
      rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 2
      ring
    calc ∑ k ∈ Finset.range M, (2 : ℝ) ^ (2 * s * (k : ℝ)) *
            ((lpBump E).inhomogeneousLittlewoodPaley k ξ) ^ 2 *
            ‖(𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2
        ≤ ∑ k ∈ Finset.range M, (4 : ℝ) ^ s * (1 + ‖ξ‖ ^ 2) ^ s *
            ((lpBump E).inhomogeneousLittlewoodPaley k ξ) ^ 2 *
            ‖(𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hpt_weight k ξ) (sq_nonneg _)
      _ = (4 : ℝ) ^ s * (∑ k ∈ Finset.range M,
            ((lpBump E).inhomogeneousLittlewoodPaley k ξ) ^ 2) *
            ((1 + ‖ξ‖ ^ 2) ^ s * ‖(𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ (4 : ℝ) ^ s * (L : ℝ) *
            ((1 + ‖ξ‖ ^ 2) ^ s * ‖(𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) := by
          gcongr
          exact hL (Finset.range M) ξ
      _ = (4 : ℝ) ^ s * (L : ℝ) * ‖(𝓕 F.toLp : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
          rw [hF_sq]
  refine hmono.trans_eq ?_
  rw [integral_const_mul, Lp.integral_norm_sq_eq_norm_sq, BesselPotentialSpace.norm_fourier_toLp_eq]

/-- Finite Abel-summation splitting of a product of partial sums into two paraproduct sums. -/
private lemma finset_sum_mul_sum_eq (f g : ℕ → ℂ) (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), f j) * (∑ k ∈ Finset.range (N + 1), g k) =
      (∑ k ∈ Finset.range (N + 1), (∑ j ∈ Finset.range (k + 1), f j) * g k) +
        (∑ j ∈ Finset.range N, f (j + 1) * (∑ k ∈ Finset.range (j + 1), g k)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ f (N + 1), Finset.sum_range_succ g (N + 1),
      Finset.sum_range_succ (fun k ↦ (∑ j ∈ Finset.range (k + 1), f j) * g k) (N + 1),
      Finset.sum_range_succ (fun j ↦ f (j + 1) * (∑ k ∈ Finset.range (j + 1), g k)) N,
      Finset.sum_range_succ f (N + 1)]
    have hmul : ((∑ j ∈ Finset.range (N + 1), f j) + f (N + 1)) *
          ((∑ k ∈ Finset.range (N + 1), g k) + g (N + 1)) =
        (∑ j ∈ Finset.range (N + 1), f j) * (∑ k ∈ Finset.range (N + 1), g k) +
          ((∑ j ∈ Finset.range (N + 1), f j) + f (N + 1)) * g (N + 1) +
          f (N + 1) * (∑ k ∈ Finset.range (N + 1), g k) := by ring
    rw [hmul, ih]
    ring

end Helpers

/-- **Kato–Ponce fractional Leibniz product estimate on any finite-dimensional real inner product
space `E` (`s > 0`).** -/
theorem katoPonce_product_euclidean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ} (hs : 0 < s) :
    ∃ C_prod : ℝ, 0 < C_prod ∧
      ∀ (F G : H^{s}(E, ℂ)) (f g : E → ℂ) (M_f M_g : ℝ),
        0 ≤ M_f → 0 ≤ M_g →
        (∀ᵐ x ∂(volume : Measure E), ‖f x‖ ≤ M_f) →
        (∀ᵐ x ∂(volume : Measure E), ‖g x‖ ≤ M_g) →
        (((BesselPotentialSpace.inclusion hs.le F).toLp : E → ℂ) =ᵐ[volume] f) →
        (((BesselPotentialSpace.inclusion hs.le G).toLp : E → ℂ) =ᵐ[volume] g) →
        ∃ W : H^{s}(E, ℂ),
          (((BesselPotentialSpace.inclusion hs.le W).toLp : E → ℂ) =ᵐ[volume]
            fun x ↦ f x * g x) ∧
          ‖W‖ ≤ C_prod * (M_f * ‖G‖ + ‖F‖ * M_g) := by
  obtain ⟨L, hL_lp⟩ := exists_sum_two_rpow_mul_norm_lpBlock_sq_le (E := E)
  set K₀ : ℝ := lpKernelNorm E
  have hK₀_nn : 0 ≤ K₀ := lpKernelNorm_nonneg
  set C_ball : ℝ := (1 + (6 : ℝ) ^ 2) ^ s / (1 - (2 : ℝ) ^ (-s))
  have hr_lt : (2 : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs)
  have hC_ball_pos : 0 < C_ball := div_pos (by positivity) (sub_pos.mpr hr_lt)
  set C₀ : ℝ := Real.sqrt (C_ball * ((4 : ℝ) ^ s * (L : ℝ))) * K₀
  have hC₀_nn : 0 ≤ C₀ := mul_nonneg (Real.sqrt_nonneg _) hK₀_nn
  refine ⟨C₀ + 1, by linarith, fun F G f g M_f M_g hMf hMg hf_le hg_le hf_ae hg_ae ↦ ?_⟩
  set u : Lp ℂ 2 (volume : Measure E) := (BesselPotentialSpace.inclusion hs.le F).toLp
  set v : Lp ℂ 2 (volume : Measure E) := (BesselPotentialSpace.inclusion hs.le G).toLp
  have hu_le : ∀ᵐ x ∂(volume : Measure E), ‖u x‖ ≤ M_f := by
    filter_upwards [hf_ae, hf_le] with x hx1 hx2
    rwa [hx1]
  have hv_le : ∀ᵐ x ∂(volume : Measure E), ‖v x‖ ≤ M_g := by
    filter_upwards [hg_ae, hg_le] with x hx1 hx2
    rwa [hx1]
  have hw₀_mem : MemLp (fun x ↦ u x * v x) 2 (volume : Measure E) :=
    memLp_mul_of_ae_norm_le_left hu_le
  set w₀ : Lp ℂ 2 (volume : Measure E) := hw₀_mem.toLp _
  have hw₀_ae : (w₀ : E → ℂ) =ᵐ[volume] fun x ↦ u x * v x := hw₀_mem.coeFn_toLp
  -- Define the dyadic paraproduct summands `a k = (P_k u)(Δ_k v)` and `b j = (Δ_{j+1} u)(P_j v)`.
  have ha_mem : ∀ k : ℕ, MemLp (fun x ↦ (lpPartial E k u) x * (lpBlock E k v) x) 2 volume :=
    fun k ↦ memLp_mul_of_ae_norm_le_left (ae_norm_lpPartial_le hu_le k)
  have hb_mem : ∀ j : ℕ, MemLp (fun x ↦ (lpBlock E (j + 1) u) x * (lpPartial E j v) x) 2 volume :=
    fun j ↦ memLp_mul_of_ae_norm_le_right (ae_norm_lpPartial_le hv_le j)
  set a : ℕ → Lp ℂ 2 (volume : Measure E) := fun k ↦ (ha_mem k).toLp _
  set b : ℕ → Lp ℂ 2 (volume : Measure E) := fun j ↦ (hb_mem j).toLp _
  have ha_norm : ∀ k : ℕ, ‖a k‖ ≤ K₀ * M_f * ‖lpBlock E k v‖ := fun k ↦ by
    refine Lp.norm_le_mul_norm_of_ae_le_mul (c := K₀ * M_f) ?_
    filter_upwards [(ha_mem k).coeFn_toLp, ae_norm_lpPartial_le hu_le k] with x hx1 hx2
    rw [hx1, norm_mul]
    exact mul_le_mul_of_nonneg_right hx2 (norm_nonneg _)
  have hb_norm : ∀ j : ℕ, ‖b j‖ ≤ K₀ * M_g * ‖lpBlock E (j + 1) u‖ := fun j ↦ by
    refine Lp.norm_le_mul_norm_of_ae_le_mul (c := K₀ * M_g) ?_
    filter_upwards [(hb_mem j).coeFn_toLp, ae_norm_lpPartial_le hv_le j] with x hx1 hx2
    rw [hx1, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hx2 (norm_nonneg _)
  have ha_supp : ∀ k : ℕ, ∀ᵐ ξ ∂(volume : Measure E),
      6 * (2 : ℝ) ^ k < ‖ξ‖ → (𝓕 (a k) : Lp ℂ 2 (volume : Measure E)) ξ = 0 := fun k ↦ by
    have h4 := fourier_mul_vanishes_outside_ball (R₁ := 2 * (2 : ℝ) ^ k) (R₂ := 2 * (2 : ℝ) ^ k)
      (lpPartialSym E k) (lpPieceSym E k)
      (fun _ h ↦ lpPartialSym_eq_zero_of_lt_norm k h)
      (fun _ h ↦ lpPieceSym_eq_zero_of_lt_norm k h) u v (a k) (ha_mem k).coeFn_toLp
    filter_upwards [h4] with ξ hξ hgt
    exact hξ (by linarith [pow_pos (two_pos : (0 : ℝ) < 2) k])
  have hb_supp : ∀ j : ℕ, ∀ᵐ ξ ∂(volume : Measure E),
      6 * (2 : ℝ) ^ j < ‖ξ‖ → (𝓕 (b j) : Lp ℂ 2 (volume : Measure E)) ξ = 0 := fun j ↦ by
    have h6 := fourier_mul_vanishes_outside_ball (R₁ := 2 * (2 : ℝ) ^ (j + 1))
      (R₂ := 2 * (2 : ℝ) ^ j) (lpPieceSym E (j + 1)) (lpPartialSym E j)
      (fun _ h ↦ lpPieceSym_eq_zero_of_lt_norm (j + 1) h)
      (fun _ h ↦ lpPartialSym_eq_zero_of_lt_norm j h) u v (b j) (hb_mem j).coeFn_toLp
    filter_upwards [h6] with ξ hξ hgt
    refine hξ ?_
    have hpow : 2 * (2 : ℝ) ^ (j + 1) + 2 * (2 : ℝ) ^ j = 6 * (2 : ℝ) ^ j := by ring
    linarith
  -- Define `W_N = (P_N u)(P_N v)` and split `W_N = ∑_{k ≤ N} a_k + ∑_{j < N} b_j`.
  have hWN_mem : ∀ N : ℕ, MemLp (fun x ↦ (lpPartial E N u) x * (lpPartial E N v) x) 2 volume :=
    fun N ↦ memLp_mul_of_ae_norm_le_left (ae_norm_lpPartial_le hu_le N)
  set WN : ℕ → Lp ℂ 2 (volume : Measure E) := fun N ↦ (hWN_mem N).toLp _
  have hWN_split : ∀ N : ℕ, WN N = (∑ k ∈ Finset.range (N + 1), a k) +
      (∑ j ∈ Finset.range N, b j) := fun N ↦ by
    refine Lp.ext ?_
    filter_upwards [(hWN_mem N).coeFn_toLp,
      Lp.coeFn_add (∑ k ∈ Finset.range (N + 1), a k) (∑ j ∈ Finset.range N, b j),
      Lp.coeFn_fun_finsetSum (Finset.range (N + 1)) a,
      Lp.coeFn_fun_finsetSum (Finset.range N) b,
      ae_all_iff.2 fun k ↦ (ha_mem k).coeFn_toLp,
      ae_all_iff.2 fun j ↦ (hb_mem j).coeFn_toLp,
      ae_all_iff.2 fun k ↦ Lp.coeFn_fun_finsetSum (Finset.range (k + 1)) (fun j ↦ lpBlock E j u),
      ae_all_iff.2 fun k ↦ Lp.coeFn_fun_finsetSum (Finset.range (k + 1)) (fun j ↦ lpBlock E j v)]
      with x hWN_x hadd_x hsumA_x hsumB_x ha_x hb_x hPu_x hPv_x
    rw [hWN_x, hadd_x, Pi.add_apply, hsumA_x, hsumB_x]
    have hPu : ∀ k, (lpPartial E k u : E → ℂ) x =
        ∑ j ∈ Finset.range (k + 1), (lpBlock E j u : E → ℂ) x := fun k ↦ by
      rw [← sum_lpBlock_eq_lpPartial k u, hPu_x k]
    have hPv : ∀ k, (lpPartial E k v : E → ℂ) x =
        ∑ j ∈ Finset.range (k + 1), (lpBlock E j v : E → ℂ) x := fun k ↦ by
      rw [← sum_lpBlock_eq_lpPartial k v, hPv_x k]
    rw [hPu N, hPv N, finset_sum_mul_sum_eq]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ha_x k, hPu k]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hb_x j, hPv j]
  -- Uniform `H^s` Fourier-side bound on `WN N`, independent of `N`.
  set B : ℝ := C₀ * (M_f * ‖G‖ + ‖F‖ * M_g)
  have hB_nn : 0 ≤ B := mul_nonneg hC₀_nn (add_nonneg (mul_nonneg hMf (norm_nonneg G))
    (mul_nonneg (norm_nonneg F) hMg))
  have hWN_bound : ∀ N : ℕ,
      eLpNorm (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        (𝓕 (WN N) : Lp ℂ 2 (volume : Measure E)) ξ) 2 volume ≤ ENNReal.ofReal B := fun N ↦ by
    set A_N : Lp ℂ 2 (volume : Measure E) := ∑ k ∈ Finset.range (N + 1), a k
    set B_N : Lp ℂ 2 (volume : Measure E) := ∑ j ∈ Finset.range N, b j
    have hFA_bound : eLpNorm (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
          (𝓕 A_N : Lp ℂ 2 (volume : Measure E)) ξ) 2 volume ≤
        ENNReal.ofReal (C₀ * (M_f * ‖G‖)) := by
      refine (eLpNorm_weighted_fourier_sum_le hs (by norm_num : (0 : ℝ) < 6) (N + 1) a
        (fun k _ ↦ ha_supp k)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hsum_le : ∑ k ∈ Finset.range (N + 1), (2 : ℝ) ^ (2 * s * (k : ℝ)) * ‖a k‖ ^ 2 ≤
          (K₀ * M_f) ^ 2 * ((4 : ℝ) ^ s * (L : ℝ) * ‖G‖ ^ 2) := by
        calc ∑ k ∈ Finset.range (N + 1), (2 : ℝ) ^ (2 * s * (k : ℝ)) * ‖a k‖ ^ 2
            ≤ ∑ k ∈ Finset.range (N + 1),
                (2 : ℝ) ^ (2 * s * (k : ℝ)) * (K₀ * M_f * ‖lpBlock E k v‖) ^ 2 :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (ha_norm k) 2) (by positivity)
          _ = (K₀ * M_f) ^ 2 * ∑ k ∈ Finset.range (N + 1),
                (2 : ℝ) ^ (2 * s * (k : ℝ)) * ‖lpBlock E k v‖ ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ ≤ (K₀ * M_f) ^ 2 * ((4 : ℝ) ^ s * (L : ℝ) * ‖G‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (hL_lp hs G (N + 1)) (sq_nonneg _)
      calc Real.sqrt (C_ball * ∑ k ∈ Finset.range (N + 1),
              (2 : ℝ) ^ (2 * s * (k : ℝ)) * ‖a k‖ ^ 2)
          ≤ Real.sqrt (C_ball * ((K₀ * M_f) ^ 2 * ((4 : ℝ) ^ s * (L : ℝ) * ‖G‖ ^ 2))) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum_le hC_ball_pos.le)
        _ = Real.sqrt ((C_ball * ((4 : ℝ) ^ s * (L : ℝ))) * (K₀ * M_f * ‖G‖) ^ 2) := by
            congr 1; ring
        _ = Real.sqrt (C_ball * ((4 : ℝ) ^ s * (L : ℝ))) * Real.sqrt ((K₀ * M_f * ‖G‖) ^ 2) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (C_ball * ((4 : ℝ) ^ s * (L : ℝ))) * (K₀ * M_f * ‖G‖) := by
            rw [Real.sqrt_sq (by positivity)]
        _ = C₀ * (M_f * ‖G‖) := by simp only [C₀]; ring
    have hFB_bound : eLpNorm (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
          (𝓕 B_N : Lp ℂ 2 (volume : Measure E)) ξ) 2 volume ≤
        ENNReal.ofReal (C₀ * (‖F‖ * M_g)) := by
      refine (eLpNorm_weighted_fourier_sum_le hs (by norm_num : (0 : ℝ) < 6) N b
        (fun j _ ↦ hb_supp j)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hsum_le : ∑ j ∈ Finset.range N, (2 : ℝ) ^ (2 * s * (j : ℝ)) * ‖b j‖ ^ 2 ≤
          (K₀ * M_g) ^ 2 * ((4 : ℝ) ^ s * (L : ℝ) * ‖F‖ ^ 2) := by
        have hshift : ∑ j ∈ Finset.range N,
              (2 : ℝ) ^ (2 * s * (j : ℝ)) * ‖lpBlock E (j + 1) u‖ ^ 2 ≤
            ∑ k ∈ Finset.range (N + 1),
              (2 : ℝ) ^ (2 * s * (k : ℝ)) * ‖lpBlock E k u‖ ^ 2 := by
          calc ∑ j ∈ Finset.range N, (2 : ℝ) ^ (2 * s * (j : ℝ)) * ‖lpBlock E (j + 1) u‖ ^ 2
              ≤ ∑ j ∈ Finset.range N,
                  (2 : ℝ) ^ (2 * s * ((j + 1 : ℕ) : ℝ)) * ‖lpBlock E (j + 1) u‖ ^ 2 :=
                Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith))
                  (sq_nonneg _)
            _ ≤ (2 : ℝ) ^ (2 * s * (0 : ℝ)) * ‖lpBlock E 0 u‖ ^ 2 +
                ∑ j ∈ Finset.range N,
                  (2 : ℝ) ^ (2 * s * ((j + 1 : ℕ) : ℝ)) * ‖lpBlock E (j + 1) u‖ ^ 2 :=
                le_add_of_nonneg_left (by positivity)
            _ = ∑ k ∈ Finset.range (N + 1),
                  (2 : ℝ) ^ (2 * s * (k : ℝ)) * ‖lpBlock E k u‖ ^ 2 := by
                rw [Finset.sum_range_succ']
                simp only [Nat.cast_zero, add_comm]
        calc ∑ j ∈ Finset.range N, (2 : ℝ) ^ (2 * s * (j : ℝ)) * ‖b j‖ ^ 2
            ≤ ∑ j ∈ Finset.range N,
                (2 : ℝ) ^ (2 * s * (j : ℝ)) * (K₀ * M_g * ‖lpBlock E (j + 1) u‖) ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (hb_norm j) 2) (by positivity)
          _ = (K₀ * M_g) ^ 2 * ∑ j ∈ Finset.range N,
                (2 : ℝ) ^ (2 * s * (j : ℝ)) * ‖lpBlock E (j + 1) u‖ ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ ≤ (K₀ * M_g) ^ 2 * ∑ k ∈ Finset.range (N + 1),
                (2 : ℝ) ^ (2 * s * (k : ℝ)) * ‖lpBlock E k u‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hshift (sq_nonneg _)
          _ ≤ (K₀ * M_g) ^ 2 * ((4 : ℝ) ^ s * (L : ℝ) * ‖F‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (hL_lp hs F (N + 1)) (sq_nonneg _)
      calc Real.sqrt (C_ball * ∑ j ∈ Finset.range N,
              (2 : ℝ) ^ (2 * s * (j : ℝ)) * ‖b j‖ ^ 2)
          ≤ Real.sqrt (C_ball * ((K₀ * M_g) ^ 2 * ((4 : ℝ) ^ s * (L : ℝ) * ‖F‖ ^ 2))) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum_le hC_ball_pos.le)
        _ = Real.sqrt ((C_ball * ((4 : ℝ) ^ s * (L : ℝ))) * (K₀ * ‖F‖ * M_g) ^ 2) := by
            congr 1; ring
        _ = Real.sqrt (C_ball * ((4 : ℝ) ^ s * (L : ℝ))) * Real.sqrt ((K₀ * ‖F‖ * M_g) ^ 2) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (C_ball * ((4 : ℝ) ^ s * (L : ℝ))) * (K₀ * ‖F‖ * M_g) := by
            rw [Real.sqrt_sq (by positivity)]
        _ = C₀ * (‖F‖ * M_g) := by simp only [C₀]; ring
    have hadd_ae : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
          (𝓕 (WN N) : Lp ℂ 2 (volume : Measure E)) ξ) =ᵐ[volume]
        (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
          (𝓕 A_N : Lp ℂ 2 (volume : Measure E)) ξ) +
        (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
          (𝓕 B_N : Lp ℂ 2 (volume : Measure E)) ξ) := by
      have hF : (𝓕 (WN N) : Lp ℂ 2 (volume : Measure E)) = 𝓕 A_N + 𝓕 B_N := by
        rw [hWN_split N]
        exact map_add (Lp.fourierTransformₗᵢ E ℂ) A_N B_N
      filter_upwards [Lp.coeFn_add (𝓕 A_N : Lp ℂ 2 (volume : Measure E)) (𝓕 B_N)] with ξ hξ
      rw [hF, hξ, Pi.add_apply, Pi.add_apply, mul_add]
    calc eLpNorm (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
            (𝓕 (WN N) : Lp ℂ 2 (volume : Measure E)) ξ) 2 volume
        = eLpNorm ((fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
              (𝓕 A_N : Lp ℂ 2 (volume : Measure E)) ξ) +
            (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
              (𝓕 B_N : Lp ℂ 2 (volume : Measure E)) ξ)) 2 volume :=
          eLpNorm_congr_ae hadd_ae
      _ ≤ eLpNorm (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
              (𝓕 A_N : Lp ℂ 2 (volume : Measure E)) ξ) 2 volume +
          eLpNorm (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
              (𝓕 B_N : Lp ℂ 2 (volume : Measure E)) ξ) 2 volume :=
          eLpNorm_add_le one_le_two
      _ ≤ ENNReal.ofReal (C₀ * (M_f * ‖G‖)) + ENNReal.ofReal (C₀ * (‖F‖ * M_g)) :=
          add_le_add hFA_bound hFB_bound
      _ = ENNReal.ofReal B := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          simp only [B]
          ring
  -- Show `WN N → w₀` in `L²`, pass to an a.e.-convergent Fourier subsequence, and apply Fatou.
  have hWN_tendsto : Tendsto WN atTop (𝓝 w₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdiff_le : ∀ N : ℕ, ‖WN N - w₀‖ ≤
        (K₀ * M_f) * ‖lpPartial E N v - v‖ + M_g * ‖lpPartial E N u - u‖ := fun N ↦ by
      refine Lp.norm_le_add_of_ae_norm_le (mul_nonneg hK₀_nn hMf) hMg ?_
      filter_upwards [Lp.coeFn_sub (WN N) w₀, (hWN_mem N).coeFn_toLp, hw₀_ae,
        Lp.coeFn_sub (lpPartial E N v) v, Lp.coeFn_sub (lpPartial E N u) u,
        ae_norm_lpPartial_le hu_le N, hv_le] with x h1 h2 h3 h4 h5 h6 h7
      rw [h1, Pi.sub_apply, h2, h3, h4, h5, Pi.sub_apply, Pi.sub_apply]
      have hdecomp : (lpPartial E N u) x * (lpPartial E N v) x - u x * v x =
          (lpPartial E N u) x * ((lpPartial E N v) x - v x) +
            ((lpPartial E N u) x - u x) * v x := by ring
      rw [hdecomp]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right h6 (norm_nonneg _)
      · rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right h7 (norm_nonneg _)
    have hlim_rhs : Tendsto (fun N ↦ (K₀ * M_f) * ‖lpPartial E N v - v‖ +
        M_g * ‖lpPartial E N u - u‖) atTop (𝓝 0) := by
      have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_lpPartial v)).const_mul (K₀ * M_f)
      have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_lpPartial u)).const_mul M_g
      simpa using h1.add h2
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hdiff_le hlim_rhs
  have hFWN_tendsto : Tendsto (fun N ↦ (𝓕 (WN N) : Lp ℂ 2 (volume : Measure E))) atTop
      (𝓝 (𝓕 w₀ : Lp ℂ 2 (volume : Measure E))) :=
    ((Lp.fourierTransformₗᵢ E ℂ).continuous.tendsto w₀).comp hWN_tendsto
  obtain ⟨ns, -, hae_F⟩ := (tendstoInMeasure_of_tendsto_Lp hFWN_tendsto).exists_seq_tendsto_ae
  have hwc_cont : Continuous fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) := by fun_prop
  have hlint_WN : ∀ N : ℕ,
      ∫⁻ ξ : E, ‖(((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        (𝓕 (WN N) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (B ^ 2) := fun N ↦ by
    have hb := ENNReal.rpow_le_rpow (hWN_bound N) (by norm_num : (0 : ℝ) ≤ 2)
    have hmeasN : AEStronglyMeasurable (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        (𝓕 (WN N) : Lp ℂ 2 (volume : Measure E)) ξ) volume :=
      hwc_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeasN,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ two_ne_zero,
      ENNReal.rpow_one, ENNReal.rpow_two, ← ENNReal.ofReal_pow hB_nn] at hb
    exact hb
  have hlint_w₀ : ∫⁻ ξ : E, ‖(((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        (𝓕 w₀ : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (B ^ 2) := by
    have hmeas : ∀ k : ℕ, AEMeasurable (fun ξ : E ↦
        ‖(((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
          (𝓕 (WN (ns k)) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ)) volume := fun k ↦
      ((hwc_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).eNorm).pow_const 2
    have hliminf_eq : ∀ᵐ ξ ∂(volume : Measure E),
        ‖(((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
          (𝓕 w₀ : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ) =
        liminf (fun k : ℕ ↦ ‖(((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
          (𝓕 (WN (ns k)) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ)) atTop := by
      filter_upwards [hae_F] with ξ hξ
      have hcont_t : Tendsto (fun k : ℕ ↦
            ‖(((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
              (𝓕 (WN (ns k)) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ)) atTop
          (𝓝 (‖(((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
            (𝓕 w₀ : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ))) :=
        (ENNReal.continuous_rpow_const.tendsto _).comp
          ((continuous_eNorm.tendsto _).comp (hξ.const_mul _))
      exact hcont_t.liminf_eq.symm
    calc ∫⁻ ξ : E, ‖(((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
            (𝓕 w₀ : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ)
        = ∫⁻ ξ : E, liminf (fun k : ℕ ↦ ‖(((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
            (𝓕 (WN (ns k)) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ)) atTop :=
          lintegral_congr_ae hliminf_eq
      _ ≤ liminf (fun k : ℕ ↦ ∫⁻ ξ : E, ‖(((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
            (𝓕 (WN (ns k)) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ)) atTop :=
          lintegral_liminf_le' hmeas
      _ ≤ ENNReal.ofReal (B ^ 2) :=
          liminf_le_of_frequently_le' (Eventually.of_forall fun k ↦ hlint_WN (ns k)).frequently
  -- Upgrade the `lintegral` bound to `MemLp`, construct `W ∈ H^s`, and read off its norm.
  have hw_meas : AEStronglyMeasurable (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
      (𝓕 w₀ : Lp ℂ 2 (volume : Measure E)) ξ) volume :=
    hwc_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (𝓕 w₀))
  have heLp_w₀ : eLpNorm (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        (𝓕 w₀ : Lp ℂ 2 (volume : Measure E)) ξ) 2 volume ≤ ENNReal.ofReal B := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hw_meas,
      ENNReal.toReal_ofNat]
    calc (∫⁻ ξ : E, ‖(((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
            (𝓕 w₀ : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal (B ^ 2)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hlint_w₀ (by norm_num)
      _ = ENNReal.ofReal ((B ^ 2) ^ (1 / 2 : ℝ)) :=
          ENNReal.ofReal_rpow_of_nonneg (sq_nonneg B) (by norm_num)
      _ = ENNReal.ofReal B := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hB_nn]
  have hmem_w₀ : MemLp (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
      (𝓕 w₀ : Lp ℂ 2 (volume : Measure E)) ξ) 2 volume :=
    heLp_w₀.trans_lt ENNReal.ofReal_lt_top
  have hwg : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hsmul_eq : smulLeftCLM ℂ (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
      (𝓕 (w₀ : 𝓢'(E, ℂ))) = (hmem_w₀.toLp _ : Lp ℂ 2 (volume : Measure E)) := by
    rw [Lp.fourier_toTemperedDistribution_eq]
    ext φ
    rw [Lp.smulLeftCLM_toTemperedDistribution_apply hwg, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (hmem_w₀.coeFn_toLp.mono fun ξ hξ ↦ ?_)
    simp only [hξ, smul_eq_mul]
  have hsob : MemSobolev s 2 (w₀ : 𝓢'(E, ℂ)) :=
    memSobolev_iff_exists_smulLeftCLM_fourier.mpr ⟨hmem_w₀.toLp _, hsmul_eq⟩
  let W : H^{s}(E, ℂ) := hsob.toBesselPotentialSpace
  refine ⟨W, ?_, ?_⟩
  · have hW_lp : (BesselPotentialSpace.inclusion hs.le W).toLp = w₀ := by
      refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
        (μ := (volume : Measure E)) (p := 2)) ?_
      simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
      rw [← (BesselPotentialSpace.inclusion hs.le W).bessel_toDistr_eq_toLp, besselPotential_zero,
        ContinuousLinearMap.id_apply, BesselPotentialSpace.toDistr_inclusion,
        MemSobolev.toBesselPotentialSpace_toDistr]
    rw [hW_lp]
    filter_upwards [hw₀_ae, hf_ae, hg_ae] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
  · have hW_norm : ‖W‖ = ‖hmem_w₀.toLp _‖ :=
      BesselPotentialSpace.norm_eq_of_smulLeftCLM_fourier_eq (by
        simpa only [W, MemSobolev.toBesselPotentialSpace_toDistr] using hsmul_eq)
    rw [hW_norm, Lp.norm_toLp]
    have hle_B : (eLpNorm (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        (𝓕 w₀ : Lp ℂ 2 (volume : Measure E)) ξ) 2 volume).toReal ≤ B :=
      ENNReal.toReal_le_of_le_ofReal hB_nn heLp_w₀
    refine hle_B.trans ?_
    have hnn : 0 ≤ M_f * ‖G‖ + ‖F‖ * M_g :=
      add_nonneg (mul_nonneg hMf (norm_nonneg G)) (mul_nonneg (norm_nonneg F) hMg)
    simp only [B]
    nlinarith

end TauCeti
