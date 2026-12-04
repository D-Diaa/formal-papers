module

public import PaperLib.Analysis.FunctionalSpaces.BesselLift
public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.L2Multiplier

/-!
# Littlewood–Paley Frequency Cutoffs and Sharp Sobolev Tail Estimates

Let `E` be a finite-dimensional real inner product space, `F` a complex Hilbert space, and
`φ : ContDiffBump (0 : E)` a smooth radial cutoff equal to `1` on `closedBall 0 φ.rIn` and
supported in `ball 0 φ.rOut`. This module defines the inhomogeneous Littlewood–Paley low-frequency
cutoff operator `S_j = ∑_{m ≤ j} Δ_m` (`LittlewoodPaley.lowFreqCutoff`) and high-frequency
remainder operator `Id - S_j` (`LittlewoodPaley.highFreqTail`) on tempered distributions
`𝓢'(E, F)` and lifts them to bounded linear operators on Bessel-potential Sobolev spaces
`H^{s}(E, F)` and `L²`-Besov spaces `B^s_{2,2}(E; F)`.

For any finite orthonormal basis `b` of `E`, we define the first-order Sobolev gradient norm
`sobolevGradNorm b s f = (∑ i, ‖∂_{b i} f‖_{H^{s-1}} ^ 2) ^ (1 / 2)` and identify it on Schwartz
functions via Plancherel's theorem with `2 * π * ‖‖ξ‖ ⟨ξ⟩ ^ (s - 1) 𝓕 u‖_{L²}`. Combining this
Plancherel identity with the frequency support of `(1 - φ(2^{-j} ·))` on `{‖ξ‖ > 2^j φ.rIn}` and
extending by density of Schwartz functions in `H^{s}(E, F)` yields the sharp Sobolev
high-frequency tail inequality
`‖(Id - S_j) f‖_{H^σ} ≤ C * ‖∇ f‖_{H^{s-1}} * 2 ^ (-j * (s - σ))`
for all `σ ≤ s` and `j : ℕ`, with explicit constant `√(1 + φ.rIn ^ (-2)) * φ.rIn ^ (-(s - σ))`
divided by `2 * π` (and the universal constant `√2 / (2 * π)` whenever `1 ≤ φ.rIn`), without
requiring `σ < s`.

## Main declarations

* `LittlewoodPaley.lowFreqCutoff`, `LittlewoodPaley.highFreqTail`: low-frequency cutoff `S_j` and
  high-frequency remainder `Id - S_j` on `𝓢'(E, F)`, with Fourier support and commutation lemmas.
* `LittlewoodPaley.lowFreqCutoffCLM`, `LittlewoodPaley.highFreqTailCLM`,
  `LittlewoodPaley.highFreqTailToSubCLM`: bounded linear lifts to `H^{s}(E, F)` and
  `H^{s}(E, F) →L[ℂ] H^{σ}(E, F)` (`σ ≤ s`).
* `LittlewoodPaley.sobolevGradNormSq`, `LittlewoodPaley.sobolevGradNorm`: orthonormal-basis
  gradient norm in `H^{s-1}(E, F)` and its Plancherel evaluation on Schwartz functions.
* `LittlewoodPaley.norm_highFreqTail_le`, `LittlewoodPaley.norm_highFreqTail_le_of_one_le_rIn`,
  `LittlewoodPaley.norm_highFreqTail_le_universal_of_one_le_rIn`: sharp Sobolev tail bounds.
* `LittlewoodPaley.highFreqTailBesovToSubCLM`,
  `LittlewoodPaley.norm_highFreqTailBesovToSubCLM_le`,
  `LittlewoodPaley.norm_highFreqTailBesovToSubCLM_le_lineDeriv`: `B^σ_{2,2}(E; F)` corollaries.
* `LittlewoodPaley.exists_norm_inclusion_eq_one_highFreqTail_eq_zero_sobolevGradNorm_lt`,
  `LittlewoodPaley.not_exists_norm_inclusion_le_sobolevGradNorm`,
  `LittlewoodPaley.exists_highFreqTail_pos_witness`: low-frequency obstruction and nontriviality
  witnesses.

## References

* H. Bahouri, J.-Y. Chemin, and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, Section 2.2.
* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Springer, 1976, Section 6.2.
-/

public section

noncomputable section

open Distribution FourierTransform MeasureTheory Metric TemperedDistribution
open scoped BesselPotentialSpace ComplexInnerProductSpace ContDiff ENNReal LineDeriv
  RealInnerProductSpace SchwartzMap

namespace LittlewoodPaley

/-! ### 1. Low-Frequency Cutoffs and High-Frequency Remainders on `𝓢'(E, F)` -/

section SymbolBounds
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma abs_one_sub_bump_sq_le_one (φ : ContDiffBump (0 : E)) (j : ℕ) (ξ : E) :
    |1 - φ (((2 : ℝ) ^ j)⁻¹ • ξ)| ^ 2 ≤ 1 := by
  rw [sq_abs]
  have h01 : 0 ≤ 1 - φ (((2 : ℝ) ^ j)⁻¹ • ξ) := sub_nonneg.2 φ.le_one
  have hle1 : 1 - φ (((2 : ℝ) ^ j)⁻¹ • ξ) ≤ 1 := by linarith [φ.nonneg (x := ((2 : ℝ) ^ j)⁻¹ • ξ)]
  nlinarith

private lemma norm_lowSymbol_le_one (φ : ContDiffBump (0 : E)) (j : ℕ) (ξ : E) :
    ‖(φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg φ.nonneg]; exact φ.le_one

private lemma norm_highSymbol_le_one (φ : ContDiffBump (0 : E)) (j : ℕ) (ξ : E) :
    ‖(1 : ℂ) - (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.2 φ.le_one)]
  linarith [φ.nonneg (x := ((2 : ℝ) ^ j)⁻¹ • ξ)]

private lemma mem_closedBall_two_pow_inv_smul_iff (j : ℕ) (r : ℝ) (ξ : E) :
    ((2 : ℝ) ^ j)⁻¹ • ξ ∈ Metric.closedBall (0 : E) r ↔ ‖ξ‖ ≤ 2 ^ j * r := by
  rw [mem_closedBall_zero_iff, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg zero_le_two _)),
    inv_mul_le_iff₀ (pow_pos two_pos _)]

private lemma le_dist_two_pow_inv_smul_iff (j : ℕ) (r : ℝ) (ξ : E) :
    r ≤ dist (((2 : ℝ) ^ j)⁻¹ • ξ) 0 ↔ 2 ^ j * r ≤ ‖ξ‖ := by
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg zero_le_two _)),
    le_inv_mul_iff₀ (pow_pos two_pos _)]

omit [InnerProductSpace ℝ E] in
private lemma continuous_one_add_norm_sq_rpow (p : ℝ) :
    Continuous (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ p) :=
  (continuous_const.add (continuous_norm.pow 2)).rpow_const fun _ ↦
    Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne'

private theorem hasTemperateGrowth_lineDerivSymbol (v : E) :
    (fun ξ : E ↦ (2 * Real.pi * Complex.I) *
        (((inner ℝ ξ v * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ))).HasTemperateGrowth := by
  fun_prop
end SymbolBounds

section Distributions
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem hasTemperateGrowth_lowSymbol (φ : ContDiffBump (0 : E)) (j : ℕ) :
    (fun ξ : E ↦ (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)).HasTemperateGrowth :=
  Complex.ofRealCLM.hasTemperateGrowth.comp
    ((φ.hasCompactSupport.hasTemperateGrowth φ.contDiff).comp
      (((2 : ℝ) ^ j)⁻¹ • ContinuousLinearMap.id ℝ E).hasTemperateGrowth)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem hasTemperateGrowth_highSymbol (φ : ContDiffBump (0 : E)) (j : ℕ) :
    (fun ξ : E ↦ (1 : ℂ) - (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const (1 : ℂ)).sub (hasTemperateGrowth_lowSymbol φ j)

variable (F) in
/-- The **inhomogeneous Littlewood–Paley low-frequency cutoff** `S_j = ∑_{m ≤ j} Δ_m` on
tempered distributions, corresponding to the Fourier multiplier with symbol `φ (2^{-j} ·)`. -/
def lowFreqCutoff (φ : ContDiffBump (0 : E)) (j : ℕ) : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  ∑ m ∈ Finset.range (j + 1), TemperedDistribution.littlewoodPaleyBlock F φ m

/-- Definitional expansion of `LittlewoodPaley.lowFreqCutoff`. -/
theorem lowFreqCutoff_def (φ : ContDiffBump (0 : E)) (j : ℕ) :
    lowFreqCutoff F φ j =
      ∑ m ∈ Finset.range (j + 1), TemperedDistribution.littlewoodPaleyBlock F φ m := by rfl

/-- As a continuous linear operator, `lowFreqCutoff F φ j` is the Fourier multiplier with symbol
`ξ ↦ φ (2^{-j} ξ)`. -/
theorem lowFreqCutoff_eq_fourierMultiplierCLM (φ : ContDiffBump (0 : E)) (j : ℕ) :
    lowFreqCutoff F φ j =
      TemperedDistribution.fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)) := by
  rw [lowFreqCutoff_def, TemperedDistribution.sum_littlewoodPaleyBlock_range]

/-- Action of `lowFreqCutoff F φ j` on a tempered distribution as a Fourier multiplier. -/
@[simp, grind =]
theorem lowFreqCutoff_apply (φ : ContDiffBump (0 : E)) (j : ℕ) (u : 𝓢'(E, F)) :
    lowFreqCutoff F φ j u =
      TemperedDistribution.fourierMultiplierCLM F
        (fun ξ ↦ (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)) u := by rw [lowFreqCutoff_eq_fourierMultiplierCLM]

variable (F) in
/-- The **inhomogeneous Littlewood–Paley high-frequency remainder** `(Id - S_j)` on tempered
distributions, corresponding to the Fourier multiplier with symbol `1 - φ (2^{-j} ·)`. -/
def highFreqTail (φ : ContDiffBump (0 : E)) (j : ℕ) : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  ContinuousLinearMap.id ℂ (𝓢'(E, F)) - lowFreqCutoff F φ j

/-- Definitional formula for `LittlewoodPaley.highFreqTail`. -/
theorem highFreqTail_def (φ : ContDiffBump (0 : E)) (j : ℕ) :
    highFreqTail F φ j = ContinuousLinearMap.id ℂ (𝓢'(E, F)) - lowFreqCutoff F φ j := by rfl

/-- As a continuous linear operator, `highFreqTail F φ j` is the Fourier multiplier with symbol
`ξ ↦ 1 - φ (2^{-j} ξ)`. -/
theorem highFreqTail_eq_fourierMultiplierCLM (φ : ContDiffBump (0 : E)) (j : ℕ) :
    highFreqTail F φ j =
      TemperedDistribution.fourierMultiplierCLM F
        (fun ξ ↦ (1 : ℂ) - (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)) := by
  have hid : ContinuousLinearMap.id ℂ (𝓢'(E, F)) =
      TemperedDistribution.fourierMultiplierCLM F (fun _ ↦ (1 : ℂ)) := by ext u ψ; simp
  have hsum : TemperedDistribution.fourierMultiplierCLM F
        (fun ξ ↦ (1 : ℂ) - (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)) +
      TemperedDistribution.fourierMultiplierCLM F
        (fun ξ ↦ (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)) =
      TemperedDistribution.fourierMultiplierCLM F (fun _ ↦ (1 : ℂ)) := by
    rw [← TemperedDistribution.fourierMultiplierCLM_add
      (hasTemperateGrowth_highSymbol φ j) (hasTemperateGrowth_lowSymbol φ j)]
    congr 1; ext ξ; simp
  rw [highFreqTail_def, lowFreqCutoff_eq_fourierMultiplierCLM, hid, ← hsum, add_sub_cancel_right]

/-- Action of `highFreqTail F φ j` on a tempered distribution as a Fourier multiplier. -/
@[simp, grind =]
theorem highFreqTail_apply (φ : ContDiffBump (0 : E)) (j : ℕ) (u : 𝓢'(E, F)) :
    highFreqTail F φ j u =
      TemperedDistribution.fourierMultiplierCLM F
        (fun ξ ↦ (1 : ℂ) - (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)) u := by
  rw [highFreqTail_eq_fourierMultiplierCLM]

/-- Expression for `highFreqTail F φ j u` as `u - lowFreqCutoff F φ j u`. -/
theorem highFreqTail_eq_sub (φ : ContDiffBump (0 : E)) (j : ℕ) (u : 𝓢'(E, F)) :
    highFreqTail F φ j u = u - lowFreqCutoff F φ j u := by rfl

/-- Partition identity `S_j u + (Id - S_j) u = u` on tempered distributions. -/
theorem lowFreqCutoff_add_highFreqTail (φ : ContDiffBump (0 : E)) (j : ℕ) (u : 𝓢'(E, F)) :
    lowFreqCutoff F φ j u + highFreqTail F φ j u = u := by
  rw [highFreqTail_eq_sub, add_sub_cancel]

/-- `lowFreqCutoff` commutes with the Bessel potential operators `J^s`. -/
theorem lowFreqCutoff_besselPotential_comm (φ : ContDiffBump (0 : E)) (s : ℝ) (j : ℕ)
    (u : 𝓢'(E, F)) :
    lowFreqCutoff F φ j (besselPotential E F s u) =
      besselPotential E F s (lowFreqCutoff F φ j u) := by
  simp only [lowFreqCutoff_apply, besselPotential]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop)
      (hasTemperateGrowth_lowSymbol φ j),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (hasTemperateGrowth_lowSymbol φ j)
      (by fun_prop), mul_comm]

/-- `highFreqTail` commutes with the Bessel potential operators `J^s`. -/
theorem highFreqTail_besselPotential_comm (φ : ContDiffBump (0 : E)) (s : ℝ) (j : ℕ)
    (u : 𝓢'(E, F)) :
    highFreqTail F φ j (besselPotential E F s u) =
      besselPotential E F s (highFreqTail F φ j u) := by
  rw [highFreqTail_eq_sub, highFreqTail_eq_sub, map_sub, lowFreqCutoff_besselPotential_comm]

/-- `lowFreqCutoff` commutes with directional derivatives `∂_v`. -/
theorem lowFreqCutoff_lineDerivOp_comm (φ : ContDiffBump (0 : E)) (j : ℕ) (v : E)
    (u : 𝓢'(E, F)) :
    lowFreqCutoff F φ j (∂_{v} u) = ∂_{v} (lowFreqCutoff F φ j u) := by
  simp only [lowFreqCutoff_apply, lineDeriv_eq_fourierMultiplierCLM,
    ContinuousLinearMap.map_smul_of_tower]
  congr 1
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop)
      (hasTemperateGrowth_lowSymbol φ j),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (hasTemperateGrowth_lowSymbol φ j)
      (by fun_prop), mul_comm]

/-- `highFreqTail` commutes with directional derivatives `∂_v`. -/
theorem highFreqTail_lineDerivOp_comm (φ : ContDiffBump (0 : E)) (j : ℕ) (v : E)
    (u : 𝓢'(E, F)) :
    highFreqTail F φ j (∂_{v} u) = ∂_{v} (highFreqTail F φ j u) := by
  rw [highFreqTail_eq_sub, highFreqTail_eq_sub, sub_eq_add_neg, sub_eq_add_neg,
    LineDerivAdd.lineDerivOp_add, LineDeriv.lineDerivOp_neg, lowFreqCutoff_lineDerivOp_comm]

/-- The Fourier transform of `lowFreqCutoff F φ j u` vanishes outside the closed ball of radius
`2 ^ j * φ.rOut`. -/
theorem isVanishingOn_fourier_lowFreqCutoff (φ : ContDiffBump (0 : E)) (j : ℕ) (u : 𝓢'(E, F)) :
    IsVanishingOn (𝓕 (lowFreqCutoff F φ j u) : 𝓢'(E, F))
      (Metric.closedBall 0 (2 ^ j * φ.rOut))ᶜ := by
  rw [lowFreqCutoff_apply]
  refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) u
  have hgt : 2 ^ j * φ.rOut < ‖ξ‖ := not_le.1 (mt mem_closedBall_zero_iff.2 hξ)
  rw [φ.zero_of_le_dist ((le_dist_two_pow_inv_smul_iff j φ.rOut ξ).2 hgt.le), Complex.ofReal_zero]

/-- The Fourier transform of `highFreqTail F φ j u` vanishes on the closed ball of radius
`2 ^ j * φ.rIn`. -/
theorem isVanishingOn_fourier_highFreqTail (φ : ContDiffBump (0 : E)) (j : ℕ) (u : 𝓢'(E, F)) :
    IsVanishingOn (𝓕 (highFreqTail F φ j u) : 𝓢'(E, F))
      (Metric.closedBall 0 (2 ^ j * φ.rIn)) := by
  rw [highFreqTail_apply]
  refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) u
  rw [φ.one_of_mem_closedBall
      ((mem_closedBall_two_pow_inv_smul_iff j φ.rIn ξ).2 (mem_closedBall_zero_iff.1 hξ)),
    Complex.ofReal_one, sub_self]

/-- The Fourier transform of `highFreqTail F φ j u` vanishes on the open ball of radius
`2 ^ j * φ.rIn`. -/
theorem isVanishingOn_fourier_highFreqTail_ball (φ : ContDiffBump (0 : E)) (j : ℕ)
    (u : 𝓢'(E, F)) :
    IsVanishingOn (𝓕 (highFreqTail F φ j u) : 𝓢'(E, F)) (Metric.ball 0 (2 ^ j * φ.rIn)) :=
  (isVanishingOn_fourier_highFreqTail φ j u).mono Metric.ball_subset_closedBall

/-- Littlewood–Paley blocks commute with `highFreqTail`. -/
theorem littlewoodPaleyBlock_highFreqTail_comm (φ : ContDiffBump (0 : E)) (m j : ℕ)
    (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ m (highFreqTail F φ j u) =
      highFreqTail F φ j (littlewoodPaleyBlock F φ m u) := by
  simp only [littlewoodPaleyBlock_apply, highFreqTail_apply]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply (hasTemperateGrowth_highSymbol φ j)
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley m),
    fourierMultiplierCLM_fourierMultiplierCLM_apply
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley m)
      (hasTemperateGrowth_highSymbol φ j), mul_comm]

/-- A Littlewood–Paley block `Δ_m` annihilates `highFreqTail F φ j u` whenever
`2 ^ m * φ.rOut ≤ 2 ^ j * φ.rIn`. -/
theorem littlewoodPaleyBlock_highFreqTail_eq_zero (φ : ContDiffBump (0 : E)) {m j : ℕ}
    (hmj : (2 : ℝ) ^ m * φ.rOut ≤ 2 ^ j * φ.rIn) (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ m (highFreqTail F φ j u) = 0 := by
  rw [littlewoodPaleyBlock_apply, highFreqTail_apply,
    fourierMultiplierCLM_fourierMultiplierCLM_apply (hasTemperateGrowth_highSymbol φ j)
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley m)]
  have hzero : ((fun ξ : E ↦ (1 : ℂ) - (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)) *
      fun ξ : E ↦ (φ.inhomogeneousLittlewoodPaley m ξ : ℂ)) = fun _ ↦ (0 : ℂ) := by
    ext ξ; dsimp only [Pi.mul_apply]
    rcases le_or_gt ‖ξ‖ (2 ^ j * φ.rIn) with hξ | hξ
    · simp [φ.one_of_mem_closedBall ((mem_closedBall_two_pow_inv_smul_iff j φ.rIn ξ).2 hξ)]
    · simp [φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm (hmj.trans hξ.le)]
  rw [hzero, fourierMultiplierCLM_const, zero_smul, zero_apply]

/-- `highFreqTail F φ j` annihilates `littlewoodPaleyBlock F φ m u` whenever
`2 ^ m * φ.rOut ≤ 2 ^ j * φ.rIn`. -/
theorem highFreqTail_littlewoodPaleyBlock_eq_zero (φ : ContDiffBump (0 : E)) {m j : ℕ}
    (hmj : (2 : ℝ) ^ m * φ.rOut ≤ 2 ^ j * φ.rIn) (u : 𝓢'(E, F)) :
    highFreqTail F φ j (littlewoodPaleyBlock F φ m u) = 0 := by
  rw [← littlewoodPaleyBlock_highFreqTail_comm, littlewoodPaleyBlock_highFreqTail_eq_zero φ hmj]

/-- Under the standard dyadic radius condition `φ.rOut ≤ 2 * φ.rIn`, `highFreqTail F φ j`
annihilates every block `Δ_m u` with `m + 1 ≤ j`. -/
theorem highFreqTail_littlewoodPaleyBlock_eq_zero_of_rOut_le (φ : ContDiffBump (0 : E))
    (hφ : φ.rOut ≤ 2 * φ.rIn) {m j : ℕ} (hmj : m + 1 ≤ j) (u : 𝓢'(E, F)) :
    highFreqTail F φ j (littlewoodPaleyBlock F φ m u) = 0 := by
  refine highFreqTail_littlewoodPaleyBlock_eq_zero φ ?_ u
  calc (2 : ℝ) ^ m * φ.rOut ≤ 2 ^ m * (2 * φ.rIn) :=
        mul_le_mul_of_nonneg_left hφ (pow_nonneg zero_le_two _)
    _ = 2 ^ (m + 1) * φ.rIn := by ring
    _ ≤ 2 ^ j * φ.rIn :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hmj) φ.rIn_pos.le

/-- Conversely, `highFreqTail F φ j` acts as the identity on any block `Δ_{m+1} u` whose inner
annular radius satisfies `2 ^ j * φ.rOut ≤ 2 ^ m * φ.rIn`. -/
theorem highFreqTail_littlewoodPaleyBlock_eq_self (φ : ContDiffBump (0 : E)) {m j : ℕ}
    (hjm : (2 : ℝ) ^ j * φ.rOut ≤ 2 ^ m * φ.rIn) (u : 𝓢'(E, F)) :
    highFreqTail F φ j (littlewoodPaleyBlock F φ (m + 1) u) =
      littlewoodPaleyBlock F φ (m + 1) u := by
  rw [highFreqTail_apply, littlewoodPaleyBlock_apply,
    fourierMultiplierCLM_fourierMultiplierCLM_apply
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley (m + 1))
      (hasTemperateGrowth_highSymbol φ j)]
  have hmul : ((fun ξ : E ↦ (φ.inhomogeneousLittlewoodPaley (m + 1) ξ : ℂ)) *
      fun ξ : E ↦ (1 : ℂ) - (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)) =
      fun ξ : E ↦ (φ.inhomogeneousLittlewoodPaley (m + 1) ξ : ℂ) := by
    ext ξ; dsimp only [Pi.mul_apply]
    rcases le_or_gt ‖ξ‖ (2 ^ m * φ.rIn) with hξ | hξ
    · simp [φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le hξ]
    · simp [φ.zero_of_le_dist ((le_dist_two_pow_inv_smul_iff j φ.rOut ξ).2 (hjm.trans hξ.le))]
  rw [hmul]

end Distributions

/-! ### 2. Sobolev Preservation, `H^s` Operator Lifts, and Orthonormal-Basis Gradient Norm -/

section InnerAux

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]

private lemma norm_sq_eq_integral_norm_sq (f : Lp F 2 (volume : Measure E)) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) f, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (.of_forall fun x ↦ (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℂ F] in
private lemma norm_lineDerivSymbol_le (v ξ : E) :
    ‖(2 * Real.pi * Complex.I) *
        (((inner ℝ ξ v * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ))‖ ≤
      2 * Real.pi * ‖v‖ := by
  have h1 : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) := by positivity
  have h2 : ‖ξ‖ * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) ≤ 1 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by positivity),
      ← div_eq_mul_inv, div_le_one (by positivity), ← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
  have hle : |inner ℝ ξ v| * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) ≤ ‖v‖ :=
    calc |inner ℝ ξ v| * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)
        ≤ (‖ξ‖ * ‖v‖) * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) := by
          gcongr; exact abs_real_inner_le_norm ξ v
      _ = (‖ξ‖ * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) * ‖v‖ := by ring
      _ ≤ 1 * ‖v‖ := by gcongr
      _ = ‖v‖ := one_mul _
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)

end InnerAux

section SobolevOperators

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- `lowFreqCutoff F φ j` preserves `H^s(E, F)` regularity. -/
theorem lowFreqCutoff_memSobolev (φ : ContDiffBump (0 : E)) (j : ℕ) {s : ℝ} {u : 𝓢'(E, F)}
    (hu : u.MemSobolev s 2) : (lowFreqCutoff F φ j u).MemSobolev s 2 := by
  rw [lowFreqCutoff_apply]
  exact hu.fourierMultiplierCLM_of_bounded (hasTemperateGrowth_lowSymbol φ j)
    ⟨1, norm_lowSymbol_le_one φ j⟩

/-- `highFreqTail F φ j` preserves `H^s(E, F)` regularity. -/
theorem highFreqTail_memSobolev (φ : ContDiffBump (0 : E)) (j : ℕ) {s : ℝ} {u : 𝓢'(E, F)}
    (hu : u.MemSobolev s 2) : (highFreqTail F φ j u).MemSobolev s 2 := by
  rw [highFreqTail_apply]
  exact hu.fourierMultiplierCLM_of_bounded (hasTemperateGrowth_highSymbol φ j)
    ⟨1, norm_highSymbol_le_one φ j⟩

private theorem norm_fourierMultiplier_memSobolev_le {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (h1 : ∀ ξ, ‖g ξ‖ ≤ 1) (s : ℝ) (f : H^{s}(E, F)) :
    ‖(f.memSobolev_toDistr.fourierMultiplierCLM_of_bounded hg ⟨1, h1⟩).toBesselPotentialSpace‖ ≤
      ‖f‖ := by
  let hg' : MemLp g ∞ (volume : Measure E) :=
    memLp_top_of_bound hg.1.continuous.aestronglyMeasurable 1 (.of_forall h1)
  let v := (f.memSobolev_toDistr.fourierMultiplierCLM_of_bounded hg ⟨1, h1⟩).toBesselPotentialSpace
  have hv_toLp : v.toLp = MeasureTheory.Lp.fourierMultiplierCLM F (hg'.toLp g) f.toLp := by
    refine LinearMap.ker_eq_bot.1 MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot ?_
    simp only [ContinuousLinearMap.coe_coe, MeasureTheory.Lp.toTemperedDistributionCLM_apply]
    rw [← v.bessel_toDistr_eq_toLp, MemSobolev.toBesselPotentialSpace_toDistr,
      ← MeasureTheory.Lp.fourierMultiplierCLM_toTemperedDistribution_eq f.toLp hg hg',
      ← f.bessel_toDistr_eq_toLp]
    simp only [besselPotential]
    rw [TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) hg,
      TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply hg (by fun_prop),
      mul_comm]
  have hgnorm : ‖hg'.toLp g‖ ≤ 1 := by
    rw [MeasureTheory.Lp.norm_toLp, eLpNorm_exponent_top hg'.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (eLpNormEssSup_le_of_ae_bound (.of_forall h1))
  rw [← BesselPotentialSpace.norm_toLp_eq v, hv_toLp, ← BesselPotentialSpace.norm_toLp_eq f]
  exact (MeasureTheory.Lp.norm_fourierMultiplierCLM_apply_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hgnorm)

variable (F) in
/-- Continuous linear lift of `lowFreqCutoff F φ j` onto `H^{s}(E, F)`. -/
def lowFreqCutoffCLM (φ : ContDiffBump (0 : E)) (j : ℕ) (s : ℝ) :
    H^{s}(E, F) →L[ℂ] H^{s}(E, F) :=
  LinearMap.mkContinuous
    { toFun f := (lowFreqCutoff_memSobolev φ j f.memSobolev_toDistr).toBesselPotentialSpace
      map_add' _ _ := BesselPotentialSpace.ext (by simp [map_add])
      map_smul' _ _ := BesselPotentialSpace.ext (by simp) }
    1 fun f ↦ by
      rw [one_mul]
      refine (le_of_eq ?_).trans (norm_fourierMultiplier_memSobolev_le
        (hasTemperateGrowth_lowSymbol φ j) (norm_lowSymbol_le_one φ j) s f)
      congr 1
      exact BesselPotentialSpace.ext (by simp [lowFreqCutoff_apply])

/-- Definitional map formula for `LittlewoodPaley.lowFreqCutoffCLM`. -/
theorem lowFreqCutoffCLM_def (φ : ContDiffBump (0 : E)) (j : ℕ) (s : ℝ) :
    ⇑(lowFreqCutoffCLM (F := F) φ j s) =
      fun f ↦
        (lowFreqCutoff_memSobolev φ j f.memSobolev_toDistr).toBesselPotentialSpace := by rfl

/-- Applying `lowFreqCutoffCLM F φ j s` to `f : H^{s}(E, F)`. -/
theorem lowFreqCutoffCLM_apply (φ : ContDiffBump (0 : E)) (j : ℕ) (s : ℝ) (f : H^{s}(E, F)) :
    lowFreqCutoffCLM F φ j s f =
      (lowFreqCutoff_memSobolev φ j f.memSobolev_toDistr).toBesselPotentialSpace := by rfl

/-- Underlying tempered distribution of `lowFreqCutoffCLM F φ j s f`. -/
@[simp, grind =]
theorem toDistr_lowFreqCutoffCLM (φ : ContDiffBump (0 : E)) (j : ℕ) (s : ℝ) (f : H^{s}(E, F)) :
    (lowFreqCutoffCLM F φ j s f).toDistr =
      TemperedDistribution.fourierMultiplierCLM F
        (fun ξ ↦ (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)) f.toDistr := by
  rw [lowFreqCutoffCLM_apply, MemSobolev.toBesselPotentialSpace_toDistr, lowFreqCutoff_apply]

/-- Underlying tempered distribution of `lowFreqCutoffCLM F φ j s f` as `lowFreqCutoff`. -/
theorem toDistr_lowFreqCutoffCLM_eq (φ : ContDiffBump (0 : E)) (j : ℕ) (s : ℝ)
    (f : H^{s}(E, F)) :
    (lowFreqCutoffCLM F φ j s f).toDistr = lowFreqCutoff F φ j f.toDistr := by
  rw [toDistr_lowFreqCutoffCLM, lowFreqCutoff_apply]

/-- `lowFreqCutoffCLM` has operator norm at most `1` on `H^{s}(E, F)`. -/
theorem norm_lowFreqCutoffCLM_le (φ : ContDiffBump (0 : E)) (j : ℕ) (s : ℝ) :
    ‖lowFreqCutoffCLM (E := E) (F := F) φ j s‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `‖lowFreqCutoffCLM F φ j s f‖ ≤ ‖f‖` on `H^{s}(E, F)`. -/
theorem norm_lowFreqCutoffCLM_apply_le (φ : ContDiffBump (0 : E)) (j : ℕ) (s : ℝ)
    (f : H^{s}(E, F)) : ‖lowFreqCutoffCLM F φ j s f‖ ≤ ‖f‖ := by
  simpa only [one_mul] using
    (lowFreqCutoffCLM F φ j s).le_of_opNorm_le (norm_lowFreqCutoffCLM_le φ j s) f

variable (F) in
/-- Continuous linear lift of `highFreqTail F φ j` onto `H^{s}(E, F)`. -/
def highFreqTailCLM (φ : ContDiffBump (0 : E)) (j : ℕ) (s : ℝ) :
    H^{s}(E, F) →L[ℂ] H^{s}(E, F) :=
  ContinuousLinearMap.id ℂ H^{s}(E, F) - lowFreqCutoffCLM F φ j s

/-- Definitional formula for `LittlewoodPaley.highFreqTailCLM`. -/
theorem highFreqTailCLM_def (φ : ContDiffBump (0 : E)) (j : ℕ) (s : ℝ) :
    highFreqTailCLM (F := F) φ j s =
      ContinuousLinearMap.id ℂ H^{s}(E, F) - lowFreqCutoffCLM F φ j s := by rfl

/-- Applying `highFreqTailCLM F φ j s` to `f : H^{s}(E, F)`. -/
theorem highFreqTailCLM_apply (φ : ContDiffBump (0 : E)) (j : ℕ) (s : ℝ) (f : H^{s}(E, F)) :
    highFreqTailCLM F φ j s f = f - lowFreqCutoffCLM F φ j s f := by rfl

/-- Underlying tempered distribution of `highFreqTailCLM F φ j s f`. -/
@[simp, grind =]
theorem toDistr_highFreqTailCLM (φ : ContDiffBump (0 : E)) (j : ℕ) (s : ℝ) (f : H^{s}(E, F)) :
    (highFreqTailCLM F φ j s f).toDistr =
      TemperedDistribution.fourierMultiplierCLM F
        (fun ξ ↦ (1 : ℂ) - (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)) f.toDistr := by
  rw [highFreqTailCLM_apply, BesselPotentialSpace.toDistr_sub, toDistr_lowFreqCutoffCLM_eq,
    ← highFreqTail_eq_sub, highFreqTail_apply]

/-- Underlying tempered distribution of `highFreqTailCLM F φ j s f` as `highFreqTail`. -/
theorem toDistr_highFreqTailCLM_eq (φ : ContDiffBump (0 : E)) (j : ℕ) (s : ℝ) (f : H^{s}(E, F)) :
    (highFreqTailCLM F φ j s f).toDistr = highFreqTail F φ j f.toDistr := by
  rw [toDistr_highFreqTailCLM, highFreqTail_apply]

/-- Splitting `lowFreqCutoffCLM F φ j s f + highFreqTailCLM F φ j s f = f` in `H^{s}(E, F)`. -/
theorem lowFreqCutoffCLM_add_highFreqTailCLM (φ : ContDiffBump (0 : E)) (j : ℕ) (s : ℝ)
    (f : H^{s}(E, F)) :
    lowFreqCutoffCLM F φ j s f + highFreqTailCLM F φ j s f = f := by
  rw [highFreqTailCLM_apply, add_sub_cancel]

/-- `‖highFreqTailCLM F φ j s f‖ ≤ ‖f‖` on `H^{s}(E, F)`. -/
theorem norm_highFreqTailCLM_apply_le (φ : ContDiffBump (0 : E)) (j : ℕ) (s : ℝ)
    (f : H^{s}(E, F)) : ‖highFreqTailCLM F φ j s f‖ ≤ ‖f‖ := by
  refine (le_of_eq ?_).trans (norm_fourierMultiplier_memSobolev_le
    (hasTemperateGrowth_highSymbol φ j) (norm_highSymbol_le_one φ j) s f)
  congr 1
  exact BesselPotentialSpace.ext (by simp [toDistr_highFreqTailCLM])

/-- `highFreqTailCLM` has operator norm at most `1` on `H^{s}(E, F)`. -/
theorem norm_highFreqTailCLM_le (φ : ContDiffBump (0 : E)) (j : ℕ) (s : ℝ) :
    ‖highFreqTailCLM (E := E) (F := F) φ j s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦
    (norm_highFreqTailCLM_apply_le φ j s f).trans_eq (one_mul _).symm

/-- Action of `lowFreqCutoffCLM F φ j s` on a Schwartz function embedded in `H^{s}(E, F)`. -/
theorem lowFreqCutoffCLM_toBesselPotentialSpaceCLM (φ : ContDiffBump (0 : E)) (j : ℕ) (s : ℝ)
    (u : 𝓢(E, F)) :
    lowFreqCutoffCLM F φ j s (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2
        (SchwartzMap.fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)) u) := by
  refine BesselPotentialSpace.ext ?_
  rw [toDistr_lowFreqCutoffCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
  exact TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
    (hasTemperateGrowth_lowSymbol φ j) u

/-- Action of `highFreqTailCLM F φ j s` on a Schwartz function embedded in `H^{s}(E, F)`. -/
theorem highFreqTailCLM_toBesselPotentialSpaceCLM (φ : ContDiffBump (0 : E)) (j : ℕ) (s : ℝ)
    (u : 𝓢(E, F)) :
    highFreqTailCLM F φ j s (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2
        (SchwartzMap.fourierMultiplierCLM F
          (fun ξ ↦ (1 : ℂ) - (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)) u) := by
  refine BesselPotentialSpace.ext ?_
  rw [toDistr_highFreqTailCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
  exact TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
    (hasTemperateGrowth_highSymbol φ j) u

variable (F) in
/-- The high-frequency tail operator `Id - S_j` viewed as a bounded linear map
`H^{s}(E, F) →L[ℂ] H^{σ}(E, F)` for `σ ≤ s` via the Sobolev inclusion `H^s ↪ H^σ`. -/
def highFreqTailToSubCLM (φ : ContDiffBump (0 : E)) (j : ℕ) {σ s : ℝ} (hσs : σ ≤ s) :
    H^{s}(E, F) →L[ℂ] H^{σ}(E, F) :=
  BesselPotentialSpace.inclusion hσs ∘L highFreqTailCLM F φ j s

/-- Definitional factorization of `LittlewoodPaley.highFreqTailToSubCLM`. -/
theorem highFreqTailToSubCLM_def (φ : ContDiffBump (0 : E)) (j : ℕ) {σ s : ℝ} (hσs : σ ≤ s) :
    highFreqTailToSubCLM (F := F) φ j hσs =
      BesselPotentialSpace.inclusion hσs ∘L highFreqTailCLM F φ j s := by rfl

/-- Applying `highFreqTailToSubCLM F φ j hσs` to `f : H^{s}(E, F)`. -/
@[simp, grind =]
theorem highFreqTailToSubCLM_apply (φ : ContDiffBump (0 : E)) (j : ℕ) {σ s : ℝ} (hσs : σ ≤ s)
    (f : H^{s}(E, F)) :
    highFreqTailToSubCLM F φ j hσs f =
      BesselPotentialSpace.inclusion hσs (highFreqTailCLM F φ j s f) := by rfl

/-- Underlying tempered distribution of `highFreqTailToSubCLM F φ j hσs f`. -/
theorem toDistr_highFreqTailToSubCLM (φ : ContDiffBump (0 : E)) (j : ℕ) {σ s : ℝ} (hσs : σ ≤ s)
    (f : H^{s}(E, F)) :
    (highFreqTailToSubCLM F φ j hσs f).toDistr = highFreqTail F φ j f.toDistr := by
  rw [highFreqTailToSubCLM_apply, BesselPotentialSpace.toDistr_inclusion,
    toDistr_highFreqTailCLM_eq]

/-- Action of `highFreqTailToSubCLM F φ j hσs` on a Schwartz function embedded in `H^{s}(E, F)`. -/
theorem highFreqTailToSubCLM_toBesselPotentialSpaceCLM (φ : ContDiffBump (0 : E)) (j : ℕ)
    {σ s : ℝ} (hσs : σ ≤ s) (u : 𝓢(E, F)) :
    highFreqTailToSubCLM F φ j hσs (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM σ 2
        (SchwartzMap.fourierMultiplierCLM F
          (fun ξ ↦ (1 : ℂ) - (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)) u) := by
  rw [highFreqTailToSubCLM_apply, highFreqTailCLM_toBesselPotentialSpaceCLM,
    BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
private theorem memLp_lineDerivSymbol (v : E) :
    MemLp (fun ξ : E ↦ (2 * Real.pi * Complex.I) *
        (((inner ℝ ξ v * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ))) ∞ (volume : Measure E) :=
  memLp_top_of_bound
    (hasTemperateGrowth_lineDerivSymbol v).1.continuous.aestronglyMeasurable
    (2 * Real.pi * ‖v‖) (.of_forall (norm_lineDerivSymbol_le v))

private def gradCompCLM (s : ℝ) (v : E) : H^{s}(E, F) →L[ℂ] H^{s - 1}(E, F) :=
  ((BesselPotentialSpace.toLpₗᵢ E F (s - 1) 2).symm.toContinuousLinearEquiv :
      Lp F 2 (volume : Measure E) →L[ℂ] H^{s - 1}(E, F)) ∘L
    MeasureTheory.Lp.fourierMultiplierCLM F ((memLp_lineDerivSymbol v).toLp _) ∘L
    ((BesselPotentialSpace.toLpₗᵢ E F s 2).toContinuousLinearEquiv :
      H^{s}(E, F) →L[ℂ] Lp F 2 (volume : Measure E))

private theorem toDistr_gradCompCLM (s : ℝ) (v : E) (f : H^{s}(E, F)) :
    (gradCompCLM s v f).toDistr = ∂_{v} f.toDistr := by
  have hb : besselPotential E F (s - 1) (gradCompCLM s v f).toDistr =
      besselPotential E F (s - 1) (∂_{v} f.toDistr) := by
    have htoLp : ((gradCompCLM s v f).toLp : Lp F 2 (volume : Measure E)) =
        MeasureTheory.Lp.fourierMultiplierCLM F ((memLp_lineDerivSymbol v).toLp _) f.toLp := by
      rw [← BesselPotentialSpace.toLpₗᵢ_apply, gradCompCLM]; simp
    rw [BesselPotentialSpace.bessel_toDistr_eq_toLp, htoLp,
      ← MeasureTheory.Lp.fourierMultiplierCLM_toTemperedDistribution_eq f.toLp
        (hasTemperateGrowth_lineDerivSymbol v) (memLp_lineDerivSymbol v),
      ← f.bessel_toDistr_eq_toLp, show besselPotential E F (s - 1) (∂_{v} f.toDistr) =
        besselPotential E F s (besselPotential E F (-1) (∂_{v} f.toDistr)) by
        rw [besselPotential_besselPotential_apply, neg_add_eq_sub],
      besselPotential_neg_one_lineDerivOp_eq, map_smul]
    have hcomm : besselPotential E F s (TemperedDistribution.fourierMultiplierCLM F
          (fun x : E ↦ (((inner ℝ x v * (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ))) f.toDistr) =
        TemperedDistribution.fourierMultiplierCLM F
          (fun x : E ↦ (((inner ℝ x v * (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)))
          (besselPotential E F s f.toDistr) := by
      simp only [besselPotential]
      rw [TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
          (by fun_prop) (by fun_prop),
        TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
          (by fun_prop) (by fun_prop), mul_comm]
    rw [hcomm, TemperedDistribution.fourierMultiplierCLM_apply,
      TemperedDistribution.fourierMultiplierCLM_apply, ← FourierTransform.fourierInv_smul]
    congr 1; ext ψ
    rw [TemperedDistribution.smulLeftCLM_apply_apply, smul_apply,
      TemperedDistribution.smulLeftCLM_apply_apply, ← map_smul]
    congr 1; ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_lineDerivSymbol v), smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), smul_eq_mul, smul_eq_mul, smul_eq_mul,
      mul_assoc]
  simpa using congrArg (besselPotential E F (-(s - 1))) hb

private theorem gradCompCLM_eq_toBesselPotentialSpace (s : ℝ) (v : E) (f : H^{s}(E, F)) :
    gradCompCLM s v f = (f.memSobolev_toDistr.lineDerivOp (m := v)).toBesselPotentialSpace :=
  BesselPotentialSpace.ext (by rw [toDistr_gradCompCLM, MemSobolev.toBesselPotentialSpace_toDistr])

private theorem norm_gradCompCLM_apply_le (s : ℝ) (v : E) (f : H^{s}(E, F)) :
    ‖gradCompCLM s v f‖ ≤ 2 * Real.pi * ‖v‖ * ‖f‖ := by
  have htoLp : (gradCompCLM s v f).toLp =
      MeasureTheory.Lp.fourierMultiplierCLM F ((memLp_lineDerivSymbol v).toLp _) f.toLp := by
    rw [← BesselPotentialSpace.toLpₗᵢ_apply, gradCompCLM]; simp
  rw [← BesselPotentialSpace.norm_toLp_eq, htoLp, ← BesselPotentialSpace.norm_toLp_eq f]
  refine (MeasureTheory.Lp.norm_fourierMultiplierCLM_apply_le _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [MeasureTheory.Lp.norm_toLp,
    eLpNorm_exponent_top (memLp_lineDerivSymbol v).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (eLpNormEssSup_le_of_ae_bound (.of_forall (norm_lineDerivSymbol_le v)))

/-- The **squared Sobolev gradient norm** `∑ i, ‖∂_{b i} f‖_{H^{s-1}} ^ 2` of `f ∈ H^{s}(E, F)`
with respect to a finite orthonormal basis `b` of `E`. -/
def sobolevGradNormSq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (s : ℝ)
    (f : H^{s}(E, F)) : ℝ :=
  ∑ i : ι, ‖(f.memSobolev_toDistr.lineDerivOp (m := b i)).toBesselPotentialSpace‖ ^ 2

/-- Definitional formula for `LittlewoodPaley.sobolevGradNormSq`. -/
theorem sobolevGradNormSq_def {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (s : ℝ) :
    sobolevGradNormSq (F := F) b s = fun f ↦
      ∑ i : ι,
        ‖(f.memSobolev_toDistr.lineDerivOp (m := b i)).toBesselPotentialSpace‖ ^ 2 := by rfl

/-- Applied formula for `LittlewoodPaley.sobolevGradNormSq`. -/
@[simp, grind =]
theorem sobolevGradNormSq_apply {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (s : ℝ)
    (f : H^{s}(E, F)) :
    sobolevGradNormSq b s f =
      ∑ i : ι,
        ‖(f.memSobolev_toDistr.lineDerivOp (m := b i)).toBesselPotentialSpace‖ ^ 2 := by rfl

/-- The **Sobolev gradient norm** `‖∇ f‖_{H^{s-1}} = (∑ i, ‖∂_{b i} f‖_{H^{s-1}} ^ 2) ^ (1 / 2)`
of `f ∈ H^{s}(E, F)` with respect to a finite orthonormal basis `b` of `E`. -/
def sobolevGradNorm {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (s : ℝ)
    (f : H^{s}(E, F)) : ℝ :=
  Real.sqrt (sobolevGradNormSq b s f)

/-- Definitional formula for `LittlewoodPaley.sobolevGradNorm`. -/
theorem sobolevGradNorm_def {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (s : ℝ) :
    sobolevGradNorm (F := F) b s = fun f ↦ Real.sqrt (sobolevGradNormSq b s f) := by rfl

/-- Applied formula for `LittlewoodPaley.sobolevGradNorm`. -/
@[simp, grind =]
theorem sobolevGradNorm_apply {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (s : ℝ)
    (f : H^{s}(E, F)) :
    sobolevGradNorm b s f = Real.sqrt
      (∑ i : ι, ‖(f.memSobolev_toDistr.lineDerivOp (m := b i)).toBesselPotentialSpace‖ ^ 2) := by
  rfl

/-- Relation `sobolevGradNorm b s f = Real.sqrt (sobolevGradNormSq b s f)`. -/
theorem sobolevGradNorm_eq_sqrt_sobolevGradNormSq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (s : ℝ) (f : H^{s}(E, F)) :
    sobolevGradNorm b s f = Real.sqrt (sobolevGradNormSq b s f) := by rfl

/-- Nonnegativity of `sobolevGradNormSq`. -/
theorem sobolevGradNormSq_nonneg {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (s : ℝ)
    (f : H^{s}(E, F)) : 0 ≤ sobolevGradNormSq b s f :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `sobolevGradNorm`. -/
theorem sobolevGradNorm_nonneg {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (s : ℝ)
    (f : H^{s}(E, F)) : 0 ≤ sobolevGradNorm b s f :=
  Real.sqrt_nonneg _

/-- Squaring `sobolevGradNorm` recovers `sobolevGradNormSq`. -/
theorem sobolevGradNorm_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (s : ℝ)
    (f : H^{s}(E, F)) : sobolevGradNorm b s f ^ 2 = sobolevGradNormSq b s f :=
  Real.sq_sqrt (sobolevGradNormSq_nonneg b s f)

/-- `sobolevGradNormSq` vanishes at `0`. -/
theorem sobolevGradNormSq_zero {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (s : ℝ) :
    sobolevGradNormSq b s (0 : H^{s}(E, F)) = 0 := by
  simp only [sobolevGradNormSq_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← gradCompCLM_eq_toBesselPotentialSpace, map_zero, norm_zero, sq, mul_zero]

/-- `sobolevGradNorm` vanishes at `0`. -/
theorem sobolevGradNorm_zero {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (s : ℝ) :
    sobolevGradNorm b s (0 : H^{s}(E, F)) = 0 := by
  rw [sobolevGradNorm_eq_sqrt_sobolevGradNormSq, sobolevGradNormSq_zero, Real.sqrt_zero]

/-- Positive homogeneity of `sobolevGradNormSq` under complex scalar multiplication. -/
theorem sobolevGradNormSq_smul {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (s : ℝ)
    (c : ℂ) (f : H^{s}(E, F)) :
    sobolevGradNormSq b s (c • f) = ‖c‖ ^ 2 * sobolevGradNormSq b s f := by
  simp only [sobolevGradNormSq_apply, ← gradCompCLM_eq_toBesselPotentialSpace, map_smul, norm_smul,
    mul_pow, ← Finset.mul_sum]

/-- Positive homogeneity of `sobolevGradNorm` under complex scalar multiplication. -/
theorem sobolevGradNorm_smul {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (s : ℝ)
    (c : ℂ) (f : H^{s}(E, F)) :
    sobolevGradNorm b s (c • f) = ‖c‖ * sobolevGradNorm b s f := by
  rw [sobolevGradNorm_eq_sqrt_sobolevGradNormSq, sobolevGradNormSq_smul,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rfl

/-- Triangle inequality for `sobolevGradNorm`. -/
theorem sobolevGradNorm_add_le {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (s : ℝ)
    (f g : H^{s}(E, F)) :
    sobolevGradNorm b s (f + g) ≤ sobolevGradNorm b s f + sobolevGradNorm b s g := by
  let N (i : ι) (x : H^{s}(E, F)) : ℝ := ‖gradCompCLM s (b i) x‖
  have hsq (x : H^{s}(E, F)) : sobolevGradNormSq b s x = ∑ i : ι, N i x ^ 2 := by
    simp only [sobolevGradNormSq_apply, ← gradCompCLM_eq_toBesselPotentialSpace, N]
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (add_nonneg (sobolevGradNorm_nonneg b s f) (sobolevGradNorm_nonneg b s g)) ?_
  rw [sobolevGradNorm_sq, add_sq, sobolevGradNorm_sq, sobolevGradNorm_sq]
  have hcs : ∑ i : ι, N i f * N i g ≤ sobolevGradNorm b s f * sobolevGradNorm b s g := by
    refine le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (sobolevGradNorm_nonneg b s f) (sobolevGradNorm_nonneg b s g)) ?_
    rw [mul_pow, sobolevGradNorm_sq, sobolevGradNorm_sq, hsq, hsq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ N i f) (fun i ↦ N i g)
  have hterm (i : ι) : N i (f + g) ^ 2 ≤ N i f ^ 2 + 2 * (N i f * N i g) + N i g ^ 2 := by
    have hadd : N i (f + g) ≤ N i f + N i g := by
      simpa only [N, map_add] using norm_add_le (gradCompCLM s (b i) f) (gradCompCLM s (b i) g)
    nlinarith [norm_nonneg (gradCompCLM s (b i) (f + g)),
      norm_nonneg (gradCompCLM s (b i) f), norm_nonneg (gradCompCLM s (b i) g)]
  calc sobolevGradNormSq b s (f + g)
      = ∑ i : ι, N i (f + g) ^ 2 := hsq (f + g)
    _ ≤ ∑ i : ι, (N i f ^ 2 + 2 * (N i f * N i g) + N i g ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i : ι, N i f ^ 2) + 2 * (∑ i : ι, N i f * N i g) + (∑ i : ι, N i g ^ 2) := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ sobolevGradNormSq b s f + 2 * sobolevGradNorm b s f * sobolevGradNorm b s g +
          sobolevGradNormSq b s g := by rw [← hsq f, ← hsq g]; linarith

/-- Upper bound `‖∇ f‖_{H^{s-1}} ≤ 2π √(dim E) ‖f‖_{H^s}`. -/
theorem sobolevGradNorm_le_two_pi_mul {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (s : ℝ) (f : H^{s}(E, F)) :
    sobolevGradNorm b s f ≤ 2 * Real.pi * Real.sqrt (Module.finrank ℝ E) * ‖f‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [sobolevGradNorm_sq, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc sobolevGradNormSq b s f
      = ∑ i : ι, ‖gradCompCLM s (b i) f‖ ^ 2 := by
        simp only [sobolevGradNormSq_apply, ← gradCompCLM_eq_toBesselPotentialSpace]
    _ ≤ ∑ i : ι, (2 * Real.pi * ‖b i‖ * ‖f‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
          (norm_gradCompCLM_apply_le s (b i) f) 2
    _ = ∑ _i : ι, (2 * Real.pi) ^ 2 * ‖f‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [b.norm_eq_one i, mul_one, mul_pow]
    _ = (2 * Real.pi) ^ 2 * (Module.finrank ℝ E : ℝ) * ‖f‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Module.finrank_eq_card_basis b.toBasis]
        ring

/-- Continuity of `sobolevGradNorm b s` on `H^{s}(E, F)`. -/
theorem continuous_sobolevGradNorm {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (s : ℝ) : Continuous (sobolevGradNorm (F := F) b s) := by
  have heq : sobolevGradNorm (F := F) b s =
      fun f ↦ Real.sqrt (∑ i : ι, ‖gradCompCLM (F := F) s (b i) f‖ ^ 2) := by
    ext f; simp only [sobolevGradNorm_apply, ← gradCompCLM_eq_toBesselPotentialSpace]
  rw [heq]
  exact (continuous_finsetSum Finset.univ fun i _ ↦
    (gradCompCLM (F := F) s (b i)).continuous.norm.pow 2).sqrt

omit [CompleteSpace F] in
private lemma eLpNorm_two_toReal_sq_eq_integral {g : E → F}
    (hg : MemLp g 2 (volume : Measure E)) :
    (eLpNorm g 2 volume).toReal ^ 2 = ∫ ξ : E, ‖g ξ‖ ^ 2 := by
  rw [← MeasureTheory.Lp.norm_toLp (hf := hg), norm_sq_eq_integral_norm_sq]
  exact integral_congr_ae (hg.coeFn_toLp.mono fun ξ hξ ↦ by dsimp only; rw [hξ])

private lemma norm_toBesselPotentialSpaceCLM_sq (σ : ℝ) (u : 𝓢(E, F)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM σ 2 u‖ ^ 2 =
      ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ σ * ‖𝓕 u ξ‖ ^ 2 := by
  rw [SchwartzMap.norm_toBesselPotentialSpaceCLM, eLpNorm_two_toReal_sq_eq_integral
    (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier σ u 2)]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_); dsimp only
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
    ← Real.rpow_two, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2)]
  ring_nf

private lemma gradCompCLM_toBesselPotentialSpaceCLM (s : ℝ) (v : E) (u : 𝓢(E, F)) :
    gradCompCLM s v (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 (∂_{v} u) := by
  refine BesselPotentialSpace.ext ?_
  rw [toDistr_gradCompCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq]

omit [CompleteSpace F] in
private lemma integrable_norm_sq_rpow_fourier (σ : ℝ) (u : 𝓢(E, F)) :
    Integrable (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ σ * ‖𝓕 u ξ‖ ^ 2) (volume : Measure E) := by
  have hmem := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier σ u 2
  refine (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem |>.congr
    (.of_forall fun ξ ↦ ?_); dsimp only
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
    ← Real.rpow_two, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2)]
  ring_nf

omit [CompleteSpace F] in
private lemma memLp_norm_mul_rpow_fourier (s : ℝ) (u : 𝓢(E, F)) :
    MemLp (fun ξ : E ↦ (‖ξ‖ * (1 + ‖ξ‖ ^ 2) ^ ((s - 1) / 2)) • 𝓕 u ξ) 2 (volume : Measure E) := by
  have hcont : Continuous fun ξ : E ↦ (‖ξ‖ * (1 + ‖ξ‖ ^ 2) ^ ((s - 1) / 2)) • 𝓕 u ξ :=
    (continuous_norm.mul (continuous_one_add_norm_sq_rpow ((s - 1) / 2))).smul (𝓕 u).continuous
  refine (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s u 2).of_le
    hcont.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
  rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  have hnorm : ‖ξ‖ ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by linarith)
  calc ‖ξ‖ * (1 + ‖ξ‖ ^ 2) ^ ((s - 1) / 2) * ‖𝓕 u ξ‖
      ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ ((s - 1) / 2) * ‖𝓕 u ξ‖ := by gcongr
    _ = (1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖𝓕 u ξ‖ := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)]; congr 2; ring

omit [CompleteSpace F] in
private lemma integrable_grad_integrand (s : ℝ) (u : 𝓢(E, F)) :
    Integrable (fun ξ : E ↦ ‖ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (s - 1) * ‖𝓕 u ξ‖ ^ 2)
      (volume : Measure E) := by
  have hmem := memLp_norm_mul_rpow_fourier s u
  refine (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem |>.congr
    (.of_forall fun ξ ↦ ?_); dsimp only
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow,
    ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ ((s - 1) / 2)) 2,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2)]
  ring_nf

/-- Plancherel formula for `sobolevGradNormSq` on Schwartz functions:
`sobolevGradNormSq b s (u : H^s) = (2π)² ∫ ‖ξ‖² (1 + ‖ξ‖²)^{s-1} ‖𝓕 u ξ‖² dξ`. -/
theorem sobolevGradNormSq_toBesselPotentialSpaceCLM {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (s : ℝ) (u : 𝓢(E, F)) :
    sobolevGradNormSq b s (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      (2 * Real.pi) ^ 2 * ∫ ξ : E, ‖ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (s - 1) * ‖𝓕 u ξ‖ ^ 2 := by
  have hterm (i : ι) :
      ‖gradCompCLM s (b i) (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)‖ ^ 2 =
        (2 * Real.pi) ^ 2 * ∫ ξ : E, ⟪ξ, b i⟫ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (s - 1) * ‖𝓕 u ξ‖ ^ 2 := by
    rw [gradCompCLM_toBesselPotentialSpaceCLM, norm_toBesselPotentialSpaceCLM_sq,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_); dsimp only
    rw [SchwartzMap.fourier_lineDerivOp_apply, norm_smul, norm_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, mul_one, mul_pow, mul_pow, mul_pow, sq_abs]
    ring
  have hint (i : ι) :
      Integrable (fun ξ : E ↦ ⟪ξ, b i⟫ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (s - 1) * ‖𝓕 u ξ‖ ^ 2)
        (volume : Measure E) := by
    have hcont : Continuous fun ξ : E ↦ ⟪ξ, b i⟫ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (s - 1) * ‖𝓕 u ξ‖ ^ 2 :=
      (((continuous_id.inner continuous_const).pow 2).mul
        (continuous_one_add_norm_sq_rpow (s - 1))).mul ((𝓕 u).continuous.norm.pow 2)
    refine (integrable_norm_sq_rpow_fourier s u).mono' hcont.aestronglyMeasurable
      (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hinner_sq : ⟪ξ, b i⟫ ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by
      have h1 : |⟪ξ, b i⟫| ≤ ‖ξ‖ := by
        simpa [b.norm_eq_one i] using abs_real_inner_le_norm ξ (b i)
      have h2 : ⟪ξ, b i⟫ ^ 2 ≤ ‖ξ‖ ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      linarith
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    calc ⟪ξ, b i⟫ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (s - 1) * ‖𝓕 u ξ‖ ^ 2
        ≤ (1 + ‖ξ‖ ^ 2) ^ (1 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (s - 1) * ‖𝓕 u ξ‖ ^ 2 := by
          rw [Real.rpow_one]; gcongr
      _ = (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 u ξ‖ ^ 2 := by rw [← Real.rpow_add hpos, add_sub_cancel]
  simp only [sobolevGradNormSq_apply, ← gradCompCLM_eq_toBesselPotentialSpace, hterm,
    ← Finset.mul_sum, ← integral_finsetSum Finset.univ fun i _ ↦ hint i]
  congr 2; ext ξ; simp only [← Finset.sum_mul, b.sum_sq_inner_left]

/-- Plancherel `L²` norm formula for `sobolevGradNorm` on Schwartz functions:
`sobolevGradNorm b s (u : H^s) = 2π ‖ξ ↦ (‖ξ‖ (1 + ‖ξ‖²)^((s-1)/2)) • 𝓕 u ξ‖_{L²}`. -/
theorem sobolevGradNorm_toBesselPotentialSpaceCLM {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (s : ℝ) (u : 𝓢(E, F)) :
    sobolevGradNorm b s (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      2 * Real.pi *
        (eLpNorm (fun ξ : E ↦ (‖ξ‖ * (1 + ‖ξ‖ ^ 2) ^ ((s - 1) / 2)) • 𝓕 u ξ)
          2 volume).toReal := by
  have hlp :
      (eLpNorm (fun ξ : E ↦ (‖ξ‖ * (1 + ‖ξ‖ ^ 2) ^ ((s - 1) / 2)) • 𝓕 u ξ) 2 volume).toReal ^ 2 =
        ∫ ξ : E, ‖ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (s - 1) * ‖𝓕 u ξ‖ ^ 2 := by
    rw [eLpNorm_two_toReal_sq_eq_integral (memLp_norm_mul_rpow_fourier s u)]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_); dsimp only
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow,
      ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ ((s - 1) / 2)) 2,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2)]
    ring_nf
  rw [sobolevGradNorm_eq_sqrt_sobolevGradNormSq, sobolevGradNormSq_toBesselPotentialSpaceCLM,
    ← hlp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    Real.sqrt_sq ENNReal.toReal_nonneg]

/-- `L²` Fourier integral formula for `‖highFreqTailToSubCLM F φ j hσs (u : H^s)‖ ^ 2` on
Schwartz functions `u : 𝓢(E, F)`. -/
theorem norm_highFreqTailToSubCLM_toBesselPotentialSpaceCLM_sq (φ : ContDiffBump (0 : E))
    (j : ℕ) {σ s : ℝ} (hσs : σ ≤ s) (u : 𝓢(E, F)) :
    ‖highFreqTailToSubCLM F φ j hσs (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)‖ ^ 2 =
      ∫ ξ : E, |1 - φ (((2 : ℝ) ^ j)⁻¹ • ξ)| ^ 2 * (1 + ‖ξ‖ ^ 2) ^ σ * ‖𝓕 u ξ‖ ^ 2 := by
  rw [highFreqTailToSubCLM_toBesselPotentialSpaceCLM, norm_toBesselPotentialSpaceCLM_sq]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_highSymbol φ j), norm_smul, mul_pow,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  ring

end SobolevOperators

/-! ### 3. Sharp Sobolev High-Frequency Tail Inequalities (`σ ≤ s`) -/

section TailInequalities

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

omit [CompleteSpace F] in
private lemma integrable_highFreqTail_integrand (φ : ContDiffBump (0 : E)) (j : ℕ) (σ : ℝ)
    (u : 𝓢(E, F)) :
    Integrable
      (fun ξ : E ↦ |1 - φ (((2 : ℝ) ^ j)⁻¹ • ξ)| ^ 2 * (1 + ‖ξ‖ ^ 2) ^ σ * ‖𝓕 u ξ‖ ^ 2)
      (volume : Measure E) := by
  have hcont : Continuous fun ξ : E ↦
      |1 - φ (((2 : ℝ) ^ j)⁻¹ • ξ)| ^ 2 * (1 + ‖ξ‖ ^ 2) ^ σ * ‖𝓕 u ξ‖ ^ 2 :=
    ((((continuous_const.sub (φ.continuous.comp (continuous_const_smul _))).abs.pow 2).mul
      (continuous_one_add_norm_sq_rpow σ)).mul ((𝓕 u).continuous.norm.pow 2))
  refine (integrable_norm_sq_rpow_fourier σ u).mono' hcont.aestronglyMeasurable
    (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hle := abs_one_sub_bump_sq_le_one φ j ξ
  calc |1 - φ (((2 : ℝ) ^ j)⁻¹ • ξ)| ^ 2 * (1 + ‖ξ‖ ^ 2) ^ σ * ‖𝓕 u ξ‖ ^ 2
      ≤ 1 * (1 + ‖ξ‖ ^ 2) ^ σ * ‖𝓕 u ξ‖ ^ 2 := by gcongr
    _ = (1 + ‖ξ‖ ^ 2) ^ σ * ‖𝓕 u ξ‖ ^ 2 := by rw [one_mul]

omit [CompleteSpace F] in
private lemma pointwise_highFreqTail_sq_bound (φ : ContDiffBump (0 : E)) (j : ℕ) {σ s : ℝ}
    (hσs : σ ≤ s) (u : 𝓢(E, F)) (ξ : E) :
    |1 - φ (((2 : ℝ) ^ j)⁻¹ • ξ)| ^ 2 * (1 + ‖ξ‖ ^ 2) ^ σ * ‖𝓕 u ξ‖ ^ 2 ≤
      ((1 + φ.rIn ^ (-2 : ℝ)) * φ.rIn ^ (-(2 * (s - σ))) *
        (2 : ℝ) ^ (-((2 : ℝ) * (j : ℝ) * (s - σ)))) *
        (‖ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (s - 1) * ‖𝓕 u ξ‖ ^ 2) := by
  have hr0 : 0 ≤ φ.rIn := φ.rIn_pos.le
  rcases le_or_gt ‖ξ‖ (2 ^ j * φ.rIn) with hξ | hξ
  · rw [φ.one_of_mem_closedBall ((mem_closedBall_two_pow_inv_smul_iff j φ.rIn ξ).2 hξ),
      sub_self, abs_zero, zero_pow two_ne_zero, zero_mul, zero_mul]
    positivity
  · have hr : 0 < 2 ^ j * φ.rIn := mul_pos (pow_pos two_pos j) φ.rIn_pos
    have hξ0 : 0 < ‖ξ‖ := hr.trans hξ
    have hnorm_ge : φ.rIn ≤ ‖ξ‖ := by
      have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two; nlinarith [φ.rIn_pos]
    have hcut := abs_one_sub_bump_sq_le_one φ j ξ
    have hfac1 : (1 + ‖ξ‖ ^ 2) / ‖ξ‖ ^ 2 ≤ 1 + φ.rIn ^ (-2 : ℝ) := by
      have hsq : φ.rIn ^ 2 ≤ ‖ξ‖ ^ 2 :=
        sq_le_sq.2 (by rw [abs_of_pos φ.rIn_pos, abs_of_pos hξ0]; exact hnorm_ge)
      have hinv : (‖ξ‖ ^ 2)⁻¹ ≤ (φ.rIn ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos φ.rIn_pos) hsq
      rw [div_eq_mul_inv, add_mul, mul_inv_cancel₀ (sq_pos_of_pos hξ0).ne',
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr0, Real.rpow_natCast]
      linarith
    have hfac2 : (1 + ‖ξ‖ ^ 2) ^ (σ - s) ≤
        φ.rIn ^ (-(2 * (s - σ))) * (2 : ℝ) ^ (-((2 : ℝ) * (j : ℝ) * (s - σ))) := by
      have hsq_le : (2 ^ j * φ.rIn) ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by
        have h1 : (2 ^ j * φ.rIn) ^ 2 ≤ ‖ξ‖ ^ 2 :=
          sq_le_sq.2 (by rw [abs_of_pos hr, abs_of_pos hξ0]; exact hξ.le)
        linarith
      calc (1 + ‖ξ‖ ^ 2) ^ (σ - s)
          ≤ ((2 ^ j * φ.rIn) ^ 2) ^ (σ - s) :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr) hsq_le (sub_nonpos.2 hσs)
        _ = ((2 : ℝ) ^ j) ^ (2 * (σ - s)) * φ.rIn ^ (2 * (σ - s)) := by
            rw [← Real.rpow_natCast (2 ^ j * φ.rIn) 2, ← Real.rpow_mul hr.le, Nat.cast_ofNat,
              Real.mul_rpow (pow_nonneg zero_le_two _) hr0]
        _ = φ.rIn ^ (-(2 * (s - σ))) * (2 : ℝ) ^ (-((2 : ℝ) * (j : ℝ) * (s - σ))) := by
            rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two, mul_comm]
            congr 1 <;> [congr 1; congr 1] <;> ring
    have hweight : (1 + ‖ξ‖ ^ 2) ^ σ =
        (1 + ‖ξ‖ ^ 2) ^ (σ - s) * ((1 + ‖ξ‖ ^ 2) / ‖ξ‖ ^ 2) *
          (‖ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (s - 1)) := by
      have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
      have hξsq : ‖ξ‖ ^ 2 ≠ 0 := (sq_pos_of_pos hξ0).ne'
      calc (1 + ‖ξ‖ ^ 2) ^ σ
          = (1 + ‖ξ‖ ^ 2) ^ (σ - s + 1 + (s - 1)) := by congr 1; ring
        _ = (1 + ‖ξ‖ ^ 2) ^ (σ - s) * (1 + ‖ξ‖ ^ 2) ^ (1 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (s - 1) := by
            rw [Real.rpow_add hpos, Real.rpow_add hpos]
        _ = _ := by rw [Real.rpow_one]; field_simp [hξsq]
    have hfac2_nn : 0 ≤ φ.rIn ^ (-(2 * (s - σ))) *
        (2 : ℝ) ^ (-((2 : ℝ) * (j : ℝ) * (s - σ))) := by positivity
    calc |1 - φ (((2 : ℝ) ^ j)⁻¹ • ξ)| ^ 2 * (1 + ‖ξ‖ ^ 2) ^ σ * ‖𝓕 u ξ‖ ^ 2
        ≤ 1 * (1 + ‖ξ‖ ^ 2) ^ σ * ‖𝓕 u ξ‖ ^ 2 := by gcongr
      _ = (1 + ‖ξ‖ ^ 2) ^ (σ - s) * ((1 + ‖ξ‖ ^ 2) / ‖ξ‖ ^ 2) *
            (‖ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (s - 1) * ‖𝓕 u ξ‖ ^ 2) := by rw [one_mul, hweight]; ring
      _ ≤ (φ.rIn ^ (-(2 * (s - σ))) * (2 : ℝ) ^ (-((2 : ℝ) * (j : ℝ) * (s - σ)))) *
            (1 + φ.rIn ^ (-2 : ℝ)) * (‖ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (s - 1) * ‖𝓕 u ξ‖ ^ 2) := by gcongr
      _ = ((1 + φ.rIn ^ (-2 : ℝ)) * φ.rIn ^ (-(2 * (s - σ))) *
            (2 : ℝ) ^ (-((2 : ℝ) * (j : ℝ) * (s - σ)))) *
            (‖ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (s - 1) * ‖𝓕 u ξ‖ ^ 2) := by ring

/-- **Sharp Sobolev high-frequency tail inequality** for an arbitrary smooth bump cutoff `φ`:
for all `σ ≤ s`, `j : ℕ`, orthonormal basis `b`, and `f ∈ H^{s}(E, F)`,
`‖(Id - S_j) f‖_{H^σ} ≤ (√(1 + φ.rIn⁻²) * φ.rIn^{-(s - σ)} / (2π)) * ‖∇ f‖_{H^{s-1}} *
2^{-j(s - σ)}`. -/
theorem norm_highFreqTail_le {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (φ : ContDiffBump (0 : E)) {σ s : ℝ} (hσs : σ ≤ s) (j : ℕ) (f : H^{s}(E, F)) :
    ‖highFreqTailToSubCLM F φ j hσs f‖ ≤
      (Real.sqrt (1 + φ.rIn ^ (-2 : ℝ)) * φ.rIn ^ (-(s - σ)) / (2 * Real.pi)) *
        sobolevGradNorm b s f * (2 : ℝ) ^ (-((j : ℝ) * (s - σ))) := by
  have hr0 : 0 ≤ φ.rIn := φ.rIn_pos.le
  have h1r : 0 ≤ 1 + φ.rIn ^ (-2 : ℝ) := add_nonneg zero_le_one (Real.rpow_nonneg hr0 _)
  let C : ℝ := (Real.sqrt (1 + φ.rIn ^ (-2 : ℝ)) * φ.rIn ^ (-(s - σ)) / (2 * Real.pi)) *
    (2 : ℝ) ^ (-((j : ℝ) * (s - σ)))
  have hC0 : 0 ≤ C := mul_nonneg
    (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hr0 _)) (by positivity))
    (Real.rpow_nonneg zero_le_two _)
  suffices h : ‖highFreqTailToSubCLM F φ j hσs f‖ ≤ C * sobolevGradNorm b s f from
    h.trans_eq (by dsimp [C]; ring)
  refine (SchwartzMap.denseRange_toBesselPotentialSpaceCLM s (p := 2)
      ENNReal.ofNat_ne_top).induction_on f
    (isClosed_le (highFreqTailToSubCLM F φ j hσs).continuous.norm
      (continuous_const.mul (continuous_sobolevGradNorm b s))) fun u ↦ ?_
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC0 (sobolevGradNorm_nonneg b s _)) ?_
  rw [norm_highFreqTailToSubCLM_toBesselPotentialSpaceCLM_sq, mul_pow, sobolevGradNorm_sq,
    sobolevGradNormSq_toBesselPotentialSpaceCLM]
  have hCsq : C ^ 2 * (2 * Real.pi) ^ 2 = (1 + φ.rIn ^ (-2 : ℝ)) * φ.rIn ^ (-(2 * (s - σ))) *
      (2 : ℝ) ^ (-((2 : ℝ) * (j : ℝ) * (s - σ))) := by
    have h2pi : (2 * Real.pi) ≠ 0 := by positivity
    have hr1 : (φ.rIn ^ (-(s - σ))) ^ 2 = φ.rIn ^ (-(2 * (s - σ))) := by
      rw [← Real.rpow_natCast (φ.rIn ^ (-(s - σ))) 2, ← Real.rpow_mul hr0]; congr 1; ring
    have hr2 : ((2 : ℝ) ^ (-((j : ℝ) * (s - σ)))) ^ 2 =
        (2 : ℝ) ^ (-((2 : ℝ) * (j : ℝ) * (s - σ))) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-((j : ℝ) * (s - σ)))) 2, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    dsimp [C]; simp only [mul_pow, div_pow, Real.sq_sqrt h1r, hr1, hr2]; field_simp [h2pi]
  calc ∫ ξ : E, |1 - φ (((2 : ℝ) ^ j)⁻¹ • ξ)| ^ 2 * (1 + ‖ξ‖ ^ 2) ^ σ * ‖𝓕 u ξ‖ ^ 2
      ≤ ∫ ξ : E, ((1 + φ.rIn ^ (-2 : ℝ)) * φ.rIn ^ (-(2 * (s - σ))) *
          (2 : ℝ) ^ (-((2 : ℝ) * (j : ℝ) * (s - σ)))) *
          (‖ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (s - 1) * ‖𝓕 u ξ‖ ^ 2) :=
        integral_mono (integrable_highFreqTail_integrand φ j σ u)
          ((integrable_grad_integrand s u).const_mul _) (pointwise_highFreqTail_sq_bound φ j hσs u)
    _ = C ^ 2 * ((2 * Real.pi) ^ 2 *
          ∫ ξ : E, ‖ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (s - 1) * ‖𝓕 u ξ‖ ^ 2) := by
        rw [integral_const_mul, ← mul_assoc, hCsq]

/-- **Sharp Sobolev high-frequency tail inequality when `1 ≤ φ.rIn`**: the constant
`C_φ = √(1 + φ.rIn⁻²) / (2π)` is independent of `s`, `σ`, `j`, and `f`. -/
theorem norm_highFreqTail_le_of_one_le_rIn {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {φ : ContDiffBump (0 : E)} (hφ : 1 ≤ φ.rIn) {σ s : ℝ} (hσs : σ ≤ s) (j : ℕ)
    (f : H^{s}(E, F)) :
    ‖highFreqTailToSubCLM F φ j hσs f‖ ≤
      (Real.sqrt (1 + φ.rIn ^ (-2 : ℝ)) / (2 * Real.pi)) *
        sobolevGradNorm b s f * (2 : ℝ) ^ (-((j : ℝ) * (s - σ))) := by
  have hrpow : φ.rIn ^ (-(s - σ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hφ (neg_nonpos.2 (sub_nonneg.2 hσs))
  have hgrad0 : 0 ≤ sobolevGradNorm b s f := sobolevGradNorm_nonneg b s f
  refine (norm_highFreqTail_le b φ hσs j f).trans ?_
  gcongr; exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hrpow

/-- **Universal-constant Sobolev high-frequency tail inequality**: whenever `1 ≤ φ.rIn`,
`‖(Id - S_j) f‖_{H^σ} ≤ (√2 / (2π)) * ‖∇ f‖_{H^{s-1}} * 2^{-j(s - σ)}` holds with one
universal constant `√2 / (2π)` independent of `E`, `F`, `b`, `φ`, `s`, `σ`, `j`, and `f`. -/
theorem norm_highFreqTail_le_universal_of_one_le_rIn {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {φ : ContDiffBump (0 : E)} (hφ : 1 ≤ φ.rIn) {σ s : ℝ}
    (hσs : σ ≤ s) (j : ℕ) (f : H^{s}(E, F)) :
    ‖highFreqTailToSubCLM F φ j hσs f‖ ≤
      (Real.sqrt 2 / (2 * Real.pi)) * sobolevGradNorm b s f * (2 : ℝ) ^ (-((j : ℝ) * (s - σ))) := by
  have hr2 : φ.rIn ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hφ (by norm_num)
  have hsqrt : Real.sqrt (1 + φ.rIn ^ (-2 : ℝ)) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
  have hgrad0 : 0 ≤ sobolevGradNorm b s f := sobolevGradNorm_nonneg b s f
  refine (norm_highFreqTail_le_of_one_le_rIn b hφ hσs j f).trans ?_
  gcongr

end TailInequalities

/-! ### 4. Besov Space `B^σ_{2,2}(E; F)` Corollaries -/

section BesovCorollaries

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- `highFreqTail F φ j` maps `B^s_{2,2}(E; F)` into `B^σ_{2,2}(E; F)` for every `σ ≤ s`. -/
theorem memBesov_highFreqTail (φ : ContDiffBump (0 : E)) (j : ℕ) {σ s : ℝ} (hσs : σ ≤ s)
    {u : 𝓢'(E, F)} (hu : u.MemBesov φ s 2 2) :
    (highFreqTail F φ j u).MemBesov φ σ 2 2 := by
  rw [TemperedDistribution.memBesov_two_two_iff_memSobolev] at hu ⊢
  exact (highFreqTail_memSobolev φ j hu).mono hσs

variable (F) in
/-- Continuous linear lift of the high-frequency tail `Id - S_j` from `B^s_{2,2}(E; F)` to
`B^σ_{2,2}(E; F)` (`σ ≤ s`) obtained by conjugating `highFreqTailToSubCLM` with the
Hilbert–Plancherel isomorphism `TauCeti.BesovSpace.equivBesselPotentialSpace`. -/
def highFreqTailBesovToSubCLM (φ : ContDiffBump (0 : E)) (j : ℕ) {σ s : ℝ} (hσs : σ ≤ s) :
    TauCeti.BesovSpace F φ s 2 2 →L[ℂ] TauCeti.BesovSpace F φ σ 2 2 :=
  (TauCeti.BesovSpace.equivBesselPotentialSpace F φ σ).symm.toContinuousLinearMap ∘L
    highFreqTailToSubCLM F φ j hσs ∘L
    (TauCeti.BesovSpace.equivBesselPotentialSpace F φ s).toContinuousLinearMap

/-- Definitional factorization of `LittlewoodPaley.highFreqTailBesovToSubCLM`. -/
theorem highFreqTailBesovToSubCLM_def (φ : ContDiffBump (0 : E)) (j : ℕ) {σ s : ℝ}
    (hσs : σ ≤ s) :
    highFreqTailBesovToSubCLM F φ j hσs =
      (TauCeti.BesovSpace.equivBesselPotentialSpace F φ σ).symm.toContinuousLinearMap ∘L
        highFreqTailToSubCLM F φ j hσs ∘L
        (TauCeti.BesovSpace.equivBesselPotentialSpace F φ s).toContinuousLinearMap := by rfl

/-- Applying `highFreqTailBesovToSubCLM` to `u : B^s_{2,2}(E; F)`. -/
@[simp, grind =]
theorem highFreqTailBesovToSubCLM_apply (φ : ContDiffBump (0 : E)) (j : ℕ) {σ s : ℝ}
    (hσs : σ ≤ s) (u : TauCeti.BesovSpace F φ s 2 2) :
    highFreqTailBesovToSubCLM F φ j hσs u =
      (TauCeti.BesovSpace.equivBesselPotentialSpace F φ σ).symm
        (highFreqTailToSubCLM F φ j hσs
          (TauCeti.BesovSpace.equivBesselPotentialSpace F φ s u)) := by rfl

/-- Underlying tempered distribution of `highFreqTailBesovToSubCLM F φ j hσs u`. -/
theorem toDistr_highFreqTailBesovToSubCLM (φ : ContDiffBump (0 : E)) (j : ℕ) {σ s : ℝ}
    (hσs : σ ≤ s) (u : TauCeti.BesovSpace F φ s 2 2) :
    (highFreqTailBesovToSubCLM F φ j hσs u).toDistr = highFreqTail F φ j u.toDistr := by
  rw [highFreqTailBesovToSubCLM_apply, TauCeti.BesovSpace.toDistr_equivBesselPotentialSpace_symm,
    toDistr_highFreqTailToSubCLM, TauCeti.BesovSpace.toDistr_equivBesselPotentialSpace]

/-- **Besov `B^σ_{2,2}` high-frequency tail estimate** via `sobolevGradNorm` of the
Hilbert–Plancherel lift `equivBesselPotentialSpace F φ s u`. -/
theorem norm_highFreqTailBesovToSubCLM_le {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (φ : ContDiffBump (0 : E)) {σ s : ℝ} (hσs : σ ≤ s) (j : ℕ)
    (u : TauCeti.BesovSpace F φ s 2 2) :
    ‖highFreqTailBesovToSubCLM F φ j hσs u‖ ≤
      ‖((TauCeti.BesovSpace.equivBesselPotentialSpace F φ σ).symm :
          H^{σ}(E, F) →L[ℂ] TauCeti.BesovSpace F φ σ 2 2)‖ *
        (Real.sqrt (1 + φ.rIn ^ (-2 : ℝ)) * φ.rIn ^ (-(s - σ)) / (2 * Real.pi)) *
        sobolevGradNorm b s (TauCeti.BesovSpace.equivBesselPotentialSpace F φ s u) *
        (2 : ℝ) ^ (-((j : ℝ) * (s - σ))) := by
  let Eσ := (TauCeti.BesovSpace.equivBesselPotentialSpace F φ σ).symm.toContinuousLinearMap
  calc ‖highFreqTailBesovToSubCLM F φ j hσs u‖
      = ‖Eσ (highFreqTailToSubCLM F φ j hσs
          (TauCeti.BesovSpace.equivBesselPotentialSpace F φ s u))‖ := rfl
    _ ≤ ‖Eσ‖ * ‖highFreqTailToSubCLM F φ j hσs
          (TauCeti.BesovSpace.equivBesselPotentialSpace F φ s u)‖ :=
        Eσ.le_opNorm _
    _ ≤ ‖Eσ‖ * ((Real.sqrt (1 + φ.rIn ^ (-2 : ℝ)) * φ.rIn ^ (-(s - σ)) / (2 * Real.pi)) *
          sobolevGradNorm b s (TauCeti.BesovSpace.equivBesselPotentialSpace F φ s u) *
          (2 : ℝ) ^ (-((j : ℝ) * (s - σ)))) :=
        mul_le_mul_of_nonneg_left (norm_highFreqTail_le b φ hσs j _) (norm_nonneg _)
    _ = _ := by ring

/-- **Pure Besov `B^σ_{2,2}` high-frequency tail estimate**: bounds
`‖(Id - S_j) u‖_{B^σ_{2,2}}` directly in terms of `‖∂_{b i} u‖_{B^{s-1}_{2,2}}` with a
constant independent of `j` and `u`. -/
theorem norm_highFreqTailBesovToSubCLM_le_lineDeriv {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (φ : ContDiffBump (0 : E)) {σ s : ℝ} (hσs : σ ≤ s) (j : ℕ)
    (u : TauCeti.BesovSpace F φ s 2 2) :
    ‖highFreqTailBesovToSubCLM F φ j hσs u‖ ≤
      ‖((TauCeti.BesovSpace.equivBesselPotentialSpace F φ σ).symm :
          H^{σ}(E, F) →L[ℂ] TauCeti.BesovSpace F φ σ 2 2)‖ *
        ‖(TauCeti.BesovSpace.equivBesselPotentialSpace F φ (s - 1) :
          TauCeti.BesovSpace F φ (s - 1) 2 2 →L[ℂ] H^{s - 1}(E, F))‖ *
        (Real.sqrt (1 + φ.rIn ^ (-2 : ℝ)) * φ.rIn ^ (-(s - σ)) / (2 * Real.pi)) *
        Real.sqrt (∑ i : ι, ‖TauCeti.BesovSpace.lineDerivOpCLM F φ s 2 2 (b i) u‖ ^ 2) *
        (2 : ℝ) ^ (-((j : ℝ) * (s - σ))) := by
  let f := TauCeti.BesovSpace.equivBesselPotentialSpace F φ s u
  let Es1 := (TauCeti.BesovSpace.equivBesselPotentialSpace F φ (s - 1)).toContinuousLinearMap
  let G := ∑ i : ι, ‖TauCeti.BesovSpace.lineDerivOpCLM F φ s 2 2 (b i) u‖ ^ 2
  have hcomp (i : ι) : (f.memSobolev_toDistr.lineDerivOp (m := b i)).toBesselPotentialSpace =
      Es1 (TauCeti.BesovSpace.lineDerivOpCLM F φ s 2 2 (b i) u) :=
    BesselPotentialSpace.ext (by simp [f, Es1])
  have hsq : sobolevGradNormSq b s f ≤ ‖Es1‖ ^ 2 * G :=
    calc sobolevGradNormSq b s f
        = ∑ i : ι, ‖Es1 (TauCeti.BesovSpace.lineDerivOpCLM F φ s 2 2 (b i) u)‖ ^ 2 := by
          simp only [sobolevGradNormSq_apply, hcomp]
      _ ≤ ∑ i : ι, (‖Es1‖ * ‖TauCeti.BesovSpace.lineDerivOpCLM F φ s 2 2 (b i) u‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (Es1.le_opNorm _) 2
      _ = ‖Es1‖ ^ 2 * G := by simp_rw [G, mul_pow, ← Finset.mul_sum]
  have hgrad : sobolevGradNorm b s f ≤ ‖Es1‖ * Real.sqrt G :=
    (Real.sqrt_le_sqrt hsq).trans_eq <| by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hpre0 : 0 ≤
      ‖((TauCeti.BesovSpace.equivBesselPotentialSpace F φ σ).symm :
          H^{σ}(E, F) →L[ℂ] TauCeti.BesovSpace F φ σ 2 2)‖ *
        (Real.sqrt (1 + φ.rIn ^ (-2 : ℝ)) * φ.rIn ^ (-(s - σ)) / (2 * Real.pi)) :=
    mul_nonneg (norm_nonneg _)
      (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg φ.rIn_pos.le _))
        (by positivity))
  exact (norm_highFreqTailBesovToSubCLM_le b φ hσs j u).trans
    ((by gcongr : _ ≤ _ * (‖Es1‖ * Real.sqrt G) * _).trans_eq (by ring))

end BesovCorollaries

/-! ### 5. Sharpness and Non-Vacuity Witnesses -/

section Witnesses

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

private lemma schwartz_fourierMultiplierCLM_eq_self {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (u : 𝓢(E, F)) (hgu : ∀ ξ, 𝓕 u ξ ≠ 0 → g ξ = 1) :
    SchwartzMap.fourierMultiplierCLM F g u = u := by
  rw [SchwartzMap.fourierMultiplierCLM_apply]
  suffices h : SchwartzMap.smulLeftCLM F g (𝓕 u) = 𝓕 u by
    rw [h, FourierTransform.fourierInv_fourier_eq]
  ext ξ
  rw [SchwartzMap.smulLeftCLM_apply_apply hg]
  by_cases hξ : 𝓕 u ξ = 0
  · simp [hξ]
  · rw [hgu ξ hξ, one_smul]

/-- If the Fourier transform of a Schwartz function `u` is supported in `closedBall 0 (2^j φ.rIn)`,
then `S_j u = u` and `(Id - S_j) u = 0`. -/
theorem lowFreqCutoff_toTemperedDistributionCLM_eq_self (φ : ContDiffBump (0 : E)) (j : ℕ)
    {u : 𝓢(E, F)} (hu : ∀ ξ, 𝓕 u ξ ≠ 0 → ‖ξ‖ ≤ 2 ^ j * φ.rIn) :
    lowFreqCutoff F φ j (u : 𝓢'(E, F)) = u ∧ highFreqTail F φ j (u : 𝓢'(E, F)) = 0 := by
  have hmul : SchwartzMap.fourierMultiplierCLM F
      (fun ξ ↦ (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)) u = u :=
    schwartz_fourierMultiplierCLM_eq_self (hasTemperateGrowth_lowSymbol φ j) u fun ξ hξ ↦ by
      rw [φ.one_of_mem_closedBall ((mem_closedBall_two_pow_inv_smul_iff j φ.rIn ξ).2 (hu ξ hξ)),
        Complex.ofReal_one]
  have hlow : lowFreqCutoff F φ j (u : 𝓢'(E, F)) = u := by
    rw [lowFreqCutoff_apply, TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
      (hasTemperateGrowth_lowSymbol φ j) u, hmul]
  exact ⟨hlow, by rw [highFreqTail_eq_sub, hlow, sub_self]⟩

private def bumpFreqSchwartz {c : E} (χ : ContDiffBump c) (y₀ : F) : 𝓢(E, F) :=
  have hsupp : HasCompactSupport (fun ξ : E ↦ (χ ξ : ℂ) • y₀) := by
    change HasCompactSupport ((fun r : ℝ ↦ (r : ℂ) • y₀) ∘ χ)
    exact χ.hasCompactSupport.comp_left (by simp)
  have hsmooth : ContDiff ℝ ∞ (fun ξ : E ↦ (χ ξ : ℂ) • y₀) :=
    ((ContinuousLinearMap.toSpanSingleton ℂ y₀).contDiff.restrict_scalars ℝ).comp
      (Complex.ofRealCLM.contDiff.comp χ.contDiff)
  𝓕⁻ (hsupp.toSchwartzMap hsmooth)

private lemma fourier_bumpFreqSchwartz_apply {c : E} (χ : ContDiffBump c) (y₀ : F) (ξ : E) :
    𝓕 (bumpFreqSchwartz χ y₀) ξ = (χ ξ : ℂ) • y₀ := by
  dsimp [bumpFreqSchwartz]
  rw [FourierTransform.fourier_fourierInv_eq]
  exact HasCompactSupport.toSchwartzMap_toFun _ _ ξ

private lemma mem_ball_of_fourier_bumpFreqSchwartz_ne_zero {c : E} (χ : ContDiffBump c)
    (y₀ : F) {ξ : E} (hξ : 𝓕 (bumpFreqSchwartz χ y₀) ξ ≠ 0) :
    ξ ∈ Metric.ball c χ.rOut := by
  rw [fourier_bumpFreqSchwartz_apply] at hξ
  by_contra hnot
  exact hξ (by simp [χ.zero_of_le_dist (by simpa [Metric.mem_ball] using hnot)])

private lemma toDistr_bumpFreqSchwartz_ne_zero {c : E} (χ : ContDiffBump c) {y₀ : F}
    (hy₀ : y₀ ≠ 0) :
    (bumpFreqSchwartz (F := F) χ y₀ : 𝓢'(E, F)) ≠ 0 := by
  intro h0
  let u := bumpFreqSchwartz (F := F) χ y₀
  let v : 𝓢(E, F) := 𝓕 u
  have hF : (v : 𝓢'(E, F)) = 0 := by
    dsimp [v]; rw [← TemperedDistribution.fourier_toTemperedDistributionCLM_eq u, h0]; ext ψ; simp
  have hlp : v.toLp 2 (volume : Measure E) = 0 :=
    LinearMap.ker_eq_bot.1 MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      simp [MeasureTheory.Lp.toTemperedDistribution_toLp_eq, hF]
  have hae : (⇑v : E → F) =ᵐ[volume] 0 :=
    (v.coeFn_toLp 2 volume).symm.trans (by rw [hlp]; exact MeasureTheory.Lp.coeFn_zero F 2 volume)
  have hc := congrFun ((v.continuous.ae_eq_iff_eq volume continuous_zero).1 hae) c
  change v c = 0 at hc; dsimp [v] at hc
  rw [fourier_bumpFreqSchwartz_apply, χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le),
    Complex.ofReal_one, one_smul] at hc
  exact hy₀ hc

private lemma norm_toBesselPotentialSpaceCLM_bumpFreq_pos {c : E} (χ : ContDiffBump c) {y₀ : F}
    (hy₀ : y₀ ≠ 0) (σ : ℝ) :
    0 < ‖SchwartzMap.toBesselPotentialSpaceCLM σ 2 (bumpFreqSchwartz (F := F) χ y₀)‖ := by
  refine norm_pos_iff.2 fun h0 ↦ toDistr_bumpFreqSchwartz_ne_zero χ hy₀ ?_
  simpa using congrArg BesselPotentialSpace.toDistr h0

/-- **Low-frequency exact vanishing witness**: for any `E`, nontrivial `F`, bump `φ`, and `j : ℕ`,
there is a nonzero Schwartz function `u` annihilated by `highFreqTail F φ j` and fixed by
`lowFreqCutoff F φ j`. -/
theorem exists_schwartz_ne_zero_highFreqTail_eq_zero [Nontrivial F] (φ : ContDiffBump (0 : E))
    (j : ℕ) :
    ∃ u : 𝓢(E, F), (u : 𝓢'(E, F)) ≠ 0 ∧
      lowFreqCutoff F φ j (u : 𝓢'(E, F)) = u ∧ highFreqTail F φ j (u : 𝓢'(E, F)) = 0 := by
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : F)
  let r : ℝ := 2 ^ j * φ.rIn
  have hr : 0 < r := mul_pos (pow_pos two_pos j) φ.rIn_pos
  let χ : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let u := bumpFreqSchwartz (F := F) χ y₀
  have hsupp : ∀ ξ : E, 𝓕 u ξ ≠ 0 → ‖ξ‖ ≤ r := fun ξ hξ ↦
    (mem_ball_zero_iff.1 (mem_ball_of_fourier_bumpFreqSchwartz_ne_zero χ y₀ hξ)).le
  obtain ⟨hlow, hhigh⟩ := lowFreqCutoff_toTemperedDistributionCLM_eq_self φ j hsupp
  exact ⟨u, toDistr_bumpFreqSchwartz_ne_zero χ hy₀, hlow, hhigh⟩

/-- **Low-frequency obstruction / sharpness of subtracting `S_j`**: for any `ε > 0`, there exists
`f ∈ H^{s}(E, F)` with `‖f‖_{H^σ} = 1`, `highFreqTailCLM F φ j s f = 0`, and
`sobolevGradNorm b s f < ε`. -/
theorem exists_norm_inclusion_eq_one_highFreqTail_eq_zero_sobolevGradNorm_lt [Nontrivial F]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (φ : ContDiffBump (0 : E))
    {σ s : ℝ} (hσs : σ ≤ s) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : H^{s}(E, F),
      ‖BesselPotentialSpace.inclusion hσs f‖ = 1 ∧
      highFreqTailCLM F φ j s f = 0 ∧ sobolevGradNorm b s f < ε := by
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : F)
  let M : ℝ := (2 : ℝ) ^ (max 0 (s - 1 - σ) / 2)
  have hM : 0 < M := by positivity
  let r : ℝ := min (2 ^ j * φ.rIn) (min 1 (ε / (4 * Real.pi * M)))
  have hr : 0 < r := lt_min (mul_pos (pow_pos two_pos j) φ.rIn_pos)
    (lt_min one_pos (div_pos hε (by positivity)))
  have hr_le_bump : r ≤ 2 ^ j * φ.rIn := min_le_left _ _
  have hr_le_one : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_lt_eps : 2 * Real.pi * r * M < ε := by
    have hr' : r ≤ ε / (4 * Real.pi * M) := (min_le_right _ _).trans (min_le_right _ _)
    calc 2 * Real.pi * r * M ≤ 2 * Real.pi * (ε / (4 * Real.pi * M)) * M := by gcongr
      _ = ε / 2 := by field_simp [Real.pi_pos.ne', hM.ne']; ring
      _ < ε := half_lt_self hε
  let χ : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let u := bumpFreqSchwartz (F := F) χ y₀
  have hsupp : ∀ ξ : E, 𝓕 u ξ ≠ 0 → ‖ξ‖ ≤ r := fun ξ hξ ↦
    (mem_ball_zero_iff.1 (mem_ball_of_fourier_bumpFreqSchwartz_ne_zero χ y₀ hξ)).le
  let f₀ : H^{s}(E, F) := SchwartzMap.toBesselPotentialSpaceCLM s 2 u
  have htail₀ : highFreqTailCLM F φ j s f₀ = 0 := by
    refine BesselPotentialSpace.ext ?_
    rw [toDistr_highFreqTailCLM_eq, BesselPotentialSpace.toDistr_zero,
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
    exact (lowFreqCutoff_toTemperedDistributionCLM_eq_self φ j
      fun ξ hξ ↦ (hsupp ξ hξ).trans hr_le_bump).2
  let nf₀ : ℝ := ‖BesselPotentialSpace.inclusion hσs f₀‖
  have hnf₀_pos : 0 < nf₀ := by
    dsimp [nf₀, f₀]; rw [BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]
    exact norm_toBesselPotentialSpaceCLM_bumpFreq_pos χ hy₀ σ
  have hgrad₀ : sobolevGradNorm b s f₀ ≤ (2 * Real.pi * r * M) * nf₀ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [sobolevGradNorm_sq, sobolevGradNormSq_toBesselPotentialSpaceCLM]
    have hnf₀_sq : nf₀ ^ 2 = ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ σ * ‖𝓕 u ξ‖ ^ 2 := by
      dsimp [nf₀, f₀]
      rw [BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
        norm_toBesselPotentialSpaceCLM_sq]
    conv_rhs => rw [mul_pow, hnf₀_sq, ← integral_const_mul]
    rw [← integral_const_mul]
    have hpt : ∀ ξ : E,
        (2 * Real.pi) ^ 2 * (‖ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (s - 1) * ‖𝓕 u ξ‖ ^ 2) ≤
          (2 * Real.pi * r * M) ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ σ * ‖𝓕 u ξ‖ ^ 2) := fun ξ ↦ by
      by_cases hξ : 𝓕 u ξ = 0
      · simp [hξ]
      · have hξr : ‖ξ‖ ≤ r := hsupp ξ hξ
        have hξ1 : 1 + ‖ξ‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg ξ]
        have hM2 : (2 : ℝ) ^ (max 0 (s - 1 - σ)) = M ^ 2 := by
          dsimp [M]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (max 0 (s - 1 - σ) / 2)) 2,
            ← Real.rpow_mul zero_le_two]
          congr 1; ring
        have hMsq : (1 + ‖ξ‖ ^ 2) ^ (s - 1 - σ) ≤ M ^ 2 :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ‖]) (le_max_right _ _)).trans
            ((Real.rpow_le_rpow (by positivity) hξ1 (le_max_left _ _)).trans_eq hM2)
        have hw : (1 + ‖ξ‖ ^ 2) ^ (s - 1) ≤ M ^ 2 * (1 + ‖ξ‖ ^ 2) ^ σ := by
          have := Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2) (s - 1 - σ) σ
          rw [sub_add_cancel] at this; rw [this]; gcongr
        have hξsq : ‖ξ‖ ^ 2 ≤ r ^ 2 :=
          sq_le_sq.2 (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hr]; exact hξr)
        calc (2 * Real.pi) ^ 2 * (‖ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (s - 1) * ‖𝓕 u ξ‖ ^ 2)
            ≤ (2 * Real.pi) ^ 2 * (r ^ 2 * (M ^ 2 * (1 + ‖ξ‖ ^ 2) ^ σ) * ‖𝓕 u ξ‖ ^ 2) := by gcongr
          _ = (2 * Real.pi * r * M) ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ σ * ‖𝓕 u ξ‖ ^ 2) := by ring
    refine (integral_mono ((integrable_grad_integrand s u).const_mul _)
      ((integrable_norm_sq_rpow_fourier σ u).const_mul _) hpt).trans_eq ?_
    simp only [mul_assoc]
  refine ⟨((nf₀⁻¹ : ℝ) : ℂ) • f₀, ?_, by rw [map_smul, htail₀, smul_zero], ?_⟩
  · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hnf₀_pos.le),
      inv_mul_cancel₀ hnf₀_pos.ne']
  · rw [sobolevGradNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hnf₀_pos.le)]
    calc nf₀⁻¹ * sobolevGradNorm b s f₀
        ≤ nf₀⁻¹ * ((2 * Real.pi * r * M) * nf₀) := by gcongr
      _ = 2 * Real.pi * r * M := by field_simp [hnf₀_pos.ne']
      _ < ε := hr_lt_eps

/-- **Necessity of the low-frequency subtraction `Id - S_j`**: there is no constant `C` such that
`‖f‖_{H^σ} ≤ C * sobolevGradNorm b s f` holds for all `f ∈ H^{s}(E, F)`. -/
theorem not_exists_norm_inclusion_le_sobolevGradNorm [Nontrivial F] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (φ : ContDiffBump (0 : E)) {σ s : ℝ} (hσs : σ ≤ s) :
    ¬ ∃ C : ℝ, ∀ f : H^{s}(E, F),
      ‖BesselPotentialSpace.inclusion hσs f‖ ≤ C * sobolevGradNorm b s f := by
  rintro ⟨C, hC⟩
  let Cpos : ℝ := max C 0 + 1; have hCpos : 0 < Cpos := by positivity
  obtain ⟨f, hnorm, -, hgrad⟩ :=
    exists_norm_inclusion_eq_one_highFreqTail_eq_zero_sobolevGradNorm_lt (F := F) b φ hσs 0
      (inv_pos.2 hCpos)
  have hle := hC f; rw [hnorm] at hle
  have h1 : 1 ≤ Cpos * sobolevGradNorm b s f := hle.trans
    (mul_le_mul_of_nonneg_right (by linarith [le_max_left C 0]) (sobolevGradNorm_nonneg b s f))
  have h2 : Cpos * sobolevGradNorm b s f < 1 :=
    (mul_lt_mul_of_pos_left hgrad hCpos).trans_eq (mul_inv_cancel₀ hCpos.ne')
  linarith

/-- **Nontrivial high-frequency witness**: whenever `E` and `F` are nontrivial, for every
`φ : ContDiffBump (0 : E)`, `σ ≤ s`, and `j : ℕ`, there exists a purely high-frequency element
`f ∈ H^{s}(E, F)` satisfying `highFreqTailCLM F φ j s f = f`,
`0 < ‖highFreqTailToSubCLM F φ j hσs f‖`, and `0 < sobolevGradNorm b s f`. -/
theorem exists_highFreqTail_pos_witness [Nontrivial E] [Nontrivial F] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (φ : ContDiffBump (0 : E)) {σ s : ℝ} (hσs : σ ≤ s) (j : ℕ) :
    ∃ f : H^{s}(E, F), highFreqTailCLM F φ j s f = f ∧
      0 < ‖highFreqTailToSubCLM F φ j hσs f‖ ∧ 0 < sobolevGradNorm b s f := by
  obtain ⟨e, he⟩ := exists_ne (0 : E); obtain ⟨y₀, hy₀⟩ := exists_ne (0 : F)
  have he_norm : 0 < ‖e‖ := norm_pos_iff.2 he; have hrout : 0 < φ.rOut := φ.rOut_pos
  let ξ₀ : E := ((2 ^ j * φ.rOut + 1) / ‖e‖) • e
  have hξ₀ : ‖ξ₀‖ = 2 ^ j * φ.rOut + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ he_norm.ne']
  let χ : ContDiffBump ξ₀ := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let u := bumpFreqSchwartz (F := F) χ y₀
  have hsupp : ∀ ξ : E, 𝓕 u ξ ≠ 0 → 2 ^ j * φ.rOut + 1 / 2 ≤ ‖ξ‖ := fun ξ hξ ↦ by
    have hdist : ‖ξ - ξ₀‖ < 1 / 2 := by
      simpa [χ, dist_eq_norm] using mem_ball_of_fourier_bumpFreqSchwartz_ne_zero χ y₀ hξ
    have htri : ‖ξ₀‖ ≤ ‖ξ‖ + ‖ξ - ξ₀‖ := by simpa [norm_sub_rev] using norm_add_le ξ (ξ₀ - ξ)
    linarith
  let f : H^{s}(E, F) := SchwartzMap.toBesselPotentialSpaceCLM s 2 u
  have hfix_s : highFreqTailCLM F φ j s f = f := by
    refine BesselPotentialSpace.ext ?_
    rw [toDistr_highFreqTailCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
        (hasTemperateGrowth_highSymbol φ j) u,
      schwartz_fourierMultiplierCLM_eq_self (hasTemperateGrowth_highSymbol φ j) u fun ξ hξ ↦ ?_]
    have hlow := hsupp ξ hξ
    rw [φ.zero_of_le_dist ((le_dist_two_pow_inv_smul_iff j φ.rOut ξ).2 (by linarith)),
      Complex.ofReal_zero, sub_zero]
  have htail_pos : 0 < ‖highFreqTailToSubCLM F φ j hσs f‖ := by
    rw [highFreqTailToSubCLM_apply, hfix_s]; dsimp [f]
    rw [BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]
    exact norm_toBesselPotentialSpaceCLM_bumpFreq_pos χ hy₀ σ
  have hgrad_pos : 0 < sobolevGradNorm b s f := by
    have hs1_pos := norm_toBesselPotentialSpaceCLM_bumpFreq_pos χ hy₀ (s - 1)
    have hsq_pos : 0 < sobolevGradNormSq b s f := by
      rw [sobolevGradNormSq_toBesselPotentialSpaceCLM]; refine mul_pos (by positivity) ?_
      have hbase : 0 < ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ (s - 1) * ‖𝓕 u ξ‖ ^ 2 := by
        rw [← norm_toBesselPotentialSpaceCLM_sq (s - 1) u]; exact sq_pos_of_pos hs1_pos
      have hle : (1 / 4 : ℝ) * ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ (s - 1) * ‖𝓕 u ξ‖ ^ 2 ≤
          ∫ ξ : E, ‖ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (s - 1) * ‖𝓕 u ξ‖ ^ 2 := by
        rw [← integral_const_mul]
        refine integral_mono ((integrable_norm_sq_rpow_fourier (s - 1) u).const_mul _)
          (integrable_grad_integrand s u) fun ξ ↦ ?_
        by_cases hξ : 𝓕 u ξ = 0
        · simp [hξ]
        · have hξ_ge : (1 / 2 : ℝ) ≤ ‖ξ‖ := by
            have := hsupp ξ hξ
            have hnn : 0 ≤ 2 ^ j * φ.rOut := mul_nonneg (pow_nonneg zero_le_two _) hrout.le
            linarith
          have hξsq : (1 / 4 : ℝ) ≤ ‖ξ‖ ^ 2 := by nlinarith
          calc (1 / 4 : ℝ) * ((1 + ‖ξ‖ ^ 2) ^ (s - 1) * ‖𝓕 u ξ‖ ^ 2)
              ≤ ‖ξ‖ ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ (s - 1) * ‖𝓕 u ξ‖ ^ 2) := by gcongr
            _ = ‖ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (s - 1) * ‖𝓕 u ξ‖ ^ 2 := by ring
      exact lt_of_lt_of_le (mul_pos (by norm_num) hbase) hle
    exact Real.sqrt_pos.2 hsq_pos
  exact ⟨f, hfix_s, htail_pos, hgrad_pos⟩

end Witnesses

end LittlewoodPaley
