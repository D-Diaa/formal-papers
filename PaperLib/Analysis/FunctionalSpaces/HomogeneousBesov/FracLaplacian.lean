/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.LpEmbedding

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.LaplacianResolvent
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Homogeneous Fractional Laplacian on Realized Besov Spaces

Let `E` be a finite-dimensional real inner product space equipped with Lebesgue measure `volume` and
let `F` be a complex Banach space (with `[CompleteSpace F]` where `Lᵖ` representation is used).
Building on `PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.LpEmbedding`, this module
develops the **homogeneous fractional Laplacian** `(-Δ)^{α/2}` (`homFracLaplacian`) via dyadic
annular Schwartz multipliers `(2π ‖ξ‖)^α` on `\dot{B}^{s+α}_{p, q}` whenever `s < n / p` or
`(s = n / p ∧ q = 1)`:

1. **Dyadic pieces and convergence (`homFracLaplacianPiece`, `homFracLaplacian`):**
   the symmetric partial sums `∑_{j=-N}^N homFracLaplacianPiece F φ α j u` converge pointwise on
   `𝓢(E, ℂ)` to `homFracLaplacian F φ α u ∈ \mathcal{S}'_h(E, F)`
   (`isHomRealized_homFracLaplacian`), defining a complex linear operator on `\dot{B}^{s+α}_{p, q}`.
2. **Block intertwining and Besov isomorphism:**
   `\dot{Δ}_k ((-Δ)^{α/2} u) = homFracLaplacianPiece F φ α k u`
   (`homLittlewoodPaleyBlock_homFracLaplacian`), yielding
   `homFracLaplacian F φ α u ∈ \dot{B}^s_{p, q}` (`memHomBesov_homFracLaplacian`) and the
   two-sided seminorm equivalence `‖(-Δ)^{α/2} u‖_{\dot{B}^s_{p, q}} ≍ ‖u‖_{\dot{B}^{s+α}_{p, q}}`
   (`exists_homBesovSeminorm_homFracLaplacian_equiv`).
3. **Exact inverse law and Laplacian consistency:**
   `(-Δ)^{-α/2} ((-Δ)^{α/2} u) = u` when both `s` and `s + α` satisfy the subcritical/critical-`ℓ¹`
   condition (`homFracLaplacian_neg_comp`), and `(-Δ)^1 u = -∑_i ∂_{b_i}² u` at `α = 2`
   (`homFracLaplacian_two_eq_neg_sum_lineDerivOp`).
4. **Non-vacuity witnesses** on nontrivial `E` and `F` (`exists_lp_and_homBesov_pos`,
   `exists_homFracLaplacian_pos`).

## Main declarations

* `TemperedDistribution.homFracLaplacianPiece`, `TemperedDistribution.homFracLaplacian`,
  `TemperedDistribution.tendsto_homFracLaplacian_partialSum`,
  `TemperedDistribution.homFracLaplacian_add`, `TemperedDistribution.homFracLaplacian_smul`,
  `TemperedDistribution.homLittlewoodPaleyBlock_homFracLaplacian`,
  `TemperedDistribution.isHomRealized_homFracLaplacian`,
  `TemperedDistribution.memHomBesov_homFracLaplacian`,
  `TemperedDistribution.exists_homBesovSeminorm_homFracLaplacian_equiv`,
  `TemperedDistribution.homFracLaplacian_neg_comp`,
  `TemperedDistribution.homFracLaplacian_two_eq_neg_sum_lineDerivOp`.
* `TemperedDistribution.exists_lp_and_homBesov_pos`,
  `TemperedDistribution.exists_homFracLaplacian_pos`.
-/

public section

noncomputable section

open Metric Set MeasureTheory Filter Topology FourierTransform Module Distribution
open scoped ENNReal NNReal SchwartzMap LineDeriv Laplacian

namespace TemperedDistribution

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Homogeneous fractional Laplacian `(-Δ)^{α/2}` on realized Besov spaces -/

section FracLaplacian

variable [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem lp_eq_of_toTemperedDistribution_eq [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : Lp F p (volume : Measure E)} (h : (f : 𝓢'(E, F)) = (g : 𝓢'(E, F))) : f = g :=
  LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
    simpa only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply] using h

private def fracLapIn (φ : ContDiffBump (0 : E)) : ContDiffBump (0 : E) :=
  ⟨φ.rIn / 4, φ.rIn / 2, by linarith [φ.rIn_pos], by linarith [φ.rIn_pos]⟩

private def fracLapOut (φ : ContDiffBump (0 : E)) : ContDiffBump (0 : E) :=
  ⟨φ.rOut, 2 * φ.rOut, φ.rOut_pos, by linarith [φ.rOut_pos]⟩

private def fracLapBump (φ : ContDiffBump (0 : E)) (ξ : E) : ℝ :=
  fracLapOut φ ξ - fracLapIn φ ξ

omit [MeasurableSpace E] [BorelSpace E] in
private lemma fracLapBump_eq_zero_of_norm_le (φ : ContDiffBump (0 : E)) {ξ : E}
    (hξ : ‖ξ‖ ≤ φ.rIn / 4) : fracLapBump φ ξ = 0 := by
  have h1 : fracLapOut φ ξ = 1 := (fracLapOut φ).one_of_mem_closedBall
    (mem_closedBall_zero_iff.2 (by change ‖ξ‖ ≤ φ.rOut; linarith [φ.rIn_pos, φ.rIn_lt_rOut]))
  have h2 : fracLapIn φ ξ = 1 := (fracLapIn φ).one_of_mem_closedBall (mem_closedBall_zero_iff.2 hξ)
  simp [fracLapBump, h1, h2]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma fracLapBump_eq_one_of_littlewoodPaley_zero_ne {φ : ContDiffBump (0 : E)} {ξ : E}
    (hξ : φ.littlewoodPaley 0 ξ ≠ 0) : fracLapBump φ ξ = 1 := by
  have hlo : φ.rIn / 2 ≤ ‖ξ‖ := by
    by_contra hlt; push Not at hlt
    exact hξ (φ.littlewoodPaley_eq_zero_of_norm_le (by simpa [div_eq_inv_mul] using hlt.le))
  have hhi : ‖ξ‖ ≤ φ.rOut := by
    by_contra hlt; push Not at hlt
    exact hξ (φ.littlewoodPaley_eq_zero_of_le_norm (by simpa using hlt.le))
  have h1 : fracLapOut φ ξ = 1 :=
    (fracLapOut φ).one_of_mem_closedBall (mem_closedBall_zero_iff.2 hhi)
  have h2 : fracLapIn φ ξ = 0 := (fracLapIn φ).zero_of_le_dist
    (by simpa [fracLapIn, dist_zero_right] using hlo)
  simp [fracLapBump, h1, h2]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma hasCompactSupport_fracLapSymbolFun (φ : ContDiffBump (0 : E)) (α : ℝ) :
    HasCompactSupport (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ α * fracLapBump φ ξ : ℝ) : ℂ)) :=
  (((fracLapOut φ).hasCompactSupport.sub (fracLapIn φ).hasCompactSupport).mul_left).comp_left
    Complex.ofReal_zero

omit [MeasurableSpace E] [BorelSpace E] in
private lemma contDiff_fracLapSymbolFun (φ : ContDiffBump (0 : E)) (α : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ α * fracLapBump φ ξ : ℝ) : ℂ)) := by
  refine Complex.ofRealCLM.contDiff.comp (contDiff_iff_contDiffAt.2 fun ξ ↦ ?_)
  by_cases hξ : ‖ξ‖ < φ.rIn / 4
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hξ)] with y hy
    change (2 * Real.pi * ‖y‖) ^ α * fracLapBump φ y = 0
    rw [fracLapBump_eq_zero_of_norm_le φ (mem_ball_zero_iff.1 hy).le, mul_zero]
  · have hne : ξ ≠ 0 := by
      intro h0; subst h0; simp only [norm_zero, not_lt] at hξ; linarith [φ.rIn_pos]
    have h2π : 0 < 2 * Real.pi * ‖ξ‖ := mul_pos (by positivity) (norm_pos_iff.2 hne)
    exact (((contDiffAt_const.mul (contDiffAt_norm ℝ hne)).rpow_const_of_ne h2π.ne').mul
      (((fracLapOut φ).contDiff.sub (fracLapIn φ).contDiff).contDiffAt))

private def fracLapPieceSymbol (φ : ContDiffBump (0 : E)) (α : ℝ) (j : ℤ) : 𝓢(E, ℂ) :=
  let c : ℂ := (((2 : ℝ) ^ (α * j) : ℝ) : ℂ)
  (((hasCompactSupport_fracLapSymbolFun φ α).comp_smul
    (inv_ne_zero (zpow_ne_zero j (two_ne_zero (α := ℝ))))).smul_left
    (f := fun _ ↦ c)).toSchwartzMap
    ((contDiff_const (c := c)).smul ((contDiff_fracLapSymbolFun φ α).comp (contDiff_const_smul _)))

private def fracLapSymbol (φ : ContDiffBump (0 : E)) (α : ℝ) : 𝓢(E, ℂ) :=
  fracLapPieceSymbol φ α 0

omit [MeasurableSpace E] [BorelSpace E] in
private lemma fracLapPieceSymbol_apply (φ : ContDiffBump (0 : E)) (α : ℝ) (j : ℤ) (ξ : E) :
    fracLapPieceSymbol φ α j ξ =
      ((((2 : ℝ) ^ (α * j) : ℝ) : ℂ) *
        (((2 * Real.pi * ‖((2 : ℝ) ^ j)⁻¹ • ξ‖) ^ α *
          fracLapBump φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℝ) : ℂ)) := rfl

omit [MeasurableSpace E] [BorelSpace E] in
private lemma fracLapPieceSymbol_eq_of_littlewoodPaley_ne (φ : ContDiffBump (0 : E)) (α : ℝ)
    (j : ℤ) {ξ : E} (hξ : φ.littlewoodPaley j ξ ≠ 0) :
    fracLapPieceSymbol φ α j ξ = (((2 * Real.pi * ‖ξ‖) ^ α : ℝ) : ℂ) := by
  have h0 : φ.littlewoodPaley 0 (((2 : ℝ) ^ j)⁻¹ • ξ) ≠ 0 := by
    rwa [← φ.littlewoodPaley_apply_eq_zero_apply j ξ]
  rw [fracLapPieceSymbol_apply, fracLapBump_eq_one_of_littlewoodPaley_zero_ne h0, mul_one,
    ← Complex.ofReal_mul]
  congr 1
  have hr : 0 < (2 : ℝ) ^ j := by positivity
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
    show (2 : ℝ) ^ (α * j) = ((2 : ℝ) ^ (j : ℝ)) ^ α by
      rw [← Real.rpow_mul zero_le_two, mul_comm],
    ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  rw [Real.rpow_intCast, mul_left_comm ((2 : ℝ) ^ j), ← mul_assoc ((2 : ℝ) ^ j),
    mul_inv_cancel₀ hr.ne', one_mul]

private lemma integral_norm_fourierInv_fracLapPieceSymbol (φ : ContDiffBump (0 : E)) (α : ℝ)
    (j : ℤ) :
    ∫ x : E, ‖𝓕⁻ (fracLapPieceSymbol φ α j : E → ℂ) x‖ =
      (2 : ℝ) ^ (α * j) * ∫ x : E, ‖𝓕⁻ (fracLapSymbol φ α : E → ℂ) x‖ := by
  have hr : ((2 : ℝ) ^ j)⁻¹ ≠ 0 := inv_ne_zero (zpow_ne_zero j (two_ne_zero (α := ℝ)))
  have hcoe : (fracLapPieceSymbol φ α j : E → ℂ) =
      fun ξ ↦ (((2 : ℝ) ^ (α * j) : ℝ) : ℂ) • fracLapSymbol φ α (((2 : ℝ) ^ j)⁻¹ • ξ) := by
    ext ξ; simp [fracLapPieceSymbol_apply, fracLapSymbol]
  rw [hcoe]
  have hf_inv : 𝓕⁻ (fun ξ : E ↦ (((2 : ℝ) ^ (α * j) : ℝ) : ℂ) •
      fracLapSymbol φ α (((2 : ℝ) ^ j)⁻¹ • ξ)) =
      fun x : E ↦ (((2 : ℝ) ^ (α * j) : ℝ) : ℂ) •
        𝓕⁻ (fun ξ : E ↦ fracLapSymbol φ α (((2 : ℝ) ^ j)⁻¹ • ξ)) x := by
    ext x; simp only [Real.fourierInv_eq]; simp_rw [smul_comm (𝐞 _) _]; exact integral_smul _ _
  rw [hf_inv]
  simp_rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
  rw [integral_const_mul,
    TauCeti.integral_norm_fourierInv_comp_smul (fracLapSymbol φ α : E → ℂ) hr]

variable (F) in
/-- The `j`-th dyadic piece `T_{(2π‖·‖)^α η_j} \dot{Δ}_j u` of the homogeneous fractional Laplacian
`(-Δ)^{α/2}`. -/
def homFracLaplacianPiece (φ : ContDiffBump (0 : E)) (α : ℝ) (j : ℤ) : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  (fourierMultiplierCLM F (fracLapPieceSymbol φ α j : E → ℂ)).comp
    (homLittlewoodPaleyBlock F φ j)

private lemma homFracLaplacianPiece_def (φ : ContDiffBump (0 : E)) (α : ℝ) (j : ℤ)
    (u : 𝓢'(E, F)) :
    homFracLaplacianPiece F φ α j u =
      fourierMultiplierCLM F (fracLapPieceSymbol φ α j : E → ℂ)
        (homLittlewoodPaleyBlock F φ j u) := rfl

private lemma homFracLaplacianPiece_neg_comp (φ : ContDiffBump (0 : E)) (α : ℝ) (j : ℤ)
    (u : 𝓢'(E, F)) :
    fourierMultiplierCLM F (fracLapPieceSymbol φ (-α) j : E → ℂ)
        (homFracLaplacianPiece F φ α j u) =
      homLittlewoodPaleyBlock F φ j u := by
  rw [homFracLaplacianPiece_def, homLittlewoodPaleyBlock_apply,
    fourierMultiplierCLM_fourierMultiplierCLM_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)
      (fracLapPieceSymbol φ α j).hasTemperateGrowth,
    fourierMultiplierCLM_fourierMultiplierCLM_apply
      ((φ.hasTemperateGrowth_ofReal_littlewoodPaley j).mul
        (fracLapPieceSymbol φ α j).hasTemperateGrowth)
      (fracLapPieceSymbol φ (-α) j).hasTemperateGrowth]
  congr 2; funext ξ; simp only [Pi.mul_apply]
  by_cases hξ : φ.littlewoodPaley j ξ = 0
  · rw [hξ, Complex.ofReal_zero, zero_mul, zero_mul]
  · have hne : ξ ≠ 0 := fun h0 ↦ hξ (by
      subst h0
      exact φ.littlewoodPaley_eq_zero_of_norm_le
        (by simpa using mul_nonneg (zpow_nonneg zero_le_two _) φ.rIn_pos.le))
    have h2π : 0 < 2 * Real.pi * ‖ξ‖ := mul_pos (by positivity) (norm_pos_iff.2 hne)
    rw [fracLapPieceSymbol_eq_of_littlewoodPaley_ne φ α j hξ,
      fracLapPieceSymbol_eq_of_littlewoodPaley_ne φ (-α) j hξ, mul_assoc,
      ← Complex.ofReal_mul, ← Real.rpow_add h2π, add_neg_cancel,
      Real.rpow_zero, Complex.ofReal_one, mul_one]

private lemma homFracLaplacianPiece_add_two_mul_nat (φ : ContDiffBump (0 : E)) (α : ℝ)
    (M : ℕ) (j : ℤ) (u : 𝓢'(E, F)) :
    fourierMultiplierCLM F (fun ξ : E ↦ (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ M)
        (homFracLaplacianPiece F φ (α - 2 * M) j u) =
      homFracLaplacianPiece F φ α j u := by
  have hP : (fun ξ : E ↦ (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ M).HasTemperateGrowth := by
    fun_prop
  rw [homFracLaplacianPiece_def, homFracLaplacianPiece_def, homLittlewoodPaleyBlock_apply,
    fourierMultiplierCLM_fourierMultiplierCLM_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)
      (fracLapPieceSymbol φ (α - 2 * M) j).hasTemperateGrowth,
    fourierMultiplierCLM_fourierMultiplierCLM_apply
      ((φ.hasTemperateGrowth_ofReal_littlewoodPaley j).mul
        (fracLapPieceSymbol φ (α - 2 * M) j).hasTemperateGrowth) hP,
    fourierMultiplierCLM_fourierMultiplierCLM_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)
      (fracLapPieceSymbol φ α j).hasTemperateGrowth]
  congr 2; funext ξ; simp only [Pi.mul_apply]
  by_cases hξ : φ.littlewoodPaley j ξ = 0
  · rw [hξ, Complex.ofReal_zero, zero_mul, zero_mul, zero_mul]
  · have hne : ξ ≠ 0 := fun h0 ↦ hξ (by
      subst h0
      exact φ.littlewoodPaley_eq_zero_of_norm_le
        (by simpa using mul_nonneg (zpow_nonneg zero_le_two _) φ.rIn_pos.le))
    have h2π : 0 < 2 * Real.pi * ‖ξ‖ := mul_pos (by positivity) (norm_pos_iff.2 hne)
    rw [fracLapPieceSymbol_eq_of_littlewoodPaley_ne φ (α - 2 * M) j hξ,
      fracLapPieceSymbol_eq_of_littlewoodPaley_ne φ α j hξ,
      mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Real.rpow_natCast ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2),
      show (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 = (2 * Real.pi * ‖ξ‖) ^ 2 by ring,
      ← Real.rpow_natCast (2 * Real.pi * ‖ξ‖), ← Real.rpow_mul h2π.le, ← Real.rpow_add h2π,
      show α - 2 * (M : ℝ) + ((2 : ℕ) : ℝ) * M = α by norm_num]

private lemma exists_homFracLaplacianPiece_lp_eq_and_norm_le [CompleteSpace F]
    (φ : ContDiffBump (0 : E)) (α : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℤ) (u : 𝓢'(E, F))
      (f : Lp F p (volume : Measure E)), homLittlewoodPaleyBlock F φ j u = f →
      ∃ g : Lp F p (volume : Measure E),
        homFracLaplacianPiece F φ α j u = g ∧ ‖g‖ ≤ C * (2 : ℝ) ^ (α * j) * ‖f‖ := by
  refine ⟨∫ x : E, ‖𝓕⁻ (fracLapSymbol φ α : E → ℂ) x‖,
    integral_nonneg fun _ ↦ norm_nonneg _, fun {p} _ j u f hf ↦ ?_⟩
  obtain ⟨g, hg, hgn⟩ := exists_fourierMultiplierCLM_eq_and_norm_le (fracLapPieceSymbol φ α j) f
  rw [← hf, ← homFracLaplacianPiece_def] at hg
  rw [integral_norm_fourierInv_fracLapPieceSymbol] at hgn
  exact ⟨g, hg, hgn.trans_eq (by ring)⟩

private lemma exists_homFracLaplacianPiece_top_eq_and_norm_le [CompleteSpace F]
    (φ : ContDiffBump (0 : E)) (α : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℤ) (u : 𝓢'(E, F)) (f : Lp F p (volume : Measure E)),
      homLittlewoodPaleyBlock F φ j u = f → ∃ g : Lp F ∞ (volume : Measure E),
        homFracLaplacianPiece F φ α j u = g ∧
          ‖g‖ ≤ C * (2 : ℝ) ^ ((Module.finrank ℝ E / p.toReal + α) * j) * ‖f‖ := by
  obtain ⟨C₁, hC₁, hFL⟩ := exists_homFracLaplacianPiece_lp_eq_and_norm_le (E := E) (F := F) φ α
  obtain ⟨C₂, hC₂, hB⟩ := TauCeti.exists_eq_and_norm_le_of_isVanishingOn_fourier
    (E := E) (F := F) (p := p) (q := ∞) le_top
  set a : ℝ := Module.finrank ℝ E * p.toReal⁻¹
  refine ⟨C₂ * φ.rOut ^ a * C₁,
    mul_nonneg (mul_nonneg hC₂ (Real.rpow_nonneg φ.rOut_pos.le _)) hC₁, fun j u f hf ↦ ?_⟩
  obtain ⟨fp, hfp, hfpn⟩ := hFL j u f hf
  have hvan : IsVanishingOn (𝓕 (homFracLaplacianPiece F φ α j u) : 𝓢'(E, F))
      (closedBall (0 : E) ((2 : ℝ) ^ j * φ.rOut))ᶜ := by
    rw [homFracLaplacianPiece_def, homLittlewoodPaleyBlock_apply,
      fourierMultiplierCLM_fourierMultiplierCLM_apply
        (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)
        (fracLapPieceSymbol φ α j).hasTemperateGrowth]
    refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) u
    rw [Pi.mul_apply,
      φ.littlewoodPaley_eq_zero_of_le_norm (not_le.1 (mt mem_closedBall_zero_iff.2 hξ)).le,
      Complex.ofReal_zero, zero_mul]
  obtain ⟨g, hg, hgn⟩ := hB (mul_pos (zpow_pos two_pos j) φ.rOut_pos) fp (hfp ▸ hvan)
  refine ⟨g, hfp.trans hg, ?_⟩
  simp only [ENNReal.toReal_top, inv_zero, sub_zero] at hgn
  refine hgn.trans ((mul_le_mul_of_nonneg_left hfpn
    (mul_nonneg hC₂ (Real.rpow_nonneg (mul_nonneg (zpow_nonneg zero_le_two _)
      φ.rOut_pos.le) _))).trans_eq ?_)
  rw [Real.mul_rpow (zpow_nonneg zero_le_two j) φ.rOut_pos.le, ← Real.rpow_intCast,
    ← Real.rpow_mul zero_le_two]
  calc C₂ * ((2 : ℝ) ^ ((j : ℝ) * a) * φ.rOut ^ a) * (C₁ * (2 : ℝ) ^ (α * j) * ‖f‖)
      = C₂ * φ.rOut ^ a * C₁ * ((2 : ℝ) ^ ((j : ℝ) * a) * (2 : ℝ) ^ (α * j)) * ‖f‖ := by ring
    _ = C₂ * φ.rOut ^ a * C₁ * (2 : ℝ) ^ ((Module.finrank ℝ E / p.toReal + α) * j) * ‖f‖ := by
        rw [← Real.rpow_add two_pos, div_eq_mul_inv]; congr 3; simp only [a]; ring

variable (F) in
/-- **Homogeneous fractional Laplacian `(-Δ)^{α/2}`** (`α : ℝ`) on tempered distributions,
defined as the pointwise limit in `𝓢'(E, F)` of `∑ j ∈ [-N, N], homFracLaplacianPiece F φ α j u`
whenever that limit exists (for example, on `\dot{B}^{s+α}_{p, q}` with `s < n / p` or
`s = n / p ∧ q = 1`). -/
def homFracLaplacian (φ : ContDiffBump (0 : E)) (α : ℝ) (u : 𝓢'(E, F)) : 𝓢'(E, F) :=
  @dite _ (∃ v : 𝓢'(E, F), ∀ ψ : 𝓢(E, ℂ),
      Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) N, homFracLaplacianPiece F φ α j u ψ)
        atTop (𝓝 (v ψ)))
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

section FracLaplacianComplete

variable [CompleteSpace F]

private lemma summable_norm_homFracLaplacianPiece_neg (φ : ContDiffBump (0 : E)) {α s : ℝ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < (Module.finrank ℝ E : ℝ) / p.toReal ∨
      s = (Module.finrank ℝ E : ℝ) / p.toReal ∧ q = 1)
    {u : 𝓢'(E, F)} (hu : u.MemHomBesov φ (s + α) p q) :
    ∃ w : ℕ → Lp F ∞ (volume : Measure E),
      (∀ k : ℕ, homFracLaplacianPiece F φ α (-((k + 1 : ℕ) : ℤ)) u = w k) ∧
      Summable fun k : ℕ ↦ ‖w k‖ := by
  obtain ⟨f, hf, hmem⟩ := memHomBesov_iff.1 hu
  obtain ⟨C, _, hT⟩ :=
    exists_homFracLaplacianPiece_top_eq_and_norm_le (E := E) (F := F) φ α (p := p)
  choose w hw hwn using fun k : ℕ ↦ hT (-((k + 1 : ℕ) : ℤ)) u (f (-((k + 1 : ℕ) : ℤ))) (hf _)
  refine ⟨w, hw, ?_⟩
  have hbd (k : ℕ) : ‖w k‖ ≤
      C * (2 : ℝ) ^ ((Module.finrank ℝ E / p.toReal - s) * (-(k + 1 : ℝ))) *
        ((2 : ℝ) ^ ((s + α) * (-(k + 1 : ℝ))) * ‖f (-((k + 1 : ℕ) : ℤ))‖) := by
    refine (hwn k).trans_eq ?_
    have hexp : (2 : ℝ) ^ ((Module.finrank ℝ E / p.toReal + α) * (-((k + 1 : ℕ) : ℤ))) =
        (2 : ℝ) ^ ((Module.finrank ℝ E / p.toReal - s) * (-(k + 1 : ℝ))) *
          (2 : ℝ) ^ ((s + α) * (-(k + 1 : ℝ))) := by
      rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
    push_cast at hexp ⊢; rw [hexp]; ring
  rcases hs with hlt | ⟨heq, rfl⟩
  · set δ : ℝ := Module.finrank ℝ E / p.toReal - s
    have hr : (2 : ℝ) ^ (-δ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 (sub_pos.2 hlt))
    have hgeom : Summable fun k : ℕ ↦
        (C * (2 : ℝ) ^ (-δ) * homBesovSeminorm φ (s + α) p q u) * ((2 : ℝ) ^ (-δ)) ^ k :=
      (summable_geometric_of_lt_one (by positivity) hr).mul_left _
    refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ (hbd k).trans ?_
    have hpow : (2 : ℝ) ^ (δ * (-(k + 1 : ℝ))) = (2 : ℝ) ^ (-δ) * ((2 : ℝ) ^ (-δ)) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
      congr 1; ring
    have hM := rpow_mul_norm_block_le_homBesovSeminorm hu (hf (-((k + 1 : ℕ) : ℤ)))
    rw [Int.cast_neg, Int.cast_natCast, Nat.cast_add, Nat.cast_one] at hM
    calc C * (2 : ℝ) ^ (δ * -(k + 1 : ℝ)) *
          ((2 : ℝ) ^ ((s + α) * -(k + 1 : ℝ)) * ‖f (-((k + 1 : ℕ) : ℤ))‖)
        ≤ C * ((2 : ℝ) ^ (-δ) * ((2 : ℝ) ^ (-δ)) ^ k) * homBesovSeminorm φ (s + α) p q u := by
          rw [hpow]; gcongr
      _ = (C * (2 : ℝ) ^ (-δ) * homBesovSeminorm φ (s + α) p q u) * ((2 : ℝ) ^ (-δ)) ^ k := by ring
  · have hℓ : Summable fun j : ℤ ↦ (2 : ℝ) ^ ((s + α) * j) * ‖f j‖ := by
      simpa [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) (norm_nonneg _))]
        using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).1 hmem
    have hinj : Function.Injective (fun a : ℕ ↦ (-((a + 1 : ℕ) : ℤ))) := fun _ _ h ↦ by
      simp only [neg_inj, Int.natCast_inj, add_left_inj] at h; exact h
    have hcomp : Summable fun k : ℕ ↦
        C * ((2 : ℝ) ^ ((s + α) * (-(k + 1 : ℝ))) * ‖f (-((k + 1 : ℕ) : ℤ))‖) := by
      simpa using (hℓ.comp_injective hinj).mul_left C
    exact hcomp.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      simpa [heq] using hbd k

private lemma summable_norm_homFracLaplacianPiece_nonneg (φ : ContDiffBump (0 : E)) {α s : ℝ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (M : ℕ)
    (hM : Module.finrank ℝ E / p.toReal - s < 2 * M)
    {u : 𝓢'(E, F)} (hu : u.MemHomBesov φ (s + α) p q) :
    ∃ h : ℕ → Lp F ∞ (volume : Measure E),
      (∀ k : ℕ, homFracLaplacianPiece F φ (α - 2 * M) (k : ℤ) u = h k) ∧
      Summable fun k : ℕ ↦ ‖h k‖ := by
  obtain ⟨f, hf, _⟩ := memHomBesov_iff.1 hu
  obtain ⟨C, _, hT⟩ :=
    exists_homFracLaplacianPiece_top_eq_and_norm_le (E := E) (F := F) φ (α - 2 * M) (p := p)
  choose h hh hhn using fun k : ℕ ↦ hT (k : ℤ) u (f (k : ℤ)) (hf _)
  refine ⟨h, hh, ?_⟩
  set δ : ℝ := 2 * M - (Module.finrank ℝ E / p.toReal - s)
  have hr : (2 : ℝ) ^ (-δ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 (sub_pos.2 hM))
  have hgeom : Summable fun k : ℕ ↦
      (C * homBesovSeminorm φ (s + α) p q u) * ((2 : ℝ) ^ (-δ)) ^ k :=
    (summable_geometric_of_lt_one (by positivity) hr).mul_left _
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hpow : (2 : ℝ) ^ ((Module.finrank ℝ E / p.toReal + (α - 2 * M)) * (k : ℤ)) =
      ((2 : ℝ) ^ (-δ)) ^ k * (2 : ℝ) ^ ((s + α) * (k : ℤ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
    congr 1; simp only [δ]; push_cast; ring
  have hnorm_k := rpow_mul_norm_block_le_homBesovSeminorm hu (hf (k : ℤ))
  calc ‖h k‖ ≤ C * (2 : ℝ) ^ ((Module.finrank ℝ E / p.toReal + (α - 2 * M)) * (k : ℤ)) *
        ‖f (k : ℤ)‖ := hhn k
    _ = C * ((2 : ℝ) ^ (-δ)) ^ k * ((2 : ℝ) ^ ((s + α) * (k : ℤ)) * ‖f (k : ℤ)‖) := by
        rw [hpow]; ring
    _ ≤ C * ((2 : ℝ) ^ (-δ)) ^ k * homBesovSeminorm φ (s + α) p q u := by gcongr
    _ = (C * homBesovSeminorm φ (s + α) p q u) * ((2 : ℝ) ^ (-δ)) ^ k := by ring

private lemma sum_Icc_split_neg_nonneg {M : Type*} [AddCommMonoid M] (a : ℤ → M) (N : ℕ) :
    ∑ j ∈ Finset.Icc (-(N : ℤ)) N, a j =
      (∑ k ∈ Finset.range N, a (-((k + 1 : ℕ) : ℤ))) + ∑ k ∈ Finset.range (N + 1), a (k : ℤ) := by
  have hsplit : Finset.Icc (-(N : ℤ)) N = Finset.Ico (-(N : ℤ)) 0 ∪ Finset.Icc (0 : ℤ) N := by
    ext j; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.2 fun j hj1 hj2 ↦ by
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hj1 hj2; omega)]
  congr 1
  · exact (Finset.sum_bij (fun (k : ℕ) _ ↦ -((k + 1 : ℕ) : ℤ))
      (fun k hk ↦ Finset.mem_Ico.2 (by simp only [Finset.mem_range] at hk; omega))
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨(-j - 1).toNat, Finset.mem_range.2 (by simp only [Finset.mem_Ico] at hj; omega),
        by simp only [Finset.mem_Ico] at hj; omega⟩) (fun _ _ ↦ rfl)).symm
  · exact (Finset.sum_bij (fun (k : ℕ) _ ↦ (k : ℤ))
      (fun k hk ↦ Finset.mem_Icc.2 (by simp only [Finset.mem_range] at hk; omega))
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j.toNat, Finset.mem_range.2 (by simp only [Finset.mem_Icc] at hj; omega),
        by simp only [Finset.mem_Icc] at hj; omega⟩) (fun _ _ ↦ rfl)).symm

/-- **Pointwise convergence of dyadic fractional-Laplacian partial sums in `𝓢'(E, F)`**
for `u ∈ \dot{B}^{s+α}_{p, q}` whenever `s < n / p` or `(s = n / p ∧ q = 1)`. -/
theorem tendsto_homFracLaplacian_partialSum (φ : ContDiffBump (0 : E)) {α s : ℝ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < (Module.finrank ℝ E : ℝ) / p.toReal ∨
      s = (Module.finrank ℝ E : ℝ) / p.toReal ∧ q = 1)
    {u : 𝓢'(E, F)} (hu : u.MemHomBesov φ (s + α) p q) (ψ : 𝓢(E, ℂ)) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) N, homFracLaplacianPiece F φ α j u ψ)
      atTop (𝓝 (homFracLaplacian F φ α u ψ)) := by
  have hex : ∃ v : 𝓢'(E, F), ∀ η : 𝓢(E, ℂ),
      Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) N, homFracLaplacianPiece F φ α j u η)
        atTop (𝓝 (v η)) := by
    obtain ⟨w, hw, hws⟩ := summable_norm_homFracLaplacianPiece_neg φ hs hu
    obtain ⟨M, hM⟩ := exists_nat_gt ((Module.finrank ℝ E / p.toReal - s) / 2)
    obtain ⟨h, hh, hhs⟩ := summable_norm_homFracLaplacianPiece_nonneg φ M (by linarith) hu
    set P : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
      fourierMultiplierCLM F (fun ξ : E ↦ (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ M)
    set v : 𝓢'(E, F) := ((∑' k : ℕ, w k : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) +
      P (((∑' k : ℕ, h k : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)))
    refine ⟨v, fun η ↦ ?_⟩
    have ht1 : Tendsto (fun N : ℕ ↦
        ((∑ k ∈ Finset.range N, w k : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) η)
        atTop (𝓝 (((∑' k : ℕ, w k : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) η)) :=
      (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1
        ((Lp.toTemperedDistributionCLM F volume ∞).continuous.tendsto _ |>.comp
          hws.of_norm.hasSum.tendsto_sum_nat)) η
    have ht2 : Tendsto (fun N : ℕ ↦
        P (((∑ k ∈ Finset.range (N + 1), h k : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F))) η)
        atTop (𝓝 (P (((∑' k : ℕ, h k : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F))) η)) :=
      (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1
        (P.continuous.tendsto _ |>.comp
          ((Lp.toTemperedDistributionCLM F volume ∞).continuous.tendsto _ |>.comp
            (hhs.of_norm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))))) η
    refine (ht1.add ht2).congr fun N ↦ ?_
    simp only [sum_Icc_split_neg_nonneg, Lp.toTemperedDistribution_sum, map_sum, sum_apply]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [hw k]
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [← hh k, homFracLaplacianPiece_add_two_mul_nat]
  have hd : homFracLaplacian F φ α u = hex.choose := dite_eq_left hex
  rw [hd]; exact hex.choose_spec ψ

private lemma tendsto_sum_homFracLaplacianPiece (φ : ContDiffBump (0 : E)) {α s : ℝ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < (Module.finrank ℝ E : ℝ) / p.toReal ∨
      s = (Module.finrank ℝ E : ℝ) / p.toReal ∧ q = 1)
    {u : 𝓢'(E, F)} (hu : u.MemHomBesov φ (s + α) p q) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) N, homFracLaplacianPiece F φ α j u)
      atTop (𝓝 (homFracLaplacian F φ α u)) :=
  PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 fun ψ ↦ by
    simpa only [sum_apply] using tendsto_homFracLaplacian_partialSum φ hs hu ψ

private lemma tendsto_map_sum_homFracLaplacianPiece (T : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F))
    (φ : ContDiffBump (0 : E)) {α s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < (Module.finrank ℝ E : ℝ) / p.toReal ∨
      s = (Module.finrank ℝ E : ℝ) / p.toReal ∧ q = 1)
    {u : 𝓢'(E, F)} (hu : u.MemHomBesov φ (s + α) p q) :
    Tendsto (fun N : ℕ ↦ T (∑ j ∈ Finset.Icc (-(N : ℤ)) N, homFracLaplacianPiece F φ α j u))
      atTop (𝓝 (T (homFracLaplacian F φ α u))) :=
  ((map_continuous T).tendsto (homFracLaplacian F φ α u)).comp
    (tendsto_sum_homFracLaplacianPiece φ hs hu)

/-- Additivity of `homFracLaplacian` on `\dot{B}^{s+α}_{p, q}`
(`s < n / p` or `s = n / p ∧ q = 1`). -/
theorem homFracLaplacian_add (φ : ContDiffBump (0 : E)) {α s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < (Module.finrank ℝ E : ℝ) / p.toReal ∨
      s = (Module.finrank ℝ E : ℝ) / p.toReal ∧ q = 1)
    {u v : 𝓢'(E, F)} (hu : u.MemHomBesov φ (s + α) p q) (hv : v.MemHomBesov φ (s + α) p q) :
    homFracLaplacian F φ α (u + v) = homFracLaplacian F φ α u + homFracLaplacian F φ α v := by
  ext ψ
  have hsum : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
      homFracLaplacianPiece F φ α j (u + v) ψ)
      atTop (𝓝 ((homFracLaplacian F φ α u + homFracLaplacian F φ α v) ψ)) := by
    simpa only [map_add, add_apply, Finset.sum_add_distrib] using
      (tendsto_homFracLaplacian_partialSum φ hs hu ψ).add
        (tendsto_homFracLaplacian_partialSum φ hs hv ψ)
  exact tendsto_nhds_unique (tendsto_homFracLaplacian_partialSum φ hs (hu.add hv) ψ) hsum

/-- Scalar homogeneity of `homFracLaplacian` on `\dot{B}^{s+α}_{p, q}`. -/
theorem homFracLaplacian_smul (φ : ContDiffBump (0 : E)) {α s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < (Module.finrank ℝ E : ℝ) / p.toReal ∨
      s = (Module.finrank ℝ E : ℝ) / p.toReal ∧ q = 1)
    (c : ℂ) {u : 𝓢'(E, F)} (hu : u.MemHomBesov φ (s + α) p q) :
    homFracLaplacian F φ α (c • u) = c • homFracLaplacian F φ α u := by
  ext ψ
  have hsum : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
      homFracLaplacianPiece F φ α j (c • u) ψ)
      atTop (𝓝 ((c • homFracLaplacian F φ α u) ψ)) := by
    simpa only [map_smul, smul_apply, Finset.smul_sum] using
      (tendsto_homFracLaplacian_partialSum φ hs hu ψ).const_smul c
  exact tendsto_nhds_unique (tendsto_homFracLaplacian_partialSum φ hs (hu.smul c) ψ) hsum

omit [MeasurableSpace E] [BorelSpace E] in
private lemma hasTemperateGrowth_lowFreq' (φ : ContDiffBump (0 : E)) (j : ℤ) :
    (fun ξ : E ↦ (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)).HasTemperateGrowth :=
  (((φ.hasCompactSupport.comp_smul
    (inv_ne_zero (zpow_ne_zero j (two_ne_zero (α := ℝ))))).comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp (contDiff_const_smul _)))).hasTemperateGrowth

omit [CompleteSpace F] in
private lemma exists_homLowFreqCutoff_compL_homLittlewoodPaleyBlock_eq_zero
    (φ : ContDiffBump (0 : E)) :
    ∃ L₀ : ℕ, ∀ j k : ℤ, j + L₀ ≤ k →
      homLowFreqCutoff F φ j ∘L homLittlewoodPaleyBlock F φ k = 0 := by
  obtain ⟨L₀, hL₀⟩ := pow_unbounded_of_one_lt (φ.rOut / φ.rIn) one_lt_two
  have hL₀' : φ.rOut < (2 : ℝ) ^ L₀ * φ.rIn := (div_lt_iff₀ φ.rIn_pos).1 hL₀
  refine ⟨L₀ + 1, fun j k hjk ↦ ?_⟩
  rw [homLowFreqCutoff_eq_fourierMultiplierCLM, homLittlewoodPaleyBlock_eq_fourierMultiplierCLM,
    fourierMultiplierCLM_compL_fourierMultiplierCLM
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley k) (hasTemperateGrowth_lowFreq' φ j)]
  have hzero : (fun ξ : E ↦ (φ.littlewoodPaley k ξ : ℂ)) *
      (fun ξ : E ↦ (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)) = 0 := by
    ext ξ; simp only [Pi.mul_apply, Pi.zero_apply]
    by_cases hξ : ‖ξ‖ ≤ (2 : ℝ) ^ (k - 1) * φ.rIn
    · rw [φ.littlewoodPaley_eq_zero_of_norm_le hξ, Complex.ofReal_zero, zero_mul]
    · have hlt : (2 : ℝ) ^ (k - 1) * φ.rIn < ‖ξ‖ := not_le.1 hξ
      have hpow : (2 : ℝ) ^ j * φ.rOut ≤ (2 : ℝ) ^ (k - 1) * φ.rIn := by
        calc (2 : ℝ) ^ j * φ.rOut ≤ (2 : ℝ) ^ j * ((2 : ℝ) ^ (L₀ : ℤ) * φ.rIn) := by
              gcongr; simpa using hL₀'.le
          _ = (2 : ℝ) ^ (j + L₀) * φ.rIn := by rw [← mul_assoc, ← zpow_add₀ two_ne_zero]
          _ ≤ (2 : ℝ) ^ (k - 1) * φ.rIn :=
              mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) φ.rIn_pos.le
      have hout : φ.rOut ≤ ‖((2 : ℝ) ^ j)⁻¹ • ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (zpow_nonneg zero_le_two _)),
          le_inv_mul_iff₀ (zpow_pos two_pos _)]
        exact hpow.trans hlt.le
      rw [φ.zero_of_le_dist (by simpa [dist_zero_right] using hout), Complex.ofReal_zero, mul_zero]
  rw [hzero]; change fourierMultiplierCLM F (fun _ ↦ (0 : ℂ)) = 0
  rw [fourierMultiplierCLM_const, zero_smul]

omit [CompleteSpace F] in
private lemma isHomRealized_homLittlewoodPaleyBlock (φ : ContDiffBump (0 : E)) (k : ℤ)
    (u : 𝓢'(E, F)) : IsHomRealized φ (homLittlewoodPaleyBlock F φ k u) := fun ψ ↦ by
  obtain ⟨L₀, hL₀⟩ := exists_homLowFreqCutoff_compL_homLittlewoodPaleyBlock_eq_zero (F := F) φ
  refine tendsto_const_nhds.congr' (eventually_atBot.2 ⟨k - L₀, fun j hj ↦ ?_⟩)
  have h0 : (homLowFreqCutoff F φ j ∘L homLittlewoodPaleyBlock F φ k) u = 0 :=
    congrFun (congrArg DFunLike.coe (hL₀ j k (by omega))) u
  exact (congrFun (congrArg DFunLike.coe h0) ψ).symm

omit [CompleteSpace F] in
private lemma homLittlewoodPaleyBlock_eq_sum_Icc_self (φ : ContDiffBump (0 : E)) (k : ℤ)
    (u : 𝓢'(E, F)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
          homLittlewoodPaleyBlock F φ j (homLittlewoodPaleyBlock F φ k u) =
        homLittlewoodPaleyBlock F φ k u := by
  obtain ⟨L, hL⟩ := exists_homLittlewoodPaleyBlock_compL_eq_zero (E := E) (F := F) φ φ
  refine ⟨k.natAbs + L, fun N hN ↦ ?_⟩
  have hlim :=
    tendsto_homBesovPartialSum_of_isHomRealized (isHomRealized_homLittlewoodPaleyBlock φ k u)
  have hsub (M : ℕ) (hM : k.natAbs + L ≤ M) :
      ∑ j ∈ Finset.Icc (-(M : ℤ)) M,
          homLittlewoodPaleyBlock F φ j (homLittlewoodPaleyBlock F φ k u) =
        ∑ j ∈ Finset.Icc (k - L) (k + L),
          homLittlewoodPaleyBlock F φ j (homLittlewoodPaleyBlock F φ k u) :=
    (Finset.sum_subset (fun j hj ↦ Finset.mem_Icc.2 (by simp only [Finset.mem_Icc] at hj; omega))
      fun j _ hjnot ↦ by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hjnot
        rcases hjnot with hlt | hlt
        · exact congrFun (congrArg DFunLike.coe (hL j k (by omega)).1) _
        · exact congrFun (congrArg DFunLike.coe (hL k j (by omega)).2) _).symm
  ext ψ
  have heq (M : ℕ) (hM : k.natAbs + L ≤ M) :
      homBesovPartialSum F φ M (homLittlewoodPaleyBlock F φ k u) ψ =
        (∑ j ∈ Finset.Icc (-(N : ℤ)) N,
          homLittlewoodPaleyBlock F φ j (homLittlewoodPaleyBlock F φ k u)) ψ := by
    rw [homBesovPartialSum_def, sum_apply]
    exact congrFun (congrArg DFunLike.coe ((hsub M hM).trans (hsub N hN).symm)) ψ
  exact tendsto_nhds_unique
    (tendsto_const_nhds.congr' (eventually_atTop.2 ⟨k.natAbs + L, fun M hM ↦ (heq M hM).symm⟩))
    (hlim ψ)

/-- **Block intertwining:** `\dot{Δ}_k ((-Δ)^{α/2} u) = T_{(2π‖·‖)^α η_k} \dot{Δ}_k u`. -/
theorem homLittlewoodPaleyBlock_homFracLaplacian (φ : ContDiffBump (0 : E)) {α s : ℝ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < (Module.finrank ℝ E : ℝ) / p.toReal ∨
      s = (Module.finrank ℝ E : ℝ) / p.toReal ∧ q = 1)
    (k : ℤ) {u : 𝓢'(E, F)} (hu : u.MemHomBesov φ (s + α) p q) :
    homLittlewoodPaleyBlock F φ k (homFracLaplacian F φ α u) = homFracLaplacianPiece F φ α k u := by
  obtain ⟨N₀, hN₀⟩ := homLittlewoodPaleyBlock_eq_sum_Icc_self (F := F) φ k u
  have hlim := tendsto_map_sum_homFracLaplacianPiece (homLittlewoodPaleyBlock F φ k) φ hs hu
  have hcomm (j : ℤ) : homLittlewoodPaleyBlock F φ k (homFracLaplacianPiece F φ α j u) =
      fourierMultiplierCLM F (fracLapPieceSymbol φ α k : E → ℂ)
        (homLittlewoodPaleyBlock F φ j (homLittlewoodPaleyBlock F φ k u)) := by
    rw [homFracLaplacianPiece_def]
    simp_rw [homLittlewoodPaleyBlock_apply]
    rw [fourierMultiplierCLM_fourierMultiplierCLM_apply
        (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)
        (fracLapPieceSymbol φ α j).hasTemperateGrowth,
      fourierMultiplierCLM_fourierMultiplierCLM_apply
        ((φ.hasTemperateGrowth_ofReal_littlewoodPaley j).mul
          (fracLapPieceSymbol φ α j).hasTemperateGrowth)
        (φ.hasTemperateGrowth_ofReal_littlewoodPaley k),
      fourierMultiplierCLM_fourierMultiplierCLM_apply
        (φ.hasTemperateGrowth_ofReal_littlewoodPaley k)
        (φ.hasTemperateGrowth_ofReal_littlewoodPaley j),
      fourierMultiplierCLM_fourierMultiplierCLM_apply
        ((φ.hasTemperateGrowth_ofReal_littlewoodPaley k).mul
          (φ.hasTemperateGrowth_ofReal_littlewoodPaley j))
        (fracLapPieceSymbol φ α k).hasTemperateGrowth]
    congr 2; funext ξ; simp only [Pi.mul_apply]
    by_cases hjk : φ.littlewoodPaley j ξ * φ.littlewoodPaley k ξ = 0
    · have h0 : (φ.littlewoodPaley k ξ : ℂ) * (φ.littlewoodPaley j ξ : ℂ) = 0 := by
        rw [mul_comm]; exact_mod_cast hjk
      calc (φ.littlewoodPaley j ξ : ℂ) * fracLapPieceSymbol φ α j ξ *
            (φ.littlewoodPaley k ξ : ℂ)
          = fracLapPieceSymbol φ α j ξ *
              ((φ.littlewoodPaley k ξ : ℂ) * (φ.littlewoodPaley j ξ : ℂ)) := by ring
        _ = 0 := by rw [h0, mul_zero]
        _ = (φ.littlewoodPaley k ξ : ℂ) * (φ.littlewoodPaley j ξ : ℂ) *
              fracLapPieceSymbol φ α k ξ := by rw [h0, zero_mul]
    · have hj : φ.littlewoodPaley j ξ ≠ 0 := left_ne_zero_of_mul hjk
      have hk : φ.littlewoodPaley k ξ ≠ 0 := right_ne_zero_of_mul hjk
      rw [fracLapPieceSymbol_eq_of_littlewoodPaley_ne φ α j hj,
        fracLapPieceSymbol_eq_of_littlewoodPaley_ne φ α k hk]; ring
  have hstab : ∀ᶠ N : ℕ in atTop,
      homFracLaplacianPiece F φ α k u =
      homLittlewoodPaleyBlock F φ k
        (∑ j ∈ Finset.Icc (-(N : ℤ)) N, homFracLaplacianPiece F φ α j u) :=
    eventually_atTop.2 ⟨N₀, fun N hN ↦ (by
      rw [map_sum]; simp_rw [hcomm, ← map_sum]; rw [hN₀ N hN]; rfl :
      homLittlewoodPaleyBlock F φ k
          (∑ j ∈ Finset.Icc (-(N : ℤ)) N, homFracLaplacianPiece F φ α j u) =
        homFracLaplacianPiece F φ α k u).symm⟩
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hstab)

private lemma norm_toTemperedDistribution_top_apply_le
    (g : Lp F ∞ (volume : Measure E)) (ψ : 𝓢(E, ℂ)) :
    ‖(g : 𝓢'(E, F)) ψ‖ ≤ (∫ x : E, ‖ψ x‖) * ‖g‖ := by
  rw [Lp.toTemperedDistribution_apply]
  have hnorm_ae : ∀ᵐ x : E ∂volume, ‖ψ x • g x‖ ≤ ‖ψ x‖ * ‖g‖ := by
    filter_upwards [ae_le_eLpNormEssSup (f := (g : E → F)) (μ := volume)] with x hx
    rw [norm_smul]
    have hgx : ‖g x‖ ≤ ‖g‖ := by
      have h1 : ‖g x‖ₑ ≤ eLpNorm (g : E → F) ∞ volume := hx.trans eLpNormEssSup_le_eLpNorm_top
      rw [Lp.norm_def, ← toReal_eNorm]
      exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top g).ne h1
    exact mul_le_mul_of_nonneg_left hgx (norm_nonneg _)
  calc ‖∫ x : E, ψ x • g x‖ ≤ ∫ x : E, ‖ψ x • g x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : E, ‖ψ x‖ * ‖g‖ := integral_mono_ae
        ((ψ.integrable.smul_of_top_left (Lp.memLp g)).norm) (ψ.integrable.norm.mul_const ‖g‖)
        hnorm_ae
    _ = (∫ x : E, ‖ψ x‖) * ‖g‖ := integral_mul_const _ _

omit [CompleteSpace F] in
private lemma homLowFreqCutoff_homFracLaplacianPiece_eq_zero (φ : ContDiffBump (0 : E))
    (α : ℝ) {L₀ : ℕ}
    (hL₀ : ∀ j k : ℤ, j + L₀ ≤ k → homLowFreqCutoff F φ j ∘L homLittlewoodPaleyBlock F φ k = 0)
    {J k : ℤ} (hJk : J + L₀ ≤ k) (u : 𝓢'(E, F)) :
    homLowFreqCutoff F φ J (homFracLaplacianPiece F φ α k u) = 0 := by
  rw [homFracLaplacianPiece_def, homLowFreqCutoff_apply,
    fourierMultiplierCLM_fourierMultiplierCLM_apply
      (fracLapPieceSymbol φ α k).hasTemperateGrowth (hasTemperateGrowth_lowFreq' φ J),
    show (fracLapPieceSymbol φ α k : E → ℂ) * (fun ξ : E ↦ (φ (((2 : ℝ) ^ J)⁻¹ • ξ) : ℂ)) =
      (fun ξ : E ↦ (φ (((2 : ℝ) ^ J)⁻¹ • ξ) : ℂ)) * (fracLapPieceSymbol φ α k : E → ℂ) by
        ext ξ; simp only [Pi.mul_apply, mul_comm],
    ← fourierMultiplierCLM_fourierMultiplierCLM_apply
      (hasTemperateGrowth_lowFreq' φ J) (fracLapPieceSymbol φ α k).hasTemperateGrowth,
    ← homLowFreqCutoff_apply]
  have hc : homLowFreqCutoff F φ J (homLittlewoodPaleyBlock F φ k u) = 0 :=
    congrFun (congrArg DFunLike.coe (hL₀ J k hJk)) u
  rw [hc, map_zero]

private lemma norm_homLowFreqCutoff_partialSum_le (φ : ContDiffBump (0 : E)) (α : ℝ) {L₀ : ℕ}
    (hL₀ : ∀ j k : ℤ, j + L₀ ≤ k → homLowFreqCutoff F φ j ∘L homLittlewoodPaleyBlock F φ k = 0)
    {C_low : ℝ} (hC_low : 0 ≤ C_low)
    (hlow : ∀ (j : ℤ) (f : Lp F ∞ (volume : Measure E)),
      ∃ g : Lp F ∞ (volume : Measure E),
        homLowFreqCutoff F φ j (f : 𝓢'(E, F)) = g ∧ ‖g‖ ≤ C_low * ‖f‖)
    {u : 𝓢'(E, F)} {w : ℕ → Lp F ∞ (volume : Measure E)}
    (hw : ∀ k : ℕ, homFracLaplacianPiece F φ α (-((k + 1 : ℕ) : ℤ)) u = w k)
    (hws : Summable fun k : ℕ ↦ ‖w k‖) (ψ : 𝓢(E, ℂ)) {J : ℤ} (hJ : J ≤ -(L₀ : ℤ) - 1)
    (N : ℕ) :
    ‖homLowFreqCutoff F φ J
        (∑ j ∈ Finset.Icc (-(N : ℤ)) N, homFracLaplacianPiece F φ α j u) ψ‖ ≤
      (∫ x : E, ‖ψ x‖) * C_low * ∑' k : ℕ, ‖w (k + (-J - L₀).toNat)‖ := by
  set M : ℕ := (-J - L₀).toNat
  have hpos : ∑ k ∈ Finset.range (N + 1),
      homLowFreqCutoff F φ J (homFracLaplacianPiece F φ α (k : ℤ) u) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ homLowFreqCutoff_homFracLaplacianPiece_eq_zero φ α hL₀ (by omega) u
  rw [sum_Icc_split_neg_nonneg, map_add, map_sum, map_sum, hpos, add_zero]
  have hneg_eq : ∑ k ∈ Finset.range N,
        homLowFreqCutoff F φ J (homFracLaplacianPiece F φ α (-((k + 1 : ℕ) : ℤ)) u) =
      ∑ k ∈ Finset.range N with M ≤ k, homLowFreqCutoff F φ J (w k) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun k ↦ M ≤ k)]
    have hdrop : ∑ k ∈ (Finset.range N).filter (fun k ↦ ¬ M ≤ k),
        homLowFreqCutoff F φ J (homFracLaplacianPiece F φ α (-((k + 1 : ℕ) : ℤ)) u) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk_lt : k < M := by simpa using (Finset.mem_filter.1 hk).2
        exact homLowFreqCutoff_homFracLaplacianPiece_eq_zero φ α hL₀ (by omega) u
    rw [hdrop, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hw k]
  choose g hg hgn using fun k : ℕ ↦ hlow J (w k)
  rw [hneg_eq, show (∑ k ∈ Finset.range N with M ≤ k, homLowFreqCutoff F φ J (w k)) =
      ((∑ k ∈ Finset.range N with M ≤ k, g k : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) by
    rw [Lp.toTemperedDistribution_sum]; exact Finset.sum_congr rfl fun k _ ↦ hg k]
  refine (norm_toTemperedDistribution_top_apply_le _ ψ).trans ?_
  have hsM : Summable fun k : ℕ ↦ ‖w (k + M)‖ := hws.comp_injective (add_left_injective M)
  have hsub : (Finset.range N).filter (fun k ↦ M ≤ k) ⊆ (Finset.range N).image (· + M) :=
    fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hk ⊢
      exact ⟨k - M, by omega, by omega⟩
  have hnorm_sum : ‖∑ k ∈ Finset.range N with M ≤ k, g k‖ ≤ C_low * ∑' k : ℕ, ‖w (k + M)‖ :=
    calc ‖∑ k ∈ Finset.range N with M ≤ k, g k‖
        ≤ ∑ k ∈ Finset.range N with M ≤ k, ‖g k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N with M ≤ k, C_low * ‖w k‖ := Finset.sum_le_sum fun k _ ↦ hgn k
      _ = C_low * ∑ k ∈ Finset.range N with M ≤ k, ‖w k‖ := (Finset.mul_sum ..).symm
      _ ≤ C_low * ∑ j ∈ Finset.range N, ‖w (j + M)‖ :=
          mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _).trans_eq
              (Finset.sum_image fun _ _ _ _ h ↦ by omega)) hC_low
      _ ≤ C_low * ∑' k : ℕ, ‖w (k + M)‖ :=
          mul_le_mul_of_nonneg_left
            (hsM.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _) hC_low
  exact (mul_le_mul_of_nonneg_left hnorm_sum (integral_nonneg fun _ ↦ norm_nonneg _)).trans_eq
    (by ring)

/-- **Realization at infinity:** `homFracLaplacian F φ α u ∈ \mathcal{S}'_h` whenever
`u ∈ \dot{B}^{s+α}_{p, q}` with `s < n / p` or `(s = n / p ∧ q = 1)`. -/
theorem isHomRealized_homFracLaplacian (φ : ContDiffBump (0 : E)) {α s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < (Module.finrank ℝ E : ℝ) / p.toReal ∨
      s = (Module.finrank ℝ E : ℝ) / p.toReal ∧ q = 1)
    {u : 𝓢'(E, F)} (hu : u.MemHomBesov φ (s + α) p q) :
    IsHomRealized φ (homFracLaplacian F φ α u) := by
  obtain ⟨L₀, hL₀⟩ := exists_homLowFreqCutoff_compL_homLittlewoodPaleyBlock_eq_zero (F := F) φ
  obtain ⟨w, hw, hws⟩ := summable_norm_homFracLaplacianPiece_neg φ hs hu
  obtain ⟨C_low, hC_low, hlow⟩ := exists_homLowFreqCutoff_eq_and_norm_le (E := E) (F := F) φ
  intro ψ
  have htail_zero : Tendsto (fun M : ℕ ↦ ∑' k : ℕ, ‖w (k + M)‖) atTop (𝓝 0) := by
    have hsum_tail (M : ℕ) :
        ∑' k : ℕ, ‖w (k + M)‖ = (∑' k : ℕ, ‖w k‖) - ∑ k ∈ Finset.range M, ‖w k‖ := by
      rw [eq_sub_iff_add_eq, add_comm, hws.sum_add_tsum_nat_add M]
    simp_rw [hsum_tail]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' k : ℕ, ‖w k‖)).sub hws.hasSum.tendsto_sum_nat
  have hbd : ∀ᶠ J : ℤ in atBot,
      ‖homLowFreqCutoff F φ J (homFracLaplacian F φ α u) ψ‖ ≤
        (∫ x : E, ‖ψ x‖) * C_low * ∑' k : ℕ, ‖w (k + (-J - L₀).toNat)‖ := by
    refine eventually_atBot.2 ⟨-(L₀ : ℤ) - 1, fun J hJ ↦ ?_⟩
    have hlim : Tendsto (fun N : ℕ ↦
          homLowFreqCutoff F φ J
            (∑ j ∈ Finset.Icc (-(N : ℤ)) N, homFracLaplacianPiece F φ α j u) ψ)
        atTop (𝓝 (homLowFreqCutoff F φ J (homFracLaplacian F φ α u) ψ)) :=
      (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1
        (tendsto_map_sum_homFracLaplacianPiece (homLowFreqCutoff F φ J) φ hs hu)) ψ
    exact le_of_tendsto hlim.norm (Eventually.of_forall fun N ↦
      norm_homLowFreqCutoff_partialSum_le φ α hL₀ hC_low (fun j f ↦ hlow (p := ∞) j f)
        hw hws ψ hJ N)
  refine squeeze_zero_norm' hbd ?_
  have hM_lim : Tendsto (fun J : ℤ ↦ (-J - L₀).toNat) atBot atTop :=
    tendsto_atTop.2 fun b ↦ eventually_atBot.2 ⟨-(b : ℤ) - L₀, fun J hJ ↦ by omega⟩
  simpa only [mul_zero, Function.comp_apply] using
    ((htail_zero.comp hM_lim).const_mul ((∫ x : E, ‖ψ x‖) * C_low))

/-- **Besov regularity:** `homFracLaplacian F φ α` maps `\dot{B}^{s+α}_{p, q}` into
`\dot{B}^s_{p, q}` whenever `s < n / p` or `(s = n / p ∧ q = 1)`. -/
theorem memHomBesov_homFracLaplacian (φ : ContDiffBump (0 : E)) {α s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < (Module.finrank ℝ E : ℝ) / p.toReal ∨
      s = (Module.finrank ℝ E : ℝ) / p.toReal ∧ q = 1)
    {u : 𝓢'(E, F)} (hu : u.MemHomBesov φ (s + α) p q) :
    (homFracLaplacian F φ α u).MemHomBesov φ s p q := by
  obtain ⟨f, hf, hmem⟩ := memHomBesov_iff.1 hu
  obtain ⟨C, hC, hFL⟩ := exists_homFracLaplacianPiece_lp_eq_and_norm_le (E := E) (F := F) φ α
  choose g hg hgn using fun j : ℤ ↦ hFL (p := p) j u (f j) (hf j)
  refine memHomBesov_iff.2 ⟨g, fun j ↦ ?_, (hmem.const_mul C).mono fun j ↦ ?_⟩
  · rw [homLittlewoodPaleyBlock_homFracLaplacian φ hs j hu, hg j]
  · simp only [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) (norm_nonneg _))]
    calc (2 : ℝ) ^ (s * j) * ‖g j‖ ≤ (2 : ℝ) ^ (s * j) * (C * (2 : ℝ) ^ (α * j) * ‖f j‖) := by
          gcongr; exact hgn j
      _ = C * ((2 : ℝ) ^ ((s + α) * j) * ‖f j‖) := by
          rw [show (2 : ℝ) ^ (s * j) * (C * (2 : ℝ) ^ (α * j) * ‖f j‖) =
              C * ((2 : ℝ) ^ (s * j) * (2 : ℝ) ^ (α * j) * ‖f j‖) by ring,
            ← Real.rpow_add two_pos, show s * j + α * j = (s + α) * j by ring]

/-- **Two-sided Besov seminorm equivalence for `(-Δ)^{α/2}`:** whenever `s < n / p` or
`(s = n / p ∧ q = 1)`, there exist `0 < C₁, C₂` such that for all `u ∈ \dot{B}^{s+α}_{p, q}`,
`C₁ ‖u‖_{\dot{B}^{s+α}_{p,q}} ≤ ‖(-Δ)^{α/2} u‖_{\dot{B}^s_{p,q}} ≤ C₂ ‖u‖_{\dot{B}^{s+α}_{p,q}}`. -/
theorem exists_homBesovSeminorm_homFracLaplacian_equiv (φ : ContDiffBump (0 : E))
    (α s : ℝ) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < (Module.finrank ℝ E : ℝ) / p.toReal ∨
      s = (Module.finrank ℝ E : ℝ) / p.toReal ∧ q = 1) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ {u : 𝓢'(E, F)}, u.MemHomBesov φ (s + α) p q →
      C₁ * homBesovSeminorm φ (s + α) p q u ≤
        homBesovSeminorm φ s p q (homFracLaplacian F φ α u) ∧
      homBesovSeminorm φ s p q (homFracLaplacian F φ α u) ≤
        C₂ * homBesovSeminorm φ (s + α) p q u := by
  obtain ⟨Cpos, _, hFL⟩ := exists_homFracLaplacianPiece_lp_eq_and_norm_le (E := E) (F := F) φ α
  set Cneg : ℝ := ∫ x : E, ‖𝓕⁻ (fracLapSymbol φ (-α) : E → ℂ) x‖
  set C₂ : ℝ := max Cpos 1
  set K : ℝ := max Cneg 1
  have hC₂ : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hq : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  refine ⟨K⁻¹, C₂, inv_pos.2 hK, hC₂, fun {u} hu ↦ ?_⟩
  have huv := memHomBesov_homFracLaplacian φ hs hu
  obtain ⟨f, hf, _⟩ := memHomBesov_iff.1 hu
  obtain ⟨g, hg, _⟩ := memHomBesov_iff.1 huv
  have hu' := (memHomBesov_def φ (s + α) p q u).1 hu
  have huv' := (memHomBesov_def φ s p q (homFracLaplacian F φ α u)).1 huv
  set vf := hu'.choose
  set vg := huv'.choose
  have hvf (j : ℤ) : ‖vf j‖ = (2 : ℝ) ^ ((s + α) * j) * ‖f j‖ := by
    have heq : vf j = (((2 : ℝ) ^ ((s + α) * j) : ℝ) : ℂ) • f j :=
      lp_eq_of_toTemperedDistribution_eq <| by
        rw [hu'.choose_spec j, Lp.toTemperedDistribution_smul, hf j]
    rw [heq, norm_smul, Complex.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
  have hvg (j : ℤ) : ‖vg j‖ = (2 : ℝ) ^ (s * j) * ‖g j‖ := by
    have heq : vg j = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • g j :=
      lp_eq_of_toTemperedDistribution_eq <| by
        rw [huv'.choose_spec j, Lp.toTemperedDistribution_smul, hg j]
    rw [heq, norm_smul, Complex.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
  rw [homBesovSeminorm_eq_norm_of_forall hu'.choose_spec,
    homBesovSeminorm_eq_norm_of_forall huv'.choose_spec]
  refine ⟨?_, ?_⟩
  · rw [inv_mul_le_iff₀ hK]
    have hpt (j : ℤ) : ‖vf j‖ ≤ ‖(K • vg) j‖ := by
      obtain ⟨w, hw, hwn⟩ := exists_fourierMultiplierCLM_eq_and_norm_le
        (fracLapPieceSymbol φ (-α) j) (g j)
      have hweq : w = f j := lp_eq_of_toTemperedDistribution_eq <| by
        rw [← hw, ← hg j, homLittlewoodPaleyBlock_homFracLaplacian φ hs j hu,
          homFracLaplacianPiece_neg_comp, hf j]
      rw [hweq, integral_norm_fourierInv_fracLapPieceSymbol] at hwn
      rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hK.le, hvf j, hvg j]
      calc (2 : ℝ) ^ ((s + α) * j) * ‖f j‖
          ≤ (2 : ℝ) ^ ((s + α) * j) * ((2 : ℝ) ^ (-α * j) * Cneg * ‖g j‖) := by gcongr
        _ ≤ K * ((2 : ℝ) ^ (s * j) * ‖g j‖) := by
            rw [show (2 : ℝ) ^ ((s + α) * j) * ((2 : ℝ) ^ (-α * j) * Cneg * ‖g j‖) =
                Cneg * ((2 : ℝ) ^ ((s + α) * j) * (2 : ℝ) ^ (-α * j) * ‖g j‖) by ring,
              ← Real.rpow_add two_pos, show (s + α) * j + -α * j = s * j by ring]
            gcongr; exact le_max_left _ _
    exact (lp.norm_mono hq hpt).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hK.le])
  · have hpt (j : ℤ) : ‖vg j‖ ≤ ‖(C₂ • vf) j‖ := by
      obtain ⟨g', hg', hg'n⟩ := hFL (p := p) j u (f j) (hf j)
      have heq : g j = g' := lp_eq_of_toTemperedDistribution_eq <| by
        rw [← hg j, homLittlewoodPaleyBlock_homFracLaplacian φ hs j hu, hg']
      rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC₂.le, hvf j, hvg j, heq]
      calc (2 : ℝ) ^ (s * j) * ‖g'‖
          ≤ (2 : ℝ) ^ (s * j) * (Cpos * (2 : ℝ) ^ (α * j) * ‖f j‖) := by gcongr
        _ ≤ C₂ * ((2 : ℝ) ^ ((s + α) * j) * ‖f j‖) := by
            rw [show (2 : ℝ) ^ (s * j) * (Cpos * (2 : ℝ) ^ (α * j) * ‖f j‖) =
                Cpos * ((2 : ℝ) ^ (s * j) * (2 : ℝ) ^ (α * j) * ‖f j‖) by ring,
              ← Real.rpow_add two_pos, show s * j + α * j = (s + α) * j by ring]
            gcongr; exact le_max_left _ _
    exact (lp.norm_mono hq hpt).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hC₂.le])

/-- **Exact inverse law:** `(-Δ)^{-α/2} ((-Δ)^{α/2} u) = u` whenever `u ∈ \mathcal{S}'_h ∩
\dot{B}^{s+α}_{p, q}` and both `s` and `s + α` satisfy the subcritical/critical-`ℓ¹` condition. -/
theorem homFracLaplacian_neg_comp (φ : ContDiffBump (0 : E)) {α s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < (Module.finrank ℝ E : ℝ) / p.toReal ∨
      s = (Module.finrank ℝ E : ℝ) / p.toReal ∧ q = 1)
    (hsa : s + α < (Module.finrank ℝ E : ℝ) / p.toReal ∨
      s + α = (Module.finrank ℝ E : ℝ) / p.toReal ∧ q = 1)
    {u : 𝓢'(E, F)} (hreal : IsHomRealized φ u) (hu : u.MemHomBesov φ (s + α) p q) :
    homFracLaplacian F φ (-α) (homFracLaplacian F φ α u) = u := by
  have huv := memHomBesov_homFracLaplacian φ hs hu
  have hreal_w : IsHomRealized φ (homFracLaplacian F φ (-α) (homFracLaplacian F φ α u)) :=
    isHomRealized_homFracLaplacian φ (by simpa [add_neg_cancel_right] using hsa)
      (by simpa [add_neg_cancel_right] using huv)
  have hblk (k : ℤ) :
      homLittlewoodPaleyBlock F φ k (homFracLaplacian F φ (-α) (homFracLaplacian F φ α u)) =
        homLittlewoodPaleyBlock F φ k u := by
    rw [homLittlewoodPaleyBlock_homFracLaplacian φ (by simpa [add_neg_cancel_right] using hsa) k
      (by simpa [add_neg_cancel_right] using huv),
      homFracLaplacianPiece_def, homLittlewoodPaleyBlock_homFracLaplacian φ hs k hu,
      homFracLaplacianPiece_neg_comp]
  ext ψ
  have hps (N : ℕ) :
      homBesovPartialSum F φ N (homFracLaplacian F φ (-α) (homFracLaplacian F φ α u)) =
        homBesovPartialSum F φ N u := by
    simp only [homBesovPartialSum_def, sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ hblk k
  exact tendsto_nhds_unique
    ((tendsto_homBesovPartialSum_of_isHomRealized hreal_w ψ).congr fun N ↦
      congrFun (congrArg DFunLike.coe (hps N)) ψ)
    (tendsto_homBesovPartialSum_of_isHomRealized hreal ψ)

/-- **Consistency at `α = 2`:** `homFracLaplacian F φ 2 u = -∑ i, ∂_{b i} (∂_{b i} u)`
for any orthonormal basis `b` of `E`, whenever `u ∈ \mathcal{S}'_h ∩ \dot{B}^{s+2}_{p, q}` with
`s < n / p` or `(s = n / p ∧ q = 1)`. -/
theorem homFracLaplacian_two_eq_neg_sum_lineDerivOp {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (φ : ContDiffBump (0 : E)) {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < (Module.finrank ℝ E : ℝ) / p.toReal ∨
      s = (Module.finrank ℝ E : ℝ) / p.toReal ∧ q = 1)
    {u : 𝓢'(E, F)} (hreal : IsHomRealized φ u) (hu : u.MemHomBesov φ (s + 2) p q) :
    homFracLaplacian F φ 2 u = -∑ i : ι, ∂_{b i} (∂_{b i} u) := by
  have hΔ : -∑ i : ι, ∂_{b i} (∂_{b i} u) =
      fourierMultiplierCLM F (fun ξ : E ↦ (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)) u := by
    rw [← laplacian_eq_sum b]
    simpa only [zero_smul, add_zero] using neg_laplacian_add_smul_eq_fourierMultiplierCLM (0 : ℝ) u
  have hpiece (j : ℤ) :
      homFracLaplacianPiece F φ 2 j u =
        homLittlewoodPaleyBlock F φ j (-∑ i : ι, ∂_{b i} (∂_{b i} u)) := by
    rw [hΔ, homFracLaplacianPiece_def, homLittlewoodPaleyBlock_apply, homLittlewoodPaleyBlock_apply,
      fourierMultiplierCLM_fourierMultiplierCLM_apply
        (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)
        (fracLapPieceSymbol φ 2 j).hasTemperateGrowth,
      fourierMultiplierCLM_fourierMultiplierCLM_apply
        (by fun_prop : (fun ξ : E ↦ (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth)
        (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)]
    congr 2; funext ξ; simp only [Pi.mul_apply]
    by_cases hξ : φ.littlewoodPaley j ξ = 0
    · rw [hξ, Complex.ofReal_zero, zero_mul, mul_zero]
    · rw [fracLapPieceSymbol_eq_of_littlewoodPaley_ne φ 2 j hξ,
        show ((2 * Real.pi * ‖ξ‖) ^ (2 : ℝ) : ℝ) = (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 by
          rw [Real.rpow_two]; ring,
        mul_comm]
  have hreal_Δ : IsHomRealized φ (-∑ i : ι, ∂_{b i} (∂_{b i} u)) := fun ψ ↦ by
    rw [hΔ]
    set M : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
      fourierMultiplierCLM F (fun ξ : E ↦ (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ))
    have hP : (fun ξ : E ↦ (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by
      fun_prop
    have hcomm (j : ℤ) : homLowFreqCutoff F φ j (M u) = M (homLowFreqCutoff F φ j u) := by
      rw [homLowFreqCutoff_apply, homLowFreqCutoff_apply,
        fourierMultiplierCLM_fourierMultiplierCLM_apply hP (hasTemperateGrowth_lowFreq' φ j),
        fourierMultiplierCLM_fourierMultiplierCLM_apply (hasTemperateGrowth_lowFreq' φ j) hP,
        show (fun ξ : E ↦ (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)) *
            (fun ξ : E ↦ (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)) =
          (fun ξ : E ↦ (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
            (fun ξ : E ↦ (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)) by
              ext ξ; simp only [Pi.mul_apply, mul_comm]]
    simp_rw [hcomm]
    have h0 : Tendsto (fun j : ℤ ↦ homLowFreqCutoff F φ j u) atBot (𝓝 0) :=
      PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 hreal
    have hcont : Tendsto (fun j : ℤ ↦ M (homLowFreqCutoff F φ j u)) atBot (𝓝 0) := by
      have ht := ((map_continuous M).tendsto 0).comp h0
      rw [map_zero] at ht
      exact ht
    exact (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1 hcont) ψ
  ext ψ
  have hps (N : ℕ) :
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N, homFracLaplacianPiece F φ 2 j u ψ =
        homBesovPartialSum F φ N (-∑ i : ι, ∂_{b i} (∂_{b i} u)) ψ := by
    rw [homBesovPartialSum_def, sum_apply, sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ congrFun (congrArg DFunLike.coe (hpiece j)) ψ
  exact tendsto_nhds_unique
    ((tendsto_homFracLaplacian_partialSum φ hs hu ψ).congr fun N ↦ hps N)
    (tendsto_homBesovPartialSum_of_isHomRealized hreal_Δ ψ)

end FracLaplacianComplete

end FracLaplacian

/-! ### Non-vacuity witnesses -/

section Witnesses

variable [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private lemma exists_schwartz_lp_homBesov_pos [Nontrivial E] [Nontrivial F]
    (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    ∃ f : 𝓢(E, F), 0 < ‖f.toLp p volume‖ ∧ (f : 𝓢'(E, F)).MemHomBesov φ s p q ∧
      0 < homBesovSeminorm φ s p q (f : 𝓢'(E, F)) := by
  obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : E)
  obtain ⟨j₀, hj₀⟩ : ∃ j : ℤ, φ.littlewoodPaley j ξ₀ ≠ 0 := by
    by_contra h; push Not at h
    exact one_ne_zero ((φ.hasSum_littlewoodPaley hξ₀).unique (by simpa only [h] using hasSum_zero))
  set ξ₁ : E := ((2 : ℝ) ^ j₀)⁻¹ • ξ₀
  have hξ₁ : ξ₁ ≠ 0 := smul_ne_zero (inv_ne_zero (zpow_ne_zero j₀ two_ne_zero)) hξ₀
  have hψ₀ : φ.littlewoodPaley 0 ξ₁ ≠ 0 := by
    simpa only [ξ₁, φ.littlewoodPaley_apply_eq_zero_apply j₀ ξ₀] using hj₀
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  have hξ₁_pos : 0 < ‖ξ₁‖ := norm_pos_iff.2 hξ₁
  let χ : ContDiffBump ξ₁ := ⟨‖ξ₁‖ / 4, ‖ξ₁‖ / 2, by positivity, by linarith⟩
  set g : 𝓢(E, F) :=
    ((χ.hasCompactSupport.comp_left Complex.ofReal_zero).smul_right).toSchwartzMap
      ((Complex.ofRealCLM.contDiff.comp χ.contDiff).smul contDiff_const)
  set f : 𝓢(E, F) := 𝓕⁻ g
  set M : ℤ → 𝓢(E, F) := fun j ↦
    SchwartzMap.fourierMultiplierCLM F (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) f
  have hblock (j : ℤ) :
      homLittlewoodPaleyBlock F φ j (f : 𝓢'(E, F)) = ((M j).toLp p volume : 𝓢'(E, F)) := by
    rw [homLittlewoodPaleyBlock_apply, fourierMultiplierCLM_toTemperedDistributionCLM_eq
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley j) f, Lp.toTemperedDistribution_toLp_eq]
  obtain ⟨a, ha, -⟩ := exists_mem_Ioc_zpow (div_pos (half_pos hξ₁_pos) φ.rOut_pos) one_lt_two
  obtain ⟨b, -, hb⟩ :=
    exists_mem_Ioc_zpow (div_pos (mul_pos (by norm_num : (0 : ℝ) < 3 / 2) hξ₁_pos) φ.rIn_pos)
      one_lt_two
  have hM_zero : ∀ j ∉ Finset.Icc a (b + 2), M j = 0 := fun j hj ↦ by
    have hsm : SchwartzMap.smulLeftCLM F (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) (𝓕 f) = 0 := by
      ext ξ
      rw [SchwartzMap.smulLeftCLM_apply_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley j),
        zero_apply, FourierTransform.fourier_fourierInv_eq]
      change (φ.littlewoodPaley j ξ : ℂ) • ((χ ξ : ℂ) • v₀) = 0
      by_cases hball : dist ξ ξ₁ < ‖ξ₁‖ / 2
      · have hlo : ‖ξ₁‖ / 2 ≤ ‖ξ‖ := by
          have := norm_sub_norm_le ξ₁ ξ; rw [← dist_eq_norm, dist_comm] at this; linarith
        have hhi : ‖ξ‖ ≤ 3 / 2 * ‖ξ₁‖ := by
          have := norm_sub_norm_le ξ ξ₁; rw [← dist_eq_norm] at this; linarith
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
        rcases hj with hja | hjb
        · have hle : (2 : ℝ) ^ j * φ.rOut ≤ ‖ξ‖ :=
            (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two hja.le)
              φ.rOut_pos.le).trans (((lt_div_iff₀ φ.rOut_pos).1 ha).le.trans hlo)
          rw [φ.littlewoodPaley_eq_zero_of_le_norm hle, Complex.ofReal_zero, zero_smul]
        · have hle : ‖ξ‖ ≤ (2 : ℝ) ^ (j - 1) * φ.rIn :=
            hhi.trans (((div_le_iff₀ φ.rIn_pos).1 hb).trans (mul_le_mul_of_nonneg_right
              (zpow_le_zpow_right₀ one_le_two (by omega)) φ.rIn_pos.le))
          rw [φ.littlewoodPaley_eq_zero_of_norm_le hle, Complex.ofReal_zero, zero_smul]
      · rw [χ.zero_of_le_dist (not_lt.1 hball), Complex.ofReal_zero, zero_smul, smul_zero]
    simp only [M, SchwartzMap.fourierMultiplierCLM_apply, hsm, FourierTransform.fourierInv_zero]
  have hmem : (f : 𝓢'(E, F)).MemHomBesov φ s p q := by
    refine memHomBesov_iff.2 ⟨fun j ↦ (M j).toLp p volume, hblock, ?_⟩
    have hfin : (Function.support (fun j : ℤ ↦ (2 : ℝ) ^ (s * j) * ‖(M j).toLp p volume‖)).Finite :=
      (Finset.Icc a (b + 2)).finite_toSet.subset fun j hj ↦ by
        by_contra hnot; apply hj; dsimp only
        rw [hM_zero j hnot, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_zero, norm_zero, mul_zero]
    exact (memℓp_zero hfin).of_exponent_ge bot_le
  have hM0_ne : M 0 ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun h : 𝓢(E, F) ↦ h ξ₁)
      (by rw [h0, FourierTransform.fourier_zero] : 𝓕 (M 0) = 0)
    simp only [M, SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley 0),
      zero_apply] at hval
    have hg0 : (𝓕 f) ξ₁ = v₀ := by
      rw [show 𝓕 f = g from FourierTransform.fourier_fourierInv_eq g]
      change (χ ξ₁ : ℂ) • v₀ = v₀
      rw [χ.one_of_mem_closedBall (mem_closedBall_self (by positivity)), Complex.ofReal_one,
        one_smul]
    rw [hg0] at hval; exact (smul_ne_zero (Complex.ofReal_ne_zero.2 hψ₀) hv₀) hval
  have htoLp_pos {h : 𝓢(E, F)} (hh : h ≠ 0) : 0 < ‖h.toLp p volume‖ :=
    norm_pos_iff.2 fun h0 ↦ hh <| by
      have he : eLpNorm (h : E → F) p volume = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).1 <| by
          rw [← eLpNorm_congr_ae (h.coeFn_toLp p volume),
            ← Lp.norm_def, h0, norm_zero]).resolve_right (h.eLpNorm_lt_top p volume).ne
      ext x
      exact congrFun ((h.continuous.ae_eq_iff_eq volume continuous_zero).1
        ((eLpNorm_eq_zero_iff (zero_lt_one.trans_le Fact.out).ne').1 he)) x
  refine ⟨f, htoLp_pos (fun hf0 ↦ hM0_ne (by simp [M, hf0])), hmem, ?_⟩
  have hle := rpow_mul_norm_block_le_homBesovSeminorm hmem (hblock 0)
  simp only [Int.cast_zero, mul_zero, Real.rpow_zero, one_mul] at hle
  exact (htoLp_pos hM0_ne).trans_le hle

/-- **Non-vacuity witness for `Lᵖ`–Besov embeddings:** when `E` and `F` are nontrivial, there is a
nonzero `f ∈ Lᵖ(E; F)` with `(f : 𝓢'(E, F)) ∈ \dot{B}^0_{p, q}` and positive seminorm. -/
theorem exists_lp_and_homBesov_pos [Nontrivial E] [Nontrivial F]
    (φ : ContDiffBump (0 : E)) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    ∃ f : Lp F p (volume : Measure E), 0 < ‖f‖ ∧
      (f : 𝓢'(E, F)).MemHomBesov φ 0 p q ∧ 0 < homBesovSeminorm φ 0 p q (f : 𝓢'(E, F)) := by
  obtain ⟨f, hf_pos, hmem, hsem⟩ := exists_schwartz_lp_homBesov_pos (F := F) φ 0 p q
  exact ⟨f.toLp p volume, hf_pos, by simpa [Lp.toTemperedDistribution_toLp_eq] using hmem,
    by simpa [Lp.toTemperedDistribution_toLp_eq] using hsem⟩

/-- **Non-vacuity witness for `homFracLaplacian`:** when `E` and `F` are nontrivial and
`s < n / p` (or `s = n / p ∧ q = 1`), there exists `u ∈ \mathcal{S}'_h ∩ \dot{B}^{s+α}_{p, q}`
with `0 < homBesovSeminorm φ s p q (homFracLaplacian F φ α u)` (in particular
`homFracLaplacian F φ α u ≠ 0`). -/
theorem exists_homFracLaplacian_pos [Nontrivial E] [Nontrivial F]
    (φ : ContDiffBump (0 : E)) (α s : ℝ) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < (Module.finrank ℝ E : ℝ) / p.toReal ∨
      s = (Module.finrank ℝ E : ℝ) / p.toReal ∧ q = 1) :
    ∃ u : 𝓢'(E, F), IsHomRealized φ u ∧ u.MemHomBesov φ (s + α) p q ∧
      0 < homBesovSeminorm φ s p q (homFracLaplacian F φ α u) := by
  obtain ⟨f, _, hmem, hsem⟩ := exists_schwartz_lp_homBesov_pos (F := F) φ (s + α) p q
  obtain ⟨C₁, _, hC₁_pos, _, heq⟩ :=
    exists_homBesovSeminorm_homFracLaplacian_equiv (E := E) (F := F) φ α s hs
  have hreal : IsHomRealized φ (f : 𝓢'(E, F)) := by
    rw [← Lp.toTemperedDistribution_toLp_eq (p := 2) (μ := volume) f]
    exact IsHomRealized.of_lp (φ := φ) ENNReal.ofNat_ne_top (f.toLp 2 volume)
  exact ⟨(f : 𝓢'(E, F)), hreal, hmem, lt_of_lt_of_le (mul_pos hC₁_pos hsem) (heq hmem).1⟩

end Witnesses

end TemperedDistribution
