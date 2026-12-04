/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FractionalSobolev.CrossStackInterop.GagliardoFourierEquiv
public import TauCeti.Analysis.Fourier.L2Multiplier
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic

import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Littlewood--Paley Dyadic Blocks, Gagliardo--Bernstein Bounds, and `B^s_{2,2}` Equivalence

This module bridges the Littlewood--Paley dyadic decompositions in `TauCeti` (smooth homogeneous
pieces `ContDiffBump.littlewoodPaleyPiece`, inhomogeneous Schwartz multipliers, `L²` Fourier
multipliers, square-function inequalities, and the Besov space `TauCeti.BesovSpace`) with the
Gagliardo--Slobodeckij seminorms and `PaperLib.RealFracSobolev` spaces from
`PaperLib.Analysis.FractionalSobolev`. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.FractionalSobolev.lpBlockOfPiece`: frequency-localized `L²` function
  `𝓕⁻ ((φ.littlewoodPaleyPiece hm j).toLp 2)`.
* `PaperLib.FractionalSobolev.dyadicBlock`: inhomogeneous Littlewood--Paley block
  `Δ_j : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ)`.
* `PaperLib.FractionalSobolev.dyadicSymbolLp` and `PaperLib.FractionalSobolev.dyadicBlockLp`:
  `L^∞` dyadic symbol and `L²` Fourier multiplier `Δ_j : L²(E; ℂ) →L[ℂ] L²(E; ℂ)`.
* `PaperLib.FractionalSobolev.dyadicBesovH2NormSq` and
  `PaperLib.FractionalSobolev.dyadicBesovH2NormSqSchwartz`: squared inhomogeneous dyadic
  `B^s_{2,2}` norm `∑' j, 2^{2sj} ‖Δ_j v‖_{L^2}^2`.

## Main results

* `PaperLib.FractionalSobolev.littlewoodPaleyPiece_gagliardo_bernstein`: two-sided
  Gagliardo--Bernstein inequalities for `lpBlockOfPiece φ hm j`.
* `PaperLib.FractionalSobolev.dyadicBlock_gagliardo_bernstein` and
  `PaperLib.FractionalSobolev.dyadicBlockLp_gagliardo_bernstein`: frequency-localized
  Gagliardo--Bernstein upper (`j = 0`) and two-sided (`j + 1`) estimates for inhomogeneous dyadic
  blocks.
* `PaperLib.FractionalSobolev.exists_eLpNorm_dyadicBlockLp_sqFun_equiv` and
  `PaperLib.FractionalSobolev.dyadicBlockLp_l2_sq_equiv`: `L^p` (`1 < p < ∞`) and `L^2`
  Littlewood--Paley square-function norm equivalences for `dyadicBlockLp`.
* `PaperLib.FractionalSobolev.exists_dyadicWeight_equiv_one_add_rpow`: pointwise equivalence
  between `∑' j, 2^{2sj} ψ_j(ξ)^2` and `1 + (2π‖ξ‖)^{2s}`.
* `PaperLib.FractionalSobolev.dyadicBesovH2_norm_equiv_fractional`,
  `PaperLib.FractionalSobolev.dyadicBesovH2_norm_equiv_realFracSobolev`, and
  `PaperLib.FractionalSobolev.dyadicBesovH2_norm_equiv_besovSpace`: two-sided norm equivalences
  linking the dyadic `B^s_{2,2}` norm, `TauCeti.BesovSpace ℂ φ s 2 2`,
  `PaperLib.RealFracSobolev E s`, and the Gagliardo norm `‖v‖_{L^2}^2 + [v]_{H^s}^2`.

## References

* H. Bahouri, J.-Y. Chemin, and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften, Vol. 343, Springer, Berlin, 2011.
  `doi:10.1007/978-3-642-16830-7`.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics, Vol. 250,
  Springer, New York, 2014. `doi:10.1007/978-1-4939-1230-8`.
* G. Leoni, *A First Course in Fractional Sobolev Spaces*, Graduate Studies in Mathematics,
  Vol. 229, American Mathematical Society, Providence, RI, 2023. `doi:10.1090/gsm/229`.
* T. Runst and W. Sickel, *Sobolev Spaces of Fractional Order, Nemytskij Operators, and Nonlinear
  Partial Differential Equations*, De Gruyter, Berlin, 1996. `doi:10.1515/9783110812411`.
* H. Triebel, *Theory of Function Spaces*, Monographs in Mathematics, Vol. 78, Birkhäuser, Basel,
  1983. `doi:10.1007/978-3-0346-0416-1`.
-/

public section

noncomputable section

namespace PaperLib.FractionalSobolev

open Filter _root_.FractionalSobolev MeasureTheory Metric Set TauCeti.RealFracSobolev
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real SchwartzMap Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Private `L^2` Fourier and Integrability Helpers -/

section PrivateHelpers

private theorem norm_sq_eq_integral_norm_sq (f : Lp ℂ 2 (volume : Measure E)) :
    ‖f‖ ^ 2 = ∫ ξ : E, ‖f ξ‖ ^ 2 := by
  have hre : (⟪f, f⟫_ℂ).re = ‖f‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f]
    norm_cast
  rw [← hre, L2.inner_def]
  have h1 : ∫ ξ : E, ⟪f ξ, f ξ⟫_ℂ = ∫ ξ : E, ((‖f ξ‖ ^ 2 : ℝ) : ℂ) := by
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f ξ)]
    norm_cast
  rw [h1, integral_complex_ofReal, Complex.ofReal_re]

private theorem lintegral_enorm_sq_eq_ofReal_norm_sq (f : Lp ℂ 2 (volume : Measure E)) :
    (∫⁻ ξ : E, ‖f ξ‖ₑ ^ 2) = ENNReal.ofReal (‖f‖ ^ 2) := by
  have hint : Integrable (fun ξ : E ↦ ‖f ξ‖ ^ 2) volume := (Lp.memLp f).norm.integrable_sq
  rw [norm_sq_eq_integral_norm_sq f,
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun ξ ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem lintegral_enorm_fourier_sq (v : Lp ℂ 2 (volume : Measure E)) :
    (∫⁻ ξ : E, ‖(𝓕 v) ξ‖ₑ ^ 2) = ENNReal.ofReal (‖v‖ ^ 2) := by
  rw [lintegral_enorm_sq_eq_ofReal_norm_sq, Lp.norm_fourier_eq]

private theorem gagliardo_bernstein_of_fourier_annulus [Nontrivial E] {s a b : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {v : Lp ℂ 2 (volume : Measure E)}
    (hsupp : ∀ᵐ ξ : E ∂volume, (𝓕 v) ξ ≠ 0 → a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b) :
    gagliardoConstReal E s * (2 * π * a) ^ (2 * s) * ‖v‖ ^ 2 ≤ gagliardoSeminormSqC s v ∧
      gagliardoSeminormSqC s v ≤ gagliardoConstReal E s * (2 * π * b) ^ (2 * s) * ‖v‖ ^ 2 := by
  have hF_norm := lintegral_enorm_fourier_sq v
  have hlo_lint :
      ENNReal.ofReal ((2 * π * a) ^ (2 * s)) * ENNReal.ofReal (‖v‖ ^ 2) ≤
        ∫⁻ ξ : E, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖(𝓕 v) ξ‖ₑ ^ 2 := by
    rw [← hF_norm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (hsupp.mono fun ξ hξ ↦ ?_)
    by_cases hv : (𝓕 v) ξ = 0
    · simp [hv]
    · have hle : a ≤ ‖ξ‖ := (hξ hv).1
      refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
      exact Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos]) (by linarith)
  have hhi_lint :
      (∫⁻ ξ : E, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖(𝓕 v) ξ‖ₑ ^ 2) ≤
        ENNReal.ofReal ((2 * π * b) ^ (2 * s)) * ENNReal.ofReal (‖v‖ ^ 2) := by
    rw [← hF_norm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (hsupp.mono fun ξ hξ ↦ ?_)
    by_cases hv : (𝓕 v) ξ = 0
    · simp [hv]
    · have hle : ‖ξ‖ ≤ b := (hξ hv).2
      refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
      exact Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos]) (by linarith)
  have hfin_int :
      (∫⁻ ξ : E, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖(𝓕 v) ξ‖ₑ ^ 2) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hhi_lint
  have hfin_gag : gagliardoLIntegralC s v ≠ ⊤ := by
    rw [gagliardoLIntegralC_eq_mul_fourier hs₀ hs₁ v]
    exact ENNReal.mul_ne_top (gagliardoConst_ne_top hs₀ hs₁) hfin_int
  have hlo_e :
      gagliardoConst E s * (ENNReal.ofReal ((2 * π * a) ^ (2 * s)) * ENNReal.ofReal (‖v‖ ^ 2)) ≤
        gagliardoLIntegralC s v := by
    rw [gagliardoLIntegralC_eq_mul_fourier hs₀ hs₁ v]
    exact mul_le_mul_of_nonneg_left hlo_lint zero_le
  have hhi_e :
      gagliardoLIntegralC s v ≤
        gagliardoConst E s * (ENNReal.ofReal ((2 * π * b) ^ (2 * s)) * ENNReal.ofReal (‖v‖ ^ 2))
          := by
    rw [gagliardoLIntegralC_eq_mul_fourier hs₀ hs₁ v]
    exact mul_le_mul_of_nonneg_left hhi_lint zero_le
  constructor
  · have h1 := ENNReal.toReal_mono hfin_gag hlo_e
    rw [← gagliardoSeminormSqC_def, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ← gagliardoConstReal_def, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (sq_nonneg _), ← mul_assoc] at h1
    exact h1
  · have htop :
        gagliardoConst E s *
            (ENNReal.ofReal ((2 * π * b) ^ (2 * s)) * ENNReal.ofReal (‖v‖ ^ 2)) ≠ ⊤ :=
      ENNReal.mul_ne_top (gagliardoConst_ne_top hs₀ hs₁)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    have h2 := ENNReal.toReal_mono htop hhi_e
    rw [← gagliardoSeminormSqC_def, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ← gagliardoConstReal_def, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (sq_nonneg _), ← mul_assoc] at h2
    exact h2

private theorem memLp_ofReal_inhomogeneousLittlewoodPaley (φ : ContDiffBump (0 : E)) (j : ℕ) :
    MemLp (fun ξ : E ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) ∞ volume := by
  refine memLp_top_of_bound
    ((Complex.continuous_ofReal.comp
      (φ.contDiff_inhomogeneousLittlewoodPaley (n := 0) j).continuous).aestronglyMeasurable)
    1 (.of_forall fun ξ ↦ ?_)
  simpa [Complex.norm_real] using φ.abs_inhomogeneousLittlewoodPaley_le_one j ξ

private theorem gagliardoLIntegralC_schwartz_ne_top [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (f : 𝓢(E, ℂ)) :
    gagliardoLIntegralC s (f.toLp 2) ≠ ⊤ := by
  set v : Lp ℂ 2 (volume : Measure E) := f.toLp 2
  rw [gagliardoLIntegralC_eq_mul_fourier hs₀ hs₁ v]
  refine ENNReal.mul_ne_top (gagliardoConst_ne_top hs₀ hs₁) ?_
  set g : 𝓢(E, ℂ) := 𝓕 f
  set M : ℝ := SchwartzMap.seminorm ℝ 0 0 g
  have hM : ∀ ξ : E, ‖g ξ‖ ≤ M := SchwartzMap.norm_le_seminorm ℝ g
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  have hint0 : Integrable (fun ξ : E ↦ ‖g ξ‖) volume := g.integrable.norm
  have hint2 : Integrable (fun ξ : E ↦ ‖ξ‖ ^ 2 * ‖g ξ‖) volume := g.integrable_pow_mul volume 2
  have hint_dom : Integrable
      (fun ξ : E ↦ (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) * (M * ‖g ξ‖)) volume := by
    have h1 : Integrable (fun ξ : E ↦ M * ‖g ξ‖) volume := hint0.const_mul M
    have h2 : Integrable (fun ξ : E ↦ ((2 * π) ^ 2 * M) * (‖ξ‖ ^ 2 * ‖g ξ‖)) volume :=
      hint2.const_mul ((2 * π) ^ 2 * M)
    refine (h1.add h2).congr (.of_forall fun ξ ↦ ?_)
    simp only [Pi.add_apply]
    ring
  have hbound :
      (∫⁻ ξ : E, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖(𝓕 v) ξ‖ₑ ^ 2) ≤
        ∫⁻ ξ : E, ENNReal.ofReal ((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) * (M * ‖g ξ‖)) := by
    refine lintegral_mono_ae ?_
    filter_upwards [SchwartzMap.toLp_fourier_eq f ▸ g.coeFn_toLp 2 volume] with ξ hξ
    rw [hξ, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrpow : (2 * π * ‖ξ‖) ^ (2 * s) ≤ 1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by
      by_cases hle : 2 * π * ‖ξ‖ ≤ 1
      · calc (2 * π * ‖ξ‖) ^ (2 * s) ≤ 1 ^ (2 * s) :=
              Real.rpow_le_rpow (by positivity) hle (by linarith)
          _ = 1 := Real.one_rpow _
          _ ≤ 1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2 := le_add_of_nonneg_right (by positivity)
      · push Not at hle
        calc (2 * π * ‖ξ‖) ^ (2 * s) ≤ (2 * π * ‖ξ‖) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hle.le (by linarith)
          _ = (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by rw [Real.rpow_two]; ring
          _ ≤ 1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by linarith
    have hgn : ‖g ξ‖ ^ 2 ≤ M * ‖g ξ‖ := by
      have hle_M : ‖g ξ‖ ≤ M := hM ξ
      nlinarith [norm_nonneg (g ξ)]
    exact mul_le_mul hrpow hgn (sq_nonneg _) (by positivity)
  have hfin_dom :
      (∫⁻ ξ : E, ENNReal.ofReal ((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) * (M * ‖g ξ‖))) ≠ ⊤ := by
    have hnn : ∀ ξ : E, 0 ≤ (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) * (M * ‖g ξ‖) := fun ξ ↦
      mul_nonneg (by positivity) (mul_nonneg hM_nn (norm_nonneg _))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_dom (.of_forall hnn)]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top hfin_dom hbound

end PrivateHelpers

/-! ### Frequency-Localized Dyadic Blocks and Gagliardo--Bernstein Inequalities -/

section DyadicBlocks

/-- Frequency-localized `L²` block associated with a homogeneous Littlewood--Paley piece
`φ.littlewoodPaleyPiece hm j`: `lpBlockOfPiece φ hm j = 𝓕⁻ ((φ.littlewoodPaleyPiece hm j).toLp 2)`.
-/
def lpBlockOfPiece (φ : ContDiffBump (0 : E)) {m : E → ℂ} (hm : ContDiffOn ℝ (⊤ : ℕ∞) m {0}ᶜ)
    (j : ℤ) : Lp ℂ 2 (volume : Measure E) :=
  𝓕⁻ ((φ.littlewoodPaleyPiece hm j).toLp 2)

/-- Definitional formula for `lpBlockOfPiece`. -/
theorem lpBlockOfPiece_def (φ : ContDiffBump (0 : E)) {m : E → ℂ}
    (hm : ContDiffOn ℝ (⊤ : ℕ∞) m {0}ᶜ) (j : ℤ) :
    lpBlockOfPiece φ hm j = 𝓕⁻ ((φ.littlewoodPaleyPiece hm j).toLp 2) := by
  rfl

/-- The `L²` Fourier transform of `lpBlockOfPiece φ hm j` recovers the dyadic piece. -/
@[simp]
theorem fourier_lpBlockOfPiece (φ : ContDiffBump (0 : E)) {m : E → ℂ}
    (hm : ContDiffOn ℝ (⊤ : ℕ∞) m {0}ᶜ) (j : ℤ) :
    𝓕 (lpBlockOfPiece φ hm j) = (φ.littlewoodPaleyPiece hm j).toLp 2 := by
  rw [lpBlockOfPiece_def]
  exact FourierTransform.fourier_fourierInv_eq _

/-- Plancherel norm identity for `lpBlockOfPiece`. -/
@[simp]
theorem norm_lpBlockOfPiece_eq (φ : ContDiffBump (0 : E)) {m : E → ℂ}
    (hm : ContDiffOn ℝ (⊤ : ℕ∞) m {0}ᶜ) (j : ℤ) :
    ‖lpBlockOfPiece φ hm j‖ = ‖(φ.littlewoodPaleyPiece hm j).toLp 2‖ := by
  rw [← Lp.norm_fourier_eq, fourier_lpBlockOfPiece]

/-- Inhomogeneous Littlewood--Paley dyadic block operator on Schwartz space `𝓢(E, ℂ)`. -/
def dyadicBlock (φ : ContDiffBump (0 : E)) (j : ℕ) : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ))

/-- Definitional formula for `dyadicBlock`. -/
theorem dyadicBlock_def (φ : ContDiffBump (0 : E)) (j : ℕ) :
    dyadicBlock φ j =
      SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) := by
  rfl

/-- Frequency-space action of `dyadicBlock`:
`𝓕 (dyadicBlock φ j f) ξ = φ.inhomogeneousLittlewoodPaley j ξ * 𝓕 f ξ`. -/
theorem fourier_dyadicBlock_apply (φ : ContDiffBump (0 : E)) (j : ℕ) (f : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (dyadicBlock φ j f) ξ = (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) * 𝓕 f ξ := by
  rw [dyadicBlock_def, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j),
    smul_eq_mul]

/-- Littlewood--Paley reconstruction on Schwartz space: `∑_{j < N} Δ_j f → f` in `𝓢(E, ℂ)`. -/
theorem tendsto_sum_dyadicBlock (φ : ContDiffBump (0 : E)) (f : 𝓢(E, ℂ)) :
    Tendsto (fun N ↦ ∑ j ∈ Finset.range N, dyadicBlock φ j f) atTop (𝓝 f) := by
  simpa only [dyadicBlock_def] using
    SchwartzMap.tendsto_sum_fourierMultiplierCLM_inhomogeneousLittlewoodPaley (F := ℂ) φ f

/-- The `j`-th inhomogeneous Littlewood--Paley symbol as an element of `L^∞(E; ℂ)`. -/
def dyadicSymbolLp (φ : ContDiffBump (0 : E)) (j : ℕ) : Lp ℂ ∞ (volume : Measure E) :=
  (memLp_ofReal_inhomogeneousLittlewoodPaley φ j).toLp _

/-- Almost-everywhere evaluation of `dyadicSymbolLp`. -/
theorem dyadicSymbolLp_ae (φ : ContDiffBump (0 : E)) (j : ℕ) :
    dyadicSymbolLp φ j =ᵐ[volume] fun ξ : E ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) :=
  (memLp_ofReal_inhomogeneousLittlewoodPaley φ j).coeFn_toLp

/-- Inhomogeneous Littlewood--Paley dyadic block operator on `L²(E; ℂ)`. -/
def dyadicBlockLp (φ : ContDiffBump (0 : E)) (j : ℕ) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  MeasureTheory.Lp.fourierMultiplierCLM ℂ (dyadicSymbolLp φ j)

/-- Definitional formula for `dyadicBlockLp`. -/
theorem dyadicBlockLp_def (φ : ContDiffBump (0 : E)) (j : ℕ) :
    dyadicBlockLp φ j = MeasureTheory.Lp.fourierMultiplierCLM ℂ (dyadicSymbolLp φ j) := by
  rfl

/-- Almost-everywhere frequency-space characterization of `dyadicBlockLp`. -/
theorem fourier_dyadicBlockLp_ae (φ : ContDiffBump (0 : E)) (j : ℕ)
    (v : Lp ℂ 2 (volume : Measure E)) :
    (𝓕 (dyadicBlockLp φ j v) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) * (𝓕 v) ξ := by
  rw [dyadicBlockLp_def, Lp.fourier_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (dyadicSymbolLp φ j) (𝓕 v),
    dyadicSymbolLp_ae φ j] with ξ h1 h2
  rw [h1, Pi.smul_apply', h2, smul_eq_mul]

/-- Compatibility of `dyadicBlockLp` and `dyadicBlock` on Schwartz functions. -/
@[simp]
theorem dyadicBlockLp_toLp (φ : ContDiffBump (0 : E)) (j : ℕ) (f : 𝓢(E, ℂ)) :
    dyadicBlockLp φ j (f.toLp 2) = (dyadicBlock φ j f).toLp 2 := by
  rw [dyadicBlockLp_def, dyadicBlock_def, dyadicSymbolLp]
  exact SchwartzMap.toLp_fourierMultiplierCLM_eq
    (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j)
    (memLp_ofReal_inhomogeneousLittlewoodPaley φ j) f

/-- Plancherel energy formula for a single `L²` dyadic block. -/
theorem norm_dyadicBlockLp_sq_eq_integral (φ : ContDiffBump (0 : E)) (j : ℕ)
    (v : Lp ℂ 2 (volume : Measure E)) :
    ‖dyadicBlockLp φ j v‖ ^ 2 =
      ∫ ξ : E, (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 * ‖(𝓕 v) ξ‖ ^ 2 := by
  rw [← Lp.norm_fourier_eq (dyadicBlockLp φ j v), norm_sq_eq_integral_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [fourier_dyadicBlockLp_ae φ j v] with ξ hξ
  rw [hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- **Gagliardo--Bernstein inequality for homogeneous Littlewood--Paley pieces**: for
`[Nontrivial E]`, `0 < s < 1`, `φ : ContDiffBump (0 : E)`, `hm : ContDiffOn ℝ ∞ m {0}ᶜ`, and
`j : ℤ`, the squared Gagliardo seminorm of `v = lpBlockOfPiece φ hm j` satisfies two-sided
frequency-localized bounds with radii `2^{j-1} φ.rIn` and `2^j φ.rOut`. -/
theorem littlewoodPaleyPiece_gagliardo_bernstein [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (φ : ContDiffBump (0 : E)) {m : E → ℂ}
    (hm : ContDiffOn ℝ (⊤ : ℕ∞) m {0}ᶜ) (j : ℤ) :
    let v := lpBlockOfPiece φ hm j
    gagliardoConstReal E s * (2 * π * (2 ^ (j - 1) * φ.rIn)) ^ (2 * s) * ‖v‖ ^ 2 ≤
        gagliardoSeminormSqC s v ∧
      gagliardoSeminormSqC s v ≤
        gagliardoConstReal E s * (2 * π * (2 ^ j * φ.rOut)) ^ (2 * s) * ‖v‖ ^ 2 := by
  intro v
  have ha : 0 ≤ (2 : ℝ) ^ (j - 1) * φ.rIn := mul_nonneg (zpow_nonneg (by norm_num) _) φ.rIn_pos.le
  have hb : 0 ≤ (2 : ℝ) ^ j * φ.rOut := mul_nonneg (zpow_nonneg (by norm_num) _) φ.rOut_pos.le
  refine gagliardo_bernstein_of_fourier_annulus hs₀ hs₁ ha hb (v := v) ?_
  filter_upwards [fourier_lpBlockOfPiece φ hm j ▸
    (φ.littlewoodPaleyPiece hm j).coeFn_toLp 2 volume] with ξ hξ hne
  have hpiece : (φ.littlewoodPaleyPiece hm j) ξ ≠ 0 := by rwa [← hξ]
  have hmem : ξ ∈ tsupport (φ.littlewoodPaleyPiece hm j) := subset_closure hpiece
  exact φ.tsupport_littlewoodPaleyPiece_subset hm j hmem

/-- Low-frequency Gagliardo--Bernstein upper bound for the `j = 0` inhomogeneous `L²` dyadic block.
-/
theorem dyadicBlockLp_zero_gagliardo_bernstein [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (φ : ContDiffBump (0 : E)) (v : Lp ℂ 2 (volume : Measure E)) :
    gagliardoSeminormSqC s (dyadicBlockLp φ 0 v) ≤
      gagliardoConstReal E s * (2 * π * φ.rOut) ^ (2 * s) * ‖dyadicBlockLp φ 0 v‖ ^ 2 := by
  refine (gagliardo_bernstein_of_fourier_annulus hs₀ hs₁ le_rfl φ.rOut_pos.le
    (v := dyadicBlockLp φ 0 v) ?_).2
  filter_upwards [fourier_dyadicBlockLp_ae φ 0 v] with ξ hξ hne
  refine ⟨norm_nonneg ξ, ?_⟩
  by_contra hgt
  push Not at hgt
  have h0 : φ.inhomogeneousLittlewoodPaley 0 ξ = 0 :=
    φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm (by simpa using hgt.le)
  exact hne (by rw [hξ, h0, Complex.ofReal_zero, zero_mul])

/-- Two-sided Gagliardo--Bernstein inequality for the `(j + 1)`-th inhomogeneous `L²` dyadic block.
-/
theorem dyadicBlockLp_succ_gagliardo_bernstein [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (φ : ContDiffBump (0 : E)) (j : ℕ)
    (v : Lp ℂ 2 (volume : Measure E)) :
    gagliardoConstReal E s * (2 * π * (2 ^ j * φ.rIn)) ^ (2 * s) *
        ‖dyadicBlockLp φ (j + 1) v‖ ^ 2 ≤ gagliardoSeminormSqC s (dyadicBlockLp φ (j + 1) v) ∧
      gagliardoSeminormSqC s (dyadicBlockLp φ (j + 1) v) ≤
        gagliardoConstReal E s * (2 * π * (2 ^ (j + 1) * φ.rOut)) ^ (2 * s) *
          ‖dyadicBlockLp φ (j + 1) v‖ ^ 2 := by
  have ha : 0 ≤ (2 : ℝ) ^ j * φ.rIn := mul_nonneg (pow_nonneg (by norm_num) _) φ.rIn_pos.le
  have hb : 0 ≤ (2 : ℝ) ^ (j + 1) * φ.rOut :=
    mul_nonneg (pow_nonneg (by norm_num) _) φ.rOut_pos.le
  refine gagliardo_bernstein_of_fourier_annulus hs₀ hs₁ ha hb (v := dyadicBlockLp φ (j + 1) v) ?_
  filter_upwards [fourier_dyadicBlockLp_ae φ (j + 1) v] with ξ hξ hne
  have hpsi : φ.inhomogeneousLittlewoodPaley (j + 1) ξ ≠ 0 := by
    intro h0
    exact hne (by rw [hξ, h0, Complex.ofReal_zero, zero_mul])
  exact φ.tsupport_inhomogeneousLittlewoodPaley_succ_subset j (subset_closure hpsi)

/-- Combined Gagliardo--Bernstein inequalities for inhomogeneous `L²` dyadic blocks: upper bound at
`j = 0` and two-sided annulus bounds at `j + 1`. -/
theorem dyadicBlockLp_gagliardo_bernstein [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (φ : ContDiffBump (0 : E)) (v : Lp ℂ 2 (volume : Measure E)) :
    gagliardoSeminormSqC s (dyadicBlockLp φ 0 v) ≤
        gagliardoConstReal E s * (2 * π * φ.rOut) ^ (2 * s) * ‖dyadicBlockLp φ 0 v‖ ^ 2 ∧
      ∀ j : ℕ,
        gagliardoConstReal E s * (2 * π * (2 ^ j * φ.rIn)) ^ (2 * s) *
            ‖dyadicBlockLp φ (j + 1) v‖ ^ 2 ≤
          gagliardoSeminormSqC s (dyadicBlockLp φ (j + 1) v) ∧
        gagliardoSeminormSqC s (dyadicBlockLp φ (j + 1) v) ≤
          gagliardoConstReal E s * (2 * π * (2 ^ (j + 1) * φ.rOut)) ^ (2 * s) *
            ‖dyadicBlockLp φ (j + 1) v‖ ^ 2 :=
  ⟨dyadicBlockLp_zero_gagliardo_bernstein hs₀ hs₁ φ v,
    fun j ↦ dyadicBlockLp_succ_gagliardo_bernstein hs₀ hs₁ φ j v⟩

/-- Low-frequency Gagliardo--Bernstein upper bound for `dyadicBlock φ 0 f` on Schwartz functions. -/
theorem dyadicBlock_zero_gagliardo_bernstein [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (φ : ContDiffBump (0 : E)) (f : 𝓢(E, ℂ)) :
    gagliardoSeminormSqC s ((dyadicBlock φ 0 f).toLp 2) ≤
      gagliardoConstReal E s * (2 * π * φ.rOut) ^ (2 * s) * ‖(dyadicBlock φ 0 f).toLp 2‖ ^ 2 := by
  rw [← dyadicBlockLp_toLp]
  exact dyadicBlockLp_zero_gagliardo_bernstein hs₀ hs₁ φ (f.toLp 2)

/-- Two-sided Gagliardo--Bernstein inequality for `dyadicBlock φ (j + 1) f` on Schwartz functions.
-/
theorem dyadicBlock_succ_gagliardo_bernstein [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (φ : ContDiffBump (0 : E)) (j : ℕ) (f : 𝓢(E, ℂ)) :
    gagliardoConstReal E s * (2 * π * (2 ^ j * φ.rIn)) ^ (2 * s) *
        ‖(dyadicBlock φ (j + 1) f).toLp 2‖ ^ 2 ≤
      gagliardoSeminormSqC s ((dyadicBlock φ (j + 1) f).toLp 2) ∧
    gagliardoSeminormSqC s ((dyadicBlock φ (j + 1) f).toLp 2) ≤
      gagliardoConstReal E s * (2 * π * (2 ^ (j + 1) * φ.rOut)) ^ (2 * s) *
        ‖(dyadicBlock φ (j + 1) f).toLp 2‖ ^ 2 := by
  have h := dyadicBlockLp_succ_gagliardo_bernstein hs₀ hs₁ φ j (f.toLp 2)
  rwa [dyadicBlockLp_toLp] at h

/-- Combined Gagliardo--Bernstein inequalities for inhomogeneous Schwartz dyadic blocks: upper
bound at `j = 0` and two-sided annulus bounds at `j + 1`. -/
theorem dyadicBlock_gagliardo_bernstein [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (φ : ContDiffBump (0 : E)) (f : 𝓢(E, ℂ)) :
    gagliardoSeminormSqC s ((dyadicBlock φ 0 f).toLp 2) ≤
        gagliardoConstReal E s * (2 * π * φ.rOut) ^ (2 * s) * ‖(dyadicBlock φ 0 f).toLp 2‖ ^ 2 ∧
      ∀ j : ℕ,
        gagliardoConstReal E s * (2 * π * (2 ^ j * φ.rIn)) ^ (2 * s) *
            ‖(dyadicBlock φ (j + 1) f).toLp 2‖ ^ 2 ≤
          gagliardoSeminormSqC s ((dyadicBlock φ (j + 1) f).toLp 2) ∧
        gagliardoSeminormSqC s ((dyadicBlock φ (j + 1) f).toLp 2) ≤
          gagliardoConstReal E s * (2 * π * (2 ^ (j + 1) * φ.rOut)) ^ (2 * s) *
            ‖(dyadicBlock φ (j + 1) f).toLp 2‖ ^ 2 :=
  ⟨dyadicBlock_zero_gagliardo_bernstein hs₀ hs₁ φ f,
    fun j ↦ dyadicBlock_succ_gagliardo_bernstein hs₀ hs₁ φ j f⟩

/-- **Littlewood--Paley `L^p` square-function equivalence** (`1 < p < ∞`) specialized to
`dyadicBlockLp`, bridging directly to `TauCeti.Analysis.Fourier.LittlewoodPaley`. -/
theorem exists_eLpNorm_dyadicBlockLp_sqFun_equiv [Nontrivial E] (φ : ContDiffBump (0 : E))
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C₁ C₂ : ℝ≥0, ∀ v : Lp ℂ 2 (volume : Measure E),
      eLpNorm v p volume ≤
          C₁ * eLpNorm (fun x ↦ (∑' j, ‖dyadicBlockLp φ j v x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ∧
        eLpNorm (fun x ↦ (∑' j, ‖dyadicBlockLp φ j v x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
          C₂ * eLpNorm v p volume := by
  obtain ⟨C₁, hC₁⟩ :=
    TauCeti.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow (F := ℂ) φ hp
      hp_top
  obtain ⟨C₂, hC₂⟩ :=
    TauCeti.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow_le (F := ℂ) φ hp hp_top
  refine ⟨C₁, C₂, fun v ↦ ?_⟩
  exact ⟨hC₁ (dyadicSymbolLp φ) (dyadicSymbolLp_ae φ) v,
    hC₂ (dyadicSymbolLp φ) (dyadicSymbolLp_ae φ) v⟩

end DyadicBlocks

/-! ### Pointwise Dyadic Frequency Weights and `B^s_{2,2}` Equivalence -/

section DyadicBesov

/-- Squared inhomogeneous dyadic `B^s_{2,2}` norm on `L²(E; ℂ)`:
`dyadicBesovH2NormSq φ s v = ∑' j : ℕ, 2^{2sj} ‖dyadicBlockLp φ j v‖²`. -/
def dyadicBesovH2NormSq (φ : ContDiffBump (0 : E)) (s : ℝ)
    (v : Lp ℂ 2 (volume : Measure E)) : ℝ :=
  ∑' j : ℕ, (2 : ℝ) ^ (2 * s * j) * ‖dyadicBlockLp φ j v‖ ^ 2

/-- Definitional formula for `dyadicBesovH2NormSq`. -/
theorem dyadicBesovH2NormSq_def (φ : ContDiffBump (0 : E)) (s : ℝ)
    (v : Lp ℂ 2 (volume : Measure E)) :
    dyadicBesovH2NormSq φ s v = ∑' j : ℕ, (2 : ℝ) ^ (2 * s * j) * ‖dyadicBlockLp φ j v‖ ^ 2 := by
  rfl

/-- Nonnegativity of `dyadicBesovH2NormSq`. -/
theorem dyadicBesovH2NormSq_nonneg (φ : ContDiffBump (0 : E)) (s : ℝ)
    (v : Lp ℂ 2 (volume : Measure E)) :
    0 ≤ dyadicBesovH2NormSq φ s v :=
  tsum_nonneg fun _ ↦ by positivity

/-- Vanishing of `dyadicBesovH2NormSq` at `0`. -/
@[simp]
theorem dyadicBesovH2NormSq_zero (φ : ContDiffBump (0 : E)) (s : ℝ) :
    dyadicBesovH2NormSq φ s (0 : Lp ℂ 2 (volume : Measure E)) = 0 := by
  simp [dyadicBesovH2NormSq_def]

/-- Negation invariance of `dyadicBesovH2NormSq`. -/
@[simp]
theorem dyadicBesovH2NormSq_neg (φ : ContDiffBump (0 : E)) (s : ℝ)
    (v : Lp ℂ 2 (volume : Measure E)) :
    dyadicBesovH2NormSq φ s (-v) = dyadicBesovH2NormSq φ s v := by
  simp [dyadicBesovH2NormSq_def]

/-- Quadratic scaling of `dyadicBesovH2NormSq`. -/
@[simp]
theorem dyadicBesovH2NormSq_smul (φ : ContDiffBump (0 : E)) (s : ℝ)
    (c : ℂ) (v : Lp ℂ 2 (volume : Measure E)) :
    dyadicBesovH2NormSq φ s (c • v) = ‖c‖ ^ 2 * dyadicBesovH2NormSq φ s v := by
  rw [dyadicBesovH2NormSq_def, dyadicBesovH2NormSq_def, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [map_smul, norm_smul, mul_pow]
  ring

/-- Squared inhomogeneous dyadic `B^s_{2,2}` norm on Schwartz functions `𝓢(E, ℂ)`. -/
def dyadicBesovH2NormSqSchwartz (φ : ContDiffBump (0 : E)) (s : ℝ) (f : 𝓢(E, ℂ)) : ℝ :=
  ∑' j : ℕ, (2 : ℝ) ^ (2 * s * j) * ‖(dyadicBlock φ j f).toLp 2‖ ^ 2

/-- Definitional formula for `dyadicBesovH2NormSqSchwartz`. -/
theorem dyadicBesovH2NormSqSchwartz_def (φ : ContDiffBump (0 : E)) (s : ℝ) (f : 𝓢(E, ℂ)) :
    dyadicBesovH2NormSqSchwartz φ s f =
      ∑' j : ℕ, (2 : ℝ) ^ (2 * s * j) * ‖(dyadicBlock φ j f).toLp 2‖ ^ 2 := by
  rfl

/-- Compatibility between `dyadicBesovH2NormSqSchwartz` and `dyadicBesovH2NormSq`. -/
@[simp]
theorem dyadicBesovH2NormSqSchwartz_eq (φ : ContDiffBump (0 : E)) (s : ℝ) (f : 𝓢(E, ℂ)) :
    dyadicBesovH2NormSqSchwartz φ s f = dyadicBesovH2NormSq φ s (f.toLp 2) := by
  rw [dyadicBesovH2NormSqSchwartz_def, dyadicBesovH2NormSq_def]
  refine tsum_congr fun j ↦ ?_
  rw [dyadicBlockLp_toLp]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem exists_active_finset_inhomogeneousLittlewoodPaley (φ : ContDiffBump (0 : E))
    {L : ℕ} (hL : ∀ j k : ℕ, j + L ≤ k → ∀ ξ : E,
      φ.inhomogeneousLittlewoodPaley j ξ * φ.inhomogeneousLittlewoodPaley k ξ = 0)
    (ξ : E) :
    ∃ I : Finset ℕ, I.card ≤ 2 * L ∧
      (∀ k : ℕ, k ∉ I → φ.inhomogeneousLittlewoodPaley k ξ = 0) := by
  have hsum : HasSum (fun j ↦ φ.inhomogeneousLittlewoodPaley j ξ) 1 :=
    φ.hasSum_inhomogeneousLittlewoodPaley ξ
  have hex : ∃ j₀ : ℕ, φ.inhomogeneousLittlewoodPaley j₀ ξ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : HasSum (fun j ↦ φ.inhomogeneousLittlewoodPaley j ξ) 0 := by
      simpa only [hall] using (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℝ)) 0)
    exact zero_ne_one (h0.unique hsum)
  obtain ⟨j₀, hj₀⟩ := hex
  refine ⟨Finset.Ico (j₀ + 1 - L) (j₀ + L), ?_, fun k hk ↦ ?_⟩
  · rw [Nat.card_Ico]
    omega
  · rw [Finset.mem_Ico] at hk
    by_cases hlt : k < j₀ + 1 - L
    · have hle : k + L ≤ j₀ := by omega
      have hmul := hL k j₀ hle ξ
      exact (mul_eq_zero.mp hmul).resolve_right hj₀
    · have hle : j₀ + L ≤ k := by omega
      have hmul := hL j₀ k hle ξ
      exact (mul_eq_zero.mp hmul).resolve_left hj₀

omit [MeasurableSpace E] [BorelSpace E] in
private theorem exists_sum_sq_inhomogeneousLittlewoodPaley_bounds (φ : ContDiffBump (0 : E)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ ξ : E,
      Summable (fun j : ℕ ↦ (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2) ∧
      c₁ ≤ (∑' j : ℕ, (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2) ∧
      (∑' j : ℕ, (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2) ≤ c₂ := by
  obtain ⟨L, hL⟩ := φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ
  have hL_pos : 0 < L := by
    by_contra h0
    have hsum := φ.hasSum_inhomogeneousLittlewoodPaley 0
    have hzero : ∀ j : ℕ, φ.inhomogeneousLittlewoodPaley j 0 = 0 := fun j ↦ by
      have hm := hL j j (by omega) 0
      exact mul_self_eq_zero.mp hm
    have h0' : HasSum (fun j ↦ φ.inhomogeneousLittlewoodPaley j 0) 0 := by
      simpa only [hzero] using (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℝ)) 0)
    exact zero_ne_one (h0'.unique hsum)
  refine ⟨((2 * L : ℝ))⁻¹, (2 * L : ℝ), by positivity, by positivity, fun ξ ↦ ?_⟩
  obtain ⟨I, hI_card, hI_zero⟩ := exists_active_finset_inhomogeneousLittlewoodPaley φ hL ξ
  have hsum_sq : Summable (fun j : ℕ ↦ (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2) := by
    refine summable_of_ne_finset_zero (s := I) fun k hk ↦ ?_
    rw [hI_zero k hk, zero_pow two_ne_zero]
  have htsum_sq :
      (∑' j : ℕ, (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2) =
        ∑ j ∈ I, (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 :=
    tsum_eq_sum fun k hk ↦ by rw [hI_zero k hk, zero_pow two_ne_zero]
  have hsum_one : ∑ j ∈ I, φ.inhomogeneousLittlewoodPaley j ξ = 1 := by
    rw [← (φ.hasSum_inhomogeneousLittlewoodPaley ξ).tsum_eq]
    exact (tsum_eq_sum hI_zero).symm
  have hcard_le : (I.card : ℝ) ≤ 2 * L := by exact_mod_cast hI_card
  refine ⟨hsum_sq, ?_, ?_⟩
  · have hcs : (∑ j ∈ I, (1 : ℝ) * φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 ≤
        (∑ j ∈ I, (1 : ℝ) ^ 2) * ∑ j ∈ I, (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq I (fun _ ↦ (1 : ℝ))
        (fun j ↦ φ.inhomogeneousLittlewoodPaley j ξ)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hsum_one] at hcs
    have h1 : (1 : ℝ) ≤ (2 * L : ℝ) * ∑ j ∈ I, (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 := by
      calc (1 : ℝ) ≤ (I.card : ℝ) * ∑ j ∈ I, (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 := hcs
        _ ≤ (2 * L : ℝ) * ∑ j ∈ I, (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [htsum_sq]
    have hpos : (0 : ℝ) < 2 * L := by positivity
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    linarith
  · rw [htsum_sq]
    calc ∑ j ∈ I, (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2
        ≤ ∑ _j ∈ I, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have habs := φ.abs_inhomogeneousLittlewoodPaley_le_one j ξ
          rw [← sq_abs]
          nlinarith [abs_nonneg (φ.inhomogeneousLittlewoodPaley j ξ)]
      _ = (I.card : ℝ) := by simp
      _ ≤ 2 * L := hcard_le

omit [MeasurableSpace E] [BorelSpace E] in
private theorem dyadic_rpow_equiv_on_support (φ : ContDiffBump (0 : E)) {s : ℝ} (hs : 0 ≤ s) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ (j : ℕ) (ξ : E),
      φ.inhomogeneousLittlewoodPaley j ξ ≠ 0 →
        a * (1 + (2 * π * ‖ξ‖) ^ (2 * s)) ≤ (2 : ℝ) ^ (2 * s * j) ∧
        (2 : ℝ) ^ (2 * s * j) ≤ b * (1 + (2 * π * ‖ξ‖) ^ (2 * s)) := by
  have hrIn : 0 < φ.rIn := φ.rIn_pos
  have hrOut : 0 < φ.rOut := φ.rOut_pos
  set a : ℝ := (1 + (2 * π * φ.rOut) ^ (2 * s))⁻¹
  set b : ℝ := max 1 ((π * φ.rIn) ^ (-(2 * s)))
  have hdenom_pos : 0 < 1 + (2 * π * φ.rOut) ^ (2 * s) := by
    have : 0 ≤ (2 * π * φ.rOut) ^ (2 * s) := Real.rpow_nonneg (by positivity) _
    linarith
  have ha : 0 < a := inv_pos.mpr hdenom_pos
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨a, b, ha, hb, fun j ξ hne ↦ ?_⟩
  cases j with
  | zero =>
    have hnorm : ‖ξ‖ ≤ φ.rOut := by
      by_contra hgt
      push Not at hgt
      exact hne (φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm (by simpa using hgt.le))
    have hpow : (2 * π * ‖ξ‖) ^ (2 * s) ≤ (2 * π * φ.rOut) ^ (2 * s) :=
      Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos]) (by linarith)
    simp only [Nat.cast_zero, mul_zero, Real.rpow_zero]
    constructor
    · rw [inv_mul_le_iff₀ hdenom_pos, mul_one]
      linarith
    · calc (1 : ℝ) ≤ 1 + (2 * π * ‖ξ‖) ^ (2 * s) := by
            linarith [Real.rpow_nonneg (by positivity : 0 ≤ 2 * π * ‖ξ‖) (2 * s)]
        _ = 1 * (1 + (2 * π * ‖ξ‖) ^ (2 * s)) := (one_mul _).symm
        _ ≤ b * (1 + (2 * π * ‖ξ‖) ^ (2 * s)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  | succ k =>
    have hmem : 2 ^ k * φ.rIn ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 ^ (k + 1) * φ.rOut :=
      φ.tsupport_inhomogeneousLittlewoodPaley_succ_subset k (subset_closure hne)
    have h2pow : (2 : ℝ) ^ (2 * s * ((k + 1 : ℕ) : ℝ)) = ((2 : ℝ) ^ (k + 1)) ^ (2 * s) := by
      rw [← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * s * ((k + 1 : ℕ) : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    constructor
    · rw [inv_mul_le_iff₀ hdenom_pos]
      have h1 : (2 * π * ‖ξ‖) ^ (2 * s) ≤
          (2 * π * φ.rOut) ^ (2 * s) * (2 : ℝ) ^ (2 * s * ((k + 1 : ℕ) : ℝ)) := by
        rw [h2pow, ← Real.mul_rpow (by positivity) (by positivity)]
        refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
        nlinarith [hmem.2, Real.pi_pos]
      nlinarith
    · have h2le : (2 : ℝ) ^ (k + 1) ≤ (π * φ.rIn)⁻¹ * (2 * π * ‖ξ‖) := by
        have hpi : 0 < π * φ.rIn := mul_pos Real.pi_pos hrIn
        rw [inv_mul_eq_div, le_div_iff₀ hpi]
        have hpow_succ : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ']
        rw [hpow_succ]
        nlinarith [hmem.1, Real.pi_pos]
      have h2rpow : (2 : ℝ) ^ (2 * s * ((k + 1 : ℕ) : ℝ)) ≤
          (π * φ.rIn) ^ (-(2 * s)) * (2 * π * ‖ξ‖) ^ (2 * s) := by
        rw [h2pow]
        calc ((2 : ℝ) ^ (k + 1)) ^ (2 * s)
            ≤ ((π * φ.rIn)⁻¹ * (2 * π * ‖ξ‖)) ^ (2 * s) :=
              Real.rpow_le_rpow (by positivity) h2le (by linarith)
          _ = ((π * φ.rIn)⁻¹) ^ (2 * s) * (2 * π * ‖ξ‖) ^ (2 * s) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = (π * φ.rIn) ^ (-(2 * s)) * (2 * π * ‖ξ‖) ^ (2 * s) := by
              rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      calc (2 : ℝ) ^ (2 * s * ((k + 1 : ℕ) : ℝ))
          ≤ (π * φ.rIn) ^ (-(2 * s)) * (2 * π * ‖ξ‖) ^ (2 * s) := h2rpow
        _ ≤ (π * φ.rIn) ^ (-(2 * s)) * (1 + (2 * π * ‖ξ‖) ^ (2 * s)) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by positivity) _)
        _ ≤ b * (1 + (2 * π * ‖ξ‖) ^ (2 * s)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Pointwise frequency weight equivalence**: for every `φ : ContDiffBump (0 : E)` and `0 ≤ s`,
the dyadic Besov weight `∑' j, 2^{2sj} (ψ_j ξ)^2` is uniformly two-sided equivalent to
`1 + (2π‖ξ‖)^{2s}`. -/
theorem exists_dyadicWeight_equiv_one_add_rpow (φ : ContDiffBump (0 : E)) {s : ℝ} (hs : 0 ≤ s) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ ξ : E,
      Summable (fun j : ℕ ↦ (2 : ℝ) ^ (2 * s * j) * (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2) ∧
      c₁ * (1 + (2 * π * ‖ξ‖) ^ (2 * s)) ≤
        (∑' j : ℕ, (2 : ℝ) ^ (2 * s * j) * (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2) ∧
      (∑' j : ℕ, (2 : ℝ) ^ (2 * s * j) * (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2) ≤
        c₂ * (1 + (2 * π * ‖ξ‖) ^ (2 * s)) := by
  obtain ⟨d₁, d₂, hd₁, hd₂, hsq⟩ := exists_sum_sq_inhomogeneousLittlewoodPaley_bounds φ
  obtain ⟨a, b, ha, hb, hpt⟩ := dyadic_rpow_equiv_on_support φ hs
  obtain ⟨L, hL⟩ := φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ
  refine ⟨a * d₁, b * d₂, mul_pos ha hd₁, mul_pos hb hd₂, fun ξ ↦ ?_⟩
  obtain ⟨hsum_sq, hlo_sq, hhi_sq⟩ := hsq ξ
  obtain ⟨I, _, hI_zero⟩ := exists_active_finset_inhomogeneousLittlewoodPaley φ hL ξ
  have hsum_w :
      Summable (fun j : ℕ ↦ (2 : ℝ) ^ (2 * s * j) * (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2) := by
    refine summable_of_ne_finset_zero (s := I) fun k hk ↦ ?_
    rw [hI_zero k hk, zero_pow two_ne_zero, mul_zero]
  have hpt_mul : ∀ j : ℕ,
      a * (1 + (2 * π * ‖ξ‖) ^ (2 * s)) * (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 ≤
        (2 : ℝ) ^ (2 * s * j) * (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 ∧
      (2 : ℝ) ^ (2 * s * j) * (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 ≤
        b * (1 + (2 * π * ‖ξ‖) ^ (2 * s)) * (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 := fun j ↦ by
    by_cases h0 : φ.inhomogeneousLittlewoodPaley j ξ = 0
    · simp [h0]
    · obtain ⟨h1, h2⟩ := hpt j ξ h0
      exact ⟨mul_le_mul_of_nonneg_right h1 (sq_nonneg _),
        mul_le_mul_of_nonneg_right h2 (sq_nonneg _)⟩
  refine ⟨hsum_w, ?_, ?_⟩
  · calc a * d₁ * (1 + (2 * π * ‖ξ‖) ^ (2 * s))
        = a * (1 + (2 * π * ‖ξ‖) ^ (2 * s)) * d₁ := by ring
      _ ≤ a * (1 + (2 * π * ‖ξ‖) ^ (2 * s)) *
            ∑' j : ℕ, (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 :=
          mul_le_mul_of_nonneg_left hlo_sq (by positivity)
      _ = ∑' j : ℕ,
            a * (1 + (2 * π * ‖ξ‖) ^ (2 * s)) * (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 :=
          (tsum_mul_left).symm
      _ ≤ ∑' j : ℕ, (2 : ℝ) ^ (2 * s * j) * (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 :=
          (hsum_sq.mul_left _).tsum_le_tsum (fun j ↦ (hpt_mul j).1) hsum_w
  · calc (∑' j : ℕ, (2 : ℝ) ^ (2 * s * j) * (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2)
        ≤ ∑' j : ℕ,
            b * (1 + (2 * π * ‖ξ‖) ^ (2 * s)) * (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 :=
          hsum_w.tsum_le_tsum (fun j ↦ (hpt_mul j).2) (hsum_sq.mul_left _)
      _ = b * (1 + (2 * π * ‖ξ‖) ^ (2 * s)) *
            ∑' j : ℕ, (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 := tsum_mul_left
      _ ≤ b * (1 + (2 * π * ‖ξ‖) ^ (2 * s)) * d₂ :=
          mul_le_mul_of_nonneg_left hhi_sq (by positivity)
      _ = b * d₂ * (1 + (2 * π * ‖ξ‖) ^ (2 * s)) := by ring

private theorem tsum_ofReal_dyadic_eq_lintegral (φ : ContDiffBump (0 : E)) {s : ℝ} (hs : 0 ≤ s)
    (v : Lp ℂ 2 (volume : Measure E)) :
    (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * s * j) * ‖dyadicBlockLp φ j v‖ ^ 2)) =
      ∫⁻ ξ : E,
        ENNReal.ofReal (∑' j : ℕ,
          (2 : ℝ) ^ (2 * s * j) * (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2) *
          ‖(𝓕 v) ξ‖ₑ ^ 2 := by
  have hterm : ∀ j : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ (2 * s * j) * ‖dyadicBlockLp φ j v‖ ^ 2) =
        ∫⁻ ξ : E,
          ENNReal.ofReal ((2 : ℝ) ^ (2 * s * j) * (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2) *
            ‖(𝓕 v) ξ‖ₑ ^ 2 := fun j ↦ by
    rw [ENNReal.ofReal_mul (by positivity), ← Lp.norm_fourier_eq (dyadicBlockLp φ j v),
      ← lintegral_enorm_sq_eq_ofReal_norm_sq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [fourier_dyadicBlockLp_ae φ j v] with ξ hξ
    rw [hξ, eNorm_mul, mul_pow, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
  have hmeas : ∀ j : ℕ, AEMeasurable
      (fun ξ : E ↦
        ENNReal.ofReal ((2 : ℝ) ^ (2 * s * j) * (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2) *
          ‖(𝓕 v) ξ‖ₑ ^ 2) volume := fun j ↦ by
    have hc : Continuous (φ.inhomogeneousLittlewoodPaley j) :=
      (φ.contDiff_inhomogeneousLittlewoodPaley (n := 0) j).continuous
    have hm1 : Continuous fun ξ : E ↦
        ENNReal.ofReal ((2 : ℝ) ^ (2 * s * j) * (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul (hc.pow 2))
    exact hm1.aemeasurable.mul ((Lp.aestronglyMeasurable (𝓕 v)).eNorm.pow_const 2)
  simp_rw [hterm]
  rw [← lintegral_tsum hmeas]
  obtain ⟨_, _, _, _, hwt⟩ := exists_dyadicWeight_equiv_one_add_rpow φ hs
  refine lintegral_congr fun ξ ↦ ?_
  rw [ENNReal.tsum_mul_right]
  congr 1
  exact (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) (hwt ξ).1).symm

/-- **`L²` Littlewood--Paley square-function norm equivalence**: the sum of squared `L²` norms of
the dyadic blocks `dyadicBlockLp φ j v` is two-sided equivalent to `‖v‖²` for every
`v ∈ L²(E; ℂ)`. -/
theorem dyadicBlockLp_l2_sq_equiv (φ : ContDiffBump (0 : E)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ v : Lp ℂ 2 (volume : Measure E),
      Summable (fun j : ℕ ↦ ‖dyadicBlockLp φ j v‖ ^ 2) ∧
      c₁ * ‖v‖ ^ 2 ≤ (∑' j : ℕ, ‖dyadicBlockLp φ j v‖ ^ 2) ∧
      (∑' j : ℕ, ‖dyadicBlockLp φ j v‖ ^ 2) ≤ c₂ * ‖v‖ ^ 2 := by
  obtain ⟨d₁, d₂, hd₁, hd₂, hsq⟩ := exists_sum_sq_inhomogeneousLittlewoodPaley_bounds φ
  refine ⟨d₁, d₂, hd₁, hd₂, fun v ↦ ?_⟩
  have hton := tsum_ofReal_dyadic_eq_lintegral φ (le_refl 0) v
  simp only [mul_zero, zero_mul, Real.rpow_zero, one_mul] at hton
  have hF_norm := lintegral_enorm_fourier_sq v
  have hlo_e :
      ENNReal.ofReal d₁ * ENNReal.ofReal (‖v‖ ^ 2) ≤
        ∑' j : ℕ, ENNReal.ofReal (‖dyadicBlockLp φ j v‖ ^ 2) := by
    rw [hton, ← hF_norm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun ξ ↦
      mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hsq ξ).2.1) zero_le
  have hhi_e :
      (∑' j : ℕ, ENNReal.ofReal (‖dyadicBlockLp φ j v‖ ^ 2)) ≤
        ENNReal.ofReal d₂ * ENNReal.ofReal (‖v‖ ^ 2) := by
    rw [hton, ← hF_norm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun ξ ↦
      mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hsq ξ).2.2) zero_le
  have htop : ENNReal.ofReal d₂ * ENNReal.ofReal (‖v‖ ^ 2) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hfin : (∑' j : ℕ, ENNReal.ofReal (‖dyadicBlockLp φ j v‖ ^ 2)) ≠ ⊤ :=
    ne_top_of_le_ne_top htop hhi_e
  have hsum : Summable (fun j : ℕ ↦ ‖dyadicBlockLp φ j v‖ ^ 2) :=
    (ENNReal.summable_toReal hfin).congr fun _ ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  have htsum_eq :
      (∑' j : ℕ, ENNReal.ofReal (‖dyadicBlockLp φ j v‖ ^ 2)).toReal =
        ∑' j : ℕ, ‖dyadicBlockLp φ j v‖ ^ 2 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)]
  refine ⟨hsum, ?_, ?_⟩
  · have h1 := ENNReal.toReal_mono hfin hlo_e
    rw [htsum_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hd₁.le,
      ENNReal.toReal_ofReal (sq_nonneg _)] at h1
    exact h1
  · have h2 := ENNReal.toReal_mono htop hhi_e
    rw [htsum_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hd₂.le,
      ENNReal.toReal_ofReal (sq_nonneg _)] at h2
    exact h2

private theorem dyadicBesovH2_equiv_gagliardo_of_ne_top [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (φ : ContDiffBump (0 : E)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ v : Lp ℂ 2 (volume : Measure E),
      (gagliardoLIntegralC s v ≠ ⊤ ∨
        Summable (fun j : ℕ ↦ (2 : ℝ) ^ (2 * s * j) * ‖dyadicBlockLp φ j v‖ ^ 2)) →
      Summable (fun j : ℕ ↦ (2 : ℝ) ^ (2 * s * j) * ‖dyadicBlockLp φ j v‖ ^ 2) ∧
      gagliardoLIntegralC s v ≠ ⊤ ∧
      c₁ * (‖v‖ ^ 2 + gagliardoSeminormSqC s v) ≤ dyadicBesovH2NormSq φ s v ∧
      dyadicBesovH2NormSq φ s v ≤ c₂ * (‖v‖ ^ 2 + gagliardoSeminormSqC s v) := by
  obtain ⟨w₁, w₂, hw₁, hw₂, hwt⟩ := exists_dyadicWeight_equiv_one_add_rpow φ hs₀.le
  have hc_pos : 0 < gagliardoConstReal E s := gagliardoConstReal_pos hs₀ hs₁
  set m₁ : ℝ := min 1 (gagliardoConstReal E s)⁻¹
  set m₂ : ℝ := max 1 (gagliardoConstReal E s)⁻¹
  have hm₁ : 0 < m₁ := lt_min zero_lt_one (inv_pos.mpr hc_pos)
  have hm₂ : 0 < m₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨w₁ * m₁, w₂ * m₂, mul_pos hw₁ hm₁, mul_pos hw₂ hm₂, fun v hv ↦ ?_⟩
  -- Step 1: Compare the Tonelli dyadic series with `‖v‖² + I_s` in `ℝ≥0∞`.
  have hton := tsum_ofReal_dyadic_eq_lintegral φ hs₀.le v
  have hF_norm := lintegral_enorm_fourier_sq v
  set I_s : ℝ≥0∞ := ∫⁻ ξ : E, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖(𝓕 v) ξ‖ₑ ^ 2
  have hsplit :
      (∫⁻ ξ : E, ENNReal.ofReal (1 + (2 * π * ‖ξ‖) ^ (2 * s)) * ‖(𝓕 v) ξ‖ₑ ^ 2) =
        ENNReal.ofReal (‖v‖ ^ 2) + I_s := by
    have hpt_add : ∀ ξ : E,
        ENNReal.ofReal (1 + (2 * π * ‖ξ‖) ^ (2 * s)) * ‖(𝓕 v) ξ‖ₑ ^ 2 =
          ‖(𝓕 v) ξ‖ₑ ^ 2 + ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖(𝓕 v) ξ‖ₑ ^ 2 := fun ξ ↦ by
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
    simp_rw [hpt_add]
    rw [lintegral_add_left' ((Lp.aestronglyMeasurable (𝓕 v)).eNorm.pow_const 2), hF_norm]
  have hlo_e :
      ENNReal.ofReal w₁ * (ENNReal.ofReal (‖v‖ ^ 2) + I_s) ≤
        ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * s * j) * ‖dyadicBlockLp φ j v‖ ^ 2) := by
    rw [hton, ← hsplit, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hw₁.le]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hwt ξ).2.1) zero_le
  have hhi_e :
      (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * s * j) * ‖dyadicBlockLp φ j v‖ ^ 2)) ≤
        ENNReal.ofReal w₂ * (ENNReal.ofReal (‖v‖ ^ 2) + I_s) := by
    rw [hton, ← hsplit, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hw₂.le]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hwt ξ).2.2) zero_le
  -- Step 2: Deduce mutual finiteness of the dyadic sum and the Fourier Gagliardo integral.
  have hfin_both :
      (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * s * j) * ‖dyadicBlockLp φ j v‖ ^ 2)) ≠ ⊤ ∧
      I_s ≠ ⊤ := by
    rcases hv with hgag | hsum
    · have hIs : I_s ≠ ⊤ := by
        intro htop
        rw [gagliardoLIntegralC_eq_mul_fourier hs₀ hs₁ v] at hgag
        change gagliardoConst E s * I_s ≠ ⊤ at hgag
        rw [htop, ENNReal.mul_top (gagliardoConst_pos (E := E) s).ne'] at hgag
        exact hgag rfl
      have hts :
          (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * s * j) * ‖dyadicBlockLp φ j v‖ ^ 2)) ≠ ⊤ :=
        ne_top_of_le_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hIs⟩))
          hhi_e
      exact ⟨hts, hIs⟩
    · have hts :
          (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * s * j) * ‖dyadicBlockLp φ j v‖ ^ 2)) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
        exact ENNReal.ofReal_ne_top
      have hIs : I_s ≠ ⊤ := by
        intro htop
        rw [htop, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hw₁).ne'] at hlo_e
        exact hts (top_unique hlo_e)
      exact ⟨hts, hIs⟩
  have hsum : Summable (fun j : ℕ ↦ (2 : ℝ) ^ (2 * s * j) * ‖dyadicBlockLp φ j v‖ ^ 2) :=
    (ENNReal.summable_toReal hfin_both.1).congr fun _ ↦ ENNReal.toReal_ofReal (by positivity)
  have hgag_fin : gagliardoLIntegralC s v ≠ ⊤ := by
    rw [gagliardoLIntegralC_eq_mul_fourier hs₀ hs₁ v]
    exact ENNReal.mul_ne_top (gagliardoConst_ne_top hs₀ hs₁) hfin_both.2
  -- Step 3: Pass from `ℝ≥0∞` to `ℝ` and absorb the Gagliardo proportionality constant.
  have hIs_eq : I_s.toReal = (gagliardoConstReal E s)⁻¹ * gagliardoSeminormSqC s v := by
    have hg : gagliardoSeminormSqC s v = gagliardoConstReal E s * I_s.toReal := by
      rw [gagliardoSeminormSqC_def, gagliardoLIntegralC_eq_mul_fourier hs₀ hs₁ v,
        ENNReal.toReal_mul, gagliardoConstReal_def]
    rw [hg, inv_mul_cancel_left₀ hc_pos.ne']
  have htsum_eq :
      (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * s * j) * ‖dyadicBlockLp φ j v‖ ^ 2)).toReal =
        dyadicBesovH2NormSq φ s v := by
    rw [dyadicBesovH2NormSq_def, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity)]
  have hadd_fin : ENNReal.ofReal (‖v‖ ^ 2) + I_s ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfin_both.2⟩
  have hadd_toReal :
      (ENNReal.ofReal (‖v‖ ^ 2) + I_s).toReal =
        ‖v‖ ^ 2 + (gagliardoConstReal E s)⁻¹ * gagliardoSeminormSqC s v := by
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin_both.2,
      ENNReal.toReal_ofReal (sq_nonneg _), hIs_eq]
  have h1 : w₁ * (‖v‖ ^ 2 + (gagliardoConstReal E s)⁻¹ * gagliardoSeminormSqC s v) ≤
      dyadicBesovH2NormSq φ s v := by
    have h := ENNReal.toReal_mono hfin_both.1 hlo_e
    rwa [htsum_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw₁.le, hadd_toReal] at h
  have h2 : dyadicBesovH2NormSq φ s v ≤
      w₂ * (‖v‖ ^ 2 + (gagliardoConstReal E s)⁻¹ * gagliardoSeminormSqC s v) := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hadd_fin) hhi_e
    rwa [htsum_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw₂.le, hadd_toReal] at h
  refine ⟨hsum, hgag_fin, ?_, ?_⟩
  · have hcmp1 : m₁ * ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right (min_le_left 1 (gagliardoConstReal E s)⁻¹)
        (sq_nonneg ‖v‖)
    have hcmp2 : m₁ * gagliardoSeminormSqC s v ≤
        (gagliardoConstReal E s)⁻¹ * gagliardoSeminormSqC s v :=
      mul_le_mul_of_nonneg_right (min_le_right 1 (gagliardoConstReal E s)⁻¹)
        (gagliardoSeminormSqC_nonneg s v)
    have hcmp : m₁ * (‖v‖ ^ 2 + gagliardoSeminormSqC s v) ≤
        ‖v‖ ^ 2 + (gagliardoConstReal E s)⁻¹ * gagliardoSeminormSqC s v := by
      rw [mul_add]; exact add_le_add hcmp1 hcmp2
    calc w₁ * m₁ * (‖v‖ ^ 2 + gagliardoSeminormSqC s v)
        = w₁ * (m₁ * (‖v‖ ^ 2 + gagliardoSeminormSqC s v)) := by ring
      _ ≤ w₁ * (‖v‖ ^ 2 + (gagliardoConstReal E s)⁻¹ * gagliardoSeminormSqC s v) :=
          mul_le_mul_of_nonneg_left hcmp hw₁.le
      _ ≤ dyadicBesovH2NormSq φ s v := h1
  · have hcmp1 : ‖v‖ ^ 2 ≤ m₂ * ‖v‖ ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (gagliardoConstReal E s)⁻¹)
        (sq_nonneg ‖v‖)
    have hcmp2 : (gagliardoConstReal E s)⁻¹ * gagliardoSeminormSqC s v ≤
        m₂ * gagliardoSeminormSqC s v :=
      mul_le_mul_of_nonneg_right (le_max_right 1 (gagliardoConstReal E s)⁻¹)
        (gagliardoSeminormSqC_nonneg s v)
    have hcmp : ‖v‖ ^ 2 + (gagliardoConstReal E s)⁻¹ * gagliardoSeminormSqC s v ≤
        m₂ * (‖v‖ ^ 2 + gagliardoSeminormSqC s v) := by
      rw [mul_add]; exact add_le_add hcmp1 hcmp2
    calc dyadicBesovH2NormSq φ s v
        ≤ w₂ * (‖v‖ ^ 2 + (gagliardoConstReal E s)⁻¹ * gagliardoSeminormSqC s v) := h2
      _ ≤ w₂ * (m₂ * (‖v‖ ^ 2 + gagliardoSeminormSqC s v)) :=
          mul_le_mul_of_nonneg_left hcmp hw₂.le
      _ = w₂ * m₂ * (‖v‖ ^ 2 + gagliardoSeminormSqC s v) := by ring

/-- **Dyadic `B^s_{2,2}`--Gagliardo norm equivalence on Schwartz space**: for `[Nontrivial E]`,
`0 < s < 1`, and `φ : ContDiffBump (0 : E)`, the dyadic `B^s_{2,2}` norm squared is summable and
two-sided equivalent to `‖f.toLp 2‖² + gagliardoSeminormSqC s (f.toLp 2)` uniformly over
`f : 𝓢(E, ℂ)`. -/
theorem dyadicBesovH2_norm_equiv_fractional [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (φ : ContDiffBump (0 : E)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ f : 𝓢(E, ℂ),
      Summable (fun j : ℕ ↦ (2 : ℝ) ^ (2 * s * j) * ‖(dyadicBlock φ j f).toLp 2‖ ^ 2) ∧
      c₁ * (‖f.toLp 2‖ ^ 2 + gagliardoSeminormSqC s (f.toLp 2)) ≤
        dyadicBesovH2NormSqSchwartz φ s f ∧
      dyadicBesovH2NormSqSchwartz φ s f ≤
        c₂ * (‖f.toLp 2‖ ^ 2 + gagliardoSeminormSqC s (f.toLp 2)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, heq⟩ := dyadicBesovH2_equiv_gagliardo_of_ne_top hs₀ hs₁ φ
  refine ⟨c₁, c₂, hc₁, hc₂, fun f ↦ ?_⟩
  obtain ⟨hsum, _, hlo, hhi⟩ :=
    heq (f.toLp 2) (Or.inl (gagliardoLIntegralC_schwartz_ne_top hs₀ hs₁ f))
  refine ⟨?_, ?_, ?_⟩
  · simpa only [dyadicBlockLp_toLp] using hsum
  · rwa [dyadicBesovH2NormSqSchwartz_eq]
  · rwa [dyadicBesovH2NormSqSchwartz_eq]

/-- **Dyadic `B^s_{2,2}`--`RealFracSobolev` norm equivalence**: for `[Nontrivial E]`, `0 < s < 1`,
and `φ : ContDiffBump (0 : E)`, the dyadic `B^s_{2,2}` norm squared on the complexification of
`u : PaperLib.RealFracSobolev E s` is two-sided equivalent both to `‖u.toLp‖² + [u]_{H^s}^2` and to
`‖u‖²`. -/
theorem dyadicBesovH2_norm_equiv_realFracSobolev [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (φ : ContDiffBump (0 : E)) :
    ∃ c₁ c₂ d₁ d₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < d₁ ∧ 0 < d₂ ∧
      ∀ u : PaperLib.RealFracSobolev E s,
        let v := Complex.ofRealCLM.compLp u.toLp
        Summable (fun j : ℕ ↦ (2 : ℝ) ^ (2 * s * j) * ‖dyadicBlockLp φ j v‖ ^ 2) ∧
        c₁ * (‖u.toLp‖ ^ 2 + gagliardoSeminormSq s u) ≤ dyadicBesovH2NormSq φ s v ∧
        dyadicBesovH2NormSq φ s v ≤ c₂ * (‖u.toLp‖ ^ 2 + gagliardoSeminormSq s u) ∧
        d₁ * ‖u‖ ^ 2 ≤ dyadicBesovH2NormSq φ s v ∧
        dyadicBesovH2NormSq φ s v ≤ d₂ * ‖u‖ ^ 2 := by
  obtain ⟨c₁, c₂, hc₁, hc₂, heq⟩ := dyadicBesovH2_equiv_gagliardo_of_ne_top hs₀ hs₁ φ
  have hc_pos : 0 < gagliardoConstReal E s := gagliardoConstReal_pos hs₀ hs₁
  set m₁ : ℝ := min 1 (gagliardoConstReal E s)⁻¹
  set m₂ : ℝ := max 1 (gagliardoConstReal E s)⁻¹
  have hm₁ : 0 < m₁ := lt_min zero_lt_one (inv_pos.mpr hc_pos)
  have hm₂ : 0 < m₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨c₁, c₂, c₁ * m₂⁻¹, c₂ * m₁⁻¹, hc₁, hc₂, mul_pos hc₁ (inv_pos.mpr hm₂),
    mul_pos hc₂ (inv_pos.mpr hm₁), fun u ↦ ?_⟩
  intro v
  have hv_norm : ‖v‖ = ‖u.toLp‖ := by
    rw [← norm_fourierLp u, fourierLp_def, Lp.norm_fourier_eq]
  have hv_fin : gagliardoLIntegralC s v ≠ ⊤ := by
    rw [gagliardoLIntegralC_ofReal]
    exact gagliardoLIntegral_ne_top hs₀ hs₁ u
  obtain ⟨hsum, _, hlo, hhi⟩ := heq v (Or.inl hv_fin)
  rw [hv_norm, gagliardoSeminormSqC_ofReal] at hlo hhi
  obtain ⟨hu_lo, hu_hi⟩ := norm_sq_equiv_l2_add_gagliardo hs₀ hs₁ u
  have hu_lo' : m₁ * (‖u.toLp‖ ^ 2 + gagliardoSeminormSq s u) ≤ ‖u‖ ^ 2 := hu_lo
  have hu_hi' : ‖u‖ ^ 2 ≤ m₂ * (‖u.toLp‖ ^ 2 + gagliardoSeminormSq s u) := hu_hi
  refine ⟨hsum, hlo, hhi, ?_, ?_⟩
  · have h1 : m₂⁻¹ * ‖u‖ ^ 2 ≤ ‖u.toLp‖ ^ 2 + gagliardoSeminormSq s u := by
      have hmul := mul_le_mul_of_nonneg_left hu_hi' (inv_nonneg.mpr hm₂.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hm₂.ne', one_mul] at hmul
    calc c₁ * m₂⁻¹ * ‖u‖ ^ 2 = c₁ * (m₂⁻¹ * ‖u‖ ^ 2) := by ring
      _ ≤ c₁ * (‖u.toLp‖ ^ 2 + gagliardoSeminormSq s u) := mul_le_mul_of_nonneg_left h1 hc₁.le
      _ ≤ dyadicBesovH2NormSq φ s v := hlo
  · have h2 : ‖u.toLp‖ ^ 2 + gagliardoSeminormSq s u ≤ m₁⁻¹ * ‖u‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hu_lo' (inv_nonneg.mpr hm₁.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hm₁.ne', one_mul] at hmul
    calc dyadicBesovH2NormSq φ s v
        ≤ c₂ * (‖u.toLp‖ ^ 2 + gagliardoSeminormSq s u) := hhi
      _ ≤ c₂ * (m₁⁻¹ * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hc₂.le
      _ = c₂ * m₁⁻¹ * ‖u‖ ^ 2 := by ring

end DyadicBesov

/-! ### Bridge to `TauCeti.BesovSpace ℂ φ s 2 2` -/

section BesovSpaceBridge

private theorem two_rpow_mul_sq (s : ℝ) (j : ℕ) (x : ℝ) :
    ((2 : ℝ) ^ (s * j) * x) ^ 2 = (2 : ℝ) ^ (2 * s * j) * x ^ 2 := by
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 2
  ring

/-- For any `u : TauCeti.BesovSpace ℂ φ s 2 2` whose underlying tempered distribution comes from
`v : Lp ℂ 2 volume`, the `j`-th Besov block `u.block j` coincides with `dyadicBlockLp φ j v`. -/
theorem besovSpace_block_eq_dyadicBlockLp {φ : ContDiffBump (0 : E)} {s : ℝ}
    (u : TauCeti.BesovSpace ℂ φ s 2 2) (v : Lp ℂ 2 (volume : Measure E))
    (huv : u.toDistr = (v : 𝓢'(E, ℂ))) (j : ℕ) :
    u.block j = dyadicBlockLp φ j v := by
  have hinj : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  apply hinj
  change ((u.block j : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
    ((dyadicBlockLp φ j v : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ))
  rw [u.coe_block j, huv, TemperedDistribution.littlewoodPaleyBlock_apply, dyadicBlockLp_def,
    dyadicSymbolLp]
  exact Lp.fourierMultiplierCLM_toTemperedDistribution_eq v
    (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j)
    (memLp_ofReal_inhomogeneousLittlewoodPaley φ j)

/-- Exact identification of the squared `TauCeti.BesovSpace ℂ φ s 2 2` norm with
`dyadicBesovH2NormSq φ s v` whenever `u.toDistr = (v : 𝓢'(E, ℂ))`. -/
theorem besovSpace_norm_sq_eq_dyadicBesovH2NormSq {φ : ContDiffBump (0 : E)} {s : ℝ}
    (u : TauCeti.BesovSpace ℂ φ s 2 2) (v : Lp ℂ 2 (volume : Measure E))
    (huv : u.toDistr = (v : 𝓢'(E, ℂ))) :
    ‖u‖ ^ 2 = dyadicBesovH2NormSq φ s v := by
  rw [u.norm_eq_tsum_rpow (by simp : (2 : ℝ≥0∞) ≠ ∞)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
  have hnn : 0 ≤ ∑' j : ℕ, (2 ^ (s * j) * ‖u.block j‖) ^ 2 :=
    tsum_nonneg fun _ ↦ sq_nonneg _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num
  rw [dyadicBesovH2NormSq_def]
  refine tsum_congr fun j ↦ ?_
  rw [besovSpace_block_eq_dyadicBlockLp u v huv j, two_rpow_mul_sq]

/-- **Two-sided `BesovSpace ℂ φ s 2 2`--Gagliardo norm equivalence**: for `[Nontrivial E]`,
`0 < s < 1`, and `φ : ContDiffBump (0 : E)`, every `u : TauCeti.BesovSpace ℂ φ s 2 2` with
`u.toDistr = (v : 𝓢'(E, ℂ))` satisfies `‖u‖² = dyadicBesovH2NormSq φ s v`, and `‖u‖²` is uniformly
two-sided equivalent to `‖v‖² + gagliardoSeminormSqC s v`. -/
theorem dyadicBesovH2_norm_equiv_besovSpace [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (φ : ContDiffBump (0 : E)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (u : TauCeti.BesovSpace ℂ φ s 2 2) (v : Lp ℂ 2 (volume : Measure E)),
        u.toDistr = (v : 𝓢'(E, ℂ)) →
          ‖u‖ ^ 2 = dyadicBesovH2NormSq φ s v ∧
          c₁ * (‖v‖ ^ 2 + gagliardoSeminormSqC s v) ≤ ‖u‖ ^ 2 ∧
          ‖u‖ ^ 2 ≤ c₂ * (‖v‖ ^ 2 + gagliardoSeminormSqC s v) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, heq⟩ := dyadicBesovH2_equiv_gagliardo_of_ne_top hs₀ hs₁ φ
  refine ⟨c₁, c₂, hc₁, hc₂, fun u v huv ↦ ?_⟩
  have hnorm_eq := besovSpace_norm_sq_eq_dyadicBesovH2NormSq u v huv
  have hsum : Summable (fun j : ℕ ↦ (2 : ℝ) ^ (2 * s * j) * ‖dyadicBlockLp φ j v‖ ^ 2) := by
    have hmem := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp u.weightedBlocks.2
    refine hmem.congr fun j ↦ ?_
    rw [u.norm_weightedBlocks_apply j, besovSpace_block_eq_dyadicBlockLp u v huv j,
      ENNReal.toReal_ofNat, Real.rpow_two, two_rpow_mul_sq]
  obtain ⟨_, _, hlo, hhi⟩ := heq v (Or.inr hsum)
  exact ⟨hnorm_eq, hnorm_eq ▸ hlo, hnorm_eq ▸ hhi⟩

/-- Every `u : PaperLib.RealFracSobolev E s` (`0 < s < 1`) complexifies to a tempered distribution
in `B^s_{2,2}(E; ℂ)` with respect to any smooth bump `φ : ContDiffBump (0 : E)`. -/
theorem realFracSobolev_memBesov [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (φ : ContDiffBump (0 : E)) (u : PaperLib.RealFracSobolev E s) :
    ((Complex.ofRealCLM.compLp u.toLp : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)).MemBesov
      φ s 2 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, heq⟩ :=
    dyadicBesovH2_norm_equiv_realFracSobolev (E := E) hs₀ hs₁ φ
  set v : Lp ℂ 2 (volume : Measure E) := Complex.ofRealCLM.compLp u.toLp
  have hsum : Summable (fun j : ℕ ↦ (2 : ℝ) ^ (2 * s * j) * ‖dyadicBlockLp φ j v‖ ^ 2) :=
    (heq u).1
  rw [TemperedDistribution.memBesov_iff]
  refine ⟨fun j ↦ dyadicBlockLp φ j v, fun j ↦ ?_, ?_⟩
  · dsimp only
    rw [TemperedDistribution.littlewoodPaleyBlock_apply, dyadicBlockLp_def, dyadicSymbolLp]
    exact Lp.fourierMultiplierCLM_toTemperedDistribution_eq v
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j)
      (memLp_ofReal_inhomogeneousLittlewoodPaley φ j)
  · rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    refine hsum.congr fun j ↦ ?_
    rw [Real.norm_of_nonneg (by positivity), ENNReal.toReal_ofNat, Real.rpow_two,
      two_rpow_mul_sq]

/-- Two-sided norm equivalence between the `TauCeti.BesovSpace ℂ φ s 2 2` realization of
`u : PaperLib.RealFracSobolev E s` and `‖u.toLp‖² + gagliardoSeminormSq s u`. -/
theorem realFracSobolev_besovSpace_norm_sq_equiv [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (φ : ContDiffBump (0 : E)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ u : PaperLib.RealFracSobolev E s,
      let b : TauCeti.BesovSpace ℂ φ s 2 2 := (realFracSobolev_memBesov hs₀ hs₁ φ u).toBesovSpace
      ‖b‖ ^ 2 = dyadicBesovH2NormSq φ s (Complex.ofRealCLM.compLp u.toLp) ∧
      c₁ * (‖u.toLp‖ ^ 2 + gagliardoSeminormSq s u) ≤ ‖b‖ ^ 2 ∧
      ‖b‖ ^ 2 ≤ c₂ * (‖u.toLp‖ ^ 2 + gagliardoSeminormSq s u) := by
  obtain ⟨c₁, c₂, _, _, hc₁, hc₂, _, _, heq⟩ :=
    dyadicBesovH2_norm_equiv_realFracSobolev (E := E) hs₀ hs₁ φ
  refine ⟨c₁, c₂, hc₁, hc₂, fun u ↦ ?_⟩
  intro b
  have hb_eq : ‖b‖ ^ 2 = dyadicBesovH2NormSq φ s (Complex.ofRealCLM.compLp u.toLp) :=
    besovSpace_norm_sq_eq_dyadicBesovH2NormSq b (Complex.ofRealCLM.compLp u.toLp)
      (TemperedDistribution.MemBesov.toDistr_toBesovSpace _)
  exact ⟨hb_eq, hb_eq ▸ (heq u).2.1, hb_eq ▸ (heq u).2.2.1⟩

end BesovSpaceBridge

/-! ### Non-Vacuity Witness -/

section Witness

private theorem exists_littlewoodPaley_dyadic_bridge_witness [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (φ : ContDiffBump (0 : E)) :
    ∃ f : 𝓢(E, ℂ),
      0 < ‖f.toLp 2‖ ∧
      0 < gagliardoSeminormSqC s (f.toLp 2) ∧
      0 < dyadicBesovH2NormSqSchwartz φ s f := by
  have hc : HasCompactSupport (fun x : E ↦ (φ x : ℂ)) :=
    φ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun x : E ↦ (φ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp φ.contDiff
  set f : 𝓢(E, ℂ) := hc.toSchwartzMap hsm
  have hf_zero : f 0 = 1 := by
    change (φ 0 : ℂ) = 1
    rw [φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le), Complex.ofReal_one]
  have hlp_pos : 0 < ‖f.toLp 2‖ := by
    by_contra hle
    push Not at hle
    have h0 : f.toLp 2 = 0 := norm_le_zero_iff.mp hle
    have hae : (f : E → ℂ) =ᵐ[volume] 0 := by
      filter_upwards [f.coeFn_toLp 2 volume, h0 ▸ Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x
        h1 h2
      rw [← h1, h2]
    have hfeq : (f : E → ℂ) = 0 := Measure.eq_of_ae_eq hae f.continuous continuous_const
    have h1 : f 0 = 0 := congrFun hfeq 0
    rw [hf_zero] at h1
    exact one_ne_zero h1
  have hgag_pos : 0 < gagliardoSeminormSqC s (f.toLp 2) := by
    set v : Lp ℂ 2 (volume : Measure E) := f.toLp 2
    by_contra hle
    push Not at hle
    have hz : gagliardoSeminormSqC s v = 0 :=
      le_antisymm hle (gagliardoSeminormSqC_nonneg s v)
    have hlint0 : gagliardoLIntegralC s v = 0 := by
      have hfin : gagliardoLIntegralC s v ≠ ⊤ := gagliardoLIntegralC_schwartz_ne_top hs₀ hs₁ f
      rw [← ENNReal.ofReal_toReal hfin, ← gagliardoSeminormSqC_def, hz, ENNReal.ofReal_zero]
    rw [gagliardoLIntegralC_eq_mul_fourier hs₀ hs₁ v] at hlint0
    have hint0 :
        (∫⁻ ξ : E, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖(𝓕 v) ξ‖ₑ ^ 2) = 0 :=
      (mul_eq_zero.mp hlint0).resolve_left (gagliardoConst_pos (E := E) s).ne'
    have hae_meas : AEMeasurable
        (fun ξ : E ↦ ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖(𝓕 v) ξ‖ₑ ^ 2) volume :=
      (by fun_prop : Measurable fun ξ : E ↦
        ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s))).aemeasurable.mul
        ((Lp.aestronglyMeasurable (𝓕 v)).eNorm.pow_const 2)
    have hae0 := (lintegral_eq_zero_iff' hae_meas).mp hint0
    have hzero_ae : ∀ᵐ ξ : E ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
    have hF0 : 𝓕 v = 0 := by
      refine Lp.ext ?_
      filter_upwards [hae0, hzero_ae, Lp.coeFn_zero ℂ 2 (volume : Measure E)] with ξ h1 hξ h2
      rw [Pi.zero_apply] at h1
      have hpos_w : ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr
          (Real.rpow_pos_of_pos (mul_pos (by positivity) (norm_pos_iff.mpr hξ)) _)).ne'
      have hnorm0 : ‖(𝓕 v) ξ‖ₑ ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left hpos_w
      have he0 : ‖(𝓕 v) ξ‖ₑ = 0 := by
        simpa [sq_eq_zero_iff] using hnorm0
      rw [h2, Pi.zero_apply]
      exact eNorm_eq_zero.mp he0
    have hfn : ‖v‖ = 0 := by
      rw [← Lp.norm_fourier_eq, hF0, norm_zero]
    exact hlp_pos.ne' hfn
  obtain ⟨c₁, _, hc₁, _, heq⟩ := dyadicBesovH2_norm_equiv_fractional (E := E) hs₀ hs₁ φ
  have hbesov_pos : 0 < dyadicBesovH2NormSqSchwartz φ s f := by
    have hlo := (heq f).2.1
    have hpos : 0 < c₁ * (‖f.toLp 2‖ ^ 2 + gagliardoSeminormSqC s (f.toLp 2)) := by positivity
    exact lt_of_lt_of_le hpos hlo
  exact ⟨f, hlp_pos, hgag_pos, hbesov_pos⟩

end Witness

end PaperLib.FractionalSobolev
