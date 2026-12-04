module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Dynamics.DifferenceEquation.CubicElimination
import PaperLib.Dynamics.DifferenceEquation.LinearCanonicalizer
import PaperLib.Dynamics.DifferenceEquation.PolarParamDiff
import PaperLib.Dynamics.DifferenceEquation.TaylorNormalForm
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-!
# Polar Normal-Form Reduction for Supercritical Neimark–Sacker Bifurcation

This module constructs the parameter-dependent linear canonicalizer `P(μ)`, the
parameter-independent quadratic/cubic normal-form coordinate transformation `Φ`, and its
Banach-contraction inverse `ψ` that conjugate a smooth planar discrete-time family
`p ↦ F μ p` near a non-hyperbolic unit-circle rotation to the cubic complex normal form
`w ↦ λ(μ) w + d₁ ‖w‖² w + E(μ, w)` with quantitative remainder and Lipschitz estimates under
standard Lean axioms.

## Main declarations

- `Dynamics.ns_supercritical_polar_reduction`: reduces a `C^5` planar map `F μ` near
  `(0, (0, 0))` under transversal crossing (`d 0 = 1`, `deriv d 0 > 0`) and non-resonance up to
  order `4` to cubic polar normal form with `Re(μ₀⁻¹ d₁) = a₁(0)`, bi-Lipschitz coordinate
  charts `χ μ` and `χ_inv μ`, `O(ε(μ) ‖w‖² + ‖w‖⁴)` remainder bounds, and `O(ε(μ) r + r³)`
  local Lipschitz estimates on `closedBall 0 r`.
-/

public section

open Filter Metric Set Topology

namespace Dynamics

section PolarReduction

/-- Polar normal-form reduction for a `C^5` planar discrete-time family undergoing a
supercritical Neimark–Sacker bifurcation at `μ = 0`: reduces `F μ` on a small neighborhood of
`(0, 0)` via bi-Lipschitz coordinate charts `χ μ` and `χ_inv μ` to the cubic normal form
`T μ w = λ(μ) w + d₁ ‖w‖² w + E μ w` with `Re(μ₀⁻¹ d₁) = a₁(0) < 0` and quantitative
remainder and Lipschitz estimates under standard Lean axioms. -/
theorem ns_supercritical_polar_reduction
    {F : ℝ → ℝ × ℝ → ℝ × ℝ} {d : ℝ → ℝ} {α₀ β₀ r_μ r_x : ℝ}
    (hr_μ : 0 < r_μ) (hr_x : 0 < r_x)
    (hF_smooth : ContDiffOn ℝ 5 (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2)
      (Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball ((0, 0) : ℝ × ℝ) r_x))
    (hF_fix : ∀ μ ∈ Metric.ball (0 : ℝ) r_μ, F μ (0, 0) = (0, 0))
    (hd_smooth : ContDiffOn ℝ 2 d (Metric.ball (0 : ℝ) r_μ))
    (hd_zero : d 0 = 1)
    (hd_trans : 0 < deriv d 0)
    (hdet : ∀ μ ∈ Metric.ball (0 : ℝ) r_μ,
      (fderiv ℝ (F μ) (0, 0) (1, 0)).1 * (fderiv ℝ (F μ) (0, 0) (0, 1)).2 -
        (fderiv ℝ (F μ) (0, 0) (0, 1)).1 * (fderiv ℝ (F μ) (0, 0) (1, 0)).2 =
          (d μ) ^ 2)
    (hβ₀ : 0 < β₀)
    (hunit : α₀ ^ 2 + β₀ ^ 2 = 1)
    (hrot : ∀ v : ℝ × ℝ,
      fderiv ℝ (F 0) (0, 0) v = (α₀ * v.1 - β₀ * v.2, β₀ * v.1 + α₀ * v.2))
    (hnonres : ∀ m : ℕ, 1 ≤ m → m ≤ 4 → (⟨α₀, β₀⟩ : ℂ) ^ m ≠ 1)
    (hlyap :
      let μ₀ : ℂ := ⟨α₀, β₀⟩
      let μ₀Conj : ℂ := ⟨α₀, -β₀⟩
      let d2 := iteratedFDeriv ℝ 2 (F 0) (0, 0)
      let d3 := iteratedFDeriv ℝ 3 (F 0) (0, 0)
      let fXX : ℝ := (d2 ![(1, 0), (1, 0)]).1
      let fXY : ℝ := (d2 ![(1, 0), (0, 1)]).1
      let fYY : ℝ := (d2 ![(0, 1), (0, 1)]).1
      let gXX : ℝ := (d2 ![(1, 0), (1, 0)]).2
      let gXY : ℝ := (d2 ![(1, 0), (0, 1)]).2
      let gYY : ℝ := (d2 ![(0, 1), (0, 1)]).2
      let fXXX : ℝ := (d3 ![(1, 0), (1, 0), (1, 0)]).1
      let fXXY : ℝ := (d3 ![(1, 0), (1, 0), (0, 1)]).1
      let fXYY : ℝ := (d3 ![(1, 0), (0, 1), (0, 1)]).1
      let fYYY : ℝ := (d3 ![(0, 1), (0, 1), (0, 1)]).1
      let gXXX : ℝ := (d3 ![(1, 0), (1, 0), (1, 0)]).2
      let gXXY : ℝ := (d3 ![(1, 0), (1, 0), (0, 1)]).2
      let gXYY : ℝ := (d3 ![(1, 0), (0, 1), (0, 1)]).2
      let gYYY : ℝ := (d3 ![(0, 1), (0, 1), (0, 1)]).2
      let g20 : ℂ := (((fXX - fYY + 2 * gXY) / 8 : ℝ) : ℂ) +
        Complex.I * (((gXX - gYY - 2 * fXY) / 8 : ℝ) : ℂ)
      let g11 : ℂ := (((fXX + fYY) / 4 : ℝ) : ℂ) +
        Complex.I * (((gXX + gYY) / 4 : ℝ) : ℂ)
      let g02 : ℂ := (((fXX - fYY - 2 * gXY) / 8 : ℝ) : ℂ) +
        Complex.I * (((gXX - gYY + 2 * fXY) / 8 : ℝ) : ℂ)
      let g21 : ℂ := (((fXXX + fXYY + gXXY + gYYY) / 16 : ℝ) : ℂ) +
        Complex.I * (((gXXX + gXYY - fXXY - fYYY) / 16 : ℝ) : ℂ)
      0 - (((1 - 2 * μ₀) * μ₀Conj ^ 2 / (1 - μ₀) * g11 * g20).re) -
        (1 / 2 : ℝ) * Complex.normSq g11 - Complex.normSq g02 + (μ₀Conj * g21).re < 0) :
    ∃ r_p ∈ Set.Ioo (0 : ℝ) r_μ, ∃ r₀ ∈ Set.Ioo (0 : ℝ) r_x, ∃ R₀ > (0 : ℝ),
      ∃ M ≥ (0 : ℝ), ∃ α_min > (0 : ℝ), ∃ α_max ≥ α_min, ∃ D₁ ≥ α_max,
      ∃ c_lo > (0 : ℝ), ∃ c_hi ≥ c_lo, ∃ C_ε > (0 : ℝ),
      ∃ (d₁ : ℂ) (lam : ℝ → ℂ) (T : ℝ → ℂ → ℂ) (E : ℝ → ℂ → ℂ)
        (χ : ℝ → (ℝ × ℝ) → ℂ) (χ_inv : ℝ → ℂ → ℝ × ℝ),
        ∀ μ ∈ Set.Ioo (0 : ℝ) r_p,
          let ε := ‖lam μ‖ - 1
          0 < ε ∧ ε ≤ C_ε * μ ∧
          -α_max ≤ ((lam μ)⁻¹ * d₁).re ∧ ((lam μ)⁻¹ * d₁).re ≤ -α_min ∧
          ‖(lam μ)⁻¹ * d₁‖ ≤ D₁ ∧
          (∀ w : ℂ, T μ w = lam μ * w + d₁ * ((‖w‖ ^ 2 : ℝ) : ℂ) * w + E μ w) ∧
          (∀ w ∈ Metric.closedBall (0 : ℂ) R₀, ‖E μ w‖ ≤ M * (ε * ‖w‖ ^ 2 + ‖w‖ ^ 4)) ∧
          (∀ r ∈ Set.Icc (0 : ℝ) R₀,
            ∀ w₁ ∈ Metric.closedBall (0 : ℂ) r, ∀ w₂ ∈ Metric.closedBall (0 : ℂ) r,
              ‖E μ w₁ - E μ w₂‖ ≤ M * (ε * r + r ^ 3) * ‖w₁ - w₂‖) ∧
          Continuous (χ_inv μ) ∧
          ContinuousOn (χ μ) (Metric.ball ((0, 0) : ℝ × ℝ) r₀) ∧
          χ_inv μ 0 = (0, 0) ∧
          (∀ w ∈ Metric.closedBall (0 : ℂ) R₀,
            χ_inv μ w ∈ Metric.ball ((0, 0) : ℝ × ℝ) r₀ ∧
            χ μ (χ_inv μ w) = w ∧
            F μ (χ_inv μ w) = χ_inv μ (T μ w)) ∧
          (∀ p ∈ Metric.ball ((0, 0) : ℝ × ℝ) r₀, χ_inv μ (χ μ p) = p) ∧
          (∀ p₁ ∈ Metric.ball ((0, 0) : ℝ × ℝ) r₀,
            ∀ p₂ ∈ Metric.ball ((0, 0) : ℝ × ℝ) r₀,
              c_lo * ‖χ μ p₁ - χ μ p₂‖ ≤ ‖p₁ - p₂‖ ∧
              ‖p₁ - p₂‖ ≤ c_hi * ‖χ μ p₁ - χ μ p₂‖) ∧
          (∀ w₁ ∈ Metric.closedBall (0 : ℂ) R₀,
            ∀ w₂ ∈ Metric.closedBall (0 : ℂ) R₀,
              c_lo * ‖w₁ - w₂‖ ≤ ‖χ_inv μ w₁ - χ_inv μ w₂‖ ∧
              ‖χ_inv μ w₁ - χ_inv μ w₂‖ ≤ c_hi * ‖w₁ - w₂‖) := by
  let ι := Complex.equivRealProdCLM
  let μ₀ : ℂ := ⟨α₀, β₀⟩
  let μ₀Conj : ℂ := starRingEnd ℂ μ₀
  have hμ₀Conj_eq : μ₀Conj = ⟨α₀, -β₀⟩ := by
    apply Complex.ext <;> simp [μ₀Conj, μ₀]
  have hμ₀_unit : μ₀.re ^ 2 + μ₀.im ^ 2 = 1 := by simpa [μ₀] using hunit
  have hnorm_μ₀ : ‖μ₀‖ = 1 := by
    rw [Complex.norm_def, show Complex.normSq μ₀ = 1 by
      simp only [Complex.normSq_apply]; linear_combination hμ₀_unit, Real.sqrt_one]
  have hμ₀_ne : μ₀ ≠ 0 := by
    intro h; rw [h, norm_zero] at hnorm_μ₀; norm_num at hnorm_μ₀
  let r_y : ℝ := min (r_x / 3) 1
  have hr_y : 0 < r_y := lt_min (by positivity) (by norm_num)
  have h32ry : (3 / 2 : ℝ) * r_y ≤ r_x / 2 := by
    have : r_y ≤ r_x / 3 := min_le_left _ _
    linarith only [this]
  have hry_rx : r_y ≤ r_x / 2 := by linarith only [h32ry, hr_y]
  have hF0_smooth : ContDiffOn ℝ 5 (F 0) (Metric.ball ((0, 0) : ℝ × ℝ) r_x) :=
    hF_smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun x hx ↦
      ⟨Metric.mem_ball_self hr_μ, hx⟩
  let d2 := iteratedFDeriv ℝ 2 (F 0) (0, 0)
  let d3 := iteratedFDeriv ℝ 3 (F 0) (0, 0)
  let fXX : ℝ := (d2 ![(1, 0), (1, 0)]).1
  let fXY : ℝ := (d2 ![(1, 0), (0, 1)]).1
  let fYY : ℝ := (d2 ![(0, 1), (0, 1)]).1
  let gXX : ℝ := (d2 ![(1, 0), (1, 0)]).2
  let gXY : ℝ := (d2 ![(1, 0), (0, 1)]).2
  let gYY : ℝ := (d2 ![(0, 1), (0, 1)]).2
  let fXXX : ℝ := (d3 ![(1, 0), (1, 0), (1, 0)]).1
  let fXXY : ℝ := (d3 ![(1, 0), (1, 0), (0, 1)]).1
  let fXYY : ℝ := (d3 ![(1, 0), (0, 1), (0, 1)]).1
  let fYYY : ℝ := (d3 ![(0, 1), (0, 1), (0, 1)]).1
  let gXXX : ℝ := (d3 ![(1, 0), (1, 0), (1, 0)]).2
  let gXXY : ℝ := (d3 ![(1, 0), (1, 0), (0, 1)]).2
  let gXYY : ℝ := (d3 ![(1, 0), (0, 1), (0, 1)]).2
  let gYYY : ℝ := (d3 ![(0, 1), (0, 1), (0, 1)]).2
  let g20 : ℂ := (((fXX - fYY + 2 * gXY) / 8 : ℝ) : ℂ) +
    Complex.I * (((gXX - gYY - 2 * fXY) / 8 : ℝ) : ℂ)
  let g11 : ℂ := (((fXX + fYY) / 4 : ℝ) : ℂ) +
    Complex.I * (((gXX + gYY) / 4 : ℝ) : ℂ)
  let g02 : ℂ := (((fXX - fYY - 2 * gXY) / 8 : ℝ) : ℂ) +
    Complex.I * (((gXX - gYY + 2 * fXY) / 8 : ℝ) : ℂ)
  let g30 : ℂ := (((fXXX - 3 * fXYY + 3 * gXXY - gYYY) / 48 : ℝ) : ℂ) +
    Complex.I * (((gXXX - 3 * gXYY - 3 * fXXY + fYYY) / 48 : ℝ) : ℂ)
  let g21 : ℂ := (((fXXX + fXYY + gXXY + gYYY) / 16 : ℝ) : ℂ) +
    Complex.I * (((gXXX + gXYY - fXXY - fYYY) / 16 : ℝ) : ℂ)
  let g12 : ℂ := (((fXXX + fXYY - gXXY - gYYY) / 16 : ℝ) : ℂ) +
    Complex.I * (((gXXX + gXYY + fXXY + fYYY) / 16 : ℝ) : ℂ)
  let g03 : ℂ := (((fXXX - 3 * fXYY - 3 * gXXY + gYYY) / 48 : ℝ) : ℂ) +
    Complex.I * (((gXXX - 3 * gXYY + 3 * fXXY - fYYY) / 48 : ℝ) : ℂ)
  let f0 : ℂ → ℂ := fun z ↦ ι.symm (F 0 (ι z))
  let R4 : ℂ → ℂ := fun z ↦
    f0 z - (μ₀ * z + deg2Poly g20 g11 g02 z + deg3Poly g30 g21 g12 g03 z)
  obtain ⟨M4, hM4_nn, hR4_lip, _⟩ := planar_cubic_taylor_remainder hr_x hr_y hry_rx
    hF0_smooth (hF_fix 0 (Metric.mem_ball_self hr_μ)) hrot
  let h20 := g20 / (μ₀ ^ 2 - μ₀)
  let h11 := g11 / (1 - μ₀)
  let h02 := g02 / (μ₀Conj ^ 2 - μ₀)
  let h30 := (2 * g20 * h20 + g11 * starRingEnd ℂ h02 + g30) / (μ₀ ^ 3 - μ₀)
  let h12 := (2 * g20 * h02 + g11 * starRingEnd ℂ h20 + g11 * h11 +
    2 * g02 * starRingEnd ℂ h11 + g12) / (μ₀Conj - μ₀)
  let h03 := (g11 * h02 + 2 * g02 * starRingEnd ℂ h20 + g03) / (μ₀Conj ^ 3 - μ₀)
  let d₁ := 2 * g20 * h11 + g11 * starRingEnd ℂ h11 + g11 * h20 +
    2 * g02 * starRingEnd ℂ h02 + g21
  let Φ : ℂ → ℂ := fun w ↦ w + polyH23 h20 h11 h02 h30 h12 h03 w
  let Q : ℂ → ℂ := fun z ↦ deg2Poly g20 g11 g02 z
  let K : ℂ → ℂ := fun z ↦ deg3Poly g30 g21 g12 g03 z
  let rem₀ : ℂ → ℂ := fun w ↦
    (μ₀ * Φ w + Q (Φ w) + K (Φ w)) - Φ (μ₀ * w + d₁ * ((‖w‖ ^ 2 : ℝ) : ℂ) * w)
  obtain ⟨C_rem, _, _, hrem0_lip⟩ :=
    ns_cubic_normalForm_elim μ₀ g20 g11 g02 g30 g21 g12 g03 hμ₀_unit hnonres
  have hlyap_re : (μ₀⁻¹ * d₁).re < 0 := by
    have hid := ns_cubic_normalForm_re_lyapunov μ₀ g20 g11 g02 g21 hμ₀_unit hnonres
    have hconj_eq : starRingEnd ℂ μ₀ = ⟨α₀, -β₀⟩ := hμ₀Conj_eq
    rw [hid, hconj_eq]
    exact hlyap
  let a₁₀ : ℝ := (μ₀⁻¹ * d₁).re
  let α_min : ℝ := -a₁₀ / 2
  let α_max : ℝ := -3 * a₁₀ / 2
  let D₁ : ℝ := 2 * ‖μ₀⁻¹ * d₁‖ + 1
  have hα_min : 0 < α_min := by dsimp [α_min, a₁₀]; linarith only [hlyap_re]
  have hα_le : α_min ≤ α_max := by dsimp [α_min, α_max]; linarith only [hlyap_re]
  have hD₁ : α_max ≤ D₁ := by
    have hre : -a₁₀ ≤ ‖μ₀⁻¹ * d₁‖ := by
      calc -a₁₀ ≤ |a₁₀| := neg_le_abs a₁₀
        _ ≤ ‖μ₀⁻¹ * d₁‖ := Complex.abs_re_le_norm _
    dsimp [α_max, D₁]; linarith only [hre, norm_nonneg (μ₀⁻¹ * d₁)]
  let cH₂ := ‖h20‖ + ‖h11‖ + ‖h02‖
  let cH₃ := ‖h30‖ + ‖h12‖ + ‖h03‖
  let R_Φ : ℝ := min (1 / (24 * (cH₂ + 1))) (min (1 / (48 * (cH₃ + 1))) (min (r_y / 2) 1))
  have hR_Φ : 0 < R_Φ := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
    (by norm_num)))
  have hR_Φ1 : R_Φ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hH_contr : 3 * cH₂ * R_Φ + 6 * cH₃ * R_Φ ^ 2 ≤ 1 / 4 := by
    have h1 : 3 * cH₂ * R_Φ ≤ 1 / 8 := by
      have hr1 : R_Φ ≤ 1 / (24 * (cH₂ + 1)) := min_le_left _ _
      calc 3 * cH₂ * R_Φ ≤ 3 * (cH₂ + 1) * (1 / (24 * (cH₂ + 1))) :=
            mul_le_mul (by linarith only [show 0 ≤ cH₂ by positivity]) hr1 hR_Φ.le (by positivity)
        _ = 1 / 8 := by field_simp [show cH₂ + 1 ≠ 0 by positivity]; norm_num
    have h2 : 6 * cH₃ * R_Φ ^ 2 ≤ 1 / 8 := by
      have hr2 : R_Φ ≤ 1 / (48 * (cH₃ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
      have hsq : R_Φ ^ 2 ≤ R_Φ := by simpa [sq] using mul_le_of_le_one_right hR_Φ.le hR_Φ1
      calc 6 * cH₃ * R_Φ ^ 2 ≤ 6 * (cH₃ + 1) * R_Φ :=
            mul_le_mul (by linarith only [show 0 ≤ cH₃ by positivity]) hsq (sq_nonneg _)
              (by positivity)
        _ ≤ 6 * (cH₃ + 1) * (1 / (48 * (cH₃ + 1))) :=
            mul_le_mul_of_nonneg_left hr2 (by positivity)
        _ = 1 / 8 := by field_simp [show cH₃ + 1 ≠ 0 by positivity]; norm_num
    linarith only [h1, h2]
  obtain ⟨ψ, hΦ_bilip, hψ_mem, hψ_right, hψ_left⟩ :=
    near_identity_cubic_inverse h20 h11 h02 h30 h12 h03 hR_Φ (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
      hH_contr
  have hψ0 : ψ 0 = 0 := by
    have h0Φ : Φ 0 = 0 := by simp [Φ]
    have h0m : Φ 0 ∈ Metric.closedBall (0 : ℂ) (R_Φ / 2) := by
      rw [h0Φ]; exact Metric.mem_closedBall_self (by positivity)
    simpa [h0Φ] using hψ_left 0 (Metric.mem_closedBall_self hR_Φ.le) h0m
  obtain ⟨r_c, hr_c_mem, C_P, hCP_nn, C_lam, hClam_nn, C_μ, hCμ_pos, hcanon_closed, hcanon_pos⟩ :=
    linear_canonicalizer_family hr_μ hr_x hF_smooth hd_smooth hd_zero hd_trans hdet hβ₀ hunit hrot
  let A_lin : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun μ ↦ fderiv ℝ (F μ) (0, 0)
  let α : ℝ → ℝ := fun μ ↦ ((A_lin μ (1, 0)).1 + (A_lin μ (0, 1)).2) / 2
  let β : ℝ → ℝ := fun μ ↦ Real.sqrt (d μ ^ 2 - α μ ^ 2)
  let P : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    fun μ ↦ linCanonP (((A_lin μ (1, 0)).1 - α μ) / β μ) ((A_lin μ (1, 0)).2 / β μ)
  let P_inv : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    fun μ ↦ linCanonP (-(((A_lin μ (1, 0)).1 - α μ) / (A_lin μ (1, 0)).2))
      (β μ / (A_lin μ (1, 0)).2)
  let lam : ℝ → ℂ := fun μ ↦ ⟨α μ, β μ⟩
  let r₁ : ℝ := min (r_c / 2) (min (1 / (2 * (C_P + 1)))
    (min (1 / (4 * (C_lam + 1))) (-a₁₀ / (4 * (C_lam + 1) * (‖d₁‖ + 1)))))
  have hr_c_pos : 0 < r_c := hr_c_mem.1
  have ha10_neg : a₁₀ < 0 := hlyap_re
  have hr₁_pos : 0 < r₁ := lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (div_pos (by linarith only [ha10_neg]) (by positivity))))
  have hr₁_rc : r₁ < r_c := lt_of_le_of_lt (min_le_left _ _) (by linarith only [hr_c_mem.1])
  have hr₁_lt : r₁ < r_μ := hr₁_rc.trans hr_c_mem.2
  have hCPr₁ : C_P * r₁ ≤ 1 / 2 := by
    have h1 : r₁ ≤ 1 / (2 * (C_P + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    calc C_P * r₁ ≤ (C_P + 1) * (1 / (2 * (C_P + 1))) :=
          mul_le_mul (by linarith only [hCP_nn]) h1 hr₁_pos.le (by positivity)
      _ = 1 / 2 := by field_simp [show C_P + 1 ≠ 0 by positivity]
  have hClamr₁ : C_lam * r₁ ≤ 1 / 4 := by
    have h1 : r₁ ≤ 1 / (4 * (C_lam + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    calc C_lam * r₁ ≤ (C_lam + 1) * (1 / (4 * (C_lam + 1))) :=
          mul_le_mul (by linarith only [hClam_nn]) h1 hr₁_pos.le (by positivity)
      _ = 1 / 4 := by field_simp [show C_lam + 1 ≠ 0 by positivity]
  have hre_r₁ : (4 / 3 : ℝ) * C_lam * ‖d₁‖ * r₁ ≤ α_min := by
    have h1 : r₁ ≤ -a₁₀ / (4 * (C_lam + 1) * (‖d₁‖ + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    calc (4 / 3 : ℝ) * C_lam * ‖d₁‖ * r₁
        ≤ 2 * (C_lam + 1) * (‖d₁‖ + 1) * (-a₁₀ / (4 * (C_lam + 1) * (‖d₁‖ + 1))) := by
          refine mul_le_mul ?_ h1 hr₁_pos.le (by positivity)
          calc (4 / 3 : ℝ) * C_lam * ‖d₁‖
              ≤ (2 * (C_lam + 1)) * (‖d₁‖ + 1) :=
                mul_le_mul (by linarith only [hClam_nn]) (by linarith only [norm_nonneg d₁])
                  (norm_nonneg d₁) (by positivity)
            _ = 2 * (C_lam + 1) * (‖d₁‖ + 1) := by ring
      _ = -a₁₀ / 2 := by
          have hc1 : C_lam + 1 ≠ 0 := by positivity
          have hd1 : ‖d₁‖ + 1 ≠ 0 := by positivity
          field_simp [hc1, hd1]
          ring
  have hP_hyp : ∀ μ ∈ Metric.closedBall (0 : ℝ) r₁,
      P μ 0 = 0 ∧ P_inv μ 0 = 0 ∧
      (∀ p, P μ (P_inv μ p) = p) ∧ (∀ p, P_inv μ (P μ p) = p) ∧
      (∀ z : ℂ, ι.symm (P_inv μ (fderiv ℝ (F μ) (0, 0) (P μ (ι z)))) = lam μ * z) ∧
      ‖P μ - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ C_P * |μ| ∧
      ‖P_inv μ - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ C_P * |μ| ∧
      ‖lam μ - μ₀‖ ≤ C_lam * |μ| := by
    intro μ hμ
    have hc := hcanon_closed μ (Metric.closedBall_subset_closedBall hr₁_rc.le hμ)
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1⟩
  obtain ⟨C_g, hCg_nn, hg_lip⟩ := planar_param_conjugacy_diff_bound
    hr₁_pos hr₁_lt hr_y h32ry hCP_nn hCPr₁ hF_smooth hP_hyp
  let DF : ℝ → (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun μ x ↦ fderiv ℝ (F μ) x
  have hDF_smooth : ContDiffOn ℝ 4 (Function.uncurry DF)
      (Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball ((0, 0) : ℝ × ℝ) r_x) :=
    ContDiffOn.fderiv_right Metric.isOpen_ball hF_smooth
  let K_set : Set (ℝ × (ℝ × ℝ)) :=
    Metric.closedBall (0 : ℝ) r₁ ×ˢ Metric.closedBall ((0, 0) : ℝ × ℝ) (r_x / 2)
  have hK_sub : K_set ⊆ Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball ((0, 0) : ℝ × ℝ) r_x :=
    Set.prod_mono (Metric.closedBall_subset_ball hr₁_lt)
      (Metric.closedBall_subset_ball (by linarith only [hr_x]))
  obtain ⟨B₁, hB₁_nn, hB₁_bd⟩ := hDF_smooth.exists_nonneg_bound_iteratedFDeriv_of_isOpen
    (Metric.isOpen_ball.prod Metric.isOpen_ball)
    ((isCompact_closedBall (0 : ℝ) r₁).prod (isCompact_closedBall _ _)) hK_sub
  let C_ft : ℝ := (9 / 2 : ℝ) * B₁ + 1
  have hCft_pos : 0 < C_ft := by positivity
  let ftilde : ℝ → ℂ → ℂ := fun μ z ↦ ι.symm (P_inv μ (F μ (P μ (ι z))))
  have hft_bd : ∀ μ ∈ Metric.closedBall (0 : ℝ) r₁,
      ∀ z ∈ Metric.closedBall (0 : ℂ) (r_y / 2), ‖ftilde μ z‖ ≤ C_ft * ‖z‖ := by
    intro μ hμ z hz
    have hμ_r : |μ| ≤ r₁ := by simpa [Metric.mem_closedBall, Real.dist_eq] using hμ
    have hc := hcanon_closed μ (Metric.closedBall_subset_closedBall hr₁_rc.le hμ)
    have hP_half : ‖P μ - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ 1 / 2 :=
      hc.2.2.2.2.2.1.trans ((mul_le_mul_of_nonneg_left hμ_r hCP_nn).trans hCPr₁)
    have hPinv_half : ‖P_inv μ - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ 1 / 2 :=
      hc.2.2.2.2.2.2.1.trans ((mul_le_mul_of_nonneg_left hμ_r hCP_nn).trans hCPr₁)
    have hz_ry : ‖z‖ ≤ r_y / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hPz_norm : ‖P μ (ι z)‖ ≤ (3 / 2 : ℝ) * ‖z‖ :=
      (clm_near_id_bounds hP_half (ι z)).2.trans
        (mul_le_mul_of_nonneg_left (norm_equivRealProdCLM_le z) (by norm_num))
    have hPz_mem : P μ (ι z) ∈ Metric.closedBall ((0, 0) : ℝ × ℝ) (r_x / 2) := by
      have h1 : ‖P μ (ι z)‖ ≤ r_x / 2 :=
        calc ‖P μ (ι z)‖ ≤ (3 / 2 : ℝ) * ‖z‖ := hPz_norm
          _ ≤ (3 / 2 : ℝ) * (r_y / 2) := mul_le_mul_of_nonneg_left hz_ry (by norm_num)
          _ ≤ (3 / 2 : ℝ) * r_y :=
              mul_le_mul_of_nonneg_left (half_le_self hr_y.le) (by norm_num)
          _ ≤ r_x / 2 := h32ry
      simpa [show ((0, 0) : ℝ × ℝ) = 0 from rfl, Metric.mem_closedBall, dist_zero_right] using h1
    have hFμ_smooth : ContDiffOn ℝ 5 (F μ) (Metric.ball ((0, 0) : ℝ × ℝ) r_x) :=
      hF_smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun x hx ↦
        ⟨Metric.closedBall_subset_ball hr₁_lt hμ, hx⟩
    have hFμ_diff : ∀ x ∈ Metric.closedBall ((0, 0) : ℝ × ℝ) (r_x / 2),
        DifferentiableAt ℝ (F μ) x :=
      fun x hx ↦ (hFμ_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds
        (Metric.closedBall_subset_ball (by linarith only [hr_x]) hx))).differentiableAt
        (by norm_num)
    have hDF_bd : ∀ x ∈ Metric.closedBall ((0, 0) : ℝ × ℝ) (r_x / 2), ‖fderiv ℝ (F μ) x‖ ≤ B₁ :=
      fun x hx ↦ by
        simpa [DF, norm_iteratedFDeriv_zero] using hB₁_bd 0 (by norm_num) (μ, x) ⟨hμ, hx⟩
    have hmvt := (convex_closedBall ((0, 0) : ℝ × ℝ) (r_x / 2)).norm_image_sub_le_of_norm_fderiv_le
      hFμ_diff hDF_bd (Metric.mem_closedBall_self (by positivity)) hPz_mem
    rw [hF_fix μ (Metric.closedBall_subset_ball hr₁_lt hμ),
      show ((0, 0) : ℝ × ℝ) = 0 from rfl, sub_zero, sub_zero] at hmvt
    have hFPz : ‖F μ (P μ (ι z))‖ ≤ B₁ * ((3 / 2 : ℝ) * ‖z‖) :=
      hmvt.trans (mul_le_mul_of_nonneg_left hPz_norm hB₁_nn)
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    calc ‖ftilde μ z‖
        ≤ Real.sqrt 2 * ‖P_inv μ (F μ (P μ (ι z)))‖ := norm_equivRealProdCLM_symm_le _
      _ ≤ 2 * ((3 / 2 : ℝ) * ‖F μ (P μ (ι z))‖) :=
          mul_le_mul hsqrt2 (clm_near_id_bounds hPinv_half _).2 (norm_nonneg _) (by norm_num)
      _ = 3 * ‖F μ (P μ (ι z))‖ := by ring
      _ ≤ 3 * (B₁ * ((3 / 2 : ℝ) * ‖z‖)) := mul_le_mul_of_nonneg_left hFPz (by norm_num)
      _ = (9 / 2 : ℝ) * B₁ * ‖z‖ := by ring
      _ ≤ C_ft * ‖z‖ :=
          mul_le_mul_of_nonneg_right (by dsimp [C_ft]; linarith only []) (norm_nonneg z)
  let C_ρ : ℝ := max ((5 / 3 : ℝ) * C_ft) (3 / 2)
  have hCρ_pos : 0 < C_ρ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let r₀ : ℝ := min (r_x / 2) (R_Φ / 6)
  have hr₀_mem : r₀ ∈ Set.Ioo (0 : ℝ) r_x :=
    ⟨lt_min (by positivity) (by positivity), lt_of_le_of_lt (min_le_left _ _)
      (by linarith only [hr_x])⟩
  let R₀ : ℝ := min (r₀ / 4) (min (R_Φ / (4 * C_ρ)) (1 / (4 * (‖d₁‖ + 1))))
  have hR₀_pos : 0 < R₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hR₀1 : R₀ ≤ 1 := by
    have h1 : R₀ ≤ 1 / (4 * (‖d₁‖ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : (1 : ℝ) ≤ 4 * (‖d₁‖ + 1) := by linarith only [norm_nonneg d₁]
    exact h1.trans (div_le_one_of_le₀ h2 (by positivity))
  have hR₀_r₀ : R₀ ≤ r₀ / 4 := min_le_left _ _
  have hCρ_R₀ : C_ρ * R₀ ≤ R_Φ := by
    have h1 : R₀ ≤ R_Φ / (4 * C_ρ) := (min_le_right _ _).trans (min_le_left _ _)
    calc C_ρ * R₀ ≤ C_ρ * (R_Φ / (4 * C_ρ)) := mul_le_mul_of_nonneg_left h1 hCρ_pos.le
      _ = R_Φ / 4 := by field_simp [hCρ_pos.ne']
      _ ≤ R_Φ := by linarith only [hR_Φ]
  have h54R₀_ry : (5 / 4 : ℝ) * R₀ ≤ r_y / 2 := by
    have h1 : (5 / 4 : ℝ) * R₀ ≤ C_ρ * R₀ :=
      mul_le_mul_of_nonneg_right (le_trans (by norm_num) (le_max_right _ _)) hR₀_pos.le
    have h2 : R_Φ ≤ r_y / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    exact h1.trans (hCρ_R₀.trans h2)
  have hft_RΦ : C_ft * (5 / 4 : ℝ) * R₀ ≤ R_Φ / 2 := by
    have h1 : (5 / 3 : ℝ) * C_ft ≤ C_ρ := le_max_left _ _
    calc C_ft * (5 / 4 : ℝ) * R₀ = (3 / 4 : ℝ) * (((5 / 3 : ℝ) * C_ft) * R₀) := by ring
      _ ≤ (3 / 4 : ℝ) * (C_ρ * R₀) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hR₀_pos.le) (by norm_num)
      _ ≤ (3 / 4 : ℝ) * (R_Φ / 4) := by
          have h2 : C_ρ * R₀ ≤ R_Φ / 4 := by
            have h3 : R₀ ≤ R_Φ / (4 * C_ρ) := (min_le_right _ _).trans (min_le_left _ _)
            calc C_ρ * R₀ ≤ C_ρ * (R_Φ / (4 * C_ρ)) := mul_le_mul_of_nonneg_left h3 hCρ_pos.le
              _ = R_Φ / 4 := by field_simp [hCρ_pos.ne']
          linarith only [h2]
      _ ≤ R_Φ / 2 := by linarith only [hR_Φ]
  have hdR₀ : ‖d₁‖ * R₀ ^ 2 ≤ 1 / 4 := by
    have h1 : R₀ ≤ 1 / (4 * (‖d₁‖ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hsq : R₀ ^ 2 ≤ R₀ := by simpa [sq] using mul_le_of_le_one_right hR₀_pos.le hR₀1
    calc ‖d₁‖ * R₀ ^ 2 ≤ (‖d₁‖ + 1) * R₀ :=
          mul_le_mul (by linarith only [norm_nonneg d₁]) hsq (sq_nonneg _) (by positivity)
      _ ≤ (‖d₁‖ + 1) * (1 / (4 * (‖d₁‖ + 1))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 4 := by field_simp [show ‖d₁‖ + 1 ≠ 0 by positivity]
  have h3dR₀ : 3 * ‖d₁‖ * R₀ ^ 2 ≤ 1 := by linarith only [hdR₀]
  have hP0_id : P 0 = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    have h := (hP_hyp 0 (Metric.mem_closedBall_self hr₁_pos.le)).2.2.2.2.2.1
    simp only [abs_zero, mul_zero, norm_le_zero_iff] at h
    exact sub_eq_zero.mp h
  have hPinv0_id : P_inv 0 = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    have h := (hP_hyp 0 (Metric.mem_closedBall_self hr₁_pos.le)).2.2.2.2.2.2.1
    simp only [abs_zero, mul_zero, norm_le_zero_iff] at h
    exact sub_eq_zero.mp h
  have hftilde0_eq : ∀ z, ftilde 0 z = f0 z := fun z ↦ by
    simp only [ftilde, f0, hP0_id, hPinv0_id, ContinuousLinearMap.id_apply]
  obtain ⟨M, hM_nn, hRem_all⟩ := polar_normal_form_rem_bound
    μ₀ g20 g11 g02 g30 g21 g12 g03 h20 h11 h02 h30 h12 h03 d₁
    hnorm_μ₀ hR_Φ hR_Φ1 hR₀_pos hR₀1 h54R₀_ry hClam_nn hCμ_pos hCg_nn hCft_pos hM4_nn
    hH_contr hCρ_R₀ hft_RΦ hdR₀ h3dR₀ (Φ := Φ) (ψ := ψ) (ftilde0 := ftilde 0) (R4 := R4)
    (rem₀ := rem₀) (fun _ ↦ rfl)
    (fun w₁ hw₁ w₂ hw₂ ↦ ⟨by linarith only [(hΦ_bilip w₁ hw₁ w₂ hw₂).1],
      by linarith only [(hΦ_bilip w₁ hw₁ w₂ hw₂).2]⟩)
    hψ_mem hψ_right hψ0 (fun z ↦ by dsimp [R4]; rw [hftilde0_eq z]) hR4_lip
    (fun _ ↦ rfl) hrem0_lip
  let T : ℝ → ℂ → ℂ := fun μ w ↦ ψ (ftilde μ (Φ w))
  let E : ℝ → ℂ → ℂ := fun μ w ↦ T μ w - (lam μ * w + d₁ * ((‖w‖ ^ 2 : ℝ) : ℂ) * w)
  let χ : ℝ → (ℝ × ℝ) → ℂ := fun μ p ↦ ψ (ι.symm (P_inv μ p))
  let χ_inv : ℝ → ℂ → ℝ × ℝ := fun μ w ↦ P μ (ι (Φ w))
  let c_lo : ℝ := 3 / 16
  let c_hi : ℝ := 15 / 8
  let C_ε : ℝ := 3 * deriv d 0 / 2
  refine ⟨r₁, ⟨hr₁_pos, hr₁_lt⟩, r₀, hr₀_mem, R₀, hR₀_pos, M, hM_nn,
    α_min, hα_min, α_max, hα_le, D₁, hD₁, c_lo, by norm_num, c_hi, by norm_num,
    C_ε, by positivity, d₁, lam, T, E, χ, χ_inv, fun μ hμ ↦ ?_⟩
  have hμ_closed : μ ∈ Metric.closedBall (0 : ℝ) r₁ := by
    simp [Metric.mem_closedBall, abs_of_pos hμ.1, hμ.2.le]
  have hμ_rc : μ ∈ Set.Ioo (0 : ℝ) r_c := ⟨hμ.1, hμ.2.trans hr₁_rc⟩
  have hc_pos := hcanon_pos μ hμ_rc
  have hc_cl := hcanon_closed μ (Metric.closedBall_subset_closedBall hr₁_rc.le hμ_closed)
  have hε_eq : ‖lam μ‖ - 1 = d μ - 1 := by rw [hc_pos.2.2.2]; ring
  have hε_pos : 0 < ‖lam μ‖ - 1 := by rw [hε_eq]; exact hc_pos.1
  have hε_hi : ‖lam μ‖ - 1 ≤ C_ε * μ := by rw [hε_eq]; exact hc_pos.2.1
  have hμ_ε : |μ| ≤ C_μ * (‖lam μ‖ - 1) := by
    rw [abs_of_pos hμ.1, hε_eq]; exact hc_pos.2.2.1
  have hlam_diff : ‖lam μ - μ₀‖ ≤ C_lam * |μ| := hc_cl.2.2.2.2.2.2.2.1
  have hlam_14 : ‖lam μ - μ₀‖ ≤ 1 / 4 :=
    hlam_diff.trans ((mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall, Real.dist_eq] using hμ_closed) hClam_nn).trans hClamr₁)
  have hlam_bd : ‖lam μ‖ ≤ 5 / 4 := by
    have htri : ‖lam μ‖ ≤ ‖μ₀‖ + ‖lam μ - μ₀‖ := by
      have hid : lam μ = μ₀ + (lam μ - μ₀) := by ring
      calc ‖lam μ‖ = ‖μ₀ + (lam μ - μ₀)‖ := congrArg norm hid
        _ ≤ ‖μ₀‖ + ‖lam μ - μ₀‖ := norm_add_le _ _
    linarith only [htri, hnorm_μ₀, hlam_14]
  have hlam_lo : 3 / 4 ≤ ‖lam μ‖ := by
    have htri : ‖μ₀‖ ≤ ‖lam μ‖ + ‖lam μ - μ₀‖ := by
      have hid : μ₀ = lam μ - (lam μ - μ₀) := by ring
      calc ‖μ₀‖ = ‖lam μ - (lam μ - μ₀)‖ := congrArg norm hid
        _ ≤ ‖lam μ‖ + ‖lam μ - μ₀‖ := norm_sub_le _ _
    linarith only [htri, hnorm_μ₀, hlam_14]
  have hlam_ne : lam μ ≠ 0 := by
    intro h; rw [h, norm_zero] at hlam_lo; norm_num at hlam_lo
  have hinv_diff : ‖(lam μ)⁻¹ * d₁ - μ₀⁻¹ * d₁‖ ≤ α_min := by
    have hid : (lam μ)⁻¹ * d₁ - μ₀⁻¹ * d₁ = (μ₀ - lam μ) * (lam μ)⁻¹ * μ₀⁻¹ * d₁ := by
      field_simp [hlam_ne, hμ₀_ne]
    rw [hid, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, hnorm_μ₀, inv_one, mul_one,
      norm_sub_rev]
    calc ‖lam μ - μ₀‖ * ‖lam μ‖⁻¹ * ‖d₁‖
        ≤ (C_lam * |μ|) * (4 / 3 : ℝ) * ‖d₁‖ := by
          have hinv : ‖lam μ‖⁻¹ ≤ 4 / 3 :=
            inv_le_of_inv_le₀ (by norm_num) (by linarith only [hlam_lo])
          exact mul_le_mul (mul_le_mul hlam_diff hinv (by positivity) (by positivity))
            le_rfl (norm_nonneg _) (by positivity)
      _ = (4 / 3 : ℝ) * C_lam * ‖d₁‖ * |μ| := by ring
      _ ≤ (4 / 3 : ℝ) * C_lam * ‖d₁‖ * r₁ := by
          have hμr : |μ| ≤ r₁ := by simpa [Metric.mem_closedBall, Real.dist_eq] using hμ_closed
          exact mul_le_mul_of_nonneg_left hμr (by positivity)
      _ ≤ α_min := hre_r₁
  have hre_diff : |((lam μ)⁻¹ * d₁).re - a₁₀| ≤ α_min := by
    calc |((lam μ)⁻¹ * d₁).re - a₁₀| = |((lam μ)⁻¹ * d₁ - μ₀⁻¹ * d₁).re| := by
          simp only [Complex.sub_re, a₁₀]
      _ ≤ ‖(lam μ)⁻¹ * d₁ - μ₀⁻¹ * d₁‖ := Complex.abs_re_le_norm _
      _ ≤ α_min := hinv_diff
  have hre_lo : -α_max ≤ ((lam μ)⁻¹ * d₁).re := by
    have h1 := (abs_le.mp hre_diff).1
    dsimp only [α_min, α_max, a₁₀] at h1 ⊢
    linarith only [h1]
  have hre_hi : ((lam μ)⁻¹ * d₁).re ≤ -α_min := by
    have h1 := (abs_le.mp hre_diff).2
    dsimp only [α_min, a₁₀] at h1 ⊢
    linarith only [h1]
  have hd1_norm : ‖(lam μ)⁻¹ * d₁‖ ≤ D₁ := by
    have htri : ‖(lam μ)⁻¹ * d₁‖ ≤ ‖μ₀⁻¹ * d₁‖ + ‖(lam μ)⁻¹ * d₁ - μ₀⁻¹ * d₁‖ := by
      have hid : (lam μ)⁻¹ * d₁ = μ₀⁻¹ * d₁ + ((lam μ)⁻¹ * d₁ - μ₀⁻¹ * d₁) := by ring
      calc ‖(lam μ)⁻¹ * d₁‖ = ‖μ₀⁻¹ * d₁ + ((lam μ)⁻¹ * d₁ - μ₀⁻¹ * d₁)‖ := congrArg norm hid
        _ ≤ ‖μ₀⁻¹ * d₁‖ + ‖(lam μ)⁻¹ * d₁ - μ₀⁻¹ * d₁‖ := norm_add_le _ _
    have ha_le : α_min ≤ ‖μ₀⁻¹ * d₁‖ := by
      have h1 : -a₁₀ ≤ ‖μ₀⁻¹ * d₁‖ := (neg_le_abs a₁₀).trans (Complex.abs_re_le_norm _)
      dsimp only [α_min]
      linarith only [h1, ha10_neg]
    dsimp only [D₁]
    linarith only [htri, hinv_diff, ha_le]
  have hftμ0 : ftilde μ 0 = 0 := by
    dsimp only [ftilde]
    rw [map_zero, hc_cl.1, show (0 : ℝ × ℝ) = (0, 0) from rfl,
      hF_fix μ (Metric.closedBall_subset_ball hr₁_lt hμ_closed),
      show ((0, 0) : ℝ × ℝ) = 0 from rfl, hc_cl.2.1, map_zero]
  obtain ⟨hE_pt, hE_lip⟩ := hRem_all (ftilde μ) (lam μ) (‖lam μ‖ - 1) μ hε_pos hμ_ε hlam_diff
    hlam_bd hftμ0 (hft_bd μ hμ_closed)
    (fun s hs z₁ hz₁ z₂ hz₂ ↦ hg_lip μ hμ_closed s hs z₁ hz₁ z₂ hz₂)
  have hP_half : ‖P μ - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ 1 / 2 :=
    hc_cl.2.2.2.2.2.1.trans ((mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall, Real.dist_eq] using hμ_closed) hCP_nn).trans hCPr₁)
  have hPinv_half : ‖P_inv μ - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ 1 / 2 :=
    hc_cl.2.2.2.2.2.2.1.trans ((mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall, Real.dist_eq] using hμ_closed) hCP_nn).trans hCPr₁)
  have hp_RΦ : ∀ p ∈ Metric.ball ((0, 0) : ℝ × ℝ) r₀,
      ι.symm (P_inv μ p) ∈ Metric.closedBall (0 : ℂ) (R_Φ / 2) := by
    intro p hp
    have hpr₀ : ‖p‖ < r₀ := by
      simpa [show ((0, 0) : ℝ × ℝ) = 0 from rfl, Metric.mem_ball, dist_zero_right] using hp
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hr₀_RΦ : r₀ ≤ R_Φ / 6 := min_le_right _ _
    have h1 : ‖ι.symm (P_inv μ p)‖ ≤ R_Φ / 2 :=
      calc ‖ι.symm (P_inv μ p)‖ ≤ Real.sqrt 2 * ‖P_inv μ p‖ := norm_equivRealProdCLM_symm_le _
        _ ≤ 2 * ((3 / 2 : ℝ) * ‖p‖) :=
            mul_le_mul hsqrt2 (clm_near_id_bounds hPinv_half p).2 (norm_nonneg _) (by norm_num)
        _ = 3 * ‖p‖ := by ring
        _ ≤ 3 * (R_Φ / 6) := by linarith only [hpr₀, hr₀_RΦ]
        _ = R_Φ / 2 := by ring
    simpa [Metric.mem_closedBall, dist_zero_right] using h1
  have hχ_bilip : ∀ p₁ ∈ Metric.ball ((0, 0) : ℝ × ℝ) r₀,
      ∀ p₂ ∈ Metric.ball ((0, 0) : ℝ × ℝ) r₀,
        c_lo * ‖χ μ p₁ - χ μ p₂‖ ≤ ‖p₁ - p₂‖ ∧
        ‖p₁ - p₂‖ ≤ c_hi * ‖χ μ p₁ - χ μ p₂‖ := by
    intro p₁ hp₁ p₂ hp₂
    have hy₁ := hp_RΦ p₁ hp₁
    have hy₂ := hp_RΦ p₂ hp₂
    have hΦχ₁ : Φ (χ μ p₁) = ι.symm (P_inv μ p₁) := hψ_right _ hy₁
    have hΦχ₂ : Φ (χ μ p₂) = ι.symm (P_inv μ p₂) := hψ_right _ hy₂
    have hbil := hΦ_bilip (χ μ p₁) (hψ_mem _ hy₁) (χ μ p₂) (hψ_mem _ hy₂)
    change (1 - 1 / 4 : ℝ) * ‖χ μ p₁ - χ μ p₂‖ ≤ ‖Φ (χ μ p₁) - Φ (χ μ p₂)‖ ∧
      ‖Φ (χ μ p₁) - Φ (χ μ p₂)‖ ≤ (1 + 1 / 4 : ℝ) * ‖χ μ p₁ - χ μ p₂‖ at hbil
    rw [hΦχ₁, hΦχ₂, ← map_sub, ← map_sub] at hbil
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hup : ‖ι.symm (P_inv μ (p₁ - p₂))‖ ≤ 3 * ‖p₁ - p₂‖ := by
      calc ‖ι.symm (P_inv μ (p₁ - p₂))‖
          ≤ Real.sqrt 2 * ‖P_inv μ (p₁ - p₂)‖ := norm_equivRealProdCLM_symm_le _
        _ ≤ 2 * ((3 / 2 : ℝ) * ‖p₁ - p₂‖) :=
            mul_le_mul hsqrt2 (clm_near_id_bounds hPinv_half _).2 (norm_nonneg _)
              (by norm_num)
        _ = 3 * ‖p₁ - p₂‖ := by ring
    have hlo : ‖p₁ - p₂‖ ≤ (3 / 2 : ℝ) * ‖ι.symm (P_inv μ (p₁ - p₂))‖ := by
      have hid : p₁ - p₂ = P μ (P_inv μ (p₁ - p₂)) := (hc_cl.2.2.1 _).symm
      have hnorm_p : ‖p₁ - p₂‖ ≤ (3 / 2 : ℝ) * ‖P_inv μ (p₁ - p₂)‖ := by
        conv_lhs => rw [hid]
        exact (clm_near_id_bounds hP_half _).2
      have hι_norm : ‖P_inv μ (p₁ - p₂)‖ ≤ ‖ι.symm (P_inv μ (p₁ - p₂))‖ := by
        have h1 := norm_equivRealProdCLM_le (ι.symm (P_inv μ (p₁ - p₂)))
        rwa [show Complex.equivRealProdCLM (ι.symm (P_inv μ (p₁ - p₂))) =
          P_inv μ (p₁ - p₂) from ι.apply_symm_apply _] at h1
      linarith only [hnorm_p, hι_norm]
    refine ⟨?_, ?_⟩
    · dsimp only [c_lo]; linarith only [hbil.1, hup, norm_nonneg (χ μ p₁ - χ μ p₂)]
    · dsimp only [c_hi]; linarith only [hbil.2, hlo]
  have hχ_inv_cont : Continuous (χ_inv μ) := by
    have hΦ_cont : Continuous Φ := by
      dsimp only [Φ]
      simp only [polyH23_def]
      fun_prop
    exact (P μ).continuous.comp (ι.continuous.comp hΦ_cont)
  have hχ_cont : ContinuousOn (χ μ) (Metric.ball ((0, 0) : ℝ × ℝ) r₀) := by
    rw [Metric.continuousOn_iff]
    intro p hp ε_c hε_c
    refine ⟨ε_c / 6, by positivity, fun q hq hpq ↦ ?_⟩
    have hbl := (hχ_bilip q hq p hp).1
    dsimp only [c_lo] at hbl
    rw [dist_eq_norm] at hpq ⊢
    linarith only [hbl, hpq, hε_c]
  have hR₀_RΦ : R₀ ≤ R_Φ := by
    have h32 : (3 / 2 : ℝ) * R₀ ≤ C_ρ * R₀ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hR₀_pos.le
    linarith only [hCρ_R₀, h32, hR₀_pos]
  have hχ_inv_bilip : ∀ w₁ ∈ Metric.closedBall (0 : ℂ) R₀,
      ∀ w₂ ∈ Metric.closedBall (0 : ℂ) R₀,
        c_lo * ‖w₁ - w₂‖ ≤ ‖χ_inv μ w₁ - χ_inv μ w₂‖ ∧
        ‖χ_inv μ w₁ - χ_inv μ w₂‖ ≤ c_hi * ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂
    have hw₁_RΦ := Metric.closedBall_subset_closedBall hR₀_RΦ hw₁
    have hw₂_RΦ := Metric.closedBall_subset_closedBall hR₀_RΦ hw₂
    have hbil := hΦ_bilip w₁ hw₁_RΦ w₂ hw₂_RΦ
    change (1 - 1 / 4 : ℝ) * ‖w₁ - w₂‖ ≤ ‖Φ w₁ - Φ w₂‖ ∧
      ‖Φ w₁ - Φ w₂‖ ≤ (1 + 1 / 4 : ℝ) * ‖w₁ - w₂‖ at hbil
    have hdiff : χ_inv μ w₁ - χ_inv μ w₂ = P μ (ι (Φ w₁ - Φ w₂)) := by
      simp only [χ_inv, map_sub]
    rw [hdiff]
    have hP_b := clm_near_id_bounds hP_half (ι (Φ w₁ - Φ w₂))
    have hι_hi := norm_equivRealProdCLM_le (Φ w₁ - Φ w₂)
    have hι_lo := half_norm_le_equivRealProdCLM (Φ w₁ - Φ w₂)
    refine ⟨?_, ?_⟩
    · dsimp only [c_lo]; linarith only [hbil.1, hP_b.1, hι_lo]
    · dsimp only [c_hi]; linarith only [hbil.2, hP_b.2, hι_hi]
  have hχ_inv_0 : χ_inv μ 0 = (0, 0) := by
    simp [χ_inv, Φ]; rfl
  refine ⟨hε_pos, hε_hi, hre_lo, hre_hi, hd1_norm, fun w ↦ by dsimp [E]; ring,
    hE_pt, hE_lip, hχ_inv_cont, hχ_cont, hχ_inv_0, fun w hw ↦ ?_, fun p hp ↦ ?_,
    hχ_bilip, hχ_inv_bilip⟩
  · have hw_RΦ := Metric.closedBall_subset_closedBall hR₀_RΦ hw
    have hw_norm : ‖w‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hΦ_0 : Φ 0 = 0 := by simp [Φ]
    have hΦw_norm : ‖Φ w‖ ≤ (5 / 4 : ℝ) * R₀ := by
      have h1 := (hΦ_bilip w hw_RΦ 0 (Metric.mem_closedBall_self hR_Φ.le)).2
      change ‖Φ w - Φ 0‖ ≤ (1 + 1 / 4 : ℝ) * ‖w - 0‖ at h1
      rw [hΦ_0, sub_zero, sub_zero] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hw_norm (by norm_num)).trans_eq (by ring))
    have hΦw_RΦ : Φ w ∈ Metric.closedBall (0 : ℂ) (R_Φ / 2) := by
      have hCρ32 : (3 / 2 : ℝ) ≤ C_ρ := le_max_right _ _
      have h1 : (5 / 4 : ℝ) * R₀ ≤ R_Φ / 2 := by
        have h2 : C_ρ * R₀ ≤ R_Φ / 4 := by
          have h3 : R₀ ≤ R_Φ / (4 * C_ρ) := (min_le_right _ _).trans (min_le_left _ _)
          calc C_ρ * R₀ ≤ C_ρ * (R_Φ / (4 * C_ρ)) := mul_le_mul_of_nonneg_left h3 hCρ_pos.le
            _ = R_Φ / 4 := by field_simp [hCρ_pos.ne']
        have h54 : (5 / 4 : ℝ) * R₀ ≤ C_ρ * R₀ :=
          mul_le_mul_of_nonneg_right (by linarith only [hCρ32]) hR₀_pos.le
        linarith only [h54, h2, hR_Φ]
      simpa [Metric.mem_closedBall, dist_zero_right] using hΦw_norm.trans h1
    have hmem_ball : χ_inv μ w ∈ Metric.ball ((0, 0) : ℝ × ℝ) r₀ := by
      have h1 := (hχ_inv_bilip w hw 0 (Metric.mem_closedBall_self hR₀_pos.le)).2
      rw [hχ_inv_0, show ((0, 0) : ℝ × ℝ) = 0 from rfl, sub_zero, sub_zero] at h1
      have h2 : ‖χ_inv μ w‖ < r₀ :=
        (h1.trans (mul_le_mul_of_nonneg_left hw_norm (by positivity))).trans_lt
          (by dsimp only [c_hi]; linarith only [hR₀_r₀, hr₀_mem.1])
      simpa [show ((0, 0) : ℝ × ℝ) = 0 from rfl, Metric.mem_ball, dist_zero_right] using h2
    have hleft_inv : χ μ (χ_inv μ w) = w := by
      dsimp only [χ, χ_inv]
      rw [hc_cl.2.2.2.1 _, ι.symm_apply_apply]
      exact hψ_left w hw_RΦ hΦw_RΦ
    have hconj_w : F μ (χ_inv μ w) = χ_inv μ (T μ w) := by
      have hft_mem : ftilde μ (Φ w) ∈ Metric.closedBall (0 : ℂ) (R_Φ / 2) := by
        have hΦw_ry : Φ w ∈ Metric.closedBall (0 : ℂ) (r_y / 2) := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hΦw_norm.trans h54R₀_ry
        have h1 : ‖ftilde μ (Φ w)‖ ≤ R_Φ / 2 :=
          calc ‖ftilde μ (Φ w)‖ ≤ C_ft * ‖Φ w‖ := hft_bd μ hμ_closed (Φ w) hΦw_ry
            _ ≤ C_ft * ((5 / 4 : ℝ) * R₀) := mul_le_mul_of_nonneg_left hΦw_norm hCft_pos.le
            _ = C_ft * (5 / 4 : ℝ) * R₀ := by ring
            _ ≤ R_Φ / 2 := hft_RΦ
        simpa [Metric.mem_closedBall, dist_zero_right] using h1
      have hΦψ : Φ (ψ (ftilde μ (Φ w))) = ftilde μ (Φ w) := hψ_right _ hft_mem
      dsimp only [χ_inv, T]
      rw [hΦψ]
      dsimp only [ftilde]
      rw [ι.apply_symm_apply, hc_cl.2.2.1 _]
    exact ⟨hmem_ball, hleft_inv, hconj_w⟩
  · have hΦψ : Φ (ψ (ι.symm (P_inv μ p))) = ι.symm (P_inv μ p) := hψ_right _ (hp_RΦ p hp)
    dsimp only [χ_inv, χ]
    rw [hΦψ, ι.apply_symm_apply, hc_cl.2.2.1 p]

end PolarReduction

end Dynamics
