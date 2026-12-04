/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.ComplexHeatKernel
public import PaperLib.Analysis.Sobolev.CompactBesselPotential.Embedding
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley

import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicSymbol
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous

/-!
# Littlewood–Paley Shells and Off-Ball Complex Heat Kernel Decay

Analytical infrastructure supporting the weighted `L²` spectral multiplier kernel estimates
(`KernelEstimate`) and the Duong–Ouhabaz–Sikora weak-type `(1, 1)` multiplier theorem
(`WeakTypeMultiplier`):

* `MeasureTheory.lintegral_sq_complexKernel_compl_ball_mul_weight_le`: super-exponential off-ball
  weighted `L²` complex heat kernel decay for frequencies `|ξ| ≤ 4 · 2^{l (1 + α) / 2}` outside
  `B(y, 2^{l α} / √R)`.
* `TemperedDistribution.besselPotentialNorm_conj`: invariance of `besselPotentialNorm` under
  pointwise complex conjugation for all `1 ≤ q ≤ ∞` and `β : ℝ`.
* `TemperedDistribution.lpBump`, `TemperedDistribution.lpFreqSchwartz`,
  `TemperedDistribution.lpShell`: smooth inhomogeneous Littlewood–Paley frequency shells on `ℝ`,
  with `L^q` geometric decay (`exists_eLpNorm_lpShell_le_besselPotentialNorm`), `L^q` embedding
  (`exists_eLpNorm_le_besselPotentialNorm`), `L^q` convergence of partial sums
  (`tendsto_eLpNorm_sum_lpShell_sub`), `L¹` Fourier norm bounds
  (`exists_lintegral_enorm_fourier_lpShell_le`), and uniform-norm smooth approximations
  (`exists_lpSmoothApprox_besselPotentialNorm_le`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Topology Real Convolution
  SchwartzMap ContDiff
open Filter Metric Set TauCeti FourierTransform PaperLib.Spectral PaperLib.MeasureTheory

namespace MeasureTheory

/-! ### 1. Off-Ball Weighted Complex Heat Kernel Decay for Littlewood–Paley Shells -/

section OffBallComplexShellDecay

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

/-- Super-exponential off-ball weighted `L²` complex heat kernel bound for frequencies
`|ξ| ≤ 4 · 2^{l (1 + α) / 2}` (`α > 1`) outside `B(y, 2^{l α} / √R)`. -/
theorem lintegral_sq_complexKernel_compl_ball_mul_weight_le
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c κ α : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hκ : 0 ≤ κ) (hα : 1 < α) :
    ∃ C_s > 0, ∃ c₀ > 0, ∀ {R : ℝ} (hR : 0 < R) (l : ℕ) {ξ : ℝ},
      |ξ| ≤ 4 * (2 : ℝ) ^ ((l : ℝ) * (1 + α) / 2) → ∀ y : Y,
        let z : ℂ := ((1 : ℂ) - ((2 * π * ξ : ℝ) : ℂ) * Complex.I) * ((R⁻¹ : ℝ) : ℂ)
        have hz : 0 < z.re := by simp [z, hR]
        ∫⁻ x in (ball y ((2 : ℝ) ^ ((l : ℝ) * α) / Real.sqrt R))ᶜ,
            ‖complexKernel E hD hUG hK hz x y‖ₑ ^ 2 *
              ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ κ) ∂μ ≤
          ENNReal.ofReal (C_s * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹ *
            (2 : ℝ) ^ ((l : ℝ) * α * κ) *
            Real.exp (-(c₀ * (2 : ℝ) ^ ((l : ℝ) * (α - 1))))) := by
  obtain ⟨C₂, hC₂, hdec⟩ := setLIntegral_sq_complexKernelLp_compl_ball_le hD hUG hK hCK
  have hc := hUG.2.1
  set c₀ : ℝ := (2 * (180 * π * c * (1 + (8 * π) ^ 2)))⁻¹
  have hc₀ : 0 < c₀ := by have := Real.pi_pos; positivity
  have hsum := summable_dyadic_gaussian (β := κ) (a := c₀) hκ hc₀
  set S : ℝ := ∑' k : ℕ, (2 : ℝ) ^ (((k : ℝ) + 1) * κ) * Real.exp (-(c₀ * ((2 : ℝ) ^ k) ^ 2))
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  set C_s : ℝ := C₂ * (2 : ℝ) ^ κ * (S + 1)
  have hCs_pos : 0 < C_s := by
    have : 0 < (2 : ℝ) ^ κ := Real.rpow_pos_of_pos two_pos κ
    positivity
  refine ⟨C_s, hCs_pos, c₀, hc₀, fun {R} hR l {ξ} hξ y ↦ ?_⟩
  intro z hz
  have hz_re : z.re = R⁻¹ := by simp [z]
  have hz_im : z.im = -(2 * π * ξ) * R⁻¹ := by simp [z]
  have hsr_eq : Real.sqrt z.re = 1 / Real.sqrt R := by rw [hz_re, Real.sqrt_inv, one_div]
  have hz_norm_sq : ‖z‖ ^ 2 = (1 + (2 * π * ξ) ^ 2) * (R⁻¹) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im]; ring
  set ρ : ℝ := (2 : ℝ) ^ ((l : ℝ) * α) / Real.sqrt R
  have hρ : 0 < ρ := by positivity
  set Vinv : ℝ := (μ (ball y (1 / Real.sqrt R))).toReal⁻¹
  have hVinv_nn : 0 ≤ Vinv := inv_nonneg.mpr ENNReal.toReal_nonneg
  have hcongr : ∫⁻ x in (ball y ρ)ᶜ, ‖complexKernel E hD hUG hK hz x y‖ₑ ^ 2 *
        ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ κ) ∂μ =
      ∫⁻ x in (ball y ρ)ᶜ, ‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ₑ ^ 2 *
        ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ κ) ∂μ :=
    setLIntegral_congr_fun_ae measurableSet_ball.compl
      ((complexKernel_ae_eq_complexKernelLp hD hUG hK hz y).mono fun x hx _ ↦ by rw [hx])
  rw [hcongr]
  let f : Y → ℝ≥0∞ := fun x ↦
    ‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ₑ ^ 2 *
      ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ κ)
  let A : ℕ → Set Y := fun k ↦ ball y ((2 : ℝ) ^ (k + 1) * ρ) \ ball y ((2 : ℝ) ^ k * ρ)
  have hcover : (ball y ρ)ᶜ ⊆ ⋃ k : ℕ, A k := fun x hx ↦ by
    have hge : ρ ≤ dist x y := not_lt.mp (by simpa [mem_ball] using hx)
    obtain ⟨k, hk1, hk2⟩ := exists_two_pow_le_lt_of_one_le ((one_le_div hρ).mpr hge)
    exact mem_iUnion.mpr ⟨k, (div_lt_iff₀ hρ).mp hk2,
      by rw [mem_ball, not_lt]; exact (le_div_iff₀ hρ).mp hk1⟩
  have h2l_ge : (1 : ℝ) ≤ (2 : ℝ) ^ ((l : ℝ) * (α - 1)) :=
    Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg l) (by linarith))
  have hden_le : 1 + (2 * π * ξ) ^ 2 ≤ (1 + (8 * π) ^ 2) * (2 : ℝ) ^ ((l : ℝ) * (1 + α)) := by
    have h1 : (2 * π * ξ) ^ 2 ≤ (8 * π) ^ 2 * (2 : ℝ) ^ ((l : ℝ) * (1 + α)) := by
      have hab : |2 * π * ξ| ≤ 8 * π * (2 : ℝ) ^ ((l : ℝ) * (1 + α) / 2) := by
        rw [abs_mul, abs_of_pos (by have := Real.pi_pos; positivity)]
        calc 2 * π * |ξ| ≤ 2 * π * (4 * (2 : ℝ) ^ ((l : ℝ) * (1 + α) / 2)) :=
              mul_le_mul_of_nonneg_left hξ (by have := Real.pi_pos; positivity)
          _ = 8 * π * (2 : ℝ) ^ ((l : ℝ) * (1 + α) / 2) := by ring
      calc (2 * π * ξ) ^ 2 = |2 * π * ξ| ^ 2 := (sq_abs _).symm
        _ ≤ (8 * π * (2 : ℝ) ^ ((l : ℝ) * (1 + α) / 2)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hab 2
        _ = (8 * π) ^ 2 * ((2 : ℝ) ^ ((l : ℝ) * (1 + α) / 2)) ^ 2 := mul_pow _ _ 2
        _ = (8 * π) ^ 2 * (2 : ℝ) ^ ((l : ℝ) * (1 + α)) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul two_pos.le]
            congr 2; push_cast; ring
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((l : ℝ) * (1 + α)) :=
      Real.one_le_rpow one_le_two (by positivity)
    nlinarith
  have hAk : ∀ k : ℕ, ∫⁻ x in A k, f x ∂μ ≤
      ENNReal.ofReal (C₂ * (2 : ℝ) ^ κ * Vinv * (2 : ℝ) ^ ((l : ℝ) * α * κ) *
        Real.exp (-(c₀ * (2 : ℝ) ^ ((l : ℝ) * (α - 1)))) *
        ((2 : ℝ) ^ (((k : ℝ) + 1) * κ) * Real.exp (-(c₀ * ((2 : ℝ) ^ k) ^ 2)))) := fun k ↦ by
    have hpt : ∀ x ∈ A k, f x ≤
        ENNReal.ofReal ((2 : ℝ) ^ κ * (2 : ℝ) ^ ((l : ℝ) * α * κ) *
          (2 : ℝ) ^ (((k : ℝ) + 1) * κ)) *
          ‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ₑ ^ 2 := fun x hx ↦ by
      dsimp [f]; rw [mul_comm]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have hsR := Real.sqrt_pos.mpr hR
      have hd : Real.sqrt R * dist x y < (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ ((l : ℝ) * α) := by
        have hlt := mul_lt_mul_of_pos_left (mem_ball.mp hx.1) hsR
        refine hlt.trans_eq ?_
        dsimp [ρ]; field_simp [hsR.ne']
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ ((l : ℝ) * α) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
          (Real.one_le_rpow one_le_two (by positivity))
      calc (1 + Real.sqrt R * dist x y) ^ κ
          ≤ (2 * ((2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ ((l : ℝ) * α))) ^ κ :=
            Real.rpow_le_rpow (by positivity) (by linarith) hκ
        _ = (2 : ℝ) ^ κ * (((2 : ℝ) ^ (k + 1)) ^ κ * ((2 : ℝ) ^ ((l : ℝ) * α)) ^ κ) := by
            rw [Real.mul_rpow two_pos.le (by positivity),
              Real.mul_rpow (by positivity) (by positivity)]
        _ = (2 : ℝ) ^ κ * (2 : ℝ) ^ ((l : ℝ) * α * κ) * (2 : ℝ) ^ (((k : ℝ) + 1) * κ) := by
            rw [← Real.rpow_natCast 2 (k + 1), ← Real.rpow_mul two_pos.le,
              ← Real.rpow_mul two_pos.le, Nat.cast_add, Nat.cast_one]
            ring
    have htail_k : ∫⁻ x in A k, ‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ₑ ^ 2 ∂μ ≤
        ENNReal.ofReal (C₂ * Vinv * Real.exp (-(c₀ * (2 : ℝ) ^ ((l : ℝ) * (α - 1)))) *
          Real.exp (-(c₀ * ((2 : ℝ) ^ k) ^ 2))) := by
      have hsub : A k ⊆ (ball y ((2 : ℝ) ^ k * ρ))ᶜ := fun _ hx ↦ hx.2
      refine (lintegral_mono_set hsub).trans
        ((hdec hz y (r := (2 : ℝ) ^ k * ρ) (by positivity)).trans ?_)
      rw [hsr_eq, mul_assoc (C₂ * Vinv), ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (by positivity))
      have hratio : ((2 : ℝ) ^ k * ρ) ^ 2 * z.re / (180 * π * c * ‖z‖ ^ 2) =
          ((2 : ℝ) ^ k) ^ 2 * (2 : ℝ) ^ (2 * ((l : ℝ) * α)) /
            (180 * π * c * (1 + (2 * π * ξ) ^ 2)) := by
        rw [hz_re, hz_norm_sq, mul_pow]
        dsimp [ρ]
        rw [div_pow, Real.sq_sqrt hR.le, ← Real.rpow_natCast ((2 : ℝ) ^ ((l : ℝ) * α)) 2,
          ← Real.rpow_mul two_pos.le]
        push_cast
        rw [mul_comm ((l : ℝ) * α) 2]
        have hpi : π ≠ 0 := Real.pi_pos.ne'
        have h1ξ : 1 + (2 * π * ξ) ^ 2 ≠ 0 := by positivity
        field_simp [hR.ne', hc.ne', hpi, h1ξ]
      have hlower : 2 * c₀ * (((2 : ℝ) ^ k) ^ 2 * (2 : ℝ) ^ ((l : ℝ) * (α - 1))) ≤
          ((2 : ℝ) ^ k * ρ) ^ 2 * z.re / (180 * π * c * ‖z‖ ^ 2) := by
        rw [hratio]
        have hsplit_pow : (2 : ℝ) ^ (2 * ((l : ℝ) * α)) =
            (2 : ℝ) ^ ((l : ℝ) * (1 + α)) * (2 : ℝ) ^ ((l : ℝ) * (α - 1)) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
        rw [hsplit_pow]
        have hpos_den : 0 < 180 * π * c * (1 + (2 * π * ξ) ^ 2) := by
          have := Real.pi_pos; positivity
        rw [le_div_iff₀ hpos_den]
        have h2c₀ : 2 * c₀ * (180 * π * c * (1 + (8 * π) ^ 2)) = 1 := by
          dsimp [c₀]; have := Real.pi_pos; field_simp [hc.ne', this.ne']
        calc 2 * c₀ * (((2 : ℝ) ^ k) ^ 2 * (2 : ℝ) ^ ((l : ℝ) * (α - 1))) *
              (180 * π * c * (1 + (2 * π * ξ) ^ 2))
            ≤ 2 * c₀ * (((2 : ℝ) ^ k) ^ 2 * (2 : ℝ) ^ ((l : ℝ) * (α - 1))) *
              (180 * π * c * ((1 + (8 * π) ^ 2) * (2 : ℝ) ^ ((l : ℝ) * (1 + α)))) := by
              have := Real.pi_pos; gcongr
          _ = (2 * c₀ * (180 * π * c * (1 + (8 * π) ^ 2))) *
              (((2 : ℝ) ^ k) ^ 2 * ((2 : ℝ) ^ ((l : ℝ) * (1 + α)) *
                (2 : ℝ) ^ ((l : ℝ) * (α - 1)))) := by ring
          _ = ((2 : ℝ) ^ k) ^ 2 * ((2 : ℝ) ^ ((l : ℝ) * (1 + α)) *
                (2 : ℝ) ^ ((l : ℝ) * (α - 1))) := by rw [h2c₀, one_mul]
      have h2k_ge : (1 : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
        nlinarith
      have hsum_le : (2 : ℝ) ^ ((l : ℝ) * (α - 1)) + ((2 : ℝ) ^ k) ^ 2 ≤
          2 * (((2 : ℝ) ^ k) ^ 2 * (2 : ℝ) ^ ((l : ℝ) * (α - 1))) := by
        nlinarith
      have hneg : -(((2 : ℝ) ^ k * ρ) ^ 2 * z.re / (180 * π * c * ‖z‖ ^ 2)) ≤
          -(c₀ * (2 : ℝ) ^ ((l : ℝ) * (α - 1))) + -(c₀ * ((2 : ℝ) ^ k) ^ 2) := by
        nlinarith
      simpa [neg_div, neg_mul] using hneg
    calc ∫⁻ x in A k, f x ∂μ
        ≤ ∫⁻ x in A k, ENNReal.ofReal ((2 : ℝ) ^ κ * (2 : ℝ) ^ ((l : ℝ) * α * κ) *
            (2 : ℝ) ^ (((k : ℝ) + 1) * κ)) *
            ‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ₑ ^ 2 ∂μ :=
          setLIntegral_mono_ae' (measurableSet_ball.diff measurableSet_ball)
            (.of_forall fun x hx ↦ hpt x hx)
      _ = ENNReal.ofReal ((2 : ℝ) ^ κ * (2 : ℝ) ^ ((l : ℝ) * α * κ) *
            (2 : ℝ) ^ (((k : ℝ) + 1) * κ)) *
            ∫⁻ x in A k, ‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ₑ ^ 2 ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ κ * (2 : ℝ) ^ ((l : ℝ) * α * κ) *
            (2 : ℝ) ^ (((k : ℝ) + 1) * κ)) *
            ENNReal.ofReal (C₂ * Vinv * Real.exp (-(c₀ * (2 : ℝ) ^ ((l : ℝ) * (α - 1)))) *
              Real.exp (-(c₀ * ((2 : ℝ) ^ k) ^ 2))) := mul_le_mul_right htail_k _
      _ = ENNReal.ofReal (C₂ * (2 : ℝ) ^ κ * Vinv * (2 : ℝ) ^ ((l : ℝ) * α * κ) *
            Real.exp (-(c₀ * (2 : ℝ) ^ ((l : ℝ) * (α - 1)))) *
            ((2 : ℝ) ^ (((k : ℝ) + 1) * κ) * Real.exp (-(c₀ * ((2 : ℝ) ^ k) ^ 2)))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  calc ∫⁻ x in (ball y ρ)ᶜ, f x ∂μ
      ≤ ∫⁻ x in ⋃ k : ℕ, A k, f x ∂μ := lintegral_mono_set hcover
    _ ≤ ∑' k : ℕ, ∫⁻ x in A k, f x ∂μ := lintegral_iUnion_le A f
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (C₂ * (2 : ℝ) ^ κ * Vinv * (2 : ℝ) ^ ((l : ℝ) * α * κ) *
          Real.exp (-(c₀ * (2 : ℝ) ^ ((l : ℝ) * (α - 1)))) *
          ((2 : ℝ) ^ (((k : ℝ) + 1) * κ) * Real.exp (-(c₀ * ((2 : ℝ) ^ k) ^ 2)))) :=
        tsum_le_tsum hAk
    _ = ENNReal.ofReal (C₂ * (2 : ℝ) ^ κ * Vinv * (2 : ℝ) ^ ((l : ℝ) * α * κ) *
          Real.exp (-(c₀ * (2 : ℝ) ^ ((l : ℝ) * (α - 1)))) * S) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum.mul_left _),
          tsum_mul_left]
    _ ≤ ENNReal.ofReal (C_s * Vinv * (2 : ℝ) ^ ((l : ℝ) * α * κ) *
          Real.exp (-(c₀ * (2 : ℝ) ^ ((l : ℝ) * (α - 1))))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp [C_s]
        have hbase : 0 ≤ C₂ * (2 : ℝ) ^ κ * Vinv * (2 : ℝ) ^ ((l : ℝ) * α * κ) *
            Real.exp (-(c₀ * (2 : ℝ) ^ ((l : ℝ) * (α - 1)))) := by positivity
        nlinarith

end OffBallComplexShellDecay

end MeasureTheory

/-! ### 2. Complex Conjugation Invariance and Littlewood–Paley Shells on `ℝ` -/

namespace TemperedDistribution

open MeasureTheory

section ConjugationInvariance

private def conjSchwartz (φ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) where
  toFun x := conj (φ x)
  smooth' := Complex.conjCLE.contDiff.comp (φ.smooth ⊤)
  decay' k n := by
    obtain ⟨C, hC⟩ := φ.decay' k n
    refine ⟨C, fun x ↦ ?_⟩
    have hnorm : ‖iteratedFDeriv ℝ n (fun t : ℝ ↦ conj (φ t)) x‖ =
        ‖iteratedFDeriv ℝ n (φ : ℝ → ℂ) x‖ := by
      change ‖iteratedFDeriv ℝ n (Complex.conjLIE ∘ (φ : ℝ → ℂ)) x‖ = _
      exact Complex.conjLIE.norm_iteratedFDeriv_comp_left (φ : ℝ → ℂ) x n
    rw [hnorm]
    exact hC x

private lemma conjSchwartz_apply (φ : 𝓢(ℝ, ℂ)) (x : ℝ) : conjSchwartz φ x = conj (φ x) := rfl

private lemma conjSchwartz_seminorm (k n : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    SchwartzMap.seminorm ℝ k n (conjSchwartz φ) = SchwartzMap.seminorm ℝ k n φ := by
  have hnorm : ∀ x, ‖iteratedFDeriv ℝ n (conjSchwartz φ : ℝ → ℂ) x‖ =
      ‖iteratedFDeriv ℝ n (φ : ℝ → ℂ) x‖ := fun x ↦ by
    change ‖iteratedFDeriv ℝ n (Complex.conjLIE ∘ (φ : ℝ → ℂ)) x‖ = _
    exact Complex.conjLIE.norm_iteratedFDeriv_comp_left (φ : ℝ → ℂ) x n
  refine le_antisymm ?_ ?_
  · refine SchwartzMap.seminorm_le_bound ℝ k n (conjSchwartz φ) (apply_nonneg _ _) fun x ↦ ?_
    rw [hnorm]; exact SchwartzMap.le_seminorm ℝ k n φ x
  · refine SchwartzMap.seminorm_le_bound ℝ k n φ (apply_nonneg _ _) fun x ↦ ?_
    rw [← hnorm]; exact SchwartzMap.le_seminorm ℝ k n (conjSchwartz φ) x

private def conjSchwartzLM : 𝓢(ℝ, ℂ) →ₗ[ℝ] 𝓢(ℝ, ℂ) where
  toFun := conjSchwartz
  map_add' φ ψ := by ext x; simp [conjSchwartz_apply]
  map_smul' r φ := by ext x; simp [conjSchwartz_apply]

private lemma continuous_conjSchwartz : Continuous conjSchwartz := by
  change Continuous conjSchwartzLM
  refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℝ ℝ ℂ)
    (schwartz_withSeminorms ℝ ℝ ℂ) conjSchwartzLM fun i ↦ ⟨{i}, 1, fun φ ↦ ?_⟩
  simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, conjSchwartzLM,
    LinearMap.coe_mk, AddHom.coe_mk]
  exact (conjSchwartz_seminorm i.1 i.2 φ).le

/-- Pointwise conjugation preserves `TemperedDistribution.besselPotentialNorm` for all `q`, `β`. -/
theorem besselPotentialNorm_conj (q : ℝ≥0∞) (β : ℝ) (f : ℝ → ℂ) :
    besselPotentialNorm q β (fun x : ℝ ↦ conj (f x)) = besselPotentialNorm q β f := by
  have step : ∀ (h : ℝ → ℂ),
      besselPotentialNorm q β (fun x : ℝ ↦ conj (h x)) ≤ besselPotentialNorm q β h := by
    intro h
    by_cases htop : besselPotentialNorm q β h = ⊤
    · simp [htop]
    obtain ⟨hq, u, g, hloc, hu, hg⟩ :=
      besselPotentialNorm_lt_top_iff.mp (lt_top_iff_ne_top.mpr htop)
    have : Fact (1 ≤ q) := hq
    let uc : 𝓢'(ℝ, ℂ) :=
      { toFun := fun φ ↦ conj (u (conjSchwartz φ))
        map_add' := fun φ ψ ↦ by
          have ha : conjSchwartz (φ + ψ) = conjSchwartz φ + conjSchwartz ψ := by
            ext x; simp [conjSchwartz_apply]
          rw [ha, map_add, map_add]
        map_smul' := fun c φ ↦ by
          have hs : conjSchwartz (c • φ) = conj c • conjSchwartz φ := by
            ext x; simp [conjSchwartz_apply]
          rw [hs, map_smul, smul_eq_mul, map_mul, RingHom.id_apply, starRingEnd_self_apply]
          rfl
        cont := Complex.continuous_conj.comp (u.continuous.comp continuous_conjSchwartz) }
    have hloc_c : LocallyIntegrable (fun x : ℝ ↦ conj (h x)) volume := by
      rw [locallyIntegrable_iff]
      intro K hK
      exact Complex.conjCLE.toContinuousLinearMap.integrable_comp (hloc.integrableOn_isCompact hK)
    have huc : ∀ φ : 𝓢(ℝ, ℂ),
        Integrable (fun x : ℝ ↦ φ x • conj (h x)) volume ∧ uc φ = ∫ x, φ x • conj (h x) := by
      intro φ
      have h1 := (hu (conjSchwartz φ)).1
      have h2 := (hu (conjSchwartz φ)).2
      have hconj_eq : (fun x : ℝ ↦ φ x • conj (h x)) =
          fun x : ℝ ↦ conj (conjSchwartz φ x • h x) := funext fun x ↦ by
        simp [conjSchwartz_apply, smul_eq_mul]
      rw [hconj_eq]
      refine ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp h1, ?_⟩
      change conj (u (conjSchwartz φ)) = _
      rw [h2]
      exact (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm h1).symm
    have hg_mem : MemLp (fun x : ℝ ↦ conj ((g : ℝ → ℂ) x)) q volume :=
      (Lp.memLp g).mono (Complex.continuous_conj.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable g)) (.of_forall fun x ↦ by simp)
    let gc : Lp ℂ q volume := hg_mem.toLp (fun x : ℝ ↦ conj ((g : ℝ → ℂ) x))
    have hcomm : ∀ φ : 𝓢(ℝ, ℂ),
        conjSchwartz (𝓕 (SchwartzMap.smulLeftCLM ℂ
          (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (β / 2) : ℝ) : ℂ)) (𝓕⁻ φ))) =
        𝓕 (SchwartzMap.smulLeftCLM ℂ
          (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (β / 2) : ℝ) : ℂ)) (𝓕⁻ (conjSchwartz φ))) := by
      intro φ
      have htg : (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (β / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
        fun_prop
      ext x
      rw [conjSchwartz_apply, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
        Real.fourier_eq', Real.fourier_eq']
      have hint1 : Integrable (fun ξ : ℝ ↦
          Complex.exp (((-2 * π * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I) •
            (SchwartzMap.smulLeftCLM ℂ (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (β / 2) : ℝ) : ℂ))
              (𝓕⁻ φ)) ξ) volume := by
        refine ((SchwartzMap.smulLeftCLM ℂ _ (𝓕⁻ φ)).integrable (μ := volume)).mono ?_
          (.of_forall fun ξ ↦ by
            rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
        exact ((Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
          ).smul (SchwartzMap.smulLeftCLM ℂ _ (𝓕⁻ φ)).continuous).aestronglyMeasurable
      have hcc := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint1
      change (Complex.conjCLE.toContinuousLinearMap
        (∫ ξ : ℝ, Complex.exp (((-2 * π * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I) •
          (SchwartzMap.smulLeftCLM ℂ (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (β / 2) : ℝ) : ℂ))
            (𝓕⁻ φ)) ξ)) = _
      rw [← hcc, ← integral_neg_eq_self]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, SchwartzMap.fourierInv_coe]
      have hexp : conj (Complex.exp (((-2 * π * ⟪-ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (((-2 * π * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_conj]
        congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, RCLike.inner_apply, conj_trivial]
        push_cast; ring
      have hweight : conj ((((1 + ‖-ξ‖ ^ 2) ^ (β / 2) : ℝ) : ℂ)) =
          (((1 + ‖ξ‖ ^ 2) ^ (β / 2) : ℝ) : ℂ) := by
        simp [norm_neg]
      have hfinv : conj (𝓕⁻ (φ : ℝ → ℂ) (-ξ)) = 𝓕⁻ (conjSchwartz φ : ℝ → ℂ) ξ := by
        rw [Real.fourierInv_eq', Real.fourierInv_eq']
        have hint2 : Integrable (fun y : ℝ ↦
            Complex.exp (((2 * π * ⟪y, -ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • φ y) volume := by
          refine (φ.integrable (μ := volume)).mono ?_
            (.of_forall fun y ↦ by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
          exact ((Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp
                (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
            ).smul φ.continuous).aestronglyMeasurable
        change Complex.conjCLE.toContinuousLinearMap
          (∫ y : ℝ, Complex.exp (((2 * π * ⟪y, -ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • φ y) = _
        rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint2]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        change conj (Complex.exp (((2 * π * ⟪y, -ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * φ y) =
          Complex.exp (((2 * π * ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * conj (φ y)
        rw [map_mul]
        congr 1
        rw [← Complex.exp_conj]
        congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, RCLike.inner_apply, conj_trivial]
        push_cast; ring
      change conj (Complex.exp (((-2 * π * ⟪-ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          ((((1 + ‖-ξ‖ ^ 2) ^ (β / 2) : ℝ) : ℂ) * 𝓕⁻ (φ : ℝ → ℂ) (-ξ))) = _
      rw [map_mul, map_mul, hexp, hweight, hfinv]
    have hgc : besselPotential ℝ ℂ β uc = (gc : 𝓢'(ℝ, ℂ)) := by
      ext φ
      change conj (u (conjSchwartz (𝓕 (SchwartzMap.smulLeftCLM ℂ
        (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (β / 2) : ℝ) : ℂ)) (𝓕⁻ φ))))) = _
      rw [hcomm φ]
      have hbg : u (𝓕 (SchwartzMap.smulLeftCLM ℂ
          (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (β / 2) : ℝ) : ℂ)) (𝓕⁻ (conjSchwartz φ)))) =
          (g : 𝓢'(ℝ, ℂ)) (conjSchwartz φ) :=
        congrFun (congrArg DFunLike.coe hg) (conjSchwartz φ)
      rw [hbg, Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
      have hintg : Integrable (fun x : ℝ ↦ (conjSchwartz φ) x • (g : ℝ → ℂ) x) volume := by
        have : (1 - q⁻¹)⁻¹.HolderConjugate q :=
          (ENNReal.HolderConjugate.inv_one_sub_inv' hq.out).symm
        exact memLp_one_iff_integrable.mp
          (((conjSchwartz φ).memLp (1 - q⁻¹)⁻¹ (μ := volume)).smul (Lp.memLp g))
      change Complex.conjCLE.toContinuousLinearMap
        (∫ x : ℝ, (conjSchwartz φ) x • (g : ℝ → ℂ) x) = _
      rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hintg]
      refine integral_congr_ae ?_
      filter_upwards [hg_mem.coeFn_toLp] with x hx
      simp [gc, hx, conjSchwartz_apply, smul_eq_mul]
    rw [besselPotentialNorm_eq_of_besselPotential_eq (hq := hq) hloc_c huc hgc,
      besselPotentialNorm_eq_of_besselPotential_eq (hq := hq) hloc hu hg,
      eLpNorm_congr_ae hg_mem.coeFn_toLp, ← eLpNorm_norm, ← eLpNorm_norm (g : ℝ → ℂ)]
    · simp
    · exact Lp.aestronglyMeasurable g
    · exact Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g)
  refine le_antisymm (step f) ?_
  simpa [Function.comp_def] using step (fun x : ℝ ↦ conj (f x))

end ConjugationInvariance

/-! ### 3. Smooth Inhomogeneous Littlewood–Paley Shells on `ℝ` -/

section LittlewoodPaleyShells

/-- Standard smooth bump function on `ℝ` equal to `1` on `[-1, 1]` and supported in `(-2, 2)`. -/
def lpBump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

/-- The `l`-th inhomogeneous Littlewood–Paley frequency cutoff as a Schwartz function on `ℝ`,
supported in `[-2^{l+1}, 2^{l+1}]`. -/
def lpFreqSchwartz (l : ℕ) : 𝓢(ℝ, ℂ) :=
  ((lpBump.hasCompactSupport_inhomogeneousLittlewoodPaley l).comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (lpBump.contDiff_inhomogeneousLittlewoodPaley l))

@[simp]
theorem lpFreqSchwartz_apply (l : ℕ) (ξ : ℝ) :
    lpFreqSchwartz l ξ = (lpBump.inhomogeneousLittlewoodPaley l ξ : ℂ) :=
  rfl

theorem lpFreqSchwartz_eq_zero_of_le_abs {l : ℕ} {ξ : ℝ} (hξ : (2 : ℝ) ^ (l + 1) ≤ |ξ|) :
    lpFreqSchwartz l ξ = 0 := by
  rw [lpFreqSchwartz_apply]
  have h : (2 : ℝ) ^ l * lpBump.rOut ≤ ‖ξ‖ := by
    simpa [lpBump, pow_succ, Real.norm_eq_abs] using hξ
  rw [lpBump.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm h, Complex.ofReal_zero]

/-- Smooth pointwise `l`-th Littlewood–Paley frequency shell `Δ_l f = (𝓕⁻ ψ_l) ⋆ f` on `ℝ`. -/
def lpShell (l : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (𝓕⁻ (lpFreqSchwartz l : ℝ → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] f) x

/-- Definitional unfolding of `TemperedDistribution.lpShell`. -/
theorem lpShell_def (l : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    lpShell l f x =
      (𝓕⁻ (lpFreqSchwartz l : ℝ → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] f) x :=
  rfl

theorem lpShell_continuous (l : ℕ) {f : ℝ → ℂ} (hf : Integrable f volume) :
    Continuous (lpShell l f) := by
  let K : 𝓢(ℝ, ℂ) := 𝓕⁻ (lpFreqSchwartz l)
  have hK_eq : 𝓕⁻ (lpFreqSchwartz l : ℝ → ℂ) = (K : ℝ → ℂ) := (SchwartzMap.fourierInv_coe _).symm
  have heq : lpShell l f = fun x ↦ ∫ y, K (x - y) * f y := funext fun x ↦ by
    rw [lpShell_def, convolution_eq_swap]
    simp [hK_eq]
  rw [heq]
  obtain ⟨M, hM⟩ := K.decay' 0 0
  have hM' : ∀ z : ℝ, ‖K z‖ ≤ max M 0 := fun z ↦ by
    have h1 : ‖K z‖ ≤ M := by
      have h0 : ‖z‖ ^ 0 * ‖iteratedFDeriv ℝ 0 (K : ℝ → ℂ) z‖ ≤ M := hM z
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using h0
    exact h1.trans (le_max_left _ _)
  refine continuous_of_dominated
    (fun x ↦ ((K.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable))
    (fun x ↦ .of_forall fun y ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM' (x - y)) (norm_nonneg _))
    (hf.norm.const_mul (max M 0))
    (.of_forall fun y ↦ (K.continuous.comp (continuous_id.sub continuous_const)).mul
      continuous_const)

theorem lpShell_bounded (l : ℕ) {f : ℝ → ℂ} (hf : Integrable f volume) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, ‖lpShell l f x‖ ≤ B := by
  let K : 𝓢(ℝ, ℂ) := 𝓕⁻ (lpFreqSchwartz l)
  have hK_eq : 𝓕⁻ (lpFreqSchwartz l : ℝ → ℂ) = (K : ℝ → ℂ) := (SchwartzMap.fourierInv_coe _).symm
  obtain ⟨M, hM⟩ := K.decay' 0 0
  have hM' : ∀ z : ℝ, ‖K z‖ ≤ max M 0 := fun z ↦ by
    have h1 : ‖K z‖ ≤ M := by
      have h0 : ‖z‖ ^ 0 * ‖iteratedFDeriv ℝ 0 (K : ℝ → ℂ) z‖ ≤ M := hM z
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using h0
    exact h1.trans (le_max_left _ _)
  refine ⟨max M 0 * ∫ y, ‖f y‖,
    mul_nonneg (le_max_right _ _) (integral_nonneg fun _ ↦ norm_nonneg _), fun x ↦ ?_⟩
  rw [lpShell_def, convolution_eq_swap]
  calc ‖∫ y, (ContinuousLinearMap.lsmul ℂ ℂ) (𝓕⁻ (lpFreqSchwartz l : ℝ → ℂ) (x - y)) (f y)‖
      ≤ ∫ y, ‖(ContinuousLinearMap.lsmul ℂ ℂ) (𝓕⁻ (lpFreqSchwartz l : ℝ → ℂ) (x - y)) (f y)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y, max M 0 * ‖f y‖ := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          (hf.norm.const_mul _) (.of_forall fun y ↦ ?_)
        simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, norm_mul, hK_eq]
        exact mul_le_mul_of_nonneg_right (hM' (x - y)) (norm_nonneg _)
    _ = max M 0 * ∫ y, ‖f y‖ := integral_const_mul _ _

theorem lpShell_integrable (l : ℕ) {f : ℝ → ℂ} (hf : Integrable f volume) :
    Integrable (lpShell l f) volume := by
  let K : 𝓢(ℝ, ℂ) := 𝓕⁻ (lpFreqSchwartz l)
  have hK_eq : 𝓕⁻ (lpFreqSchwartz l : ℝ → ℂ) = (K : ℝ → ℂ) := (SchwartzMap.fourierInv_coe _).symm
  have hK_int : Integrable (𝓕⁻ (lpFreqSchwartz l : ℝ → ℂ)) volume := by
    rw [hK_eq]; exact K.integrable (μ := volume)
  have hmem : MemLp (lpShell l f) 1 volume :=
    (eLpNorm_convolution_le (L := ContinuousLinearMap.lsmul ℂ ℂ)
      hK_int.aestronglyMeasurable hf.aestronglyMeasurable le_rfl).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top
        (memLp_one_iff_integrable.mpr hK_int)) (memLp_one_iff_integrable.mpr hf))
  exact memLp_one_iff_integrable.mp hmem

/-- Fourier transform of the `l`-th Littlewood–Paley shell:
`𝓕 (lpShell l f) ξ = lpFreqSchwartz l ξ * 𝓕 f ξ`. -/
theorem fourier_lpShell_eq (l : ℕ) {f : ℝ → ℂ} (hf : Integrable f volume) (ξ : ℝ) :
    𝓕 (lpShell l f) ξ = lpFreqSchwartz l ξ * 𝓕 f ξ := by
  let K : 𝓢(ℝ, ℂ) := 𝓕⁻ (lpFreqSchwartz l)
  have hK_eq : 𝓕⁻ (lpFreqSchwartz l : ℝ → ℂ) = (K : ℝ → ℂ) := (SchwartzMap.fourierInv_coe _).symm
  have hK_int : Integrable (K : ℝ → ℂ) volume := K.integrable (μ := volume)
  have hFK : 𝓕 (K : ℝ → ℂ) ξ = lpFreqSchwartz l ξ := by
    rw [← SchwartzMap.fourier_coe, show 𝓕 K = lpFreqSchwartz l from
      FourierTransform.fourier_fourierInv_eq _]
  rw [← hFK, Real.fourier_eq', Real.fourier_eq', Real.fourier_eq']
  have hlps : ∀ x : ℝ, lpShell l f x = ∫ y : ℝ, K y * f (x - y) := fun x ↦ by
    simp [lpShell_def, convolution_def, hK_eq]
  simp_rw [hlps]
  have hprod_int : Integrable (Function.uncurry fun x y : ℝ ↦
      Complex.exp (((-2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • (K y * f (x - y)))
      (volume.prod volume) := by
    have hcontE : Continuous fun p : ℝ × ℝ ↦
        Complex.exp (((-2 * π * ⟪p.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_fst.inner continuous_const))).mul continuous_const)
    have hsm : AEStronglyMeasurable (Function.uncurry fun x y : ℝ ↦
        Complex.exp (((-2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • (K y * f (x - y)))
        (volume.prod volume) :=
      hcontE.aestronglyMeasurable.smul
        ((K.continuous.comp continuous_snd).aestronglyMeasurable.mul
          (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
            (quasiMeasurePreserving_sub_of_right_invariant volume volume)))
    refine ⟨hsm, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hsm.eNorm]
    have hinner : ∀ y : ℝ,
        ∫⁻ x : ℝ, ‖Complex.exp (((-2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) •
            (K y * f (x - y))‖ₑ = ‖K y‖ₑ * ∫⁻ z : ℝ, ‖f z‖ₑ := fun y ↦ by
      have heq : (fun x : ℝ ↦ ‖Complex.exp (((-2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) •
            (K y * f (x - y))‖ₑ) = fun x : ℝ ↦ ‖K y‖ₑ * ‖f (x - y)‖ₑ := funext fun x ↦ by
        rw [smul_eq_mul, eNorm_mul, eNorm_eq_nnNorm, Complex.nnNorm_exp_ofReal_mul_I,
          ENNReal.coe_one, one_mul, eNorm_mul]
      rw [heq, lintegral_const_mul' _ _ eNorm_ne_top]
      congr 1
      exact lintegral_sub_right_eq_self (fun z ↦ ‖f z‖ₑ) y
    simp_rw [Function.uncurry_apply_pair, hinner]
    rw [lintegral_mul_const'' _ K.continuous.eNorm.aemeasurable]
    exact ENNReal.mul_lt_top hK_int.2 hf.2
  calc ∫ x : ℝ, Complex.exp (((-2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) •
          (∫ y : ℝ, K y * f (x - y))
      = ∫ x : ℝ, ∫ y : ℝ, Complex.exp (((-2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) •
          (K y * f (x - y)) :=
        integral_congr_ae (.of_forall fun x ↦ (integral_smul _ _).symm)
    _ = ∫ y : ℝ, ∫ x : ℝ, Complex.exp (((-2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) •
          (K y * f (x - y)) :=
        integral_integral_swap hprod_int
    _ = ∫ y : ℝ, (Complex.exp (((-2 * π * ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • K y) *
          (∫ z : ℝ, Complex.exp (((-2 * π * ⟪z, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • f z) := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only
        rw [← integral_sub_right_eq_self _ (-y)]
        have hstep : ∀ z : ℝ,
            Complex.exp (((-2 * π * ⟪z - (-y), ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) •
              (K y * f (z - (-y) - y)) =
              (Complex.exp (((-2 * π * ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • K y) *
                (Complex.exp (((-2 * π * ⟪z, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • f z) := by
          intro z
          rw [sub_neg_eq_add, add_sub_cancel_right]
          have hadd : Complex.exp (((-2 * π * ⟪z + y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) =
              Complex.exp (((-2 * π * ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((-2 * π * ⟪z, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]
            congr 1
            simp only [RCLike.inner_apply, conj_trivial]
            push_cast; ring
          rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, hadd]; ring
        rw [integral_congr_ae (.of_forall hstep)]
        exact integral_const_mul _ _
    _ = (∫ y : ℝ, Complex.exp (((-2 * π * ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • K y) *
          (∫ z : ℝ, Complex.exp (((-2 * π * ⟪z, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • f z) :=
        integral_mul_const _ _

theorem fourier_lpShell_eq_zero_of_le_abs {l : ℕ} {f : ℝ → ℂ} (hf : Integrable f volume)
    {ξ : ℝ} (hξ : (2 : ℝ) ^ (l + 1) ≤ |ξ|) : 𝓕 (lpShell l f) ξ = 0 := by
  rw [fourier_lpShell_eq l hf ξ, lpFreqSchwartz_eq_zero_of_le_abs hξ, zero_mul]

/-- **Quantitative `L^q` decay of Littlewood–Paley shells**: for every `1 ≤ q ≤ ∞` and `s : ℝ`,
`‖Δ_l f‖_{L^q} ≤ C · 2^{-s l} · ‖f‖_{W^{q, s}}` uniformly in `l : ℕ` and `f ∈ L¹(ℝ)`. -/
theorem exists_eLpNorm_lpShell_le_besselPotentialNorm {q : ℝ≥0∞} (hq : 1 ≤ q) (s : ℝ) :
    ∃ C > 0, ∀ (l : ℕ) (f : ℝ → ℂ), Integrable f volume →
      eLpNorm (lpShell l f) q volume ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-s * (l : ℝ))) * besselPotentialNorm q s f := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  obtain ⟨C₁, hC₁⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le (E := ℝ) (F := ℂ) lpBump
  obtain ⟨C₂, hC₂, hJ⟩ :=
    exists_besselPotential_littlewoodPaleyBlock_eq_and_norm_le (E := ℝ) (F := ℂ) lpBump (-s)
  set C : ℝ := max (C₂ * max C₁ 0) 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun l f hf ↦ ?_⟩
  by_cases htop : besselPotentialNorm q s f = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  obtain ⟨_, u, g, hloc, hu, hg⟩ := besselPotentialNorm_lt_top_iff.mp (lt_top_iff_ne_top.mpr htop)
  rw [besselPotentialNorm_eq_of_besselPotential_eq hloc hu hg]
  obtain ⟨g₁, hg₁, hg₁_le⟩ := hC₁ l g
  obtain ⟨h, hh, hh_le⟩ := hJ l (g : 𝓢'(ℝ, ℂ)) g₁ hg₁
  have hu_eq : u = besselPotential ℝ ℂ (-s) (g : 𝓢'(ℝ, ℂ)) :=
    ((besselPotential_neg_apply_eq_iff s (g : 𝓢'(ℝ, ℂ)) u).mpr hg).symm
  have hblock_h : littlewoodPaleyBlock ℂ lpBump l u = (h : 𝓢'(ℝ, ℂ)) := by
    rw [hu_eq, littlewoodPaleyBlock_besselPotential_comm, hh]
  have hfLp : MemLp f 1 volume := memLp_one_iff_integrable.mpr hf
  let f1 : Lp ℂ 1 volume := hfLp.toLp f
  have hf1_eq : (f1 : 𝓢'(ℝ, ℂ)) = u := by
    ext φ
    rw [Lp.toTemperedDistribution_apply, (hu φ).2]
    refine integral_congr_ae ?_
    filter_upwards [hfLp.coeFn_toLp] with x hx
    rw [show (f1 : ℝ → ℂ) x = f x from hx]
  obtain ⟨h1, hh1, hh1_ae, -⟩ :=
    exists_fourierMultiplierCLM_toTemperedDistribution_eq (lpFreqSchwartz l) f1 (q := 1) (r := 1)
      le_rfl (by simp)
  have h1_eq_h : (h1 : 𝓢'(ℝ, ℂ)) = (h : 𝓢'(ℝ, ℂ)) := by
    rw [← hh1, ← hblock_h, ← hf1_eq, littlewoodPaleyBlock_apply]
    rfl
  have hlpshell_ae : lpShell l f =ᵐ[volume] (h : ℝ → ℂ) := by
    have hae1 : lpShell l f =ᵐ[volume] (h1 : ℝ → ℂ) := by
      filter_upwards [hh1_ae] with x hx
      rw [hx, lpShell_def]
      refine integral_congr_ae ?_
      filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant volume x).ae
        hfLp.coeFn_toLp] with y hy
      simp [f1, hy]
    have hae2 : (h1 : ℝ → ℂ) =ᵐ[volume] (h : ℝ → ℂ) :=
      (Lp.ae_eq_of_toTemperedDistribution_apply_eq h ((Lp.memLp h1).locallyIntegrable le_rfl)
        fun φ ↦ by rw [← h1_eq_h, Lp.toTemperedDistribution_apply]).symm
    exact hae1.trans hae2
  rw [eLpNorm_congr_ae hlpshell_ae]
  have hnorm_le : ‖h‖ ≤ C * (2 : ℝ) ^ (-s * (l : ℝ)) * ‖g‖ := by
    calc ‖h‖ ≤ C₂ * (2 : ℝ) ^ (-s * (l : ℝ)) * ‖g₁‖ := hh_le
      _ ≤ C₂ * (2 : ℝ) ^ (-s * (l : ℝ)) * (max C₁ 0 * ‖g‖) := by
          gcongr
          exact hg₁_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      _ = (C₂ * max C₁ 0) * (2 : ℝ) ^ (-s * (l : ℝ)) * ‖g‖ := by ring
      _ ≤ C * (2 : ℝ) ^ (-s * (l : ℝ)) * ‖g‖ := by gcongr; exact le_max_left _ _
  calc eLpNorm (h : ℝ → ℂ) q volume
      = ENNReal.ofReal ‖h‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top h)]
    _ ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-s * (l : ℝ)) * ‖g‖) := ENNReal.ofReal_le_ofReal hnorm_le
    _ = ENNReal.ofReal (C * (2 : ℝ) ^ (-s * (l : ℝ))) * ENNReal.ofReal ‖g‖ :=
        ENNReal.ofReal_mul (by positivity)
    _ = ENNReal.ofReal (C * (2 : ℝ) ^ (-s * (l : ℝ))) * eLpNorm (g : ℝ → ℂ) q volume := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)]

/-- **Convergence of Littlewood–Paley partial sums in `L^q(ℝ)`** for `1 ≤ q ≤ ∞` and `s > 0`. -/
theorem tendsto_eLpNorm_sum_lpShell_sub {q : ℝ≥0∞} (hq : 1 ≤ q) {s : ℝ} (hs : 0 < s)
    {f : ℝ → ℂ} (hf : Integrable f volume) (hfin : besselPotentialNorm q s f < ⊤) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun x : ℝ ↦ f x - ∑ l ∈ Finset.range N, lpShell l f x) q volume)
      atTop (𝓝 0) := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  obtain ⟨C, hC, hshell⟩ := exists_eLpNorm_lpShell_le_besselPotentialNorm hq s
  obtain ⟨_, u, g, hloc, hu, hg⟩ := besselPotentialNorm_lt_top_iff.mp hfin
  have hmem_l : ∀ l : ℕ, MemLp (lpShell l f) q volume := fun l ↦
    (hshell l f hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  let v : ℕ → Lp ℂ q volume := fun l ↦ (hmem_l l).toLp (lpShell l f)
  have hv_norm : ∀ l : ℕ,
      ‖v l‖ ≤ C * (besselPotentialNorm q s f).toReal * ((2 : ℝ) ^ (-s)) ^ l := by
    intro l
    have h1 :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) (hshell l f hf)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    have h2 : ‖v l‖ = (eLpNorm (lpShell l f) q volume).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae (hmem_l l).coeFn_toLp]
    rw [h2]
    refine h1.trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    ring
  have hq_lt : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hgeom : Summable fun l : ℕ ↦ ((2 : ℝ) ^ (-s)) ^ l :=
    summable_geometric_of_lt_one (Real.rpow_nonneg two_pos.le _) hq_lt
  have hv_sum : Summable fun l : ℕ ↦ ‖v l‖ :=
    (hgeom.mul_left (C * (besselPotentialNorm q s f).toReal)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hv_norm
  have hv_hasSum : HasSum v (∑' l, v l) := hv_sum.of_norm.hasSum
  have hv_eq_u : ((∑' l, v l : Lp ℂ q volume) : 𝓢'(ℝ, ℂ)) = u := by
    have hlim1 : Tendsto (fun N ↦ ∑ l ∈ Finset.range N, (v l : 𝓢'(ℝ, ℂ))) atTop
        (𝓝 ((∑' l, v l : Lp ℂ q volume) : 𝓢'(ℝ, ℂ))) :=
      (hv_hasSum.map (Lp.toTemperedDistributionCLM ℂ volume q)
        (Lp.toTemperedDistributionCLM ℂ volume q).continuous).tendsto_sum_nat
    have hlim2 : Tendsto (fun N ↦ ∑ l ∈ Finset.range N, littlewoodPaleyBlock ℂ lpBump l u)
        atTop (𝓝 u) := tendsto_sum_littlewoodPaleyBlock lpBump u
    have hterm : ∀ l : ℕ, (v l : 𝓢'(ℝ, ℂ)) = littlewoodPaleyBlock ℂ lpBump l u := fun l ↦ by
      have hfLp : MemLp f 1 volume := memLp_one_iff_integrable.mpr hf
      let f1 : Lp ℂ 1 volume := hfLp.toLp f
      have hf1_eq : (f1 : 𝓢'(ℝ, ℂ)) = u := by
        ext φ; rw [Lp.toTemperedDistribution_apply, (hu φ).2]
        exact integral_congr_ae (hfLp.coeFn_toLp.mono fun x hx ↦ by
          dsimp only; rw [show (f1 : ℝ → ℂ) x = f x from hx])
      ext φ
      rw [Lp.toTemperedDistribution_apply, ← hf1_eq, littlewoodPaleyBlock_apply]
      have hfm : fourierMultiplierCLM ℂ (fun ξ ↦ (lpBump.inhomogeneousLittlewoodPaley l ξ : ℂ))
          (f1 : 𝓢'(ℝ, ℂ)) φ =
          fourierMultiplierCLM ℂ (lpFreqSchwartz l : ℝ → ℂ) (f1 : 𝓢'(ℝ, ℂ)) φ := rfl
      rw [hfm, fourierMultiplierCLM_toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [(hmem_l l).coeFn_toLp] with x hx
      rw [show (v l : ℝ → ℂ) x = lpShell l f x from hx, lpShell_def]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant volume x).ae
        hfLp.coeFn_toLp] with y hy
      simp [f1, hy]
    simp_rw [hterm] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  have hsum_ae : ((∑' l, v l : Lp ℂ q volume) : ℝ → ℂ) =ᵐ[volume] f :=
    Lp.ae_eq_of_toTemperedDistribution_apply_eq (∑' l, v l) hloc fun φ ↦ by
      rw [hv_eq_u, (hu φ).2]
  have hnorm_tend : Tendsto (fun N ↦ ‖(∑' l, v l) - ∑ l ∈ Finset.range N, v l‖) atTop (𝓝 0) := by
    simpa [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp hv_hasSum.tendsto_sum_nat
  have heq : (fun N ↦ eLpNorm (fun x : ℝ ↦ f x - ∑ l ∈ Finset.range N, lpShell l f x) q volume) =
      fun N ↦ ENNReal.ofReal ‖(∑' l, v l) - ∑ l ∈ Finset.range N, v l‖ := by
    ext N
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    refine eLpNorm_congr_ae ?_
    have hsum_coe : ((∑ l ∈ Finset.range N, v l : Lp ℂ q volume) : ℝ → ℂ) =ᵐ[volume]
        fun x ↦ ∑ l ∈ Finset.range N, lpShell l f x := by
      induction N with
      | zero =>
        filter_upwards [Lp.coeFn_zero ℂ q volume] with x hx
        simp only [Finset.range_zero, Finset.sum_empty]
        exact hx
      | succ N ih =>
        rw [Finset.sum_range_succ]
        filter_upwards [Lp.coeFn_add (∑ l ∈ Finset.range N, v l) (v N), ih,
          (hmem_l N).coeFn_toLp] with x h1 h2 h3
        rw [h1, Pi.add_apply, h2, h3, Finset.sum_range_succ]
    filter_upwards [Lp.coeFn_sub (∑' l, v l) (∑ l ∈ Finset.range N, v l), hsum_ae, hsum_coe]
      with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  rw [heq]
  simpa using ENNReal.tendsto_ofReal hnorm_tend

/-- **Sobolev embedding `W^{q, s}(ℝ) ↪ L^q(ℝ)`** for all `1 ≤ q ≤ ∞` and `s > 0`. -/
theorem exists_eLpNorm_le_besselPotentialNorm {q : ℝ≥0∞} (hq : 1 ≤ q) {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ (f : ℝ → ℂ), Integrable f volume →
      eLpNorm f q volume ≤ ENNReal.ofReal C * besselPotentialNorm q s f := by
  obtain ⟨C₁, hC₁, hshell⟩ := exists_eLpNorm_lpShell_le_besselPotentialNorm hq s
  have hq_lt : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hgeom : Summable fun l : ℕ ↦ ((2 : ℝ) ^ (-s)) ^ l :=
    summable_geometric_of_lt_one (Real.rpow_nonneg two_pos.le _) hq_lt
  set S : ℝ := ∑' l : ℕ, ((2 : ℝ) ^ (-s)) ^ l
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < ((2 : ℝ) ^ (-s)) ^ 0)
      (hgeom.le_tsum 0 fun _ _ ↦ pow_nonneg (Real.rpow_nonneg two_pos.le _) _)
  refine ⟨C₁ * S, by positivity, fun f hf ↦ ?_⟩
  by_cases htop : besselPotentialNorm q s f = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  have hfin : besselPotentialNorm q s f < ⊤ := lt_top_iff_ne_top.mpr htop
  have htend := tendsto_eLpNorm_sum_lpShell_sub hq hs hf hfin
  have hpart : ∀ N : ℕ,
      eLpNorm (fun x : ℝ ↦ ∑ l ∈ Finset.range N, lpShell l f x) q volume ≤
        ENNReal.ofReal (C₁ * S) * besselPotentialNorm q s f := fun N ↦ by
    have htri : eLpNorm (fun x : ℝ ↦ ∑ l ∈ Finset.range N, lpShell l f x) q volume ≤
        ∑ l ∈ Finset.range N, eLpNorm (lpShell l f) q volume := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have hfun : (fun x : ℝ ↦ ∑ l ∈ Finset.range (N + 1), lpShell l f x) =
            (fun x : ℝ ↦ ∑ l ∈ Finset.range N, lpShell l f x) + lpShell N f := funext fun x ↦ by
          simp [Finset.sum_range_succ]
        rw [hfun]
        exact (eLpNorm_add_le hq).trans (by gcongr)
    calc eLpNorm (fun x : ℝ ↦ ∑ l ∈ Finset.range N, lpShell l f x) q volume
        ≤ ∑ l ∈ Finset.range N, eLpNorm (lpShell l f) q volume := htri
      _ ≤ ∑ l ∈ Finset.range N,
            ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-s * (l : ℝ))) * besselPotentialNorm q s f :=
          Finset.sum_le_sum fun l _ ↦ hshell l f hf
      _ = (∑ l ∈ Finset.range N, ENNReal.ofReal (C₁ * ((2 : ℝ) ^ (-s)) ^ l)) *
            besselPotentialNorm q s f := by
          rw [← Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
          congr 2; rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
      _ ≤ ENNReal.ofReal (C₁ * S) * besselPotentialNorm q s f := by
          gcongr
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (hgeom.sum_le_tsum (Finset.range N)
              fun _ _ ↦ pow_nonneg (Real.rpow_nonneg two_pos.le _) _)
            hC₁.le
  have hle : ∀ N : ℕ, eLpNorm f q volume ≤
      ENNReal.ofReal (C₁ * S) * besselPotentialNorm q s f +
        eLpNorm (fun x : ℝ ↦ f x - ∑ l ∈ Finset.range N, lpShell l f x) q volume := fun N ↦ by
    have hf_split : f = (fun x : ℝ ↦ ∑ l ∈ Finset.range N, lpShell l f x) +
        (fun x : ℝ ↦ f x - ∑ l ∈ Finset.range N, lpShell l f x) := funext fun x ↦ by simp
    calc eLpNorm f q volume
        = eLpNorm ((fun x : ℝ ↦ ∑ l ∈ Finset.range N, lpShell l f x) +
            (fun x : ℝ ↦ f x - ∑ l ∈ Finset.range N, lpShell l f x)) q volume := by
          conv_lhs => rw [hf_split]
      _ ≤ eLpNorm (fun x : ℝ ↦ ∑ l ∈ Finset.range N, lpShell l f x) q volume +
            eLpNorm (fun x : ℝ ↦ f x - ∑ l ∈ Finset.range N, lpShell l f x) q volume :=
          eLpNorm_add_le hq
      _ ≤ _ := by gcongr; exact hpart N
  have hlim : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (C₁ * S) * besselPotentialNorm q s f +
      eLpNorm (fun x : ℝ ↦ f x - ∑ l ∈ Finset.range N, lpShell l f x) q volume)
      atTop (𝓝 (ENNReal.ofReal (C₁ * S) * besselPotentialNorm q s f + 0)) :=
    tendsto_const_nhds.add htend
  rw [add_zero] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall hle)

/-- **`L¹` Fourier norm bound for Littlewood–Paley shells**: for `2 ≤ q ≤ ∞`, `s : ℝ`, and
`f` supported in `[1/2, 2]`, `∫⁻ ‖𝓕 (lpShell l f) ξ‖ₑ dξ ≤ C · 2^{l (1/2 - s)} ‖f‖_{W^{q, s}}`. -/
theorem exists_lintegral_enorm_fourier_lpShell_le {q : ℝ≥0∞} (hq : 2 ≤ q) (s : ℝ) :
    ∃ C > 0, ∀ (l : ℕ) (f : ℝ → ℂ), Integrable f volume → Function.support f ⊆ Icc (1 / 2 : ℝ) 2 →
      Integrable (𝓕 (lpShell l f)) volume ∧
      ∫⁻ ξ : ℝ, ‖𝓕 (lpShell l f) ξ‖ₑ ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ ((l : ℝ) * (1 / 2 - s))) * besselPotentialNorm q s f := by
  obtain ⟨C₁, hC₁, hshell⟩ := exists_eLpNorm_lpShell_le_besselPotentialNorm one_le_two s
  obtain ⟨C₂, hC₂, hemb⟩ := exists_besselPotentialNorm_two_le_of_support_subset_Icc (1 / 2) 2 s hq
  refine ⟨2 * C₁ * C₂, by positivity, fun l f hf hsupp ↦ ?_⟩
  have hFcont : Continuous (𝓕 (lpShell l f)) := (lpShell_integrable l hf).continuous_fourier
  let I : Set ℝ := Icc (-((2 : ℝ) ^ (l + 1))) ((2 : ℝ) ^ (l + 1))
  have hFsupp : Function.support (𝓕 (lpShell l f)) ⊆ I := by
    intro ξ hξ
    rw [Function.mem_support] at hξ
    by_contra hnot
    apply hξ
    refine fourier_lpShell_eq_zero_of_le_abs hf ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h1 | h2
    · exact le_abs.mpr (Or.inr (by linarith))
    · exact le_abs.mpr (Or.inl h2.le)
  have hFint : Integrable (𝓕 (lpShell l f)) volume :=
    hFcont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      isCompact_Icc hFsupp)
  refine ⟨hFint, ?_⟩
  have hvol : volume I = ENNReal.ofReal ((2 : ℝ) ^ (l + 2)) := by
    dsimp [I]
    rw [Real.volume_Icc]
    congr 1; ring
  have hcs : ∫⁻ ξ : ℝ, ‖𝓕 (lpShell l f) ξ‖ₑ ≤
      (volume I) ^ (1 / 2 : ℝ) * eLpNorm (𝓕 (lpShell l f)) 2 volume := by
    have hrest : ∫⁻ ξ : ℝ, ‖𝓕 (lpShell l f) ξ‖ₑ = ∫⁻ ξ in I, ‖𝓕 (lpShell l f) ξ‖ₑ :=
      (setLIntegral_eq_of_support_subset fun ξ hξ ↦ hFsupp (by
        rw [Function.mem_support] at hξ ⊢; exact fun h0 ↦ hξ (by simp [h0]))).symm
    rw [hrest, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hFcont.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict I)
      (Real.HolderConjugate.two_two) (f := fun _ ↦ (1 : ℝ≥0∞))
      (g := fun ξ ↦ ‖𝓕 (lpShell l f) ξ‖ₑ) aemeasurable_const hFcont.measurable.eNorm.aemeasurable
    simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const,
      Measure.restrict_apply_univ] at h
    exact h.trans (mul_le_mul_right (ENNReal.rpow_le_rpow
      (setLIntegral_le_lintegral I _) (by norm_num)) _)
  have hsqrt : (volume I) ^ (1 / 2 : ℝ) = ENNReal.ofReal (2 * (2 : ℝ) ^ ((l : ℝ) / 2)) := by
    rw [hvol, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    congr 1
    rw [← Real.rpow_natCast 2 (l + 2), ← Real.rpow_mul two_pos.le, Nat.cast_add, Nat.cast_ofNat,
      show ((l : ℝ) + 2) * (1 / 2 : ℝ) = 1 + (l : ℝ) / 2 by ring, Real.rpow_add two_pos,
      Real.rpow_one]
  calc ∫⁻ ξ : ℝ, ‖𝓕 (lpShell l f) ξ‖ₑ
      ≤ (volume I) ^ (1 / 2 : ℝ) * eLpNorm (𝓕 (lpShell l f)) 2 volume := hcs
    _ = ENNReal.ofReal (2 * (2 : ℝ) ^ ((l : ℝ) / 2)) * eLpNorm (lpShell l f) 2 volume := by
        rw [hsqrt, eLpNorm_fourier_two (lpShell_integrable l hf)]
    _ ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ ((l : ℝ) / 2)) *
          (ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-s * (l : ℝ))) * besselPotentialNorm 2 s f) :=
        mul_le_mul_right (hshell l f hf) _
    _ ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ ((l : ℝ) / 2)) *
          (ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-s * (l : ℝ))) *
            (ENNReal.ofReal C₂ * besselPotentialNorm q s f)) := by
        gcongr; exact hemb f hsupp
    _ = ENNReal.ofReal (2 * C₁ * C₂ * (2 : ℝ) ^ ((l : ℝ) * (1 / 2 - s))) *
          besselPotentialNorm q s f := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have hpow : (2 : ℝ) ^ ((l : ℝ) / 2) * (2 : ℝ) ^ (-s * (l : ℝ)) =
            (2 : ℝ) ^ ((l : ℝ) * (1 / 2 - s)) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
        calc 2 * (2 : ℝ) ^ ((l : ℝ) / 2) * (C₁ * (2 : ℝ) ^ (-s * (l : ℝ))) * C₂
            = 2 * C₁ * C₂ * ((2 : ℝ) ^ ((l : ℝ) / 2) * (2 : ℝ) ^ (-s * (l : ℝ))) := by ring
          _ = 2 * C₁ * C₂ * (2 : ℝ) ^ ((l : ℝ) * (1 / 2 - s)) := by rw [hpow]

private lemma continuous_sum_range {g : ℕ → ℝ → ℂ} (hg : ∀ l, Continuous (g l)) (n : ℕ) :
    Continuous fun x : ℝ ↦ ∑ l ∈ Finset.range n, g l x := by
  induction n with
  | zero => simpa using continuous_const
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hg n)

private lemma integrable_sum_range {g : ℕ → ℝ → ℂ} (hg : ∀ l, Integrable (g l) volume) (n : ℕ) :
    Integrable (fun x : ℝ ↦ ∑ l ∈ Finset.range n, g l x) volume := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hg n)

private lemma integral_sum_range {g : ℕ → ℝ → ℂ} (hg : ∀ l, Integrable (g l) volume) (n : ℕ) :
    (∫ x : ℝ, ∑ l ∈ Finset.range n, g l x) = ∑ l ∈ Finset.range n, ∫ x : ℝ, g l x := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_sum_range hg n) (hg n), ih]

/-- **Uniform-norm smooth Littlewood–Paley partial sums**: for `1 ≤ q ≤ ∞` and `β > 0`, the
partial sums `u_k = ∑_{l ≤ k} Δ_l f` are continuous, bounded, integrable, uniformly bounded in
`W^{q, β}(ℝ)` by `C · ‖f‖_{W^{q, β}}`, and converge to `f` in `L^q(ℝ)`. -/
theorem exists_lpSmoothApprox_besselPotentialNorm_le {q : ℝ≥0∞} (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ (f : ℝ → ℂ), Integrable f volume → besselPotentialNorm q β f < ⊤ →
      ∃ u : ℕ → ℝ → ℂ,
        (∀ k, Continuous (u k) ∧ Integrable (u k) volume ∧ (∃ B : ℝ, ∀ x, ‖u k x‖ ≤ B) ∧
          besselPotentialNorm q β (u k) ≤ ENNReal.ofReal C * besselPotentialNorm q β f) ∧
        Tendsto (fun k ↦ eLpNorm (fun x ↦ f x - u k x) q volume) atTop (𝓝 0) := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  let K₀ : ℝ := ∫ x : ℝ, ‖𝓕⁻ (fun ξ : ℝ ↦ (lpBump ξ : ℂ)) x‖
  set C : ℝ := max K₀ 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun f hf hfin ↦ ?_⟩
  let u : ℕ → ℝ → ℂ := fun k x ↦ ∑ l ∈ Finset.range (k + 1), lpShell l f x
  refine ⟨u, fun k ↦ ?_, ?_⟩
  · have hcont : Continuous (u k) := continuous_sum_range (fun l ↦ lpShell_continuous l hf) (k + 1)
    have hint : Integrable (u k) volume :=
      integrable_sum_range (fun l ↦ lpShell_integrable l hf) (k + 1)
    have hbdd : ∃ B : ℝ, ∀ x, ‖u k x‖ ≤ B := by
      choose Bl _ hBl using fun l ↦ lpShell_bounded l hf
      refine ⟨∑ l ∈ Finset.range (k + 1), Bl l, fun x ↦ ?_⟩
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ hBl l x)
    have hsob : besselPotentialNorm q β (u k) ≤ ENNReal.ofReal C * besselPotentialNorm q β f := by
      obtain ⟨_, uf, g, hloc, huf, hgf⟩ := besselPotentialNorm_lt_top_iff.mp hfin
      rw [besselPotentialNorm_eq_of_besselPotential_eq hloc huf hgf]
      have hsc_ne : (((2 : ℝ) ^ k)⁻¹ : ℝ) ≠ 0 := inv_ne_zero (pow_ne_zero k two_ne_zero)
      let σ : 𝓢(ℝ, ℂ) :=
        ((lpBump.hasCompactSupport.comp_smul hsc_ne).comp_left Complex.ofReal_zero).toSchwartzMap
          (Complex.ofRealCLM.contDiff.comp
            (lpBump.contDiff.comp (contDiff_const_smul (((2 : ℝ) ^ k)⁻¹ : ℝ))))
      have hσ_coe : (σ : ℝ → ℂ) = fun ξ : ℝ ↦ (lpBump (((2 : ℝ) ^ k)⁻¹ • ξ) : ℂ) := rfl
      obtain ⟨gk, hgk, hgk_le⟩ := exists_fourierMultiplierCLM_eq_and_norm_le σ g
      have hK_eq : ∫ x : ℝ, ‖𝓕⁻ (σ : ℝ → ℂ) x‖ = K₀ := by
        rw [hσ_coe]
        exact TauCeti.integral_norm_fourierInv_comp_smul (fun ξ : ℝ ↦ (lpBump ξ : ℂ)) hsc_ne
      have hfLp : MemLp f 1 volume := memLp_one_iff_integrable.mpr hf
      let f1 : Lp ℂ 1 volume := hfLp.toLp f
      have hf1_eq : (f1 : 𝓢'(ℝ, ℂ)) = uf := by
        ext φ; rw [Lp.toTemperedDistribution_apply, (huf φ).2]
        exact integral_congr_ae (hfLp.coeFn_toLp.mono fun x hx ↦ by
          dsimp only; rw [show (f1 : ℝ → ℂ) x = f x from hx])
      let uk_d : 𝓢'(ℝ, ℂ) := fourierMultiplierCLM ℂ (σ : ℝ → ℂ) uf
      have huk_pair : ∀ φ : 𝓢(ℝ, ℂ),
          Integrable (fun x : ℝ ↦ φ x • u k x) volume ∧ uk_d φ = ∫ x, φ x • u k x := by
        intro φ
        have hsum_eq : uk_d = ∑ l ∈ Finset.range (k + 1), littlewoodPaleyBlock ℂ lpBump l uf := by
          dsimp [uk_d]
          rw [hσ_coe, ← sum_littlewoodPaleyBlock_range lpBump k]
          simp
        have hterm : ∀ l : ℕ, littlewoodPaleyBlock ℂ lpBump l uf φ =
            ∫ x, φ x • lpShell l f x := fun l ↦ by
          rw [← hf1_eq, littlewoodPaleyBlock_apply]
          have hfm : fourierMultiplierCLM ℂ (fun ξ ↦ (lpBump.inhomogeneousLittlewoodPaley l ξ : ℂ))
              (f1 : 𝓢'(ℝ, ℂ)) φ =
              fourierMultiplierCLM ℂ (lpFreqSchwartz l : ℝ → ℂ) (f1 : 𝓢'(ℝ, ℂ)) φ := rfl
          rw [hfm, fourierMultiplierCLM_toTemperedDistribution_apply]
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only; congr 1; rw [lpShell_def]
          refine integral_congr_ae ?_
          filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant volume x).ae
            hfLp.coeFn_toLp] with y hy
          simp [f1, hy]
        have hint_l : ∀ l : ℕ, Integrable (fun x : ℝ ↦ φ x • lpShell l f x) volume := fun l ↦ by
          obtain ⟨B, -, hB⟩ := lpShell_bounded l hf
          refine (φ.integrable (μ := volume)).norm.const_mul (max B 0) |>.mono' ?_
            (.of_forall fun x ↦ ?_)
          · exact (φ.continuous.smul (lpShell_continuous l hf)).aestronglyMeasurable
          · rw [norm_smul, mul_comm]
            exact mul_le_mul_of_nonneg_right ((hB x).trans (le_max_left _ _)) (norm_nonneg _)
        have hfun_eq : (fun x : ℝ ↦ φ x • u k x) =
            fun x : ℝ ↦ ∑ l ∈ Finset.range (k + 1), φ x • lpShell l f x := funext fun x ↦ by
          simp only [u, smul_eq_mul, Finset.mul_sum]
        rw [hfun_eq]
        refine ⟨integrable_sum_range hint_l (k + 1), ?_⟩
        rw [hsum_eq, FunLike.coe_sum, Finset.sum_apply, integral_sum_range hint_l (k + 1)]
        exact Finset.sum_congr rfl fun l _ ↦ hterm l
      have hbuk : besselPotential ℝ ℂ β uk_d = (gk : 𝓢'(ℝ, ℂ)) := by
        dsimp [uk_d]
        rw [← hgk, ← hgf]
        simp only [besselPotential]
        rw [fourierMultiplierCLM_fourierMultiplierCLM_apply σ.hasTemperateGrowth (by fun_prop),
          fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) σ.hasTemperateGrowth,
          mul_comm]
      rw [besselPotentialNorm_eq_of_besselPotential_eq hint.locallyIntegrable huk_pair hbuk]
      have hgk_bound : ‖gk‖ ≤ C * ‖g‖ := by
        refine hgk_le.trans ?_
        rw [hK_eq]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      calc eLpNorm (gk : ℝ → ℂ) q volume
          = ENNReal.ofReal ‖gk‖ := by
            rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top gk)]
        _ ≤ ENNReal.ofReal (C * ‖g‖) := ENNReal.ofReal_le_ofReal hgk_bound
        _ = ENNReal.ofReal C * eLpNorm (g : ℝ → ℂ) q volume := by
            rw [ENNReal.ofReal_mul hC.le, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)]
    exact ⟨hcont, hint, hbdd, hsob⟩
  · exact (tendsto_eLpNorm_sum_lpShell_sub hq hβ hf hfin).comp (tendsto_add_atTop_nat 1)

end LittlewoodPaleyShells

end TemperedDistribution
