module

public import PaperLib.Analysis.ODE.SubwavelengthTransfer
public import PaperLib.Analysis.SpecialFunctions.ComplexSinc

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Gap Sinc Estimates and Transfer Residual for Subwavelength Resonator Arrays

This module builds the finite-dimensional transmission reduction and low-frequency error analysis
for uniform one-dimensional subwavelength resonator arrays (`ODE.SubwavelengthChain.uniform`) in
the high-contrast regime `κ = v^2 ρ_b / τ^2`, `ρ = ρ_b / τ^2`, `ω = τ μ` (`δ = τ^2`):

1. **Gap fundamental solutions and `PaperLib.Complex.sinc` estimates**: uniform bounds, derivative
   identities (`ODE.hasDerivAt_real_mul_sinc`, `ODE.hasDerivAt_real_cos_mul`), Pythagorean identity
   (`ODE.cos_sq_add_mul_sinc_sq`), and Lipschitz regularity (`ODE.exists_gap_sinc_cos_lipschitz`)
   for `Complex.cos`, `PaperLib.Complex.sinc`, and `(PaperLib.Complex.sinc)⁻¹` on the closed disk
   `‖z‖ ≤ 1 / 2`.
2. **Transfer recurrence and interface residual**: `ODE.gaugeTransferLeftSlope`,
   `ODE.gaugeTransferRightVal`, and `ODE.gaugeTransferResidual` measuring the scaled right-boundary
   flux mismatch `γ_b / (1 - exp (-γ_b ℓ)) * (u'_+ - p)` across all `N` resonators, its exact
   `τ = 0` limit `(μ^2 / v_b^2) • uL - 𝒞^{γ ρ_b} *ᵥ uL`
   (`ODE.gaugeTransferResidual_zero_left`), and uniform `O(τ)` / `τ`-Lipschitz error bounds in `μ`
   (`ODE.gaugeTransferResidual_error_bounds`).

## Main declarations

- `ODE.cos_sq_add_mul_sinc_sq`, `ODE.hasDerivAt_real_mul_sinc`, `ODE.hasDerivAt_real_cos_mul`,
  `ODE.norm_sinc_sub_one_le`, `ODE.sinc_ball_bounds`, `ODE.cos_ball_bound`,
  `ODE.exists_gap_sinc_cos_lipschitz`.
- `ODE.gaugeTransferLeftSlope`, `ODE.gaugeTransferLeftSlope_zero`,
  `ODE.gaugeTransferLeftSlope_succ`, `ODE.gaugeTransferRightVal`,
  `ODE.gaugeTransferRightVal_apply`, `ODE.gaugeTransferRightVal_zero_left`,
  `ODE.gaugeTransferResidual`, `ODE.gaugeTransferResidual_apply_eq`,
  `ODE.gaugeTransferResidual_zero_left`, `ODE.gaugeTransferResidual_error_bounds`.
-/

public section

open Filter Set
open scoped BigOperators Matrix NNReal Topology

namespace ODE

/-! ### 1. Sinc and Cosine Gap Estimates -/

section GapSincTools

private lemma mul_sinc_eq_sin (z : ℂ) : z * PaperLib.Complex.sinc z = Complex.sin z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [PaperLib.Complex.sinc_of_ne_zero hz, mul_div_cancel₀ _ hz]

/-- Complex Pythagorean identity `cos(z)^2 + z^2 sinc(z)^2 = 1`. -/
theorem cos_sq_add_mul_sinc_sq (z : ℂ) :
    Complex.cos z ^ 2 + z ^ 2 * PaperLib.Complex.sinc z ^ 2 = 1 := by
  calc Complex.cos z ^ 2 + z ^ 2 * PaperLib.Complex.sinc z ^ 2
      = Complex.cos z ^ 2 + (z * PaperLib.Complex.sinc z) ^ 2 := by ring
    _ = Complex.cos z ^ 2 + Complex.sin z ^ 2 := by rw [mul_sinc_eq_sin]
    _ = 1 := Complex.cos_sq_add_sin_sq z

/-- Derivative of `x ↦ x * sinc (k * x)` for real `x` and complex wavenumber `k`. -/
theorem hasDerivAt_real_mul_sinc (k : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) * PaperLib.Complex.sinc (k * (x : ℂ)))
      (Complex.cos (k * (t : ℂ))) t := by
  have hofReal : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := by
    convert Complex.ofRealCLM.hasDerivAt (x := t) using 1
    · funext x; rfl
    · rfl
  by_cases hk : k = 0
  · subst hk
    simpa only [zero_mul, PaperLib.Complex.sinc_zero, mul_one, Complex.cos_zero] using hofReal
  · have heq : (fun x : ℝ ↦ (x : ℂ) * PaperLib.Complex.sinc (k * (x : ℂ))) =
        fun x : ℝ ↦ Complex.sin (k * (x : ℂ)) / k := by
      funext x
      by_cases hx : x = 0
      · subst hx; simp
      · have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
        have hkx : k * (x : ℂ) ≠ 0 := mul_ne_zero hk hxc
        rw [PaperLib.Complex.sinc_of_ne_zero hkx]
        field_simp [hk, hxc]
    rw [heq]
    have hlin : HasDerivAt (fun x : ℝ ↦ k * (x : ℂ)) k t := by
      simpa only [mul_one] using hofReal.const_mul k
    have hd := ((Complex.hasDerivAt_sin (k * (t : ℂ))).scomp t hlin).div_const k
    convert hd using 1
    · funext x; rfl
    · simp only [smul_eq_mul, mul_div_cancel_left₀ _ hk]

/-- Derivative of `x ↦ cos (k * x)` expressed in terms of `x * sinc (k * x)`. -/
theorem hasDerivAt_real_cos_mul (k : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.cos (k * (x : ℂ)))
      (-(k ^ 2) * ((t : ℂ) * PaperLib.Complex.sinc (k * (t : ℂ)))) t := by
  have hofReal : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := by
    convert Complex.ofRealCLM.hasDerivAt (x := t) using 1
    · funext x; rfl
    · rfl
  have hlin : HasDerivAt (fun x : ℝ ↦ k * (x : ℂ)) k t := by
    simpa only [mul_one] using hofReal.const_mul k
  convert (Complex.hasDerivAt_cos (k * (t : ℂ))).scomp t hlin using 1
  · funext x; rfl
  · have hmul :
        k * ((t : ℂ) * PaperLib.Complex.sinc (k * (t : ℂ))) = Complex.sin (k * (t : ℂ)) := by
      rw [← mul_assoc, mul_sinc_eq_sin]
    calc -(k ^ 2) * ((t : ℂ) * PaperLib.Complex.sinc (k * (t : ℂ)))
        = -k * (k * ((t : ℂ) * PaperLib.Complex.sinc (k * (t : ℂ)))) := by ring
      _ = -k * Complex.sin (k * (t : ℂ)) := by rw [hmul]
      _ = k • -Complex.sin (k * (t : ℂ)) := by simp [smul_eq_mul]

/-- Quadratic Taylor remainder bound `‖PaperLib.Complex.sinc z - 1‖ ≤ (2 / 9) * ‖z‖^2` on
`‖z‖ ≤ 1 / 2`. -/
theorem norm_sinc_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖PaperLib.Complex.sinc z - 1‖ ≤ (2 / 9) * ‖z‖ ^ 2 := by
  let f : ℕ → ℂ := fun n ↦ (-1) ^ n * z ^ (2 * n) / (Nat.factorial (2 * n + 1) : ℂ)
  have hf_sum : HasSum (fun n : ℕ ↦ f (n + 1)) (PaperLib.Complex.sinc z - 1) := by
    have h := (hasSum_nat_add_iff' 1 (f := f)).mpr (PaperLib.Complex.hasSum_sinc z)
    simpa [f] using h
  have hterm_le : ∀ n : ℕ, ‖f (n + 1)‖ ≤ (‖z‖ ^ 2 / 6) * (1 / 4 : ℝ) ^ n := fun n ↦ by
    dsimp [f]
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      Complex.norm_natCast]
    have hfac : (6 : ℝ) ≤ (Nat.factorial (2 * (n + 1) + 1) : ℝ) := by
      exact_mod_cast (show Nat.factorial 3 ≤ Nat.factorial (2 * (n + 1) + 1) from
        Nat.factorial_le (by omega))
    have hz_pow : ‖z‖ ^ (2 * (n + 1)) ≤ ‖z‖ ^ 2 * (1 / 4 : ℝ) ^ n := by
      rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add, pow_mul]
      have hsq : ‖z‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg z]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hsq n) (sq_nonneg _)
    calc ‖z‖ ^ (2 * (n + 1)) / (Nat.factorial (2 * (n + 1) + 1) : ℝ)
        ≤ (‖z‖ ^ 2 * (1 / 4 : ℝ) ^ n) / 6 := div_le_div₀ (by positivity) hz_pow (by positivity) hfac
      _ = (‖z‖ ^ 2 / 6) * (1 / 4 : ℝ) ^ n := by ring
  have hsum_bd : Summable (fun n : ℕ ↦ (‖z‖ ^ 2 / 6) * (1 / 4 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  have hsum_norm : Summable (fun n : ℕ ↦ ‖f (n + 1)‖) :=
    hsum_bd.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  calc ‖PaperLib.Complex.sinc z - 1‖
      = ‖∑' n : ℕ, f (n + 1)‖ := by rw [hf_sum.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖f (n + 1)‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (‖z‖ ^ 2 / 6) * (1 / 4 : ℝ) ^ n := hsum_norm.tsum_le_tsum hterm_le hsum_bd
    _ = (‖z‖ ^ 2 / 6) * ∑' n : ℕ, (1 / 4 : ℝ) ^ n := tsum_mul_left
    _ = (‖z‖ ^ 2 / 6) * (1 - 1 / 4 : ℝ)⁻¹ := by
        rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    _ = (2 / 9) * ‖z‖ ^ 2 := by ring

/-- Upper and lower norm bounds `1 / 2 ≤ ‖PaperLib.Complex.sinc z‖ ≤ 2` and nonvanishing on
`‖z‖ ≤ 1 / 2`. -/
theorem sinc_ball_bounds {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ ‖PaperLib.Complex.sinc z‖ ∧ ‖PaperLib.Complex.sinc z‖ ≤ 2 ∧
      PaperLib.Complex.sinc z ≠ 0 := by
  have hs := norm_sinc_sub_one_le hz
  have hs' : ‖PaperLib.Complex.sinc z - 1‖ ≤ 1 / 18 := by nlinarith [norm_nonneg z]
  have h1 : ‖(1 : ℂ)‖ - ‖PaperLib.Complex.sinc z‖ ≤ ‖PaperLib.Complex.sinc z - 1‖ := by
    rw [norm_sub_rev]; exact norm_sub_norm_le _ _
  have h2 : ‖PaperLib.Complex.sinc z‖ - ‖(1 : ℂ)‖ ≤ ‖PaperLib.Complex.sinc z - 1‖ :=
    norm_sub_norm_le _ _
  simp only [norm_one] at h1 h2
  have hlb : (1 / 2 : ℝ) ≤ ‖PaperLib.Complex.sinc z‖ := by linarith
  exact ⟨hlb, by linarith, norm_pos_iff.mp (by linarith)⟩

/-- Uniform norm bound `‖Complex.cos z‖ ≤ Real.cosh (1 / 2)` on `‖z‖ ≤ 1 / 2`. -/
theorem cos_ball_bound {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.cos z‖ ≤ Real.cosh (1 / 2) := by
  have him : |z.im| ≤ 1 / 2 := (Complex.abs_im_le_norm z).trans hz
  exact (PaperLib.Complex.norm_cos_le_cosh_im z).trans
    (Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]))

/-- Uniform Lipschitz constants for `Complex.cos`, `PaperLib.Complex.sinc`, and
`(PaperLib.Complex.sinc)⁻¹` on the closed disk `Metric.closedBall (0 : ℂ) (1 / 2)`. -/
theorem exists_gap_sinc_cos_lipschitz :
    ∃ K : ℝ≥0,
      LipschitzOnWith K Complex.cos (Metric.closedBall (0 : ℂ) (1 / 2)) ∧
      LipschitzOnWith K PaperLib.Complex.sinc (Metric.closedBall (0 : ℂ) (1 / 2)) ∧
      LipschitzOnWith K (fun z ↦ (PaperLib.Complex.sinc z)⁻¹)
        (Metric.closedBall (0 : ℂ) (1 / 2)) := by
  let s : Set ℂ := Metric.closedBall (0 : ℂ) (1 / 2)
  have hcos_lip : LipschitzOnWith ⟨Real.cosh (1 / 2), (Real.cosh_pos _).le⟩ Complex.cos s := by
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun z _ ↦ Complex.differentiableAt_cos) (fun z hz ↦ ?_) (convex_closedBall _ _)
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    change ‖deriv Complex.cos z‖ ≤ Real.cosh (1 / 2)
    rw [Complex.deriv_cos, norm_neg]
    have him : |z.im| ≤ 1 / 2 := (Complex.abs_im_le_norm z).trans hz
    exact (PaperLib.Complex.norm_sin_le_cosh_im z).trans
      (Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]))
  have hsinc_cd : ContDiff ℂ ⊤ PaperLib.Complex.sinc :=
    contDiff_iff_contDiffAt.mpr fun z ↦ (PaperLib.Complex.analyticAt_sinc z).contDiffAt
  have hsinc_deriv_cont : Continuous (deriv PaperLib.Complex.sinc) :=
    hsinc_cd.continuous_deriv (by simp)
  obtain ⟨Cs, hCs⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    hsinc_deriv_cont.continuousOn
  let Ks : ℝ≥0 := ⟨max Cs 0, le_max_right _ _⟩
  have hsinc_lip : LipschitzOnWith Ks PaperLib.Complex.sinc s := by
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun z _ ↦ PaperLib.Complex.differentiable_sinc z) (fun z hz ↦ ?_) (convex_closedBall _ _)
    change ‖deriv PaperLib.Complex.sinc z‖ ≤ max Cs 0
    exact (hCs z hz).trans (le_max_left _ _)
  have hinv_lip : LipschitzOnWith (4 * Ks) (fun z ↦ (PaperLib.Complex.sinc z)⁻¹) s := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro z₁ hz₁ z₂ hz₂
    rw [dist_eq_norm, dist_eq_norm]
    have h1 := lipschitzOnWith_iff_dist_le_mul.mp hsinc_lip z₁ hz₁ z₂ hz₂
    rw [dist_eq_norm, dist_eq_norm] at h1
    rw [Metric.mem_closedBall, dist_zero_right] at hz₁ hz₂
    have hb₁ := sinc_ball_bounds hz₁
    have hb₂ := sinc_ball_bounds hz₂
    have hsub : (PaperLib.Complex.sinc z₁)⁻¹ - (PaperLib.Complex.sinc z₂)⁻¹ =
        (PaperLib.Complex.sinc z₂ - PaperLib.Complex.sinc z₁) /
          (PaperLib.Complex.sinc z₁ * PaperLib.Complex.sinc z₂) := by
      field_simp [hb₁.2.2, hb₂.2.2]
    rw [hsub, norm_div, norm_mul, norm_sub_rev]
    have hden : (1 / 4 : ℝ) ≤ ‖PaperLib.Complex.sinc z₁‖ * ‖PaperLib.Complex.sinc z₂‖ := by
      nlinarith [hb₁.1, hb₂.1]
    calc ‖PaperLib.Complex.sinc z₁ - PaperLib.Complex.sinc z₂‖ /
          (‖PaperLib.Complex.sinc z₁‖ * ‖PaperLib.Complex.sinc z₂‖)
        ≤ ((Ks : ℝ) * ‖z₁ - z₂‖) / (1 / 4 : ℝ) :=
          div_le_div₀ (by positivity) h1 (by norm_num) hden
      _ = ((4 * Ks : ℝ≥0) : ℝ) * ‖z₁ - z₂‖ := by push_cast; ring
  let K : ℝ≥0 := max ⟨Real.cosh (1 / 2), (Real.cosh_pos _).le⟩ (max Ks (4 * Ks))
  exact ⟨K, hcos_lip.weaken (le_max_left _ _),
    hsinc_lip.weaken (le_max_of_le_right (le_max_left _ _)),
    hinv_lip.weaken (le_max_of_le_right (le_max_right _ _))⟩

end GapSincTools

/-! ### 2. Linear Transfer Recurrence and Uniform Perturbation Bounds -/

section TransferRecurrence

private noncomputable def transferLeftSlopeStep (N : ℕ) (γ vb v ℓ s ρb : ℝ) (τ : ℝ) (μ : ℂ) :
    ℕ → ((Fin N → ℂ) →ₗ[ℂ] ℂ) × ((Fin N → ℂ) →ₗ[ℂ] ℂ)
  | 0 =>
    if h0 : 0 < N then
      let k : ℂ := (τ : ℂ) * μ / (v : ℂ)
      let w : ℂ := (τ : ℂ) ^ 2 * μ ^ 2 / (vb : ℂ) ^ 2
      let dL : (Fin N → ℂ) →ₗ[ℂ] ℂ := (-Complex.I * k) • LinearMap.proj ⟨0, h0⟩
      let uR : (Fin N → ℂ) →ₗ[ℂ] ℂ :=
        dampedHelmholtzFundOne (γ * ρb) w ℓ • LinearMap.proj ⟨0, h0⟩ +
          ((τ : ℂ) ^ 2 * dampedHelmholtzFundTwo (γ * ρb) w ℓ) • dL
      (dL, uR)
    else (0, 0)
  | m + 1 =>
    let prev := transferLeftSlopeStep N γ vb v ℓ s ρb τ μ m
    if hm : m + 1 < N then
      let k : ℂ := (τ : ℂ) * μ / (v : ℂ)
      let w : ℂ := (τ : ℂ) ^ 2 * μ ^ 2 / (vb : ℂ) ^ 2
      let ks : ℂ := k * (s : ℂ)
      let cGap : ℂ := Complex.cos ks / ((s : ℂ) * PaperLib.Complex.sinc ks)
      let cInv : ℂ := 1 / ((s : ℂ) * PaperLib.Complex.sinc ks)
      let dL : (Fin N → ℂ) →ₗ[ℂ] ℂ :=
        cGap • LinearMap.proj ⟨m + 1, hm⟩ - cInv • prev.2
      let uR : (Fin N → ℂ) →ₗ[ℂ] ℂ :=
        dampedHelmholtzFundOne (γ * ρb) w ℓ • LinearMap.proj ⟨m + 1, hm⟩ +
          ((τ : ℂ) ^ 2 * dampedHelmholtzFundTwo (γ * ρb) w ℓ) • dL
      (dL, uR)
    else (0, 0)

private noncomputable def transferRightFlux (N : ℕ) (γ vb v ℓ s ρb : ℝ) (τ : ℝ) (μ : ℂ)
    (i : Fin N) : (Fin N → ℂ) →ₗ[ℂ] ℂ :=
  let w : ℂ := (τ : ℂ) ^ 2 * μ ^ 2 / (vb : ℂ) ^ 2
  let dL := (transferLeftSlopeStep N γ vb v ℓ s ρb τ μ i.1).1
  (-(μ ^ 2 / (vb : ℂ) ^ 2) * dampedHelmholtzFundTwo (γ * ρb) w ℓ) • LinearMap.proj i +
    dampedHelmholtzFundTwoDeriv (γ * ρb) w ℓ • dL

private noncomputable def transferRightSlope (N : ℕ) (γ vb v ℓ s ρb : ℝ) (τ : ℝ) (μ : ℂ)
    (i : Fin N) : (Fin N → ℂ) →ₗ[ℂ] ℂ :=
  let k : ℂ := (τ : ℂ) * μ / (v : ℂ)
  let ks : ℂ := k * (s : ℂ)
  let uR := (transferLeftSlopeStep N γ vb v ℓ s ρb τ μ i.1).2
  if hi : i.1 + 1 < N then
    (1 / ((s : ℂ) * PaperLib.Complex.sinc ks)) • LinearMap.proj ⟨i.1 + 1, hi⟩ -
      (Complex.cos ks / ((s : ℂ) * PaperLib.Complex.sinc ks)) • uR
  else
    (Complex.I * k) • uR

/-- Normalized left-boundary resonator slope `d_i^L = u'_+(x_i^L) / τ^2` generated recursively
from left boundary values `uL : Fin N → ℂ`. -/
noncomputable def gaugeTransferLeftSlope (N : ℕ) (ℓ s γ v κb ρb : ℝ) (τ : ℝ) (μ : ℂ)
    (i : Fin N) : (Fin N → ℂ) →ₗ[ℂ] ℂ :=
  (transferLeftSlopeStep N γ (Real.sqrt (κb / ρb)) v ℓ s ρb τ μ i.1).1

/-- Right-endpoint resonator value `u_i^R = u(x_i^R)` generated by the damped Helmholtz transfer
map from left boundary values `uL : Fin N → ℂ`. -/
noncomputable def gaugeTransferRightVal (N : ℕ) (ℓ s γ v κb ρb : ℝ) (τ : ℝ) (μ : ℂ)
    (i : Fin N) : (Fin N → ℂ) →ₗ[ℂ] ℂ :=
  (transferLeftSlopeStep N γ (Real.sqrt (κb / ρb)) v ℓ s ρb τ μ i.1).2

/-- Initial left-boundary slope `d_0^L = -i (τ μ / v) u_0^L` from the left Sommerfeld condition. -/
theorem gaugeTransferLeftSlope_zero {N : ℕ} (ℓ s γ v κb ρb : ℝ) (τ : ℝ) (μ : ℂ)
    (i : Fin N) (hi : i.1 = 0) (uL : Fin N → ℂ) :
    gaugeTransferLeftSlope N ℓ s γ v κb ρb τ μ i uL =
      (-Complex.I * ((τ : ℂ) * μ / (v : ℂ))) * uL i := by
  have h0 : 0 < N := by omega
  have hieq : i = ⟨0, h0⟩ := Fin.ext hi
  subst hieq
  simp [gaugeTransferLeftSlope, transferLeftSlopeStep, h0]

/-- Recursive gap-matching formula for `ODE.gaugeTransferLeftSlope` at resonator `m + 1`. -/
theorem gaugeTransferLeftSlope_succ {N : ℕ} (ℓ s γ v κb ρb : ℝ) (τ : ℝ) (μ : ℂ)
    (m : ℕ) (hm : m + 1 < N) (uL : Fin N → ℂ) :
    let k : ℂ := (τ : ℂ) * μ / (v : ℂ)
    let ks : ℂ := k * (s : ℂ)
    gaugeTransferLeftSlope N ℓ s γ v κb ρb τ μ ⟨m + 1, hm⟩ uL =
      (Complex.cos ks / ((s : ℂ) * PaperLib.Complex.sinc ks)) * uL ⟨m + 1, hm⟩ -
        (1 / ((s : ℂ) * PaperLib.Complex.sinc ks)) *
          gaugeTransferRightVal N ℓ s γ v κb ρb τ μ ⟨m, by omega⟩ uL := by
  simp [gaugeTransferLeftSlope, gaugeTransferRightVal, transferLeftSlopeStep, hm]

/-- Endpoint evaluation `u_i^R = φ₁(w, ℓ) u_i^L + τ^2 φ₂(w, ℓ) d_i^L` for
`ODE.gaugeTransferRightVal`. -/
theorem gaugeTransferRightVal_apply {N : ℕ} (ℓ s γ v κb ρb : ℝ) (τ : ℝ) (μ : ℂ)
    (i : Fin N) (uL : Fin N → ℂ) :
    let γb : ℝ := γ * ρb
    let w : ℂ := (τ : ℂ) ^ 2 * μ ^ 2 / ((Real.sqrt (κb / ρb) : ℝ) : ℂ) ^ 2
    gaugeTransferRightVal N ℓ s γ v κb ρb τ μ i uL =
      dampedHelmholtzFundOne γb w ℓ * uL i +
        ((τ : ℂ) ^ 2 * dampedHelmholtzFundTwo γb w ℓ) *
          gaugeTransferLeftSlope N ℓ s γ v κb ρb τ μ i uL := by
  cases hi : i.1 with
  | zero =>
    have h0 : 0 < N := by omega
    have hieq : i = ⟨0, h0⟩ := Fin.ext hi
    subst hieq
    simp [gaugeTransferRightVal, gaugeTransferLeftSlope, transferLeftSlopeStep, h0]
  | succ m =>
    have hm : m + 1 < N := by omega
    have hieq : i = ⟨m + 1, hm⟩ := Fin.ext hi
    subst hieq
    simp [gaugeTransferRightVal, gaugeTransferLeftSlope, transferLeftSlopeStep, hm]

/-- Linearized interface flux-mismatch operator `ODE.gaugeTransferResidual` at contrast `δ = τ^2`
and scaled frequency `ω = τ μ` for uniform resonator arrays with interior length `ℓ`, spacing `s`,
gauge potential `γ`, background wave speed `v`, resonator bulk modulus `κ_b`, and density `ρ_b`.
For `τ = 0`, it equals `((μ^2 / v_b^2) I - 𝒞^{γ ρ_b}) u^L`; for `τ > 0`, vanishing residual
yields an exact solution of `ODE.IsSubwavelengthResonance`. -/
noncomputable def gaugeTransferResidual (N : ℕ) (ℓ s γ v κb ρb : ℝ) (τ : ℝ) (μ : ℂ) :
    (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
  let γb : ℝ := γ * ρb
  let vb : ℝ := Real.sqrt (κb / ρb)
  let scale : ℂ := (γb : ℂ) / (1 - Complex.exp (-(γb : ℂ) * (ℓ : ℂ)))
  LinearMap.pi fun i : Fin N ↦
    scale • (transferRightSlope N γ vb v ℓ s ρb τ μ i -
      transferRightFlux N γ vb v ℓ s ρb τ μ i)

/-- Coordinatewise formula for `ODE.gaugeTransferResidual` as the scaled difference between the
exterior right slope and interior right flux at `x_i^R`. -/
theorem gaugeTransferResidual_apply_eq {N : ℕ} (ℓ s γ v κb ρb : ℝ) (τ : ℝ) (μ : ℂ)
    (uL : Fin N → ℂ) (i : Fin N) :
    let γb : ℝ := γ * ρb
    let vb : ℝ := Real.sqrt (κb / ρb)
    let scale : ℂ := (γb : ℂ) / (1 - Complex.exp (-(γb : ℂ) * (ℓ : ℂ)))
    let k : ℂ := (τ : ℂ) * μ / (v : ℂ)
    let w : ℂ := (τ : ℂ) ^ 2 * μ ^ 2 / (vb : ℂ) ^ 2
    let ks : ℂ := k * (s : ℂ)
    let uR := gaugeTransferRightVal N ℓ s γ v κb ρb τ μ i uL
    let dL := gaugeTransferLeftSlope N ℓ s γ v κb ρb τ μ i uL
    let rSlope :=
      if hi : i.1 + 1 < N then
        (1 / ((s : ℂ) * PaperLib.Complex.sinc ks)) * uL ⟨i.1 + 1, hi⟩ -
          (Complex.cos ks / ((s : ℂ) * PaperLib.Complex.sinc ks)) * uR
      else
        (Complex.I * k) * uR
    let rFlux :=
      -(μ ^ 2 / (vb : ℂ) ^ 2) * dampedHelmholtzFundTwo γb w ℓ * uL i +
        dampedHelmholtzFundTwoDeriv γb w ℓ * dL
    gaugeTransferResidual N ℓ s γ v κb ρb τ μ uL i = scale * (rSlope - rFlux) := by
  dsimp only
  simp only [gaugeTransferResidual, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    transferRightSlope, transferRightFlux, gaugeTransferRightVal, gaugeTransferLeftSlope,
    LinearMap.add_apply, LinearMap.proj_apply, smul_eq_mul]
  congr 1
  by_cases hi : i.1 + 1 < N
  · simp [hi]
  · simp [hi]

private lemma transferLeftSlopeStep_zero {N : ℕ} (γ vb v ℓ s ρb : ℝ)
    (hs : s ≠ 0) (μ : ℂ) (uL : Fin N → ℂ) :
    ∀ m : ℕ, (hm : m < N) →
      (transferLeftSlopeStep N γ vb v ℓ s ρb 0 μ m).2 uL = uL ⟨m, hm⟩ ∧
      (transferLeftSlopeStep N γ vb v ℓ s ρb 0 μ m).1 uL =
        if m = 0 then 0 else (uL ⟨m, hm⟩ - uL ⟨m - 1, by omega⟩) / (s : ℂ) := by
  intro m
  induction m with
  | zero =>
    intro hm
    simp [transferLeftSlopeStep, hm]
  | succ n ih =>
    intro hm
    obtain ⟨ihR, _⟩ := ih (by omega)
    simp only [transferLeftSlopeStep, hm, ↓reduceDIte, Complex.ofReal_zero, zero_mul, zero_div,
      zero_pow (by decide : 2 ≠ 0), Complex.cos_zero, PaperLib.Complex.sinc_zero, mul_one,
      dampedHelmholtzFundOne_zero_left, one_smul, zero_smul, add_zero,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    rw [ihR]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    refine ⟨trivial, ?_⟩
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    field_simp [hsc]

private lemma coth_half_eq_add_div_sub {x : ℝ} (hx : x ≠ 0) :
    Real.coth (x / 2) = (1 + Real.exp (-x)) / (1 - Real.exp (-x)) := by
  rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  have hhalf : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
  set e : ℝ := Real.exp (x / 2)
  have he_ne0 : e ≠ 0 := Real.exp_ne_zero _
  have he_ne1 : e ≠ 1 := fun h ↦ hhalf (Real.exp_injective (h.trans Real.exp_zero.symm))
  have he2_eq : Real.exp x = e ^ 2 := by dsimp [e]; rw [← Real.exp_nat_mul]; ring_nf
  have heneg2_eq : Real.exp (-x) = (e ^ 2)⁻¹ := by rw [Real.exp_neg, he2_eq]
  have he_sq_ne1 : e ^ 2 ≠ 1 := by
    intro hsq
    have hzero : (e - 1) * (e + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact he_ne1 (sub_eq_zero.mp h1)
    · linarith [Real.exp_pos (x / 2)]
  have h2 : 1 - (e ^ 2)⁻¹ ≠ 0 := by
    intro h0; exact he_sq_ne1 (inv_eq_one.mp (sub_eq_zero.mp h0).symm)
  have h3 : (e - e⁻¹) / 2 ≠ 0 := by
    apply div_ne_zero _ two_ne_zero
    intro h0
    have heq : e = e⁻¹ := sub_eq_zero.mp h0
    have hsq : e ^ 2 = 1 := by calc e ^ 2 = e * e := sq e
      _ = e * e⁻¹ := by nth_rw 2 [heq]
      _ = 1 := mul_inv_cancel₀ he_ne0
    exact he_sq_ne1 hsq
  rw [heneg2_eq]
  field_simp [he_ne0, h2, h3]

/-- Unconditional `τ = 0` evaluation of `ODE.gaugeTransferRightVal`: at zero contrast, every
right-endpoint value equals the corresponding left-endpoint value `uL i`. -/
@[simp]
theorem gaugeTransferRightVal_zero_left {N : ℕ} (ℓ s γ v κb ρb : ℝ) (μ : ℂ) (i : Fin N)
    (uL : Fin N → ℂ) :
    gaugeTransferRightVal N ℓ s γ v κb ρb 0 μ i uL = uL i := by
  have h := gaugeTransferRightVal_apply ℓ s γ v κb ρb 0 μ i uL
  dsimp only at h
  simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, zero_div, dampedHelmholtzFundOne_zero_left, one_mul, add_zero] at h
  exact h

/-- Exact `τ = 0` evaluation of `ODE.gaugeTransferResidual`: at zero contrast, the transfer
residual coincides with `(μ^2 / v_b^2) • uL - (𝒞^{γ ρ_b}) *ᵥ uL`. -/
theorem gaugeTransferResidual_zero_left {N : ℕ} (hN : 2 ≤ N) {ℓ s γ v κb ρb : ℝ}
    (hℓ : 0 < ℓ) (hs : 0 < s) (hγ : γ ≠ 0) (hκb : 0 < κb) (hρb : 0 < ρb)
    (μ : ℂ) (uL : Fin N → ℂ) :
    gaugeTransferResidual N ℓ s γ v κb ρb 0 μ uL =
      (μ ^ 2 / (κb / ρb : ℂ)) • uL -
        ((gaugeCapMat N (γ * ρb) ℓ s).map Complex.ofRealHom) *ᵥ uL := by
  have hγρ : γ * ρb ≠ 0 := mul_ne_zero hγ (ne_of_gt hρb)
  have hℓ0 : ℓ ≠ 0 := ne_of_gt hℓ
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hgl : (γ * ρb) * ℓ ≠ 0 := mul_ne_zero hγρ hℓ0
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  have hρbc : (ρb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρb.ne'
  have hκbc : (κb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκb.ne'
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
  set e : ℂ := Complex.exp ((γ : ℂ) * (ρb : ℂ) * (ℓ : ℂ))
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have hepos : 1 - e ≠ 0 := by
    have hne : (1 - Real.exp (γ * ρb * ℓ) : ℝ) ≠ 0 := sub_ne_zero.mpr fun h ↦
      hgl (Real.exp_injective (h.symm.trans Real.exp_zero.symm))
    have hc := Complex.ofReal_ne_zero.mpr hne
    push_cast at hc
    exact hc
  have heneg : 1 - e⁻¹ ≠ 0 := by
    intro h0
    have he1 : e = 1 := (inv_eq_one.mp (sub_eq_zero.mp h0).symm)
    exact hepos (sub_eq_zero.mpr he1.symm)
  have hm1 : (-1 : ℂ) + e ≠ 0 := by
    intro h0
    exact hepos (by linear_combination -h0)
  have he1 : e - 1 ≠ 0 := by
    intro h0
    exact hepos (by linear_combination -h0)
  have hexp_neg_eq : Complex.exp (-((γ : ℂ) * (ρb : ℂ) * (ℓ : ℂ))) = e⁻¹ := Complex.exp_neg _
  have hcoth_e : (Real.coth (γ * ρb * ℓ / 2) : ℂ) = (1 + e⁻¹) / (1 - e⁻¹) := by
    have h := congrArg Complex.ofReal (coth_half_eq_add_div_sub hgl)
    push_cast at h
    simpa only [neg_mul, ← mul_assoc, hexp_neg_eq] using h
  have hvb_sq : ((Real.sqrt (κb / ρb) : ℝ) : ℂ) ^ 2 = (κb : ℂ) / (ρb : ℂ) := by
    have h := congrArg Complex.ofReal (Real.sq_sqrt (div_nonneg hκb.le hρb.le))
    push_cast at h
    exact h
  ext i
  simp only [gaugeTransferResidual, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    transferRightSlope, transferRightFlux, LinearMap.add_apply, LinearMap.proj_apply,
    Complex.ofReal_zero, zero_mul, zero_div, zero_pow (by decide : 2 ≠ 0), Complex.cos_zero,
    PaperLib.Complex.sinc_zero, mul_one, dampedHelmholtzFundTwo_zero_left hγρ,
    dampedHelmholtzFundTwoDeriv_zero_left hγρ, smul_eq_mul, Pi.sub_apply,
    Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
  obtain ⟨hR_eq, hL_eq⟩ := transferLeftSlopeStep_zero γ (Real.sqrt (κb / ρb)) v ℓ s ρb
    hs0 μ uL i.1 i.2
  have hif :
      (if hi : i.1 + 1 < N then
          (1 / (s : ℂ)) • LinearMap.proj ⟨i.1 + 1, hi⟩ -
            (1 / (s : ℂ)) •
              (transferLeftSlopeStep N γ (Real.sqrt (κb / ρb)) v ℓ s ρb 0 μ i.1).2
        else
          (Complex.I * 0) •
            (transferLeftSlopeStep N γ (Real.sqrt (κb / ρb)) v ℓ s ρb 0 μ i.1).2) uL =
      if hi : i.1 + 1 < N then
        (1 / (s : ℂ)) * uL ⟨i.1 + 1, hi⟩ -
          (1 / (s : ℂ)) *
            (transferLeftSlopeStep N γ (Real.sqrt (κb / ρb)) v ℓ s ρb 0 μ i.1).2 uL
      else 0 := by
    split_ifs <;> simp
  rw [hif, hR_eq, hL_eq, hvb_sq]
  have hCzero : ∀ j : Fin N, i ≠ j → i.1 ≠ j.1 + 1 → i.1 + 1 ≠ j.1 →
      gaugeCapMat N (γ * ρb) ℓ s i j = 0 := fun j hij h1 h2 ↦ by
    rw [gaugeCapMat_apply hN hγρ hℓ0]; simp [hij, h1, h2]
  by_cases hi0 : i.1 = 0
  · have hiN : i.1 + 1 < N := by omega
    let i1 : Fin N := ⟨i.1 + 1, hiN⟩
    have hne : i1 ≠ i := Fin.ne_of_val_ne (by dsimp [i1]; omega)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      Finset.sum_eq_single_of_mem i1 (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
    · have hCii : gaugeCapMat N (γ * ρb) ℓ s i i =
          (γ * ρb / s) * (1 / (1 - Real.exp (-(γ * ρb) * ℓ))) := by
        rw [gaugeCapMat_apply hN hγρ hℓ0]; simp [hi0]
      have hCii1 : gaugeCapMat N (γ * ρb) ℓ s i i1 =
          -(γ * ρb / s) * (1 / (1 - Real.exp (-(γ * ρb) * ℓ))) := by
        rw [gaugeCapMat_apply hN hγρ hℓ0]
        simp [hne.symm, show i.1 ≠ i1.1 + 1 by dsimp [i1]; omega, show i.1 + 1 = i1.1 by rfl]
      simp only [hiN, ↓reduceDIte]
      simp only [hi0, ↓reduceIte]
      dsimp [Complex.ofRealHom]
      rw [hCii, hCii1]
      push_cast
      have hu_eq : uL ⟨0, by omega⟩ = uL i := congrArg uL (Fin.ext hi0.symm)
      have hi1_eq : (⟨1, by omega⟩ : Fin N) = i1 := Fin.ext (by dsimp [i1]; omega)
      rw [hu_eq, hi1_eq]
      simp only [neg_mul, hexp_neg_eq, mul_zero, add_zero]
      field_simp [hγc, hρbc, hκbc, hsc, he0, hepos, heneg, hm1, he1]
      ring
    · intro j hjmem hjne
      have hj0 := hCzero j (Ne.symm (Finset.mem_erase.mp hjmem).1) (by omega)
        (fun h ↦ hjne (Fin.ext (by dsimp [i1]; omega)))
      simp [hj0]
  · by_cases hiN : i.1 + 1 = N
    · have hiN_not : ¬ i.1 + 1 < N := by omega
      let ip : Fin N := ⟨i.1 - 1, by omega⟩
      have hne : ip ≠ i := Fin.ne_of_val_ne (by dsimp [ip]; omega)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        Finset.sum_eq_single_of_mem ip (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
      · have hCii : gaugeCapMat N (γ * ρb) ℓ s i i =
            -(γ * ρb / s) * (1 / (1 - Real.exp (γ * ρb * ℓ))) := by
          rw [gaugeCapMat_apply hN hγρ hℓ0]; simp [hi0, hiN]
        have hCiip : gaugeCapMat N (γ * ρb) ℓ s i ip =
            (γ * ρb / s) * (1 / (1 - Real.exp (γ * ρb * ℓ))) := by
          rw [gaugeCapMat_apply hN hγρ hℓ0]
          simp [hne.symm, show i.1 = ip.1 + 1 by dsimp [ip]; omega]
        simp only [hiN_not, ↓reduceDIte]
        simp only [hi0, ↓reduceIte]
        dsimp [Complex.ofRealHom]
        rw [hCii, hCiip]
        push_cast
        have hu_eq : uL ⟨i.1, i.2⟩ = uL i := rfl
        have hip_eq : (⟨i.1 - 1, by omega⟩ : Fin N) = ip := rfl
        rw [hu_eq, hip_eq]
        simp only [neg_mul, hexp_neg_eq, zero_sub]
        have he_def : Complex.exp ((γ : ℂ) * (ρb : ℂ) * (ℓ : ℂ)) = e := rfl
        rw [he_def]
        field_simp [hγc, hρbc, hκbc, hsc, he0, hepos, heneg, hm1, he1]
        ring
      · intro j hjmem hjne
        have hj0 := hCzero j (Ne.symm (Finset.mem_erase.mp hjmem).1)
          (fun h ↦ hjne (Fin.ext (by dsimp [ip]; omega))) (by omega)
        simp [hj0]
    · have hiN_lt : i.1 + 1 < N := by omega
      let ip : Fin N := ⟨i.1 - 1, by omega⟩
      let isuc : Fin N := ⟨i.1 + 1, hiN_lt⟩
      have hne1 : ip ≠ i := Fin.ne_of_val_ne (by dsimp [ip]; omega)
      have hne2 : isuc ≠ i := Fin.ne_of_val_ne (by dsimp [isuc]; omega)
      have hne3 : isuc ≠ ip := Fin.ne_of_val_ne (by dsimp [ip, isuc]; omega)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨hne1, Finset.mem_univ _⟩),
        Finset.sum_eq_single_of_mem isuc (Finset.mem_erase.mpr
          ⟨hne3, Finset.mem_erase.mpr ⟨hne2, Finset.mem_univ _⟩⟩)]
      · have hCii : gaugeCapMat N (γ * ρb) ℓ s i i =
            (γ * ρb / s) * Real.coth (γ * ρb * ℓ / 2) := by
          rw [gaugeCapMat_apply hN hγρ hℓ0]; simp [hi0, hiN]
        have hCiip : gaugeCapMat N (γ * ρb) ℓ s i ip =
            (γ * ρb / s) * (1 / (1 - Real.exp (γ * ρb * ℓ))) := by
          rw [gaugeCapMat_apply hN hγρ hℓ0]
          simp [hne1.symm, show i.1 = ip.1 + 1 by dsimp [ip]; omega]
        have hCiis : gaugeCapMat N (γ * ρb) ℓ s i isuc =
            -(γ * ρb / s) * (1 / (1 - Real.exp (-(γ * ρb) * ℓ))) := by
          rw [gaugeCapMat_apply hN hγρ hℓ0]
          simp [hne2.symm, show i.1 ≠ isuc.1 + 1 by dsimp [isuc]; omega,
            show i.1 + 1 = isuc.1 by rfl]
        simp only [hiN_lt, ↓reduceDIte]
        simp only [hi0, ↓reduceIte]
        dsimp [Complex.ofRealHom]
        rw [hCii, hCiip, hCiis]
        push_cast
        rw [hcoth_e]
        have hu_eq : uL ⟨i.1, i.2⟩ = uL i := rfl
        have hip_eq : (⟨i.1 - 1, by omega⟩ : Fin N) = ip := rfl
        have hisuc_eq : (⟨i.1 + 1, hiN_lt⟩ : Fin N) = isuc := rfl
        rw [hu_eq, hip_eq, hisuc_eq]
        simp only [neg_mul, hexp_neg_eq]
        have he_def : Complex.exp ((γ : ℂ) * (ρb : ℂ) * (ℓ : ℂ)) = e := rfl
        rw [he_def]
        field_simp [hγc, hρbc, hκbc, hsc, he0, hepos, heneg, hm1, he1]
        ring
      · intro j hjmem hjne
        have hj0 := hCzero j (Ne.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hjmem).2).1)
          (fun h ↦ (Finset.mem_erase.mp hjmem).1 (Fin.ext (by dsimp [ip]; omega)))
          (fun h ↦ hjne (Fin.ext (by dsimp [isuc]; omega)))
        simp [hj0]

/-! ### 2a. Perturbation Algebra for `PertCoeff` and `PertLin` -/

private structure PertCoeff (τ₀ M : ℝ) (f : ℝ → ℂ → ℂ) where
  B : ℝ
  K : ℝ
  L : ℝ
  G : ℝ
  hB : 0 ≤ B
  hK : 0 ≤ K
  hL : 0 ≤ L
  hG : 0 ≤ G
  norm_le : ∀ {τ : ℝ} {μ : ℂ}, |τ| ≤ τ₀ → ‖μ‖ ≤ M → ‖f τ μ‖ ≤ B
  sub_zero_le : ∀ {τ : ℝ} {μ : ℂ}, |τ| ≤ τ₀ → ‖μ‖ ≤ M → ‖f τ μ - f 0 μ‖ ≤ K * |τ|
  lip : ∀ {τ : ℝ} {μ₁ μ₂ : ℂ}, |τ| ≤ τ₀ → ‖μ₁‖ ≤ M → ‖μ₂‖ ≤ M →
    ‖f τ μ₁ - f τ μ₂‖ ≤ L * ‖μ₁ - μ₂‖
  diff_lip : ∀ {τ : ℝ} {μ₁ μ₂ : ℂ}, |τ| ≤ τ₀ → ‖μ₁‖ ≤ M → ‖μ₂‖ ≤ M →
    ‖(f τ μ₁ - f 0 μ₁) - (f τ μ₂ - f 0 μ₂)‖ ≤ G * |τ| * ‖μ₁ - μ₂‖

private noncomputable def PertCoeff.const {τ₀ M : ℝ} (c : ℂ) : PertCoeff τ₀ M (fun _ _ ↦ c) where
  B := ‖c‖
  K := 0
  L := 0
  G := 0
  hB := norm_nonneg c
  hK := le_rfl
  hL := le_rfl
  hG := le_rfl
  norm_le _ _ := le_rfl
  sub_zero_le _ _ := by simp
  lip _ _ _ := by simp
  diff_lip _ _ _ := by simp

private noncomputable def PertCoeff.tauMul {τ₀ M : ℝ} (hτ₀ : 0 ≤ τ₀) (hM : 0 ≤ M) :
    PertCoeff τ₀ M (fun τ μ ↦ (τ : ℂ) * μ) where
  B := τ₀ * M
  K := M
  L := τ₀
  G := 1
  hB := mul_nonneg hτ₀ hM
  hK := hM
  hL := hτ₀
  hG := zero_le_one
  norm_le {τ μ} hτ hμ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hτ hμ (norm_nonneg _) hτ₀
  sub_zero_le {τ μ} _ hμ := by
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hμ (abs_nonneg τ)
  lip {τ μ₁ μ₂} hτ _ _ := by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hτ (norm_nonneg _)
  diff_lip {τ μ₁ μ₂} _ _ _ := by
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, one_mul, ← mul_sub, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, le_rfl]

private noncomputable def PertCoeff.tauSq {τ₀ M : ℝ} (hτ₀ : 0 ≤ τ₀) :
    PertCoeff τ₀ M (fun τ _ ↦ (τ : ℂ) ^ 2) where
  B := τ₀ ^ 2
  K := τ₀
  L := 0
  G := 0
  hB := sq_nonneg τ₀
  hK := hτ₀
  hL := le_rfl
  hG := le_rfl
  norm_le {τ _} hτ _ := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hτ 2
  sub_zero_le {τ _} hτ _ := by
    simp only [Complex.ofReal_zero]
    rw [zero_pow (by decide : 2 ≠ 0), sub_zero, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq]
    exact mul_le_mul_of_nonneg_right hτ (abs_nonneg τ)
  lip _ _ _ := by simp
  diff_lip _ _ _ := by simp

private noncomputable def PertCoeff.muSq {τ₀ M : ℝ} (hM : 0 ≤ M) :
    PertCoeff τ₀ M (fun _ μ ↦ μ ^ 2) where
  B := M ^ 2
  K := 0
  L := 2 * M
  G := 0
  hB := sq_nonneg M
  hK := le_rfl
  hL := mul_nonneg two_pos.le hM
  hG := le_rfl
  norm_le {_ μ} _ hμ := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hμ 2
  sub_zero_le _ _ := by simp
  lip {_ μ₁ μ₂} _ hμ₁ hμ₂ := by
    rw [show μ₁ ^ 2 - μ₂ ^ 2 = (μ₁ + μ₂) * (μ₁ - μ₂) by ring, norm_mul]
    have hadd : ‖μ₁ + μ₂‖ ≤ 2 * M := (norm_add_le _ _).trans (by linarith)
    exact mul_le_mul_of_nonneg_right hadd (norm_nonneg _)
  diff_lip _ _ _ := by simp

private lemma closedBall_tau_mul_mem {τ₀ M R α : ℝ} (hτ₀ : 0 ≤ τ₀) (hM : 0 ≤ M) (hα : 0 ≤ α)
    (hR : τ₀ * M * α ≤ R) {τ : ℝ} {μ : ℂ} (hτ : |τ| ≤ τ₀) (hμ : ‖μ‖ ≤ M) :
    (τ : ℂ) * μ * (α : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hα]
  exact (mul_le_mul (mul_le_mul hτ hμ (norm_nonneg _) hτ₀) le_rfl hα (mul_nonneg hτ₀ hM)).trans hR

private lemma closedBall_tauSq_mul_mem {τ₀ M R α : ℝ} (_hτ₀ : 0 ≤ τ₀) (_hM : 0 ≤ M) (hα : 0 ≤ α)
    (hR : τ₀ ^ 2 * M ^ 2 * α ≤ R) {τ : ℝ} {μ : ℂ} (hτ : |τ| ≤ τ₀) (hμ : ‖μ‖ ≤ M) :
    (τ : ℂ) ^ 2 * μ ^ 2 * (α : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_mul, norm_pow, norm_pow,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hα]
  have hτ2 : |τ| ^ 2 ≤ τ₀ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hτ 2
  have hμ2 : ‖μ‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hμ 2
  exact (mul_le_mul (mul_le_mul hτ2 hμ2 (sq_nonneg _) (sq_nonneg τ₀)) le_rfl hα
    (mul_nonneg (sq_nonneg τ₀) (sq_nonneg M))).trans hR

private noncomputable def PertCoeff.compBall {τ₀ M : ℝ} (hτ₀ : 0 ≤ τ₀) (hM : 0 ≤ M)
    {φ : ℂ → ℂ} {Bφ Kφ : ℝ} (hBφ : 0 ≤ Bφ) (hKφ : 0 ≤ Kφ)
    {R α : ℝ} (hα : 0 ≤ α) (hR : τ₀ * M * α ≤ R)
    (hφB : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖φ z‖ ≤ Bφ)
    (hφL : ∀ z₁ ∈ Metric.closedBall (0 : ℂ) R, ∀ z₂ ∈ Metric.closedBall (0 : ℂ) R,
      ‖φ z₁ - φ z₂‖ ≤ Kφ * ‖z₁ - z₂‖) :
    PertCoeff τ₀ M (fun τ μ ↦ φ ((τ : ℂ) * μ * (α : ℂ))) where
  B := Bφ
  K := Kφ * M * α
  L := Kφ * τ₀ * α
  G := Kφ * α
  hB := hBφ
  hK := mul_nonneg (mul_nonneg hKφ hM) hα
  hL := mul_nonneg (mul_nonneg hKφ hτ₀) hα
  hG := mul_nonneg hKφ hα
  norm_le hτ hμ := hφB _ (closedBall_tau_mul_mem hτ₀ hM hα hR hτ hμ)
  sub_zero_le {τ μ} hτ hμ := by
    have hz := closedBall_tau_mul_mem hτ₀ hM hα hR hτ hμ
    have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_self]
      exact (mul_nonneg (mul_nonneg hτ₀ hM) hα).trans hR
    simp only [Complex.ofReal_zero, zero_mul]
    refine (hφL _ hz 0 h0).trans ?_
    rw [sub_zero, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hα]
    calc Kφ * (|τ| * ‖μ‖ * α) = Kφ * ‖μ‖ * α * |τ| := by ring
      _ ≤ Kφ * M * α * |τ| := by gcongr
  lip {τ μ₁ μ₂} hτ hμ₁ hμ₂ := by
    have hz₁ := closedBall_tau_mul_mem hτ₀ hM hα hR hτ hμ₁
    have hz₂ := closedBall_tau_mul_mem hτ₀ hM hα hR hτ hμ₂
    refine (hφL _ hz₁ _ hz₂).trans ?_
    rw [show (τ : ℂ) * μ₁ * (α : ℂ) - (τ : ℂ) * μ₂ * (α : ℂ) =
        (τ : ℂ) * (α : ℂ) * (μ₁ - μ₂) by ring,
      norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hα]
    calc Kφ * (|τ| * α * ‖μ₁ - μ₂‖) = Kφ * |τ| * α * ‖μ₁ - μ₂‖ := by ring
      _ ≤ Kφ * τ₀ * α * ‖μ₁ - μ₂‖ := by gcongr
  diff_lip {τ μ₁ μ₂} hτ hμ₁ hμ₂ := by
    simp only [Complex.ofReal_zero, zero_mul, sub_sub_sub_cancel_right]
    have hz₁ := closedBall_tau_mul_mem hτ₀ hM hα hR hτ hμ₁
    have hz₂ := closedBall_tau_mul_mem hτ₀ hM hα hR hτ hμ₂
    refine (hφL _ hz₁ _ hz₂).trans (le_of_eq ?_)
    rw [show (τ : ℂ) * μ₁ * (α : ℂ) - (τ : ℂ) * μ₂ * (α : ℂ) =
        (τ : ℂ) * (α : ℂ) * (μ₁ - μ₂) by ring,
      norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hα]
    ring

private noncomputable def PertCoeff.compQuad {τ₀ M : ℝ} (hτ₀ : 0 ≤ τ₀) (hM : 0 ≤ M)
    {φ : ℂ → ℂ} {Bφ Kφ : ℝ} (hBφ : 0 ≤ Bφ) (hKφ : 0 ≤ Kφ)
    {R α : ℝ} (hα : 0 ≤ α) (hR : τ₀ ^ 2 * M ^ 2 * α ≤ R)
    (hφB : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖φ z‖ ≤ Bφ)
    (hφL : ∀ z₁ ∈ Metric.closedBall (0 : ℂ) R, ∀ z₂ ∈ Metric.closedBall (0 : ℂ) R,
      ‖φ z₁ - φ z₂‖ ≤ Kφ * ‖z₁ - z₂‖) :
    PertCoeff τ₀ M (fun τ μ ↦ φ ((τ : ℂ) ^ 2 * μ ^ 2 * (α : ℂ))) where
  B := Bφ
  K := Kφ * τ₀ * M ^ 2 * α
  L := 2 * Kφ * τ₀ ^ 2 * M * α
  G := 2 * Kφ * τ₀ * M * α
  hB := hBφ
  hK := mul_nonneg (mul_nonneg (mul_nonneg hKφ hτ₀) (sq_nonneg M)) hα
  hL := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hKφ) (sq_nonneg τ₀)) hM) hα
  hG := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hKφ) hτ₀) hM) hα
  norm_le hτ hμ := hφB _ (closedBall_tauSq_mul_mem hτ₀ hM hα hR hτ hμ)
  sub_zero_le {τ μ} hτ hμ := by
    have hz := closedBall_tauSq_mul_mem hτ₀ hM hα hR hτ hμ
    have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_self]
      exact (mul_nonneg (mul_nonneg (sq_nonneg τ₀) (sq_nonneg M)) hα).trans hR
    simp only [Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
    refine (hφL _ hz 0 h0).trans ?_
    rw [sub_zero, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hα, sq]
    have hμ2 : ‖μ‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hμ 2
    calc Kφ * (|τ| * |τ| * ‖μ‖ ^ 2 * α) = Kφ * |τ| * ‖μ‖ ^ 2 * α * |τ| := by ring
      _ ≤ Kφ * τ₀ * M ^ 2 * α * |τ| := by gcongr
  lip {τ μ₁ μ₂} hτ hμ₁ hμ₂ := by
    have hz₁ := closedBall_tauSq_mul_mem hτ₀ hM hα hR hτ hμ₁
    have hz₂ := closedBall_tauSq_mul_mem hτ₀ hM hα hR hτ hμ₂
    refine (hφL _ hz₁ _ hz₂).trans ?_
    rw [show (τ : ℂ) ^ 2 * μ₁ ^ 2 * (α : ℂ) - (τ : ℂ) ^ 2 * μ₂ ^ 2 * (α : ℂ) =
        (τ : ℂ) ^ 2 * (α : ℂ) * (μ₁ + μ₂) * (μ₁ - μ₂) by ring,
      norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hα]
    have hadd : ‖μ₁ + μ₂‖ ≤ 2 * M := (norm_add_le _ _).trans (by linarith)
    have hτ2 : |τ| ^ 2 ≤ τ₀ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hτ 2
    calc Kφ * (|τ| ^ 2 * α * ‖μ₁ + μ₂‖ * ‖μ₁ - μ₂‖)
        ≤ Kφ * (τ₀ ^ 2 * α * (2 * M) * ‖μ₁ - μ₂‖) := by gcongr
      _ = 2 * Kφ * τ₀ ^ 2 * M * α * ‖μ₁ - μ₂‖ := by ring
  diff_lip {τ μ₁ μ₂} hτ hμ₁ hμ₂ := by
    simp only [Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0), zero_mul,
      sub_sub_sub_cancel_right]
    have hz₁ := closedBall_tauSq_mul_mem hτ₀ hM hα hR hτ hμ₁
    have hz₂ := closedBall_tauSq_mul_mem hτ₀ hM hα hR hτ hμ₂
    refine (hφL _ hz₁ _ hz₂).trans ?_
    rw [show (τ : ℂ) ^ 2 * μ₁ ^ 2 * (α : ℂ) - (τ : ℂ) ^ 2 * μ₂ ^ 2 * (α : ℂ) =
        (τ : ℂ) ^ 2 * (α : ℂ) * (μ₁ + μ₂) * (μ₁ - μ₂) by ring,
      norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hα, sq]
    have hadd : ‖μ₁ + μ₂‖ ≤ 2 * M := (norm_add_le _ _).trans (by linarith)
    calc Kφ * (|τ| * |τ| * α * ‖μ₁ + μ₂‖ * ‖μ₁ - μ₂‖)
        ≤ Kφ * (τ₀ * |τ| * α * (2 * M) * ‖μ₁ - μ₂‖) := by gcongr
      _ = 2 * Kφ * τ₀ * M * α * |τ| * ‖μ₁ - μ₂‖ := by ring

private lemma norm_add4_mul_le {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℂ} {A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ : ℝ}
    (ha₁ : ‖a₁‖ ≤ A₁) (hb₁ : ‖b₁‖ ≤ B₁) (ha₂ : ‖a₂‖ ≤ A₂) (hb₂ : ‖b₂‖ ≤ B₂)
    (ha₃ : ‖a₃‖ ≤ A₃) (hb₃ : ‖b₃‖ ≤ B₃) (ha₄ : ‖a₄‖ ≤ A₄) (hb₄ : ‖b₄‖ ≤ B₄)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃) (hA₄ : 0 ≤ A₄) :
    ‖a₁ * b₁ + a₂ * b₂ + a₃ * b₃ + a₄ * b₄‖ ≤ A₁ * B₁ + A₂ * B₂ + A₃ * B₃ + A₄ * B₄ := by
  have m1 : ‖a₁ * b₁‖ ≤ A₁ * B₁ := (norm_mul_le _ _).trans (mul_le_mul ha₁ hb₁ (norm_nonneg _) hA₁)
  have m2 : ‖a₂ * b₂‖ ≤ A₂ * B₂ := (norm_mul_le _ _).trans (mul_le_mul ha₂ hb₂ (norm_nonneg _) hA₂)
  have m3 : ‖a₃ * b₃‖ ≤ A₃ * B₃ := (norm_mul_le _ _).trans (mul_le_mul ha₃ hb₃ (norm_nonneg _) hA₃)
  have m4 : ‖a₄ * b₄‖ ≤ A₄ * B₄ := (norm_mul_le _ _).trans (mul_le_mul ha₄ hb₄ (norm_nonneg _) hA₄)
  have t1 := norm_add_le (a₁ * b₁ + a₂ * b₂ + a₃ * b₃) (a₄ * b₄)
  have t2 := norm_add_le (a₁ * b₁ + a₂ * b₂) (a₃ * b₃)
  have t3 := norm_add_le (a₁ * b₁) (a₂ * b₂)
  linarith

private noncomputable def PertCoeff.mul {τ₀ M : ℝ} {f g : ℝ → ℂ → ℂ} (hτ₀ : 0 ≤ τ₀)
    (hf : PertCoeff τ₀ M f) (hg : PertCoeff τ₀ M g) :
    PertCoeff τ₀ M (fun τ μ ↦ f τ μ * g τ μ) where
  B := hf.B * hg.B
  K := hf.B * hg.K + hf.K * hg.B
  L := hf.B * hg.L + hf.L * hg.B
  G := hf.B * hg.G + hf.L * hg.K + hf.K * hg.L + hf.G * hg.B
  hB := mul_nonneg hf.hB hg.hB
  hK := add_nonneg (mul_nonneg hf.hB hg.hK) (mul_nonneg hf.hK hg.hB)
  hL := add_nonneg (mul_nonneg hf.hB hg.hL) (mul_nonneg hf.hL hg.hB)
  hG := add_nonneg (add_nonneg (add_nonneg (mul_nonneg hf.hB hg.hG) (mul_nonneg hf.hL hg.hK))
    (mul_nonneg hf.hK hg.hL)) (mul_nonneg hf.hG hg.hB)
  norm_le {τ μ} hτ hμ := (norm_mul_le _ _).trans (mul_le_mul (hf.norm_le hτ hμ)
    (hg.norm_le hτ hμ) (norm_nonneg _) hf.hB)
  sub_zero_le {τ μ} hτ hμ := by
    have h0 : |(0 : ℝ)| ≤ τ₀ := by simpa using hτ₀
    have hid : f τ μ * g τ μ - f 0 μ * g 0 μ =
        f τ μ * (g τ μ - g 0 μ) + (f τ μ - f 0 μ) * g 0 μ := by ring
    rw [hid]
    calc ‖f τ μ * (g τ μ - g 0 μ) + (f τ μ - f 0 μ) * g 0 μ‖
        ≤ ‖f τ μ‖ * ‖g τ μ - g 0 μ‖ + ‖f τ μ - f 0 μ‖ * ‖g 0 μ‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ hf.B * (hg.K * |τ|) + (hf.K * |τ|) * hg.B :=
          add_le_add (mul_le_mul (hf.norm_le hτ hμ) (hg.sub_zero_le hτ hμ) (norm_nonneg _) hf.hB)
            (mul_le_mul (hf.sub_zero_le hτ hμ) (hg.norm_le h0 hμ) (norm_nonneg _)
              (mul_nonneg hf.hK (abs_nonneg _)))
      _ = (hf.B * hg.K + hf.K * hg.B) * |τ| := by ring
  lip {τ μ₁ μ₂} hτ hμ₁ hμ₂ := by
    have hid : f τ μ₁ * g τ μ₁ - f τ μ₂ * g τ μ₂ =
        f τ μ₁ * (g τ μ₁ - g τ μ₂) + (f τ μ₁ - f τ μ₂) * g τ μ₂ := by ring
    rw [hid]
    calc ‖f τ μ₁ * (g τ μ₁ - g τ μ₂) + (f τ μ₁ - f τ μ₂) * g τ μ₂‖
        ≤ ‖f τ μ₁‖ * ‖g τ μ₁ - g τ μ₂‖ + ‖f τ μ₁ - f τ μ₂‖ * ‖g τ μ₂‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ hf.B * (hg.L * ‖μ₁ - μ₂‖) + (hf.L * ‖μ₁ - μ₂‖) * hg.B :=
          add_le_add (mul_le_mul (hf.norm_le hτ hμ₁) (hg.lip hτ hμ₁ hμ₂) (norm_nonneg _) hf.hB)
            (mul_le_mul (hf.lip hτ hμ₁ hμ₂) (hg.norm_le hτ hμ₂) (norm_nonneg _)
              (mul_nonneg hf.hL (norm_nonneg _)))
      _ = (hf.B * hg.L + hf.L * hg.B) * ‖μ₁ - μ₂‖ := by ring
  diff_lip {τ μ₁ μ₂} hτ hμ₁ hμ₂ := by
    have h0 : |(0 : ℝ)| ≤ τ₀ := by simpa using hτ₀
    have hid : (f τ μ₁ * g τ μ₁ - f 0 μ₁ * g 0 μ₁) - (f τ μ₂ * g τ μ₂ - f 0 μ₂ * g 0 μ₂) =
        f τ μ₁ * ((g τ μ₁ - g 0 μ₁) - (g τ μ₂ - g 0 μ₂)) +
        (f τ μ₁ - f τ μ₂) * (g τ μ₂ - g 0 μ₂) +
        (f τ μ₁ - f 0 μ₁) * (g 0 μ₁ - g 0 μ₂) +
        ((f τ μ₁ - f 0 μ₁) - (f τ μ₂ - f 0 μ₂)) * g 0 μ₂ := by ring
    rw [hid]
    refine (norm_add4_mul_le (hf.norm_le hτ hμ₁) (hg.diff_lip hτ hμ₁ hμ₂)
      (hf.lip hτ hμ₁ hμ₂) (hg.sub_zero_le hτ hμ₂) (hf.sub_zero_le hτ hμ₁) (hg.lip h0 hμ₁ hμ₂)
      (hf.diff_lip hτ hμ₁ hμ₂) (hg.norm_le h0 hμ₂) hf.hB (mul_nonneg hf.hL (norm_nonneg _))
      (mul_nonneg hf.hK (abs_nonneg _))
      (mul_nonneg (mul_nonneg hf.hG (abs_nonneg _)) (norm_nonneg _))).trans (le_of_eq (by ring))

private structure PertLin (N : ℕ) (τ₀ M : ℝ) (T : ℝ → ℂ → (Fin N → ℂ) →ₗ[ℂ] ℂ) where
  B : ℝ
  K : ℝ
  L : ℝ
  G : ℝ
  hB : 0 ≤ B
  hK : 0 ≤ K
  hL : 0 ≤ L
  hG : 0 ≤ G
  norm_le : ∀ {τ : ℝ} {μ : ℂ} (u : Fin N → ℂ),
    |τ| ≤ τ₀ → ‖μ‖ ≤ M → ‖T τ μ u‖ ≤ B * ‖u‖
  sub_zero_le : ∀ {τ : ℝ} {μ : ℂ} (u : Fin N → ℂ),
    |τ| ≤ τ₀ → ‖μ‖ ≤ M → ‖T τ μ u - T 0 μ u‖ ≤ K * |τ| * ‖u‖
  lip : ∀ {τ : ℝ} {μ₁ μ₂ : ℂ} (u : Fin N → ℂ),
    |τ| ≤ τ₀ → ‖μ₁‖ ≤ M → ‖μ₂‖ ≤ M → ‖T τ μ₁ u - T τ μ₂ u‖ ≤ L * ‖μ₁ - μ₂‖ * ‖u‖
  diff_lip : ∀ {τ : ℝ} {μ₁ μ₂ : ℂ} (u : Fin N → ℂ),
    |τ| ≤ τ₀ → ‖μ₁‖ ≤ M → ‖μ₂‖ ≤ M →
    ‖(T τ μ₁ u - T 0 μ₁ u) - (T τ μ₂ u - T 0 μ₂ u)‖ ≤ G * |τ| * ‖μ₁ - μ₂‖ * ‖u‖

private noncomputable def PertLin.zero (N : ℕ) (τ₀ M : ℝ) : PertLin N τ₀ M (fun _ _ ↦ 0) where
  B := 0
  K := 0
  L := 0
  G := 0
  hB := le_rfl
  hK := le_rfl
  hL := le_rfl
  hG := le_rfl
  norm_le _ _ _ := by simp
  sub_zero_le _ _ _ := by simp
  lip _ _ _ _ := by simp
  diff_lip _ _ _ _ := by simp

private noncomputable def PertLin.proj {N : ℕ} (τ₀ M : ℝ) (i : Fin N) :
    PertLin N τ₀ M (fun _ _ ↦ LinearMap.proj i) where
  B := 1
  K := 0
  L := 0
  G := 0
  hB := zero_le_one
  hK := le_rfl
  hL := le_rfl
  hG := le_rfl
  norm_le u _ _ := by simpa using norm_le_pi_norm u i
  sub_zero_le _ _ _ := by simp
  lip _ _ _ _ := by simp
  diff_lip _ _ _ _ := by simp

private noncomputable def PertLin.add {N : ℕ} {τ₀ M : ℝ} {S T : ℝ → ℂ → (Fin N → ℂ) →ₗ[ℂ] ℂ}
    (hs : PertLin N τ₀ M S) (ht : PertLin N τ₀ M T) :
    PertLin N τ₀ M (fun τ μ ↦ S τ μ + T τ μ) where
  B := hs.B + ht.B
  K := hs.K + ht.K
  L := hs.L + ht.L
  G := hs.G + ht.G
  hB := add_nonneg hs.hB ht.hB
  hK := add_nonneg hs.hK ht.hK
  hL := add_nonneg hs.hL ht.hL
  hG := add_nonneg hs.hG ht.hG
  norm_le {τ μ} u hτ hμ := by
    simp only [LinearMap.add_apply]
    calc ‖S τ μ u + T τ μ u‖ ≤ ‖S τ μ u‖ + ‖T τ μ u‖ := norm_add_le _ _
      _ ≤ hs.B * ‖u‖ + ht.B * ‖u‖ := add_le_add (hs.norm_le u hτ hμ) (ht.norm_le u hτ hμ)
      _ = (hs.B + ht.B) * ‖u‖ := by ring
  sub_zero_le {τ μ} u hτ hμ := by
    simp only [LinearMap.add_apply]
    calc ‖S τ μ u + T τ μ u - (S 0 μ u + T 0 μ u)‖
        = ‖(S τ μ u - S 0 μ u) + (T τ μ u - T 0 μ u)‖ := by ring_nf
      _ ≤ ‖S τ μ u - S 0 μ u‖ + ‖T τ μ u - T 0 μ u‖ := norm_add_le _ _
      _ ≤ hs.K * |τ| * ‖u‖ + ht.K * |τ| * ‖u‖ :=
          add_le_add (hs.sub_zero_le u hτ hμ) (ht.sub_zero_le u hτ hμ)
      _ = (hs.K + ht.K) * |τ| * ‖u‖ := by ring
  lip {τ μ₁ μ₂} u hτ hμ₁ hμ₂ := by
    simp only [LinearMap.add_apply]
    calc ‖S τ μ₁ u + T τ μ₁ u - (S τ μ₂ u + T τ μ₂ u)‖
        = ‖(S τ μ₁ u - S τ μ₂ u) + (T τ μ₁ u - T τ μ₂ u)‖ := by ring_nf
      _ ≤ ‖S τ μ₁ u - S τ μ₂ u‖ + ‖T τ μ₁ u - T τ μ₂ u‖ := norm_add_le _ _
      _ ≤ hs.L * ‖μ₁ - μ₂‖ * ‖u‖ + ht.L * ‖μ₁ - μ₂‖ * ‖u‖ :=
          add_le_add (hs.lip u hτ hμ₁ hμ₂) (ht.lip u hτ hμ₁ hμ₂)
      _ = (hs.L + ht.L) * ‖μ₁ - μ₂‖ * ‖u‖ := by ring
  diff_lip {τ μ₁ μ₂} u hτ hμ₁ hμ₂ := by
    simp only [LinearMap.add_apply]
    calc ‖(S τ μ₁ u + T τ μ₁ u - (S 0 μ₁ u + T 0 μ₁ u)) -
          (S τ μ₂ u + T τ μ₂ u - (S 0 μ₂ u + T 0 μ₂ u))‖
        = ‖((S τ μ₁ u - S 0 μ₁ u) - (S τ μ₂ u - S 0 μ₂ u)) +
            ((T τ μ₁ u - T 0 μ₁ u) - (T τ μ₂ u - T 0 μ₂ u))‖ := by ring_nf
      _ ≤ ‖(S τ μ₁ u - S 0 μ₁ u) - (S τ μ₂ u - S 0 μ₂ u)‖ +
            ‖(T τ μ₁ u - T 0 μ₁ u) - (T τ μ₂ u - T 0 μ₂ u)‖ := norm_add_le _ _
      _ ≤ hs.G * |τ| * ‖μ₁ - μ₂‖ * ‖u‖ + ht.G * |τ| * ‖μ₁ - μ₂‖ * ‖u‖ :=
          add_le_add (hs.diff_lip u hτ hμ₁ hμ₂) (ht.diff_lip u hτ hμ₁ hμ₂)
      _ = (hs.G + ht.G) * |τ| * ‖μ₁ - μ₂‖ * ‖u‖ := by ring

private noncomputable def PertLin.sub {N : ℕ} {τ₀ M : ℝ} {S T : ℝ → ℂ → (Fin N → ℂ) →ₗ[ℂ] ℂ}
    (hs : PertLin N τ₀ M S) (ht : PertLin N τ₀ M T) :
    PertLin N τ₀ M (fun τ μ ↦ S τ μ - T τ μ) where
  B := hs.B + ht.B
  K := hs.K + ht.K
  L := hs.L + ht.L
  G := hs.G + ht.G
  hB := add_nonneg hs.hB ht.hB
  hK := add_nonneg hs.hK ht.hK
  hL := add_nonneg hs.hL ht.hL
  hG := add_nonneg hs.hG ht.hG
  norm_le {τ μ} u hτ hμ := by
    simp only [LinearMap.sub_apply]
    calc ‖S τ μ u - T τ μ u‖ ≤ ‖S τ μ u‖ + ‖T τ μ u‖ := norm_sub_le _ _
      _ ≤ hs.B * ‖u‖ + ht.B * ‖u‖ := add_le_add (hs.norm_le u hτ hμ) (ht.norm_le u hτ hμ)
      _ = (hs.B + ht.B) * ‖u‖ := by ring
  sub_zero_le {τ μ} u hτ hμ := by
    simp only [LinearMap.sub_apply]
    calc ‖S τ μ u - T τ μ u - (S 0 μ u - T 0 μ u)‖
        = ‖(S τ μ u - S 0 μ u) - (T τ μ u - T 0 μ u)‖ := by ring_nf
      _ ≤ ‖S τ μ u - S 0 μ u‖ + ‖T τ μ u - T 0 μ u‖ := norm_sub_le _ _
      _ ≤ hs.K * |τ| * ‖u‖ + ht.K * |τ| * ‖u‖ :=
          add_le_add (hs.sub_zero_le u hτ hμ) (ht.sub_zero_le u hτ hμ)
      _ = (hs.K + ht.K) * |τ| * ‖u‖ := by ring
  lip {τ μ₁ μ₂} u hτ hμ₁ hμ₂ := by
    simp only [LinearMap.sub_apply]
    calc ‖S τ μ₁ u - T τ μ₁ u - (S τ μ₂ u - T τ μ₂ u)‖
        = ‖(S τ μ₁ u - S τ μ₂ u) - (T τ μ₁ u - T τ μ₂ u)‖ := by ring_nf
      _ ≤ ‖S τ μ₁ u - S τ μ₂ u‖ + ‖T τ μ₁ u - T τ μ₂ u‖ := norm_sub_le _ _
      _ ≤ hs.L * ‖μ₁ - μ₂‖ * ‖u‖ + ht.L * ‖μ₁ - μ₂‖ * ‖u‖ :=
          add_le_add (hs.lip u hτ hμ₁ hμ₂) (ht.lip u hτ hμ₁ hμ₂)
      _ = (hs.L + ht.L) * ‖μ₁ - μ₂‖ * ‖u‖ := by ring
  diff_lip {τ μ₁ μ₂} u hτ hμ₁ hμ₂ := by
    simp only [LinearMap.sub_apply]
    calc ‖(S τ μ₁ u - T τ μ₁ u - (S 0 μ₁ u - T 0 μ₁ u)) -
          (S τ μ₂ u - T τ μ₂ u - (S 0 μ₂ u - T 0 μ₂ u))‖
        = ‖((S τ μ₁ u - S 0 μ₁ u) - (S τ μ₂ u - S 0 μ₂ u)) -
            ((T τ μ₁ u - T 0 μ₁ u) - (T τ μ₂ u - T 0 μ₂ u))‖ := by ring_nf
      _ ≤ ‖(S τ μ₁ u - S 0 μ₁ u) - (S τ μ₂ u - S 0 μ₂ u)‖ +
            ‖(T τ μ₁ u - T 0 μ₁ u) - (T τ μ₂ u - T 0 μ₂ u)‖ := norm_sub_le _ _
      _ ≤ hs.G * |τ| * ‖μ₁ - μ₂‖ * ‖u‖ + ht.G * |τ| * ‖μ₁ - μ₂‖ * ‖u‖ :=
          add_le_add (hs.diff_lip u hτ hμ₁ hμ₂) (ht.diff_lip u hτ hμ₁ hμ₂)
      _ = (hs.G + ht.G) * |τ| * ‖μ₁ - μ₂‖ * ‖u‖ := by ring

private noncomputable def PertLin.smul {N : ℕ} {τ₀ M : ℝ} {f : ℝ → ℂ → ℂ}
    {T : ℝ → ℂ → (Fin N → ℂ) →ₗ[ℂ] ℂ} (hτ₀ : 0 ≤ τ₀)
    (hf : PertCoeff τ₀ M f) (ht : PertLin N τ₀ M T) :
    PertLin N τ₀ M (fun τ μ ↦ f τ μ • T τ μ) where
  B := hf.B * ht.B
  K := hf.B * ht.K + hf.K * ht.B
  L := hf.B * ht.L + hf.L * ht.B
  G := hf.B * ht.G + hf.L * ht.K + hf.K * ht.L + hf.G * ht.B
  hB := mul_nonneg hf.hB ht.hB
  hK := add_nonneg (mul_nonneg hf.hB ht.hK) (mul_nonneg hf.hK ht.hB)
  hL := add_nonneg (mul_nonneg hf.hB ht.hL) (mul_nonneg hf.hL ht.hB)
  hG := add_nonneg (add_nonneg (add_nonneg (mul_nonneg hf.hB ht.hG) (mul_nonneg hf.hL ht.hK))
    (mul_nonneg hf.hK ht.hL)) (mul_nonneg hf.hG ht.hB)
  norm_le {τ μ} u hτ hμ := by
    simp only [LinearMap.smul_apply, smul_eq_mul]
    calc ‖f τ μ * T τ μ u‖ ≤ ‖f τ μ‖ * ‖T τ μ u‖ := norm_mul_le _ _
      _ ≤ hf.B * (ht.B * ‖u‖) := mul_le_mul (hf.norm_le hτ hμ) (ht.norm_le u hτ hμ)
          (norm_nonneg _) hf.hB
      _ = (hf.B * ht.B) * ‖u‖ := by ring
  sub_zero_le {τ μ} u hτ hμ := by
    have h0 : |(0 : ℝ)| ≤ τ₀ := by simpa using hτ₀
    simp only [LinearMap.smul_apply, smul_eq_mul]
    have hid : f τ μ * T τ μ u - f 0 μ * T 0 μ u =
        f τ μ * (T τ μ u - T 0 μ u) + (f τ μ - f 0 μ) * T 0 μ u := by ring
    rw [hid]
    calc ‖f τ μ * (T τ μ u - T 0 μ u) + (f τ μ - f 0 μ) * T 0 μ u‖
        ≤ ‖f τ μ‖ * ‖T τ μ u - T 0 μ u‖ + ‖f τ μ - f 0 μ‖ * ‖T 0 μ u‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ hf.B * (ht.K * |τ| * ‖u‖) + (hf.K * |τ|) * (ht.B * ‖u‖) :=
          add_le_add (mul_le_mul (hf.norm_le hτ hμ) (ht.sub_zero_le u hτ hμ) (norm_nonneg _) hf.hB)
            (mul_le_mul (hf.sub_zero_le hτ hμ) (ht.norm_le u h0 hμ) (norm_nonneg _)
              (mul_nonneg hf.hK (abs_nonneg _)))
      _ = (hf.B * ht.K + hf.K * ht.B) * |τ| * ‖u‖ := by ring
  lip {τ μ₁ μ₂} u hτ hμ₁ hμ₂ := by
    simp only [LinearMap.smul_apply, smul_eq_mul]
    have hid : f τ μ₁ * T τ μ₁ u - f τ μ₂ * T τ μ₂ u =
        f τ μ₁ * (T τ μ₁ u - T τ μ₂ u) + (f τ μ₁ - f τ μ₂) * T τ μ₂ u := by ring
    rw [hid]
    calc ‖f τ μ₁ * (T τ μ₁ u - T τ μ₂ u) + (f τ μ₁ - f τ μ₂) * T τ μ₂ u‖
        ≤ ‖f τ μ₁‖ * ‖T τ μ₁ u - T τ μ₂ u‖ + ‖f τ μ₁ - f τ μ₂‖ * ‖T τ μ₂ u‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ hf.B * (ht.L * ‖μ₁ - μ₂‖ * ‖u‖) + (hf.L * ‖μ₁ - μ₂‖) * (ht.B * ‖u‖) :=
          add_le_add (mul_le_mul (hf.norm_le hτ hμ₁) (ht.lip u hτ hμ₁ hμ₂) (norm_nonneg _) hf.hB)
            (mul_le_mul (hf.lip hτ hμ₁ hμ₂) (ht.norm_le u hτ hμ₂) (norm_nonneg _)
              (mul_nonneg hf.hL (norm_nonneg _)))
      _ = (hf.B * ht.L + hf.L * ht.B) * ‖μ₁ - μ₂‖ * ‖u‖ := by ring
  diff_lip {τ μ₁ μ₂} u hτ hμ₁ hμ₂ := by
    have h0 : |(0 : ℝ)| ≤ τ₀ := by simpa using hτ₀
    simp only [LinearMap.smul_apply, smul_eq_mul]
    have hid : (f τ μ₁ * T τ μ₁ u - f 0 μ₁ * T 0 μ₁ u) -
          (f τ μ₂ * T τ μ₂ u - f 0 μ₂ * T 0 μ₂ u) =
        f τ μ₁ * ((T τ μ₁ u - T 0 μ₁ u) - (T τ μ₂ u - T 0 μ₂ u)) +
        (f τ μ₁ - f τ μ₂) * (T τ μ₂ u - T 0 μ₂ u) +
        (f τ μ₁ - f 0 μ₁) * (T 0 μ₁ u - T 0 μ₂ u) +
        ((f τ μ₁ - f 0 μ₁) - (f τ μ₂ - f 0 μ₂)) * T 0 μ₂ u := by ring
    rw [hid]
    refine (norm_add4_mul_le (hf.norm_le hτ hμ₁) (ht.diff_lip u hτ hμ₁ hμ₂)
      (hf.lip hτ hμ₁ hμ₂) (ht.sub_zero_le u hτ hμ₂) (hf.sub_zero_le hτ hμ₁)
      (ht.lip u h0 hμ₁ hμ₂) (hf.diff_lip hτ hμ₁ hμ₂) (ht.norm_le u h0 hμ₂) hf.hB
      (mul_nonneg hf.hL (norm_nonneg _)) (mul_nonneg hf.hK (abs_nonneg _))
      (mul_nonneg (mul_nonneg hf.hG (abs_nonneg _)) (norm_nonneg _))).trans
      (le_of_eq (by ring))

/-- Uniform `O(|τ|)` bounds and `μ`-Lipschitz estimates for `ODE.gaugeTransferLeftSlope`,
`ODE.gaugeTransferRightVal`, and the contrast perturbation `E(τ, μ) - E(0, μ)` of
`ODE.gaugeTransferResidual` over bounded scaled frequencies `‖μ‖ ≤ M` and small `|τ| ≤ τ₁`. -/
theorem gaugeTransferResidual_error_bounds (N : ℕ) {ℓ s γ v κb ρb M : ℝ}
    (hℓ : 0 < ℓ) (hs : 0 < s) (hγ : γ ≠ 0) (hv : 0 < v) (hκb : 0 < κb) (hρb : 0 < ρb)
    (hM : 0 ≤ M) :
    ∃ (τ₁ : ℝ) (Bd Ku K : ℝ), 0 < τ₁ ∧ 0 ≤ Bd ∧ 0 ≤ Ku ∧ 0 ≤ K ∧
      τ₁ * M * s / v ≤ 1 / 2 ∧
      τ₁ ^ 2 * M ^ 2 / (κb / ρb) ≤ (γ * ρb) ^ 2 / 8 ∧
      (∀ i : Fin N, ∀ {τ : ℝ} {μ : ℂ} (uL : Fin N → ℂ), |τ| ≤ τ₁ → ‖μ‖ ≤ M →
        ‖gaugeTransferLeftSlope N ℓ s γ v κb ρb τ μ i uL‖ ≤ Bd * ‖uL‖ ∧
        ‖gaugeTransferRightVal N ℓ s γ v κb ρb τ μ i uL - uL i‖ ≤ Ku * |τ| * ‖uL‖) ∧
      (∀ {τ : ℝ} {μ₁ μ₂ : ℂ} (uL : Fin N → ℂ), |τ| ≤ τ₁ → ‖μ₁‖ ≤ M → ‖μ₂‖ ≤ M →
        ‖gaugeTransferResidual N ℓ s γ v κb ρb τ μ₁ uL -
            gaugeTransferResidual N ℓ s γ v κb ρb 0 μ₁ uL‖ ≤
          K * |τ| * ‖uL‖ ∧
        ‖(gaugeTransferResidual N ℓ s γ v κb ρb τ μ₁ uL -
              gaugeTransferResidual N ℓ s γ v κb ρb 0 μ₁ uL) -
            (gaugeTransferResidual N ℓ s γ v κb ρb τ μ₂ uL -
              gaugeTransferResidual N ℓ s γ v κb ρb 0 μ₂ uL)‖ ≤
          K * |τ| * ‖μ₁ - μ₂‖ * ‖uL‖) := by
  let γb : ℝ := γ * ρb
  let vb : ℝ := Real.sqrt (κb / ρb)
  have hγb : γb ≠ 0 := mul_ne_zero hγ (ne_of_gt hρb)
  have hvb_pos : 0 < vb := Real.sqrt_pos.mpr (div_pos hκb hρb)
  have hvb_sq : vb ^ 2 = κb / ρb := Real.sq_sqrt (div_nonneg hκb.le hρb.le)
  let τ₁ : ℝ := min (v / (2 * (M + 1) * s)) ((|γb| * vb) / (4 * (M + 1)))
  have hτ₁_pos : 0 < τ₁ := by positivity
  have hτ₁_nn : 0 ≤ τ₁ := hτ₁_pos.le
  have hks_le : τ₁ * M * s / v ≤ 1 / 2 := by
    have h1 : τ₁ ≤ v / (2 * (M + 1) * s) := min_le_left _ _
    calc τ₁ * M * s / v ≤ (v / (2 * (M + 1) * s)) * (M + 1) * s / v := by
          gcongr; linarith
      _ = 1 / 2 := by field_simp [ne_of_gt hv, ne_of_gt hs, show M + 1 ≠ 0 by linarith]
  have hw_le : τ₁ ^ 2 * M ^ 2 / vb ^ 2 ≤ γb ^ 2 / 8 := by
    have h1 : τ₁ ≤ (|γb| * vb) / (4 * (M + 1)) := min_le_right _ _
    have h2 : τ₁ * M ≤ (|γb| * vb) / 4 := by
      calc τ₁ * M ≤ ((|γb| * vb) / (4 * (M + 1))) * (M + 1) := by
            gcongr; linarith
        _ = (|γb| * vb) / 4 := by field_simp [show M + 1 ≠ 0 by linarith]
    calc τ₁ ^ 2 * M ^ 2 / vb ^ 2 = (τ₁ * M) ^ 2 / vb ^ 2 := by ring
      _ ≤ ((|γb| * vb) / 4) ^ 2 / vb ^ 2 := by gcongr
      _ = γb ^ 2 / 16 := by
          rw [div_pow, mul_pow, sq_abs]
          field_simp [ne_of_gt hvb_pos]; ring
      _ ≤ γb ^ 2 / 8 := by linarith [sq_nonneg γb]
  have hw_le_param : τ₁ ^ 2 * M ^ 2 / (κb / ρb) ≤ (γ * ρb) ^ 2 / 8 := by
    simpa [hvb_sq, γb] using hw_le
  by_cases hN : 0 < N
  · obtain ⟨Bφ, hBφ_nn, hφ_bd⟩ := norm_dampedHelmholtzFund_le hγb hℓ.le
    obtain ⟨Kφ, hφ2_lip, hφ2'_lip, hφ1_lip⟩ := exists_lipschitz_dampedHelmholtzFund hγb ℓ
    obtain ⟨Kg, hcos_lip, _, hinv_lip⟩ := exists_gap_sinc_cos_lipschitz
    have pc_k : PertCoeff τ₁ M (fun τ μ ↦ (τ : ℂ) * μ / (v : ℂ)) := by
      have := (PertCoeff.tauMul hτ₁_nn hM).mul hτ₁_nn (PertCoeff.const (1 / (v : ℂ)))
      simpa only [div_eq_mul_inv, one_mul] using this
    have pc_tau2 : PertCoeff τ₁ M (fun τ _ ↦ (τ : ℂ) ^ 2) := PertCoeff.tauSq hτ₁_nn
    have pc_mu2 : PertCoeff τ₁ M (fun _ μ ↦ μ ^ 2) := PertCoeff.muSq hM
    have hks_le' : τ₁ * M * (s / v) ≤ 1 / 2 := by
      simpa only [mul_div_assoc] using hks_le
    have pc_cos : PertCoeff τ₁ M (fun τ μ ↦ Complex.cos ((τ : ℂ) * μ / (v : ℂ) * (s : ℂ))) := by
      have hraw := PertCoeff.compBall hτ₁_nn hM (Real.cosh_pos (1 / 2)).le Kg.coe_nonneg
        (div_nonneg hs.le hv.le) hks_le'
        (fun z hz ↦ by
          rw [Metric.mem_closedBall, dist_zero_right] at hz
          exact cos_ball_bound hz)
        (fun z₁ hz₁ z₂ hz₂ ↦ by
          simpa [dist_eq_norm] using lipschitzOnWith_iff_dist_le_mul.mp hcos_lip z₁ hz₁ z₂ hz₂)
      convert hraw using 3 with τ μ
      push_cast; ring_nf
    have pc_sincInv : PertCoeff τ₁ M
        (fun τ μ ↦ (PaperLib.Complex.sinc ((τ : ℂ) * μ / (v : ℂ) * (s : ℂ)))⁻¹) := by
      have hraw := PertCoeff.compBall hτ₁_nn hM (by norm_num : (0 : ℝ) ≤ 2) Kg.coe_nonneg
        (div_nonneg hs.le hv.le) hks_le'
        (fun z hz ↦ by
          rw [Metric.mem_closedBall, dist_zero_right] at hz
          have hb := sinc_ball_bounds hz
          rw [norm_inv]
          have h1 : 1 / 2 ≤ ‖PaperLib.Complex.sinc z‖ := hb.1
          calc ‖PaperLib.Complex.sinc z‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
                inv_anti₀ (by norm_num) h1
            _ = 2 := by norm_num)
        (fun z₁ hz₁ z₂ hz₂ ↦ by
          simpa [dist_eq_norm] using lipschitzOnWith_iff_dist_le_mul.mp hinv_lip z₁ hz₁ z₂ hz₂)
      convert hraw using 3 with τ μ
      push_cast; ring_nf
    have pc_cInv : PertCoeff τ₁ M
        (fun τ μ ↦ 1 / ((s : ℂ) * PaperLib.Complex.sinc ((τ : ℂ) * μ / (v : ℂ) * (s : ℂ)))) := by
      have hraw := (PertCoeff.const (1 / (s : ℂ))).mul hτ₁_nn pc_sincInv
      convert hraw using 3 with τ μ
      ring
    have pc_cGap : PertCoeff τ₁ M
        (fun τ μ ↦ Complex.cos ((τ : ℂ) * μ / (v : ℂ) * (s : ℂ)) /
          ((s : ℂ) * PaperLib.Complex.sinc ((τ : ℂ) * μ / (v : ℂ) * (s : ℂ)))) := by
      have hraw := pc_cos.mul hτ₁_nn pc_cInv
      convert hraw using 3 with τ μ
      ring
    have hvb2_inv : 0 ≤ (vb ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg vb)
    have hvb2_c : ∀ τ : ℝ, ∀ μ : ℂ,
        (τ : ℂ) ^ 2 * μ ^ 2 / (vb : ℂ) ^ 2 = (τ : ℂ) ^ 2 * μ ^ 2 * (((vb ^ 2)⁻¹ : ℝ) : ℂ) := by
      intro τ μ; push_cast; ring
    have hw_le' : τ₁ ^ 2 * M ^ 2 * (vb ^ 2)⁻¹ ≤ γb ^ 2 / 8 := by
      simpa only [div_eq_mul_inv] using hw_le
    have pc_phi1 : PertCoeff τ₁ M
        (fun τ μ ↦ dampedHelmholtzFundOne γb ((τ : ℂ) ^ 2 * μ ^ 2 / (vb : ℂ) ^ 2) ℓ) := by
      have hraw := PertCoeff.compQuad hτ₁_nn hM hBφ_nn Kφ.coe_nonneg hvb2_inv hw_le'
        (fun z hz ↦ by
          rw [Metric.mem_closedBall, dist_zero_right] at hz
          exact (hφ_bd hz (by rw [abs_of_pos hℓ])).2.2)
        (fun z₁ hz₁ z₂ hz₂ ↦ by
          simpa [dist_eq_norm] using lipschitzOnWith_iff_dist_le_mul.mp hφ1_lip z₁ hz₁ z₂ hz₂)
      convert hraw using 3 with τ μ
      rw [hvb2_c]
    have pc_phi2 : PertCoeff τ₁ M
        (fun τ μ ↦ dampedHelmholtzFundTwo γb ((τ : ℂ) ^ 2 * μ ^ 2 / (vb : ℂ) ^ 2) ℓ) := by
      have hraw := PertCoeff.compQuad hτ₁_nn hM hBφ_nn Kφ.coe_nonneg hvb2_inv hw_le'
        (fun z hz ↦ by
          rw [Metric.mem_closedBall, dist_zero_right] at hz
          exact (hφ_bd hz (by rw [abs_of_pos hℓ])).1)
        (fun z₁ hz₁ z₂ hz₂ ↦ by
          simpa [dist_eq_norm] using lipschitzOnWith_iff_dist_le_mul.mp hφ2_lip z₁ hz₁ z₂ hz₂)
      convert hraw using 3 with τ μ
      rw [hvb2_c]
    have pc_phi2' : PertCoeff τ₁ M
        (fun τ μ ↦ dampedHelmholtzFundTwoDeriv γb ((τ : ℂ) ^ 2 * μ ^ 2 / (vb : ℂ) ^ 2) ℓ) := by
      have hraw := PertCoeff.compQuad hτ₁_nn hM hBφ_nn Kφ.coe_nonneg hvb2_inv hw_le'
        (fun z hz ↦ by
          rw [Metric.mem_closedBall, dist_zero_right] at hz
          exact (hφ_bd hz (by rw [abs_of_pos hℓ])).2.1)
        (fun z₁ hz₁ z₂ hz₂ ↦ by
          simpa [dist_eq_norm] using lipschitzOnWith_iff_dist_le_mul.mp hφ2'_lip z₁ hz₁ z₂ hz₂)
      convert hraw using 3 with τ μ
      rw [hvb2_c]
    have plStep : ∀ m : ℕ,
        PertLin N τ₁ M (fun τ μ ↦ (transferLeftSlopeStep N γ vb v ℓ s ρb τ μ m).1) ×
          PertLin N τ₁ M (fun τ μ ↦ (transferLeftSlopeStep N γ vb v ℓ s ρb τ μ m).2) := by
      intro m
      induction m with
      | zero =>
        have pL : PertLin N τ₁ M
            (fun τ μ ↦ (transferLeftSlopeStep N γ vb v ℓ s ρb τ μ 0).1) := by
          have hraw := PertLin.smul hτ₁_nn ((PertCoeff.const (-Complex.I)).mul hτ₁_nn pc_k)
            (PertLin.proj τ₁ M ⟨0, hN⟩)
          convert hraw using 3 with τ μ
          simp [transferLeftSlopeStep, hN, mul_smul]
        have pR : PertLin N τ₁ M
            (fun τ μ ↦ (transferLeftSlopeStep N γ vb v ℓ s ρb τ μ 0).2) := by
          have hraw := (PertLin.smul hτ₁_nn pc_phi1 (PertLin.proj τ₁ M ⟨0, hN⟩)).add
            (PertLin.smul hτ₁_nn (pc_tau2.mul hτ₁_nn pc_phi2) pL)
          convert hraw using 3 with τ μ
          simp [transferLeftSlopeStep, hN, γb]
        exact (pL, pR)
      | succ n ih =>
        by_cases hn : n + 1 < N
        · have pL : PertLin N τ₁ M
              (fun τ μ ↦ (transferLeftSlopeStep N γ vb v ℓ s ρb τ μ (n + 1)).1) := by
            have hraw := (PertLin.smul hτ₁_nn pc_cGap (PertLin.proj τ₁ M ⟨n + 1, hn⟩)).sub
              (PertLin.smul hτ₁_nn pc_cInv ih.2)
            convert hraw using 3 with τ μ
            simp [transferLeftSlopeStep, hn]
          have pR : PertLin N τ₁ M
              (fun τ μ ↦ (transferLeftSlopeStep N γ vb v ℓ s ρb τ μ (n + 1)).2) := by
            have hraw := (PertLin.smul hτ₁_nn pc_phi1 (PertLin.proj τ₁ M ⟨n + 1, hn⟩)).add
              (PertLin.smul hτ₁_nn (pc_tau2.mul hτ₁_nn pc_phi2) pL)
            convert hraw using 3 with τ μ
            simp [transferLeftSlopeStep, hn, γb]
          exact (pL, pR)
        · exact ⟨by convert PertLin.zero N τ₁ M using 3; simp [transferLeftSlopeStep, hn],
            by convert PertLin.zero N τ₁ M using 3; simp [transferLeftSlopeStep, hn]⟩
    let scale : ℂ := (γb : ℂ) / (1 - Complex.exp (-(γb : ℂ) * (ℓ : ℂ)))
    have plRes : ∀ i : Fin N,
        PertLin N τ₁ M (fun τ μ ↦
          scale • (transferRightSlope N γ vb v ℓ s ρb τ μ i -
            transferRightFlux N γ vb v ℓ s ρb τ μ i)) := fun i ↦ by
      have pFlux : PertLin N τ₁ M (fun τ μ ↦ transferRightFlux N γ vb v ℓ s ρb τ μ i) := by
        have pc1 :=
          ((PertCoeff.const (-(1 / (vb : ℂ) ^ 2))).mul hτ₁_nn pc_mu2).mul hτ₁_nn pc_phi2
        have hraw := (PertLin.smul hτ₁_nn pc1 (PertLin.proj τ₁ M i)).add
          (PertLin.smul hτ₁_nn pc_phi2' (plStep i.1).1)
        convert hraw using 3 with τ μ
        simp only [transferRightFlux, γb]
        congr 1; ring_nf
      have pSlope : PertLin N τ₁ M (fun τ μ ↦ transferRightSlope N γ vb v ℓ s ρb τ μ i) := by
        by_cases hi : i.1 + 1 < N
        · have hraw := (PertLin.smul hτ₁_nn pc_cInv (PertLin.proj τ₁ M ⟨i.1 + 1, hi⟩)).sub
            (PertLin.smul hτ₁_nn pc_cGap (plStep i.1).2)
          convert hraw using 3 with τ μ
          simp [transferRightSlope, hi]
        · have hraw := PertLin.smul hτ₁_nn ((PertCoeff.const Complex.I).mul hτ₁_nn pc_k)
            (plStep i.1).2
          convert hraw using 3 with τ μ
          simp [transferRightSlope, hi, mul_smul]
      exact PertLin.smul hτ₁_nn (PertCoeff.const scale) (pSlope.sub pFlux)
    let i₀ : Fin N := ⟨0, hN⟩
    have huniv : (Finset.univ : Finset (Fin N)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    let Bd : ℝ := Finset.univ.sup' huniv fun i : Fin N ↦ (plStep i.1).1.B
    let Ku : ℝ := Finset.univ.sup' huniv fun i : Fin N ↦ (plStep i.1).2.K
    let K : ℝ := Finset.univ.sup' huniv fun i : Fin N ↦ max (plRes i).K (plRes i).G
    have hBd_nn : 0 ≤ Bd :=
      (plStep i₀.1).1.hB.trans
        (Finset.le_sup' (fun i : Fin N ↦ (plStep i.1).1.B) (Finset.mem_univ i₀))
    have hKu_nn : 0 ≤ Ku :=
      (plStep i₀.1).2.hK.trans
        (Finset.le_sup' (fun i : Fin N ↦ (plStep i.1).2.K) (Finset.mem_univ i₀))
    have hK_nn : 0 ≤ K :=
      ((plRes i₀).hK.trans (le_max_left _ _)).trans
        (Finset.le_sup' (fun i : Fin N ↦ max (plRes i).K (plRes i).G) (Finset.mem_univ i₀))
    refine ⟨τ₁, Bd, Ku, K, hτ₁_pos, hBd_nn, hKu_nn, hK_nn, hks_le, hw_le_param, ?_, ?_⟩
    · intro i τ μ uL hτ hμ
      constructor
      · have hle := (plStep i.1).1.norm_le uL hτ hμ
        have hBd_i : (plStep i.1).1.B ≤ Bd :=
          Finset.le_sup' (fun j : Fin N ↦ (plStep j.1).1.B) (Finset.mem_univ i)
        exact hle.trans (mul_le_mul_of_nonneg_right hBd_i (norm_nonneg uL))
      · have hz := (transferLeftSlopeStep_zero γ vb v ℓ s ρb hs.ne' μ uL i.1 i.2).1
        have hle := (plStep i.1).2.sub_zero_le uL hτ hμ
        have hKu_i : (plStep i.1).2.K ≤ Ku :=
          Finset.le_sup' (fun j : Fin N ↦ (plStep j.1).2.K) (Finset.mem_univ i)
        have hsub : gaugeTransferRightVal N ℓ s γ v κb ρb τ μ i uL - uL i =
            (transferLeftSlopeStep N γ vb v ℓ s ρb τ μ i.1).2 uL -
              (transferLeftSlopeStep N γ vb v ℓ s ρb 0 μ i.1).2 uL := by
          dsimp only [gaugeTransferRightVal, vb]
          congr 2
          exact hz.symm
        rw [hsub]
        exact hle.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hKu_i (abs_nonneg τ)) (norm_nonneg uL))
    · intro τ μ₁ μ₂ uL hτ hμ₁ hμ₂
      have hcoord : ∀ τ' : ℝ, ∀ μ' : ℂ, ∀ i : Fin N,
          gaugeTransferResidual N ℓ s γ v κb ρb τ' μ' uL i =
            scale • (transferRightSlope N γ vb v ℓ s ρb τ' μ' i uL -
              transferRightFlux N γ vb v ℓ s ρb τ' μ' i uL) := fun τ' μ' i ↦ by
        simp [gaugeTransferResidual, vb, γb, scale]
      constructor
      · rw [pi_norm_le_iff_of_nonneg
          (mul_nonneg (mul_nonneg hK_nn (abs_nonneg τ)) (norm_nonneg uL))]
        intro i
        simp only [Pi.sub_apply, hcoord]
        have hle := (plRes i).sub_zero_le uL hτ hμ₁
        have hKi : (plRes i).K ≤ K :=
          (le_max_left _ _).trans
            (Finset.le_sup' (fun j : Fin N ↦ max (plRes j).K (plRes j).G) (Finset.mem_univ i))
        simpa [LinearMap.smul_apply, LinearMap.sub_apply] using hle.trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hKi (abs_nonneg τ)) (norm_nonneg uL))
      · rw [pi_norm_le_iff_of_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg hK_nn (abs_nonneg τ)) (norm_nonneg (μ₁ - μ₂)))
            (norm_nonneg uL))]
        intro i
        simp only [Pi.sub_apply, hcoord]
        have hle := (plRes i).diff_lip uL hτ hμ₁ hμ₂
        have hGi : (plRes i).G ≤ K :=
          (le_max_right _ _).trans
            (Finset.le_sup' (fun j : Fin N ↦ max (plRes j).K (plRes j).G) (Finset.mem_univ i))
        simpa [LinearMap.smul_apply, LinearMap.sub_apply] using hle.trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hGi (abs_nonneg τ)) (norm_nonneg (μ₁ - μ₂)))
            (norm_nonneg uL))
  · have hN0 : N = 0 := Nat.eq_zero_of_not_pos hN
    subst hN0
    refine ⟨τ₁, 0, 0, 0, hτ₁_pos, le_rfl, le_rfl, le_rfl, hks_le, hw_le_param,
      fun i ↦ Fin.elim0 i, fun uL _ _ _ ↦ ⟨?_, ?_⟩⟩
    · rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      exact Fin.elim0 i
    · rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      exact Fin.elim0 i

end TransferRecurrence

end ODE
