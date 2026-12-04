/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.CurvedBilinearHilbert.FourierMultiplier

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Wave-Packet Orthogonality, Dyadic Square-Function Bounds, and Local $L^2$ Orthogonality

This module develops the frequency-side harmonic analysis estimates for Victor Lie's curved
wave-packet trilinear form `generalWavePacketFamilyPiece`:

1. **Wave-packet kernel regularity and $L^1$/$L^\infty$ bounds**: integrability, Fourier inversion,
   $L^1$-norm scaling invariance for `wavePacketPhiScale`, `wavePacketPhiFreq`, and rescaled
   frequency kernels `rescaledFreqKernel`, and $L^\infty \times L^1 \to L^\infty$ bounds for
   `convOp`.
2. **Dyadic square-function bounds (Ingredient 1)**:
   * `PaperLib.MeasureTheory.tsum_eLpNorm_convOp_wavePacketPhiScale_sq_le`: Littlewood–Paley
     square-function bound over scales $j \in S$ with overlap at most $7$.
   * `PaperLib.MeasureTheory.tsum_sum_eLpNorm_convOp_wavePacketPhiFreq_sq_le`: joint $(j, p_0)$
     square-function bound under a uniform dyadic variation bound `M`, with overlap at most $63 M$.
3. **Local unit-interval $L^2$ orthogonality (Ingredient 4)**:
   * `PaperLib.MeasureTheory.exists_sum_setIntegral_convOp_rescaledFreqKernel_sq_le`: for
     $0 < |\beta| \le 60$ and $h \in L^\infty(\mathbb{R})$, weighted Plancherel orthogonality with
     moment identities gives a uniform bound on
     $\sum_{p_0 \in D_m} \int_n^{n+1} |h * \check\phi_{\beta, p_0}|^2$ controlled by
     $\|h\|_{L^\infty}^2$.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace ContDiff

namespace PaperLib.MeasureTheory

section CutoffBounds

/-- Every `IsWavePacketCutoff` function has topological support contained in `[-10, 10]`. -/
theorem tsupport_subset_Icc_of_isWavePacketCutoff {ϕ : ℝ → ℂ} (hϕ : IsWavePacketCutoff ϕ) :
    tsupport ϕ ⊆ Set.Icc (-10 : ℝ) 10 :=
  closure_minimal (hϕ.support_subset.trans frequencyAnnulus_subset_Icc) isClosed_Icc

theorem deriv_eq_zero_of_ten_lt_of_isWavePacketCutoff {ϕ : ℝ → ℂ} (hϕ : IsWavePacketCutoff ϕ)
    {x : ℝ} (hx : 10 < |x|) : deriv ϕ x = 0 := by
  by_contra hne
  have hmem := tsupport_subset_Icc_of_isWavePacketCutoff hϕ
    (tsupport_deriv_subset (subset_tsupport (deriv ϕ) hne))
  have habs : |x| ≤ 10 := abs_le.mpr hmem
  linarith

theorem deriv_deriv_eq_zero_of_ten_lt_of_isWavePacketCutoff {ϕ : ℝ → ℂ}
    (hϕ : IsWavePacketCutoff ϕ) {x : ℝ} (hx : 10 < |x|) : deriv (deriv ϕ) x = 0 := by
  by_contra hne
  have hmem := tsupport_subset_Icc_of_isWavePacketCutoff hϕ
    (tsupport_deriv_subset (tsupport_deriv_subset (subset_tsupport (deriv (deriv ϕ)) hne)))
  have habs : |x| ≤ 10 := abs_le.mpr hmem
  linarith

theorem exists_norm_le_of_continuous_hasCompactSupport {ϕ : ℝ → ℂ}
    (hcont : Continuous ϕ) (hcs : HasCompactSupport ϕ) :
    ∃ M ≥ (0 : ℝ), ∀ x : ℝ, ‖ϕ x‖ ≤ M := by
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
  refine ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩

/-- Rescaled and translated frequency kernel `τ ↦ ϕ (β * τ - p₀)`. -/
noncomputable def rescaledFreqKernel (ϕ : ℝ → ℂ) (β p₀ : ℝ) : ℝ → ℂ :=
  invFourierTransformPaper (fun τ : ℝ ↦ ϕ (β * τ - p₀))

theorem rescaledFreqKernel_def (ϕ : ℝ → ℂ) (β p₀ : ℝ) :
    rescaledFreqKernel ϕ β p₀ = invFourierTransformPaper (fun τ : ℝ ↦ ϕ (β * τ - p₀)) := by
  rfl

/-- Exact scaling-and-modulation formula for `invFourierTransformPaper (fun τ ↦ ϕ (a * τ - b))`. -/
theorem invFourierTransformPaper_comp_affine (ϕ : ℝ → ℂ) {a : ℝ} (ha : a ≠ 0) (b x : ℝ) :
    invFourierTransformPaper (fun τ : ℝ ↦ ϕ (a * τ - b)) x =
      ((|a|⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * ((b * x / a : ℝ) : ℂ)) *
        invFourierTransformPaper ϕ (x / a) := by
  rw [invFourierTransformPaper_def, invFourierTransformPaper_def]
  have hsub : (∫ τ : ℝ, ϕ (a * τ - b) * Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ))) =
      (|a|⁻¹ : ℝ) • ∫ u : ℝ, ϕ (u - b) *
        Complex.exp (Complex.I * ((u / a : ℝ) : ℂ) * (x : ℂ)) := by
    have h := Measure.integral_comp_mul_left
      (fun u : ℝ ↦ ϕ (u - b) * Complex.exp (Complex.I * ((u / a : ℝ) : ℂ) * (x : ℂ))) a
    have hsimp : (fun τ : ℝ ↦ ϕ (a * τ - b) *
          Complex.exp (Complex.I * ((a * τ / a : ℝ) : ℂ) * (x : ℂ))) =
        (fun τ : ℝ ↦ ϕ (a * τ - b) * Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ))) := by
      ext τ; rw [mul_div_cancel_left₀ τ ha]
    rw [hsimp] at h
    simpa only [abs_inv] using h
  rw [hsub]
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun u : ℝ ↦ ϕ u * Complex.exp (Complex.I * (((u + b) / a : ℝ) : ℂ) * (x : ℂ))) b
  have hrewrite : (fun u : ℝ ↦ ϕ (u - b) *
        Complex.exp (Complex.I * ((u / a : ℝ) : ℂ) * (x : ℂ))) =
      (fun u : ℝ ↦ ϕ (u - b) *
        Complex.exp (Complex.I * ((((u - b) + b) / a : ℝ) : ℂ) * (x : ℂ))) := by
    ext u; simp only [sub_add_cancel]
  rw [hrewrite, hshift, Complex.real_smul, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  congr 1 with u
  rw [show Complex.I * (((u + b) / a : ℝ) : ℂ) * (x : ℂ) =
      Complex.I * ((b * x / a : ℝ) : ℂ) + Complex.I * (u : ℂ) * ((x / a : ℝ) : ℂ) by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr ha]; ring,
    Complex.exp_add]
  ring

theorem norm_invFourierTransformPaper_comp_affine (ϕ : ℝ → ℂ) {a : ℝ} (ha : a ≠ 0) (b x : ℝ) :
    ‖invFourierTransformPaper (fun τ : ℝ ↦ ϕ (a * τ - b)) x‖ =
      |a|⁻¹ * ‖invFourierTransformPaper ϕ (x / a)‖ := by
  rw [invFourierTransformPaper_comp_affine ϕ ha b x, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (abs_nonneg a)), Complex.norm_exp_I_mul_ofReal, mul_one]

/-- Integrability of `invFourierTransformPaper (fun τ ↦ ϕ (a * τ - b))` for smooth compactly
supported `ϕ` and `a ≠ 0`. -/
theorem integrable_invFourierTransformPaper_comp_affine {ϕ : ℝ → ℂ}
    (hϕ : ContDiff ℝ (⊤ : ℕ∞) ϕ) (hcs : HasCompactSupport ϕ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Integrable (invFourierTransformPaper (fun τ : ℝ ↦ ϕ (a * τ - b))) volume := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun τ : ℝ ↦ ϕ (a * τ - b)) :=
    hϕ.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hcomp : HasCompactSupport (fun τ : ℝ ↦ ϕ (a * τ - b)) := by
    have heq : (fun τ : ℝ ↦ ϕ (a * τ - b)) = ϕ ∘ (fun τ : ℝ ↦ a * τ - b) := rfl
    rw [heq]
    exact hcs.comp_homeomorph ((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.subRight b))
  exact integrable_invFourierTransformPaper_of_contDiff_hasCompactSupport hcd hcomp

/-- Scaling-invariance of the `L¹` norm of `invFourierTransformPaper (fun τ ↦ ϕ (a * τ - b))`. -/
theorem integral_norm_invFourierTransformPaper_comp_affine (ϕ : ℝ → ℂ) {a : ℝ} (ha : a ≠ 0)
    (b : ℝ) :
    (∫ x : ℝ, ‖invFourierTransformPaper (fun τ : ℝ ↦ ϕ (a * τ - b)) x‖) =
      ∫ y : ℝ, ‖invFourierTransformPaper ϕ y‖ := by
  simp_rw [norm_invFourierTransformPaper_comp_affine ϕ ha b]
  rw [integral_const_mul]
  have hcomp := Measure.integral_comp_div (fun y : ℝ ↦ ‖invFourierTransformPaper ϕ y‖) a
  rw [hcomp, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr ha).ne', one_mul]

/-- Fourier inversion for affine-rescaled smooth compactly supported multipliers. -/
theorem fourierTransformPaper_invFourierTransformPaper_comp_affine {ϕ : ℝ → ℂ}
    (hϕ : ContDiff ℝ (⊤ : ℕ∞) ϕ) (hcs : HasCompactSupport ϕ) {a : ℝ} (ha : a ≠ 0) (b ξ : ℝ) :
    fourierTransformPaper (invFourierTransformPaper (fun τ : ℝ ↦ ϕ (a * τ - b))) ξ =
      ((2 * Real.pi : ℝ) : ℂ) * ϕ (a * ξ - b) := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun τ : ℝ ↦ ϕ (a * τ - b)) :=
    hϕ.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hcomp : HasCompactSupport (fun τ : ℝ ↦ ϕ (a * τ - b)) := by
    have heq : (fun τ : ℝ ↦ ϕ (a * τ - b)) = ϕ ∘ (fun τ : ℝ ↦ a * τ - b) := rfl
    rw [heq]
    exact hcs.comp_homeomorph ((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.subRight b))
  exact fourierTransformPaper_invFourierTransformPaper_of_contDiff_hasCompactSupport hcd hcomp ξ

/-- Integrability of `invFourierTransformPaper (wavePacketPhiScale ϕ k)`. -/
theorem integrable_invFourierTransformPaper_wavePacketPhiScale {ϕ : ℝ → ℂ}
    (hϕ : IsWavePacketCutoff ϕ) (k : ℤ) :
    Integrable (invFourierTransformPaper (wavePacketPhiScale ϕ k)) volume := by
  have heq : wavePacketPhiScale ϕ k = fun τ : ℝ ↦ ϕ (((2 : ℝ) ^ k)⁻¹ * τ - 0) := by
    ext τ; rw [wavePacketPhiScale_def, sub_zero, div_eq_inv_mul]
  rw [heq]
  exact integrable_invFourierTransformPaper_comp_affine hϕ.contDiff hϕ.hasCompactSupport
    (inv_ne_zero (zpow_pos two_pos k).ne') 0

/-- Fourier inversion for `wavePacketPhiScale ϕ k`. -/
theorem fourierTransformPaper_invFourierTransformPaper_wavePacketPhiScale {ϕ : ℝ → ℂ}
    (hϕ : IsWavePacketCutoff ϕ) (k : ℤ) (ξ : ℝ) :
    fourierTransformPaper (invFourierTransformPaper (wavePacketPhiScale ϕ k)) ξ =
      ((2 * Real.pi : ℝ) : ℂ) * wavePacketPhiScale ϕ k ξ := by
  have heq : wavePacketPhiScale ϕ k = fun τ : ℝ ↦ ϕ (((2 : ℝ) ^ k)⁻¹ * τ - 0) := by
    ext τ; rw [wavePacketPhiScale_def, sub_zero, div_eq_inv_mul]
  rw [heq]
  exact fourierTransformPaper_invFourierTransformPaper_comp_affine hϕ.contDiff hϕ.hasCompactSupport
    (inv_ne_zero (zpow_pos two_pos k).ne') 0 ξ

/-- Integrability of `invFourierTransformPaper (wavePacketPhiFreq γ ϕ j p₀)` when
`deriv γ (2 ^ (-j)) ≠ 0`. -/
theorem integrable_invFourierTransformPaper_wavePacketPhiFreq {γ : ℝ → ℝ} {ϕ : ℝ → ℂ}
    (hϕ : IsWavePacketCutoff ϕ) {j : ℤ} (hd : deriv γ ((2 : ℝ) ^ (-j)) ≠ 0) (p₀ : ℝ) :
    Integrable (invFourierTransformPaper (wavePacketPhiFreq γ ϕ j p₀)) volume := by
  have heq : wavePacketPhiFreq γ ϕ j p₀ =
      fun η : ℝ ↦ ϕ ((deriv γ ((2 : ℝ) ^ (-j)) / (2 : ℝ) ^ j) * η - p₀) := by
    ext η; rw [wavePacketPhiFreq_def]; congr 1; ring
  rw [heq]
  exact integrable_invFourierTransformPaper_comp_affine hϕ.contDiff hϕ.hasCompactSupport
    (div_ne_zero hd (zpow_pos two_pos j).ne') p₀

/-- Fourier inversion for `wavePacketPhiFreq γ ϕ j p₀` when `deriv γ (2 ^ (-j)) ≠ 0`. -/
theorem fourierTransformPaper_invFourierTransformPaper_wavePacketPhiFreq {γ : ℝ → ℝ} {ϕ : ℝ → ℂ}
    (hϕ : IsWavePacketCutoff ϕ) {j : ℤ} (hd : deriv γ ((2 : ℝ) ^ (-j)) ≠ 0) (p₀ ξ : ℝ) :
    fourierTransformPaper (invFourierTransformPaper (wavePacketPhiFreq γ ϕ j p₀)) ξ =
      ((2 * Real.pi : ℝ) : ℂ) * wavePacketPhiFreq γ ϕ j p₀ ξ := by
  have heq : wavePacketPhiFreq γ ϕ j p₀ =
      fun η : ℝ ↦ ϕ ((deriv γ ((2 : ℝ) ^ (-j)) / (2 : ℝ) ^ j) * η - p₀) := by
    ext η; rw [wavePacketPhiFreq_def]; congr 1; ring
  rw [heq]
  exact fourierTransformPaper_invFourierTransformPaper_comp_affine hϕ.contDiff hϕ.hasCompactSupport
    (div_ne_zero hd (zpow_pos two_pos j).ne') p₀ ξ

/-- Pointwise `L^∞ * L¹ → L^∞` bound for `convOp h K`. -/
theorem norm_convOp_le_of_memLp_top {h K : ℝ → ℂ}
    (hh : MemLp h ⊤ volume) (hK : Integrable K volume) (x : ℝ) :
    ‖convOp h K x‖ ≤ (∫ y : ℝ, ‖K y‖) * (eLpNorm h ⊤ volume).toReal := by
  rw [convOp_def]
  have hae : ∀ᵐ y ∂volume, ‖h (x - y) * K y‖ ≤ (eLpNorm h ⊤ volume).toReal * ‖K y‖ := by
    have hbd := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
      (ae_le_eLpNormEssSup (f := h) (μ := volume))
    filter_upwards [hbd] with y hy
    rw [norm_mul]
    have hle : ‖h (x - y)‖ ≤ (eLpNorm h ⊤ volume).toReal := by
      have hne : eLpNorm h ⊤ volume ≠ ⊤ := hh.eLpNorm_lt_top.ne
      rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hne, ← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm,
        eLpNorm_exponent_top]
      · exact hy
      · exact hh.aestronglyMeasurable
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have h1 : ‖∫ y : ℝ, h (x - y) * K y‖ ≤ ∫ y : ℝ, ‖h (x - y) * K y‖ :=
    norm_integral_le_integral_norm _
  have hint_prod : Integrable (fun y : ℝ ↦ h (x - y) * K y) volume := by
    refine Integrable.mono' (hK.norm.const_mul (eLpNorm h ⊤ volume).toReal) ?_ hae
    exact (hh.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving).mul
      hK.aestronglyMeasurable
  have h2 : (∫ y : ℝ, ‖h (x - y) * K y‖) ≤ ∫ y : ℝ, (eLpNorm h ⊤ volume).toReal * ‖K y‖ :=
    integral_mono_ae hint_prod.norm (hK.norm.const_mul _) hae
  rw [integral_const_mul, mul_comm] at h2
  exact h1.trans h2

/-- Integrability of `y ↦ h (x - y) * K y` for `h ∈ L^∞`, `K ∈ L¹`, and every `x : ℝ`. -/
theorem integrable_mul_convOp_of_memLp_top {h K : ℝ → ℂ}
    (hh : MemLp h ⊤ volume) (hK : Integrable K volume) (x : ℝ) :
    Integrable (fun y : ℝ ↦ h (x - y) * K y) volume := by
  have hae : ∀ᵐ y ∂volume, ‖h (x - y) * K y‖ ≤ (eLpNorm h ⊤ volume).toReal * ‖K y‖ := by
    have hbd := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
      (ae_le_eLpNormEssSup (f := h) (μ := volume))
    filter_upwards [hbd] with y hy
    rw [norm_mul]
    have hle : ‖h (x - y)‖ ≤ (eLpNorm h ⊤ volume).toReal := by
      have hne : eLpNorm h ⊤ volume ≠ ⊤ := hh.eLpNorm_lt_top.ne
      rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hne, ← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm,
        eLpNorm_exponent_top]
      · exact hy
      · exact hh.aestronglyMeasurable
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  refine Integrable.mono' (hK.norm.const_mul (eLpNorm h ⊤ volume).toReal) ?_ hae
  exact (hh.aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving).mul
    hK.aestronglyMeasurable

/-- Strong measurability of `convOp h K` for `h ∈ L^∞` and `K ∈ L¹`. -/
theorem aestronglyMeasurable_convOp_of_memLp_top {h K : ℝ → ℂ}
    (hh : MemLp h ⊤ volume) (hK : Integrable K volume) :
    AEStronglyMeasurable (convOp h K) volume := by
  let h₀ : ℝ → ℂ := hh.aestronglyMeasurable.mk h
  let K₀ : ℝ → ℂ := hK.aestronglyMeasurable.mk K
  have hh₀_sm : StronglyMeasurable h₀ := hh.aestronglyMeasurable.stronglyMeasurable_mk
  have hK₀_sm : StronglyMeasurable K₀ := hK.aestronglyMeasurable.stronglyMeasurable_mk
  have hconv_eq : convOp h K = convOp h₀ K₀ := by
    ext x; rw [convOp_def, convOp_def]
    have hh_ae := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp
      hh.aestronglyMeasurable.ae_eq_mk
    refine integral_congr_ae ?_
    filter_upwards [hh_ae, hK.aestronglyMeasurable.ae_eq_mk] with y hy1 hy2
    dsimp only [Function.comp_apply] at hy1
    rw [hy1, hy2]
  rw [hconv_eq]
  exact ((hh₀_sm.comp_measurable (measurable_fst.sub measurable_snd)).mul
    (hK₀_sm.comp_measurable measurable_snd)).integral_prod_right'.aestronglyMeasurable

end CutoffBounds

section DyadicSquareFunction

/-- At most 7 integers `j : ℤ` satisfy `1 / 10 < |ξ / 2 ^ (m + j)| < 10`. -/
private theorem ncard_dyadic_scale_overlap_le (m : ℕ) (ξ : ℝ) :
    let A : Set ℤ := {j : ℤ | ξ / (2 : ℝ) ^ ((m : ℤ) + j) ∈ frequencyAnnulus}
    A.Finite ∧ Set.ncard A ≤ 7 := by
  intro A
  by_cases hA : A.Nonempty
  · obtain ⟨j₀, hj₀⟩ := hA
    have hsub : A ⊆ Set.Icc (j₀ - 6) (j₀ + 6) := by
      intro j hj
      have hj_lo : (1 : ℝ) / 10 < |ξ / (2 : ℝ) ^ ((m : ℤ) + j)| := hj.1
      have hj_hi : |ξ / (2 : ℝ) ^ ((m : ℤ) + j)| < 10 := hj.2
      have hj0_lo : (1 : ℝ) / 10 < |ξ / (2 : ℝ) ^ ((m : ℤ) + j₀)| := hj₀.1
      have hj0_hi : |ξ / (2 : ℝ) ^ ((m : ℤ) + j₀)| < 10 := hj₀.2
      have hpos : ∀ k : ℤ, 0 < (2 : ℝ) ^ k := fun k ↦ zpow_pos two_pos k
      rw [abs_div, abs_of_pos (hpos _)] at hj_lo hj_hi hj0_lo hj0_hi
      have hratio1 : (2 : ℝ) ^ (j - j₀) < 100 := by
        have h1 : |ξ| < 10 * (2 : ℝ) ^ ((m : ℤ) + j₀) := by
          rwa [div_lt_iff₀ (hpos _)] at hj0_hi
        have h2 : (1 : ℝ) / 10 * (2 : ℝ) ^ ((m : ℤ) + j) < |ξ| := by
          rwa [lt_div_iff₀ (hpos _)] at hj_lo
        have h3 : (2 : ℝ) ^ ((m : ℤ) + j) < 100 * (2 : ℝ) ^ ((m : ℤ) + j₀) := by linarith
        rw [show (2 : ℝ) ^ (j - j₀) = (2 : ℝ) ^ ((m : ℤ) + j) / (2 : ℝ) ^ ((m : ℤ) + j₀) by
          rw [← zpow_sub₀ (two_ne_zero)]; congr 1; ring]
        rwa [div_lt_iff₀ (hpos _)]
      have hratio2 : (2 : ℝ) ^ (j₀ - j) < 100 := by
        have h1 : |ξ| < 10 * (2 : ℝ) ^ ((m : ℤ) + j) := by
          rwa [div_lt_iff₀ (hpos _)] at hj_hi
        have h2 : (1 : ℝ) / 10 * (2 : ℝ) ^ ((m : ℤ) + j₀) < |ξ| := by
          rwa [lt_div_iff₀ (hpos _)] at hj0_lo
        have h3 : (2 : ℝ) ^ ((m : ℤ) + j₀) < 100 * (2 : ℝ) ^ ((m : ℤ) + j) := by linarith
        rw [show (2 : ℝ) ^ (j₀ - j) = (2 : ℝ) ^ ((m : ℤ) + j₀) / (2 : ℝ) ^ ((m : ℤ) + j) by
          rw [← zpow_sub₀ (two_ne_zero)]; congr 1; ring]
        rwa [div_lt_iff₀ (hpos _)]
      have hle1 : j - j₀ ≤ 6 := by
        by_contra hgt; push Not at hgt
        have h7 : (7 : ℤ) ≤ j - j₀ := by omega
        have hpow : (128 : ℝ) ≤ (2 : ℝ) ^ (j - j₀) := by
          calc (128 : ℝ) = (2 : ℝ) ^ (7 : ℤ) := by norm_num
            _ ≤ (2 : ℝ) ^ (j - j₀) := zpow_le_zpow_right₀ one_le_two h7
        linarith
      have hle2 : j₀ - j ≤ 6 := by
        by_contra hgt; push Not at hgt
        have h7 : (7 : ℤ) ≤ j₀ - j := by omega
        have hpow : (128 : ℝ) ≤ (2 : ℝ) ^ (j₀ - j) := by
          calc (128 : ℝ) = (2 : ℝ) ^ (7 : ℤ) := by norm_num
            _ ≤ (2 : ℝ) ^ (j₀ - j) := zpow_le_zpow_right₀ one_le_two h7
        linarith
      exact ⟨by omega, by omega⟩
    have hfin : A.Finite := (Set.finite_Icc (j₀ - 6) (j₀ + 6)).subset hsub
    refine ⟨hfin, ?_⟩
    let s : Finset ℤ := hfin.toFinset
    have hs_ne : s.Nonempty := ⟨j₀, hfin.mem_toFinset.mpr hj₀⟩
    let jmin : ℤ := s.min' hs_ne
    have hjmin_mem : jmin ∈ A := hfin.mem_toFinset.mp (Finset.min'_mem s hs_ne)
    have hsub7 : s ⊆ Finset.Icc jmin (jmin + 6) := by
      intro j hj
      have hjA : j ∈ A := hfin.mem_toFinset.mp hj
      have hge : jmin ≤ j := Finset.min'_le s j hj
      have hpos : ∀ k : ℤ, 0 < (2 : ℝ) ^ k := fun k ↦ zpow_pos two_pos k
      have hj_lo := hjA.1; have hjmin_hi := hjmin_mem.2
      rw [abs_div, abs_of_pos (hpos _)] at hj_lo hjmin_hi
      have h1 : |ξ| < 10 * (2 : ℝ) ^ ((m : ℤ) + jmin) := by
        rwa [div_lt_iff₀ (hpos _)] at hjmin_hi
      have h2 : (1 : ℝ) / 10 * (2 : ℝ) ^ ((m : ℤ) + j) < |ξ| := by
        rwa [lt_div_iff₀ (hpos _)] at hj_lo
      have hratio : (2 : ℝ) ^ (j - jmin) < 100 := by
        rw [show (2 : ℝ) ^ (j - jmin) = (2 : ℝ) ^ ((m : ℤ) + j) / (2 : ℝ) ^ ((m : ℤ) + jmin) by
          rw [← zpow_sub₀ (two_ne_zero)]; congr 1; ring, div_lt_iff₀ (hpos _)]
        linarith
      have hle : j - jmin ≤ 6 := by
        by_contra hgt; push Not at hgt
        have hpow : (128 : ℝ) ≤ (2 : ℝ) ^ (j - jmin) := by
          calc (128 : ℝ) = (2 : ℝ) ^ (7 : ℤ) := by norm_num
            _ ≤ (2 : ℝ) ^ (j - jmin) := zpow_le_zpow_right₀ one_le_two (by omega)
        linarith
      exact Finset.mem_Icc.mpr ⟨hge, by omega⟩
    rw [Set.ncard_eq_toFinset_card A hfin]
    calc s.card ≤ (Finset.Icc jmin (jmin + 6)).card := Finset.card_le_card hsub7
      _ = 7 := by rw [Int.card_Icc]; omega
  · rw [Set.not_nonempty_iff_eq_empty] at hA
    rw [hA]
    simp

/-- Helper: cardinality of the subtype preimage of a finite set `A ⊆ ℤ` into `S : Set ℤ`. -/
private theorem card_preimage_toFinset_le {S A : Set ℤ} (hfin : A.Finite) :
    (hfin.preimage (f := (Subtype.val : S → ℤ)) Subtype.val_injective.injOn).toFinset.card ≤
      A.ncard := by
  let B : Set S := Subtype.val ⁻¹' A
  have hBfin : B.Finite := hfin.preimage Subtype.val_injective.injOn
  rw [← Set.ncard_eq_toFinset_card B hBfin, ← Set.ncard_image_of_injective B Subtype.val_injective]
  exact Set.ncard_le_ncard (Set.image_preimage_subset Subtype.val A) hfin

/-- **Ingredient 1A (Scale square-function bound)**: for any wave-packet cutoff `ϕf` with uniform
bound `M_f`, any scale subset `S ⊆ ℤ`, any `m : ℕ`, and any `f ∈ L²(ℝ)`,
`∑' j : S, ‖f * (ϕ_{m+j})ˇ‖₂² ≤ 7 (2π M_f)² ‖f‖₂²`. -/
theorem tsum_eLpNorm_convOp_wavePacketPhiScale_sq_le
    {S : Set ℤ} {ϕf : ℝ → ℂ} {Mf : ℝ}
    (hϕf : IsWavePacketCutoff ϕf) (hMf : ∀ x : ℝ, ‖ϕf x‖ ≤ Mf)
    (m : ℕ) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    (∑' j : S, eLpNorm (convOp f (invFourierTransformPaper (wavePacketPhiScale ϕf ((m : ℤ) + j.1))))
        2 volume ^ (2 : ℝ)) ≤
      ENNReal.ofReal (7 * (2 * Real.pi * Mf) ^ 2) * eLpNorm f 2 volume ^ (2 : ℝ) := by
  refine tsum_eLpNorm_convOp_sq_le hf
    (fun j ↦ integrable_invFourierTransformPaper_wavePacketPhiScale hϕf ((m : ℤ) + j.1))
    (fun ξ ↦ ?_)
  obtain ⟨hfin, hcard⟩ := ncard_dyadic_scale_overlap_le m ξ
  let A : Set ℤ := {j : ℤ | ξ / (2 : ℝ) ^ ((m : ℤ) + j) ∈ frequencyAnnulus}
  have hfin' : A.Finite := hfin
  let hBfin := hfin'.preimage (f := (Subtype.val : S → ℤ)) Subtype.val_injective.injOn
  let s : Finset S := hBfin.toFinset
  have hzero : ∀ j : S, j ∉ s →
      ‖fourierTransformPaper
          (invFourierTransformPaper (wavePacketPhiScale ϕf ((m : ℤ) + j.1))) ξ‖ₑ ^
        (2 : ℝ) = 0 := by
    intro j hj
    rw [fourierTransformPaper_invFourierTransformPaper_wavePacketPhiScale hϕf]
    have hnot : ξ / (2 : ℝ) ^ ((m : ℤ) + j.1) ∉ frequencyAnnulus := by
      intro hmem
      exact hj (hBfin.mem_toFinset.mpr hmem)
    rw [wavePacketPhiScale_def, hϕf.apply_eq_zero_of_notMem hnot, mul_zero, eNorm_zero,
      ENNReal.zero_rpow_of_pos (by norm_num)]
  rw [tsum_eq_sum hzero]
  have hscard : s.card ≤ 7 := (card_preimage_toFinset_le (S := S) hfin').trans hcard
  calc (∑ j ∈ s, ‖fourierTransformPaper
          (invFourierTransformPaper (wavePacketPhiScale ϕf ((m : ℤ) + j.1))) ξ‖ₑ ^ (2 : ℝ))
      ≤ ∑ _j ∈ s, ENNReal.ofReal ((2 * Real.pi * Mf) ^ 2) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [fourierTransformPaper_invFourierTransformPaper_wavePacketPhiScale hϕf,
          ← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _), ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hbd : ‖((2 * Real.pi : ℝ) : ℂ) * wavePacketPhiScale ϕf ((m : ℤ) + j.1) ξ‖ ≤
            2 * Real.pi * Mf := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hMf _) (by positivity)
        exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
    _ = (s.card : ℝ≥0∞) * ENNReal.ofReal ((2 * Real.pi * Mf) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (7 : ℝ≥0∞) * ENNReal.ofReal ((2 * Real.pi * Mf) ^ 2) := by
        gcongr; exact_mod_cast hscard
    _ = ENNReal.ofReal (7 * (2 * Real.pi * Mf) ^ 2) := by
        rw [ENNReal.ofReal_mul (by norm_num)]; norm_num

/-- At most 21 natural numbers `p₀` satisfy `|x - p₀| ≤ 10`. -/
theorem card_filter_abs_sub_le_ten (s : Finset ℕ) (x : ℝ) :
    (s.filter fun p₀ : ℕ ↦ |x - (p₀ : ℝ)| ≤ 10).card ≤ 21 := by
  let t := s.filter fun p₀ : ℕ ↦ |x - (p₀ : ℝ)| ≤ 10
  by_cases ht : t.Nonempty
  · let pmin := t.min' ht
    have hpmin_mem : pmin ∈ t := Finset.min'_mem t ht
    have hpmin_le : |x - (pmin : ℝ)| ≤ 10 := (Finset.mem_filter.mp hpmin_mem).2
    have hsub : t ⊆ Finset.Icc pmin (pmin + 20) := by
      intro p hp
      have hge : pmin ≤ p := Finset.min'_le t p hp
      have hp_le : |x - (p : ℝ)| ≤ 10 := (Finset.mem_filter.mp hp).2
      have hdiff : (p : ℝ) - (pmin : ℝ) ≤ 20 := by
        have h1 := (abs_le.mp hpmin_le).2
        have h2 := (abs_le.mp hp_le).1
        linarith
      have hdiff_nat : p ≤ pmin + 20 := by
        exact_mod_cast (show (p : ℝ) ≤ (pmin + 20 : ℕ) by push_cast; linarith)
      exact Finset.mem_Icc.mpr ⟨hge, hdiff_nat⟩
    calc t.card ≤ (Finset.Icc pmin (pmin + 20)).card := Finset.card_le_card hsub
      _ = 21 := by rw [Nat.card_Icc]; omega
  · change t.card ≤ 21
    rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.card_empty]
    exact Nat.zero_le 21

/-- **Ingredient 1B (Joint `(j, p₀)` square-function bound)**: under a uniform dyadic variation
bound `M` on `S ⊆ ℤ` with `deriv γ (2 ^ (-j)) ≠ 0` on `S`, for `m ≥ 4` and any `g ∈ L²(ℝ)`,
`∑' j : S, ∑ p₀ ∈ D_m, ‖g * (ϕ_{j, p₀})ˇ‖₂² ≤ 63 M (2π M_g)² ‖g‖₂²`. -/
theorem tsum_sum_eLpNorm_convOp_wavePacketPhiFreq_sq_le
    {γ : ℝ → ℝ} {S : Set ℤ} {M : ℕ}
    (hvar : ∀ α > (0 : ℝ),
      {j : ℤ | j ∈ S ∧
        |(2 : ℝ) ^ (-j) * deriv γ ((2 : ℝ) ^ (-j))| ∈ Set.Icc α (2 * α)}.Finite ∧
      Set.ncard {j : ℤ | j ∈ S ∧
        |(2 : ℝ) ^ (-j) * deriv γ ((2 : ℝ) ^ (-j))| ∈ Set.Icc α (2 * α)} ≤ M)
    (hd : ∀ j ∈ S, deriv γ ((2 : ℝ) ^ (-j)) ≠ 0)
    {ϕg : ℝ → ℂ} {Mg : ℝ}
    (hϕg : IsWavePacketCutoff ϕg) (hMg : ∀ x : ℝ, ‖ϕg x‖ ≤ Mg)
    {m : ℕ} (hm : 4 ≤ m) {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    (∑' j : S, ∑ p₀ ∈ dyadicIndexSet m,
        eLpNorm (convOp g (invFourierTransformPaper (wavePacketPhiFreq γ ϕg j.1 (p₀ : ℝ))))
          2 volume ^ (2 : ℝ)) ≤
      ENNReal.ofReal (63 * (M : ℝ) * (2 * Real.pi * Mg) ^ 2) * eLpNorm g 2 volume ^ (2 : ℝ) := by
  let ι := S × {p₀ : ℕ // p₀ ∈ dyadicIndexSet m}
  have hsum_eq : (∑' j : S, ∑ p₀ ∈ dyadicIndexSet m,
        eLpNorm (convOp g (invFourierTransformPaper (wavePacketPhiFreq γ ϕg j.1 (p₀ : ℝ))))
          2 volume ^ (2 : ℝ)) =
      ∑' idx : ι,
        eLpNorm (convOp g (invFourierTransformPaper (wavePacketPhiFreq γ ϕg idx.1.1 (idx.2.1 : ℝ))))
          2 volume ^ (2 : ℝ) := by
    rw [tsum_prod']
    refine tsum_congr fun j ↦ ?_
    rw [tsum_fintype, Finset.univ_eq_attach]
    exact (Finset.sum_attach (dyadicIndexSet m) fun p₀ ↦
      eLpNorm (convOp g (invFourierTransformPaper (wavePacketPhiFreq γ ϕg j.1 (p₀ : ℝ))))
        2 volume ^ (2 : ℝ)).symm
  rw [hsum_eq]
  refine tsum_eLpNorm_convOp_sq_le (ι := ι) hg
    (fun idx ↦ integrable_invFourierTransformPaper_wavePacketPhiFreq hϕg (hd idx.1.1 idx.1.2)
      (idx.2.1 : ℝ))
    (fun η ↦ ?_)
  by_cases hη : η = 0
  · subst hη
    have hzero : ∀ idx : ι, ‖fourierTransformPaper
        (invFourierTransformPaper (wavePacketPhiFreq γ ϕg idx.1.1 (idx.2.1 : ℝ))) 0‖ₑ ^ (2 : ℝ) =
        0 := fun idx ↦ by
      rw [fourierTransformPaper_invFourierTransformPaper_wavePacketPhiFreq hϕg
        (hd idx.1.1 idx.1.2), wavePacketPhiFreq_def]
      have hnot : deriv γ ((2 : ℝ) ^ (-idx.1.1)) * 0 / (2 : ℝ) ^ idx.1.1 - (idx.2.1 : ℝ) ∉
          frequencyAnnulus := by
        simp only [mul_zero, zero_div, zero_sub, mem_frequencyAnnulus_iff, abs_neg,
          Nat.abs_cast, not_and_or, not_lt]
        right
        have hp₀_ge : (16 : ℝ) ≤ (idx.2.1 : ℝ) := by
          have h1 : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
          have h2 : 2 ^ m ≤ idx.2.1 := (mem_dyadicIndexSet_iff.mp idx.2.2).1
          exact_mod_cast h1.trans h2
        linarith
      rw [hϕg.apply_eq_zero_of_notMem hnot, mul_zero, eNorm_zero,
        ENNReal.zero_rpow_of_pos (by norm_num)]
    simp_rw [hzero, tsum_zero]
    exact bot_le
  · have hη_pos : 0 < |η| := abs_pos.mpr hη
    let α : ℝ := ((3 : ℝ) / 8) * (2 : ℝ) ^ m / |η|
    have hα_pos : 0 < α := by dsimp [α]; positivity
    obtain ⟨hfin1, hcard1⟩ := hvar α hα_pos
    obtain ⟨hfin2, hcard2⟩ := hvar (2 * α) (by positivity)
    obtain ⟨hfin3, hcard3⟩ := hvar (4 * α) (by positivity)
    let J1 : Set ℤ := {j : ℤ | j ∈ S ∧
      |(2 : ℝ) ^ (-j) * deriv γ ((2 : ℝ) ^ (-j))| ∈ Set.Icc α (2 * α)}
    let J2 : Set ℤ := {j : ℤ | j ∈ S ∧
      |(2 : ℝ) ^ (-j) * deriv γ ((2 : ℝ) ^ (-j))| ∈ Set.Icc (2 * α) (2 * (2 * α))}
    let J3 : Set ℤ := {j : ℤ | j ∈ S ∧
      |(2 : ℝ) ^ (-j) * deriv γ ((2 : ℝ) ^ (-j))| ∈ Set.Icc (4 * α) (2 * (4 * α))}
    let Jall : Set ℤ := J1 ∪ J2 ∪ J3
    have hfinAll : Jall.Finite := (hfin1.union hfin2).union hfin3
    have hc1 : J1.ncard ≤ M := hcard1
    have hc2 : J2.ncard ≤ M := hcard2
    have hc3 : J3.ncard ≤ M := hcard3
    have hcardAll : Jall.ncard ≤ 3 * M := by
      have h12 : (J1 ∪ J2).ncard ≤ J1.ncard + J2.ncard := Set.ncard_union_le J1 J2
      have h123 : Jall.ncard ≤ (J1 ∪ J2).ncard + J3.ncard := Set.ncard_union_le (J1 ∪ J2) J3
      omega
    have h2m_ge : (16 : ℝ) ≤ (2 : ℝ) ^ m := by
      have : (2 ^ 4 : ℕ) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      exact_mod_cast this
    have hmem_Jall : ∀ (j : S) (p₀ : {p // p ∈ dyadicIndexSet m}),
        wavePacketPhiFreq γ ϕg j.1 (p₀.1 : ℝ) η ≠ 0 → j.1 ∈ Jall := by
      intro j p₀ hne
      have hann : deriv γ ((2 : ℝ) ^ (-j.1)) * η / (2 : ℝ) ^ j.1 - (p₀.1 : ℝ) ∈
          frequencyAnnulus := hϕg.support_subset hne
      have habs_lt : |deriv γ ((2 : ℝ) ^ (-j.1)) * η / (2 : ℝ) ^ j.1 - (p₀.1 : ℝ)| < 10 := hann.2
      have hp₀_lo : (2 : ℝ) ^ m ≤ (p₀.1 : ℝ) := by
        exact_mod_cast (mem_dyadicIndexSet_iff.mp p₀.2).1
      have hp₀_hi : (p₀.1 : ℝ) < 2 * (2 : ℝ) ^ m := by
        have hlt := (mem_dyadicIndexSet_iff.mp p₀.2).2
        rw [pow_succ, mul_comm] at hlt
        exact_mod_cast hlt
      let x : ℝ := deriv γ ((2 : ℝ) ^ (-j.1)) * η / (2 : ℝ) ^ j.1
      have hx_eq : |x| = |(2 : ℝ) ^ (-j.1) * deriv γ ((2 : ℝ) ^ (-j.1))| * |η| := by
        dsimp [x]
        rw [show deriv γ ((2 : ℝ) ^ (-j.1)) * η / (2 : ℝ) ^ j.1 =
          ((2 : ℝ) ^ (-j.1) * deriv γ ((2 : ℝ) ^ (-j.1))) * η by
          rw [zpow_neg, inv_mul_eq_div]; ring, abs_mul]
      have hx_lo : (3 : ℝ) / 8 * (2 : ℝ) ^ m ≤ |x| := by
        have h1 : (p₀.1 : ℝ) - 10 ≤ |x| := by
          have := (abs_le.mp habs_lt.le).1
          linarith [le_abs_self x]
        linarith
      have hx_hi : |x| ≤ 3 * (2 : ℝ) ^ m := by
        have h1 : |x| ≤ (p₀.1 : ℝ) + 10 := by
          have := (abs_le.mp habs_lt.le).2
          have := (abs_le.mp habs_lt.le).1
          rw [abs_le]
          constructor <;> linarith
        linarith
      set v : ℝ := |(2 : ℝ) ^ (-j.1) * deriv γ ((2 : ℝ) ^ (-j.1))|
      have hv_lo : α ≤ v := by
        dsimp [α]; rw [div_le_iff₀ hη_pos]; linarith [hx_eq]
      have hv_hi : v ≤ 8 * α := by
        have h8α : 8 * α = 3 * (2 : ℝ) ^ m / |η| := by dsimp [α]; ring
        rw [h8α, le_div_iff₀ hη_pos]; linarith [hx_eq]
      by_cases h1 : v ≤ 2 * α
      · left; left; exact ⟨j.2, hv_lo, h1⟩
      · by_cases h2 : v ≤ 4 * α
        · left; right; exact ⟨j.2, le_of_not_ge h1, by linarith⟩
        · right; exact ⟨j.2, le_of_not_ge h2, by linarith⟩
    rw [tsum_prod']
    let hBJfin := hfinAll.preimage (f := (Subtype.val : S → ℤ)) Subtype.val_injective.injOn
    let sJ : Finset S := hBJfin.toFinset
    have hsJ_card : sJ.card ≤ 3 * M := (card_preimage_toFinset_le (S := S) hfinAll).trans hcardAll
    have hzeroJ : ∀ j : S, j ∉ sJ →
        (∑' p₀ : {p // p ∈ dyadicIndexSet m},
          ‖fourierTransformPaper
            (invFourierTransformPaper (wavePacketPhiFreq γ ϕg j.1 (p₀.1 : ℝ))) η‖ₑ ^ (2 : ℝ)) =
          0 := by
      intro j hj
      refine tsum_eq_zero_iff.mpr fun p₀ ↦ ?_
      rw [fourierTransformPaper_invFourierTransformPaper_wavePacketPhiFreq hϕg (hd j.1 j.2)]
      have hne0 : wavePacketPhiFreq γ ϕg j.1 (p₀.1 : ℝ) η = 0 := by
        by_contra hne
        exact hj (hBJfin.mem_toFinset.mpr (hmem_Jall j p₀ hne))
      rw [hne0, mul_zero, eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
    rw [tsum_eq_sum hzeroJ]
    have hinner : ∀ j : S,
        (∑' p₀ : {p // p ∈ dyadicIndexSet m},
          ‖fourierTransformPaper
            (invFourierTransformPaper (wavePacketPhiFreq γ ϕg j.1 (p₀.1 : ℝ))) η‖ₑ ^ (2 : ℝ)) ≤
          21 * ENNReal.ofReal ((2 * Real.pi * Mg) ^ 2) := fun j ↦ by
      rw [tsum_fintype, Finset.univ_eq_attach]
      rw [Finset.sum_attach (dyadicIndexSet m) (fun p₀ ↦
        ‖fourierTransformPaper
          (invFourierTransformPaper (wavePacketPhiFreq γ ϕg j.1 (p₀ : ℝ))) η‖ₑ ^ (2 : ℝ))]
      let x : ℝ := deriv γ ((2 : ℝ) ^ (-j.1)) * η / (2 : ℝ) ^ j.1
      let t := (dyadicIndexSet m).filter fun p₀ : ℕ ↦ |x - (p₀ : ℝ)| ≤ 10
      have hsplit : (∑ p₀ ∈ dyadicIndexSet m,
          ‖fourierTransformPaper
            (invFourierTransformPaper (wavePacketPhiFreq γ ϕg j.1 (p₀ : ℝ))) η‖ₑ ^ (2 : ℝ)) =
          ∑ p₀ ∈ t, ‖fourierTransformPaper
            (invFourierTransformPaper (wavePacketPhiFreq γ ϕg j.1 (p₀ : ℝ))) η‖ₑ ^ (2 : ℝ) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun p₀ hp₀ hnot ↦ ?_
        rw [fourierTransformPaper_invFourierTransformPaper_wavePacketPhiFreq hϕg (hd j.1 j.2)]
        have hgt : 10 < |x - (p₀ : ℝ)| := by
          by_contra hle; push Not at hle
          exact hnot (Finset.mem_filter.mpr ⟨hp₀, hle⟩)
        have hnotA : x - (p₀ : ℝ) ∉ frequencyAnnulus := fun hA ↦ by linarith [hA.2]
        rw [wavePacketPhiFreq_def, hϕg.apply_eq_zero_of_notMem hnotA, mul_zero, eNorm_zero,
          ENNReal.zero_rpow_of_pos (by norm_num)]
      rw [hsplit]
      calc (∑ p₀ ∈ t, ‖fourierTransformPaper
              (invFourierTransformPaper (wavePacketPhiFreq γ ϕg j.1 (p₀ : ℝ))) η‖ₑ ^ (2 : ℝ))
          ≤ ∑ _p₀ ∈ t, ENNReal.ofReal ((2 * Real.pi * Mg) ^ 2) := by
            refine Finset.sum_le_sum fun p₀ _ ↦ ?_
            rw [fourierTransformPaper_invFourierTransformPaper_wavePacketPhiFreq hϕg (hd j.1 j.2),
              ← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _), ENNReal.rpow_two,
              ← ENNReal.ofReal_pow (norm_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hbd : ‖((2 * Real.pi : ℝ) : ℂ) * wavePacketPhiFreq γ ϕg j.1 (p₀ : ℝ) η‖ ≤
                2 * Real.pi * Mg := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (hMg _) (by positivity)
            exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
        _ = (t.card : ℝ≥0∞) * ENNReal.ofReal ((2 * Real.pi * Mg) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 21 * ENNReal.ofReal ((2 * Real.pi * Mg) ^ 2) := by
            gcongr; exact_mod_cast card_filter_abs_sub_le_ten (dyadicIndexSet m) x
    calc (∑ j ∈ sJ, ∑' p₀ : {p // p ∈ dyadicIndexSet m},
            ‖fourierTransformPaper
              (invFourierTransformPaper (wavePacketPhiFreq γ ϕg j.1 (p₀.1 : ℝ))) η‖ₑ ^ (2 : ℝ))
        ≤ ∑ _j ∈ sJ, 21 * ENNReal.ofReal ((2 * Real.pi * Mg) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hinner j
      _ = (sJ.card : ℝ≥0∞) * (21 * ENNReal.ofReal ((2 * Real.pi * Mg) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((3 * M : ℕ) : ℝ≥0∞) * (21 * ENNReal.ofReal ((2 * Real.pi * Mg) ^ 2)) := by
          gcongr
      _ = ENNReal.ofReal (63 * (M : ℝ) * (2 * Real.pi * Mg) ^ 2) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
          push_cast
          ring

end DyadicSquareFunction

section LocalUnitIntervalOrthogonality

/-- Exact algebraic decomposition of the Cauchy weight `w_n(u) = 1 / (1 + (u - n)^2)`. -/
private theorem cauchy_weight_decomp (u y n : ℝ) :
    1 / (1 + (u - n) ^ 2) =
      1 / (1 + (y - n) ^ 2) -
        (2 * (u - n) / (1 + (u - n) ^ 2)) * ((u - y) / (1 + (y - n) ^ 2)) +
        (1 / (1 + (u - n) ^ 2)) * ((u - y) ^ 2 / (1 + (y - n) ^ 2)) := by
  have hu : 1 + (u - n) ^ 2 ≠ 0 := by positivity
  have hy : 1 + (y - n) ^ 2 ≠ 0 := by positivity
  field_simp [hu, hy]
  ring

/-- `|2 t / (1 + t^2)| ≤ 1` for all `t : ℝ`. -/
private theorem abs_two_mul_div_one_add_sq_le_one (t : ℝ) :
    |2 * t / (1 + t ^ 2)| ≤ 1 := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_one hpos, abs_mul, abs_of_pos two_pos]
  nlinarith [sq_nonneg (|t| - 1), sq_abs t]

/-- **Ingredient 4 (Local unit-interval $L^2$ orthogonality)**: for any wave-packet cutoff `ϕ`,
there exists `C ≥ 0` depending only on `ϕ` such that for every `β : ℝ` with `0 < |β| ≤ 60`,
every `m : ℕ`, every `n : ℤ`, and every `h ∈ L^∞(ℝ)`,
`∑ p₀ ∈ D_m, ∫ u in [n, n + 1), ‖convOp h (rescaledFreqKernel ϕ β p₀) u‖² ≤ C ‖h‖_∞²`. -/
theorem exists_sum_setIntegral_convOp_rescaledFreqKernel_sq_le
    {ϕ : ℝ → ℂ} (hϕ : IsWavePacketCutoff ϕ) :
    ∃ C ≥ (0 : ℝ), ∀ {β : ℝ}, β ≠ 0 → |β| ≤ 60 → ∀ (m : ℕ) (n : ℤ) {h : ℝ → ℂ},
      MemLp h ⊤ volume →
        (∑ p₀ ∈ dyadicIndexSet m,
          ∫ u in Set.Ico (n : ℝ) ((n : ℝ) + 1),
            ‖convOp h (rescaledFreqKernel ϕ β (p₀ : ℝ)) u‖ ^ 2) ≤
          C * (eLpNorm h ⊤ volume).toReal ^ 2 := by
  have hϕ1_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv ϕ) := hϕ.contDiff.deriv'
  have hϕ2_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv ϕ)) := hϕ1_cd.deriv'
  have hϕ1_cs : HasCompactSupport (deriv ϕ) := hϕ.hasCompactSupport.deriv
  have hϕ2_cs : HasCompactSupport (deriv (deriv ϕ)) := hϕ1_cs.deriv
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_norm_le_of_continuous_hasCompactSupport
    hϕ.contDiff.continuous hϕ.hasCompactSupport
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_norm_le_of_continuous_hasCompactSupport
    hϕ1_cd.continuous hϕ1_cs
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_norm_le_of_continuous_hasCompactSupport
    hϕ2_cd.continuous hϕ2_cs
  let B₀ : ℝ := 21 * (2 * Real.pi * M₀) ^ 2
  let B₁ : ℝ := 21 * (2 * Real.pi * 60 * M₁) ^ 2
  let B₂ : ℝ := 21 * (2 * Real.pi * 3600 * M₂) ^ 2
  let C : ℝ := 12 * Real.pi * (B₀ + B₁ + B₂)
  refine ⟨C, by dsimp [C, B₀, B₁, B₂]; positivity, fun {β} hβ hβ60 m n {h} hh ↦ ?_⟩
  let w : ℝ → ℝ := fun t ↦ 1 / (1 + (t - (n : ℝ)) ^ 2)
  let h_n : ℝ → ℂ := fun y ↦ ((w y : ℝ) : ℂ) * h y
  have hw_pos : ∀ t : ℝ, 0 < w t := fun t ↦ by dsimp [w]; positivity
  have hw_le1 : ∀ t : ℝ, w t ≤ 1 := fun t ↦ by
    dsimp [w]; rw [div_le_one (by positivity)]; nlinarith
  have hw_int : (∫ y : ℝ, w y) = Real.pi := by
    have hshift := integral_sub_right_eq_self (μ := volume) (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (n : ℝ)
    simp_rw [w, one_div]
    rw [hshift, integral_univ_inv_one_add_sq]
  have h_n_meas : AEStronglyMeasurable h_n volume :=
    (Complex.continuous_ofReal.comp
      (continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
        fun x ↦ ne_of_gt (by positivity : 0 < 1 + (x - (n : ℝ)) ^ 2))).aestronglyMeasurable.mul
      hh.aestronglyMeasurable
  have h_n_memTop : MemLp h_n ⊤ volume := by
    refine hh.mono h_n_meas (.of_forall fun y ↦ ?_)
    dsimp [h_n]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_pos y).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw_le1 y)
  have h_n_mem2 : MemLp h_n 2 volume ∧
      eLpNorm h_n 2 volume ^ (2 : ℝ) ≤
        ENNReal.ofReal (Real.pi * (eLpNorm h ⊤ volume).toReal ^ 2) := by
    have hsq_le : (∫⁻ y : ℝ, ‖h_n y‖ₑ ^ (2 : ℝ)) ≤
        ENNReal.ofReal (Real.pi * (eLpNorm h ⊤ volume).toReal ^ 2) := by
      have hae : ∀ᵐ y ∂volume, ‖h_n y‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (w y * (eLpNorm h ⊤ volume).toReal ^ 2) := by
        filter_upwards [ae_le_eLpNormEssSup (f := h) (μ := volume)] with y hy
        have hle_h : ‖h y‖ ≤ (eLpNorm h ⊤ volume).toReal := by
          have hne : eLpNorm h ⊤ volume ≠ ⊤ := hh.eLpNorm_lt_top.ne
          rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hne, ← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm,
            eLpNorm_exponent_top]
          · exact hy
          · exact hh.aestronglyMeasurable
        rw [← eNorm_norm (h_n y), Real.eNorm_eq_ofReal (norm_nonneg _), ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp [h_n]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_pos y).le, mul_pow]
        have hwsq : (w y) ^ 2 ≤ w y := by nlinarith [hw_pos y, hw_le1 y]
        calc (w y) ^ 2 * ‖h y‖ ^ 2 ≤ w y * ‖h y‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hwsq (sq_nonneg _)
          _ ≤ w y * (eLpNorm h ⊤ volume).toReal ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle_h 2) (hw_pos y).le
      have hint_w : Integrable w volume := by
        have h1 : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) volume := integrable_inv_one_add_sq
        simpa only [w, one_div] using h1.comp_sub_right (n : ℝ)
      calc (∫⁻ y : ℝ, ‖h_n y‖ₑ ^ (2 : ℝ))
          ≤ ∫⁻ y : ℝ, ENNReal.ofReal (w y * (eLpNorm h ⊤ volume).toReal ^ 2) :=
            lintegral_mono_ae hae
        _ = ENNReal.ofReal (∫ y : ℝ, w y * (eLpNorm h ⊤ volume).toReal ^ 2) :=
            (ofReal_integral_eq_lintegral_ofReal (hint_w.mul_const _)
              (.of_forall fun y ↦ mul_nonneg (hw_pos y).le (sq_nonneg _))).symm
        _ = ENNReal.ofReal (Real.pi * (eLpNorm h ⊤ volume).toReal ^ 2) := by
            rw [integral_mul_const, hw_int]
    have hnorm_sq : eLpNorm h_n 2 volume ^ (2 : ℝ) = ∫⁻ y : ℝ, ‖h_n y‖ₑ ^ (2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top h_n_meas]
      simp only [ENNReal.toReal_ofNat]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    have hmem : MemLp h_n 2 volume := by
      rw [memLp_iff]
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      have hinf := hnorm_sq.trans_le hsq_le
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] at hinf
      exact ENNReal.ofReal_lt_top.not_ge hinf
    exact ⟨hmem, hnorm_sq.le.trans hsq_le⟩
  let K₀ : ℕ → ℝ → ℂ := fun p₀ ↦ rescaledFreqKernel ϕ β (p₀ : ℝ)
  let K₁ : ℕ → ℝ → ℂ := fun p₀ z ↦ (z : ℂ) * K₀ p₀ z
  let K₂ : ℕ → ℝ → ℂ := fun p₀ z ↦ (z : ℂ) ^ 2 * K₀ p₀ z
  have hK₁_eq : ∀ p₀ : ℕ, K₁ p₀ = fun z ↦
      (Complex.I * (β : ℂ)) * invFourierTransformPaper (fun τ : ℝ ↦ deriv ϕ (β * τ - (p₀ : ℝ))) z :=
    fun p₀ ↦ by
      ext z
      dsimp [K₁, K₀]
      rw [rescaledFreqKernel_def]
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun τ : ℝ ↦ ϕ (β * τ - (p₀ : ℝ))) :=
        hϕ.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
      have hcs : HasCompactSupport (fun τ : ℝ ↦ ϕ (β * τ - (p₀ : ℝ))) := by
        have heq : (fun τ : ℝ ↦ ϕ (β * τ - (p₀ : ℝ))) = ϕ ∘ fun τ ↦ β * τ - (p₀ : ℝ) := rfl
        rw [heq]
        exact hϕ.hasCompactSupport.comp_homeomorph
          ((Homeomorph.mulLeft₀ β hβ).trans (Homeomorph.subRight (p₀ : ℝ)))
      rw [mul_invFourierTransformPaper_eq hcd hcs z]
      have hderiv : deriv (fun τ : ℝ ↦ ϕ (β * τ - (p₀ : ℝ))) =
          fun τ : ℝ ↦ (β : ℂ) * deriv ϕ (β * τ - (p₀ : ℝ)) := by
        ext τ
        have h1 : HasDerivAt (fun t : ℝ ↦ β * t - (p₀ : ℝ)) β τ := by
          simpa only [mul_one, sub_zero] using ((hasDerivAt_id' τ).const_mul β).sub_const (p₀ : ℝ)
        have h2 : HasDerivAt ϕ (deriv ϕ (β * τ - (p₀ : ℝ))) (β * τ - (p₀ : ℝ)) :=
          (hϕ.contDiff.differentiable (by simp) _).hasDerivAt
        have h3 := h2.scomp τ h1
        exact h3.deriv.trans Complex.real_smul
      rw [hderiv, invFourierTransformPaper_def, invFourierTransformPaper_def,
        mul_assoc Complex.I (β : ℂ), ← integral_const_mul (β : ℂ)]
      congr 1; congr 1 with τ; ring
  have hK₂_eq : ∀ p₀ : ℕ, K₂ p₀ = fun z ↦
      (-((β : ℂ) ^ 2)) *
        invFourierTransformPaper (fun τ : ℝ ↦ deriv (deriv ϕ) (β * τ - (p₀ : ℝ))) z :=
    fun p₀ ↦ by
      ext z
      dsimp [K₂, K₀]
      rw [rescaledFreqKernel_def]
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun τ : ℝ ↦ ϕ (β * τ - (p₀ : ℝ))) :=
        hϕ.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
      have hcs : HasCompactSupport (fun τ : ℝ ↦ ϕ (β * τ - (p₀ : ℝ))) := by
        have heq : (fun τ : ℝ ↦ ϕ (β * τ - (p₀ : ℝ))) = ϕ ∘ fun τ ↦ β * τ - (p₀ : ℝ) := rfl
        rw [heq]
        exact hϕ.hasCompactSupport.comp_homeomorph
          ((Homeomorph.mulLeft₀ β hβ).trans (Homeomorph.subRight (p₀ : ℝ)))
      rw [sq_mul_invFourierTransformPaper_eq hcd hcs z]
      have hderiv1 : deriv (fun τ : ℝ ↦ ϕ (β * τ - (p₀ : ℝ))) =
          fun τ : ℝ ↦ (β : ℂ) * deriv ϕ (β * τ - (p₀ : ℝ)) := by
        ext τ
        have h1 : HasDerivAt (fun t : ℝ ↦ β * t - (p₀ : ℝ)) β τ := by
          simpa only [mul_one, sub_zero] using ((hasDerivAt_id' τ).const_mul β).sub_const (p₀ : ℝ)
        have h2 := ((hϕ.contDiff.differentiable (by simp) (β * τ - (p₀ : ℝ))).hasDerivAt).scomp τ h1
        exact h2.deriv.trans Complex.real_smul
      have hderiv2 : deriv (deriv (fun τ : ℝ ↦ ϕ (β * τ - (p₀ : ℝ)))) =
          fun τ : ℝ ↦ (β : ℂ) ^ 2 * deriv (deriv ϕ) (β * τ - (p₀ : ℝ)) := by
        rw [hderiv1]
        ext τ
        have h1 : HasDerivAt (fun t : ℝ ↦ β * t - (p₀ : ℝ)) β τ := by
          simpa only [mul_one, sub_zero] using ((hasDerivAt_id' τ).const_mul β).sub_const (p₀ : ℝ)
        have h2 := ((hϕ1_cd.differentiable (by simp) (β * τ - (p₀ : ℝ))).hasDerivAt).scomp τ h1
        have h3 := h2.const_mul (β : ℂ)
        exact h3.deriv.trans (by rw [Complex.real_smul]; ring)
      rw [hderiv2, invFourierTransformPaper_def, invFourierTransformPaper_def,
        ← integral_const_mul (-((β : ℂ) ^ 2)), ← integral_neg]
      congr 1 with τ; ring
  have hK₀_int : ∀ p₀ : ℕ, Integrable (K₀ p₀) volume := fun p₀ ↦
    integrable_invFourierTransformPaper_comp_affine hϕ.contDiff hϕ.hasCompactSupport hβ (p₀ : ℝ)
  have hK₁_int : ∀ p₀ : ℕ, Integrable (K₁ p₀) volume := fun p₀ ↦ by
    rw [hK₁_eq]
    exact (integrable_invFourierTransformPaper_comp_affine hϕ1_cd hϕ1_cs hβ (p₀ : ℝ)).const_mul _
  have hK₂_int : ∀ p₀ : ℕ, Integrable (K₂ p₀) volume := fun p₀ ↦ by
    rw [hK₂_eq]
    exact (integrable_invFourierTransformPaper_comp_affine hϕ2_cd hϕ2_cs hβ (p₀ : ℝ)).const_mul _
  have hpt : ∀ (p₀ : ℕ) (u : ℝ), u ∈ Set.Ico (n : ℝ) ((n : ℝ) + 1) →
      ‖convOp h (K₀ p₀) u‖ ^ 2 ≤
        12 * (‖convOp h_n (K₀ p₀) u‖ ^ 2 + ‖convOp h_n (K₁ p₀) u‖ ^ 2 +
          ‖convOp h_n (K₂ p₀) u‖ ^ 2) := fun p₀ u hu ↦ by
    have hdecomp : ((w u : ℝ) : ℂ) * convOp h (K₀ p₀) u =
        convOp h_n (K₀ p₀) u -
          ((2 * (u - (n : ℝ)) * w u : ℝ) : ℂ) * convOp h_n (K₁ p₀) u +
          ((w u : ℝ) : ℂ) * convOp h_n (K₂ p₀) u := by
      have hint0 : Integrable (fun y : ℝ ↦ h_n y * K₀ p₀ (u - y)) volume := by
        simpa only [sub_sub_cancel] using
          (integrable_mul_convOp_of_memLp_top h_n_memTop (hK₀_int p₀) u).comp_sub_left u
      have hint1 : Integrable (fun y : ℝ ↦ h_n y * K₁ p₀ (u - y)) volume := by
        simpa only [sub_sub_cancel] using
          (integrable_mul_convOp_of_memLp_top h_n_memTop (hK₁_int p₀) u).comp_sub_left u
      have hint2 : Integrable (fun y : ℝ ↦ h_n y * K₂ p₀ (u - y)) volume := by
        simpa only [sub_sub_cancel] using
          (integrable_mul_convOp_of_memLp_top h_n_memTop (hK₂_int p₀) u).comp_sub_left u
      rw [convOp_eq_integral_mul_sub h (K₀ p₀) u, convOp_eq_integral_mul_sub h_n (K₀ p₀) u,
        convOp_eq_integral_mul_sub h_n (K₁ p₀) u, convOp_eq_integral_mul_sub h_n (K₂ p₀) u,
        ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      have hsub1 : (∫ y : ℝ, h_n y * K₀ p₀ (u - y)) -
            (∫ y : ℝ, ((2 * (u - (n : ℝ)) * w u : ℝ) : ℂ) * (h_n y * K₁ p₀ (u - y))) =
          ∫ y : ℝ, (h_n y * K₀ p₀ (u - y) -
            ((2 * (u - (n : ℝ)) * w u : ℝ) : ℂ) * (h_n y * K₁ p₀ (u - y))) :=
        (integral_sub hint0 (hint1.const_mul _)).symm
      have hadd2 : (∫ y : ℝ, (h_n y * K₀ p₀ (u - y) -
              ((2 * (u - (n : ℝ)) * w u : ℝ) : ℂ) * (h_n y * K₁ p₀ (u - y)))) +
            (∫ y : ℝ, ((w u : ℝ) : ℂ) * (h_n y * K₂ p₀ (u - y))) =
          ∫ y : ℝ, (h_n y * K₀ p₀ (u - y) -
            ((2 * (u - (n : ℝ)) * w u : ℝ) : ℂ) * (h_n y * K₁ p₀ (u - y)) +
            ((w u : ℝ) : ℂ) * (h_n y * K₂ p₀ (u - y))) :=
        (integral_add (hint0.sub (hint1.const_mul _)) (hint2.const_mul _)).symm
      rw [hsub1, hadd2]
      congr 1 with y
      have hcw := congrArg (fun r : ℝ ↦ (r : ℂ)) (cauchy_weight_decomp u y (n : ℝ))
      dsimp [w, h_n, K₁, K₂]
      push_cast at hcw ⊢
      have hmul := congrArg (· * (h y * K₀ p₀ (u - y))) hcw
      linear_combination hmul
    have hw_ge : (1 : ℝ) / 2 ≤ w u := by
      dsimp [w]
      have h1 : 0 ≤ u - (n : ℝ) := sub_nonneg.mpr hu.1
      have h2 : u - (n : ℝ) ≤ 1 := by linarith [hu.2]
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hnorm_w : ‖convOp h (K₀ p₀) u‖ ≤
        2 * (‖convOp h_n (K₀ p₀) u‖ + ‖convOp h_n (K₁ p₀) u‖ + ‖convOp h_n (K₂ p₀) u‖) := by
      have h1 : (1 : ℝ) / 2 * ‖convOp h (K₀ p₀) u‖ ≤ ‖((w u : ℝ) : ℂ) * convOp h (K₀ p₀) u‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_pos u).le]
        exact mul_le_mul_of_nonneg_right hw_ge (norm_nonneg _)
      have h2 : ‖((w u : ℝ) : ℂ) * convOp h (K₀ p₀) u‖ ≤
          ‖convOp h_n (K₀ p₀) u‖ + ‖convOp h_n (K₁ p₀) u‖ + ‖convOp h_n (K₂ p₀) u‖ := by
        rw [hdecomp]
        refine (norm_add_le _ _).trans ?_
        refine add_le_add ((norm_sub_le _ _).trans ?_) ?_
        · refine add_le_add le_rfl ?_
          rw [norm_mul, Complex.norm_real]
          have hle1 : |2 * (u - (n : ℝ)) * w u| ≤ 1 := by
            have := abs_two_mul_div_one_add_sq_le_one (u - (n : ℝ))
            simpa only [w, mul_one_div] using this
          exact mul_le_of_le_one_left (norm_nonneg _) hle1
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_pos u).le]
          exact mul_le_of_le_one_left (norm_nonneg _) (hw_le1 u)
      linarith
    have hsq3 : ∀ a b c : ℝ, (2 * (a + b + c)) ^ 2 ≤ 12 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c ↦ by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    calc ‖convOp h (K₀ p₀) u‖ ^ 2
        ≤ (2 * (‖convOp h_n (K₀ p₀) u‖ + ‖convOp h_n (K₁ p₀) u‖ +
            ‖convOp h_n (K₂ p₀) u‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_w 2
      _ ≤ 12 * (‖convOp h_n (K₀ p₀) u‖ ^ 2 + ‖convOp h_n (K₁ p₀) u‖ ^ 2 +
            ‖convOp h_n (K₂ p₀) u‖ ^ 2) := hsq3 _ _ _
  have hL2_toReal : ∀ {F : ℝ → ℂ}, MemLp F 2 volume →
      (∫ u : ℝ, ‖F u‖ ^ 2) = (eLpNorm F 2 volume ^ (2 : ℝ)).toReal := fun {F} hF ↦ by
    have hint : Integrable (fun u : ℝ ↦ ‖F u‖ ^ 2) volume := hF.norm.integrable_sq
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hF.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
      ← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
    congr 1
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun u ↦ ?_
    rw [← eNorm_norm (F u), Real.eNorm_eq_ofReal (norm_nonneg _), ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
  have hpiece : ∀ p₀ ∈ dyadicIndexSet m,
      (∫ u in Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖convOp h (K₀ p₀) u‖ ^ 2) ≤
        12 * ((eLpNorm (convOp h_n (K₀ p₀)) 2 volume ^ (2 : ℝ)).toReal +
          (eLpNorm (convOp h_n (K₁ p₀)) 2 volume ^ (2 : ℝ)).toReal +
          (eLpNorm (convOp h_n (K₂ p₀)) 2 volume ^ (2 : ℝ)).toReal) := fun p₀ _ ↦ by
    have h0_mem := memLp_convOp_two h_n_mem2.1 (hK₀_int p₀)
    have h1_mem := memLp_convOp_two h_n_mem2.1 (hK₁_int p₀)
    have h2_mem := memLp_convOp_two h_n_mem2.1 (hK₂_int p₀)
    have hK0_bd_Ico : IntegrableOn (fun u : ℝ ↦ ‖convOp h (K₀ p₀) u‖ ^ 2)
        (Set.Ico (n : ℝ) ((n : ℝ) + 1)) volume := by
      have hmeas := (aestronglyMeasurable_convOp_of_memLp_top hh (hK₀_int p₀)).norm.pow 2
      refine Integrable.mono'
        (integrableOn_const (C := ((∫ y : ℝ, ‖K₀ p₀ y‖) * (eLpNorm h ⊤ volume).toReal) ^ 2)
          (hs := measure_Ico_lt_top.ne))
        hmeas.restrict (.of_forall fun u ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_convOp_le_of_memLp_top hh (hK₀_int p₀) u) 2
    have hrhs_int : Integrable (fun u : ℝ ↦
        12 * (‖convOp h_n (K₀ p₀) u‖ ^ 2 + ‖convOp h_n (K₁ p₀) u‖ ^ 2 +
          ‖convOp h_n (K₂ p₀) u‖ ^ 2)) volume :=
      ((h0_mem.norm.integrable_sq.add h1_mem.norm.integrable_sq).add
        h2_mem.norm.integrable_sq).const_mul 12
    calc (∫ u in Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖convOp h (K₀ p₀) u‖ ^ 2)
        ≤ ∫ u in Set.Ico (n : ℝ) ((n : ℝ) + 1),
            12 * (‖convOp h_n (K₀ p₀) u‖ ^ 2 + ‖convOp h_n (K₁ p₀) u‖ ^ 2 +
              ‖convOp h_n (K₂ p₀) u‖ ^ 2) :=
          setIntegral_mono_on hK0_bd_Ico hrhs_int.integrableOn measurableSet_Ico
            fun u hu ↦ hpt p₀ u hu
      _ ≤ ∫ u : ℝ, 12 * (‖convOp h_n (K₀ p₀) u‖ ^ 2 + ‖convOp h_n (K₁ p₀) u‖ ^ 2 +
            ‖convOp h_n (K₂ p₀) u‖ ^ 2) :=
          setIntegral_le_integral hrhs_int (.of_forall fun _ ↦ by positivity)
      _ = 12 * ((∫ u : ℝ, ‖convOp h_n (K₀ p₀) u‖ ^ 2) +
            (∫ u : ℝ, ‖convOp h_n (K₁ p₀) u‖ ^ 2) +
            (∫ u : ℝ, ‖convOp h_n (K₂ p₀) u‖ ^ 2)) := by
          rw [integral_const_mul]
          congr 1
          have hadd1 : (∫ u : ℝ, (‖convOp h_n (K₀ p₀) u‖ ^ 2 + ‖convOp h_n (K₁ p₀) u‖ ^ 2) +
                ‖convOp h_n (K₂ p₀) u‖ ^ 2) =
              (∫ u : ℝ, ‖convOp h_n (K₀ p₀) u‖ ^ 2 + ‖convOp h_n (K₁ p₀) u‖ ^ 2) +
                (∫ u : ℝ, ‖convOp h_n (K₂ p₀) u‖ ^ 2) :=
            integral_add (h0_mem.norm.integrable_sq.add h1_mem.norm.integrable_sq)
              h2_mem.norm.integrable_sq
          rw [hadd1, integral_add h0_mem.norm.integrable_sq h1_mem.norm.integrable_sq]
      _ = 12 * ((eLpNorm (convOp h_n (K₀ p₀)) 2 volume ^ (2 : ℝ)).toReal +
            (eLpNorm (convOp h_n (K₁ p₀)) 2 volume ^ (2 : ℝ)).toReal +
            (eLpNorm (convOp h_n (K₂ p₀)) 2 volume ^ (2 : ℝ)).toReal) := by
          rw [hL2_toReal h0_mem, hL2_toReal h1_mem, hL2_toReal h2_mem]
  have hsum_K : ∀ (K : ℕ → ℝ → ℂ) (B : ℝ), 0 ≤ B →
      (∀ p₀ ∈ dyadicIndexSet m, Integrable (K p₀) volume) →
      (∀ ξ : ℝ, (∑ p₀ ∈ dyadicIndexSet m, ‖fourierTransformPaper (K p₀) ξ‖ ^ 2) ≤ B) →
      (∑ p₀ ∈ dyadicIndexSet m, (eLpNorm (convOp h_n (K p₀)) 2 volume ^ (2 : ℝ)).toReal) ≤
        B * (Real.pi * (eLpNorm h ⊤ volume).toReal ^ 2) := by
    intro K B hB_nn hKi hbd
    have h1 := sum_eLpNorm_convOp_sq_le h_n_mem2.1 hKi hbd
    have h2 : ENNReal.ofReal B * eLpNorm h_n 2 volume ^ (2 : ℝ) ≤
        ENNReal.ofReal (B * (Real.pi * (eLpNorm h ⊤ volume).toReal ^ 2)) := by
      rw [ENNReal.ofReal_mul hB_nn]
      gcongr
      exact h_n_mem2.2
    have hfin_term : ∀ p₀ ∈ dyadicIndexSet m,
        eLpNorm (convOp h_n (K p₀)) 2 volume ^ (2 : ℝ) ≠ ⊤ := fun p₀ hp₀ ↦
      ENNReal.rpow_ne_top_of_nonneg zero_le_two
        (memLp_convOp_two h_n_mem2.1 (hKi p₀ hp₀)).eLpNorm_lt_top.ne
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h1.trans h2)
    rw [ENNReal.toReal_sum hfin_term, ENNReal.toReal_ofReal (by positivity)] at hto
    exact hto
  have hsum0 : (∑ p₀ ∈ dyadicIndexSet m,
        (eLpNorm (convOp h_n (K₀ p₀)) 2 volume ^ (2 : ℝ)).toReal) ≤
      B₀ * (Real.pi * (eLpNorm h ⊤ volume).toReal ^ 2) := by
    refine hsum_K K₀ B₀ (by dsimp [B₀]; positivity) (fun p₀ _ ↦ hK₀_int p₀) fun ξ ↦ ?_
    let t := (dyadicIndexSet m).filter fun p₀ : ℕ ↦ |β * ξ - (p₀ : ℝ)| ≤ 10
    have hsub : (∑ p₀ ∈ dyadicIndexSet m, ‖fourierTransformPaper (K₀ p₀) ξ‖ ^ 2) =
        ∑ p₀ ∈ t, ‖fourierTransformPaper (K₀ p₀) ξ‖ ^ 2 := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p₀ hp₀ hnot ↦ ?_
      dsimp [K₀]
      rw [rescaledFreqKernel_def, fourierTransformPaper_invFourierTransformPaper_comp_affine
        hϕ.contDiff hϕ.hasCompactSupport hβ (p₀ : ℝ) ξ]
      have hgt : 10 < |β * ξ - (p₀ : ℝ)| := by
        by_contra hle; push Not at hle; exact hnot (Finset.mem_filter.mpr ⟨hp₀, hle⟩)
      have hnotA : β * ξ - (p₀ : ℝ) ∉ frequencyAnnulus := fun hA ↦ by linarith [hA.2]
      rw [hϕ.apply_eq_zero_of_notMem hnotA, mul_zero, norm_zero, zero_pow two_ne_zero]
    rw [hsub]
    calc (∑ p₀ ∈ t, ‖fourierTransformPaper (K₀ p₀) ξ‖ ^ 2)
        ≤ ∑ _p₀ ∈ t, (2 * Real.pi * M₀) ^ 2 := by
          refine Finset.sum_le_sum fun p₀ _ ↦ ?_
          dsimp [K₀]
          rw [rescaledFreqKernel_def, fourierTransformPaper_invFourierTransformPaper_comp_affine
            hϕ.contDiff hϕ.hasCompactSupport hβ (p₀ : ℝ) ξ, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (hM₀ _) (by positivity)) 2
      _ = (t.card : ℝ) * (2 * Real.pi * M₀) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ B₀ := by
          dsimp [B₀]
          gcongr
          exact_mod_cast card_filter_abs_sub_le_ten (dyadicIndexSet m) (β * ξ)
  have hsum1 : (∑ p₀ ∈ dyadicIndexSet m,
        (eLpNorm (convOp h_n (K₁ p₀)) 2 volume ^ (2 : ℝ)).toReal) ≤
      B₁ * (Real.pi * (eLpNorm h ⊤ volume).toReal ^ 2) := by
    refine hsum_K K₁ B₁ (by dsimp [B₁]; positivity) (fun p₀ _ ↦ hK₁_int p₀) fun ξ ↦ ?_
    let t := (dyadicIndexSet m).filter fun p₀ : ℕ ↦ |β * ξ - (p₀ : ℝ)| ≤ 10
    have hft1 : ∀ p₀ : ℕ, fourierTransformPaper (K₁ p₀) ξ =
        Complex.I * (β : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * deriv ϕ (β * ξ - (p₀ : ℝ)) := fun p₀ ↦ by
      rw [hK₁_eq p₀, fourierTransformPaper_def,
        mul_assoc (Complex.I * (β : ℂ)) ((2 * Real.pi : ℝ) : ℂ),
        ← fourierTransformPaper_invFourierTransformPaper_comp_affine
          hϕ1_cd hϕ1_cs hβ (p₀ : ℝ) ξ,
        fourierTransformPaper_def, ← integral_const_mul (Complex.I * (β : ℂ))]
      congr 1 with x; ring
    have hsub : (∑ p₀ ∈ dyadicIndexSet m, ‖fourierTransformPaper (K₁ p₀) ξ‖ ^ 2) =
        ∑ p₀ ∈ t, ‖fourierTransformPaper (K₁ p₀) ξ‖ ^ 2 := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p₀ hp₀ hnot ↦ ?_
      rw [hft1 p₀]
      have hgt : 10 < |β * ξ - (p₀ : ℝ)| := by
        by_contra hle; push Not at hle; exact hnot (Finset.mem_filter.mpr ⟨hp₀, hle⟩)
      rw [deriv_eq_zero_of_ten_lt_of_isWavePacketCutoff hϕ hgt, mul_zero, norm_zero,
        zero_pow two_ne_zero]
    rw [hsub]
    calc (∑ p₀ ∈ t, ‖fourierTransformPaper (K₁ p₀) ξ‖ ^ 2)
        ≤ ∑ _p₀ ∈ t, (2 * Real.pi * 60 * M₁) ^ 2 := by
          refine Finset.sum_le_sum fun p₀ _ ↦ ?_
          rw [hft1 p₀, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have hbd : |β| * (2 * Real.pi) * ‖deriv ϕ (β * ξ - (p₀ : ℝ))‖ ≤
              2 * Real.pi * 60 * M₁ := by
            calc |β| * (2 * Real.pi) * ‖deriv ϕ (β * ξ - (p₀ : ℝ))‖
                ≤ 60 * (2 * Real.pi) * M₁ := by gcongr; exact hM₁ _
              _ = 2 * Real.pi * 60 * M₁ := by ring
          exact pow_le_pow_left₀ (by positivity) hbd 2
      _ = (t.card : ℝ) * (2 * Real.pi * 60 * M₁) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ B₁ := by
          dsimp [B₁]
          gcongr
          exact_mod_cast card_filter_abs_sub_le_ten (dyadicIndexSet m) (β * ξ)
  have hsum2 : (∑ p₀ ∈ dyadicIndexSet m,
        (eLpNorm (convOp h_n (K₂ p₀)) 2 volume ^ (2 : ℝ)).toReal) ≤
      B₂ * (Real.pi * (eLpNorm h ⊤ volume).toReal ^ 2) := by
    refine hsum_K K₂ B₂ (by dsimp [B₂]; positivity) (fun p₀ _ ↦ hK₂_int p₀) fun ξ ↦ ?_
    let t := (dyadicIndexSet m).filter fun p₀ : ℕ ↦ |β * ξ - (p₀ : ℝ)| ≤ 10
    have hft2 : ∀ p₀ : ℕ, fourierTransformPaper (K₂ p₀) ξ =
        -((β : ℂ) ^ 2) * ((2 * Real.pi : ℝ) : ℂ) * deriv (deriv ϕ) (β * ξ - (p₀ : ℝ)) := fun p₀ ↦ by
      rw [hK₂_eq p₀, fourierTransformPaper_def,
        mul_assoc (-((β : ℂ) ^ 2)) ((2 * Real.pi : ℝ) : ℂ),
        ← fourierTransformPaper_invFourierTransformPaper_comp_affine
          hϕ2_cd hϕ2_cs hβ (p₀ : ℝ) ξ,
        fourierTransformPaper_def, ← integral_const_mul (-((β : ℂ) ^ 2))]
      congr 1 with x; ring
    have hsub : (∑ p₀ ∈ dyadicIndexSet m, ‖fourierTransformPaper (K₂ p₀) ξ‖ ^ 2) =
        ∑ p₀ ∈ t, ‖fourierTransformPaper (K₂ p₀) ξ‖ ^ 2 := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p₀ hp₀ hnot ↦ ?_
      rw [hft2 p₀]
      have hgt : 10 < |β * ξ - (p₀ : ℝ)| := by
        by_contra hle; push Not at hle; exact hnot (Finset.mem_filter.mpr ⟨hp₀, hle⟩)
      rw [deriv_deriv_eq_zero_of_ten_lt_of_isWavePacketCutoff hϕ hgt, mul_zero, norm_zero,
        zero_pow two_ne_zero]
    rw [hsub]
    calc (∑ p₀ ∈ t, ‖fourierTransformPaper (K₂ p₀) ξ‖ ^ 2)
        ≤ ∑ _p₀ ∈ t, (2 * Real.pi * 3600 * M₂) ^ 2 := by
          refine Finset.sum_le_sum fun p₀ _ ↦ ?_
          rw [hft2 p₀, norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have hβsq : |β| ^ 2 ≤ 3600 := by
            calc |β| ^ 2 ≤ 60 ^ 2 := pow_le_pow_left₀ (abs_nonneg β) hβ60 2
              _ = 3600 := by norm_num
          have hbd : |β| ^ 2 * (2 * Real.pi) * ‖deriv (deriv ϕ) (β * ξ - (p₀ : ℝ))‖ ≤
              2 * Real.pi * 3600 * M₂ := by
            calc |β| ^ 2 * (2 * Real.pi) * ‖deriv (deriv ϕ) (β * ξ - (p₀ : ℝ))‖
                ≤ 3600 * (2 * Real.pi) * M₂ := by gcongr; exact hM₂ _
              _ = 2 * Real.pi * 3600 * M₂ := by ring
          exact pow_le_pow_left₀ (by positivity) hbd 2
      _ = (t.card : ℝ) * (2 * Real.pi * 3600 * M₂) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ B₂ := by
          dsimp [B₂]
          gcongr
          exact_mod_cast card_filter_abs_sub_le_ten (dyadicIndexSet m) (β * ξ)
  calc (∑ p₀ ∈ dyadicIndexSet m,
          ∫ u in Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖convOp h (K₀ p₀) u‖ ^ 2)
      ≤ ∑ p₀ ∈ dyadicIndexSet m,
          12 * ((eLpNorm (convOp h_n (K₀ p₀)) 2 volume ^ (2 : ℝ)).toReal +
            (eLpNorm (convOp h_n (K₁ p₀)) 2 volume ^ (2 : ℝ)).toReal +
            (eLpNorm (convOp h_n (K₂ p₀)) 2 volume ^ (2 : ℝ)).toReal) :=
        Finset.sum_le_sum hpiece
    _ = 12 * ((∑ p₀ ∈ dyadicIndexSet m,
              (eLpNorm (convOp h_n (K₀ p₀)) 2 volume ^ (2 : ℝ)).toReal) +
            (∑ p₀ ∈ dyadicIndexSet m,
              (eLpNorm (convOp h_n (K₁ p₀)) 2 volume ^ (2 : ℝ)).toReal) +
            (∑ p₀ ∈ dyadicIndexSet m,
              (eLpNorm (convOp h_n (K₂ p₀)) 2 volume ^ (2 : ℝ)).toReal)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 12 * (B₀ * (Real.pi * (eLpNorm h ⊤ volume).toReal ^ 2) +
            B₁ * (Real.pi * (eLpNorm h ⊤ volume).toReal ^ 2) +
            B₂ * (Real.pi * (eLpNorm h ⊤ volume).toReal ^ 2)) := by
        linarith
    _ = C * (eLpNorm h ⊤ volume).toReal ^ 2 := by dsimp [C]; ring

end LocalUnitIntervalOrthogonality

end PaperLib.MeasureTheory
