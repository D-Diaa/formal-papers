module

public import PaperLib.Analysis.HarmonicAnalysis.CurvedBilinearHilbert.WavePacket
public import PaperLib.Analysis.Fourier.BochnerPlancherel

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fourier Multipliers, Plancherel Orthogonality, and Local $L^2$ Bounds for Wave Packets

Unconditional harmonic-analysis infrastructure under standard Lean axioms supporting the proof of
Victor Lie's midpoint $L^2$ exponential decay theorem (`lie_midpoint_l2_decay`).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace

namespace PaperLib.MeasureTheory

section PaperFourierBridge

private lemma inv_sqrt_two_pi_eq :
    (2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) = (Real.sqrt (2 * Real.pi))⁻¹ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  simp only [Module.finrank_self, Nat.cast_one]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpi.le]
  congr 1; ring

/-- Exact scaling relation between `fourierTransformPaper` and `bochnerFourier` on `ℝ`. -/
theorem fourierTransformPaper_eq_sqrt_two_pi_mul_bochnerFourier (f : ℝ → ℂ) (ξ : ℝ) :
    fourierTransformPaper f ξ = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * bochnerFourier f ξ := by
  rw [fourierTransformPaper_def, bochnerFourier_def, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, inv_sqrt_two_pi_eq,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', Complex.ofReal_one, one_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm (f x)]
  congr 2; push_cast; ring

/-- Exact scaling relation between `invFourierTransformPaper` and `bochnerFourierInv` on `ℝ`. -/
theorem invFourierTransformPaper_eq_sqrt_two_pi_mul_bochnerFourierInv (m : ℝ → ℂ) (x : ℝ) :
    invFourierTransformPaper m x =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * bochnerFourierInv m x := by
  rw [invFourierTransformPaper_def, bochnerFourierInv_def, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, inv_sqrt_two_pi_eq,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', Complex.ofReal_one, one_mul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm (m ξ)]
  congr 2; push_cast; ring

/-- Exact expression of `invFourierTransformPaper` on a Schwartz function via `𝓕⁻`. -/
theorem invFourierTransformPaper_schwartz_eq (φ : SchwartzMap ℝ ℂ) (x : ℝ) :
    invFourierTransformPaper φ x =
      (FourierTransform.fourierInv φ : ℝ → ℂ) ((2 * Real.pi)⁻¹ * x) := by
  rw [invFourierTransformPaper_eq_sqrt_two_pi_mul_bochnerFourierInv,
    bochnerFourierInv_eq_smul_fourierInv, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    inv_sqrt_two_pi_eq, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne',
    Complex.ofReal_one, one_mul, SchwartzMap.fourierInv_coe]
  rfl

/-- `invFourierTransformPaper` of a Schwartz function is integrable. -/
theorem integrable_invFourierTransformPaper_schwartz (φ : SchwartzMap ℝ ℂ) :
    Integrable (invFourierTransformPaper φ) volume := by
  have h1 : Integrable (fun x : ℝ ↦ (FourierTransform.fourierInv φ : ℝ → ℂ) ((2 * Real.pi)⁻¹ * x))
      volume :=
    (FourierTransform.fourierInv φ).integrable.comp_mul_left' (by positivity)
  simpa only [← invFourierTransformPaper_schwartz_eq] using h1

/-- `invFourierTransformPaper` of a Schwartz function belongs to `L²`. -/
theorem memLp_invFourierTransformPaper_schwartz (φ : SchwartzMap ℝ ℂ) :
    MemLp (invFourierTransformPaper φ) 2 volume := by
  have h1 : MemLp (fun x : ℝ ↦ (FourierTransform.fourierInv φ : ℝ → ℂ) ((2 * Real.pi)⁻¹ * x))
      2 volume := by
    rw [memLp_iff]
    have hsm := eLpNorm_comp_smul_two (g := (FourierTransform.fourierInv φ : ℝ → ℂ))
      ((FourierTransform.fourierInv φ).memLp 2 volume).aestronglyMeasurable
      (c := (2 * Real.pi)⁻¹) (by positivity)
    simp only [smul_eq_mul] at hsm
    rw [hsm]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((FourierTransform.fourierInv φ).memLp 2 volume).eLpNorm_lt_top
  simpa only [← invFourierTransformPaper_schwartz_eq] using h1

/-- `invFourierTransformPaper` of a Schwartz function is continuous. -/
theorem continuous_invFourierTransformPaper_schwartz (φ : SchwartzMap ℝ ℂ) :
    Continuous (invFourierTransformPaper φ) := by
  have h1 : Continuous
      (fun x : ℝ ↦ (FourierTransform.fourierInv φ : ℝ → ℂ) ((2 * Real.pi)⁻¹ * x)) :=
    (FourierTransform.fourierInv φ).continuous.comp (continuous_const.mul continuous_id)
  simpa only [← invFourierTransformPaper_schwartz_eq] using h1

/-- Pointwise Fourier inversion for `fourierTransformPaper ∘ invFourierTransformPaper` on Schwartz
functions: `fourierTransformPaper (invFourierTransformPaper φ) ξ = 2π * φ ξ`. -/
theorem fourierTransformPaper_invFourierTransformPaper_schwartz (φ : SchwartzMap ℝ ℂ) (ξ : ℝ) :
    fourierTransformPaper (invFourierTransformPaper φ) ξ = ((2 * Real.pi : ℝ) : ℂ) * φ ξ := by
  rw [fourierTransformPaper_eq_sqrt_two_pi_mul_bochnerFourier]
  have hfn : invFourierTransformPaper φ =
      fun x : ℝ ↦ ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * bochnerFourier (φ : ℝ → ℂ) (-x) := by
    ext x
    rw [invFourierTransformPaper_eq_sqrt_two_pi_mul_bochnerFourierInv,
      bochnerFourierInv_eq_bochnerFourier_neg]
  rw [hfn, bochnerFourier_def]
  have hpull :
      ∫ x : ℝ, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) •
          (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * bochnerFourier (φ : ℝ → ℂ) (-x)) =
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          ∫ x : ℝ, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • bochnerFourier (φ : ℝ → ℂ) (-x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul]; ring
  rw [hpull]
  have hinv := Lp.bochnerFourier_bochnerFourier_neg_schwartz φ ξ
  rw [bochnerFourier_def] at hinv
  calc ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        (((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
          (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
            ∫ x : ℝ, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) •
              bochnerFourier (φ : ℝ → ℂ) (-x)))
      = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          (((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
            ∫ x : ℝ, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) •
              bochnerFourier (φ : ℝ → ℂ) (-x)) := by
          simp only [Complex.real_smul]; ring
    _ = ((2 * Real.pi : ℝ) : ℂ) * φ ξ := by
          rw [hinv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]

/-- For any $m \in C_c^\infty(\mathbb{R}, \mathbb{C})$, `invFourierTransformPaper m` is
integrable. -/
theorem integrable_invFourierTransformPaper_of_contDiff_hasCompactSupport {m : ℝ → ℂ}
    (hm : ContDiff ℝ (⊤ : ℕ∞) m) (hcs : HasCompactSupport m) :
    Integrable (invFourierTransformPaper m) volume :=
  integrable_invFourierTransformPaper_schwartz (hcs.toSchwartzMap hm)

/-- For any $m \in C_c^\infty(\mathbb{R}, \mathbb{C})$, `invFourierTransformPaper m` belongs to
`L²`. -/
theorem memLp_invFourierTransformPaper_of_contDiff_hasCompactSupport {m : ℝ → ℂ}
    (hm : ContDiff ℝ (⊤ : ℕ∞) m) (hcs : HasCompactSupport m) :
    MemLp (invFourierTransformPaper m) 2 volume :=
  memLp_invFourierTransformPaper_schwartz (hcs.toSchwartzMap hm)

/-- For any $m \in C_c^\infty(\mathbb{R}, \mathbb{C})$, `invFourierTransformPaper m` is
continuous. -/
theorem continuous_invFourierTransformPaper_of_contDiff_hasCompactSupport {m : ℝ → ℂ}
    (hm : ContDiff ℝ (⊤ : ℕ∞) m) (hcs : HasCompactSupport m) :
    Continuous (invFourierTransformPaper m) :=
  continuous_invFourierTransformPaper_schwartz (hcs.toSchwartzMap hm)

/-- Pointwise Fourier inversion for $m \in C_c^\infty(\mathbb{R}, \mathbb{C})$. -/
theorem fourierTransformPaper_invFourierTransformPaper_of_contDiff_hasCompactSupport {m : ℝ → ℂ}
    (hm : ContDiff ℝ (⊤ : ℕ∞) m) (hcs : HasCompactSupport m) (ξ : ℝ) :
    fourierTransformPaper (invFourierTransformPaper m) ξ = ((2 * Real.pi : ℝ) : ℂ) * m ξ :=
  fourierTransformPaper_invFourierTransformPaper_schwartz (hcs.toSchwartzMap hm) ξ

/-- Reflection of `invFourierTransformPaper`: `invFourierTransformPaper m (-x)` equals
`invFourierTransformPaper (fun ξ ↦ m (-ξ)) x`. -/
theorem invFourierTransformPaper_neg_arg (m : ℝ → ℂ) (x : ℝ) :
    invFourierTransformPaper m (-x) = invFourierTransformPaper (fun ξ ↦ m (-ξ)) x := by
  rw [invFourierTransformPaper_def, invFourierTransformPaper_def,
    ← integral_neg_eq_self (fun ξ : ℝ ↦ m (-ξ) * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)))
      volume]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [neg_neg]
  congr 2; push_cast; ring

/-- Integration-by-parts moment identity: for $m \in C_c^\infty(\mathbb{R}, \mathbb{C})$,
$z \check{m}(z) = i (m')^\vee(z)$. -/
theorem mul_invFourierTransformPaper_eq {m : ℝ → ℂ}
    (hm : ContDiff ℝ (⊤ : ℕ∞) m) (hcs : HasCompactSupport m) (z : ℝ) :
    (z : ℂ) * invFourierTransformPaper m z = Complex.I * invFourierTransformPaper (deriv m) z := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hcs.isBounded
  let K : ℝ := max M 0 + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hK_van : ∀ ξ : ℝ, K ≤ |ξ| → m ξ = 0 := fun ξ hξ ↦ by
    by_contra hne
    have hle := hM ξ (subset_tsupport m hne)
    rw [Real.norm_eq_abs] at hle
    dsimp [K] at hξ
    linarith [le_max_left M 0]
  have hK_deriv_van : ∀ ξ : ℝ, K ≤ |ξ| → deriv m ξ = 0 := fun ξ hξ ↦ by
    by_contra hne
    have hmem : ξ ∈ tsupport m := tsupport_deriv_subset (subset_tsupport (deriv m) hne)
    have hle := hM ξ hmem
    rw [Real.norm_eq_abs] at hle
    dsimp [K] at hξ
    linarith [le_max_left M 0]
  have hint_m : invFourierTransformPaper m z =
      ∫ ξ in (-K)..K, m ξ * Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)) := by
    rw [invFourierTransformPaper_def, intervalIntegral.integral_of_le (by linarith),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro ξ hξ
    have habs : K ≤ |ξ| := by
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hξ
      rcases hξ with hle | hgt
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [hK_van ξ habs]
  have hint_dm : invFourierTransformPaper (deriv m) z =
      ∫ ξ in (-K)..K, deriv m ξ * Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)) := by
    rw [invFourierTransformPaper_def, intervalIntegral.integral_of_le (by linarith),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro ξ hξ
    have habs : K ≤ |ξ| := by
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hξ
      rcases hξ with hle | hgt
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [hK_deriv_van ξ habs]
  rw [hint_m, hint_dm]
  have he_deriv : ∀ ξ : ℝ, HasDerivAt
      (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (z : ℂ)))
      (Complex.I * (z : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ))) ξ := fun ξ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ) * (z : ℂ)) (Complex.I * (z : ℂ)) ξ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 ξ := Complex.ofRealCLM.hasDerivAt
      have h2 := (h1.const_mul Complex.I).mul_const (z : ℂ)
      simpa only [mul_one] using h2
    simpa only [mul_comm (Complex.exp _)] using hlin.cexp
  have hm_deriv : ∀ ξ : ℝ, HasDerivAt m (deriv m ξ) ξ :=
    fun ξ ↦ (hm.differentiable (by simp) ξ).hasDerivAt
  have hcont_dm : Continuous (deriv m) := hm.continuous_deriv (by simp)
  have hcont_e : Continuous (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (z : ℂ))) :=
    Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun ξ _ ↦ hm_deriv ξ) (fun ξ _ ↦ he_deriv ξ)
    (hcont_dm.intervalIntegrable (-K) K)
    ((continuous_const.mul hcont_e).intervalIntegrable (-K) K)
  have hm_K : m K = 0 := hK_van K (by rw [abs_of_pos hK_pos])
  have hm_negK : m (-K) = 0 := hK_van (-K) (by rw [abs_neg, abs_of_pos hK_pos])
  simp only [hm_K, hm_negK, zero_mul, sub_self] at hibp
  have hmul_lhs :
      ∫ ξ in (-K)..K, m ξ * (Complex.I * (z : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ))) =
        Complex.I * (z : ℂ) *
          ∫ ξ in (-K)..K, m ξ * Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun ξ _ ↦ by ring
  rw [hmul_lhs, zero_sub] at hibp
  have hcancel := congrArg (Complex.I * ·) hibp
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination -hcancel + (z : ℂ) * (∫ ξ in (-K)..K,
      m ξ * Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ))) * hI2

/-- Second moment identity: for $m \in C_c^\infty(\mathbb{R}, \mathbb{C})$,
$z^2 \check{m}(z) = -(m'')^\vee(z)$. -/
theorem sq_mul_invFourierTransformPaper_eq {m : ℝ → ℂ}
    (hm : ContDiff ℝ (⊤ : ℕ∞) m) (hcs : HasCompactSupport m) (z : ℝ) :
    (z : ℂ) ^ 2 * invFourierTransformPaper m z =
      -invFourierTransformPaper (deriv (deriv m)) z := by
  have hm' : ContDiff ℝ (⊤ : ℕ∞) (deriv m) := hm.deriv'
  have h1 := mul_invFourierTransformPaper_eq hm hcs z
  have h2 := mul_invFourierTransformPaper_eq hm' hcs.deriv z
  calc (z : ℂ) ^ 2 * invFourierTransformPaper m z
      = (z : ℂ) * ((z : ℂ) * invFourierTransformPaper m z) := by ring
    _ = Complex.I * ((z : ℂ) * invFourierTransformPaper (deriv m) z) := by rw [h1]; ring
    _ = Complex.I * (Complex.I * invFourierTransformPaper (deriv (deriv m)) z) := by rw [h2]
    _ = -invFourierTransformPaper (deriv (deriv m)) z := by
        rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]

end PaperFourierBridge

section YoungAndPlancherel

/-- For `f ∈ L²(ℝ)` and `K ∈ L¹(ℝ)`, `convOp f K` belongs to `L²(ℝ)` with Young's inequality
`‖f * K‖₂ ≤ ‖K‖₁ ‖f‖₂`. -/
theorem memLp_and_eLpNorm_convOp_two {f K : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hK : Integrable K volume) :
    MemLp (convOp f K) 2 volume ∧
      eLpNorm (convOp f K) 2 volume ≤ ENNReal.ofReal (∫ y : ℝ, ‖K y‖) * eLpNorm f 2 volume := by
  let f₀ : ℝ → ℂ := hf.aestronglyMeasurable.mk f
  let K₀ : ℝ → ℂ := hK.aestronglyMeasurable.mk K
  have hf₀_sm : StronglyMeasurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hK₀_sm : StronglyMeasurable K₀ := hK.aestronglyMeasurable.stronglyMeasurable_mk
  have hconv_eq : convOp f K = convOp f₀ K₀ := by
    ext x
    rw [convOp_def, convOp_def]
    have hf_ae : (fun y : ℝ ↦ f (x - y)) =ᵐ[volume] fun y : ℝ ↦ f₀ (x - y) :=
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp
        hf.aestronglyMeasurable.ae_eq_mk
    refine integral_congr_ae ?_
    filter_upwards [hf_ae, hK.aestronglyMeasurable.ae_eq_mk] with y hy1 hy2
    rw [hy1, hy2]
  have hF_sm : StronglyMeasurable (fun p : ℝ × ℝ ↦ f₀ (p.1 - p.2) * K₀ p.2) :=
    (hf₀_sm.comp_measurable (measurable_fst.sub measurable_snd)).mul
      (hK₀_sm.comp_measurable measurable_snd)
  have hconv_sm : StronglyMeasurable (convOp f₀ K₀) := hF_sm.integral_prod_right'
  set C_K : ℝ≥0∞ := ∫⁻ y : ℝ, ‖K₀ y‖ₑ
  have hCK_eq : C_K = ENNReal.ofReal (∫ y : ℝ, ‖K y‖) := by
    have hK0_int : Integrable K₀ volume := hK.congr hK.aestronglyMeasurable.ae_eq_mk
    have heq : (∫ y : ℝ, ‖K y‖) = ∫ y : ℝ, ‖K₀ y‖ :=
      integral_congr_ae (hK.aestronglyMeasurable.ae_eq_mk.mono fun y hy ↦ by dsimp only; rw [hy])
    rw [heq, ofReal_integral_norm_eq_lintegral_eNorm hK0_int]
  have hpt : ∀ x : ℝ, ‖convOp f₀ K₀ x‖ₑ ^ (2 : ℝ) ≤
      C_K * ∫⁻ y : ℝ, ‖f₀ (x - y)‖ₑ ^ (2 : ℝ) * ‖K₀ y‖ₑ := fun x ↦ by
    have h1 : ‖convOp f₀ K₀ x‖ₑ ≤ ∫⁻ y : ℝ, ‖f₀ (x - y)‖ₑ * ‖K₀ y‖ₑ := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
      refine lintegral_congr fun y ↦ eNorm_mul _ _
    have h2 : ∫⁻ y : ℝ, ‖f₀ (x - y)‖ₑ * ‖K₀ y‖ₑ ≤
        (∫⁻ y : ℝ, ‖f₀ (x - y)‖ₑ ^ (2 : ℝ) * ‖K₀ y‖ₑ) ^ (1 / (2 : ℝ)) *
          (∫⁻ y : ℝ, ‖K₀ y‖ₑ) ^ (1 / (2 : ℝ)) := by
      have hfac : ∀ y : ℝ, ‖f₀ (x - y)‖ₑ * ‖K₀ y‖ₑ =
          (‖f₀ (x - y)‖ₑ * ‖K₀ y‖ₑ ^ ((1 : ℝ) / 2)) * (‖K₀ y‖ₑ ^ ((1 : ℝ) / 2)) := fun y ↦ by
        rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg ((1 : ℝ) / 2) ((1 : ℝ) / 2)
          (by positivity) (by positivity)]
        norm_num
      simp_rw [hfac]
      have hae1 : AEMeasurable (fun y : ℝ ↦ ‖f₀ (x - y)‖ₑ * ‖K₀ y‖ₑ ^ ((1 : ℝ) / 2)) volume :=
        ((hf₀_sm.comp_measurable ((measurable_const (a := x)).sub measurable_id)).eNorm.mul
          (hK₀_sm.eNorm.pow_const ((1 : ℝ) / 2))).aemeasurable
      have hae2 : AEMeasurable (fun y : ℝ ↦ ‖K₀ y‖ₑ ^ ((1 : ℝ) / 2)) volume :=
        (hK₀_sm.eNorm.pow_const ((1 : ℝ) / 2)).aemeasurable
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two hae1 hae2
      refine hcs.trans_eq ?_
      congr 1
      · congr 1; refine lintegral_congr fun y ↦ ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul]
        norm_num
      · congr 1; refine lintegral_congr fun y ↦ ?_
        rw [← ENNReal.rpow_mul]
        norm_num
    calc ‖convOp f₀ K₀ x‖ₑ ^ (2 : ℝ)
        ≤ (∫⁻ y : ℝ, ‖f₀ (x - y)‖ₑ * ‖K₀ y‖ₑ) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow h1 zero_le_two
      _ ≤ ((∫⁻ y : ℝ, ‖f₀ (x - y)‖ₑ ^ (2 : ℝ) * ‖K₀ y‖ₑ) ^ (1 / (2 : ℝ)) *
            C_K ^ (1 / (2 : ℝ))) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow h2 zero_le_two
      _ = C_K * ∫⁻ y : ℝ, ‖f₀ (x - y)‖ₑ ^ (2 : ℝ) * ‖K₀ y‖ₑ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          norm_num; rw [mul_comm]
  have hlint : ∫⁻ x : ℝ, ‖convOp f₀ K₀ x‖ₑ ^ (2 : ℝ) ≤
      C_K ^ (2 : ℝ) * ∫⁻ x : ℝ, ‖f₀ x‖ₑ ^ (2 : ℝ) := by
    calc ∫⁻ x : ℝ, ‖convOp f₀ K₀ x‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x : ℝ, C_K * ∫⁻ y : ℝ, ‖f₀ (x - y)‖ₑ ^ (2 : ℝ) * ‖K₀ y‖ₑ := lintegral_mono hpt
      _ = C_K * ∫⁻ x : ℝ, ∫⁻ y : ℝ, ‖f₀ (x - y)‖ₑ ^ (2 : ℝ) * ‖K₀ y‖ₑ := by
          rw [lintegral_const_mul'' _]
          exact ((hf₀_sm.comp_measurable (measurable_fst.sub measurable_snd)).eNorm.pow_const 2
            |>.mul (hK₀_sm.eNorm.comp measurable_snd)).lintegral_prod_right'.aemeasurable
      _ = C_K * ∫⁻ y : ℝ, ∫⁻ x : ℝ, ‖f₀ (x - y)‖ₑ ^ (2 : ℝ) * ‖K₀ y‖ₑ := by
          congr 1
          exact lintegral_lintegral_swap
            (((hf₀_sm.comp_measurable (measurable_fst.sub measurable_snd)).eNorm.pow_const 2
              |>.mul (hK₀_sm.eNorm.comp measurable_snd)).aemeasurable)
      _ = C_K * ∫⁻ y : ℝ, (∫⁻ x : ℝ, ‖f₀ x‖ₑ ^ (2 : ℝ)) * ‖K₀ y‖ₑ := by
          congr 1; refine lintegral_congr fun y ↦ ?_
          have hm : AEMeasurable (fun x : ℝ ↦ ‖f₀ (x - y)‖ₑ ^ (2 : ℝ)) volume :=
            ((hf₀_sm.comp_measurable (measurable_id.sub measurable_const)).eNorm.pow_const 2
              |>.aemeasurable)
          rw [lintegral_mul_const'' _ hm]
          congr 1
          exact (measurePreserving_sub_right volume y).lintegral_comp
            (hf₀_sm.eNorm.pow_const (2 : ℝ))
      _ = C_K ^ (2 : ℝ) * ∫⁻ x : ℝ, ‖f₀ x‖ₑ ^ (2 : ℝ) := by
          rw [lintegral_const_mul'' _ hK₀_sm.eNorm.aemeasurable]
          rw [ENNReal.rpow_two]; ring
  have hnorm_le : eLpNorm (convOp f K) 2 volume ≤
      ENNReal.ofReal (∫ y : ℝ, ‖K y‖) * eLpNorm f 2 volume := by
    have hf₀_norm : eLpNorm f₀ 2 volume = eLpNorm f 2 volume :=
      eLpNorm_congr_ae hf.aestronglyMeasurable.ae_eq_mk.symm
    rw [hconv_eq, ← hf₀_norm, ← hCK_eq,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        hconv_sm.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        hf₀_sm.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    calc (∫⁻ x : ℝ, ‖convOp f₀ K₀ x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
        ≤ (C_K ^ (2 : ℝ) * ∫⁻ x : ℝ, ‖f₀ x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow hlint (by positivity)
      _ = C_K * (∫⁻ x : ℝ, ‖f₀ x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
          norm_num
  exact ⟨hnorm_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top), hnorm_le⟩

/-- `convOp f K` belongs to `L²(ℝ)` whenever `f ∈ L²(ℝ)` and `K ∈ L¹(ℝ)`. -/
theorem memLp_convOp_two {f K : ℝ → ℂ} (hf : MemLp f 2 volume) (hK : Integrable K volume) :
    MemLp (convOp f K) 2 volume :=
  (memLp_and_eLpNorm_convOp_two hf hK).1

/-- Young's inequality for `convOp` on `L² * L¹ → L²`. -/
theorem eLpNorm_convOp_two_le {f K : ℝ → ℂ} (hf : MemLp f 2 volume) (hK : Integrable K volume) :
    eLpNorm (convOp f K) 2 volume ≤ ENNReal.ofReal (∫ y : ℝ, ‖K y‖) * eLpNorm f 2 volume :=
  (memLp_and_eLpNorm_convOp_two hf hK).2

/-- Pointwise bound `‖fourierTransformPaper K ξ‖ ≤ ∫ y, ‖K y‖`. -/
theorem norm_fourierTransformPaper_le_integral_norm (K : ℝ → ℂ) (ξ : ℝ) :
    ‖fourierTransformPaper K ξ‖ ≤ ∫ y : ℝ, ‖K y‖ := by
  rw [fourierTransformPaper_def]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [norm_mul, show -Complex.I * (ξ : ℂ) * (y : ℂ) = Complex.I * ((-(ξ * y) : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_exp_I_mul_ofReal, mul_one]

/-- On `L¹(ℝ) ∩ L²(ℝ)`, the `bochnerFourier` of `convOp f K` equals
`fourierTransformPaper K ξ * bochnerFourier f ξ`. -/
private theorem bochnerFourier_convOp_of_integrable {f K : ℝ → ℂ}
    (hf : Integrable f volume) (hK : Integrable K volume) (ξ : ℝ) :
    bochnerFourier (convOp f K) ξ = fourierTransformPaper K ξ * bochnerFourier f ξ := by
  have hconv_eq : convOp f K = convolution f K (ContinuousLinearMap.mul ℂ ℂ) volume := by
    ext x
    rw [convOp_eq_integral_mul_sub, convolution_def]
    simp [ContinuousLinearMap.mul_apply']
  rw [hconv_eq, bochnerFourier_eq_smul_fourier,
    Real.fourier_mul_convolution_eq hf hK,
    bochnerFourier_eq_smul_fourier, fourierTransformPaper_eq_sqrt_two_pi_mul_bochnerFourier,
    bochnerFourier_eq_smul_fourier]
  simp only [Complex.real_smul, inv_sqrt_two_pi_eq, Complex.ofReal_inv]
  have hne : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hne]

/-- `convOp f K` is a.e. unchanged when `f` is replaced by an a.e.-equal function. -/
theorem convOp_ae_eq_of_ae_eq_left {f₁ f₂ K : ℝ → ℂ} (hf : f₁ =ᵐ[volume] f₂) :
    convOp f₁ K = convOp f₂ K := by
  ext x
  rw [convOp_def, convOp_def]
  exact integral_congr_ae
    (((Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hf).mono
      fun y hy ↦ by dsimp only; dsimp only [Function.comp_apply] at hy; rw [hy])

/-- Continuity of `fourierTransformPaper K` for `K ∈ L¹(ℝ)`. -/
theorem continuous_fourierTransformPaper {K : ℝ → ℂ} (hK : Integrable K volume) :
    Continuous (fourierTransformPaper K) := by
  have h1 : fourierTransformPaper K = fun ξ ↦
      FourierTransform.fourier K ((2 * Real.pi)⁻¹ * ξ) := by
    ext ξ
    rw [fourierTransformPaper_eq_sqrt_two_pi_mul_bochnerFourier, bochnerFourier_eq_smul_fourier,
      Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_sqrt_two_pi_eq,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', Complex.ofReal_one, one_mul]
    rfl
  rw [h1]
  have hc : Continuous (FourierTransform.fourier K) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hK
  exact hc.comp (continuous_const.mul continuous_id)

/-- For `f ∈ L²(ℝ)` and `K ∈ L¹(ℝ)`, the convolution integrand `y ↦ f (x - y) * K y` is integrable
for almost every `x : ℝ`. -/
theorem ae_integrable_convOp_integrand {f K : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hK : Integrable K volume) :
    ∀ᵐ x ∂volume, Integrable (fun y : ℝ ↦ f (x - y) * K y) volume := by
  let f₀ : ℝ → ℂ := hf.aestronglyMeasurable.mk f
  let K₀ : ℝ → ℂ := hK.aestronglyMeasurable.mk K
  have hf₀_sm : StronglyMeasurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hK₀_sm : StronglyMeasurable K₀ := hK.aestronglyMeasurable.stronglyMeasurable_mk
  set C_K : ℝ≥0∞ := ∫⁻ y : ℝ, ‖K₀ y‖ₑ
  have hCK_lt : C_K < ⊤ := (hK.congr hK.aestronglyMeasurable.ae_eq_mk).2
  have hf0_lt : (∫⁻ x : ℝ, ‖f₀ x‖ₑ ^ (2 : ℝ)) < ⊤ := by
    have hf0 : MemLp f₀ 2 volume := hf.ae_eq hf.aestronglyMeasurable.ae_eq_mk
    have hne := hf0.eLpNorm_lt_top.ne
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hf₀_sm.aestronglyMeasurable] at hne
    simp only [ENNReal.toReal_ofNat] at hne
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hne
    exact hne rfl
  have hdouble_lt : (∫⁻ x : ℝ, ∫⁻ y : ℝ, ‖f₀ (x - y)‖ₑ ^ (2 : ℝ) * ‖K₀ y‖ₑ) < ⊤ := by
    have hswap : (∫⁻ x : ℝ, ∫⁻ y : ℝ, ‖f₀ (x - y)‖ₑ ^ (2 : ℝ) * ‖K₀ y‖ₑ) =
        (∫⁻ x : ℝ, ‖f₀ x‖ₑ ^ (2 : ℝ)) * C_K := by
      calc (∫⁻ x : ℝ, ∫⁻ y : ℝ, ‖f₀ (x - y)‖ₑ ^ (2 : ℝ) * ‖K₀ y‖ₑ)
          = ∫⁻ y : ℝ, ∫⁻ x : ℝ, ‖f₀ (x - y)‖ₑ ^ (2 : ℝ) * ‖K₀ y‖ₑ :=
            lintegral_lintegral_swap
              (((hf₀_sm.comp_measurable (measurable_fst.sub measurable_snd)).eNorm.pow_const 2
                |>.mul (hK₀_sm.eNorm.comp measurable_snd)).aemeasurable)
        _ = ∫⁻ y : ℝ, (∫⁻ x : ℝ, ‖f₀ x‖ₑ ^ (2 : ℝ)) * ‖K₀ y‖ₑ := by
            refine lintegral_congr fun y ↦ ?_
            have hm : AEMeasurable (fun x : ℝ ↦ ‖f₀ (x - y)‖ₑ ^ (2 : ℝ)) volume :=
              ((hf₀_sm.comp_measurable (measurable_id.sub measurable_const)).eNorm.pow_const 2
                |>.aemeasurable)
            rw [lintegral_mul_const'' _ hm]
            congr 1
            exact (measurePreserving_sub_right volume y).lintegral_comp
              (hf₀_sm.eNorm.pow_const (2 : ℝ))
        _ = (∫⁻ x : ℝ, ‖f₀ x‖ₑ ^ (2 : ℝ)) * C_K :=
            lintegral_const_mul'' _ hK₀_sm.eNorm.aemeasurable
    rw [hswap]
    exact ENNReal.mul_lt_top hf0_lt hCK_lt
  have hae_fin : ∀ᵐ x ∂volume, (∫⁻ y : ℝ, ‖f₀ (x - y)‖ₑ ^ (2 : ℝ) * ‖K₀ y‖ₑ) < ⊤ :=
    ae_lt_top'
      (((hf₀_sm.comp_measurable (measurable_fst.sub measurable_snd)).eNorm.pow_const 2
        |>.mul (hK₀_sm.eNorm.comp measurable_snd)).lintegral_prod_right'.aemeasurable)
      hdouble_lt.ne
  refine hae_fin.mono fun x hx ↦ ?_
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ f (x - y) * K y) volume :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving).mul
      hK.aestronglyMeasurable
  have hae_y : (fun y : ℝ ↦ f (x - y) * K y) =ᵐ[volume] fun y : ℝ ↦ f₀ (x - y) * K₀ y := by
    have hf_ae := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp
      hf.aestronglyMeasurable.ae_eq_mk
    filter_upwards [hf_ae, hK.aestronglyMeasurable.ae_eq_mk] with y hy1 hy2
    dsimp only [Function.comp_apply] at hy1
    rw [hy1, hy2]
  have hcs : ∫⁻ y : ℝ, ‖f₀ (x - y)‖ₑ * ‖K₀ y‖ₑ ≤
      (∫⁻ y : ℝ, ‖f₀ (x - y)‖ₑ ^ (2 : ℝ) * ‖K₀ y‖ₑ) ^ (1 / (2 : ℝ)) * C_K ^ (1 / (2 : ℝ)) := by
    have hfac : ∀ y : ℝ, ‖f₀ (x - y)‖ₑ * ‖K₀ y‖ₑ =
        (‖f₀ (x - y)‖ₑ * ‖K₀ y‖ₑ ^ ((1 : ℝ) / 2)) * (‖K₀ y‖ₑ ^ ((1 : ℝ) / 2)) := fun y ↦ by
      rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg ((1 : ℝ) / 2) ((1 : ℝ) / 2)
        (by positivity) (by positivity)]
      norm_num
    simp_rw [hfac]
    have hae1 : AEMeasurable (fun y : ℝ ↦ ‖f₀ (x - y)‖ₑ * ‖K₀ y‖ₑ ^ ((1 : ℝ) / 2)) volume :=
      ((hf₀_sm.comp_measurable ((measurable_const (a := x)).sub measurable_id)).eNorm.mul
        (hK₀_sm.eNorm.pow_const ((1 : ℝ) / 2))).aemeasurable
    have hae2 : AEMeasurable (fun y : ℝ ↦ ‖K₀ y‖ₑ ^ ((1 : ℝ) / 2)) volume :=
      (hK₀_sm.eNorm.pow_const ((1 : ℝ) / 2)).aemeasurable
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two hae1 hae2
    refine h.trans_eq ?_
    congr 1
    · congr 1; refine lintegral_congr fun y ↦ ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul]; norm_num
    · congr 1; refine lintegral_congr fun y ↦ ?_
      rw [← ENNReal.rpow_mul]; norm_num
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (∫⁻ y : ℝ, ‖f (x - y) * K y‖ₑ) = ∫⁻ y : ℝ, ‖f₀ (x - y)‖ₑ * ‖K₀ y‖ₑ := by
    refine lintegral_congr_ae (hae_y.mono fun y hy ↦ ?_)
    dsimp only at hy
    change ‖f (x - y) * K y‖ₑ = ‖f₀ (x - y)‖ₑ * ‖K₀ y‖ₑ
    rw [hy, eNorm_mul]
  rw [heq]
  exact hcs.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hx.ne)
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hCK_lt.ne))

/-- If `m : ℝ → ℂ` is a.e. strongly measurable and uniformly bounded by `C ≥ 0`, then pointwise
multiplication by `m` preserves `L²(ℝ)` with operator norm at most `C`. -/
theorem memLp_and_eLpNorm_mul_left_two {m u : ℝ → ℂ} {C : ℝ}
    (hm_meas : AEStronglyMeasurable m volume) (hC : 0 ≤ C) (hm_bd : ∀ ξ : ℝ, ‖m ξ‖ ≤ C)
    (hu : MemLp u 2 volume) :
    MemLp (fun ξ ↦ m ξ * u ξ) 2 volume ∧
      eLpNorm (fun ξ ↦ m ξ * u ξ) 2 volume ≤ ENNReal.ofReal C * eLpNorm u 2 volume := by
  have hC_enorm : ‖(C : ℂ)‖ₑ = ENNReal.ofReal C := by
    rw [← eNorm_norm, Complex.norm_real, Real.norm_of_nonneg hC, Real.eNorm_eq_ofReal hC]
  have hle : eLpNorm (fun ξ ↦ m ξ * u ξ) 2 volume ≤ ENNReal.ofReal C * eLpNorm u 2 volume := by
    calc eLpNorm (fun ξ ↦ m ξ * u ξ) 2 volume
        ≤ eLpNorm (fun ξ ↦ (C : ℂ) * u ξ) 2 volume := by
          refine eLpNorm_mono_eNorm (hm_meas.mul hu.aestronglyMeasurable) fun ξ ↦ ?_
          rw [eNorm_mul, eNorm_mul, hC_enorm]
          gcongr
          rw [← eNorm_norm (m ξ), Real.eNorm_eq_ofReal (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hm_bd ξ)
      _ = ENNReal.ofReal C * eLpNorm u 2 volume := by
          have hsmul : (fun ξ ↦ (C : ℂ) * u ξ) = (C : ℂ) • u := rfl
          rw [hsmul, eLpNorm_const_smul, hC_enorm]
  exact ⟨hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.eLpNorm_lt_top), hle⟩

/-- Convolution of two integrable functions is integrable. -/
theorem integrable_convOp {f K : ℝ → ℂ}
    (hf : Integrable f volume) (hK : Integrable K volume) :
    Integrable (convOp f K) volume := by
  let f₀ : ℝ → ℂ := hf.aestronglyMeasurable.mk f
  let K₀ : ℝ → ℂ := hK.aestronglyMeasurable.mk K
  have hf₀_sm : StronglyMeasurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hK₀_sm : StronglyMeasurable K₀ := hK.aestronglyMeasurable.stronglyMeasurable_mk
  have hconv_eq : convOp f K = convOp f₀ K₀ := by
    ext x; rw [convOp_def, convOp_def]
    have hf_ae := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp
      hf.aestronglyMeasurable.ae_eq_mk
    refine integral_congr_ae ?_
    filter_upwards [hf_ae, hK.aestronglyMeasurable.ae_eq_mk] with y hy1 hy2
    dsimp only [Function.comp_apply] at hy1
    rw [hy1, hy2]
  have hF_sm : StronglyMeasurable (fun p : ℝ × ℝ ↦ f₀ (p.1 - p.2) * K₀ p.2) :=
    (hf₀_sm.comp_measurable (measurable_fst.sub measurable_snd)).mul
      (hK₀_sm.comp_measurable measurable_snd)
  refine ⟨by rw [hconv_eq]; exact hF_sm.integral_prod_right'.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, hconv_eq]
  have hf0_lt : (∫⁻ x : ℝ, ‖f₀ x‖ₑ) < ⊤ := (hf.congr hf.aestronglyMeasurable.ae_eq_mk).2
  have hK0_lt : (∫⁻ y : ℝ, ‖K₀ y‖ₑ) < ⊤ := (hK.congr hK.aestronglyMeasurable.ae_eq_mk).2
  calc ∫⁻ x : ℝ, ‖convOp f₀ K₀ x‖ₑ
      ≤ ∫⁻ x : ℝ, ∫⁻ y : ℝ, ‖f₀ (x - y)‖ₑ * ‖K₀ y‖ₑ := by
        refine lintegral_mono fun x ↦ (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
        exact lintegral_congr fun y ↦ eNorm_mul _ _
    _ = ∫⁻ y : ℝ, ∫⁻ x : ℝ, ‖f₀ (x - y)‖ₑ * ‖K₀ y‖ₑ :=
        lintegral_lintegral_swap
          (((hf₀_sm.comp_measurable (measurable_fst.sub measurable_snd)).eNorm.mul
            (hK₀_sm.eNorm.comp measurable_snd)).aemeasurable)
    _ = ∫⁻ y : ℝ, (∫⁻ x : ℝ, ‖f₀ x‖ₑ) * ‖K₀ y‖ₑ := by
        refine lintegral_congr fun y ↦ ?_
        have hm : AEMeasurable (fun x : ℝ ↦ ‖f₀ (x - y)‖ₑ) volume :=
          (hf₀_sm.comp_measurable (measurable_id.sub measurable_const)).eNorm.aemeasurable
        rw [lintegral_mul_const'' _ hm]
        congr 1
        exact (measurePreserving_sub_right volume y).lintegral_comp hf₀_sm.eNorm
    _ = (∫⁻ x : ℝ, ‖f₀ x‖ₑ) * ∫⁻ y : ℝ, ‖K₀ y‖ₑ :=
        lintegral_const_mul'' _ hK₀_sm.eNorm.aemeasurable
    _ < ⊤ := ENNReal.mul_lt_top hf0_lt hK0_lt

private noncomputable def convPlancherelCLM {K : ℝ → ℂ} (hK : Integrable K volume) :
    Lp (α := ℝ) ℂ 2 volume →L[ℂ] Lp (α := ℝ) ℂ 2 volume :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ Lp.bochnerPlancherelEquivReal ℂ
        ((memLp_convOp_two (Lp.memLp g) hK).toLp (convOp g K))
      map_add' := fun g₁ g₂ ↦ by
        rw [← map_add]; congr 1
        apply Lp.ext_iff.mpr
        filter_upwards [(memLp_convOp_two (Lp.memLp (g₁ + g₂)) hK).coeFn_toLp,
          Lp.coeFn_add ((memLp_convOp_two (Lp.memLp g₁) hK).toLp (convOp g₁ K))
            ((memLp_convOp_two (Lp.memLp g₂) hK).toLp (convOp g₂ K)),
          (memLp_convOp_two (Lp.memLp g₁) hK).coeFn_toLp,
          (memLp_convOp_two (Lp.memLp g₂) hK).coeFn_toLp,
          ae_integrable_convOp_integrand (Lp.memLp g₁) hK,
          ae_integrable_convOp_integrand (Lp.memLp g₂) hK] with x hx1 hx2 hx3 hx4 hi1 hi2
        rw [hx1, hx2, Pi.add_apply, hx3, hx4]
        have hconv_add : convOp (⇑(g₁ + g₂)) K x = convOp (fun y ↦ g₁ y + g₂ y) K x :=
          congrFun (convOp_ae_eq_of_ae_eq_left (Lp.coeFn_add g₁ g₂)) x
        rw [hconv_add]
        exact convOp_add_left hi1 hi2
      map_smul' := fun c g ↦ by
        rw [RingHom.id_apply, ← map_smul]; congr 1
        apply Lp.ext_iff.mpr
        filter_upwards [(memLp_convOp_two (Lp.memLp (c • g)) hK).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_convOp_two (Lp.memLp g) hK).toLp (convOp g K)),
          (memLp_convOp_two (Lp.memLp g) hK).coeFn_toLp] with x hx1 hx2 hx3
        rw [hx1, hx2, Pi.smul_apply, hx3, smul_eq_mul]
        have hconv_smul : convOp (⇑(c • g)) K x = convOp (c • ⇑g) K x :=
          congrFun (convOp_ae_eq_of_ae_eq_left (Lp.coeFn_smul c g)) x
        rw [hconv_smul, convOp_smul_left] }
    (∫ y : ℝ, ‖K y‖) (fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_bochnerPlancherelEquiv, Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (memLp_convOp_two (Lp.memLp g) hK).coeFn_toLp]
      have hle := eLpNorm_convOp_two_le (Lp.memLp g) hK
      have htoReal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g)) hle
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
        at htoReal)

private theorem convPlancherelCLM_apply {K : ℝ → ℂ} (hK : Integrable K volume)
    (g : Lp (α := ℝ) ℂ 2 volume) :
    convPlancherelCLM hK g =
      Lp.bochnerPlancherelEquivReal ℂ ((memLp_convOp_two (Lp.memLp g) hK).toLp (convOp g K)) :=
  rfl

private theorem memLp_mul_fourierTransformPaper {K : ℝ → ℂ} (hK : Integrable K volume)
    (g : Lp (α := ℝ) ℂ 2 volume) :
    MemLp (fun ξ ↦ fourierTransformPaper K ξ * (Lp.bochnerPlancherelEquivReal ℂ g) ξ) 2 volume :=
  (memLp_and_eLpNorm_mul_left_two (continuous_fourierTransformPaper hK).aestronglyMeasurable
    (integral_nonneg fun _ ↦ norm_nonneg _)
    (norm_fourierTransformPaper_le_integral_norm K) (Lp.memLp _)).1

private noncomputable def mulFourierCLM {K : ℝ → ℂ} (hK : Integrable K volume) :
    Lp (α := ℝ) ℂ 2 volume →L[ℂ] Lp (α := ℝ) ℂ 2 volume :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_mul_fourierTransformPaper hK g).toLp
        (fun ξ ↦ fourierTransformPaper K ξ * (Lp.bochnerPlancherelEquivReal ℂ g) ξ)
      map_add' := fun g₁ g₂ ↦ by
        apply Lp.ext_iff.mpr
        filter_upwards [(memLp_mul_fourierTransformPaper hK (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mul_fourierTransformPaper hK g₁).toLp _)
            ((memLp_mul_fourierTransformPaper hK g₂).toLp _),
          (memLp_mul_fourierTransformPaper hK g₁).coeFn_toLp,
          (memLp_mul_fourierTransformPaper hK g₂).coeFn_toLp,
          Lp.coeFn_add (Lp.bochnerPlancherelEquivReal ℂ g₁)
            (Lp.bochnerPlancherelEquivReal ℂ g₂)] with ξ h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, map_add, h5, Pi.add_apply, mul_add]
      map_smul' := fun c g ↦ by
        apply Lp.ext_iff.mpr
        filter_upwards [(memLp_mul_fourierTransformPaper hK (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mul_fourierTransformPaper hK g).toLp _),
          (memLp_mul_fourierTransformPaper hK g).coeFn_toLp,
          Lp.coeFn_smul c (Lp.bochnerPlancherelEquivReal ℂ g)] with ξ h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, map_smul, h4, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul]; ring }
    (∫ y : ℝ, ‖K y‖) (fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (memLp_mul_fourierTransformPaper hK g).coeFn_toLp]
      have hCK_nn : 0 ≤ ∫ y : ℝ, ‖K y‖ := integral_nonneg fun _ ↦ norm_nonneg _
      have hle := (memLp_and_eLpNorm_mul_left_two
        (continuous_fourierTransformPaper hK).aestronglyMeasurable hCK_nn
        (norm_fourierTransformPaper_le_integral_norm K)
        (Lp.memLp (Lp.bochnerPlancherelEquivReal ℂ g))).2
      have hnorm_eq :
          eLpNorm (Lp.bochnerPlancherelEquivReal ℂ g) 2 volume = eLpNorm g 2 volume := by
        rw [← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _),
          ← Lp.norm_def, ← Lp.norm_def, Lp.norm_bochnerPlancherelEquiv]
      rw [hnorm_eq] at hle
      have htoReal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g)) hle
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCK_nn] at htoReal)

private theorem mulFourierCLM_apply {K : ℝ → ℂ} (hK : Integrable K volume)
    (g : Lp (α := ℝ) ℂ 2 volume) :
    mulFourierCLM hK g = (memLp_mul_fourierTransformPaper hK g).toLp
      (fun ξ ↦ fourierTransformPaper K ξ * (Lp.bochnerPlancherelEquivReal ℂ g) ξ) :=
  rfl

private theorem convPlancherelCLM_toLp {f K : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hK : Integrable K volume) :
    convPlancherelCLM hK (hf.toLp f) =
      Lp.bochnerPlancherelEquivReal ℂ ((memLp_convOp_two hf hK).toLp (convOp f K)) := by
  rw [convPlancherelCLM_apply]
  congr 1
  apply Lp.ext_iff.mpr
  have hconv_eq := convOp_ae_eq_of_ae_eq_left (K := K) hf.coeFn_toLp
  filter_upwards [(memLp_convOp_two (Lp.memLp (hf.toLp f)) hK).coeFn_toLp,
    (memLp_convOp_two hf hK).coeFn_toLp] with x hx1 hx2
  rw [hx1, hx2, hconv_eq]

/-- **Plancherel Multiplier Identity on `L²(ℝ)`**: for any `f ∈ L²(ℝ)` and `K ∈ L¹(ℝ)`, the unitary
Bochner–Plancherel transform of `convOp f K` equals `fourierTransformPaper K * 𝓕_B(f)` a.e. -/
theorem coeFn_bochnerPlancherelEquiv_convOp {f K : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hK : Integrable K volume) :
    (⇑(Lp.bochnerPlancherelEquivReal ℂ
      ((memLp_convOp_two hf hK).toLp (convOp f K))) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ fourierTransformPaper K ξ *
        (⇑(Lp.bochnerPlancherelEquivReal ℂ (hf.toLp f)) : ℝ → ℂ) ξ := by
  have hT_eq : convPlancherelCLM hK (hf.toLp f) = mulFourierCLM hK (hf.toLp f) := by
    refine DenseRange.induction_on (p := fun g ↦ convPlancherelCLM hK g = mulFourierCLM hK g)
      (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) (hf.toLp f)
      (isClosed_eq (convPlancherelCLM hK).continuous (mulFourierCLM hK).continuous) ?_
    intro φ
    have hφ_int : Integrable (φ : ℝ → ℂ) volume := φ.integrable
    have hφ₂ : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 volume
    have hconv_int : Integrable (convOp (φ : ℝ → ℂ) K) volume := integrable_convOp hφ_int hK
    have hconv₂ : MemLp (convOp (φ : ℝ → ℂ) K) 2 volume := memLp_convOp_two hφ₂ hK
    have hg_eq : (SchwartzMap.toLpCLM ℝ ℂ 2 volume φ : Lp (α := ℝ) ℂ 2 volume) =
        hφ₂.toLp (φ : ℝ → ℂ) :=
      Lp.ext_iff.mpr ((φ.coeFn_toLp 2 volume).trans hφ₂.coeFn_toLp.symm)
    rw [hg_eq, convPlancherelCLM_toLp hφ₂ hK, mulFourierCLM_apply]
    have h1 := hconv_int.coeFn_bochnerPlancherelEquiv_toLp hconv₂
    have hφ_ft := hφ_int.coeFn_bochnerPlancherelEquiv_toLp hφ₂
    apply Lp.ext_iff.mpr
    filter_upwards [h1, (memLp_mul_fourierTransformPaper hK (hφ₂.toLp (φ : ℝ → ℂ))).coeFn_toLp,
      hφ_ft] with ξ hξ1 hξ2 hξ3
    rw [hξ1, hξ2, hξ3, bochnerFourier_convOp_of_integrable hφ_int hK]
  rw [convPlancherelCLM_toLp hf hK, mulFourierCLM_apply] at hT_eq
  exact (Lp.ext_iff.mp hT_eq).trans (memLp_mul_fourierTransformPaper hK (hf.toLp f)).coeFn_toLp

/-- Plancherel $L^2$ norm of `convOp f K` expressed as a frequency-side integral. -/
theorem eLpNorm_convOp_two_sq_eq {f K : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hK : Integrable K volume) :
    eLpNorm (convOp f K) 2 volume ^ (2 : ℝ) =
      ∫⁻ ξ : ℝ, ‖fourierTransformPaper K ξ‖ₑ ^ (2 : ℝ) *
        ‖(⇑(Lp.bochnerPlancherelEquivReal ℂ (hf.toLp f)) : ℝ → ℂ) ξ‖ₑ ^ (2 : ℝ) := by
  have hnorm_eq : eLpNorm (convOp f K) 2 volume =
      eLpNorm (⇑(Lp.bochnerPlancherelEquivReal ℂ
        ((memLp_convOp_two hf hK).toLp (convOp f K)))) 2 volume := by
    rw [← eLpNorm_congr_ae (memLp_convOp_two hf hK).coeFn_toLp,
      ← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _),
      ← Lp.norm_def, ← Lp.norm_def, Lp.norm_bochnerPlancherelEquiv]
  rw [hnorm_eq, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable _)]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  refine lintegral_congr_ae ((coeFn_bochnerPlancherelEquiv_convOp hf hK).mono fun ξ hξ ↦ ?_)
  dsimp only
  rw [hξ, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]

/-- Plancherel $L^2$ multiplier bound: `‖convOp f K‖₂ ≤ M ‖f‖₂` whenever `‖K̂(ξ)‖ ≤ M`. -/
theorem eLpNorm_convOp_two_le_of_fourier_le {f K : ℝ → ℂ} {M : ℝ}
    (hf : MemLp f 2 volume) (hK : Integrable K volume)
    (hbd : ∀ ξ : ℝ, ‖fourierTransformPaper K ξ‖ ≤ M) :
    eLpNorm (convOp f K) 2 volume ≤ ENNReal.ofReal M * eLpNorm f 2 volume := by
  have hsq : eLpNorm (convOp f K) 2 volume ^ (2 : ℝ) ≤
      (ENNReal.ofReal M * eLpNorm f 2 volume) ^ (2 : ℝ) := by
    rw [eLpNorm_convOp_two_sq_eq hf hK, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
    have hf_sq : eLpNorm f 2 volume ^ (2 : ℝ) =
        ∫⁻ ξ : ℝ, ‖(⇑(Lp.bochnerPlancherelEquivReal ℂ (hf.toLp f)) : ℝ → ℂ) ξ‖ₑ ^ (2 : ℝ) := by
      have h1 : eLpNorm f 2 volume =
          eLpNorm (⇑(Lp.bochnerPlancherelEquivReal ℂ (hf.toLp f))) 2 volume := by
        rw [← eLpNorm_congr_ae hf.coeFn_toLp,
          ← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _),
          ← Lp.norm_def, ← Lp.norm_def, Lp.norm_bochnerPlancherelEquiv]
      rw [h1, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable _)]
      simp only [ENNReal.toReal_ofNat]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    rw [hf_sq, ← lintegral_const_mul'' _
      ((Lp.aestronglyMeasurable _).eNorm.pow_const (2 : ℝ))]
    refine lintegral_mono fun ξ ↦ ?_
    gcongr
    rw [← eNorm_norm (fourierTransformPaper K ξ), Real.eNorm_eq_ofReal (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hbd ξ)
  have h1 := ENNReal.rpow_le_rpow hsq (show (0 : ℝ) ≤ 1 / 2 by positivity)
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0),
    ENNReal.rpow_one, ENNReal.rpow_one] at h1
  exact h1

/-- Countable Plancherel square-function bound for a family of `L¹` convolution kernels. -/
theorem tsum_eLpNorm_convOp_sq_le {ι : Type*} [Countable ι] {f : ℝ → ℂ} {K : ι → ℝ → ℂ} {B : ℝ}
    (hf : MemLp f 2 volume) (hK : ∀ i, Integrable (K i) volume)
    (hsum : ∀ ξ : ℝ, (∑' i : ι, ‖fourierTransformPaper (K i) ξ‖ₑ ^ (2 : ℝ)) ≤ ENNReal.ofReal B) :
    (∑' i : ι, eLpNorm (convOp f (K i)) 2 volume ^ (2 : ℝ)) ≤
      ENNReal.ofReal B * eLpNorm f 2 volume ^ (2 : ℝ) := by
  have hK_cont : ∀ i : ι, Continuous (fourierTransformPaper (K i)) :=
    fun i ↦ continuous_fourierTransformPaper (hK i)
  let Ff : ℝ → ℂ := ⇑(Lp.bochnerPlancherelEquivReal ℂ (hf.toLp f))
  have hf_sq : eLpNorm f 2 volume ^ (2 : ℝ) = ∫⁻ ξ : ℝ, ‖Ff ξ‖ₑ ^ (2 : ℝ) := by
    have h1 : eLpNorm f 2 volume = eLpNorm Ff 2 volume := by
      rw [← eLpNorm_congr_ae hf.coeFn_toLp,
        ← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _),
        ← Lp.norm_def, ← Lp.norm_def, Lp.norm_bochnerPlancherelEquiv]
    rw [h1, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable _)]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  simp_rw [eLpNorm_convOp_two_sq_eq hf (hK _)]
  have hswap : (∑' i : ι, ∫⁻ ξ : ℝ, ‖fourierTransformPaper (K i) ξ‖ₑ ^ (2 : ℝ) *
        ‖Ff ξ‖ₑ ^ (2 : ℝ)) =
      ∫⁻ ξ : ℝ, ∑' i : ι, ‖fourierTransformPaper (K i) ξ‖ₑ ^ (2 : ℝ) * ‖Ff ξ‖ₑ ^ (2 : ℝ) :=
    (lintegral_tsum (f := fun i ξ ↦ ‖fourierTransformPaper (K i) ξ‖ₑ ^ (2 : ℝ) * ‖Ff ξ‖ₑ ^ (2 : ℝ))
      fun i ↦ ((hK_cont i).aestronglyMeasurable.eNorm.pow_const (2 : ℝ)).mul
        ((Lp.aestronglyMeasurable _).eNorm.pow_const (2 : ℝ))).symm
  rw [hswap, hf_sq, ← lintegral_const_mul'' _ ((Lp.aestronglyMeasurable _).eNorm.pow_const (2 : ℝ))]
  refine lintegral_mono fun ξ ↦ ?_
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (hsum ξ) bot_le

/-- Finite Plancherel square-function bound for a finite family of `L¹` convolution kernels. -/
theorem sum_eLpNorm_convOp_sq_le {ι : Type*} {s : Finset ι} {f : ℝ → ℂ} {K : ι → ℝ → ℂ} {B : ℝ}
    (hf : MemLp f 2 volume) (hK : ∀ i ∈ s, Integrable (K i) volume)
    (hsum : ∀ ξ : ℝ, (∑ i ∈ s, ‖fourierTransformPaper (K i) ξ‖ ^ 2) ≤ B) :
    (∑ i ∈ s, eLpNorm (convOp f (K i)) 2 volume ^ (2 : ℝ)) ≤
      ENNReal.ofReal B * eLpNorm f 2 volume ^ (2 : ℝ) := by
  have hsub := tsum_eLpNorm_convOp_sq_le (ι := {i // i ∈ s}) (f := f) (K := fun i ↦ K i.1) (B := B)
    hf (fun i ↦ hK i.1 i.2) (fun ξ ↦ ?_)
  · rw [tsum_fintype, Finset.univ_eq_attach] at hsub
    simpa only [Finset.sum_attach s (fun i ↦ eLpNorm (convOp f (K i)) 2 volume ^ (2 : ℝ))]
      using hsub
  · rw [tsum_fintype, Finset.univ_eq_attach]
    calc (∑ i ∈ s.attach, ‖fourierTransformPaper (K i.1) ξ‖ₑ ^ (2 : ℝ))
        = ∑ i ∈ s, ENNReal.ofReal (‖fourierTransformPaper (K i) ξ‖ ^ 2) := by
          rw [← Finset.sum_attach s (fun i ↦ ENNReal.ofReal (‖fourierTransformPaper (K i) ξ‖ ^ 2))]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← eNorm_norm (fourierTransformPaper (K i.1) ξ),
            Real.eNorm_eq_ofReal (norm_nonneg _), ENNReal.rpow_two,
            ENNReal.ofReal_pow (norm_nonneg _)]
      _ = ENNReal.ofReal (∑ i ∈ s, ‖fourierTransformPaper (K i) ξ‖ ^ 2) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _).symm
      _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (hsum ξ)

end YoungAndPlancherel

end PaperLib.MeasureTheory
