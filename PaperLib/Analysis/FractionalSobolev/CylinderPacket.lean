module

public import PaperLib.Analysis.FractionalSobolev.CylinderSpectrum
public import PaperLib.Analysis.Variational.DirectMethod

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.SpecialFunctions.Pow.Holder
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Cylindrical Fiber Spectrum and Narrow-Band Weyl Wave Packets

For a finite-dimensional real inner product space `E_perp`, a cross-section `ω : Set E_perp`,
and fractional order `0 < s < 1`, this module builds on the product Fourier-slice and cylindrical
Poincaré infrastructure of `PaperLib.Analysis.FractionalSobolev.CylinderSpectrum` to establish:

1. **Transverse fiber quadratic form and ground-state curve `μ₁(ζ)`** (`fiberFracForm`,
   `fiberEigval`): Lipschitz/Hölder continuity, nondecreasing monotonicity in `|ζ|`, and
   coercive divergence `μ₁(ζ) → ∞` as `|ζ| → ∞`.
2. **Fiber ground-state eigenfunction attainment** (`fiberGroundState`): via Tonelli's direct
   method (`TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn`) and local Rellich
   compactness on bounded cross-sections `ω`.
3. **Symmetric narrow-band Weyl wave packets** (`narrowBandWavePacket`): explicit real
   tensor-product wave packets supported in `closure (ω × ℝ)` with exact `L²`-orthonormality
   and energy upper bound `‖u‖_{H^s}² ≤ (μ₁(ζ₀) + ε) ‖u‖_{L²}²`.
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev

namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace NNReal Real SchwartzMap
  Topology

/-! ### Part 1: Transverse Fiber Form `fiberFracForm` & Ground-State Curve `μ₁(ζ)` -/

section FiberSpectrum

variable {E_perp : Type*} [NormedAddCommGroup E_perp] [InnerProductSpace ℝ E_perp]
  [FiniteDimensional ℝ E_perp] [MeasurableSpace E_perp] [BorelSpace E_perp]

private lemma lp_complex_norm_sq_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp ℂ 2 μ) : ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, RCLike.re_to_complex]
  change Complex.reCLM (∫ x, ⟪g x, g x⟫_ℂ ∂μ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun x ↦ by
    change Complex.reCLM ⟪g x, g x⟫_ℂ = ‖g x‖ ^ 2
    rw [Complex.reCLM_apply, RCLike.inner_apply, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re])

/-- The fiber fractional quadratic form at axial frequency `ζ : ℝ`:
`fiberFracForm s ζ φ = ∫ ξ_⊥, ((2π ‖ξ_⊥‖)² + (2π ζ)²)^s ‖𝓕 φ(ξ_⊥)‖²`. -/
def fiberFracForm (s : ℝ) (ζ : ℝ) (φ : RealFracSobolev E_perp s) : ℝ :=
  ∫ ξ : E_perp, ((2 * π * ‖ξ‖) ^ 2 + (2 * π * ζ) ^ 2) ^ s * ‖φ.fourierLp ξ‖ ^ 2

/-- Definitional formula for `fiberFracForm`. -/
theorem fiberFracForm_def (s ζ : ℝ) (φ : RealFracSobolev E_perp s) :
    fiberFracForm s ζ φ =
      ∫ ξ : E_perp, ((2 * π * ‖ξ‖) ^ 2 + (2 * π * ζ) ^ 2) ^ s * ‖φ.fourierLp ξ‖ ^ 2 := by
  unfold fiberFracForm; rfl

/-- Nonnegativity of `fiberFracForm`. -/
theorem fiberFracForm_nonneg (s ζ : ℝ) (φ : RealFracSobolev E_perp s) :
    0 ≤ fiberFracForm s ζ φ :=
  integral_nonneg fun _ ↦ by positivity

/-- Integrability of the fiber Fourier energy density for `0 ≤ s`. -/
theorem integrable_fiberFracIntegrand {s : ℝ} (hs : 0 ≤ s) (ζ : ℝ)
    (φ : RealFracSobolev E_perp s) :
    Integrable
      (fun ξ : E_perp ↦ ((2 * π * ‖ξ‖) ^ 2 + (2 * π * ζ) ^ 2) ^ s * ‖φ.fourierLp ξ‖ ^ 2)
      volume := by
  have hint_norm : Integrable (fun ξ : E_perp ↦ ‖φ.fourierLp ξ‖ ^ 2) volume :=
    (Lp.memLp φ.fourierLp).norm.integrable_sq
  have hint_wf : Integrable (fun ξ : E_perp ↦ (2 * π * ‖ξ‖) ^ (2 * s) * ‖φ.fourierLp ξ‖ ^ 2)
      volume := by
    refine ((Lp.memLp φ.weightedFourier).integrable_norm_rpow two_ne_zero
      ENNReal.ofNat_ne_top).congr ?_
    filter_upwards [weightedFourier_ae hs φ] with ξ hξ
    rw [hξ, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) s), mul_pow,
      ← Real.rpow_natCast ((2 * π * ‖ξ‖) ^ s) 2, ← Real.rpow_mul (by positivity)]
    congr 2; ring
  let C : ℝ := 2 ^ s
  have hdom : Integrable
      (fun ξ : E_perp ↦
        C * ((2 * π * ‖ξ‖) ^ (2 * s) * ‖φ.fourierLp ξ‖ ^ 2 +
          (2 * π * |ζ|) ^ (2 * s) * ‖φ.fourierLp ξ‖ ^ 2)) volume :=
    (hint_wf.add (hint_norm.const_mul ((2 * π * |ζ|) ^ (2 * s)))).const_mul C
  refine hdom.mono' ?_ (.of_forall fun ξ ↦ ?_)
  · exact (((((continuous_const.mul continuous_norm).pow 2).add continuous_const).rpow_const
      fun _ ↦ Or.inr hs).aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable φ.fourierLp).norm.pow 2)
  · rw [Real.norm_of_nonneg (by positivity)]
    have ha : 0 ≤ (2 * π * ‖ξ‖) ^ 2 := sq_nonneg _
    have hpow : ((2 * π * ‖ξ‖) ^ 2 + (2 * π * ζ) ^ 2) ^ s ≤
        C * ((2 * π * ‖ξ‖) ^ (2 * s) + (2 * π * |ζ|) ^ (2 * s)) := by
      have hmax : (2 * π * ‖ξ‖) ^ 2 + (2 * π * ζ) ^ 2 ≤
          2 * max ((2 * π * ‖ξ‖) ^ 2) ((2 * π * |ζ|) ^ 2) := by
        have hsq_abs : (2 * π * ζ) ^ 2 = (2 * π * |ζ|) ^ 2 := by
          rw [mul_pow, mul_pow (2 * π) |ζ|, sq_abs]
        linarith [le_max_left ((2 * π * ‖ξ‖) ^ 2) ((2 * π * |ζ|) ^ 2),
          le_max_right ((2 * π * ‖ξ‖) ^ 2) ((2 * π * |ζ|) ^ 2)]
      have h1 : ((2 * π * ‖ξ‖) ^ 2 + (2 * π * ζ) ^ 2) ^ s ≤
          (2 * max ((2 * π * ‖ξ‖) ^ 2) ((2 * π * |ζ|) ^ 2)) ^ s :=
        Real.rpow_le_rpow (by positivity) hmax hs
      rw [Real.mul_rpow zero_le_two (le_max_of_le_left ha)] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rcases le_total ((2 * π * ‖ξ‖) ^ 2) ((2 * π * |ζ|) ^ 2) with hle | hle
      · rw [max_eq_right hle, ← Real.rpow_natCast (2 * π * |ζ|) 2, ← Real.rpow_mul (by positivity),
          show ((2 : ℕ) : ℝ) * s = 2 * s by norm_num]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) _)
      · rw [max_eq_left hle, ← Real.rpow_natCast (2 * π * ‖ξ‖) 2,
          ← Real.rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * s = 2 * s by norm_num]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _)
    calc ((2 * π * ‖ξ‖) ^ 2 + (2 * π * ζ) ^ 2) ^ s * ‖φ.fourierLp ξ‖ ^ 2
        ≤ C * ((2 * π * ‖ξ‖) ^ (2 * s) + (2 * π * |ζ|) ^ (2 * s)) * ‖φ.fourierLp ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ = C * ((2 * π * ‖ξ‖) ^ (2 * s) * ‖φ.fourierLp ξ‖ ^ 2 +
            (2 * π * |ζ|) ^ (2 * s) * ‖φ.fourierLp ξ‖ ^ 2) := by ring

/-- At `ζ = 0`, `fiberFracForm s 0 φ = φ.fracSeminormSq` for `0 ≤ s`. -/
@[simp]
theorem fiberFracForm_zero {s : ℝ} (hs : 0 ≤ s) (φ : RealFracSobolev E_perp s) :
    fiberFracForm s 0 φ = φ.fracSeminormSq := by
  rw [fiberFracForm_def, fracSeminormSq_eq_integral hs]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  have h0 : ((2 * π * ‖ξ‖) ^ 2 + (2 * π * (0 : ℝ)) ^ 2) ^ s = (2 * π * ‖ξ‖) ^ (2 * s) := by
    rw [mul_zero, zero_pow two_ne_zero, add_zero,
      ← Real.rpow_natCast (2 * π * ‖ξ‖) 2, ← Real.rpow_mul (by positivity)]
    congr 2
  exact congrArg (· * ‖φ.fourierLp ξ‖ ^ 2) h0

/-- `fiberFracForm s ζ φ` is always at least `φ.fracSeminormSq`. -/
theorem fiberFracForm_ge_seminorm {s : ℝ} (hs : 0 ≤ s) (ζ : ℝ)
    (φ : RealFracSobolev E_perp s) :
    φ.fracSeminormSq ≤ fiberFracForm s ζ φ := by
  rw [← fiberFracForm_zero hs]
  refine integral_mono (integrable_fiberFracIntegrand hs 0 φ)
    (integrable_fiberFracIntegrand hs ζ φ) fun ξ ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact Real.rpow_le_rpow (by positivity)
    (by rw [mul_zero, zero_pow two_ne_zero, add_zero]; linarith [sq_nonneg (2 * π * ζ)]) hs

/-- Lower bound `(2π |ζ|)^{2s} ‖φ.toLp‖² ≤ fiberFracForm s ζ φ`. -/
theorem rpow_mul_norm_toLp_sq_le_fiberFracForm {s : ℝ} (hs : 0 ≤ s) (ζ : ℝ)
    (φ : RealFracSobolev E_perp s) :
    (2 * π * |ζ|) ^ (2 * s) * ‖φ.toLp‖ ^ 2 ≤ fiberFracForm s ζ φ := by
  have hnorm : ‖φ.toLp‖ ^ 2 = ∫ ξ : E_perp, ‖φ.fourierLp ξ‖ ^ 2 := by
    rw [← norm_fourierLp, lp_complex_norm_sq_eq]
  rw [hnorm, fiberFracForm_def, ← integral_const_mul]
  refine integral_mono ((Lp.memLp φ.fourierLp).norm.integrable_sq.const_mul _)
    (integrable_fiberFracIntegrand hs ζ φ) fun ξ ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hpow : (2 * π * |ζ|) ^ (2 * s) = ((2 * π * |ζ|) ^ 2) ^ s := by
    rw [← Real.rpow_natCast (2 * π * |ζ|) 2, ← Real.rpow_mul (by positivity)]
    congr 2
  rw [hpow, mul_pow (2 * π) |ζ| 2, sq_abs, ← mul_pow]
  exact Real.rpow_le_rpow (by positivity) (by linarith [sq_nonneg (2 * π * ‖ξ‖)]) hs

/-- Quadratic homogeneity of `fiberFracForm`. -/
@[simp]
theorem fiberFracForm_smul (s ζ c : ℝ) (φ : RealFracSobolev E_perp s) :
    fiberFracForm s ζ (c • φ) = c ^ 2 * fiberFracForm s ζ φ := by
  simp only [fiberFracForm_def, fourierLp_smul, ← integral_const_mul]
  refine integral_congr_ae (Lp.coeFn_smul (c : ℂ) φ.fourierLp |>.mono fun ξ hξ ↦ ?_)
  dsimp only
  rw [hξ, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow |c| ‖φ.fourierLp ξ‖ 2, sq_abs]
  ring

/-- Convexity of `φ ↦ fiberFracForm s ζ φ` for `0 ≤ s`. -/
theorem fiberFracForm_convexOn {s : ℝ} (hs : 0 ≤ s) (ζ : ℝ) :
    ConvexOn ℝ (Set.univ : Set (RealFracSobolev E_perp s)) (fiberFracForm s ζ) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  let w : E_perp → ℝ := fun ξ ↦ (((2 * π * ‖ξ‖) ^ 2 + (2 * π * ζ) ^ 2) ^ (s / 2))
  have hw_nn : ∀ ξ, 0 ≤ w ξ := fun ξ ↦ Real.rpow_nonneg (by positivity) _
  have hw_sq : ∀ ξ, w ξ ^ 2 = ((2 * π * ‖ξ‖) ^ 2 + (2 * π * ζ) ^ 2) ^ s := fun ξ ↦ by
    dsimp only [w]
    rw [← Real.rpow_natCast (((2 * π * ‖ξ‖) ^ 2 + (2 * π * ζ) ^ 2) ^ (s / 2)) 2,
      ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hmem : ∀ φ : RealFracSobolev E_perp s,
      MemLp (fun ξ : E_perp ↦ (w ξ : ℂ) * φ.fourierLp ξ) 2 volume := fun φ ↦ by
    have hm_w : AEStronglyMeasurable
        (fun ξ : E_perp ↦ (w ξ : ℂ) * φ.fourierLp ξ) volume :=
      (Complex.continuous_ofReal.comp
        (((((continuous_const.mul continuous_norm).pow 2).add continuous_const).rpow_const
          fun _ ↦ Or.inr (div_nonneg hs zero_le_two)))).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable φ.fourierLp)
    rw [memLp_two_iff_integrable_sq_norm hm_w]
    refine (integrable_fiberFracIntegrand hs ζ φ).congr (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn ξ), mul_pow (w ξ), ← hw_sq ξ]
  let Tfun : RealFracSobolev E_perp s → Lp ℂ 2 (volume : Measure E_perp) :=
    fun φ ↦ (hmem φ).toLp _
  have hT_ae : ∀ φ, (Tfun φ : E_perp → ℂ) =ᵐ[volume] fun ξ ↦ (w ξ : ℂ) * φ.fourierLp ξ :=
    fun φ ↦ (hmem φ).coeFn_toLp
  let T : RealFracSobolev E_perp s →ₗ[ℝ] Lp ℂ 2 (volume : Measure E_perp) :=
    { toFun := Tfun
      map_add' := fun φ₁ φ₂ ↦ Lp.ext <| by
        filter_upwards [hT_ae (φ₁ + φ₂), Lp.coeFn_add (Tfun φ₁) (Tfun φ₂),
          hT_ae φ₁, hT_ae φ₂, Lp.coeFn_add φ₁.fourierLp φ₂.fourierLp] with ξ h1 h2 h3 h4 h5
        change (Tfun (φ₁ + φ₂) : E_perp → ℂ) ξ = (Tfun φ₁ + Tfun φ₂ : Lp ℂ 2 volume) ξ
        rw [h1, h2, Pi.add_apply, h3, h4, fourierLp_add, h5, Pi.add_apply, mul_add]
      map_smul' := fun c φ ↦ Lp.ext <| by
        filter_upwards [hT_ae (c • φ), Lp.coeFn_smul c (Tfun φ),
          hT_ae φ, Lp.coeFn_smul (c : ℂ) φ.fourierLp] with ξ h1 h2 h3 h4
        change (Tfun (c • φ) : E_perp → ℂ) ξ = (c • Tfun φ : Lp ℂ 2 volume) ξ
        rw [h1, h2, Pi.smul_apply, Complex.real_smul, h3, fourierLp_smul, h4,
          Pi.smul_apply, smul_eq_mul]
        ring }
  have hT_norm : ∀ φ : RealFracSobolev E_perp s, fiberFracForm s ζ φ = ‖T φ‖ ^ 2 := fun φ ↦ by
    rw [fiberFracForm_def, lp_complex_norm_sq_eq]
    refine integral_congr_ae ((hT_ae φ).mono fun ξ hξ ↦ ?_)
    change ((2 * π * ‖ξ‖) ^ 2 + (2 * π * ζ) ^ 2) ^ s * ‖φ.fourierLp ξ‖ ^ 2 = ‖Tfun φ ξ‖ ^ 2
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn ξ), mul_pow (w ξ), ← hw_sq ξ]
  rw [hT_norm (a • u + b • v), hT_norm u, hT_norm v, map_add, map_smul, map_smul]
  have h1 : ‖a • T u + b • T v‖ ≤ a * ‖T u‖ + b * ‖T v‖ :=
    (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have h2 : (a * ‖T u‖ + b * ‖T v‖) ^ 2 ≤ a * ‖T u‖ ^ 2 + b * ‖T v‖ ^ 2 := by
    have hsq_nonneg : 0 ≤ a * b * (‖T u‖ - ‖T v‖) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    nlinarith
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- Continuity of `φ ↦ fiberFracForm s ζ φ` on `RealFracSobolev E_perp s` for `0 ≤ s`. -/
theorem continuous_fiberFracForm {s : ℝ} (hs : 0 ≤ s) (ζ : ℝ) :
    Continuous (fiberFracForm (E_perp := E_perp) s ζ) := by
  let w : E_perp → ℝ := fun ξ ↦ (((2 * π * ‖ξ‖) ^ 2 + (2 * π * ζ) ^ 2) ^ (s / 2))
  have hw_nn : ∀ ξ, 0 ≤ w ξ := fun ξ ↦ Real.rpow_nonneg (by positivity) _
  have hw_sq : ∀ ξ, w ξ ^ 2 = ((2 * π * ‖ξ‖) ^ 2 + (2 * π * ζ) ^ 2) ^ s := fun ξ ↦ by
    dsimp only [w]
    rw [← Real.rpow_natCast (((2 * π * ‖ξ‖) ^ 2 + (2 * π * ζ) ^ 2) ^ (s / 2)) 2,
      ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hmem : ∀ φ : RealFracSobolev E_perp s,
      MemLp (fun ξ : E_perp ↦ (w ξ : ℂ) * φ.fourierLp ξ) 2 volume := fun φ ↦ by
    have hm_w : AEStronglyMeasurable
        (fun ξ : E_perp ↦ (w ξ : ℂ) * φ.fourierLp ξ) volume :=
      (Complex.continuous_ofReal.comp
        (((((continuous_const.mul continuous_norm).pow 2).add continuous_const).rpow_const
          fun _ ↦ Or.inr (div_nonneg hs zero_le_two)))).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable φ.fourierLp)
    rw [memLp_two_iff_integrable_sq_norm hm_w]
    refine (integrable_fiberFracIntegrand hs ζ φ).congr (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn ξ), mul_pow (w ξ), ← hw_sq ξ]
  let Tfun : RealFracSobolev E_perp s → Lp ℂ 2 (volume : Measure E_perp) :=
    fun φ ↦ (hmem φ).toLp _
  have hT_ae : ∀ φ, (Tfun φ : E_perp → ℂ) =ᵐ[volume] fun ξ ↦ (w ξ : ℂ) * φ.fourierLp ξ :=
    fun φ ↦ (hmem φ).coeFn_toLp
  let C_bd : ℝ := Real.sqrt (2 ^ s * max 1 ((2 * π * |ζ|) ^ (2 * s)))
  have hC_nn : 0 ≤ C_bd := Real.sqrt_nonneg _
  let T : RealFracSobolev E_perp s →L[ℝ] Lp ℂ 2 (volume : Measure E_perp) :=
    LinearMap.mkContinuous
      { toFun := Tfun
        map_add' := fun φ₁ φ₂ ↦ Lp.ext <| by
          filter_upwards [hT_ae (φ₁ + φ₂), Lp.coeFn_add (Tfun φ₁) (Tfun φ₂),
            hT_ae φ₁, hT_ae φ₂, Lp.coeFn_add φ₁.fourierLp φ₂.fourierLp] with ξ h1 h2 h3 h4 h5
          change (Tfun (φ₁ + φ₂) : E_perp → ℂ) ξ = (Tfun φ₁ + Tfun φ₂ : Lp ℂ 2 volume) ξ
          rw [h1, h2, Pi.add_apply, h3, h4, fourierLp_add, h5, Pi.add_apply, mul_add]
        map_smul' := fun c φ ↦ Lp.ext <| by
          filter_upwards [hT_ae (c • φ), Lp.coeFn_smul c (Tfun φ),
            hT_ae φ, Lp.coeFn_smul (c : ℂ) φ.fourierLp] with ξ h1 h2 h3 h4
          change (Tfun (c • φ) : E_perp → ℂ) ξ = (c • Tfun φ : Lp ℂ 2 volume) ξ
          rw [h1, h2, Pi.smul_apply, Complex.real_smul, h3, fourierLp_smul, h4,
            Pi.smul_apply, smul_eq_mul]
          ring }
      C_bd
      (fun φ ↦ by
        have hsq : ‖Tfun φ‖ ^ 2 ≤ C_bd ^ 2 * ‖φ‖ ^ 2 := by
          have hnorm_T : ‖Tfun φ‖ ^ 2 = fiberFracForm s ζ φ := by
            rw [fiberFracForm_def, lp_complex_norm_sq_eq]
            refine integral_congr_ae ((hT_ae φ).mono fun ξ hξ ↦ ?_)
            change ‖Tfun φ ξ‖ ^ 2 = ((2 * π * ‖ξ‖) ^ 2 + (2 * π * ζ) ^ 2) ^ s * ‖φ.fourierLp ξ‖ ^ 2
            rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn ξ),
              mul_pow (w ξ), ← hw_sq ξ]
          rw [hnorm_T, Real.sq_sqrt (by positivity)]
          have hbound : fiberFracForm s ζ φ ≤
              2 ^ s * (φ.fracSeminormSq + (2 * π * |ζ|) ^ (2 * s) * ‖φ.toLp‖ ^ 2) := by
            rw [fiberFracForm_def, fracSeminormSq_eq_integral hs]
            have hnorm_f : ‖φ.toLp‖ ^ 2 = ∫ ξ : E_perp, ‖φ.fourierLp ξ‖ ^ 2 := by
              rw [← norm_fourierLp, lp_complex_norm_sq_eq]
            have hint_wf : Integrable (fun ξ : E_perp ↦
                (2 * π * ‖ξ‖) ^ (2 * s) * ‖φ.fourierLp ξ‖ ^ 2) volume := by
              refine ((Lp.memLp φ.weightedFourier).integrable_norm_rpow two_ne_zero
                ENNReal.ofNat_ne_top).congr ?_
              filter_upwards [weightedFourier_ae hs φ] with ξ hξ
              rw [hξ, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
                Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) s), mul_pow,
                ← Real.rpow_natCast ((2 * π * ‖ξ‖) ^ s) 2, ← Real.rpow_mul (by positivity)]
              congr 2; ring
            rw [hnorm_f, ← integral_const_mul, ← integral_add hint_wf
              ((Lp.memLp φ.fourierLp).norm.integrable_sq.const_mul _), ← integral_const_mul]
            refine integral_mono (integrable_fiberFracIntegrand hs ζ φ)
              ((hint_wf.add ((Lp.memLp φ.fourierLp).norm.integrable_sq.const_mul _)).const_mul _)
              fun ξ ↦ ?_
            have ha : 0 ≤ (2 * π * ‖ξ‖) ^ 2 := sq_nonneg _
            have hmax : (2 * π * ‖ξ‖) ^ 2 + (2 * π * ζ) ^ 2 ≤
                2 * max ((2 * π * ‖ξ‖) ^ 2) ((2 * π * |ζ|) ^ 2) := by
              have hsq_abs : (2 * π * ζ) ^ 2 = (2 * π * |ζ|) ^ 2 := by
                rw [mul_pow, mul_pow (2 * π) |ζ|, sq_abs]
              linarith [le_max_left ((2 * π * ‖ξ‖) ^ 2) ((2 * π * |ζ|) ^ 2),
                le_max_right ((2 * π * ‖ξ‖) ^ 2) ((2 * π * |ζ|) ^ 2)]
            have h1 : ((2 * π * ‖ξ‖) ^ 2 + (2 * π * ζ) ^ 2) ^ s ≤
                2 ^ s * ((2 * π * ‖ξ‖) ^ (2 * s) + (2 * π * |ζ|) ^ (2 * s)) := by
              have h2 := Real.rpow_le_rpow (by positivity) hmax hs
              rw [Real.mul_rpow zero_le_two (le_max_of_le_left ha)] at h2
              refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
              rcases le_total ((2 * π * ‖ξ‖) ^ 2) ((2 * π * |ζ|) ^ 2) with hle | hle
              · rw [max_eq_right hle, ← Real.rpow_natCast (2 * π * |ζ|) 2,
                  ← Real.rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * s = 2 * s by norm_num]
                exact le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) _)
              · rw [max_eq_left hle, ← Real.rpow_natCast (2 * π * ‖ξ‖) 2,
                  ← Real.rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * s = 2 * s by norm_num]
                exact le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _)
            calc ((2 * π * ‖ξ‖) ^ 2 + (2 * π * ζ) ^ 2) ^ s * ‖φ.fourierLp ξ‖ ^ 2
                ≤ 2 ^ s * ((2 * π * ‖ξ‖) ^ (2 * s) + (2 * π * |ζ|) ^ (2 * s)) *
                    ‖φ.fourierLp ξ‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
              _ = 2 ^ s * ((2 * π * ‖ξ‖) ^ (2 * s) * ‖φ.fourierLp ξ‖ ^ 2 +
                    (2 * π * |ζ|) ^ (2 * s) * ‖φ.fourierLp ξ‖ ^ 2) := by ring
          have hnorm_sum : φ.fracSeminormSq + ‖φ.toLp‖ ^ 2 = ‖φ‖ ^ 2 :=
            (norm_sq_eq φ).symm
          calc fiberFracForm s ζ φ
              ≤ 2 ^ s * (φ.fracSeminormSq + (2 * π * |ζ|) ^ (2 * s) * ‖φ.toLp‖ ^ 2) := hbound
            _ ≤ 2 ^ s * (max 1 ((2 * π * |ζ|) ^ (2 * s)) * (φ.fracSeminormSq + ‖φ.toLp‖ ^ 2)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [mul_add]
                exact add_le_add
                  (le_mul_of_one_le_left (fracSeminormSq_nonneg φ) (le_max_left _ _))
                  (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
            _ = 2 ^ s * max 1 ((2 * π * |ζ|) ^ (2 * s)) * ‖φ‖ ^ 2 := by
                rw [hnorm_sum, ← mul_assoc]
        exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC_nn (norm_nonneg φ))
          (hsq.trans_eq (mul_pow _ _ 2).symm))
  have hnorm_eq : fiberFracForm s ζ = fun φ : RealFracSobolev E_perp s ↦ ‖T φ‖ ^ 2 := by
    ext φ
    rw [fiberFracForm_def, lp_complex_norm_sq_eq]
    refine integral_congr_ae ((hT_ae φ).mono fun ξ hξ ↦ ?_)
    change ((2 * π * ‖ξ‖) ^ 2 + (2 * π * ζ) ^ 2) ^ s * ‖φ.fourierLp ξ‖ ^ 2 = ‖Tfun φ ξ‖ ^ 2
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn ξ), mul_pow (w ξ), ← hw_sq ξ]
  rw [hnorm_eq]
  exact T.continuous.norm.pow 2

/-- Weak sequential lower semicontinuity of `φ ↦ (fiberFracForm s ζ φ : EReal)` on
`RealFracSobolev E_perp s` for `0 ≤ s`. -/
theorem isWeakSeqLowerSemicontinuous_fiberFracForm {s : ℝ} (hs : 0 ≤ s) (ζ : ℝ) :
    TauCeti.IsWeakSeqLowerSemicontinuous
      (fun φ : RealFracSobolev E_perp s ↦ (fiberFracForm s ζ φ : EReal)) :=
  TauCeti.isWeakSeqLowerSemicontinuousOn_univ.mp
    ((fiberFracForm_convexOn hs ζ).isWeakSeqLowerSemicontinuousOn_coe isClosed_univ
      ((continuous_fiberFracForm hs ζ).lowerSemicontinuous.lowerSemicontinuousOn Set.univ))

/-- Continuity of `ζ ↦ fiberFracForm s ζ φ` (and in fact uniform Hölder estimate):
`|fiberFracForm s ζ₁ φ - fiberFracForm s ζ₂ φ| ≤ |(2π ζ₁)² - (2π ζ₂)²|^s ‖φ.toLp‖²`
for `0 < s < 1`. -/
theorem abs_fiberFracForm_sub_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (ζ₁ ζ₂ : ℝ)
    (φ : RealFracSobolev E_perp s) :
    |fiberFracForm s ζ₁ φ - fiberFracForm s ζ₂ φ| ≤
      |(2 * π * ζ₁) ^ 2 - (2 * π * ζ₂) ^ 2| ^ s * ‖φ.toLp‖ ^ 2 := by
  have hsub : fiberFracForm s ζ₁ φ - fiberFracForm s ζ₂ φ =
      ∫ ξ : E_perp,
        (((2 * π * ‖ξ‖) ^ 2 + (2 * π * ζ₁) ^ 2) ^ s -
          ((2 * π * ‖ξ‖) ^ 2 + (2 * π * ζ₂) ^ 2) ^ s) * ‖φ.fourierLp ξ‖ ^ 2 := by
    rw [fiberFracForm_def, fiberFracForm_def,
      ← integral_sub (integrable_fiberFracIntegrand hs₀.le ζ₁ φ)
        (integrable_fiberFracIntegrand hs₀.le ζ₂ φ)]
    exact integral_congr_ae (.of_forall fun ξ ↦ by
      change ((2 * π * ‖ξ‖) ^ 2 + (2 * π * ζ₁) ^ 2) ^ s * ‖φ.fourierLp ξ‖ ^ 2 -
        ((2 * π * ‖ξ‖) ^ 2 + (2 * π * ζ₂) ^ 2) ^ s * ‖φ.fourierLp ξ‖ ^ 2 = _
      ring)
  have hnorm : ‖φ.toLp‖ ^ 2 = ∫ ξ : E_perp, ‖φ.fourierLp ξ‖ ^ 2 := by
    rw [← norm_fourierLp, lp_complex_norm_sq_eq]
  rw [hsub, ← Real.norm_eq_abs, hnorm, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono
    (((integrable_fiberFracIntegrand hs₀.le ζ₁ φ).sub
      (integrable_fiberFracIntegrand hs₀.le ζ₂ φ)).congr (.of_forall fun ξ ↦ by
        change ((2 * π * ‖ξ‖) ^ 2 + (2 * π * ζ₁) ^ 2) ^ s * ‖φ.fourierLp ξ‖ ^ 2 -
          ((2 * π * ‖ξ‖) ^ 2 + (2 * π * ζ₂) ^ 2) ^ s * ‖φ.fourierLp ξ‖ ^ 2 = _
        ring) |>.norm)
    ((Lp.memLp φ.fourierLp).norm.integrable_sq.const_mul _) fun ξ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (‖φ.fourierLp ξ‖))]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hhol := Real.abs_rpow_sub_rpow_le
    (a := (2 * π * ‖ξ‖) ^ 2 + (2 * π * ζ₁) ^ 2)
    (b := (2 * π * ‖ξ‖) ^ 2 + (2 * π * ζ₂) ^ 2)
    (by positivity) (by positivity) hs₀.le hs₁.le
  simpa only [add_sub_add_left_eq_sub] using hhol

/-- Monotonicity of `fiberFracForm` in `|ζ|`: if `|ζ₁| ≤ |ζ₂|`, then
`fiberFracForm s ζ₁ φ ≤ fiberFracForm s ζ₂ φ`. -/
theorem fiberFracForm_le_of_abs_le {s : ℝ} (hs : 0 ≤ s) {ζ₁ ζ₂ : ℝ} (hζ : |ζ₁| ≤ |ζ₂|)
    (φ : RealFracSobolev E_perp s) :
    fiberFracForm s ζ₁ φ ≤ fiberFracForm s ζ₂ φ := by
  refine integral_mono (integrable_fiberFracIntegrand hs ζ₁ φ)
    (integrable_fiberFracIntegrand hs ζ₂ φ) fun ξ ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hsq : (2 * π * ζ₁) ^ 2 ≤ (2 * π * ζ₂) ^ 2 := by
    rw [mul_pow, mul_pow (2 * π) ζ₂, ← sq_abs ζ₁, ← sq_abs ζ₂]
    gcongr
  exact Real.rpow_le_rpow (by positivity) (by linarith) hs

/-- Evenness of `fiberFracForm` in `ζ`: `fiberFracForm s (-ζ) φ = fiberFracForm s ζ φ`. -/
@[simp]
theorem fiberFracForm_neg (s ζ : ℝ) (φ : RealFracSobolev E_perp s) :
    fiberFracForm s (-ζ) φ = fiberFracForm s ζ φ := by
  simp only [fiberFracForm_def, mul_neg, neg_sq]

/-- The **transverse fiber ground-state eigenvalue** at axial frequency `ζ : ℝ`:
`fiberEigval ω s ζ =
  sInf {fiberFracForm s ζ φ | φ ∈ zeroOutsideSubmodule E_perp s (closure ω) ∧ ‖φ.toLp‖ = 1}`. -/
def fiberEigval (ω : Set E_perp) (s : ℝ) (ζ : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ φ ∈ zeroOutsideSubmodule E_perp s (closure ω),
    ‖φ.toLp‖ = 1 ∧ fiberFracForm s ζ φ = r}

/-- Definitional formula for `fiberEigval`. -/
theorem fiberEigval_def (ω : Set E_perp) (s ζ : ℝ) :
    fiberEigval ω s ζ =
      sInf {r : ℝ | ∃ φ ∈ zeroOutsideSubmodule E_perp s (closure ω),
        ‖φ.toLp‖ = 1 ∧ fiberFracForm s ζ φ = r} := by
  unfold fiberEigval; rfl

/-- Nonemptiness of the unit-sphere Rayleigh set in `zeroOutsideSubmodule E_perp s (closure ω)` when
`ω` has nonempty interior. -/
private lemma fiberRayleighSet_nonempty {ω : Set E_perp} (hω_int : (interior ω).Nonempty)
    (s ζ : ℝ) :
    {r : ℝ | ∃ φ ∈ zeroOutsideSubmodule E_perp s (closure ω),
      ‖φ.toLp‖ = 1 ∧ fiberFracForm s ζ φ = r}.Nonempty := by
  obtain ⟨φ₀, _, _, hsupp, hint_pos⟩ :=
    exists_nonzero_supported_in_open (E := E_perp) (s := s) isOpen_interior hω_int
  have hnorm_pos : 0 < ‖φ₀.toLp‖ := by
    have hsq : ‖φ₀.toLp‖ ^ 2 = ∫ x, (φ₀ x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (.of_forall fun _ ↦ by simp [sq])
    have hne : ‖φ₀.toLp‖ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hsq; linarith
    exact lt_of_le_of_ne (norm_nonneg _) hne.symm
  let φ : RealFracSobolev E_perp s := ‖φ₀.toLp‖⁻¹ • φ₀
  have hφ_norm : ‖φ.toLp‖ = 1 := by
    rw [toLp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hφ_mem : φ ∈ zeroOutsideSubmodule E_perp s (closure ω) := by
    refine Submodule.smul_mem _ _ ?_
    rw [mem_zeroOutsideSubmodule_iff]
    filter_upwards [hsupp] with x hx hxcl
    exact hx fun hxint ↦ hxcl (subset_closure (interior_subset hxint))
  exact ⟨fiberFracForm s ζ φ, φ, hφ_mem, hφ_norm, rfl⟩

/-- Nonnegativity of `fiberEigval ω s ζ`. -/
theorem fiberEigval_nonneg (ω : Set E_perp) (s ζ : ℝ) : 0 ≤ fiberEigval ω s ζ := by
  refine Real.sInf_nonneg ?_
  rintro r ⟨φ, _, _, rfl⟩
  exact fiberFracForm_nonneg s ζ φ

/-- Rayleigh lower bound: `fiberEigval ω s ζ * ‖φ.toLp‖² ≤ fiberFracForm s ζ φ` for every
`φ ∈ zeroOutsideSubmodule E_perp s (closure ω)`. -/
theorem fiberEigval_mul_norm_sq_le {ω : Set E_perp} (s ζ : ℝ)
    {φ : RealFracSobolev E_perp s} (hφ : φ ∈ zeroOutsideSubmodule E_perp s (closure ω)) :
    fiberEigval ω s ζ * ‖φ.toLp‖ ^ 2 ≤ fiberFracForm s ζ φ := by
  by_cases h0 : ‖φ.toLp‖ = 0
  · rw [h0, zero_pow two_ne_zero, mul_zero]; exact fiberFracForm_nonneg s ζ φ
  · have hpos : 0 < ‖φ.toLp‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    let ψ : RealFracSobolev E_perp s := ‖φ.toLp‖⁻¹ • φ
    have hψ_mem : ψ ∈ zeroOutsideSubmodule E_perp s (closure ω) := Submodule.smul_mem _ _ hφ
    have hψ_norm : ‖ψ.toLp‖ = 1 := by
      rw [toLp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    have hbdd : BddBelow {r : ℝ | ∃ u ∈ zeroOutsideSubmodule E_perp s (closure ω),
        ‖u.toLp‖ = 1 ∧ fiberFracForm s ζ u = r} :=
      ⟨0, by rintro r ⟨u, _, _, rfl⟩; exact fiberFracForm_nonneg s ζ u⟩
    have hle : fiberEigval ω s ζ ≤ fiberFracForm s ζ ψ :=
      csInf_le hbdd ⟨ψ, hψ_mem, hψ_norm, rfl⟩
    rw [fiberFracForm_smul, inv_pow] at hle
    exact (le_div_iff₀ (pow_pos hpos 2)).mp (by simpa [div_eq_inv_mul] using hle)

/-- Evenness `fiberEigval ω s (-ζ) = fiberEigval ω s ζ`. -/
@[simp]
theorem fiberEigval_neg (ω : Set E_perp) (s ζ : ℝ) :
    fiberEigval ω s (-ζ) = fiberEigval ω s ζ := by
  simp only [fiberEigval_def, fiberFracForm_neg]

/-- Monotonicity of `fiberEigval` in `|ζ|`: if `|ζ₁| ≤ |ζ₂|`, then
`fiberEigval ω s ζ₁ ≤ fiberEigval ω s ζ₂`. -/
theorem fiberEigval_le_of_abs_le {ω : Set E_perp} (hω_int : (interior ω).Nonempty)
    {s : ℝ} (hs : 0 ≤ s) {ζ₁ ζ₂ : ℝ} (hζ : |ζ₁| ≤ |ζ₂|) :
    fiberEigval ω s ζ₁ ≤ fiberEigval ω s ζ₂ := by
  refine le_csInf (fiberRayleighSet_nonempty hω_int s ζ₂) ?_
  rintro r ⟨φ, hφ_mem, hφ_norm, rfl⟩
  have h1 := fiberEigval_mul_norm_sq_le s ζ₁ hφ_mem
  rw [hφ_norm, one_pow, mul_one] at h1
  exact h1.trans (fiberFracForm_le_of_abs_le hs hζ φ)

/-- Coercive lower bound `(2π |ζ|)^{2s} ≤ fiberEigval ω s ζ`. -/
theorem rpow_le_fiberEigval {ω : Set E_perp} (hω_int : (interior ω).Nonempty)
    {s : ℝ} (hs : 0 ≤ s) (ζ : ℝ) :
    (2 * π * |ζ|) ^ (2 * s) ≤ fiberEigval ω s ζ := by
  refine le_csInf (fiberRayleighSet_nonempty hω_int s ζ) ?_
  rintro r ⟨φ, _, hφ_norm, rfl⟩
  have h1 := rpow_mul_norm_toLp_sq_le_fiberFracForm hs ζ φ
  rwa [hφ_norm, one_pow, mul_one] at h1

/-- Coercive divergence `fiberEigval ω s ζ → ∞` as `|ζ| → ∞` (`0 < s`). -/
theorem fiberEigval_tendsto_atTop {ω : Set E_perp} (hω_int : (interior ω).Nonempty)
    {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ζ : ℝ ↦ fiberEigval ω s ζ) (Bornology.cobounded ℝ) atTop := by
  have habs : Tendsto (fun ζ : ℝ ↦ 2 * π * |ζ|) (Bornology.cobounded ℝ) atTop := by
    have hnorm : Tendsto (fun ζ : ℝ ↦ ‖ζ‖) (Bornology.cobounded ℝ) atTop :=
      tendsto_norm_cobounded_atTop
    simpa only [Real.norm_eq_abs] using hnorm.const_mul_atTop (by positivity)
  have hrpow : Tendsto (fun ζ : ℝ ↦ (2 * π * |ζ|) ^ (2 * s)) (Bornology.cobounded ℝ) atTop :=
    (tendsto_rpow_atTop (by linarith)).comp habs
  exact tendsto_atTop_mono (rpow_le_fiberEigval hω_int hs.le) hrpow

/-- Exact Hölder estimate for `fiberEigval ω s`:
`|fiberEigval ω s ζ₁ - fiberEigval ω s ζ₂| ≤ |(2π ζ₁)² - (2π ζ₂)²|^s` for `0 < s < 1`. -/
theorem abs_fiberEigval_sub_le {ω : Set E_perp} (hω_int : (interior ω).Nonempty)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (ζ₁ ζ₂ : ℝ) :
    |fiberEigval ω s ζ₁ - fiberEigval ω s ζ₂| ≤
      |(2 * π * ζ₁) ^ 2 - (2 * π * ζ₂) ^ 2| ^ s := by
  have hle : ∀ a b : ℝ,
      fiberEigval ω s a - fiberEigval ω s b ≤ |(2 * π * a) ^ 2 - (2 * π * b) ^ 2| ^ s := by
    intro a b
    rw [sub_le_iff_le_add]
    have hgoal : fiberEigval ω s a ≤
        fiberEigval ω s b + |(2 * π * a) ^ 2 - (2 * π * b) ^ 2| ^ s := by
      rw [← sub_le_iff_le_add]
      refine le_csInf (fiberRayleighSet_nonempty hω_int s b) ?_
      rintro r ⟨φ, hφ_mem, hφ_norm, rfl⟩
      have h1 := fiberEigval_mul_norm_sq_le s a hφ_mem
      rw [hφ_norm, one_pow, mul_one] at h1
      have h2 := abs_fiberFracForm_sub_le hs₀ hs₁ a b φ
      rw [hφ_norm, one_pow, mul_one] at h2
      linarith [(abs_le.mp h2).2]
    linarith
  rw [abs_le]
  refine ⟨?_, hle ζ₁ ζ₂⟩
  have hswap := hle ζ₂ ζ₁
  rw [abs_sub_comm] at hswap
  linarith

/-- Continuity of `ζ ↦ fiberEigval ω s ζ` for `0 < s < 1`. -/
theorem continuous_fiberEigval {ω : Set E_perp} (hω_int : (interior ω).Nonempty)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    Continuous (fiberEigval ω s) := by
  rw [continuous_iff_continuousAt]
  intro ζ₀
  have hlim : Tendsto (fun ζ : ℝ ↦ |(2 * π * ζ) ^ 2 - (2 * π * ζ₀) ^ 2| ^ s)
      (𝓝 ζ₀) (𝓝 0) := by
    have hc : Continuous (fun ζ : ℝ ↦ |(2 * π * ζ) ^ 2 - (2 * π * ζ₀) ^ 2|) := by fun_prop
    have h0 : Tendsto (fun ζ : ℝ ↦ |(2 * π * ζ) ^ 2 - (2 * π * ζ₀) ^ 2|) (𝓝 ζ₀) (𝓝 0) := by
      simpa using hc.continuousAt (x := ζ₀) |>.tendsto
    have hpow := (Real.continuous_rpow_const hs₀.le).continuousAt.tendsto.comp h0
    simpa only [Function.comp_def, Real.zero_rpow hs₀.ne'] using hpow
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ζ ↦ ?_) hlim
  rw [Real.norm_eq_abs]
  exact abs_fiberEigval_sub_le hω_int hs₀ hs₁ ζ ζ₀

/-- **Fiber ground-state eigenfunction attainment**: if `ω ⊆ E_perp` is bounded with nonempty
interior and `0 < s < 1`, then for every `ζ : ℝ` there exists a real
`φ : RealFracSobolev E_perp s` in `zeroOutsideSubmodule E_perp s (closure ω)` with `‖φ.toLp‖ = 1`
attaining `fiberFracForm s ζ φ = fiberEigval ω s ζ`. -/
theorem exists_fiberGroundState {ω : Set E_perp}
    (hω_bdd : Bornology.IsBounded ω) (hω_int : (interior ω).Nonempty)
    {s : ℝ} (hs₀ : 0 < s) (ζ : ℝ) :
    ∃ φ ∈ zeroOutsideSubmodule E_perp s (closure ω),
      ‖φ.toLp‖ = 1 ∧ fiberFracForm s ζ φ = fiberEigval ω s ζ := by
  obtain ⟨R, hR⟩ := hω_bdd.closure.subset_ball (0 : E_perp)
  let C : Set (RealFracSobolev E_perp s) :=
    {φ | φ ∈ zeroOutsideSubmodule E_perp s (closure ω) ∧ ‖φ.toLp‖ = 1}
  have hC_ne : C.Nonempty := by
    obtain ⟨_, φ, hφ_mem, hφ_norm, _⟩ := fiberRayleighSet_nonempty hω_int s ζ
    exact ⟨φ, hφ_mem, hφ_norm⟩
  have hC_wsc : TauCeti.IsWeakSeqClosed C := by
    rw [TauCeti.isWeakSeqClosed_iff]
    intro u φ hu hu_w
    have hu_mem : ∀ n, u n ∈ zeroOutsideSubmodule E_perp s (closure ω) := fun n ↦ (hu n).1
    have hu_norm : ∀ n, ‖(u n).toLp‖ = 1 := fun n ↦ (hu n).2
    have hwsc : TauCeti.IsWeakSeqClosed
        (zeroOutsideSubmodule E_perp s (closure ω) : Set (RealFracSobolev E_perp s)) :=
      (isClosed_zeroOutsideSubmodule s (closure ω)).isWeakSeqClosed_of_convex
        (zeroOutsideSubmodule E_perp s (closure ω)).convex
    rw [TauCeti.isWeakSeqClosed_iff] at hwsc
    have hφ_mem : φ ∈ zeroOutsideSubmodule E_perp s (closure ω) := hwsc hu_mem hu_w
    refine ⟨hφ_mem, ?_⟩
    have hrell := tendsto_setIntegral_sq_sub_zero_of_weak hs₀ R hu_w
    have hnorm_sub : ∀ n, ‖(u n - φ).toLp‖ ^ 2 =
        ∫ x in ball (0 : E_perp) R, ((u n).toLp x - φ.toLp x) ^ 2 := fun n ↦ by
      have hsub_mem : u n - φ ∈ zeroOutsideSubmodule E_perp s (closure ω) :=
        (zeroOutsideSubmodule E_perp s (closure ω)).sub_mem (hu_mem n) hφ_mem
      have hsq : ‖(u n - φ).toLp‖ ^ 2 = ∫ x, ((u n).toLp x - φ.toLp x) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ((Lp.coeFn_sub (u n).toLp φ.toLp).mono fun x hx ↦ ?_)
        change ⟪(u n - φ).toLp x, (u n - φ).toLp x⟫_ℝ = _
        rw [toLp_sub, hx, Pi.sub_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      rw [hsq]
      have hint : Integrable (fun x : E_perp ↦ ((u n).toLp x - φ.toLp x) ^ 2) volume := by
        refine ((Lp.memLp (u n - φ).toLp).integrable_sq).congr ?_
        filter_upwards [Lp.coeFn_sub (u n).toLp φ.toLp] with x hx
        rw [toLp_sub, hx, Pi.sub_apply]
      have hcompl : ∫ x in (ball (0 : E_perp) R)ᶜ, ((u n).toLp x - φ.toLp x) ^ 2 = 0 := by
        refine setIntegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [mem_zeroOutsideSubmodule_iff.mp hsub_mem,
          Lp.coeFn_sub (u n).toLp φ.toLp] with x h1 h2 hxc
        have hx_not : x ∉ closure ω := fun hxw ↦ hxc (hR hxw)
        have h0 : (u n - φ).toLp x = 0 := h1 hx_not
        rw [toLp_sub, h2, Pi.sub_apply] at h0
        rw [h0, zero_pow two_ne_zero]
      rw [← integral_add_compl isOpen_ball.measurableSet hint, hcompl, add_zero]
    have htoLp_tend : Tendsto (fun n ↦ (u n).toLp) atTop (𝓝 φ.toLp) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq : Tendsto (fun n ↦ ‖(u n).toLp - φ.toLp‖ ^ 2) atTop (𝓝 0) :=
        hrell.congr fun n ↦ by rw [← toLp_sub, hnorm_sub n]
      simpa [Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto 0).comp hsq |>.congr fun n ↦
          Real.sqrt_sq (norm_nonneg _)
    have hnorm_tend : Tendsto (fun n ↦ ‖(u n).toLp‖) atTop (𝓝 ‖φ.toLp‖) :=
      htoLp_tend.norm
    exact tendsto_nhds_unique hnorm_tend
      (tendsto_const_nhds.congr fun n ↦ (hu_norm n).symm)
  have hC_coerc : TauCeti.IsNormCoerciveOn
      (fun φ : RealFracSobolev E_perp s ↦ (fiberFracForm s ζ φ : EReal)) C := by
    rw [TauCeti.isNormCoerciveOn_iff]
    intro r
    rw [Metric.isBounded_iff_subset_closedBall (0 : RealFracSobolev E_perp s)]
    rcases le_or_gt r 0 with hr | hr
    · refine ⟨1, fun φ ⟨hφ, hle⟩ ↦ ?_⟩
      rw [mem_closedBall_zero_iff]
      have hge := fiberFracForm_ge_seminorm hs₀.le ζ φ
      have hns := norm_sq_eq φ
      have hnorm_1 : ‖φ.toLp‖ = 1 := hφ.2
      rw [hnorm_1, one_pow] at hns
      have hfin : fiberFracForm s ζ φ ≤ r := EReal.coe_le_coe_iff.mp hle
      have hsq : ‖φ‖ ^ 2 ≤ 1 := by linarith [fracSeminormSq_nonneg φ]
      exact (sq_le_one_iff_abs_le_one ‖φ‖).mp hsq |> abs_le.mp |>.2
    · refine ⟨√(r + 1), fun φ ⟨hφ, hle⟩ ↦ ?_⟩
      rw [mem_closedBall_zero_iff]
      have hge := fiberFracForm_ge_seminorm hs₀.le ζ φ
      have hns := norm_sq_eq φ
      have hnorm_1 : ‖φ.toLp‖ = 1 := hφ.2
      rw [hnorm_1, one_pow] at hns
      have hfin : fiberFracForm s ζ φ ≤ r := EReal.coe_le_coe_iff.mp hle
      have hsq : ‖φ‖ ^ 2 ≤ r + 1 := by linarith
      exact Real.le_sqrt_of_sq_le hsq
  have hE : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (RealFracSobolev E_perp s)) :=
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
  obtain ⟨φ, hφ_C, hφ_min, -⟩ := TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
    hE hC_ne hC_wsc
    ((isWeakSeqLowerSemicontinuous_fiberFracForm hs₀.le ζ).isWeakSeqLowerSemicontinuousOn C)
    (Or.inr hC_coerc)
  refine ⟨φ, hφ_C.1, hφ_C.2, ?_⟩
  have hle_all : ∀ r ∈ {r : ℝ | ∃ ψ ∈ zeroOutsideSubmodule E_perp s (closure ω),
      ‖ψ.toLp‖ = 1 ∧ fiberFracForm s ζ ψ = r}, fiberFracForm s ζ φ ≤ r := by
    rintro r ⟨ψ, hψ_mem, hψ_norm, rfl⟩
    exact EReal.coe_le_coe_iff.mp (hφ_min ⟨hψ_mem, hψ_norm⟩)
  exact le_antisymm (le_csInf (fiberRayleighSet_nonempty hω_int s ζ) hle_all)
    (by
      have h1 := fiberEigval_mul_norm_sq_le s ζ hφ_C.1
      rwa [hφ_C.2, one_pow, mul_one] at h1)

end FiberSpectrum

/-! ### Part 2: Symmetric Narrow-Band Weyl Wave Packets -/

section NarrowBandWavePackets

variable {E_perp : Type*} [NormedAddCommGroup E_perp] [InnerProductSpace ℝ E_perp]
  [FiniteDimensional ℝ E_perp] [MeasurableSpace E_perp] [BorelSpace E_perp]

/-- Helper: build an `L²`-normalized real Schwartz function `ψ : RealFracSobolev ℝ s` whose
Fourier transform `ψ.fourierLp` is supported in `[-ζ₀ - δ, -ζ₀ + δ] ∪ [ζ₀ - δ, ζ₀ + δ]`,
for `0 < δ` and `0 ≤ ζ₀`. When `0 < ζ₀` and `δ ≤ ζ₀ / 2`, we symmetrize a translated bump
around `±ζ₀`; when `ζ₀ = 0`, we use an even bump around `0`. -/
private lemma exists_real_schwartz_bandlimited_unit (s : ℝ) {ζ₀ δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : RealFracSobolev ℝ s, ‖ψ.toLp‖ = 1 ∧
      ∀ᵐ ζ : ℝ ∂volume, ζ ∉ (closedBall ζ₀ δ ∪ closedBall (-ζ₀) δ) → ψ.fourierLp ζ = 0 := by
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := δ / 2, rOut := δ, rIn_pos := half_pos hδ, rIn_lt_rOut := half_lt_self hδ }
  let g_base : ℝ → ℝ := fun θ ↦ b (θ - ζ₀) + b (θ + ζ₀)
  have hg_cont : ContDiff ℝ (⊤ : ℕ∞) g_base :=
    (b.contDiff.comp (contDiff_id.sub contDiff_const)).add
      (b.contDiff.comp (contDiff_id.add contDiff_const))
  have hg_cs : HasCompactSupport g_base :=
    (b.hasCompactSupport.comp_homeomorph (Homeomorph.subRight ζ₀)).add
      (b.hasCompactSupport.comp_homeomorph (Homeomorph.addRight ζ₀))
  have hg_even : ∀ θ : ℝ, g_base (-θ) = g_base θ := fun θ ↦ by
    dsimp only [g_base]
    rw [show -θ - ζ₀ = -(θ + ζ₀) by ring, show -θ + ζ₀ = -(θ - ζ₀) by ring, b.neg, b.neg,
      add_comm]
  let gC : ℝ → ℂ := fun θ ↦ (g_base θ : ℂ)
  have hgC_cont : ContDiff ℝ (⊤ : ℕ∞) gC := Complex.ofRealCLM.contDiff.comp hg_cont
  have hgC_cs : HasCompactSupport gC := hg_cs.comp_left Complex.ofReal_zero
  let gS : 𝓢(ℝ, ℂ) := hgC_cs.toSchwartzMap hgC_cont
  let ψC : 𝓢(ℝ, ℂ) := 𝓕⁻ gS
  have hFψC : ∀ θ : ℝ, 𝓕 (ψC : ℝ → ℂ) θ = g_base θ := fun θ ↦ by
    change 𝓕 ((𝓕⁻ gS : 𝓢(ℝ, ℂ)) : ℝ → ℂ) θ = g_base θ
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
    exact HasCompactSupport.toSchwartzMap_toFun hgC_cs hgC_cont θ
  have hψC_real : ∀ z : ℝ, (ψC z).im = 0 := fun z ↦ by
    have hinv : ψC z = ∫ θ : ℝ, 𝐞 (⟪z, θ⟫_ℝ) • (g_base θ : ℂ) := by
      have h1 : ψC z = (𝓕⁻ (gS : ℝ → ℂ)) z := congrFun (SchwartzMap.fourierInv_coe gS) z
      rw [h1, Real.fourierInv_eq]
      refine integral_congr_ae (.of_forall fun θ ↦ ?_)
      simp only [gS, gC, HasCompactSupport.toSchwartzMap_toFun]
      rw [real_inner_comm]
    have hconj : star (ψC z) = ψC z := by
      rw [hinv, show star (∫ θ : ℝ, 𝐞 (⟪z, θ⟫_ℝ) • (g_base θ : ℂ)) =
          ∫ θ : ℝ, star (𝐞 (⟪z, θ⟫_ℝ) • (g_base θ : ℂ)) from integral_conj.symm]
      have hsub : (∫ θ : ℝ, star (𝐞 (⟪z, θ⟫_ℝ) • (g_base θ : ℂ))) =
          ∫ θ : ℝ, 𝐞 (⟪z, -θ⟫_ℝ) • (g_base (-θ) : ℂ) := by
        refine integral_congr_ae (.of_forall fun θ ↦ ?_)
        dsimp only
        rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, star_mul, mul_comm,
          RCLike.star_def, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv,
          inner_neg_right, hg_even θ]
      rw [hsub]
      exact (Measure.measurePreserving_neg volume).integral_comp
        (Homeomorph.neg ℝ).measurableEmbedding
        (fun θ : ℝ ↦ 𝐞 (⟪z, θ⟫_ℝ) • (g_base θ : ℂ))
    exact Complex.conj_eq_iff_im.mp hconj
  let ψ_raw : ℝ → ℝ := fun z ↦ (ψC z).re
  have hψ_coe : ∀ z : ℝ, (ψ_raw z : ℂ) = ψC z := fun z ↦ by
    apply Complex.ext
    · rfl
    · simp [hψC_real z]
  have hψ_mem2 : MemLp ψ_raw 2 volume := by
    simpa [ψ_raw, Function.comp_def] using Complex.reCLM.comp_memLp' (ψC.memLp 2 volume)
  have hofReal : Complex.ofRealCLM.compLp (hψ_mem2.toLp ψ_raw) = ψC.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (hψ_mem2.toLp ψ_raw),
      hψ_mem2.coeFn_toLp, ψC.coeFn_toLp 2 volume] with z h1 h2 h3
    rw [h1, Complex.ofRealCLM_apply, h2, hψ_coe, h3]
  have hψ_sob : TemperedDistribution.MemSobolev s 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (hψ_mem2.toLp ψ_raw))) := by
    rw [hofReal, Lp.toTemperedDistribution_toLp_eq (p := 2)]
    exact ψC.memSobolev
  let ψ₀ : RealFracSobolev ℝ s := ⟨hψ_mem2.toLp ψ_raw, hψ_sob⟩
  have hψ₀_F : ψ₀.fourierLp =ᵐ[volume] fun θ : ℝ ↦ (g_base θ : ℂ) := by
    have h1 : ψ₀.fourierLp = (𝓕 ψC).toLp 2 volume := by
      rw [fourierLp_def, show ψ₀.toLp = hψ_mem2.toLp ψ_raw from rfl, hofReal,
        SchwartzMap.toLp_fourier_eq]
    rw [h1]
    filter_upwards [(𝓕 ψC).coeFn_toLp 2 volume] with θ hθ
    rw [hθ, SchwartzMap.fourier_coe, hFψC θ]
  have hnorm_pos : 0 < ‖ψ₀.toLp‖ := by
    have hint_g : Integrable (fun θ : ℝ ↦ g_base θ ^ 2) volume :=
      (hg_cont.continuous.pow 2).integrable_of_hasCompactSupport
        (hg_cs.comp_left (zero_pow two_ne_zero))
    have hball_pos : (0 : ℝ) < volume.real (ball ζ₀ (δ / 2)) :=
      ENNReal.toReal_pos (measure_ball_pos volume ζ₀ (half_pos hδ)).ne' measure_ball_lt_top.ne
    have hg_pos : 0 < ∫ θ : ℝ, g_base θ ^ 2 := by
      refine hball_pos.trans_le ?_
      calc volume.real (ball ζ₀ (δ / 2)) = ∫ _ in ball ζ₀ (δ / 2), (1 : ℝ) := by simp
        _ ≤ ∫ θ in ball ζ₀ (δ / 2), g_base θ ^ 2 := by
            refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
              hint_g.integrableOn isOpen_ball.measurableSet fun θ hθ ↦ ?_
            have hsub : θ - ζ₀ ∈ closedBall (0 : ℝ) (δ / 2) := by
              rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
              exact (mem_ball_iff_norm.mp hθ).le
            have hb1 : b (θ - ζ₀) = 1 := b.one_of_mem_closedBall hsub
            have hge1 : 1 ≤ g_base θ := by
              dsimp only [g_base]; rw [hb1]; linarith [b.nonneg (x := θ + ζ₀)]
            nlinarith
        _ ≤ ∫ θ, g_base θ ^ 2 := setIntegral_le_integral hint_g (.of_forall fun _ ↦ sq_nonneg _)
    have hnorm_sq : ‖ψ₀.toLp‖ ^ 2 = ∫ θ : ℝ, g_base θ ^ 2 := by
      rw [← norm_fourierLp, lp_complex_norm_sq_eq]
      refine integral_congr_ae (hψ₀_F.mono fun θ hθ ↦ ?_)
      change ‖ψ₀.fourierLp θ‖ ^ 2 = g_base θ ^ 2
      rw [hθ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hne : ‖ψ₀.toLp‖ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hnorm_sq; linarith
    exact lt_of_le_of_ne (norm_nonneg _) hne.symm
  let ψ : RealFracSobolev ℝ s := ‖ψ₀.toLp‖⁻¹ • ψ₀
  refine ⟨ψ, ?_, ?_⟩
  · rw [toLp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  · filter_upwards [Lp.coeFn_smul ((‖ψ₀.toLp‖⁻¹ : ℝ) : ℂ) ψ₀.fourierLp, hψ₀_F] with ζ hsm hF hnot
    rw [fourierLp_smul, hsm, Pi.smul_apply, smul_eq_mul, hF]
    have h1 : ζ - ζ₀ ∉ Function.support b := fun hs1 ↦ hnot (Or.inl <| by
      have hcb := b.support_eq ▸ hs1
      rw [mem_ball_zero_iff] at hcb
      rw [mem_closedBall]
      exact hcb.le)
    have h2 : ζ + ζ₀ ∉ Function.support b := fun hs2 ↦ hnot (Or.inr <| by
      have hcb := b.support_eq ▸ hs2
      rw [mem_ball_zero_iff] at hcb
      rw [mem_closedBall, Real.dist_eq, sub_neg_eq_add]
      exact hcb.le)
    rw [Function.notMem_support] at h1 h2
    simp [g_base, h1, h2]

private lemma fourier_ortho_of_disjoint_freq {s : ℝ} {ψ₁ ψ₂ : RealFracSobolev ℝ s}
    {S₁ S₂ : Set ℝ} (hdisj : Disjoint S₁ S₂)
    (h1 : ∀ᵐ ζ : ℝ ∂volume, ζ ∉ S₁ → ψ₁.fourierLp ζ = 0)
    (h2 : ∀ᵐ ζ : ℝ ∂volume, ζ ∉ S₂ → ψ₂.fourierLp ζ = 0) :
    ⟪ψ₁.toLp, ψ₂.toLp⟫_ℝ = 0 := by
  have hC_inner : ⟪Complex.ofRealCLM.compLp ψ₁.toLp, Complex.ofRealCLM.compLp ψ₂.toLp⟫_ℂ = 0 := by
    rw [← Lp.inner_fourier_eq, ← fourierLp_def, ← fourierLp_def, L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h1, h2] with ζ h1ζ h2ζ
    by_cases hm1 : ζ ∈ S₁
    · have hm2 : ζ ∉ S₂ := Set.disjoint_left.mp hdisj hm1
      rw [h2ζ hm2, inner_zero_right]
      rfl
    · rw [h1ζ hm1, inner_zero_left]
      rfl
  have h_eq : (⟪ψ₁.toLp, ψ₂.toLp⟫_ℝ : ℂ) =
      ⟪Complex.ofRealCLM.compLp ψ₁.toLp, Complex.ofRealCLM.compLp ψ₂.toLp⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    change Complex.ofRealCLM (∫ z, ⟪ψ₁.toLp z, ψ₂.toLp z⟫_ℝ) = _
    rw [← Complex.ofRealCLM.integral_comp_comm (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp ψ₁.toLp,
      Complex.ofRealCLM.coeFn_compLp ψ₂.toLp] with z hz1 hz2
    rw [hz1, hz2, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply,
      RCLike.inner_apply, RCLike.inner_apply, conj_trivial, Complex.conj_ofReal]
    exact Complex.ofReal_mul _ _
  rw [hC_inner] at h_eq
  exact Complex.ofReal_eq_zero.mp h_eq

private lemma productTensorFrac_fracSeminormSq_eq {s : ℝ} (hs₀ : 0 < s)
    (φ : RealFracSobolev E_perp s) (ψ : RealFracSobolev ℝ s) :
    (productTensorFrac hs₀.le φ ψ).fracSeminormSq =
      ∫ ζ : ℝ, fiberFracForm s ζ φ * ‖ψ.fourierLp ζ‖ ^ 2 := by
  rw [fracSeminormSq_eq_integral hs₀.le]
  have hcongr : (∫ ξ : WithLp 2 (E_perp × ℝ),
        (2 * π * ‖ξ‖) ^ (2 * s) * ‖(productTensorFrac hs₀.le φ ψ).fourierLp ξ‖ ^ 2) =
      ∫ ξ : WithLp 2 (E_perp × ℝ),
        ((2 * π * ‖ξ.fst‖) ^ 2 + (2 * π * ξ.snd) ^ 2) ^ s *
          (‖φ.fourierLp ξ.fst‖ ^ 2 * ‖ψ.fourierLp ξ.snd‖ ^ 2) := by
    refine integral_congr_ae ((productTensorFrac_fourierLp_ae hs₀.le φ ψ).mono fun ξ hξ ↦ ?_)
    dsimp only
    rw [hξ, norm_mul, mul_pow]
    congr 1
    have hsq : (2 * π * ‖ξ‖) ^ 2 = (2 * π * ‖ξ.fst‖) ^ 2 + (2 * π * ξ.snd) ^ 2 := by
      rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
      ring
    have hpow : (2 * π * ‖ξ‖) ^ (2 * s) = ((2 * π * ‖ξ‖) ^ 2) ^ s := by
      rw [← Real.rpow_natCast (2 * π * ‖ξ‖) 2, ← Real.rpow_mul (by positivity)]
      congr 2
    rw [hpow, hsq]
  rw [hcongr]
  have hint_prod_w : Integrable
      (fun ξ : WithLp 2 (E_perp × ℝ) ↦
        ((2 * π * ‖ξ.fst‖) ^ 2 + (2 * π * ξ.snd) ^ 2) ^ s *
          (‖φ.fourierLp ξ.fst‖ ^ 2 * ‖ψ.fourierLp ξ.snd‖ ^ 2)) volume := by
    have hint_wf : Integrable (fun ξ : WithLp 2 (E_perp × ℝ) ↦
        (2 * π * ‖ξ‖) ^ (2 * s) * ‖(productTensorFrac hs₀.le φ ψ).fourierLp ξ‖ ^ 2) volume := by
      refine ((Lp.memLp (productTensorFrac hs₀.le φ ψ).weightedFourier).integrable_norm_rpow
        two_ne_zero ENNReal.ofNat_ne_top).congr ?_
      filter_upwards [weightedFourier_ae hs₀.le (productTensorFrac hs₀.le φ ψ)] with ξ hξ
      rw [hξ, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) s), mul_pow,
        ← Real.rpow_natCast ((2 * π * ‖ξ‖) ^ s) 2, ← Real.rpow_mul (by positivity)]
      congr 2; ring
    refine hint_wf.congr ((productTensorFrac_fourierLp_ae hs₀.le φ ψ).mono fun ξ hξ ↦ ?_)
    dsimp only
    rw [hξ, norm_mul, mul_pow]
    congr 1
    have hsq : (2 * π * ‖ξ‖) ^ 2 = (2 * π * ‖ξ.fst‖) ^ 2 + (2 * π * ξ.snd) ^ 2 := by
      rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
      ring
    have hpow : (2 * π * ‖ξ‖) ^ (2 * s) = ((2 * π * ‖ξ‖) ^ 2) ^ s := by
      rw [← Real.rpow_natCast (2 * π * ‖ξ‖) 2, ← Real.rpow_mul (by positivity)]
      congr 2
    rw [hpow, hsq]
  have hmp : MeasurePreserving (fun p : E_perp × ℝ ↦ WithLp.toLp 2 p)
      (volume.prod volume) volume := by
    rw [← Measure.volume_eq_prod]
    exact WithLp.volume_preserving_toLp E_perp ℝ
  have hemb : MeasurableEmbedding (fun p : E_perp × ℝ ↦ WithLp.toLp 2 p) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E_perp ℝ).symm.toHomeomorph.measurableEmbedding
  have hint_p : Integrable
      (fun p : E_perp × ℝ ↦
        ((2 * π * ‖p.1‖) ^ 2 + (2 * π * p.2) ^ 2) ^ s *
          (‖φ.fourierLp p.1‖ ^ 2 * ‖ψ.fourierLp p.2‖ ^ 2)) (volume.prod volume) :=
    hmp.integrable_comp_emb hemb |>.mpr hint_prod_w
  have hcomp_int :
      (∫ ξ : WithLp 2 (E_perp × ℝ),
        ((2 * π * ‖ξ.fst‖) ^ 2 + (2 * π * ξ.snd) ^ 2) ^ s *
          (‖φ.fourierLp ξ.fst‖ ^ 2 * ‖ψ.fourierLp ξ.snd‖ ^ 2)) =
      ∫ p : E_perp × ℝ,
        ((2 * π * ‖p.1‖) ^ 2 + (2 * π * p.2) ^ 2) ^ s *
          (‖φ.fourierLp p.1‖ ^ 2 * ‖ψ.fourierLp p.2‖ ^ 2) ∂(volume.prod volume) :=
    (hmp.integral_comp hemb
      (fun ξ : WithLp 2 (E_perp × ℝ) ↦
        ((2 * π * ‖ξ.fst‖) ^ 2 + (2 * π * ξ.snd) ^ 2) ^ s *
          (‖φ.fourierLp ξ.fst‖ ^ 2 * ‖ψ.fourierLp ξ.snd‖ ^ 2))).symm
  rw [hcomp_int, integral_prod_symm _ hint_p]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  dsimp only [fiberFracForm]
  rw [← integral_mul_const]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  ring

/-- **Single narrow-band Weyl wave packet** near axial frequency `ζ₀`: for bounded `ω` with
nonempty interior, `0 < s < 1`, and `0 < ε`, for any `δ₀ > 0` there exist
`0 < δ ≤ δ₀`, a transverse eigenfunction `φ`, and an `L²`-normalized bandlimited axial packet `ψ`
whose tensor product `u = productTensorFrac hs₀.le φ ψ` lies in
`zeroOutsideSubmodule (WithLp 2 (E_perp × ℝ)) s (closure (cylinderSet E_perp ω))`, has
`‖u.toLp‖ = 1`, and satisfies `u.fracSeminormSq ≤ fiberEigval ω s ζ₀ + ε`. -/
theorem exists_narrowBandWavePacket_within {ω : Set E_perp}
    (hω_bdd : Bornology.IsBounded ω) (hω_int : (interior ω).Nonempty)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {ζ₀ ε δ₀ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ₀) :
    ∃ (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ δ₀) (φ : RealFracSobolev E_perp s)
      (ψ : RealFracSobolev ℝ s),
      φ ∈ zeroOutsideSubmodule E_perp s (closure ω) ∧
      ‖φ.toLp‖ = 1 ∧ ‖ψ.toLp‖ = 1 ∧
      (∀ᵐ ζ : ℝ ∂volume, ζ ∉ (closedBall ζ₀ δ ∪ closedBall (-ζ₀) δ) → ψ.fourierLp ζ = 0) ∧
      productTensorFrac hs₀.le φ ψ ∈
        zeroOutsideSubmodule (WithLp 2 (E_perp × ℝ)) s (closure (cylinderSet E_perp ω)) ∧
      ‖(productTensorFrac hs₀.le φ ψ).toLp‖ = 1 ∧
      (productTensorFrac hs₀.le φ ψ).fracSeminormSq ≤ fiberEigval ω s ζ₀ + ε := by
  obtain ⟨φ, hφ_mem, hφ_norm, hφ_min⟩ :=
    exists_fiberGroundState hω_bdd hω_int hs₀ ζ₀
  have hcont : ContinuousAt (fun ζ : ℝ ↦ fiberFracForm s ζ φ) ζ₀ := by
    have hlim : Tendsto (fun ζ : ℝ ↦ |(2 * π * ζ) ^ 2 - (2 * π * ζ₀) ^ 2| ^ s * ‖φ.toLp‖ ^ 2)
        (𝓝 ζ₀) (𝓝 0) := by
      have hc : Continuous (fun ζ : ℝ ↦ |(2 * π * ζ) ^ 2 - (2 * π * ζ₀) ^ 2|) := by fun_prop
      have h0 : Tendsto (fun ζ : ℝ ↦ |(2 * π * ζ) ^ 2 - (2 * π * ζ₀) ^ 2|) (𝓝 ζ₀) (𝓝 0) := by
        simpa using hc.continuousAt (x := ζ₀) |>.tendsto
      have hpow := ((Real.continuous_rpow_const hs₀.le).continuousAt.tendsto.comp h0).mul_const
        (‖φ.toLp‖ ^ 2)
      simpa only [Function.comp_def, Real.zero_rpow hs₀.ne', zero_mul] using hpow
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ζ ↦ ?_) hlim
    rw [Real.norm_eq_abs]
    exact abs_fiberFracForm_sub_le hs₀ hs₁ ζ ζ₀ φ
  obtain ⟨δ_raw, hδ_raw, hball⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let δ : ℝ := min δ₀ (δ_raw / 2)
  have hδ : 0 < δ := lt_min hδ₀ (half_pos hδ_raw)
  have hδ_le : δ ≤ δ₀ := min_le_left _ _
  have hδ_lt : δ < δ_raw := (min_le_right _ _).trans_lt (half_lt_self hδ_raw)
  obtain ⟨ψ, hψ_norm, hψ_supp⟩ := exists_real_schwartz_bandlimited_unit s (ζ₀ := ζ₀) hδ
  refine ⟨δ, hδ, hδ_le, φ, ψ, hφ_mem, hφ_norm, hψ_norm, hψ_supp,
    productTensorFrac_mem_zeroOutside hs₀.le hφ_mem ψ, ?_, ?_⟩
  · rw [norm_toLp_productTensorFrac, hφ_norm, hψ_norm, mul_one]
  · rw [productTensorFrac_fracSeminormSq_eq hs₀ φ ψ]
    have hψ_norm_sq : ∫ ζ : ℝ, ‖ψ.fourierLp ζ‖ ^ 2 = 1 := by
      rw [← lp_complex_norm_sq_eq, norm_fourierLp, hψ_norm, one_pow]
    have hint_lhs : Integrable (fun ζ : ℝ ↦ fiberFracForm s ζ φ * ‖ψ.fourierLp ζ‖ ^ 2) volume := by
      have hint_w : Integrable
          (fun ξ : WithLp 2 (E_perp × ℝ) ↦
            (2 * π * ‖ξ‖) ^ (2 * s) * ‖(productTensorFrac hs₀.le φ ψ).fourierLp ξ‖ ^ 2) volume := by
        refine ((Lp.memLp (productTensorFrac hs₀.le φ ψ).weightedFourier).integrable_norm_rpow
          two_ne_zero ENNReal.ofNat_ne_top).congr ?_
        filter_upwards [weightedFourier_ae hs₀.le (productTensorFrac hs₀.le φ ψ)] with ξ hξ
        rw [hξ, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
          Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) s), mul_pow,
          ← Real.rpow_natCast ((2 * π * ‖ξ‖) ^ s) 2, ← Real.rpow_mul (by positivity)]
        congr 2; ring
      have hint_prod : Integrable
          (fun ξ : WithLp 2 (E_perp × ℝ) ↦
            ((2 * π * ‖ξ.fst‖) ^ 2 + (2 * π * ξ.snd) ^ 2) ^ s *
              (‖φ.fourierLp ξ.fst‖ ^ 2 * ‖ψ.fourierLp ξ.snd‖ ^ 2)) volume := by
        refine hint_w.congr ((productTensorFrac_fourierLp_ae hs₀.le φ ψ).mono fun ξ hξ ↦ ?_)
        dsimp only
        rw [hξ, norm_mul, mul_pow]
        congr 1
        have hsq : (2 * π * ‖ξ‖) ^ 2 = (2 * π * ‖ξ.fst‖) ^ 2 + (2 * π * ξ.snd) ^ 2 := by
          rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
          ring
        have hpow : (2 * π * ‖ξ‖) ^ (2 * s) = ((2 * π * ‖ξ‖) ^ 2) ^ s := by
          rw [← Real.rpow_natCast (2 * π * ‖ξ‖) 2, ← Real.rpow_mul (by positivity)]
          congr 2
        rw [hpow, hsq]
      have hmp : MeasurePreserving (fun p : E_perp × ℝ ↦ WithLp.toLp 2 p)
          (volume.prod volume) volume := by
        rw [← Measure.volume_eq_prod]
        exact WithLp.volume_preserving_toLp E_perp ℝ
      have hemb : MeasurableEmbedding (fun p : E_perp × ℝ ↦ WithLp.toLp 2 p) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ E_perp ℝ).symm.toHomeomorph.measurableEmbedding
      have hint_p := (hmp.integrable_comp_emb hemb |>.mpr hint_prod).integral_prod_right
      refine hint_p.congr (.of_forall fun ζ ↦ ?_)
      dsimp only [fiberFracForm, Function.comp_apply]
      rw [← integral_mul_const]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only [WithLp.fst, WithLp.snd]
      ring
    have hint_rhs : Integrable
        (fun ζ : ℝ ↦ (fiberEigval ω s ζ₀ + ε) * ‖ψ.fourierLp ζ‖ ^ 2) volume :=
      (Lp.memLp ψ.fourierLp).norm.integrable_sq.const_mul _
    have hbd_ae : ∀ᵐ ζ : ℝ ∂volume,
        fiberFracForm s ζ φ * ‖ψ.fourierLp ζ‖ ^ 2 ≤
          (fiberEigval ω s ζ₀ + ε) * ‖ψ.fourierLp ζ‖ ^ 2 := by
      filter_upwards [hψ_supp] with ζ hζ_supp
      by_cases hm : ζ ∈ closedBall ζ₀ δ ∪ closedBall (-ζ₀) δ
      · have hle_val : fiberFracForm s ζ φ ≤ fiberEigval ω s ζ₀ + ε := by
          rcases hm with h1 | h2
          · have hdist : dist ζ ζ₀ < δ_raw := (mem_closedBall.mp h1).trans_lt hδ_lt
            have hb := hball hdist
            rw [Real.dist_eq, hφ_min] at hb
            linarith [(abs_lt.mp hb).2]
          · have hdist : dist (-ζ) ζ₀ < δ_raw := by
              rw [mem_closedBall, Real.dist_eq, sub_neg_eq_add] at h2
              rw [Real.dist_eq, show -ζ - ζ₀ = -(ζ + ζ₀) by ring, abs_neg]
              exact h2.trans_lt hδ_lt
            have hb := hball hdist
            rw [fiberFracForm_neg, Real.dist_eq, hφ_min] at hb
            linarith [(abs_lt.mp hb).2]
        exact mul_le_mul_of_nonneg_right hle_val (sq_nonneg _)
      · rw [hζ_supp hm, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
    calc ∫ ζ : ℝ, fiberFracForm s ζ φ * ‖ψ.fourierLp ζ‖ ^ 2
        ≤ ∫ ζ : ℝ, (fiberEigval ω s ζ₀ + ε) * ‖ψ.fourierLp ζ‖ ^ 2 :=
          integral_mono_ae hint_lhs hint_rhs hbd_ae
      _ = (fiberEigval ω s ζ₀ + ε) * ∫ ζ : ℝ, ‖ψ.fourierLp ζ‖ ^ 2 :=
          integral_const_mul _ _
      _ = fiberEigval ω s ζ₀ + ε := by rw [hψ_norm_sq, mul_one]

/-- **Existence of an infinite orthonormal family of narrow-band Weyl wave packets** in
`zeroOutsideSubmodule (WithLp 2 (E_perp × ℝ)) s (closure (cylinderSet E_perp ω))` with
energy strictly below `λ` whenever `fiberEigval ω s ζ₀ < λ`: choosing distinct positive
frequencies `ζ_k → ζ₀` with disjoint frequency bands produces pairwise `L²`-orthogonal unit
wave packets `u_k` satisfying `u_k.fracSeminormSq < λ`. -/
theorem exists_orthonormal_narrowBandWavePackets_below {ω : Set E_perp}
    (hω_bdd : Bornology.IsBounded ω) (hω_int : (interior ω).Nonempty)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {ζ₀ lam : ℝ} (hlam : fiberEigval ω s ζ₀ < lam) :
    ∃ u : ℕ → RealFracSobolev (WithLp 2 (E_perp × ℝ)) s,
      (∀ k, u k ∈ zeroOutsideSubmodule (WithLp 2 (E_perp × ℝ)) s (closure (cylinderSet E_perp ω))) ∧
      (∀ k, ‖(u k).toLp‖ = 1) ∧
      (∀ i j, i ≠ j → ⟪(u i).toLp, (u j).toLp⟫_ℝ = 0) ∧
      (∀ k, (u k).fracSeminormSq < lam) := by
  let ε : ℝ := (lam - fiberEigval ω s ζ₀) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hlam)
  have hcont_mu : Continuous (fiberEigval ω s) := continuous_fiberEigval hω_int hs₀ hs₁
  let a₀ : ℝ := |ζ₀|
  have hmu_a₀ : fiberEigval ω s a₀ = fiberEigval ω s ζ₀ := by
    rcases le_or_gt 0 ζ₀ with h | h
    · rw [show a₀ = ζ₀ from abs_of_nonneg h]
    · rw [show a₀ = -ζ₀ from abs_of_neg h, fiberEigval_neg]
  have hcont_a₀ : ContinuousAt (fiberEigval ω s) a₀ := hcont_mu.continuousAt
  obtain ⟨η₀, hη₀, hη₀_ball⟩ := Metric.continuousAt_iff.mp hcont_a₀ (ε / 2) (half_pos hε)
  let ρ : ℝ := min η₀ 1
  have hρ : 0 < ρ := lt_min hη₀ zero_lt_one
  let c : ℕ → ℝ := fun k ↦ a₀ + ρ / ((k : ℝ) + 2)
  have hc_pos : ∀ k, 0 < c k := fun k ↦ by dsimp only [c]; positivity
  have hc_strictAnti : StrictAnti c := fun i j hij ↦ by
    dsimp only [c]
    have hij' : (i : ℝ) + 2 < (j : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hij 2
    linarith [div_lt_div_of_pos_left hρ (by positivity) hij']
  have hc_mu : ∀ k, fiberEigval ω s (c k) < fiberEigval ω s ζ₀ + ε / 2 := fun k ↦ by
    have hdist : dist (c k) a₀ < η₀ := by
      dsimp only [c]
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      calc ρ / ((k : ℝ) + 2) < ρ / 1 := div_lt_div_of_pos_left hρ zero_lt_one (by linarith)
        _ = ρ := div_one ρ
        _ ≤ η₀ := min_le_left _ _
    have hb := hη₀_ball hdist
    rw [Real.dist_eq, hmu_a₀] at hb
    linarith [(abs_lt.mp hb).2]
  let gapPrev : ℕ → ℝ := fun k ↦ match k with
    | 0 => 1
    | k + 1 => c k - c (k + 1)
  have hgapPrev_pos : ∀ k, 0 < gapPrev k := fun k ↦ by
    cases k with
    | zero => exact zero_lt_one
    | succ m => exact sub_pos.mpr (hc_strictAnti (Nat.lt_succ_self m))
  let δ₀ : ℕ → ℝ := fun k ↦ (1 / 3 : ℝ) * min (c k) (min (gapPrev k) (c k - c (k + 1)))
  have hδ₀_pos : ∀ k, 0 < δ₀ k := fun k ↦ by
    refine mul_pos (by norm_num) (lt_min (hc_pos k) (lt_min (hgapPrev_pos k) ?_))
    exact sub_pos.mpr (hc_strictAnti (Nat.lt_succ_self k))
  have hex : ∀ k : ℕ, ∃ (δ : ℝ) (φ : RealFracSobolev E_perp s) (ψ : RealFracSobolev ℝ s),
      0 < δ ∧ δ ≤ δ₀ k ∧
      φ ∈ zeroOutsideSubmodule E_perp s (closure ω) ∧
      ‖φ.toLp‖ = 1 ∧ ‖ψ.toLp‖ = 1 ∧
      (∀ᵐ ζ : ℝ ∂volume, ζ ∉ (closedBall (c k) δ ∪ closedBall (-c k) δ) → ψ.fourierLp ζ = 0) ∧
      productTensorFrac hs₀.le φ ψ ∈
        zeroOutsideSubmodule (WithLp 2 (E_perp × ℝ)) s (closure (cylinderSet E_perp ω)) ∧
      ‖(productTensorFrac hs₀.le φ ψ).toLp‖ = 1 ∧
      (productTensorFrac hs₀.le φ ψ).fracSeminormSq ≤ fiberEigval ω s (c k) + ε / 2 := fun k ↦ by
    obtain ⟨δ, hδ, hδ_le, φ, ψ, h1, h2, h3, h4, h5, h6, h7⟩ :=
      exists_narrowBandWavePacket_within hω_bdd hω_int hs₀ hs₁ (ζ₀ := c k) (half_pos hε)
        (hδ₀_pos k)
    exact ⟨δ, φ, ψ, hδ, hδ_le, h1, h2, h3, h4, h5, h6, h7⟩
  choose δ φ ψ hδ_pos hδ_le hφ_mem hφ_norm hψ_norm hψ_supp hu_mem hu_norm hu_semi using hex
  let u : ℕ → RealFracSobolev (WithLp 2 (E_perp × ℝ)) s :=
    fun k ↦ productTensorFrac hs₀.le (φ k) (ψ k)
  refine ⟨u, hu_mem, hu_norm, fun i j hij ↦ ?_, fun k ↦ ?_⟩
  · rw [show u i = productTensorFrac hs₀.le (φ i) (ψ i) from rfl,
      show u j = productTensorFrac hs₀.le (φ j) (ψ j) from rfl,
      inner_toLp_productTensorFrac]
    suffices hψ_ortho : ⟪(ψ i).toLp, (ψ j).toLp⟫_ℝ = 0 by rw [hψ_ortho, mul_zero]
    refine fourier_ortho_of_disjoint_freq ?_ (hψ_supp i) (hψ_supp j)
    have hdisj_lt : ∀ {a b : ℕ}, a < b →
        Disjoint (closedBall (c a) (δ a) ∪ closedBall (-c a) (δ a))
          (closedBall (c b) (δ b) ∪ closedBall (-c b) (δ b)) := by
      intro a b hab
      have hcb_le : c b ≤ c (a + 1) := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hab) with h1 | h1
        · rw [← h1]
        · exact (hc_strictAnti h1).le
      have hca_ge : c (b - 1) ≤ c a := by
        rcases eq_or_lt_of_le (Nat.le_pred_of_lt hab) with h1 | h1
        · exact (congrArg c (h1 ▸ rfl)).le
        · exact (hc_strictAnti h1).le
      have hδa_gap : δ a ≤ (1 / 3 : ℝ) * (c a - c (a + 1)) :=
        (hδ_le a).trans (mul_le_mul_of_nonneg_left
          ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num))
      have hδb_gap : δ b ≤ (1 / 3 : ℝ) * (c (b - 1) - c b) := by
        have hb_pos : b ≠ 0 := (Nat.zero_le a |>.trans_lt hab).ne'
        obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb_pos
        exact (hδ_le (b' + 1)).trans (mul_le_mul_of_nonneg_left
          ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num))
      have hδa_pos : δ a ≤ (1 / 3 : ℝ) * c a :=
        (hδ_le a).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
      have hδb_pos : δ b ≤ (1 / 3 : ℝ) * c b :=
        (hδ_le b).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
      rw [Set.disjoint_left]
      rintro ζ (hζa | hζa) (hζb | hζb)
      · rw [mem_closedBall, Real.dist_eq, abs_le] at hζa hζb
        have hsum : δ a + δ b < c a - c b := by linarith [hc_strictAnti hab]
        linarith
      · rw [mem_closedBall, Real.dist_eq, abs_le] at hζa hζb
        linarith [hc_pos a, hc_pos b]
      · rw [mem_closedBall, Real.dist_eq, abs_le] at hζa hζb
        linarith [hc_pos a, hc_pos b]
      · rw [mem_closedBall, Real.dist_eq, abs_le] at hζa hζb
        have hsum : δ a + δ b < c a - c b := by linarith [hc_strictAnti hab]
        linarith
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdisj_lt h
    · exact (hdisj_lt h).symm
  · have hmu_lt := hc_mu k
    have hsemi_le := hu_semi k
    dsimp only [ε] at hmu_lt hsemi_le
    linarith

end NarrowBandWavePackets

end TauCeti.RealFracSobolev
