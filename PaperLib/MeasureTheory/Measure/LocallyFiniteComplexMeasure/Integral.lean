module

public import PaperLib.MeasureTheory.Measure.LocallyFiniteComplexMeasure.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Complex Integration, Radial Disintegration, and Stieltjes Integration by Parts

Develops the complex-valued Bochner integral against a four-component complex measure
`PaperLib.MeasureTheory.LocallyFiniteComplexMeasure`, establishing the polar-density
representation, the total-variation triangle inequality, linearity, pushforward change of
variables, radial pushforward disintegration on `EuclideanSpace ℝ (Fin d)`, and Stieltjes
integration by parts on `[0, δ)` against continuously differentiable test functions.

## Main definitions

- `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.complexMass`: complex mass
  $\nu(E) \in \mathbb{C}$ of a set $E$.
- `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.integral`,
  `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.setIntegral`: complex Bochner integral
  against $\nu$.
- `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.radialPushforward`: radial pushforward on
  $\mathbb{R}^d$.

## Main results

- `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.integral_eq_integral_polarDensity`:
  representation $\int f \, d\nu = \int f \, h_\nu \, d\sigma_\nu$.
- `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.norm_integral_le_integral_norm`,
  `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.norm_complexMass_le_totalVariation`:
  total-variation triangle inequalities.
- `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.integral_map`: pushforward
  change-of-variables formula $\int_Y g \, d(\varphi_* \nu) = \int_X (g \circ \varphi) \, d\nu$.
- `LocallyFiniteComplexMeasure.instIsLocallyFiniteComplexMeasureRadialPushforward`,
  `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.integral_radial`: local finiteness of the
  radial pushforward and radial disintegration identity.
- `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.integral_Ico_radialPushforward_eq`,
  `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.setIntegral_ball_radial_eq`: Stieltjes
  integration by parts on $[0, \delta)$ and on open Euclidean balls $B_\delta(0)$.

## References

- W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw–Hill, 1987, ISBN 0-07-100276-6,
  Chapter 6.
- G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed., Wiley,
  1999, Chapter 3, Theorem 3.36 & Proposition 6.23.
- L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249,
  Springer, New York, 2014, doi:10.1007/978-1-4939-1194-3.

## Tags

complex measure, Bochner integral, total variation, radial disintegration, Stieltjes integration
by parts
-/

public section

noncomputable section

open Set Filter
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

namespace LocallyFiniteComplexMeasure

variable {X : Type*} [MeasurableSpace X]

/-! ### 1. Complex set mass and complex Bochner integral -/

/-- Complex mass $\nu(s) = (\nu_{\mathrm{re}}^+(s) - \nu_{\mathrm{re}}^-(s)) +
i(\nu_{\mathrm{im}}^+(s) - \nu_{\mathrm{im}}^-(s)) \in \mathbb{C}$ of a set `s`. -/
def complexMass (ν : LocallyFiniteComplexMeasure X) (s : Set X) : ℂ :=
  ((ν.rePos.real s : ℂ) - (ν.reNeg.real s : ℂ)) +
    Complex.I * ((ν.imPos.real s : ℂ) - (ν.imNeg.real s : ℂ))

theorem complexMass_def (ν : LocallyFiniteComplexMeasure X) (s : Set X) :
    ν.complexMass s =
      ((ν.rePos.real s : ℂ) - (ν.reNeg.real s : ℂ)) +
        Complex.I * ((ν.imPos.real s : ℂ) - (ν.imNeg.real s : ℂ)) := by rfl

@[simp]
theorem complexMass_empty (ν : LocallyFiniteComplexMeasure X) : ν.complexMass ∅ = 0 := by
  simp [complexMass_def]

@[simp]
theorem complexMass_zero (s : Set X) : (0 : LocallyFiniteComplexMeasure X).complexMass s = 0 := by
  simp [complexMass_def]

theorem complexMass_add (ν₁ ν₂ : LocallyFiniteComplexMeasure X) {s : Set X}
    (h1 : ν₁.dominatingMeasure s < ∞) (h2 : ν₂.dominatingMeasure s < ∞) :
    (ν₁ + ν₂).complexMass s = ν₁.complexMass s + ν₂.complexMass s := by
  have hrp1 : ν₁.rePos s ≠ ∞ := ((rePos_le_dominatingMeasure ν₁ s).trans_lt h1).ne
  have hrn1 : ν₁.reNeg s ≠ ∞ := ((reNeg_le_dominatingMeasure ν₁ s).trans_lt h1).ne
  have hip1 : ν₁.imPos s ≠ ∞ := ((imPos_le_dominatingMeasure ν₁ s).trans_lt h1).ne
  have hin1 : ν₁.imNeg s ≠ ∞ := ((imNeg_le_dominatingMeasure ν₁ s).trans_lt h1).ne
  have hrp2 : ν₂.rePos s ≠ ∞ := ((rePos_le_dominatingMeasure ν₂ s).trans_lt h2).ne
  have hrn2 : ν₂.reNeg s ≠ ∞ := ((reNeg_le_dominatingMeasure ν₂ s).trans_lt h2).ne
  have hip2 : ν₂.imPos s ≠ ∞ := ((imPos_le_dominatingMeasure ν₂ s).trans_lt h2).ne
  have hin2 : ν₂.imNeg s ≠ ∞ := ((imNeg_le_dominatingMeasure ν₂ s).trans_lt h2).ne
  simp only [complexMass_def, add_rePos, add_reNeg, add_imPos, add_imNeg,
    measureReal_add_apply hrp1 hrp2, measureReal_add_apply hrn1 hrn2,
    measureReal_add_apply hip1 hip2, measureReal_add_apply hin1 hin2,
    Complex.ofReal_add]
  ring

theorem complexMass_sub (ν₁ ν₂ : LocallyFiniteComplexMeasure X) {s : Set X}
    (h1 : ν₁.dominatingMeasure s < ∞) (h2 : ν₂.dominatingMeasure s < ∞) :
    (ν₁ - ν₂).complexMass s = ν₁.complexMass s - ν₂.complexMass s := by
  have hrp1 : ν₁.rePos s ≠ ∞ := ((rePos_le_dominatingMeasure ν₁ s).trans_lt h1).ne
  have hrn1 : ν₁.reNeg s ≠ ∞ := ((reNeg_le_dominatingMeasure ν₁ s).trans_lt h1).ne
  have hip1 : ν₁.imPos s ≠ ∞ := ((imPos_le_dominatingMeasure ν₁ s).trans_lt h1).ne
  have hin1 : ν₁.imNeg s ≠ ∞ := ((imNeg_le_dominatingMeasure ν₁ s).trans_lt h1).ne
  have hrp2 : ν₂.rePos s ≠ ∞ := ((rePos_le_dominatingMeasure ν₂ s).trans_lt h2).ne
  have hrn2 : ν₂.reNeg s ≠ ∞ := ((reNeg_le_dominatingMeasure ν₂ s).trans_lt h2).ne
  have hip2 : ν₂.imPos s ≠ ∞ := ((imPos_le_dominatingMeasure ν₂ s).trans_lt h2).ne
  have hin2 : ν₂.imNeg s ≠ ∞ := ((imNeg_le_dominatingMeasure ν₂ s).trans_lt h2).ne
  simp only [complexMass_def, sub_rePos, sub_reNeg, sub_imPos, sub_imNeg,
    measureReal_add_apply hrp1 hrn2, measureReal_add_apply hrn1 hrp2,
    measureReal_add_apply hip1 hin2, measureReal_add_apply hin1 hip2,
    Complex.ofReal_add]
  ring

theorem complexMass_map {Y : Type*} [MeasurableSpace Y] (ν : LocallyFiniteComplexMeasure X)
    {φ : X → Y} (hφ : Measurable φ) {s : Set Y} (hs : MeasurableSet s) :
    (ν.map φ).complexMass s = ν.complexMass (φ ⁻¹' s) := by
  simp [complexMass_def, Measure.real, map_rePos, map_reNeg, map_imPos, map_imNeg,
    Measure.map_apply hφ hs]

/-- Complex-valued integral $\int_X f \, d\nu$ against a complex measure `ν`. -/
def integral (ν : LocallyFiniteComplexMeasure X) (f : X → ℂ) : ℂ :=
  ((∫ x, f x ∂ν.rePos) - (∫ x, f x ∂ν.reNeg)) +
    Complex.I * ((∫ x, f x ∂ν.imPos) - (∫ x, f x ∂ν.imNeg))

theorem integral_def (ν : LocallyFiniteComplexMeasure X) (f : X → ℂ) :
    ν.integral f =
      ((∫ x, f x ∂ν.rePos) - (∫ x, f x ∂ν.reNeg)) +
        Complex.I * ((∫ x, f x ∂ν.imPos) - (∫ x, f x ∂ν.imNeg)) := by rfl

/-- Complex-valued set integral $\int_s f \, d\nu = \int_X f \, d(\nu|_s)$. -/
def setIntegral (ν : LocallyFiniteComplexMeasure X) (s : Set X) (f : X → ℂ) : ℂ :=
  (ν.restrict s).integral f

theorem setIntegral_def (ν : LocallyFiniteComplexMeasure X) (s : Set X) (f : X → ℂ) :
    ν.setIntegral s f = (ν.restrict s).integral f := by rfl

@[simp]
theorem integral_zero_measure (f : X → ℂ) : (0 : LocallyFiniteComplexMeasure X).integral f = 0 := by
  simp [integral_def]

@[simp]
theorem integral_zero_fun (ν : LocallyFiniteComplexMeasure X) : ν.integral 0 = 0 := by
  simp [integral_def]

@[simp]
theorem integral_ofMeasure (μ : Measure X) (f : X → ℂ) :
    (ofMeasure μ).integral f = ∫ x, f x ∂μ := by
  simp [integral_def]

theorem setIntegral_one (ν : LocallyFiniteComplexMeasure X) (s : Set X) :
    ν.setIntegral s (fun _ ↦ 1) = ν.complexMass s := by
  simp [setIntegral_def, integral_def, complexMass_def, restrict_rePos, restrict_reNeg,
    restrict_imPos, restrict_imNeg, Measure.real]

theorem integral_indicator_one (ν : LocallyFiniteComplexMeasure X) {s : Set X}
    (hs : MeasurableSet s) :
    ν.integral (s.indicator (fun _ ↦ 1)) = ν.complexMass s := by
  rw [← setIntegral_one ν s, setIntegral_def, integral_def, integral_def]
  simp [_root_.MeasureTheory.integral_indicator hs]

/-! ### 2. Polar-density representation and total-variation triangle inequality -/

/-- Polar Radon–Nikodym representation $\int f \, d\nu = \int f \, h_\nu \, d\sigma_\nu$
for any function integrable with respect to the dominating measure $\sigma_\nu$. -/
theorem integral_eq_integral_polarDensity (ν : LocallyFiniteComplexMeasure X)
    [SigmaFinite ν.dominatingMeasure] {f : X → ℂ} (hf : Integrable f ν.dominatingMeasure) :
    ν.integral f = ∫ x, f x * ν.polarDensity x ∂ν.dominatingMeasure := by
  set σ := ν.dominatingMeasure
  have hcomp (μ : Measure X) (hμσ : μ ≤ σ) :
      ∫ x, f x ∂μ = ∫ x, f x * ((μ.rnDeriv σ x).toReal : ℂ) ∂σ := by
    have : SigmaFinite μ := Measure.sigmaFinite_of_le σ hμσ
    rw [← integral_rnDeriv_smul (Measure.absolutelyContinuous_of_le hμσ)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Complex.real_smul, mul_comm]
  rw [integral_def,
    hcomp ν.rePos (rePos_le_dominatingMeasure ν),
    hcomp ν.reNeg (reNeg_le_dominatingMeasure ν),
    hcomp ν.imPos (imPos_le_dominatingMeasure ν),
    hcomp ν.imNeg (imNeg_le_dominatingMeasure ν)]
  have hint (μ : Measure X) (hμσ : μ ≤ σ) :
      Integrable (fun x ↦ f x * ((μ.rnDeriv σ x).toReal : ℂ)) σ := by
    have : SigmaFinite μ := Measure.sigmaFinite_of_le σ hμσ
    have h1 : Integrable (fun x ↦ (μ.rnDeriv σ x).toReal • f x) σ :=
      (integrable_rnDeriv_smul_iff (Measure.absolutelyContinuous_of_le hμσ)).mpr
        (hf.mono_measure hμσ)
    refine h1.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Complex.real_smul, mul_comm]
  have h1 := hint ν.rePos (rePos_le_dominatingMeasure ν)
  have h2 := hint ν.reNeg (reNeg_le_dominatingMeasure ν)
  have h3 := hint ν.imPos (imPos_le_dominatingMeasure ν)
  have h4 := hint ν.imNeg (imNeg_le_dominatingMeasure ν)
  rw [← integral_sub h1 h2, ← integral_sub h3 h4, ← _root_.MeasureTheory.integral_const_mul]
  have hadd := _root_.MeasureTheory.integral_add (h1.sub h2) ((h3.sub h4).const_mul Complex.I)
  simp only [Pi.sub_apply] at hadd
  rw [← hadd]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [polarDensity_def]
  refine Complex.ext ?_ ?_ <;> simp <;> ring

/-- Total-variation triangle inequality
$\lVert \int f \, d\nu \rVert \le \int \lVert f \rVert \, d|\nu|$. -/
theorem norm_integral_le_integral_norm (ν : LocallyFiniteComplexMeasure X)
    [SigmaFinite ν.dominatingMeasure] {f : X → ℂ} (hf : Integrable f ν.dominatingMeasure) :
    ‖ν.integral f‖ ≤ ∫ x, ‖f x‖ ∂ν.totalVariation := by
  rw [integral_eq_integral_polarDensity ν hf, totalVariation_def,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  calc ‖∫ x, f x * ν.polarDensity x ∂ν.dominatingMeasure‖
      ≤ ∫ x, ‖f x * ν.polarDensity x‖ ∂ν.dominatingMeasure :=
        _root_.MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ x, (ENNReal.ofReal ‖ν.polarDensity x‖).toReal • ‖f x‖ ∂ν.dominatingMeasure := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp
        rw [norm_mul, ENNReal.toReal_ofReal (norm_nonneg _), mul_comm]

/-- Set-mass bound $\lVert \nu(s) \rVert \le |\nu|(s)$ on sets of finite dominating measure. -/
theorem norm_complexMass_le_totalVariation (ν : LocallyFiniteComplexMeasure X)
    [SigmaFinite ν.dominatingMeasure] {s : Set X} (hs : MeasurableSet s)
    (hs_fin : ν.dominatingMeasure s < ∞) :
    ‖ν.complexMass s‖ ≤ ν.totalVariation.real s := by
  have hint : Integrable (s.indicator (fun _ ↦ (1 : ℂ))) ν.dominatingMeasure :=
    (integrableOn_const (hs := hs_fin.ne)).integrable_indicator hs
  have hle := norm_integral_le_integral_norm ν hint
  rw [integral_indicator_one ν hs] at hle
  refine hle.trans_eq ?_
  have hnorm_ind : (fun x ↦ ‖s.indicator (fun _ ↦ (1 : ℂ)) x‖) =
      s.indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [hnorm_ind, _root_.MeasureTheory.integral_indicator hs]
  simp [Measure.real]

/-! ### 3. Linearity and pushforward change of variables -/

theorem integral_add_fun (ν : LocallyFiniteComplexMeasure X) {f g : X → ℂ}
    (hf : Integrable f ν.dominatingMeasure) (hg : Integrable g ν.dominatingMeasure) :
    ν.integral (f + g) = ν.integral f + ν.integral g := by
  have hf1 := hf.mono_measure (rePos_le_dominatingMeasure ν)
  have hf2 := hf.mono_measure (reNeg_le_dominatingMeasure ν)
  have hf3 := hf.mono_measure (imPos_le_dominatingMeasure ν)
  have hf4 := hf.mono_measure (imNeg_le_dominatingMeasure ν)
  have hg1 := hg.mono_measure (rePos_le_dominatingMeasure ν)
  have hg2 := hg.mono_measure (reNeg_le_dominatingMeasure ν)
  have hg3 := hg.mono_measure (imPos_le_dominatingMeasure ν)
  have hg4 := hg.mono_measure (imNeg_le_dominatingMeasure ν)
  simp only [integral_def, Pi.add_apply,
    _root_.MeasureTheory.integral_add hf1 hg1, _root_.MeasureTheory.integral_add hf2 hg2,
    _root_.MeasureTheory.integral_add hf3 hg3, _root_.MeasureTheory.integral_add hf4 hg4]
  ring

theorem integral_sub_fun (ν : LocallyFiniteComplexMeasure X) {f g : X → ℂ}
    (hf : Integrable f ν.dominatingMeasure) (hg : Integrable g ν.dominatingMeasure) :
    ν.integral (f - g) = ν.integral f - ν.integral g := by
  have hf1 := hf.mono_measure (rePos_le_dominatingMeasure ν)
  have hf2 := hf.mono_measure (reNeg_le_dominatingMeasure ν)
  have hf3 := hf.mono_measure (imPos_le_dominatingMeasure ν)
  have hf4 := hf.mono_measure (imNeg_le_dominatingMeasure ν)
  have hg1 := hg.mono_measure (rePos_le_dominatingMeasure ν)
  have hg2 := hg.mono_measure (reNeg_le_dominatingMeasure ν)
  have hg3 := hg.mono_measure (imPos_le_dominatingMeasure ν)
  have hg4 := hg.mono_measure (imNeg_le_dominatingMeasure ν)
  simp only [integral_def, Pi.sub_apply,
    _root_.MeasureTheory.integral_sub hf1 hg1, _root_.MeasureTheory.integral_sub hf2 hg2,
    _root_.MeasureTheory.integral_sub hf3 hg3, _root_.MeasureTheory.integral_sub hf4 hg4]
  ring

theorem integral_const_mul (ν : LocallyFiniteComplexMeasure X) (c : ℂ) (f : X → ℂ) :
    ν.integral (fun x ↦ c * f x) = c * ν.integral f := by
  simp only [integral_def, _root_.MeasureTheory.integral_const_mul]
  ring

theorem integral_add_measure (ν₁ ν₂ : LocallyFiniteComplexMeasure X) {f : X → ℂ}
    (hf1 : Integrable f ν₁.dominatingMeasure) (hf2 : Integrable f ν₂.dominatingMeasure) :
    (ν₁ + ν₂).integral f = ν₁.integral f + ν₂.integral f := by
  simp only [integral_def, add_rePos, add_reNeg, add_imPos, add_imNeg,
    _root_.MeasureTheory.integral_add_measure (hf1.mono_measure (rePos_le_dominatingMeasure ν₁))
      (hf2.mono_measure (rePos_le_dominatingMeasure ν₂)),
    _root_.MeasureTheory.integral_add_measure (hf1.mono_measure (reNeg_le_dominatingMeasure ν₁))
      (hf2.mono_measure (reNeg_le_dominatingMeasure ν₂)),
    _root_.MeasureTheory.integral_add_measure (hf1.mono_measure (imPos_le_dominatingMeasure ν₁))
      (hf2.mono_measure (imPos_le_dominatingMeasure ν₂)),
    _root_.MeasureTheory.integral_add_measure (hf1.mono_measure (imNeg_le_dominatingMeasure ν₁))
      (hf2.mono_measure (imNeg_le_dominatingMeasure ν₂))]
  ring

theorem integral_sub_measure (ν₁ ν₂ : LocallyFiniteComplexMeasure X) {f : X → ℂ}
    (hf1 : Integrable f ν₁.dominatingMeasure) (hf2 : Integrable f ν₂.dominatingMeasure) :
    (ν₁ - ν₂).integral f = ν₁.integral f - ν₂.integral f := by
  simp only [integral_def, sub_rePos, sub_reNeg, sub_imPos, sub_imNeg,
    _root_.MeasureTheory.integral_add_measure (hf1.mono_measure (rePos_le_dominatingMeasure ν₁))
      (hf2.mono_measure (reNeg_le_dominatingMeasure ν₂)),
    _root_.MeasureTheory.integral_add_measure (hf1.mono_measure (reNeg_le_dominatingMeasure ν₁))
      (hf2.mono_measure (rePos_le_dominatingMeasure ν₂)),
    _root_.MeasureTheory.integral_add_measure (hf1.mono_measure (imPos_le_dominatingMeasure ν₁))
      (hf2.mono_measure (imNeg_le_dominatingMeasure ν₂)),
    _root_.MeasureTheory.integral_add_measure (hf1.mono_measure (imNeg_le_dominatingMeasure ν₁))
      (hf2.mono_measure (imPos_le_dominatingMeasure ν₂))]
  ring

theorem integral_withDensity (μ : Measure X) {w f : X → ℂ}
    (hw : Measurable w) (hf : Integrable f (μ.withDensity (fun x ↦ ENNReal.ofReal ‖w x‖))) :
    (withDensity μ w).integral f = ∫ x, f x * w x ∂μ := by
  have hre : Measurable (fun x ↦ (w x).re) := Complex.measurable_re.comp hw
  have him : Measurable (fun x ↦ (w x).im) := Complex.measurable_im.comp hw
  have hf_norm : Integrable (fun x ↦ ‖w x‖ • f x) μ := by
    let nw : X → ℝ≥0 := fun x ↦ ⟨‖w x‖, norm_nonneg _⟩
    have hnw : Measurable nw := hw.norm.subtype_mk
    have hcongr_m : μ.withDensity (fun x ↦ ENNReal.ofReal ‖w x‖) =
        μ.withDensity (fun x ↦ (nw x : ℝ≥0∞)) :=
      withDensity_congr_ae (ae_of_all _ fun x ↦ ENNReal.ofReal_eq_coe_nnreal (norm_nonneg (w x)))
    exact (integrable_withDensity_iff_integrable_smul hnw).mp (hcongr_m ▸ hf)
  have hcomp (r : X → ℝ) (hr : Measurable r) :
      ∫ x, f x ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (max (r x) 0))) =
        ∫ x, ((max (r x) 0 : ℝ) : ℂ) * f x ∂μ := by
    have hm : Measurable (fun x ↦ ENNReal.ofReal (max (r x) 0)) :=
      ENNReal.measurable_ofReal.comp (hr.max measurable_const)
    rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp
    rw [ENNReal.toReal_ofReal (le_max_right _ _)]
  have hint_comp (r : X → ℝ) (hr : Measurable r) (hr_le : ∀ x, |r x| ≤ ‖w x‖) :
      Integrable (fun x ↦ ((max (r x) 0 : ℝ) : ℂ) * f x) μ := by
    let c : X → ℝ := fun x ↦ max (r x) 0 / ‖w x‖
    have hc : Measurable c := (hr.max measurable_const).div hw.norm
    have heq : (fun x ↦ ((max (r x) 0 : ℝ) : ℂ) * f x) =
        fun x ↦ ((c x : ℝ) : ℂ) * (‖w x‖ • f x) := by
      ext x
      by_cases hx : w x = 0
      · have hr0 : r x ≤ 0 := by
          have h1 := hr_le x
          rw [hx, norm_zero, abs_nonpos_iff] at h1
          exact le_of_eq h1
        simp [c, hx, max_eq_right hr0]
      · simp only [c, Complex.real_smul, Complex.ofReal_div]
        rw [← mul_assoc, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))]
    rw [heq]
    refine Integrable.mono' hf_norm.norm
      ((Complex.measurable_ofReal.comp hc).aestronglyMeasurable.mul hf_norm.1)
      (ae_of_all _ fun x ↦ ?_)
    have hpt := congrFun heq x
    rw [← hpt, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact max_le ((le_abs_self _).trans (hr_le x)) (norm_nonneg _)
  have hre_neg : Measurable (fun x ↦ -(w x).re) := hre.neg
  have him_neg : Measurable (fun x ↦ -(w x).im) := him.neg
  have hi1 := hint_comp _ hre (fun x ↦ Complex.abs_re_le_norm (w x))
  have hi2 := hint_comp _ hre_neg (fun x ↦ by rw [abs_neg]; exact Complex.abs_re_le_norm (w x))
  have hi3 := hint_comp _ him (fun x ↦ Complex.abs_im_le_norm (w x))
  have hi4 := hint_comp _ him_neg (fun x ↦ by rw [abs_neg]; exact Complex.abs_im_le_norm (w x))
  simp only [integral_def, withDensity_rePos, withDensity_reNeg, withDensity_imPos,
    withDensity_imNeg, hcomp _ hre, hcomp _ hre_neg, hcomp _ him, hcomp _ him_neg]
  rw [← _root_.MeasureTheory.integral_sub hi1 hi2, ← _root_.MeasureTheory.integral_sub hi3 hi4,
    ← _root_.MeasureTheory.integral_const_mul]
  have hadd12 := _root_.MeasureTheory.integral_add (hi1.sub hi2) ((hi3.sub hi4).const_mul Complex.I)
  simp only [Pi.sub_apply] at hadd12
  rw [← hadd12]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hmax (a : ℝ) : max a 0 - max (-a) 0 = a := by
    rcases le_total 0 a with ha | ha
    · rw [max_eq_left ha, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right ha, max_eq_left (by linarith), zero_sub, neg_neg]
  have hre_eq : ((max (w x).re 0 : ℝ) : ℂ) - ((max (-(w x).re) 0 : ℝ) : ℂ) = ((w x).re : ℂ) := by
    exact_mod_cast hmax (w x).re
  have him_eq : ((max (w x).im 0 : ℝ) : ℂ) - ((max (-(w x).im) 0 : ℝ) : ℂ) = ((w x).im : ℂ) := by
    exact_mod_cast hmax (w x).im
  calc
    ((max (w x).re 0 : ℝ) : ℂ) * f x - ((max (-(w x).re) 0 : ℝ) : ℂ) * f x +
        Complex.I * (((max (w x).im 0 : ℝ) : ℂ) * f x - ((max (-(w x).im) 0 : ℝ) : ℂ) * f x)
      = ((((max (w x).re 0 : ℝ) : ℂ) - ((max (-(w x).re) 0 : ℝ) : ℂ)) +
          Complex.I * (((max (w x).im 0 : ℝ) : ℂ) - ((max (-(w x).im) 0 : ℝ) : ℂ))) * f x := by ring
    _ = (((w x).re : ℂ) + ((w x).im : ℂ) * Complex.I) * f x := by
        rw [hre_eq, him_eq, mul_comm Complex.I]
    _ = f x * w x := by rw [Complex.re_add_im, mul_comm]

/-- Pushforward change-of-variables formula
$\int_Y g \, d(\varphi_* \nu) = \int_X (g \circ \varphi) \, d\nu$. -/
theorem integral_map {Y : Type*} [MeasurableSpace Y] (ν : LocallyFiniteComplexMeasure X)
    {φ : X → Y} (hφ : Measurable φ)
    {g : Y → ℂ} (hg : AEStronglyMeasurable g (ν.dominatingMeasure.map φ)) :
    (ν.map φ).integral g = ν.integral (fun x ↦ g (φ x)) := by
  have h1 : AEStronglyMeasurable g (ν.rePos.map φ) :=
    hg.mono_measure (Measure.map_mono (rePos_le_dominatingMeasure ν) hφ)
  have h2 : AEStronglyMeasurable g (ν.reNeg.map φ) :=
    hg.mono_measure (Measure.map_mono (reNeg_le_dominatingMeasure ν) hφ)
  have h3 : AEStronglyMeasurable g (ν.imPos.map φ) :=
    hg.mono_measure (Measure.map_mono (imPos_le_dominatingMeasure ν) hφ)
  have h4 : AEStronglyMeasurable g (ν.imNeg.map φ) :=
    hg.mono_measure (Measure.map_mono (imNeg_le_dominatingMeasure ν) hφ)
  simp only [integral_def, map_rePos, map_reNeg, map_imPos, map_imNeg,
    _root_.MeasureTheory.integral_map hφ.aemeasurable h1,
    _root_.MeasureTheory.integral_map hφ.aemeasurable h2,
    _root_.MeasureTheory.integral_map hφ.aemeasurable h3,
    _root_.MeasureTheory.integral_map hφ.aemeasurable h4]

/-! ### 4. Radial pushforward and Stieltjes integration by parts on Euclidean space -/

/-- Radial pushforward $m_\varrho = \lVert \cdot \rVert_* \nu$ of a complex measure on
`EuclideanSpace ℝ (Fin d)` to `ℝ`. -/
def radialPushforward {d : ℕ}
    (ν : LocallyFiniteComplexMeasure (EuclideanSpace ℝ (Fin d))) :
    LocallyFiniteComplexMeasure ℝ :=
  ν.map (fun x ↦ ‖x‖)

theorem radialPushforward_def {d : ℕ}
    (ν : LocallyFiniteComplexMeasure (EuclideanSpace ℝ (Fin d))) :
    ν.radialPushforward = ν.map (fun x ↦ ‖x‖) := by rfl

private theorem isLocallyFiniteMeasure_map_norm {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsLocallyFiniteMeasure μ] :
    IsLocallyFiniteMeasure (μ.map (fun x ↦ ‖x‖)) where
  finiteAtNhds r := by
    refine ⟨Metric.ball r 1, Metric.ball_mem_nhds r zero_lt_one, ?_⟩
    rw [Measure.map_apply continuous_norm.measurable Metric.isOpen_ball.measurableSet]
    refine (measure_mono ?_).trans_lt
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (|r| + 1)).measure_lt_top
    intro x hx
    simp only [mem_preimage, Metric.mem_ball, Real.dist_eq, Metric.mem_closedBall,
      dist_zero_right] at *
    have hlt := (abs_lt.mp hx).2
    have hr := le_abs_self r
    linarith

/-- The radial pushforward of a locally finite complex measure on `EuclideanSpace ℝ (Fin d)` is
locally finite on `ℝ`. -/
instance instIsLocallyFiniteComplexMeasureRadialPushforward {d : ℕ}
    (ν : LocallyFiniteComplexMeasure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteComplexMeasure ν] :
    IsLocallyFiniteComplexMeasure ν.radialPushforward where
  rePos_locallyFinite := by
    rw [radialPushforward_def, map_rePos]
    exact isLocallyFiniteMeasure_map_norm ν.rePos
  reNeg_locallyFinite := by
    rw [radialPushforward_def, map_reNeg]
    exact isLocallyFiniteMeasure_map_norm ν.reNeg
  imPos_locallyFinite := by
    rw [radialPushforward_def, map_imPos]
    exact isLocallyFiniteMeasure_map_norm ν.imPos
  imNeg_locallyFinite := by
    rw [radialPushforward_def, map_imNeg]
    exact isLocallyFiniteMeasure_map_norm ν.imNeg

/-- Radial disintegration identity
$\int_{\mathbb{R}^d} f_0(\lVert x \rVert) \, d\nu(x)
= \int_{\mathbb{R}} f_0(r) \, dm_\varrho(r)$. -/
theorem integral_radial {d : ℕ}
    (ν : LocallyFiniteComplexMeasure (EuclideanSpace ℝ (Fin d)))
    {f₀ : ℝ → ℂ} (hf₀ : AEStronglyMeasurable f₀ (ν.dominatingMeasure.map (fun x ↦ ‖x‖))) :
    ν.integral (fun x ↦ f₀ ‖x‖) = ν.radialPushforward.integral f₀ :=
  (integral_map ν continuous_norm.measurable hf₀).symm

/-- Stieltjes integration by parts on `[0, δ)` against a $C^1$ function
$g : \mathbb{R} \to \mathbb{C}$:
$\int_{[0, \delta)} g(r) \, dm_\varrho(r) =
g(\delta) \, \nu(B_\delta(0)) - \int_0^\delta g'(u) \, \nu(B_u(0)) \, du$. -/
theorem integral_Ico_radialPushforward_eq {d : ℕ}
    (ν : LocallyFiniteComplexMeasure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteComplexMeasure ν]
    {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℂ}
    (hg_diff : ∀ u ∈ Icc (0 : ℝ) δ, DifferentiableAt ℝ g u)
    (hg_cont : ContinuousOn (deriv g) (Icc (0 : ℝ) δ)) :
    ν.radialPushforward.setIntegral (Ico 0 δ) g =
      g δ * ν.complexMass (Metric.ball 0 δ) -
        ∫ u in (0 : ℝ)..δ, deriv g u * ν.complexMass (Metric.ball 0 u) := by
  set m := ν.radialPushforward
  have hm_lf : IsLocallyFiniteComplexMeasure m := inferInstance
  have hm_dom_lf : IsLocallyFiniteMeasure m.dominatingMeasure :=
    isLocallyFiniteMeasure_dominatingMeasure m
  have hm_fin : m.dominatingMeasure (Ico 0 δ) < ∞ :=
    (measure_mono Ico_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
  have hmass_eq : ∀ u ∈ Ioc (0 : ℝ) δ,
      m.complexMass (Ico 0 u) = ν.complexMass (Metric.ball 0 u) := by
    intro u _
    simp only [m, radialPushforward_def]
    rw [complexMass_map ν continuous_norm.measurable measurableSet_Ico]
    congr 1
    ext x
    simp [norm_nonneg x]
  have hftc : ∀ r ∈ Ico (0 : ℝ) δ,
      g δ - g r = ∫ u in Ioc (0 : ℝ) δ, (Ioo r δ).indicator (deriv g) u := by
    intro r hr
    have hsub : uIcc r δ ⊆ Icc 0 δ := by
      rw [uIcc_of_le hr.2.le]
      exact Icc_subset_Icc_left hr.1
    have h1 := intervalIntegral.integral_deriv_eq_sub
      (fun u hu ↦ hg_diff u (hsub hu))
      ((hg_cont.mono hsub).intervalIntegrable)
    have hinter_eq : Ioo r δ ∩ Ioc 0 δ = Ioo r δ := by
      ext u
      simp only [mem_inter_iff, mem_Ioc, mem_Ioo, and_iff_left_iff_imp]
      rintro ⟨h1', h2'⟩
      exact ⟨hr.1.trans_lt h1', h2'.le⟩
    rw [← h1, intervalIntegral.integral_of_le hr.2.le,
      _root_.MeasureTheory.integral_Ioc_eq_integral_Ioo,
      _root_.MeasureTheory.integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, hinter_eq]
  set mR := m.restrict (Ico 0 δ)
  have hmR_dom : mR.dominatingMeasure = m.dominatingMeasure.restrict (Ico 0 δ) := by
    ext t _; simp [mR, dominatingMeasure_def]
  have hmR_fin : IsFiniteMeasure mR.dominatingMeasure := by
    refine ⟨?_⟩
    rw [hmR_dom, Measure.restrict_apply_univ]
    exact hm_fin
  have hg_cont_on : ContinuousOn g (Icc 0 δ) :=
    fun u hu ↦ (hg_diff u hu).continuousAt.continuousWithinAt
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont_on
  obtain ⟨Mdg, hMdg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hg_int_mR : Integrable g mR.dominatingMeasure := by
    refine Integrable.mono' (g := fun _ ↦ Mg) (integrable_const Mg)
      (hg_cont_on.aestronglyMeasurable measurableSet_Icc |>.mono_measure
        (by rw [hmR_dom]; exact Measure.restrict_mono Ico_subset_Icc_self le_rfl)) ?_
    rw [hmR_dom, ae_restrict_iff' measurableSet_Ico]
    exact ae_of_all _ fun r hr ↦ hMg r (Ico_subset_Icc_self hr)
  have hconst_int_mR : Integrable (fun _ : ℝ ↦ g δ) mR.dominatingMeasure :=
    integrable_const (g δ)
  have hsub_eq : mR.integral (fun r ↦ g δ - g r) =
      g δ * ν.complexMass (Metric.ball 0 δ) - m.setIntegral (Ico 0 δ) g := by
    change mR.integral ((fun _ ↦ g δ) - g) = _
    rw [integral_sub_fun mR hconst_int_mR hg_int_mR]
    have hc : mR.integral (fun _ ↦ g δ) = g δ * ν.complexMass (Metric.ball 0 δ) := by
      have heq : (fun _ : ℝ ↦ g δ) = fun _ ↦ g δ * (1 : ℂ) := by ext; ring
      rw [heq, integral_const_mul, ← setIntegral_def,
        setIntegral_one m (Ico 0 δ), hmass_eq δ ⟨hδ, le_rfl⟩]
    rw [hc, setIntegral_def]
  let clamp : ℝ → ℝ := fun u ↦ max 0 (min u δ)
  have hclamp_mem : ∀ u, clamp u ∈ Icc 0 δ := fun u ↦
    ⟨le_max_left 0 _, max_le hδ.le (min_le_right u δ)⟩
  have hclamp_eq : ∀ u ∈ Icc 0 δ, clamp u = u := fun u hu ↦ by
    simp [clamp, min_eq_left hu.2, max_eq_right hu.1]
  let dg_ext : ℝ → ℂ := fun u ↦ deriv g (clamp u)
  have hdg_meas : Measurable dg_ext :=
    (hg_cont.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
      hclamp_mem).measurable
  let F : ℝ → ℝ → ℂ := fun r u ↦ (Ioo r δ).indicator (deriv g) u
  let G : ℝ × ℝ → ℂ :=
    {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < δ}.indicator (fun q ↦ dg_ext q.2)
  have hset : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < δ} :=
    (isClosed_le continuous_const continuous_fst).measurableSet.inter
      ((isOpen_lt continuous_fst continuous_snd).measurableSet.inter
        (isOpen_lt continuous_snd continuous_const).measurableSet)
  have hG_meas : Measurable G := (hdg_meas.comp measurable_snd).indicator hset
  have hG_bound : ∀ p : ℝ × ℝ, ‖G p‖ ≤ Mdg := by
    intro p
    by_cases hp : p ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < δ}
    · simp only [G, dg_ext, indicator_of_mem hp]
      exact hMdg (clamp p.2) (hclamp_mem p.2)
    · simp only [G, indicator_of_notMem hp, norm_zero]
      exact (norm_nonneg (deriv g 0)).trans (hMdg 0 ⟨le_rfl, hδ.le⟩)
  have hcomp_swap (μ : Measure ℝ) (hμ : μ ≤ m.dominatingMeasure) :
      ∫ r, (∫ u in Ioc (0 : ℝ) δ, F r u) ∂(μ.restrict (Ico 0 δ)) =
        ∫ u in Ioo (0 : ℝ) δ, deriv g u * (μ.real (Ico 0 u) : ℂ) := by
    have hμ_fin : IsFiniteMeasure (μ.restrict (Ico 0 δ)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (hμ (Ico 0 δ)).trans_lt hm_fin⟩
    have hG_int : Integrable (Function.uncurry (Function.curry G))
        ((μ.restrict (Ico 0 δ)).prod (volume.restrict (Ioc 0 δ))) :=
      Integrable.mono' (g := fun _ ↦ Mdg) (integrable_const Mdg) hG_meas.aestronglyMeasurable
        (ae_of_all _ hG_bound)
    have hFG_eq : ∫ r in Ico (0 : ℝ) δ, (∫ u in Ioc (0 : ℝ) δ, F r u) ∂μ =
        ∫ r in Ico (0 : ℝ) δ, (∫ u in Ioc (0 : ℝ) δ, Function.curry G r u) ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ico fun r hr ↦ ?_
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      by_cases hru : r < u ∧ u < δ
      · have hu2 : u ∈ Icc (0 : ℝ) δ := ⟨hr.1.trans hru.1.le, hru.2.le⟩
        simp [F, G, dg_ext, hr.1, hru, hclamp_eq u hu2]
      · simp [F, G, hru]
    rw [hFG_eq, _root_.MeasureTheory.integral_integral_swap hG_int,
      _root_.MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hG_u : ∀ r, Function.curry G r u = (Ico 0 u).indicator (fun _ ↦ deriv g u) r := by
      intro r
      by_cases hr0 : 0 ≤ r
      · by_cases hru : r < u
        · have hu2 : u ∈ Icc (0 : ℝ) δ := ⟨hu.1.le, hu.2.le⟩
          simp [G, dg_ext, hr0, hru, hu.2, hclamp_eq u hu2]
        · simp [G, hr0, hru]
      · simp [G, hr0]
    simp_rw [hG_u]
    have hinter : Ico 0 u ∩ Ico 0 δ = Ico 0 u := by
      ext r; simp only [mem_inter_iff, mem_Ico]; constructor
      · rintro ⟨h1, _⟩; exact h1
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, h1, h2.trans hu.2⟩
    rw [_root_.MeasureTheory.integral_indicator measurableSet_Ico,
      Measure.restrict_restrict measurableSet_Ico, hinter,
      _root_.MeasureTheory.integral_const, Complex.real_smul, mul_comm]
    simp [Measure.real]
  have hrhs_eq : mR.integral (fun r ↦ g δ - g r) =
      ∫ u in (0 : ℝ)..δ, deriv g u * ν.complexMass (Metric.ball 0 u) := by
    have hcongr : mR.integral (fun r ↦ g δ - g r) =
        mR.integral (fun r ↦ ∫ u in Ioc (0 : ℝ) δ, F r u) := by
      simp only [integral_def, mR, restrict_rePos, restrict_reNeg, restrict_imPos, restrict_imNeg]
      congr 1
      · congr 1 <;> refine setIntegral_congr_fun measurableSet_Ico fun r hr ↦ hftc r hr
      · congr 1
        congr 1 <;> refine setIntegral_congr_fun measurableSet_Ico fun r hr ↦ hftc r hr
    rw [hcongr]
    simp only [integral_def, mR, restrict_rePos, restrict_reNeg, restrict_imPos, restrict_imNeg,
      hcomp_swap m.rePos (rePos_le_dominatingMeasure m),
      hcomp_swap m.reNeg (reNeg_le_dominatingMeasure m),
      hcomp_swap m.imPos (imPos_le_dominatingMeasure m),
      hcomp_swap m.imNeg (imNeg_le_dominatingMeasure m)]
    have hint_u (μ : Measure ℝ) (hμ : μ ≤ m.dominatingMeasure) :
        IntegrableOn (fun u ↦ deriv g u * (μ.real (Ico 0 u) : ℂ)) (Ioo 0 δ) volume := by
      have hμ_fin : μ (Ico 0 δ) < ∞ := (hμ (Ico 0 δ)).trans_lt hm_fin
      let φ : ℝ → ℝ := fun u ↦ μ.real (Ico 0 (min u δ))
      have hφ_mono : Monotone φ := fun a b hab ↦ by
        have hb_fin : μ (Ico 0 (min b δ)) < ∞ :=
          (measure_mono (Ico_subset_Ico_right (min_le_right b δ))).trans_lt
            ((hμ (Ico 0 δ)).trans_lt hm_fin)
        exact ENNReal.toReal_mono hb_fin.ne
          (measure_mono (Ico_subset_Ico_right (min_le_min_right δ hab)))
      have heq_on : EqOn (fun u ↦ deriv g u * (μ.real (Ico 0 u) : ℂ))
          (fun u ↦ deriv g u * (φ u : ℂ)) (Ioo 0 δ) := by
        intro u hu
        simp [φ, min_eq_left hu.2.le]
      refine (Integrable.mono'
        (g := fun _ ↦ Mdg * μ.real (Ico 0 δ))
        (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        ((hg_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo |>.mul
          (Complex.measurable_ofReal.comp hφ_mono.measurable).aestronglyMeasurable) ?_).congr
        (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ (heq_on hu).symm)
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Filter.Eventually.of_forall fun u hu ↦ ?_
      dsimp only [Pi.mul_apply, Function.comp_apply, φ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
      exact mul_le_mul (hMdg u (Ioo_subset_Icc_self hu))
        (ENNReal.toReal_mono hμ_fin.ne (measure_mono (Ico_subset_Ico_right (min_le_right u δ))))
        measureReal_nonneg ((norm_nonneg (deriv g 0)).trans (hMdg 0 ⟨le_rfl, hδ.le⟩))
    have h1 := hint_u m.rePos (rePos_le_dominatingMeasure m)
    have h2 := hint_u m.reNeg (reNeg_le_dominatingMeasure m)
    have h3 := hint_u m.imPos (imPos_le_dominatingMeasure m)
    have h4 := hint_u m.imNeg (imNeg_le_dominatingMeasure m)
    rw [← _root_.MeasureTheory.integral_sub h1 h2, ← _root_.MeasureTheory.integral_sub h3 h4,
      ← _root_.MeasureTheory.integral_const_mul]
    have hadd12 := _root_.MeasureTheory.integral_add (h1.sub h2)
      ((h3.sub h4).const_mul Complex.I)
    simp only [Pi.sub_apply] at hadd12
    rw [← hadd12, intervalIntegral.integral_of_le hδ.le,
      _root_.MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [← hmass_eq u (Ioo_subset_Ioc_self hu), complexMass_def]
    ring
  calc
    m.setIntegral (Ico 0 δ) g
      = g δ * ν.complexMass (Metric.ball 0 δ) - mR.integral (fun r ↦ g δ - g r) := by
          linear_combination hsub_eq
    _ = g δ * ν.complexMass (Metric.ball 0 δ) -
          ∫ u in (0 : ℝ)..δ, deriv g u * ν.complexMass (Metric.ball 0 u) := by
          rw [hrhs_eq]

/-- Radial ball integration by parts on `EuclideanSpace ℝ (Fin d)`:
$\int_{B_\delta(0)} g(\lVert x \rVert) \, d\nu(x) =
g(\delta) \, \nu(B_\delta(0)) - \int_0^\delta g'(u) \, \nu(B_u(0)) \, du$. -/
theorem setIntegral_ball_radial_eq {d : ℕ}
    (ν : LocallyFiniteComplexMeasure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteComplexMeasure ν]
    {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℂ}
    (hg_diff : ∀ u ∈ Icc (0 : ℝ) δ, DifferentiableAt ℝ g u)
    (hg_cont : ContinuousOn (deriv g) (Icc (0 : ℝ) δ)) :
    ν.setIntegral (Metric.ball 0 δ) (fun x ↦ g ‖x‖) =
      g δ * ν.complexMass (Metric.ball 0 δ) -
        ∫ u in (0 : ℝ)..δ, deriv g u * ν.complexMass (Metric.ball 0 u) := by
  have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) ⁻¹' Ico 0 δ = Metric.ball 0 δ := by
    ext x; simp [norm_nonneg x]
  have hrad : ν.setIntegral (Metric.ball 0 δ) (fun x ↦ g ‖x‖) =
      ν.radialPushforward.setIntegral (Ico 0 δ) g := by
    let clamp : ℝ → ℝ := fun u ↦ max 0 (min u δ)
    have hclamp_mem : ∀ u, clamp u ∈ Icc 0 δ := fun u ↦
      ⟨le_max_left 0 _, max_le hδ.le (min_le_right u δ)⟩
    have hg_cont_g : ContinuousOn g (Icc 0 δ) :=
      fun u hu ↦ (hg_diff u hu).continuousAt.continuousWithinAt
    have hg_ext_meas : Measurable (fun u ↦ g (clamp u)) :=
      (hg_cont_g.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
        hclamp_mem).measurable
    have hg_ind_meas : Measurable ((Ico 0 δ).indicator g) := by
      have heq : (Ico 0 δ).indicator g = (Ico 0 δ).indicator (fun u ↦ g (clamp u)) := by
        ext u
        by_cases hu : u ∈ Ico 0 δ
        · simp [hu, clamp, min_eq_left hu.2.le, max_eq_right hu.1]
        · simp [hu]
      rw [heq]
      exact hg_ext_meas.indicator measurableSet_Ico
    have hball_ind : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ).indicator (fun x ↦ g ‖x‖) =
        fun x ↦ (Ico 0 δ).indicator g ‖x‖ := by
      ext x
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ
      · have hx' : ‖x‖ ∈ Ico 0 δ := by rwa [← hpre] at hx
        simp [hx, hx']
      · have hx' : ‖x‖ ∉ Ico 0 δ := by rwa [← hpre] at hx
        simp [hx, hx']
    have h1 : ν.setIntegral (Metric.ball 0 δ) (fun x ↦ g ‖x‖) =
        ν.integral ((Metric.ball 0 δ).indicator (fun x ↦ g ‖x‖)) := by
      simp only [setIntegral_def, integral_def, restrict_rePos, restrict_reNeg,
        restrict_imPos, restrict_imNeg,
        _root_.MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet]
    have h2 : ν.radialPushforward.setIntegral (Ico 0 δ) g =
        ν.radialPushforward.integral ((Ico 0 δ).indicator g) := by
      simp only [setIntegral_def, integral_def, restrict_rePos, restrict_reNeg,
        restrict_imPos, restrict_imNeg,
        _root_.MeasureTheory.integral_indicator measurableSet_Ico]
    rw [h1, h2, hball_ind, integral_radial ν hg_ind_meas.aestronglyMeasurable]
  rw [hrad]
  exact integral_Ico_radialPushforward_eq ν hδ hg_diff hg_cont

end LocallyFiniteComplexMeasure

end PaperLib.MeasureTheory

