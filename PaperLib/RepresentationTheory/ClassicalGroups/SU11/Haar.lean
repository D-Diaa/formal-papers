module

public import PaperLib.RepresentationTheory.ClassicalGroups.SU11.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Haar Measure on $\mathrm{SU}(1, 1)$ and Coordinate Integration Formulas

This module constructs the Haar measure `PaperLib.Matrix.SU11.haarMeasure` on $\mathrm{SU}(1, 1)$
via its Euler parametrization, establishes Fubini integration and integrability formulas in Euler
coordinates, and derives the hyperbolic coordinate reduction
$x = 1 - 2\tanh^2(\tau/2) \in (-1, 1)$:

1. **Euler chart Haar measure and Fubini formulas**: `PaperLib.Matrix.SU11.haarMeasure` pushes
   forward $(8\pi^2)^{-1} \sinh \tau \, d\tau \, d\varphi \, d\psi$ on
   $(0, \infty) \times (0, 2\pi) \times (-2\pi, 2\pi)$ under `PaperLib.Matrix.SU11.euler`, with
   definitional identity `PaperLib.Matrix.SU11.haarMeasure_def`, Lebesgue integration formula
   `PaperLib.Matrix.SU11.lintegral_haarMeasure_eq_euler`, integrability equivalence
   `PaperLib.Matrix.SU11.integrable_haarMeasure_iff_euler`, and Bochner Fubini formula
   `PaperLib.Matrix.SU11.integral_haarMeasure_eq_euler`.
2. **Hyperbolic coordinate reduction**: substituting $x = 1 - 2\tanh^2(\tau/2) \in (-1, 1)$
   transforms `PaperLib.Matrix.SU11.haarMeasure` integrals into
   $(2\pi^2)^{-1} \int_{-1}^1 (1+x)^{-2} \int_0^{2\pi} \int_{-2\pi}^{2\pi} G(x, \varphi, \psi)
   \, d\psi \, d\varphi \, dx$ (`PaperLib.Matrix.SU11.integrable_haarMeasure_iff_x_coord`,
   `PaperLib.Matrix.SU11.integral_haarMeasure_eq_x_coord`).

(Bi-invariance of `PaperLib.Matrix.SU11.haarMeasure` under left and right multiplication is proved
in `PaperLib.RepresentationTheory.ClassicalGroups.SU11.HaarInvariance`.)

## Main declarations

* `PaperLib.Matrix.SU11.haarMeasure`, `PaperLib.Matrix.SU11.haarMeasure_def`: the Haar measure on
  `PaperLib.Matrix.SU11`.
* `PaperLib.Matrix.SU11.lintegral_haarMeasure_eq_euler`,
  `PaperLib.Matrix.SU11.integrable_haarMeasure_iff_euler`,
  `PaperLib.Matrix.SU11.integral_haarMeasure_eq_euler`.
* `PaperLib.Matrix.SU11.integrable_haarMeasure_iff_x_coord`,
  `PaperLib.Matrix.SU11.integral_haarMeasure_eq_x_coord`.

## References

* N. Ja. Vilenkin, *Special Functions and the Theory of Group Representations*, Transl. Math.
  Monographs **22**, Amer. Math. Soc., 1968, DOI: `10.1090/mmono/022`.
* A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton Univ. Press, 1986, DOI: `10.1515/9781400883974`.
-/

public section

open MeasureTheory Set

open scoped ENNReal

namespace PaperLib.Matrix

/-! ### Section 1: Euler chart Haar measure and Fubini integration -/

private noncomputable def eulerDomain : Set (ℝ × ℝ × ℝ) :=
  Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ
    Set.Ioo (-2 * Real.pi) (2 * Real.pi)

private noncomputable def eulerMap (p : ℝ × ℝ × ℝ) : SU11 :=
  SU11.euler p.1 p.2.1 p.2.2

private noncomputable def eulerDensity (p : ℝ × ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 / (8 * Real.pi ^ 2)) * Real.sinh p.1)

private theorem measurableSet_eulerDomain : MeasurableSet eulerDomain :=
  measurableSet_Ioi.prod (measurableSet_Ioo.prod measurableSet_Ioo)

private theorem measurable_eulerDensity : Measurable eulerDensity :=
  ENNReal.measurable_ofReal.comp
    (measurable_const.mul (Real.continuous_sinh.measurable.comp measurable_fst))

private theorem measurableEmbedding_eulerDomain :
    MeasurableEmbedding (eulerDomain.domRestrict eulerMap) :=
  SU11.continuous_euler.continuousOn.measurableEmbedding
    measurableSet_eulerDomain SU11.injOn_euler

/-- The Haar measure on `SU11`, defined on the open Euler coordinate chart
`(0, ∞) × (0, 2π) × (-2π, 2π)` by pushing forward the density `(8π²)⁻¹ sinh τ`. -/
noncomputable def SU11.haarMeasure : Measure SU11 :=
  Measure.map (fun p : ℝ × ℝ × ℝ ↦ SU11.euler p.1 p.2.1 p.2.2)
    (((volume : Measure (ℝ × ℝ × ℝ)).restrict
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ
        Set.Ioo (-2 * Real.pi) (2 * Real.pi))).withDensity
      fun p : ℝ × ℝ × ℝ ↦ ENNReal.ofReal ((1 / (8 * Real.pi ^ 2)) * Real.sinh p.1))

/-- Definitional expansion of `SU11.haarMeasure` as the Euler chart pushforward measure. -/
theorem SU11.haarMeasure_def :
    SU11.haarMeasure =
      Measure.map (fun p : ℝ × ℝ × ℝ ↦ SU11.euler p.1 p.2.1 p.2.2)
        (((volume : Measure (ℝ × ℝ × ℝ)).restrict
          (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ
            Set.Ioo (-2 * Real.pi) (2 * Real.pi))).withDensity
          fun p : ℝ × ℝ × ℝ ↦ ENNReal.ofReal ((1 / (8 * Real.pi ^ 2)) * Real.sinh p.1)) := by
  rw [SU11.haarMeasure]

private noncomputable def eulerSubMeasure : Measure eulerDomain :=
  ((volume : Measure (ℝ × ℝ × ℝ)).withDensity eulerDensity).comap Subtype.val

private theorem map_subtype_coe_eulerSubMeasure :
    Measure.map (Subtype.val : eulerDomain → ℝ × ℝ × ℝ) eulerSubMeasure =
      (volume.restrict eulerDomain).withDensity eulerDensity := by
  rw [eulerSubMeasure, map_comap_subtype_coe measurableSet_eulerDomain,
    ← restrict_withDensity measurableSet_eulerDomain]

private theorem haarMeasure_eq_map_domRestrict :
    SU11.haarMeasure = Measure.map (eulerDomain.domRestrict eulerMap) eulerSubMeasure := by
  have heul_meas : Measurable eulerMap := SU11.continuous_euler.measurable
  change Measure.map eulerMap ((volume.restrict eulerDomain).withDensity eulerDensity) = _
  rw [← map_subtype_coe_eulerSubMeasure, Measure.map_map heul_meas measurable_subtype_coe]
  rfl

private theorem lintegral_eulerSubMeasure (g : ℝ × ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ x : eulerDomain, g x.1 ∂eulerSubMeasure =
      ∫⁻ p, g p ∂((volume.restrict eulerDomain).withDensity eulerDensity) := by
  rw [← (MeasurableEmbedding.subtype_coe measurableSet_eulerDomain).lintegral_map,
    map_subtype_coe_eulerSubMeasure]

private theorem integrable_eulerSubMeasure {E : Type*} [NormedAddCommGroup E]
    (g : ℝ × ℝ × ℝ → E) :
    Integrable (fun x : eulerDomain ↦ g x.1) eulerSubMeasure ↔
      Integrable g ((volume.restrict eulerDomain).withDensity eulerDensity) := by
  rw [← map_subtype_coe_eulerSubMeasure]
  exact ((MeasurableEmbedding.subtype_coe measurableSet_eulerDomain).integrable_map_iff
    (g := g)).symm

private theorem integral_eulerSubMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ × ℝ × ℝ → E) :
    ∫ x : eulerDomain, g x.1 ∂eulerSubMeasure =
      ∫ p, g p ∂((volume.restrict eulerDomain).withDensity eulerDensity) := by
  rw [← (MeasurableEmbedding.subtype_coe measurableSet_eulerDomain).integral_map,
    map_subtype_coe_eulerSubMeasure]

private theorem volume_restrict_eulerDomain_ac :
    volume.restrict eulerDomain ≪ (volume.restrict eulerDomain).withDensity eulerDensity := by
  refine withDensity_absolutelyContinuous' measurable_eulerDensity.aemeasurable ?_
  refine (ae_restrict_iff' measurableSet_eulerDomain).mpr (ae_of_all _ fun p hp ↦ ?_)
  exact (ENNReal.ofReal_pos.mpr (mul_pos (by positivity)
    (Real.sinh_pos_iff.mpr hp.1))).ne'

/-- Lebesgue integration formula for `SU11.haarMeasure` in Euler coordinates `(τ, φ, ψ)` over
`(0, ∞) × (0, 2π) × (-2π, 2π)`. -/
theorem SU11.lintegral_haarMeasure_eq_euler (f : SU11 → ℝ≥0∞)
    (hf : AEMeasurable f SU11.haarMeasure) :
    ∫⁻ g, f g ∂SU11.haarMeasure =
      ∫⁻ τ in Set.Ioi (0 : ℝ), ∫⁻ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ∫⁻ ψ in Set.Ioo (-2 * Real.pi) (2 * Real.pi),
          ENNReal.ofReal ((1 / (8 * Real.pi ^ 2)) * Real.sinh τ) * f (SU11.euler τ φ ψ) := by
  obtain ⟨f₀, hf₀_meas, hf₀_eq⟩ := hf
  have hf₀_eq' : f =ᵐ[Measure.map eulerMap ((volume.restrict eulerDomain).withDensity
      eulerDensity)] f₀ := hf₀_eq
  have hf₀_dom : (f ∘ eulerMap) =ᵐ[(volume.restrict eulerDomain).withDensity eulerDensity]
      (f₀ ∘ eulerMap) :=
    ae_eq_comp SU11.continuous_euler.aemeasurable hf₀_eq'
  have hae_comp : AEMeasurable (fun p : ℝ × ℝ × ℝ ↦ f (eulerMap p))
      (volume.restrict eulerDomain) :=
    ⟨f₀ ∘ eulerMap, hf₀_meas.comp SU11.continuous_euler.measurable,
      volume_restrict_eulerDomain_ac hf₀_dom⟩
  have h1 : ∫⁻ g, f g ∂SU11.haarMeasure =
      ∫⁻ p in eulerDomain, eulerDensity p * f (eulerMap p) ∂volume := by
    rw [haarMeasure_eq_map_domRestrict, measurableEmbedding_eulerDomain.lintegral_map]
    change ∫⁻ x : eulerDomain, (fun p ↦ f (eulerMap p)) x.1 ∂eulerSubMeasure = _
    rw [lintegral_eulerSubMeasure (fun p ↦ f (eulerMap p)),
      lintegral_withDensity_eq_lintegral_mul₀' measurable_eulerDensity.aemeasurable
        (hae_comp.mono_ac (withDensity_absolutelyContinuous _ _))]
    rfl
  rw [h1]
  have hae : AEMeasurable (fun p : ℝ × ℝ × ℝ ↦ eulerDensity p * f (eulerMap p))
      (volume.restrict eulerDomain) :=
    measurable_eulerDensity.aemeasurable.mul hae_comp
  have hprod : volume.restrict eulerDomain =
      ((volume : Measure ℝ).restrict (Set.Ioi 0)).prod
        (((volume : Measure ℝ).restrict (Set.Ioo 0 (2 * Real.pi))).prod
          ((volume : Measure ℝ).restrict (Set.Ioo (-2 * Real.pi) (2 * Real.pi)))) := by
    simp only [eulerDomain, Measure.volume_eq_prod, Measure.prod_restrict]
  rw [hprod] at hae ⊢
  rw [lintegral_prod _ hae]
  have hae_ae : ∀ᵐ τ ∂((volume : Measure ℝ).restrict (Set.Ioi 0)),
      AEMeasurable (fun y : ℝ × ℝ ↦ eulerDensity (τ, y) * f (eulerMap (τ, y)))
        (((volume : Measure ℝ).restrict (Set.Ioo 0 (2 * Real.pi))).prod
          ((volume : Measure ℝ).restrict (Set.Ioo (-2 * Real.pi) (2 * Real.pi)))) := by
    obtain ⟨g₀, hg₀_meas, hg₀_eq⟩ := hae
    filter_upwards [Measure.ae_ae_of_ae_prod hg₀_eq] with τ hτ
    exact ⟨fun y ↦ g₀ (τ, y), hg₀_meas.comp measurable_prodMk_left, hτ⟩
  refine lintegral_congr_ae ?_
  filter_upwards [hae_ae] with τ hτ
  exact lintegral_prod _ hτ

/-- Characterization of Bochner integrability with respect to `SU11.haarMeasure` in Euler
coordinates `(τ, φ, ψ) ∈ (0, ∞) × (0, 2π) × (-2π, 2π)`. -/
theorem SU11.integrable_haarMeasure_iff_euler
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : SU11 → E) :
    Integrable F SU11.haarMeasure ↔
      IntegrableOn
        (fun p : ℝ × ℝ × ℝ ↦
          ((1 / (8 * Real.pi ^ 2)) * Real.sinh p.1) • F (SU11.euler p.1 p.2.1 p.2.2))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ
          Set.Ioo (-2 * Real.pi) (2 * Real.pi))
        volume := by
  rw [haarMeasure_eq_map_domRestrict, measurableEmbedding_eulerDomain.integrable_map_iff]
  change Integrable (fun x : eulerDomain ↦ (fun p ↦ F (eulerMap p)) x.1) eulerSubMeasure ↔ _
  rw [integrable_eulerSubMeasure (fun p ↦ F (eulerMap p)), IntegrableOn]
  have hlt : ∀ᵐ p ∂(volume.restrict eulerDomain), eulerDensity p < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul' measurable_eulerDensity hlt]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_eulerDomain] with p hp
  have hnonneg : 0 ≤ (1 / (8 * Real.pi ^ 2)) * Real.sinh p.1 :=
    mul_nonneg (by positivity) (Real.sinh_nonneg_iff.mpr hp.1.le)
  dsimp only [eulerDensity, eulerMap]
  rw [ENNReal.toReal_ofReal hnonneg]

private theorem setIntegral_prod_triple
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ × ℝ → E) {s₁ s₂ s₃ : Set ℝ} (hs₁ : MeasurableSet s₁)
    (hf : IntegrableOn f (s₁ ×ˢ s₂ ×ˢ s₃) volume) :
    ∫ p in s₁ ×ˢ s₂ ×ˢ s₃, f p ∂volume =
      ∫ x in s₁, ∫ y in s₂, ∫ z in s₃, f (x, y, z) ∂volume ∂volume ∂volume := by
  have hprod : (volume : Measure (ℝ × ℝ × ℝ)) =
      (volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    simp only [Measure.volume_eq_prod]
  rw [hprod] at hf ⊢
  rw [setIntegral_prod _ hf]
  have hf_ae : ∀ᵐ x ∂((volume : Measure ℝ).restrict s₁),
      IntegrableOn (fun q : ℝ × ℝ ↦ f (x, q.1, q.2)) (s₂ ×ˢ s₃) volume := by
    rw [IntegrableOn, ← Measure.prod_restrict] at hf
    simpa only [IntegrableOn, Measure.volume_eq_prod] using hf.prod_right_ae
  refine setIntegral_congr_ae hs₁ ?_
  filter_upwards [(ae_restrict_iff' hs₁).mp hf_ae] with x hx hxs
  have hx' := hx hxs
  rw [Measure.volume_eq_prod] at hx'
  exact setIntegral_prod (fun q : ℝ × ℝ ↦ f (x, q.1, q.2)) hx'

/-- Bochner Fubini integration formula for `SU11.haarMeasure` in Euler coordinates `(τ, φ, ψ)`
over `(0, ∞) × (0, 2π) × (-2π, 2π)`. -/
theorem SU11.integral_haarMeasure_eq_euler
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SU11 → E) (hF : Integrable F SU11.haarMeasure) :
    ∫ g, F g ∂SU11.haarMeasure =
      ∫ τ in Set.Ioi (0 : ℝ), ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ∫ ψ in Set.Ioo (-2 * Real.pi) (2 * Real.pi),
          ((1 / (8 * Real.pi ^ 2)) * Real.sinh τ) • F (SU11.euler τ φ ψ) := by
  have hInt : IntegrableOn
      (fun p : ℝ × ℝ × ℝ ↦
        ((1 / (8 * Real.pi ^ 2)) * Real.sinh p.1) • F (SU11.euler p.1 p.2.1 p.2.2))
      eulerDomain volume :=
    (SU11.integrable_haarMeasure_iff_euler F).mp hF
  have h1 : ∫ g, F g ∂SU11.haarMeasure =
      ∫ p in eulerDomain,
        ((1 / (8 * Real.pi ^ 2)) * Real.sinh p.1) • F (SU11.euler p.1 p.2.1 p.2.2) ∂volume := by
    rw [haarMeasure_eq_map_domRestrict, measurableEmbedding_eulerDomain.integral_map]
    change ∫ x : eulerDomain, (fun p ↦ F (eulerMap p)) x.1 ∂eulerSubMeasure = _
    rw [integral_eulerSubMeasure (fun p ↦ F (eulerMap p)),
      integral_withDensity_eq_integral_toReal_smul measurable_eulerDensity
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_eulerDomain fun p hp ↦ ?_
    have hnonneg : 0 ≤ (1 / (8 * Real.pi ^ 2)) * Real.sinh p.1 :=
      mul_nonneg (by positivity) (Real.sinh_nonneg_iff.mpr hp.1.le)
    dsimp only [eulerDensity, eulerMap]
    rw [ENNReal.toReal_ofReal hnonneg]
  rw [h1]
  exact setIntegral_prod_triple _ measurableSet_Ioi hInt

/-! ### Section 2: Hyperbolic coordinate reduction $x = 1 - 2\tanh^2(\tau/2) \in (-1, 1)$ -/

private noncomputable def xOfTau (τ : ℝ) : ℝ :=
  1 - 2 * Real.tanh (τ / 2) ^ 2

private theorem hasDerivAt_tanh_real (u : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh u ^ 2) u := by
  have hfn : Real.tanh = Real.sinh / Real.cosh := funext Real.tanh_eq_sinh_div_cosh
  rw [hfn]
  convert (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (Real.cosh_pos u).ne' using 1
  have hcs := Real.cosh_sq_sub_sinh_sq u
  field_simp; linarith

private theorem hasDerivAt_xOfTau (τ : ℝ) :
    HasDerivAt xOfTau (-2 * Real.sinh (τ / 2) / Real.cosh (τ / 2) ^ 3) τ := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) τ := by
    simpa [div_eq_inv_mul] using (hasDerivAt_id τ).const_mul (1 / 2 : ℝ)
  have htanh := (hasDerivAt_tanh_real (τ / 2)).comp τ hdiv
  have hpow := ((htanh.pow 2).const_mul 2).const_sub 1
  have hfn : (fun x : ℝ ↦ 1 - 2 * ((Real.tanh ∘ fun t : ℝ ↦ t / 2) ^ 2) x) = xOfTau := rfl
  rw [hfn] at hpow
  convert hpow using 1
  rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Function.comp_apply, Real.tanh_eq_sinh_div_cosh]
  have hch : Real.cosh (τ / 2) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp; ring

private theorem injOn_xOfTau : Set.InjOn xOfTau (Set.Ioi (0 : ℝ)) := by
  intro τ₁ hτ₁ τ₂ hτ₂ heq
  have hτ₁_pos : 0 < τ₁ := hτ₁
  have hτ₂_pos : 0 < τ₂ := hτ₂
  have hsq : Real.tanh (τ₁ / 2) ^ 2 = Real.tanh (τ₂ / 2) ^ 2 := by
    dsimp only [xOfTau] at heq; linarith
  have ht₁ : 0 < Real.tanh (τ₁ / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
  have ht₂ : 0 < Real.tanh (τ₂ / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
  have ht : Real.tanh (τ₁ / 2) = Real.tanh (τ₂ / 2) := by nlinarith
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh] at ht
  have hsub_zero : Real.sinh (τ₁ / 2 - τ₂ / 2) = 0 := by
    rw [Real.sinh_sub]
    have hc₁ : Real.cosh (τ₁ / 2) ≠ 0 := (Real.cosh_pos _).ne'
    have hc₂ : Real.cosh (τ₂ / 2) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp at ht; linarith
  linarith [Real.sinh_eq_zero.mp hsub_zero]

private theorem image_xOfTau : xOfTau '' Set.Ioi (0 : ℝ) = Set.Ioo (-1 : ℝ) 1 := by
  ext x
  simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo, xOfTau]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    have hch_pos : 0 < Real.cosh (τ / 2) := Real.cosh_pos _
    have hsh_pos : 0 < Real.sinh (τ / 2) := Real.sinh_pos_iff.mpr (by linarith)
    have hcs := Real.cosh_sq_sub_sinh_sq (τ / 2)
    have ht_pos : 0 < Real.tanh (τ / 2) ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh]; exact sq_pos_of_pos (div_pos hsh_pos hch_pos)
    have ht_lt : Real.tanh (τ / 2) ^ 2 < 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_lt_one (sq_pos_of_pos hch_pos)]; linarith
    constructor <;> linarith
  · rintro ⟨hx_lo, hx_hi⟩
    set s := Real.sqrt ((1 - x) / 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_lt : s < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    set u := Real.sqrt ((1 + s) / (1 - s))
    have hu_gt : 1 < u := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by rw [one_lt_div (by linarith)]; linarith)
    have hu_pos : 0 < u := by linarith
    refine ⟨2 * Real.log u, mul_pos two_pos (Real.log_pos hu_gt), ?_⟩
    rw [show 2 * Real.log u / 2 = Real.log u by ring, Real.tanh_eq_sinh_div_cosh,
      Real.sinh_eq, Real.cosh_eq, Real.exp_log hu_pos, Real.exp_neg, Real.exp_log hu_pos]
    have hu2 : u ^ 2 = (1 + s) / (1 - s) := Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
    have htanh_eq : ((u - u⁻¹) / 2) / ((u + u⁻¹) / 2) = s := by
      have h1 : (u - u⁻¹) / (u + u⁻¹) = (u ^ 2 - 1) / (u ^ 2 + 1) := by field_simp
      rw [div_div_div_cancel_right₀ two_ne_zero, h1, hu2]
      field_simp; ring
    rw [htanh_eq, Real.sq_sqrt (by linarith)]
    ring

private theorem weight_xOfTau_eq {τ : ℝ} (hτ : 0 < τ) :
    (1 / (2 * Real.pi ^ 2)) *
      (|-2 * Real.sinh (τ / 2) / Real.cosh (τ / 2) ^ 3| * (1 + xOfTau τ) ^ (-2 : ℤ)) =
      (1 / (8 * Real.pi ^ 2)) * Real.sinh τ := by
  have hch_pos : 0 < Real.cosh (τ / 2) := Real.cosh_pos _
  have hsh_pos : 0 < Real.sinh (τ / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hch_ne : Real.cosh (τ / 2) ≠ 0 := hch_pos.ne'
  have habs : |-2 * Real.sinh (τ / 2) / Real.cosh (τ / 2) ^ 3| =
      2 * Real.sinh (τ / 2) / Real.cosh (τ / 2) ^ 3 := by
    rw [abs_div, abs_of_pos (pow_pos hch_pos 3)]; congr 1; rw [abs_of_neg (by linarith)]; ring
  have hx1 : 1 + xOfTau τ = 2 / Real.cosh (τ / 2) ^ 2 := by
    dsimp only [xOfTau]; rw [Real.tanh_eq_sinh_div_cosh]
    have hcs := Real.cosh_sq_sub_sinh_sq (τ / 2); field_simp; linarith
  have hzpow : (2 / Real.cosh (τ / 2) ^ 2) ^ (-2 : ℤ) = Real.cosh (τ / 2) ^ 4 / 4 := by
    rw [show (-2 : ℤ) = Int.negSucc 1 from rfl, zpow_negSucc, show 1 + 1 = 2 from rfl]
    field_simp; ring
  have hsh : Real.sinh τ = 2 * Real.sinh (τ / 2) * Real.cosh (τ / 2) := by
    have h := Real.sinh_add (τ / 2) (τ / 2); ring_nf at h ⊢; exact h
  rw [habs, hx1, hzpow, hsh]; field_simp; ring

private noncomputable def xCoordMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (xOfTau p.1, p.2.1, p.2.2)

private noncomputable def xCoordDomain : Set (ℝ × ℝ × ℝ) :=
  Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ
    Set.Ioo (-2 * Real.pi) (2 * Real.pi)

private noncomputable def xCoordDensity (p : ℝ × ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 / (2 * Real.pi ^ 2)) * ((1 + p.1) ^ 2)⁻¹)

private theorem measurableSet_xCoordDomain : MeasurableSet xCoordDomain :=
  measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)

private theorem measurable_xCoordDensity : Measurable xCoordDensity :=
  ENNReal.measurable_ofReal.comp (measurable_const.mul
    ((measurable_const.add measurable_fst).pow_const 2).inv)

private theorem continuous_xOfTau : Continuous xOfTau := by
  change Continuous fun τ : ℝ ↦ 1 - 2 * Real.tanh (τ / 2) ^ 2
  simp_rw [Real.tanh_eq_sinh_div_cosh]
  exact continuous_const.sub (continuous_const.mul
    ((Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne').comp
      (continuous_id.div_const 2) |>.pow 2))

private theorem continuous_xCoordMap : Continuous xCoordMap :=
  continuous_xOfTau.comp continuous_fst |>.prodMk (continuous_snd.fst.prodMk continuous_snd.snd)

private theorem injOn_xCoordMap : Set.InjOn xCoordMap eulerDomain := by
  rintro ⟨τ₁, φ₁, ψ₁⟩ ⟨hτ₁, _⟩ ⟨τ₂, φ₂, ψ₂⟩ ⟨hτ₂, _⟩ heq
  have hτ : τ₁ = τ₂ := injOn_xOfTau hτ₁ hτ₂ (congrArg Prod.fst heq)
  have h2 : φ₁ = φ₂ := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) heq
  have h3 : ψ₁ = ψ₂ := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) heq
  subst hτ h2 h3; rfl

private theorem measurableEmbedding_xCoordMap :
    MeasurableEmbedding (eulerDomain.domRestrict xCoordMap) :=
  continuous_xCoordMap.continuousOn.measurableEmbedding
    measurableSet_eulerDomain injOn_xCoordMap

private theorem map_xOfTau_measure :
    Measure.map xOfTau
      (((volume : Measure ℝ).restrict (Set.Ioi 0)).withDensity
        fun τ ↦ ENNReal.ofReal ((1 / (8 * Real.pi ^ 2)) * Real.sinh τ)) =
      ((volume : Measure ℝ).restrict (Set.Ioo (-1 : ℝ) 1)).withDensity
        fun x ↦ ENNReal.ofReal ((1 / (2 * Real.pi ^ 2)) * ((1 + x) ^ 2)⁻¹) := by
  refine Measure.ext fun s hs ↦ ?_
  have hx_meas : Measurable xOfTau := continuous_xOfTau.measurable
  rw [Measure.map_apply hx_meas hs, withDensity_apply _ (hs.preimage hx_meas),
    withDensity_apply _ hs, Measure.restrict_restrict (hs.preimage hx_meas),
    Measure.restrict_restrict hs]
  have him_eq : s ∩ Set.Ioo (-1 : ℝ) 1 = xOfTau '' (xOfTau ⁻¹' s ∩ Set.Ioi 0) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨hxs, hxI⟩
      have hmem : x ∈ xOfTau '' Set.Ioi (0 : ℝ) := by rw [image_xOfTau]; exact hxI
      obtain ⟨τ, hτ, rfl⟩ := hmem
      exact ⟨τ, ⟨hxs, hτ⟩, rfl⟩
    · rintro ⟨τ, ⟨hτs, hτI⟩, rfl⟩
      refine ⟨hτs, ?_⟩
      rw [← image_xOfTau]
      exact ⟨τ, hτI, rfl⟩
  rw [him_eq, lintegral_image_eq_lintegral_abs_deriv_mul
    ((hs.preimage hx_meas).inter measurableSet_Ioi)
    (fun τ _ ↦ (hasDerivAt_xOfTau τ).hasDerivWithinAt)
    (injOn_xOfTau.mono inter_subset_right)
    (fun x ↦ ENNReal.ofReal ((1 / (2 * Real.pi ^ 2)) * ((1 + x) ^ 2)⁻¹))]
  refine setLIntegral_congr_fun ((hs.preimage hx_meas).inter measurableSet_Ioi) fun τ hτ ↦ ?_
  have hzpow : ((1 + xOfTau τ) ^ 2)⁻¹ = (1 + xOfTau τ) ^ (-2 : ℤ) := by
    rw [show (-2 : ℤ) = Int.negSucc 1 from rfl, zpow_negSucc, show 1 + 1 = 2 from rfl]
  rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_left_comm, hzpow, weight_xOfTau_eq hτ.2]

private theorem map_xCoordMap_domRestrict :
    Measure.map (eulerDomain.domRestrict xCoordMap) eulerSubMeasure =
      ((volume : Measure (ℝ × ℝ × ℝ)).restrict xCoordDomain).withDensity xCoordDensity := by
  set ν_ang : Measure (ℝ × ℝ) :=
    (volume : Measure (ℝ × ℝ)).restrict
      (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (-2 * Real.pi) (2 * Real.pi))
  have hw_τ : Measurable fun τ : ℝ ↦ ENNReal.ofReal ((1 / (8 * Real.pi ^ 2)) * Real.sinh τ) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul Real.continuous_sinh.measurable)
  have hw_x : Measurable fun x : ℝ ↦
      ENNReal.ofReal ((1 / (2 * Real.pi ^ 2)) * ((1 + x) ^ 2)⁻¹) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      ((measurable_const.add measurable_id).pow_const 2).inv)
  have hL : ((volume : Measure (ℝ × ℝ × ℝ)).restrict eulerDomain).withDensity eulerDensity =
      (((volume : Measure ℝ).restrict (Set.Ioi 0)).withDensity
        fun τ ↦ ENNReal.ofReal ((1 / (8 * Real.pi ^ 2)) * Real.sinh τ)).prod ν_ang := by
    rw [prod_withDensity_left hw_τ]
    simp only [eulerDomain, ν_ang, Measure.volume_eq_prod, Measure.prod_restrict]; rfl
  have hR : ((volume : Measure (ℝ × ℝ × ℝ)).restrict xCoordDomain).withDensity xCoordDensity =
      (((volume : Measure ℝ).restrict (Set.Ioo (-1 : ℝ) 1)).withDensity
        fun x ↦ ENNReal.ofReal ((1 / (2 * Real.pi ^ 2)) * ((1 + x) ^ 2)⁻¹)).prod ν_ang := by
    rw [prod_withDensity_left hw_x]
    simp only [xCoordDomain, ν_ang, Measure.volume_eq_prod, Measure.prod_restrict]; rfl
  have hmap : Measure.map (Prod.map xOfTau (id : ℝ × ℝ → ℝ × ℝ))
      ((((volume : Measure ℝ).restrict (Set.Ioi 0)).withDensity
        fun τ ↦ ENNReal.ofReal ((1 / (8 * Real.pi ^ 2)) * Real.sinh τ)).prod ν_ang) =
      (Measure.map xOfTau (((volume : Measure ℝ).restrict (Set.Ioi 0)).withDensity
        fun τ ↦ ENNReal.ofReal ((1 / (8 * Real.pi ^ 2)) * Real.sinh τ))).prod
        (Measure.map id ν_ang) :=
    (Measure.map_prod_map _ _ continuous_xOfTau.measurable measurable_id).symm
  have hcomp : xCoordMap = Prod.map xOfTau (id : ℝ × ℝ → ℝ × ℝ) := rfl
  have hcomp_sub : eulerDomain.domRestrict xCoordMap = xCoordMap ∘ Subtype.val := rfl
  rw [hcomp_sub, ← Measure.map_map continuous_xCoordMap.measurable measurable_subtype_coe,
    map_subtype_coe_eulerSubMeasure, hL, hR, ← map_xOfTau_measure, hcomp, hmap, Measure.map_id]

/-- Characterization of Bochner integrability with respect to `SU11.haarMeasure` in the
hyperbolic coordinate `x = 1 - 2 * Real.tanh (τ / 2) ^ 2 ∈ (-1, 1)`. -/
theorem SU11.integrable_haarMeasure_iff_x_coord
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SU11 → E) (G : ℝ → ℝ → ℝ → E)
    (hFG : ∀ τ > 0, ∀ φ ψ, F (SU11.euler τ φ ψ) = G (1 - 2 * Real.tanh (τ / 2) ^ 2) φ ψ) :
    Integrable F SU11.haarMeasure ↔
      IntegrableOn
        (fun p : ℝ × ℝ × ℝ ↦ (1 + p.1) ^ (-2 : ℤ) • G p.1 p.2.1 p.2.2)
        (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ
          Set.Ioo (-2 * Real.pi) (2 * Real.pi))
        volume := by
  rw [haarMeasure_eq_map_domRestrict, measurableEmbedding_eulerDomain.integrable_map_iff]
  have hcongr_eul : Integrable (fun x : eulerDomain ↦ F (eulerMap x.1)) eulerSubMeasure ↔
      Integrable (fun x : eulerDomain ↦ G (xOfTau x.1.1) x.1.2.1 x.1.2.2) eulerSubMeasure := by
    rw [integrable_eulerSubMeasure (fun p ↦ F (eulerMap p)),
      integrable_eulerSubMeasure (fun p ↦ G (xOfTau p.1) p.2.1 p.2.2)]
    refine integrable_congr ?_
    rw [← restrict_withDensity measurableSet_eulerDomain]
    filter_upwards [ae_restrict_mem measurableSet_eulerDomain] with p hp
    exact hFG p.1 hp.1 p.2.1 p.2.2
  change Integrable (fun x : eulerDomain ↦ F (eulerMap x.1)) eulerSubMeasure ↔ _
  rw [hcongr_eul]
  have hpush : Integrable (fun x : eulerDomain ↦ G (xOfTau x.1.1) x.1.2.1 x.1.2.2)
      eulerSubMeasure ↔
      Integrable (fun q : ℝ × ℝ × ℝ ↦ G q.1 q.2.1 q.2.2)
        (((volume : Measure (ℝ × ℝ × ℝ)).restrict xCoordDomain).withDensity xCoordDensity) := by
    rw [← map_xCoordMap_domRestrict]
    exact (measurableEmbedding_xCoordMap.integrable_map_iff
      (g := fun q : ℝ × ℝ × ℝ ↦ G q.1 q.2.1 q.2.2)).symm
  rw [hpush, integrable_withDensity_iff_integrable_smul' measurable_xCoordDensity
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hsmul : Integrable (fun p : ℝ × ℝ × ℝ ↦ (xCoordDensity p).toReal • G p.1 p.2.1 p.2.2)
      ((volume : Measure (ℝ × ℝ × ℝ)).restrict xCoordDomain) ↔
      IntegrableOn
        (fun p : ℝ × ℝ × ℝ ↦ (1 / (2 * Real.pi ^ 2)) • ((1 + p.1) ^ (-2 : ℤ) • G p.1 p.2.1 p.2.2))
        xCoordDomain volume := by
    refine integrable_congr ?_
    filter_upwards [ae_restrict_mem measurableSet_xCoordDomain] with p _
    have hnonneg : 0 ≤ (1 / (2 * Real.pi ^ 2)) * ((1 + p.1) ^ 2)⁻¹ :=
      mul_nonneg (by positivity) (inv_nonneg.mpr (sq_nonneg _))
    have hzpow : ((1 + p.1) ^ 2)⁻¹ = (1 + p.1) ^ (-2 : ℤ) := by
      rw [show (-2 : ℤ) = Int.negSucc 1 from rfl, zpow_negSucc, show 1 + 1 = 2 from rfl]
    rw [xCoordDensity, ENNReal.toReal_ofReal hnonneg, hzpow, mul_smul]
  rw [hsmul]
  exact integrable_smul_iff (by positivity) _

/-- Coordinate reduction of `SU11.haarMeasure` Bochner integrals to
`x = 1 - 2 * Real.tanh (τ / 2) ^ 2 ∈ (-1, 1)`. -/
theorem SU11.integral_haarMeasure_eq_x_coord
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SU11 → E) (G : ℝ → ℝ → ℝ → E)
    (hFG : ∀ τ > 0, ∀ φ ψ, F (SU11.euler τ φ ψ) = G (1 - 2 * Real.tanh (τ / 2) ^ 2) φ ψ)
    (hF : Integrable F SU11.haarMeasure) :
    ∫ g, F g ∂SU11.haarMeasure =
      (1 / (2 * Real.pi ^ 2)) • ∫ x in (-1 : ℝ)..1,
        (1 + x) ^ (-2 : ℤ) • ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ ψ in (-2 * Real.pi)..(2 * Real.pi), G x φ ψ := by
  have hInt : IntegrableOn
      (fun p : ℝ × ℝ × ℝ ↦ (1 + p.1) ^ (-2 : ℤ) • G p.1 p.2.1 p.2.2)
      xCoordDomain volume :=
    (SU11.integrable_haarMeasure_iff_x_coord F G hFG).mp hF
  have h1 : ∫ g, F g ∂SU11.haarMeasure =
      ∫ q in xCoordDomain,
        ((1 / (2 * Real.pi ^ 2)) * (1 + q.1) ^ (-2 : ℤ)) • G q.1 q.2.1 q.2.2 ∂volume := by
    rw [haarMeasure_eq_map_domRestrict, measurableEmbedding_eulerDomain.integral_map]
    change ∫ x : eulerDomain, (fun p ↦ F (eulerMap p)) x.1 ∂eulerSubMeasure = _
    rw [integral_eulerSubMeasure (fun p ↦ F (eulerMap p))]
    have hcongr : ∫ p : ℝ × ℝ × ℝ, F (eulerMap p) ∂
        ((volume.restrict eulerDomain).withDensity eulerDensity) =
        ∫ p : ℝ × ℝ × ℝ, G (xOfTau p.1) p.2.1 p.2.2 ∂
          ((volume.restrict eulerDomain).withDensity eulerDensity) := by
      refine integral_congr_ae ?_
      rw [← restrict_withDensity measurableSet_eulerDomain]
      filter_upwards [ae_restrict_mem measurableSet_eulerDomain] with p hp
      exact hFG p.1 hp.1 p.2.1 p.2.2
    rw [hcongr, ← integral_eulerSubMeasure (fun p ↦ G (xOfTau p.1) p.2.1 p.2.2)]
    have hpush : ∫ x : eulerDomain, G (xOfTau x.1.1) x.1.2.1 x.1.2.2 ∂eulerSubMeasure =
        ∫ q : ℝ × ℝ × ℝ, G q.1 q.2.1 q.2.2 ∂
          (((volume : Measure (ℝ × ℝ × ℝ)).restrict xCoordDomain).withDensity xCoordDensity) := by
      rw [← map_xCoordMap_domRestrict]
      exact (measurableEmbedding_xCoordMap.integral_map
        (g := fun q : ℝ × ℝ × ℝ ↦ G q.1 q.2.1 q.2.2)).symm
    rw [hpush, integral_withDensity_eq_integral_toReal_smul measurable_xCoordDensity
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_xCoordDomain fun q _ ↦ ?_
    have hnonneg : 0 ≤ (1 / (2 * Real.pi ^ 2)) * ((1 + q.1) ^ 2)⁻¹ :=
      mul_nonneg (by positivity) (inv_nonneg.mpr (sq_nonneg _))
    have hzpow : ((1 + q.1) ^ 2)⁻¹ = (1 + q.1) ^ (-2 : ℤ) := by
      rw [show (-2 : ℤ) = Int.negSucc 1 from rfl, zpow_negSucc, show 1 + 1 = 2 from rfl]
    rw [xCoordDensity, ENNReal.toReal_ofReal hnonneg, hzpow]
  rw [h1]
  have hInt_smul : IntegrableOn
      (fun q : ℝ × ℝ × ℝ ↦
        ((1 / (2 * Real.pi ^ 2)) * (1 + q.1) ^ (-2 : ℤ)) • G q.1 q.2.1 q.2.2)
      xCoordDomain volume := by
    refine IntegrableOn.congr_fun (hInt.smul (1 / (2 * Real.pi ^ 2))) (fun q _ ↦ ?_)
      measurableSet_xCoordDomain
    exact (mul_smul _ _ _).symm
  rw [xCoordDomain, setIntegral_prod_triple _ measurableSet_Ioo hInt_smul]
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  have hpi2 : -2 * Real.pi ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  simp only [mul_smul, integral_smul]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi]
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi2]

end PaperLib.Matrix
