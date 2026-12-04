/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pointwise Chapman–Kolmogorov, Heat Mass, and Canonical Kernel Regularization

Kernel regularization and semigroup propagation infrastructure for symmetric integral kernels
satisfying polynomial volume doubling `(D)`, upper and lower Gaussian bounds `(UG)` and `(LG)`,
and the a.e. Chapman–Kolmogorov identity `HasChapmanKolmogorov`.

## Main declarations

* `MeasureTheory.HasPointwiseChapmanKolmogorov`: pointwise everywhere Chapman–Kolmogorov identity
  `P (s + t) x y = ∫ w, P s x w * P t w y ∂μ`, together with its bridge to `HasChapmanKolmogorov`.
* `MeasureTheory.heatMass`: total heat kernel mass `t x ↦ ∫ y, P t x y ∂μ`, with uniform positive
  lower bound `le_heatMass`, finite upper bound `exists_heatMass_le`, measurability
  `measurable_heatMass`, and pointwise semigroup propagation `heatMass_add` under only a.e.
  `HasChapmanKolmogorov`.
* `MeasureTheory.integral_kernel_mul_integral_kernel_mul`: Fubini–Chapman–Kolmogorov identity
  `∫ w, P s x w * (∫ y, P t w y * v y ∂μ) ∂μ = ∫ y, P (s + t) x y * v y ∂μ` for bounded
  measurable `v`.
* `MeasureTheory.regKernel`: canonical regularized kernel
  `t x y ↦ ∫ w, P (t / 2) x w * P (t / 2) w y ∂μ`, which is symmetric, nonnegative, split-invariant,
  equals `P` `μ`-almost everywhere in `x` (and everywhere under `HasPointwiseChapmanKolmogorov`),
  obeys pointwise semigroup propagation `regKernel_add`, and satisfies a pointwise upper Gaussian
  bound `regKernel_le_gaussian`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter Metric Set PaperLib.MeasureTheory

namespace MeasureTheory

/-! ### 1. Pointwise Chapman–Kolmogorov Identity -/

section PointwiseCK

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

/-- Pointwise everywhere Chapman–Kolmogorov semigroup identity for a real kernel family `P`:
for all `s, t > 0` and all `x, y : Y`, `P (s + t) x y = ∫ w, P s x w * P t w y ∂μ`. -/
def HasPointwiseChapmanKolmogorov (μ : Measure Y) (P : ℝ → Y → Y → ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ t : ℝ, 0 < t → ∀ x y : Y,
    P (s + t) x y = ∫ w, P s x w * P t w y ∂μ

/-- Definitional unfolding of `MeasureTheory.HasPointwiseChapmanKolmogorov`. -/
theorem hasPointwiseChapmanKolmogorov_def (μ : Measure Y) (P : ℝ → Y → Y → ℝ) :
    HasPointwiseChapmanKolmogorov μ P =
      (∀ s : ℝ, 0 < s → ∀ t : ℝ, 0 < t → ∀ x y : Y,
        P (s + t) x y = ∫ w, P s x w * P t w y ∂μ) :=
  rfl

/-- Logical characterization of `MeasureTheory.HasPointwiseChapmanKolmogorov`. -/
@[grind =]
theorem hasPointwiseChapmanKolmogorov_iff {P : ℝ → Y → Y → ℝ} :
    HasPointwiseChapmanKolmogorov μ P ↔
      ∀ s : ℝ, 0 < s → ∀ t : ℝ, 0 < t → ∀ x y : Y,
        P (s + t) x y = ∫ w, P s x w * P t w y ∂μ :=
  Iff.rfl

/-- Pointwise Chapman–Kolmogorov together with a.e. integrability implies a.e.
`HasChapmanKolmogorov`. -/
theorem HasPointwiseChapmanKolmogorov.toHasChapmanKolmogorov {P : ℝ → Y → Y → ℝ}
    (h : HasPointwiseChapmanKolmogorov μ P)
    (hInt : ∀ s : ℝ, 0 < s → ∀ t : ℝ, 0 < t → ∀ y : Y,
      ∀ᵐ x ∂μ, Integrable (fun w ↦ P s x w * P t w y) μ) :
    HasChapmanKolmogorov μ P :=
  fun s hs t ht y ↦ ⟨hInt s hs t ht y, Filter.Eventually.of_forall fun x ↦ h s hs t ht x y⟩

end PointwiseCK

/-! ### 2. Heat Kernel Positivity, Integrability, and Mass Bounds -/

section HeatMassDef

variable {Y : Type*} [MeasurableSpace Y]

/-- Total real heat mass `t x ↦ ∫ y, P t x y ∂μ`. -/
def heatMass (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (t : ℝ) (x : Y) : ℝ :=
  ∫ y, P t x y ∂μ

/-- Definitional unfolding of `MeasureTheory.heatMass`. -/
theorem heatMass_def (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (t : ℝ) (x : Y) :
    heatMass μ P t x = ∫ y, P t x y ∂μ :=
  rfl

/-- The heat mass with respect to the zero measure vanishes identically. -/
@[simp]
theorem heatMass_zero_measure (P : ℝ → Y → Y → ℝ) (t : ℝ) (x : Y) :
    heatMass (0 : Measure Y) P t x = 0 := by
  simp [heatMass_def]

private lemma measurable_right_of_uncurry {P : ℝ → Y → Y → ℝ} {t : ℝ}
    (hMeas : Measurable (Function.uncurry (P t))) (x : Y) :
    Measurable (fun y ↦ P t x y) :=
  hMeas.comp (measurable_const.prodMk measurable_id)

private lemma measurable_left_of_uncurry {P : ℝ → Y → Y → ℝ} {t : ℝ}
    (hMeas : Measurable (Function.uncurry (P t))) (y : Y) :
    Measurable (fun x ↦ P t x y) :=
  hMeas.comp (measurable_id.prodMk measurable_const)

end HeatMassDef

section PseudoMetricKernel

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] {μ : Measure Y}

/-- Under `(D)` and finite positive-radius ball volumes, `μ` is `SigmaFinite` (even if `Y` is
empty). -/
theorem sigmaFinite_of_ball_lt_top {d C_d : ℝ} (hD : IsPolyDoublingMeasure μ d C_d)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤) :
    SigmaFinite μ := by
  by_cases hne : Nonempty Y
  · obtain ⟨x⟩ := hne
    exact hD.sigmaFinite_of_ball_ne_top x zero_lt_one (hBall x 1 zero_lt_one).2.ne
  · have : IsEmpty Y := not_nonempty_iff.mp hne
    infer_instance

end PseudoMetricKernel

end MeasureTheory

section

open MeasureTheory

namespace PaperLib.MeasureTheory

section GaussianKernelBounds

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] {μ : Measure Y}

/-- Under `(LG)`, the kernel is nonnegative everywhere for `t > 0`. -/
theorem HasLowerGaussianBound.kernel_nonneg {P : ℝ → Y → Y → ℝ} {C₁ c₁ : ℝ}
    (hLG : HasLowerGaussianBound μ P C₁ c₁) {t : ℝ} (ht : 0 < t) (x y : Y) :
    0 ≤ P t x y := by
  have h1 := hLG.2.2 t ht x y
  have hpos : 0 ≤ C₁ * (μ (ball y (Real.sqrt t))).toReal⁻¹ *
      Real.exp (-(dist x y) ^ 2 / (c₁ * t)) := by
    have := hLG.1.le
    have : 0 ≤ (μ (ball y (Real.sqrt t))).toReal⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
    positivity
  linarith

/-- Under `(LG)` and positive finite ball volumes, the kernel is strictly positive for `t > 0`. -/
theorem HasLowerGaussianBound.kernel_pos {P : ℝ → Y → Y → ℝ} {C₁ c₁ : ℝ}
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    {t : ℝ} (ht : 0 < t) (x y : Y) : 0 < P t x y := by
  have h1 := hLG.2.2 t ht x y
  have hrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hb := hBall y (Real.sqrt t) hrt
  have hv : 0 < (μ (ball y (Real.sqrt t))).toReal := ENNReal.toReal_pos hb.1.ne' hb.2.ne
  have hpos : 0 < C₁ * (μ (ball y (Real.sqrt t))).toReal⁻¹ *
      Real.exp (-(dist x y) ^ 2 / (c₁ * t)) := by
    have := hLG.1
    positivity
  linarith

/-- For fixed `y` and `t > 0`, `w ↦ |P t w y|` is bounded by `C₂ * (μ (ball y √t)).toReal⁻¹`. -/
theorem HasUpperGaussianBound.abs_kernel_le_bound {P : ℝ → Y → Y → ℝ} {C₂ c₂ : ℝ}
    (hUG : HasUpperGaussianBound μ P C₂ c₂) {t : ℝ} (ht : 0 < t) (w y : Y) :
    |P t w y| ≤ C₂ * (μ (ball y (Real.sqrt t))).toReal⁻¹ := by
  have h1 := hUG.2.2 t ht w y
  have hexp : Real.exp (-(dist w y) ^ 2 / (c₂ * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by have := hUG.2.1; positivity))
  have hnn : 0 ≤ C₂ * (μ (ball y (Real.sqrt t))).toReal⁻¹ := by
    have := hUG.1.le
    have : 0 ≤ (μ (ball y (Real.sqrt t))).toReal⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
    positivity
  exact h1.trans (by nlinarith)

end GaussianKernelBounds

section GaussianKernelIntegrability

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

/-- Under `(D)` and `(UG)`, every measurable real slice `y ↦ P t x y` (using symmetry) is
`L¹(μ)`-integrable. -/
theorem HasUpperGaussianBound.integrable_kernel_real {P : ℝ → Y → Y → ℝ} {d C_d C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    {t : ℝ} (ht : 0 < t) (x : Y) (hm : Measurable (fun y ↦ P t x y)) :
    Integrable (fun y ↦ P t x y) μ := by
  obtain ⟨C', _, hL1⟩ := hUG.lintegral_abs_le hD
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  calc ∫⁻ y, ‖P t x y‖ₑ ∂μ
    _ = ∫⁻ y, ENNReal.ofReal |P t y x| ∂μ := lintegral_congr fun y ↦ by
      rw [← ofReal_norm, Real.norm_eq_abs, hSymm t ht x y]
    _ ≤ ENNReal.ofReal C' := hL1 t ht x
    _ < ⊤ := ENNReal.ofReal_lt_top

end GaussianKernelIntegrability

end PaperLib.MeasureTheory

end

namespace MeasureTheory

section KernelMass

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

/-- Uniform upper bound on the `L¹` norm and total mass of a symmetric kernel satisfying `(D)`
and `(UG)`. -/
theorem exists_heatMass_le {P : ℝ → Y → Y → ℝ} {d C_d C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x) :
    ∃ a₂ > 0, ∀ t : ℝ, 0 < t → ∀ x : Y,
      ∫⁻ y, ENNReal.ofReal |P t x y| ∂μ ≤ ENNReal.ofReal a₂ ∧
      heatMass μ P t x ≤ a₂ := by
  obtain ⟨a₂, ha₂, hL1⟩ := hUG.lintegral_abs_le hD
  refine ⟨a₂, ha₂, fun t ht x ↦ ?_⟩
  have hlen : ∫⁻ y, ENNReal.ofReal |P t x y| ∂μ ≤ ENNReal.ofReal a₂ := by
    calc ∫⁻ y, ENNReal.ofReal |P t x y| ∂μ
      _ = ∫⁻ y, ENNReal.ofReal |P t y x| ∂μ := lintegral_congr fun y ↦ by rw [hSymm t ht x y]
      _ ≤ ENNReal.ofReal a₂ := hL1 t ht x
  refine ⟨hlen, ?_⟩
  rw [heatMass_def]
  by_cases hi : Integrable (fun y ↦ P t x y) μ
  · calc ∫ y, P t x y ∂μ
      _ ≤ |∫ y, P t x y ∂μ| := le_abs_self _
      _ ≤ ∫ y, |P t x y| ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y ↦ P t x y)
      _ = (∫⁻ y, ENNReal.ofReal |P t x y| ∂μ).toReal :=
        integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _)
          hi.abs.aestronglyMeasurable
      _ ≤ (ENNReal.ofReal a₂).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlen
      _ = a₂ := ENNReal.toReal_ofReal ha₂.le
  · rw [integral_undef hi]; exact ha₂.le

/-- Explicit uniform positive lower bound `C₁ exp(-1 / c₁) ≤ heatMass μ P t x` under `(LG)`,
symmetry, `(D)`, `(UG)`, measurability, and positive finite ball volumes. -/
theorem le_heatMass {P : ℝ → Y → Y → ℝ} {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    {t : ℝ} (ht : 0 < t) (x : Y) :
    C₁ * Real.exp (-1 / c₁) ≤ heatMass μ P t x := by
  have hint := hUG.integrable_kernel_real hD hSymm ht x
    (measurable_right_of_uncurry (hMeas t ht) x)
  have hrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hb := hBall x (Real.sqrt t) hrt
  have hv_pos : 0 < (μ (ball x (Real.sqrt t))).toReal := ENNReal.toReal_pos hb.1.ne' hb.2.ne
  set c_val : ℝ := C₁ * (μ (ball x (Real.sqrt t))).toReal⁻¹ * Real.exp (-1 / c₁)
  have hc_int : IntegrableOn (fun _ : Y ↦ c_val) (ball x (Real.sqrt t)) μ :=
    integrableOn_const hb.2.ne
  have hpt : ∀ y ∈ ball x (Real.sqrt t), c_val ≤ P t x y := fun y hy ↦ by
    have hdist : dist y x < Real.sqrt t := mem_ball.mp hy
    have hsq : (dist y x) ^ 2 ≤ t := by
      have := pow_le_pow_left₀ dist_nonneg hdist.le 2
      rwa [Real.sq_sqrt ht.le] at this
    have hexp : Real.exp (-1 / c₁) ≤ Real.exp (-(dist y x) ^ 2 / (c₁ * t)) := by
      refine Real.exp_le_exp.mpr ?_
      have hc1 := hLG.2.1
      rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) hc1]
      nlinarith
    have hlg := hLG.2.2 t ht y x
    rw [hSymm t ht y x] at hlg
    have hC1 := hLG.1.le
    calc c_val
      _ = C₁ * (μ (ball x (Real.sqrt t))).toReal⁻¹ * Real.exp (-1 / c₁) := rfl
      _ ≤ C₁ * (μ (ball x (Real.sqrt t))).toReal⁻¹ * Real.exp (-(dist y x) ^ 2 / (c₁ * t)) := by
        gcongr
      _ ≤ P t x y := hlg
  have h1 : C₁ * Real.exp (-1 / c₁) = ∫ _ in ball x (Real.sqrt t), c_val ∂μ := by
    rw [setIntegral_const, smul_eq_mul, Measure.real]
    dsimp [c_val]
    field_simp [hv_pos.ne']
  calc C₁ * Real.exp (-1 / c₁)
    _ = ∫ _ in ball x (Real.sqrt t), c_val ∂μ := h1
    _ ≤ ∫ y in ball x (Real.sqrt t), P t x y ∂μ :=
      setIntegral_mono_on hc_int hint.integrableOn measurableSet_ball hpt
    _ ≤ ∫ y, P t x y ∂μ :=
      setIntegral_le_integral hint (.of_forall fun y ↦ hLG.kernel_nonneg ht x y)

omit [OpensMeasurableSpace Y] in
/-- Measurability of `x ↦ ∫ y, P t x y * v y ∂μ` for measurable `v`. -/
theorem measurable_integral_kernel_mul {P : ℝ → Y → Y → ℝ} {d C_d : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    {t : ℝ} (ht : 0 < t) {v : Y → ℝ} (hv : Measurable v) :
    Measurable (fun x ↦ ∫ y, P t x y * v y ∂μ) := by
  have : SigmaFinite μ := sigmaFinite_of_ball_lt_top hD hBall
  have hprod : Measurable (fun p : Y × Y ↦ P t p.1 p.2 * v p.2) :=
    (hMeas t ht).mul (hv.comp measurable_snd)
  exact hprod.stronglyMeasurable.integral_prod_right.measurable

omit [OpensMeasurableSpace Y] in
/-- Measurability of `heatMass μ P t` for `t > 0`. -/
theorem measurable_heatMass {P : ℝ → Y → Y → ℝ} {d C_d : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    {t : ℝ} (ht : 0 < t) :
    Measurable (heatMass μ P t) := by
  have hm := measurable_integral_kernel_mul hD hMeas hBall ht (measurable_const (a := (1 : ℝ)))
  have heq : heatMass μ P t = fun x ↦ ∫ y, P t x y * (1 : ℝ) ∂μ := by
    ext x; simp [heatMass_def]
  rw [heq]
  exact hm

/-- Core Fubini–Chapman–Kolmogorov propagation identity using ONLY the a.e. `HasChapmanKolmogorov`:
for any bounded measurable `v : Y → ℝ`, `s, t > 0`, and EVERY `x : Y`,
`∫ w, P s x w * (∫ y, P t w y * v y ∂μ) ∂μ = ∫ y, P (s + t) x y * v y ∂μ`. -/
theorem integral_kernel_mul_integral_kernel_mul {P : ℝ → Y → Y → ℝ} {d C_d C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    {v : Y → ℝ} (hmv : Measurable v) (hbv : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : Y, |v y| ≤ M)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : Y) :
    ∫ w, P s x w * (∫ y, P t w y * v y ∂μ) ∂μ = ∫ y, P (s + t) x y * v y ∂μ := by
  have : SigmaFinite μ := sigmaFinite_of_ball_lt_top hD hBall
  obtain ⟨M, _, hvM⟩ := hbv
  obtain ⟨a₂, _, ha₂_le⟩ := exists_heatMass_le hD hUG hSymm
  have hprod_meas : Measurable (fun p : Y × Y ↦ P s x p.1 * P t p.1 p.2 * v p.2) :=
    (((measurable_right_of_uncurry (hMeas s hs) x).comp measurable_fst).mul
      (hMeas t ht)).mul (hmv.comp measurable_snd)
  have hprod_int : Integrable (fun p : Y × Y ↦ P s x p.1 * P t p.1 p.2 * v p.2) (μ.prod μ) := by
    refine ⟨hprod_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hprod_meas.eNorm.aemeasurable]
    have hne_top : ENNReal.ofReal a₂ * ENNReal.ofReal M ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    calc ∫⁻ w, ∫⁻ y, ‖P s x w * P t w y * v y‖ₑ ∂μ ∂μ
      _ ≤ ∫⁻ w, ∫⁻ y, ENNReal.ofReal |P s x w| * ENNReal.ofReal |P t w y| *
            ENNReal.ofReal M ∂μ ∂μ := lintegral_mono fun w ↦ lintegral_mono fun y ↦ by
          rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_mul,
            ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
            ENNReal.ofReal_mul (abs_nonneg _)]
          gcongr
          exact hvM y
      _ ≤ ∫⁻ w, ENNReal.ofReal |P s x w| * (ENNReal.ofReal a₂ * ENNReal.ofReal M) ∂μ :=
        lintegral_mono fun w ↦ by
          have h1 : ∀ y, ENNReal.ofReal |P s x w| * ENNReal.ofReal |P t w y| * ENNReal.ofReal M =
              (ENNReal.ofReal |P s x w| * ENNReal.ofReal M) * ENNReal.ofReal |P t w y| :=
            fun y ↦ by ring
          simp_rw [h1]
          rw [lintegral_const_mul' _ _
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
          calc (ENNReal.ofReal |P s x w| * ENNReal.ofReal M) * ∫⁻ y, ENNReal.ofReal |P t w y| ∂μ
            _ ≤ (ENNReal.ofReal |P s x w| * ENNReal.ofReal M) * ENNReal.ofReal a₂ := by
              gcongr; exact (ha₂_le t ht w).1
            _ = ENNReal.ofReal |P s x w| * (ENNReal.ofReal a₂ * ENNReal.ofReal M) := by ring
      _ = (ENNReal.ofReal a₂ * ENNReal.ofReal M) * ∫⁻ w, ENNReal.ofReal |P s x w| ∂μ := by
        simp_rw [mul_comm (ENNReal.ofReal |P s x _|)]
        exact lintegral_const_mul' _ _ hne_top
      _ ≤ (ENNReal.ofReal a₂ * ENNReal.ofReal M) * ENNReal.ofReal a₂ := by
        gcongr; exact (ha₂_le s hs x).1
      _ < ⊤ := ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  have hswap := integral_integral_swap (f := fun w y ↦ P s x w * P t w y * v y) hprod_int
  have hpull_l : (fun w ↦ P s x w * ∫ y, P t w y * v y ∂μ) =
      fun w ↦ ∫ y, P s x w * P t w y * v y ∂μ := by
    ext w; rw [← integral_const_mul]; congr 1; ext y; ring
  have hpull_r : (fun y ↦ ∫ w, P s x w * P t w y * v y ∂μ) =
      fun y ↦ (∫ w, P s x w * P t w y ∂μ) * v y := by
    ext y; exact integral_mul_const (v y) _
  rw [hpull_l, hswap, hpull_r]
  refine integral_congr_ae ?_
  filter_upwards [hCK.ae_eq ht hs x] with y hy
  have hsym : (∫ w, P s x w * P t w y ∂μ) = P (s + t) x y := by
    have h1 : (fun w ↦ P s x w * P t w y) = fun w ↦ P t y w * P s w x := by
      ext w; rw [hSymm s hs x w, hSymm t ht w y, mul_comm]
    rw [h1, ← hy, add_comm t s, hSymm (s + t) (add_pos hs ht) y x]
  rw [hsym]

/-- Semigroup propagation of `heatMass` holds pointwise everywhere under a.e.
`HasChapmanKolmogorov`. -/
theorem heatMass_add {P : ℝ → Y → Y → ℝ} {d C_d C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : Y) :
    heatMass μ P (s + t) x = ∫ w, P s x w * heatMass μ P t w ∂μ := by
  have h := integral_kernel_mul_integral_kernel_mul hD hUG hSymm hMeas hCK hBall
    (v := fun _ ↦ (1 : ℝ)) measurable_const ⟨1, zero_le_one, fun _ ↦ by norm_num⟩ hs ht x
  simpa only [mul_one, heatMass_def] using h.symm

end KernelMass

/-! ### 3. Canonical Regularized Kernel -/

section RegKernelBasic

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

/-- Canonical regularized heat kernel `regKernel μ P t x y = ∫ w, P (t / 2) x w * P (t / 2) w y ∂μ`.
It agrees with `P t x y` for `μ`-a.e. `x` under `HasChapmanKolmogorov` and everywhere under
`HasPointwiseChapmanKolmogorov`, and satisfies pointwise semigroup propagation and Gaussian bounds
everywhere. -/
def regKernel (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (t : ℝ) (x y : Y) : ℝ :=
  ∫ w, P (t / 2) x w * P (t / 2) w y ∂μ

/-- Definitional unfolding of `MeasureTheory.regKernel`. -/
theorem regKernel_def (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (t : ℝ) (x y : Y) :
    regKernel μ P t x y = ∫ w, P (t / 2) x w * P (t / 2) w y ∂μ :=
  rfl

/-- The regularized kernel with respect to the zero measure vanishes identically. -/
@[simp]
theorem regKernel_zero_measure (P : ℝ → Y → Y → ℝ) (t : ℝ) (x y : Y) :
    regKernel (0 : Measure Y) P t x y = 0 := by
  simp [regKernel_def]

/-- Symmetry of `regKernel`. -/
theorem regKernel_symm {P : ℝ → Y → Y → ℝ}
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    {t : ℝ} (ht : 0 < t) (x y : Y) :
    regKernel μ P t x y = regKernel μ P t y x := by
  have ht2 : 0 < t / 2 := half_pos ht
  rw [regKernel_def, regKernel_def]
  congr 1; ext w; rw [hSymm (t / 2) ht2 x w, hSymm (t / 2) ht2 w y, mul_comm]

/-- Under a.e. `HasChapmanKolmogorov`, `P t · y` equals `regKernel μ P t · y` `μ`-a.e. -/
theorem regKernel_ae_eq {P : ℝ → Y → Y → ℝ} (hCK : HasChapmanKolmogorov μ P)
    {t : ℝ} (ht : 0 < t) (y : Y) :
    (fun x ↦ P t x y) =ᵐ[μ] fun x ↦ regKernel μ P t x y := by
  have h := hCK.ae_eq (half_pos ht) (half_pos ht) y
  simpa only [add_halves, regKernel_def] using h

/-- Under pointwise `HasPointwiseChapmanKolmogorov`, `regKernel μ P t x y = P t x y` everywhere. -/
theorem regKernel_eq_of_pointwise {P : ℝ → Y → Y → ℝ}
    (hPCK : HasPointwiseChapmanKolmogorov μ P) {t : ℝ} (ht : 0 < t) (x y : Y) :
    regKernel μ P t x y = P t x y := by
  have h := hPCK (t / 2) (half_pos ht) (t / 2) (half_pos ht) x y
  rw [add_halves] at h
  exact h.symm

end RegKernelBasic

section RegKernelProps

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] {μ : Measure Y}

/-- Nonnegativity of `regKernel` under `(LG)`. -/
theorem regKernel_nonneg {P : ℝ → Y → Y → ℝ} {C₁ c₁ : ℝ}
    (hLG : HasLowerGaussianBound μ P C₁ c₁) {t : ℝ} (ht : 0 < t) (x y : Y) :
    0 ≤ regKernel μ P t x y := by
  rw [regKernel_def]
  exact integral_nonneg fun w ↦
    mul_nonneg (hLG.kernel_nonneg (half_pos ht) x w) (hLG.kernel_nonneg (half_pos ht) w y)

/-- Measurability of `y ↦ regKernel μ P t x y` for fixed `t > 0` and `x : Y`. -/
theorem measurable_regKernel_right {P : ℝ → Y → Y → ℝ} {d C_d : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    {t : ℝ} (ht : 0 < t) (x : Y) :
    Measurable (fun y ↦ regKernel μ P t x y) := by
  have ht2 : 0 < t / 2 := half_pos ht
  have heq : (fun y ↦ regKernel μ P t x y) = fun y ↦ ∫ w, P (t / 2) y w * P (t / 2) x w ∂μ := by
    ext y; rw [regKernel_def]; congr 1; ext w; rw [hSymm (t / 2) ht2 y w, mul_comm]
  rw [heq]
  exact measurable_integral_kernel_mul hD hMeas hBall ht2
    (measurable_right_of_uncurry (hMeas (t / 2) ht2) x)

end RegKernelProps

section RegKernelBounds

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

private lemma integral_kernel_split_eq_aux {P : ℝ → Y → Y → ℝ} {d C_d C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hb₂ : 0 < b₂)
    (hsum : a₁ + b₁ = a₂ + b₂) (hlt : a₁ < a₂) (x y : Y) :
    ∫ w, P a₁ x w * P b₁ w y ∂μ = ∫ w, P a₂ x w * P b₂ w y ∂μ := by
  set δ : ℝ := a₂ - a₁
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hb₁_eq : b₁ = δ + b₂ := by linarith
  have ha₂_eq : a₂ = a₁ + δ := by linarith
  have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : Y, |P b₂ u y| ≤ M :=
    ⟨C₂ * (μ (ball y (Real.sqrt b₂))).toReal⁻¹,
      mul_nonneg hUG.1.le (inv_nonneg.mpr ENNReal.toReal_nonneg),
      fun u ↦ hUG.abs_kernel_le_bound hb₂ u y⟩
  have hfub := integral_kernel_mul_integral_kernel_mul hD hUG hSymm hMeas hCK hBall
    (measurable_left_of_uncurry (hMeas b₂ hb₂) y) hM ha₁ hδ x
  have hlhs : ∫ w, P a₁ x w * P b₁ w y ∂μ =
      ∫ w, P a₁ x w * ∫ u, P δ w u * P b₂ u y ∂μ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hCK.ae_eq hδ hb₂ y] with w hw
    rw [hb₁_eq, hw]
  rw [hlhs, hfub, ← ha₂_eq]

/-- Split invariance: `∫ w, P a x w * P b w y ∂μ = regKernel μ P (a + b) x y` for ALL `a, b > 0`
and EVERY `x, y : Y`, using only a.e. `HasChapmanKolmogorov`. -/
theorem regKernel_eq_integral_split {P : ℝ → Y → Y → ℝ} {d C_d C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : Y) :
    regKernel μ P (a + b) x y = ∫ w, P a x w * P b w y ∂μ := by
  have hab : 0 < (a + b) / 2 := half_pos (add_pos ha hb)
  rcases lt_trichotomy a ((a + b) / 2) with hlt | heq | hgt
  · exact (integral_kernel_split_eq_aux hD hUG hSymm hMeas hCK hBall
      ha hab (by ring) hlt x y).symm
  · have hab_eq : b = a := by linarith
    rw [hab_eq, regKernel_def, show (a + a) / 2 = a by ring]
  · exact integral_kernel_split_eq_aux hD hUG hSymm hMeas hCK hBall
      hab hb (by ring) hgt x y

/-- Pointwise semigroup propagation of `regKernel`: for ALL `s, r > 0` and ALL `x, y : Y`,
`regKernel μ P (s + r) x y = ∫ u, P s y u * regKernel μ P r x u ∂μ`. -/
theorem regKernel_add {P : ℝ → Y → Y → ℝ} {d C_d C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (x y : Y) :
    regKernel μ P (s + r) x y = ∫ u, P s y u * regKernel μ P r x u ∂μ := by
  have hr2 : 0 < r / 2 := half_pos hr
  have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ w : Y, |P (r / 2) w x| ≤ M :=
    ⟨C₂ * (μ (ball x (Real.sqrt (r / 2)))).toReal⁻¹,
      mul_nonneg hUG.1.le (inv_nonneg.mpr ENNReal.toReal_nonneg),
      fun w ↦ hUG.abs_kernel_le_bound hr2 w x⟩
  have hfub := integral_kernel_mul_integral_kernel_mul hD hUG hSymm hMeas hCK hBall
    (measurable_left_of_uncurry (hMeas (r / 2) hr2) x) hM hs hr2 y
  have hinner : ∀ u : Y, ∫ w, P (r / 2) u w * P (r / 2) w x ∂μ = regKernel μ P r x u := fun u ↦ by
    rw [← regKernel_def, regKernel_symm hSymm hr x u]
  simp_rw [hinner] at hfub
  rw [hfub]
  have hsplit := regKernel_eq_integral_split hD hUG hSymm hMeas hCK hBall
    (add_pos hs hr2) hr2 y x
  rw [show s + r / 2 + r / 2 = s + r by ring] at hsplit
  rw [← hsplit, regKernel_symm hSymm (add_pos hs hr) x y]

omit [OpensMeasurableSpace Y] in
private lemma regKernel_pointwise_dom {P : ℝ → Y → Y → ℝ} {C₂ c₂ : ℝ}
    (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    {t : ℝ} (ht : 0 < t) (x y w : Y) :
    let s := t / 2
    let r := Real.sqrt s
    let E := Real.exp (-(dist x y) ^ 2 / (4 * c₂ * t))
    |P s x w * P s w y| ≤
      (C₂ * (μ (ball x r)).toReal⁻¹ * E) * |P s w y| +
      (C₂ * (μ (ball x r)).toReal⁻¹ * E * (C₂ * (μ (ball y r)).toReal⁻¹)) *
        Real.exp (-(dist y w) ^ 2 / (2 * c₂ * r ^ 2)) := by
  dsimp only
  set s : ℝ := t / 2
  have hs : 0 < s := half_pos ht
  set r : ℝ := Real.sqrt s
  have hc2 : 0 < c₂ := hUG.2.1
  have hC2 : 0 < C₂ := hUG.1
  set E : ℝ := Real.exp (-(dist x y) ^ 2 / (4 * c₂ * t))
  have hE_pos : 0 < E := Real.exp_pos _
  have hinv_x : 0 ≤ (μ (ball x r)).toReal⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
  have hinv_y : 0 ≤ (μ (ball y r)).toReal⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
  rw [abs_mul]
  by_cases hdw : dist x y / 2 ≤ dist x w
  · have hexp : Real.exp (-(dist x w) ^ 2 / (c₂ * s)) ≤ E := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : (dist x y) ^ 2 / 4 ≤ (dist x w) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hdw 2
        rw [div_pow] at this; norm_num at this; exact this
      have hct : 0 < c₂ * t := mul_pos hc2 ht
      have hdiv : (dist x y) ^ 2 / (4 * c₂ * t) ≤ (dist x w) ^ 2 / (c₂ * s) := by
        dsimp [s]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      rw [neg_div, neg_div, neg_le_neg_iff]; exact hdiv
    have h1 : |P s x w| ≤ C₂ * (μ (ball x r)).toReal⁻¹ * E := by
      have hu := hUG.2.2 s hs w x
      rw [hSymm s hs w x, dist_comm w x] at hu
      exact hu.trans (by gcongr)
    have hnonneg : 0 ≤ (C₂ * (μ (ball x r)).toReal⁻¹ * E *
        (C₂ * (μ (ball y r)).toReal⁻¹)) * Real.exp (-(dist y w) ^ 2 / (2 * c₂ * r ^ 2)) := by
      positivity
    nlinarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg (P s w y))]
  · have hdw' : dist x y / 2 ≤ dist w y := by
      have hlt := lt_of_not_ge hdw
      linarith [dist_triangle x w y]
    have h1 : |P s x w| ≤ C₂ * (μ (ball x r)).toReal⁻¹ := by
      rw [hSymm s hs x w]; exact hUG.abs_kernel_le_bound hs w x
    have hexp1 : Real.exp (-(dist w y) ^ 2 / (2 * c₂ * s)) ≤ E := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : (dist x y) ^ 2 / 4 ≤ (dist w y) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hdw' 2
        rw [div_pow] at this; norm_num at this; exact this
      have hct : 0 < c₂ * t := mul_pos hc2 ht
      have hdiv : (dist x y) ^ 2 / (4 * c₂ * t) ≤ (dist w y) ^ 2 / (2 * c₂ * s) := by
        dsimp [s]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      rw [neg_div, neg_div, neg_le_neg_iff]; exact hdiv
    have hsplit : Real.exp (-(dist w y) ^ 2 / (c₂ * s)) =
        Real.exp (-(dist w y) ^ 2 / (2 * c₂ * s)) *
          Real.exp (-(dist y w) ^ 2 / (2 * c₂ * r ^ 2)) := by
      rw [← Real.exp_add, dist_comm w y, Real.sq_sqrt hs.le]
      congr 1; field_simp [hc2.ne', hs.ne']; ring
    have h2 : |P s w y| ≤ C₂ * (μ (ball y r)).toReal⁻¹ *
        (E * Real.exp (-(dist y w) ^ 2 / (2 * c₂ * r ^ 2))) := by
      calc |P s w y|
        _ ≤ C₂ * (μ (ball y r)).toReal⁻¹ * Real.exp (-(dist w y) ^ 2 / (c₂ * s)) :=
          hUG.2.2 s hs w y
        _ = C₂ * (μ (ball y r)).toReal⁻¹ * (Real.exp (-(dist w y) ^ 2 / (2 * c₂ * s)) *
              Real.exp (-(dist y w) ^ 2 / (2 * c₂ * r ^ 2))) := by rw [hsplit]
        _ ≤ C₂ * (μ (ball y r)).toReal⁻¹ *
              (E * Real.exp (-(dist y w) ^ 2 / (2 * c₂ * r ^ 2))) := by gcongr
    have hmul := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have hnonneg : 0 ≤ (C₂ * (μ (ball x r)).toReal⁻¹ * E) * |P s w y| := by positivity
    calc |P s x w| * |P s w y|
      _ ≤ (C₂ * (μ (ball x r)).toReal⁻¹) * (C₂ * (μ (ball y r)).toReal⁻¹ *
            (E * Real.exp (-(dist y w) ^ 2 / (2 * c₂ * r ^ 2)))) := hmul
      _ = (C₂ * (μ (ball x r)).toReal⁻¹ * E * (C₂ * (μ (ball y r)).toReal⁻¹)) *
            Real.exp (-(dist y w) ^ 2 / (2 * c₂ * r ^ 2)) := by ring
      _ ≤ _ := by linarith

/-- Pointwise upper Gaussian bound for `regKernel μ P t x y` relative to `B(x, √t)` with Gaussian
constant `4 * c₂`. -/
theorem regKernel_le_gaussian {P : ℝ → Y → Y → ℝ} {d C_d C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤) :
    ∃ C_r > 0, ∀ t : ℝ, 0 < t → ∀ x y : Y,
      |regKernel μ P t x y| ≤
        C_r * (μ (ball x (Real.sqrt t))).toReal⁻¹ * Real.exp (-(dist x y) ^ 2 / (4 * c₂ * t)) := by
  obtain ⟨a₂, ha₂, ha₂_le⟩ := exists_heatMass_le hD hUG hSymm
  obtain ⟨C', hC', htail⟩ := lintegral_poly_mul_exp_le hD (α := 0) (c := 2 * c₂) le_rfl
    (by have := hUG.2.1; positivity)
  set K : ℝ := C_d * (Real.sqrt 2) ^ d
  have hK : 0 < K := by
    have := hD.const_pos
    have : 0 < (Real.sqrt 2) ^ d := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr two_pos) d
    positivity
  refine ⟨K * (C₂ * a₂ + C₂ * C₂ * C'), by have := hUG.1; positivity, fun t ht x y ↦ ?_⟩
  set s : ℝ := t / 2
  have hs : 0 < s := half_pos ht
  set r : ℝ := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  have hrt : Real.sqrt t = Real.sqrt 2 * r := by
    rw [show t = 2 * s by dsimp [s]; ring, Real.sqrt_mul two_pos.le]
  have hC2 : 0 < C₂ := hUG.1
  have hbx : 0 < (μ (ball x r)).toReal :=
    ENNReal.toReal_pos (hBall x r hr).1.ne' (hBall x r hr).2.ne
  have hby : 0 < (μ (ball y r)).toReal :=
    ENNReal.toReal_pos (hBall y r hr).1.ne' (hBall y r hr).2.ne
  have hbxt : 0 < (μ (ball x (Real.sqrt t))).toReal :=
    ENNReal.toReal_pos (hBall x (Real.sqrt t) (Real.sqrt_pos.mpr ht)).1.ne'
      (hBall x (Real.sqrt t) (Real.sqrt_pos.mpr ht)).2.ne
  have hvol_cmp : (μ (ball x r)).toReal⁻¹ ≤ K * (μ (ball x (Real.sqrt t))).toReal⁻¹ := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hD2 := hD.measure_ball_mul_le x hr h1
    rw [← hrt] at hD2
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hBall x r hr).2.ne) hD2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by dsimp [K] at hK; exact hK.le)] at htr
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hbx hbxt, one_mul]
    linarith [show K * (μ (ball x r)).toReal ≥ (μ (ball x (Real.sqrt t))).toReal from by
      simpa [K] using htr]
  set E : ℝ := Real.exp (-(dist x y) ^ 2 / (4 * c₂ * t))
  have hE_pos : 0 < E := Real.exp_pos _
  have hint_prod : Integrable (fun w ↦ P s x w * P s w y) μ := by
    have h1 := hUG.integrable_kernel_real hD hSymm hs y
      (measurable_right_of_uncurry (hMeas s hs) y)
    have h2 : Integrable (fun w ↦ P s w y) μ := by
      simpa only [fun w ↦ hSymm s hs y w] using h1
    exact h2.bdd_mul (measurable_right_of_uncurry (hMeas s hs) x).aestronglyMeasurable
      (.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, hSymm s hs x w]; exact hUG.abs_kernel_le_bound hs w x)
  set A : ℝ := C₂ * (μ (ball x r)).toReal⁻¹ * E
  have hA : 0 ≤ A := by positivity
  set B : ℝ := A * (C₂ * (μ (ball y r)).toReal⁻¹)
  have hB : 0 ≤ B := by positivity
  have hlin : ∫⁻ w, ENNReal.ofReal |P s x w * P s w y| ∂μ ≤
      ENNReal.ofReal (A * (a₂ + C₂ * C')) := by
    calc ∫⁻ w, ENNReal.ofReal |P s x w * P s w y| ∂μ
      _ ≤ ∫⁻ w, (ENNReal.ofReal A * ENNReal.ofReal |P s w y| +
            ENNReal.ofReal B *
              ENNReal.ofReal (Real.exp (-(dist y w) ^ 2 / (2 * c₂ * r ^ 2)))) ∂μ :=
        lintegral_mono fun w ↦ by
          have hd := regKernel_pointwise_dom hUG hSymm ht x y w
          have h1 : ENNReal.ofReal |P s x w * P s w y| ≤
              ENNReal.ofReal (A * |P s w y| +
                B * Real.exp (-(dist y w) ^ 2 / (2 * c₂ * r ^ 2))) :=
            ENNReal.ofReal_le_ofReal hd
          calc ENNReal.ofReal |P s x w * P s w y|
            _ ≤ ENNReal.ofReal (A * |P s w y| +
                  B * Real.exp (-(dist y w) ^ 2 / (2 * c₂ * r ^ 2))) := h1
            _ = ENNReal.ofReal (A * |P s w y|) +
                  ENNReal.ofReal (B * Real.exp (-(dist y w) ^ 2 / (2 * c₂ * r ^ 2))) :=
              ENNReal.ofReal_add (by positivity) (by positivity)
            _ = ENNReal.ofReal A * ENNReal.ofReal |P s w y| +
                  ENNReal.ofReal B *
                    ENNReal.ofReal (Real.exp (-(dist y w) ^ 2 / (2 * c₂ * r ^ 2))) := by
              rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_mul hB]
      _ = ENNReal.ofReal A * ∫⁻ w, ENNReal.ofReal |P s w y| ∂μ +
            ENNReal.ofReal B *
              ∫⁻ w, ENNReal.ofReal (Real.exp (-(dist y w) ^ 2 / (2 * c₂ * r ^ 2))) ∂μ := by
        have hm1 : Measurable (fun w ↦ ENNReal.ofReal A * ENNReal.ofReal |P s w y|) :=
          measurable_const.mul (ENNReal.measurable_ofReal.comp
            (continuous_abs.measurable.comp (measurable_left_of_uncurry (hMeas s hs) y)))
        rw [lintegral_add_left' hm1.aemeasurable,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal A * ENNReal.ofReal a₂ +
            ENNReal.ofReal B * (ENNReal.ofReal C' * μ (ball y r)) := by
        gcongr
        · calc ∫⁻ w, ENNReal.ofReal |P s w y| ∂μ
            _ = ∫⁻ w, ENNReal.ofReal |P s y w| ∂μ := lintegral_congr fun w ↦ by rw [hSymm s hs w y]
            _ ≤ ENNReal.ofReal a₂ := (ha₂_le s hs y).1
        · simpa only [Real.rpow_zero, one_mul] using htail y hr
      _ = ENNReal.ofReal (A * (a₂ + C₂ * C')) := by
        rw [← ENNReal.ofReal_mul hA, ← mul_assoc, ← ENNReal.ofReal_mul hB,
          ← ENNReal.ofReal_toReal (hBall y r hr).2.ne, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; dsimp [B]; field_simp [hby.ne']
  calc |regKernel μ P t x y|
    _ ≤ ∫ w, |P s x w * P s w y| ∂μ := by
      rw [regKernel_def]
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun w ↦ P s x w * P s w y)
    _ = (∫⁻ w, ENNReal.ofReal |P s x w * P s w y| ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _)
        hint_prod.abs.aestronglyMeasurable
    _ ≤ (ENNReal.ofReal (A * (a₂ + C₂ * C'))).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
    _ = (C₂ * a₂ + C₂ * C₂ * C') * (μ (ball x r)).toReal⁻¹ * E := by
      rw [ENNReal.toReal_ofReal (by positivity)]; dsimp [A]; ring
    _ ≤ (C₂ * a₂ + C₂ * C₂ * C') * (K * (μ (ball x (Real.sqrt t))).toReal⁻¹) * E := by
      gcongr
    _ = K * (C₂ * a₂ + C₂ * C₂ * C') * (μ (ball x (Real.sqrt t))).toReal⁻¹ * E := by ring

end RegKernelBounds

end MeasureTheory
