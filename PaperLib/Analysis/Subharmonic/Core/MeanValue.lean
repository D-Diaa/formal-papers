module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Data.EReal.ENNReal
import PaperLib.Data.EReal.Lattice
import PaperLib.Topology.Semicontinuity.BaireApproximation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Ball
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Subharmonic Functions: Extended-Real Averages and Spherical/Ball Mean-Value Characterization

Foundational theory of extended-real averages, spherical and ball means, and upper-semicontinuous
$[-\infty, \infty)$-valued subharmonic functions on finite-dimensional real inner product spaces,
proved entirely under standard Lean axioms.

## Main declarations

- `Subharmonic.erealAverage`, `Subharmonic.ballMeasure`, `Subharmonic.sphereMean`,
  `Subharmonic.ballMean`, `Subharmonic.radialUnitMeasure`: extended-real averages, spherical and
  ball means, deficit-integral formulas, Bochner bridges, monotone convergence, reverse Fatou,
  and Tonelli exchange.
- `Subharmonic.IsSubharmonicOn`, `Subharmonic.isSubharmonicOn_iff`,
  `Subharmonic.IsSubharmonicOn.mono`, `Subharmonic.IsSubharmonicOn.le_ballMean`,
  `Subharmonic.isSubharmonicOn_iff_ballMean`, `Subharmonic.isSubharmonicOn_coe_iff_tauCeti`:
  subharmonicity via spherical and ball sub-mean-value inequalities, Baire continuous-majorant
  representation, and equivalence with `TauCeti.SubharmonicOn` for continuous functions.
- Non-vacuity witnesses: `Subharmonic.isSubharmonicOn_norm_sq`,
  `Subharmonic.zero_lt_sphereMean_norm_sq`, `Subharmonic.not_isSubharmonicOn_neg_norm_sq`.

## Source correspondence

- `\label{subhmv:sec-averages}`: `erealAverage`, `ballMeasure`, `sphereMean`, `ballMean`,
  `radialUnitMeasure`, `erealAverage_eq_sub_lintegral_deficit`, `erealAverage_coe_of_integrable`,
  `erealAverage_iInf_of_antitone`, `limsup_erealAverage_le`, `erealAverage_prod_swap`,
  `lintegral_ballMeasure_eq`, `ballMean_eq_erealAverage_sphereMean`.
- `\label{subhmv:sec-subharmonic}`: `IsSubharmonicOn`, `isSubharmonicOn_iff`,
  `IsSubharmonicOn.mono`, `IsSubharmonicOn.le_ballMean`, `isSubharmonicOn_iff_ballMean`,
  `isSubharmonicOn_coe_iff_tauCeti`, `sphereMean_eq_iInf_continuous_majorant`.
- `\label{subhmv:sec-witnesses}`: `isSubharmonicOn_norm_sq`, `zero_lt_sphereMean_norm_sq`,
  `not_isSubharmonicOn_neg_norm_sq`.
-/

public section

noncomputable section

open scoped InnerProductSpace ENNReal Topology Matrix
open MeasureTheory Metric Set Filter InnerProductSpace

namespace Subharmonic

/-! ### 1. Extended-Real Averages, Spherical Means, and Ball Means -/

section ERealAverage

variable {α : Type*} [MeasurableSpace α]

/-- Extended-real average of `f : α → EReal` with respect to a measure `ν`, defined as the
difference of the positive-part and negative-part Lebesgue integrals. -/
def erealAverage (ν : Measure α) (f : α → EReal) : EReal :=
  ((∫⁻ y, (f y).toENNReal ∂ν : ℝ≥0∞) : EReal) -
    ((∫⁻ y, (-f y).toENNReal ∂ν : ℝ≥0∞) : EReal)

theorem erealAverage_def (ν : Measure α) (f : α → EReal) :
    erealAverage ν f = ((∫⁻ y, (f y).toENNReal ∂ν : ℝ≥0∞) : EReal) -
      ((∫⁻ y, (-f y).toENNReal ∂ν : ℝ≥0∞) : EReal) := by rw [erealAverage]

private theorem toENNReal_coe_real (r : ℝ) : (r : EReal).toENNReal = ENNReal.ofReal r := by
  apply le_antisymm
  · rw [EReal.toENNReal_le_iff, EReal.coe_ennreal_ofReal]
    exact EReal.coe_le_coe_iff.mpr (le_max_left r 0)
  · by_cases hr : 0 ≤ r
    · rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hr,
        EReal.coe_toENNReal (by exact_mod_cast hr)]
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hr)]; exact bot_le

private theorem coe_ennreal_eq_coe_toReal {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    (x : EReal) = (x.toReal : EReal) :=
  (EReal.coe_toReal (EReal.coe_ennreal_eq_top_iff.not.mpr hx)
    (EReal.coe_ennreal_ne_bot x)).symm.trans (congrArg _ EReal.toReal_coe_ennreal)

private theorem toENNReal_add_deficit_eq {M : ℝ} {x : EReal} (hx : x ≤ (M : EReal)) :
    ENNReal.ofReal (max (-M) 0) + x.toENNReal + ((M : EReal) - x).toENNReal =
      ENNReal.ofReal (max M 0) + (-x).toENNReal := by
  induction x with
  | bot => simp
  | top => exact absurd hx (not_le_of_gt (EReal.coe_lt_top M))
  | coe t =>
    have ht : t ≤ M := EReal.coe_le_coe_iff.mp hx
    have hof : ∀ r : ℝ, ENNReal.ofReal r = ENNReal.ofReal (max r 0) := fun r ↦ by
      rcases le_total 0 r with h0 | h0
      · rw [max_eq_left h0]
      · rw [max_eq_right h0, ENNReal.ofReal_of_nonpos h0, ENNReal.ofReal_zero]
    rw [← EReal.coe_sub, ← EReal.coe_neg, toENNReal_coe_real, toENNReal_coe_real,
      toENNReal_coe_real, hof t, hof (-t),
      ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
      ← ENNReal.ofReal_add (add_nonneg (le_max_right _ _) (le_max_right _ _)) (sub_nonneg.mpr ht),
      ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
    congr 1; rcases le_total 0 M with hM | hM <;> rcases le_total 0 t with h0 | h0
    · rw [max_eq_right (by linarith), max_eq_left h0, max_eq_left hM,
        max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_right h0, max_eq_left hM,
        max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_left h0, max_eq_right hM,
        max_eq_right (by linarith)]; linarith
    · rw [max_eq_left (by linarith), max_eq_right h0, max_eq_right hM,
        max_eq_left (by linarith)]; ring

private theorem measurable_toENNReal : Measurable EReal.toENNReal :=
  measurable_of_Iic fun a ↦ by
    have : EReal.toENNReal ⁻¹' Iic a = Iic (a : EReal) := by ext x; simp [EReal.toENNReal_le_iff]
    rw [this]; exact measurableSet_Iic

private theorem measurable_ereal_coe_sub (M : ℝ) :
    Measurable (fun x : EReal ↦ (M : EReal) - x) :=
  measurable_of_Iic fun a ↦ by
    have : (fun x : EReal ↦ (M : EReal) - x) ⁻¹' Iic a = Ici ((M : EReal) - a) := by
      ext x; simp [EReal.coe_sub_le_comm]
    rw [this]; exact measurableSet_Ici

/-- Deficit-integral representation of `erealAverage`: if `f ≤ M` almost everywhere with respect
to a probability measure `ν`, then `erealAverage ν f = M - ∫⁻ (M - f)⁺ dν`. -/
theorem erealAverage_eq_sub_lintegral_deficit {ν : Measure α} [IsProbabilityMeasure ν]
    {f : α → EReal} (hf : AEMeasurable f ν) {M : ℝ} (hM : ∀ᵐ y ∂ν, f y ≤ (M : EReal)) :
    erealAverage ν f =
      (M : EReal) - ((∫⁻ y, ((M : EReal) - f y).toENNReal ∂ν : ℝ≥0∞) : EReal) := by
  rw [erealAverage_def]
  have hpm : AEMeasurable (fun y ↦ (f y).toENNReal) ν := measurable_toENNReal.comp_aemeasurable hf
  have hnm : AEMeasurable (fun y ↦ (-f y).toENNReal) ν :=
    measurable_toENNReal.comp_aemeasurable (measurable_neg.comp_aemeasurable hf)
  have hdm : AEMeasurable (fun y ↦ ((M : EReal) - f y).toENNReal) ν :=
    measurable_toENNReal.comp_aemeasurable ((measurable_ereal_coe_sub M).comp_aemeasurable hf)
  have hid : ENNReal.ofReal (max (-M) 0) + (∫⁻ y, (f y).toENNReal ∂ν) +
        (∫⁻ y, ((M : EReal) - f y).toENNReal ∂ν) =
      ENNReal.ofReal (max M 0) + ∫⁻ y, (-f y).toENNReal ∂ν := by
    have hc : ∀ r : ℝ, ∫⁻ _ : α, ENNReal.ofReal r ∂ν = ENNReal.ofReal r := fun r ↦ by simp
    rw [← hc (max (-M) 0), ← hc (max M 0),
      ← lintegral_add_right' (fun _ ↦ ENNReal.ofReal (max (-M) 0)) hpm,
      ← lintegral_add_right' (fun y ↦ ENNReal.ofReal (max (-M) 0) + (f y).toENNReal) hdm,
      ← lintegral_add_right' (fun _ ↦ ENNReal.ofReal (max M 0)) hnm]
    exact lintegral_congr_ae (hM.mono fun y hy ↦ toENNReal_add_deficit_eq hy)
  set P := ∫⁻ y, (f y).toENNReal ∂ν
  set N := ∫⁻ y, (-f y).toENNReal ∂ν
  set D := ∫⁻ y, ((M : EReal) - f y).toENNReal ∂ν
  have hP_lt : P < ⊤ := (lintegral_mono_ae (hM.mono fun y hy ↦
    (EReal.toENNReal_le_toENNReal hy).trans_eq (toENNReal_coe_real M))).trans_lt
      (by simp [ENNReal.ofReal_lt_top])
  by_cases hD : D = ⊤
  · have hN : N = ⊤ := (ENNReal.add_eq_top.mp (by rw [← hid, hD, add_top])).resolve_left
      ENNReal.ofReal_ne_top
    rw [hD, hN, coe_ennreal_eq_coe_toReal hP_lt.ne, EReal.coe_ennreal_top]; simp
  · have hN_ne : N ≠ ⊤ := fun hN ↦ by simp [hN, hP_lt.ne, hD, ENNReal.add_eq_top] at hid
    have hreal : max (-M) 0 + P.toReal + D.toReal = max M 0 + N.toReal := by
      have h1 := congrArg ENNReal.toReal hid
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hP_lt.ne⟩) hD,
        ENNReal.toReal_add ENNReal.ofReal_ne_top hP_lt.ne,
        ENNReal.toReal_add ENNReal.ofReal_ne_top hN_ne,
        ENNReal.toReal_ofReal (le_max_right _ _), ENNReal.toReal_ofReal (le_max_right _ _)] at h1
      exact h1
    rw [coe_ennreal_eq_coe_toReal hP_lt.ne, coe_ennreal_eq_coe_toReal hN_ne,
      coe_ennreal_eq_coe_toReal hD, ← EReal.coe_sub, ← EReal.coe_sub]
    congr 1; rcases le_total 0 M with h0 | h0
    · rw [max_eq_right (by linarith), max_eq_left h0] at hreal; linarith
    · rw [max_eq_left (by linarith), max_eq_right h0] at hreal; linarith

@[simp]
theorem erealAverage_const {ν : Measure α} [IsProbabilityMeasure ν] (c : EReal) :
    erealAverage ν (fun _ ↦ c) = c := by
  rw [erealAverage_def]
  induction c with
  | bot => simp
  | top => simp
  | coe r =>
    simp only [lintegral_const, measure_univ, mul_one, ← EReal.coe_neg, toENNReal_coe_real,
      EReal.coe_ennreal_ofReal]
    rcases le_total 0 r with hr | hr
    · rw [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr)]; simp
    · rw [max_eq_right hr, max_eq_left (neg_nonneg.mpr hr)]; simp [← EReal.coe_neg]

theorem erealAverage_congr_ae {ν : Measure α} {f g : α → EReal} (h : f =ᵐ[ν] g) :
    erealAverage ν f = erealAverage ν g := by
  rw [erealAverage_def, erealAverage_def]
  congr 1 <;> congr 1 <;> exact lintegral_congr_ae (h.mono fun y hy ↦ by dsimp only; rw [hy])

/-- Monotonicity of `erealAverage` when the upper function is almost everywhere bounded above by
a real constant. -/
theorem erealAverage_mono_ae {ν : Measure α} [IsProbabilityMeasure ν]
    {f g : α → EReal} (hf : AEMeasurable f ν) (hg : AEMeasurable g ν)
    {M : ℝ} (hM : ∀ᵐ y ∂ν, g y ≤ (M : EReal)) (hfg : ∀ᵐ y ∂ν, f y ≤ g y) :
    erealAverage ν f ≤ erealAverage ν g := by
  rw [erealAverage_eq_sub_lintegral_deficit hf (hfg.mp (hM.mono fun y hgy hfy ↦ hfy.trans hgy)),
    erealAverage_eq_sub_lintegral_deficit hg hM, EReal.coe_sub_le_coe_sub_iff,
    EReal.coe_ennreal_le_coe_ennreal_iff]
  exact lintegral_mono_ae (hfg.mono fun y hy ↦
    EReal.toENNReal_le_toENNReal ((EReal.coe_sub_le_coe_sub_iff M).mpr hy))

theorem erealAverage_le_coe {ν : Measure α} [IsProbabilityMeasure ν]
    {f : α → EReal} (hf : AEMeasurable f ν) {M : ℝ} (hM : ∀ᵐ y ∂ν, f y ≤ (M : EReal)) :
    erealAverage ν f ≤ (M : EReal) := by
  simpa using erealAverage_mono_ae hf aemeasurable_const (Eventually.of_forall fun _ ↦ le_rfl) hM

theorem coe_le_erealAverage {ν : Measure α} [IsProbabilityMeasure ν]
    {f : α → EReal} (hf : AEMeasurable f ν) {m M : ℝ}
    (hM : ∀ᵐ y ∂ν, f y ≤ (M : EReal)) (hm : ∀ᵐ y ∂ν, (m : EReal) ≤ f y) :
    (m : EReal) ≤ erealAverage ν f := by
  simpa using erealAverage_mono_ae aemeasurable_const hf hM hm

theorem erealAverage_coe_of_integrable {ν : Measure α}
    {f : α → ℝ} (hf : Integrable f ν) :
    erealAverage ν (fun y ↦ (f y : EReal)) = ((∫ y, f y ∂ν : ℝ) : EReal) := by
  rw [erealAverage_def, MeasureTheory.integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  have hp : (∫⁻ y, ((f y : EReal)).toENNReal ∂ν) = ∫⁻ y, ENNReal.ofReal (f y) ∂ν :=
    lintegral_congr fun y ↦ toENNReal_coe_real (f y)
  have hn : (∫⁻ y, (-(f y : EReal)).toENNReal ∂ν) = ∫⁻ y, ENNReal.ofReal (-f y) ∂ν :=
    lintegral_congr fun y ↦ by rw [← EReal.coe_neg, toENNReal_coe_real]
  have hfin : ∀ g : α → ℝ, Integrable g ν → (∫⁻ y, ENNReal.ofReal (g y) ∂ν) ≠ ⊤ := fun g hg ↦
    ne_top_of_le_ne_top hg.2.ne (lintegral_mono fun y ↦
      (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_eq (Real.eNorm_eq_ofReal_abs _).symm)
  rw [hp, hn, coe_ennreal_eq_coe_toReal (hfin f hf),
    coe_ennreal_eq_coe_toReal (hfin (fun y ↦ -f y) hf.neg), ← EReal.coe_sub]

/-- Additivity of `erealAverage` for almost everywhere bounded-above measurable functions. -/
theorem erealAverage_add {ν : Measure α} [IsProbabilityMeasure ν]
    {f g : α → EReal} (hf : AEMeasurable f ν) (hg : AEMeasurable g ν)
    {M₁ M₂ : ℝ} (hM₁ : ∀ᵐ y ∂ν, f y ≤ (M₁ : EReal)) (hM₂ : ∀ᵐ y ∂ν, g y ≤ (M₂ : EReal)) :
    erealAverage ν (fun y ↦ f y + g y) = erealAverage ν f + erealAverage ν g := by
  have hfg_le : ∀ᵐ y ∂ν, f y + g y ≤ ((M₁ + M₂ : ℝ) : EReal) := by
    filter_upwards [hM₁, hM₂] with y hy₁ hy₂; rw [EReal.coe_add]; exact add_le_add hy₁ hy₂
  have hfg_m : AEMeasurable (fun y ↦ f y + g y) ν := hf.add hg
  rw [erealAverage_eq_sub_lintegral_deficit hfg_m hfg_le,
    erealAverage_eq_sub_lintegral_deficit hf hM₁, erealAverage_eq_sub_lintegral_deficit hg hM₂]
  have hdef_add : (∫⁻ y, (((M₁ + M₂ : ℝ) : EReal) - (f y + g y)).toENNReal ∂ν) =
      (∫⁻ y, ((M₁ : EReal) - f y).toENNReal ∂ν) + (∫⁻ y, ((M₂ : EReal) - g y).toENNReal ∂ν) := by
    have h2 : AEMeasurable (fun y ↦ ((M₂ : EReal) - g y).toENNReal) ν :=
      measurable_toENNReal.comp_aemeasurable ((measurable_ereal_coe_sub M₂).comp_aemeasurable hg)
    rw [← lintegral_add_right' (fun y ↦ ((M₁ : EReal) - f y).toENNReal) h2]
    refine lintegral_congr_ae ?_
    filter_upwards [hM₁, hM₂] with y hy₁ hy₂
    cases hfy : f y <;> cases hgy : g y <;> simp only [hfy, hgy] at hy₁ hy₂ ⊢
    · simp
    · simp
    · exact absurd hy₂ (not_le_of_gt (EReal.coe_lt_top M₂))
    · simp
    · rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub,
        toENNReal_coe_real, toENNReal_coe_real, toENNReal_coe_real,
        ← ENNReal.ofReal_add (sub_nonneg.mpr (EReal.coe_le_coe_iff.mp hy₁))
          (sub_nonneg.mpr (EReal.coe_le_coe_iff.mp hy₂))]
      congr 1; ring
    · exact absurd hy₂ (not_le_of_gt (EReal.coe_lt_top M₂))
    · exact absurd hy₁ (not_le_of_gt (EReal.coe_lt_top M₁))
    · exact absurd hy₁ (not_le_of_gt (EReal.coe_lt_top M₁))
    · exact absurd hy₁ (not_le_of_gt (EReal.coe_lt_top M₁))
  rw [hdef_add]
  set D₁ := ∫⁻ y, ((M₁ : EReal) - f y).toENNReal ∂ν
  set D₂ := ∫⁻ y, ((M₂ : EReal) - g y).toENNReal ∂ν
  by_cases h1 : D₁ = ⊤
  · simp [h1]
  · by_cases h2 : D₂ = ⊤
    · simp [h2]
    · rw [coe_ennreal_eq_coe_toReal (ENNReal.add_ne_top.mpr ⟨h1, h2⟩),
        coe_ennreal_eq_coe_toReal h1, coe_ennreal_eq_coe_toReal h2, ENNReal.toReal_add h1 h2,
        ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]
      congr 1; ring

/-- Nonnegative real scalar multiplication commutes with `erealAverage`. -/
theorem erealAverage_const_mul {ν : Measure α} [IsProbabilityMeasure ν]
    {c : ℝ} (hc : 0 ≤ c) {f : α → EReal} (hf : AEMeasurable f ν)
    {M : ℝ} (hM : ∀ᵐ y ∂ν, f y ≤ (M : EReal)) :
    erealAverage ν (fun y ↦ (c : EReal) * f y) = (c : EReal) * erealAverage ν f := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp
  · have hcf_le : ∀ᵐ y ∂ν, (c : EReal) * f y ≤ ((c * M : ℝ) : EReal) :=
      hM.mono fun y hy ↦ by
        rw [EReal.coe_mul]; exact mul_le_mul_of_nonneg_left hy (by exact_mod_cast hc)
    have hcf_m : AEMeasurable (fun y ↦ (c : EReal) * f y) ν := aemeasurable_const.mul hf
    rw [erealAverage_eq_sub_lintegral_deficit hcf_m hcf_le,
      erealAverage_eq_sub_lintegral_deficit hf hM]
    have hdef : (∫⁻ y, (((c * M : ℝ) : EReal) - (c : EReal) * f y).toENNReal ∂ν) =
        ENNReal.ofReal c * ∫⁻ y, ((M : EReal) - f y).toENNReal ∂ν := by
      rw [← lintegral_const_mul' (ENNReal.ofReal c) _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae (hM.mono fun y hy ↦ ?_)
      dsimp only
      cases hfy : f y with
      | bot =>
        rw [EReal.coe_mul_bot_of_pos hcpos, EReal.coe_sub_bot, EReal.coe_sub_bot,
          EReal.toENNReal_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcpos).ne']
      | top => rw [hfy] at hy; exact absurd hy (not_le_of_gt (EReal.coe_lt_top M))
      | coe t =>
        rw [← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_sub, toENNReal_coe_real,
          toENNReal_coe_real, ← ENNReal.ofReal_mul hc]
        congr 1; ring
    rw [hdef]
    set D := ∫⁻ y, ((M : EReal) - f y).toENNReal ∂ν
    by_cases hD : D = ⊤
    · rw [hD, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcpos).ne', EReal.coe_ennreal_top]
      simp [EReal.coe_mul_bot_of_pos hcpos]
    · rw [coe_ennreal_eq_coe_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD),
        coe_ennreal_eq_coe_toReal hD, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc,
        ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul]
      congr 1; ring

/-- Monotone decreasing convergence for `erealAverage`. -/
theorem erealAverage_iInf_of_antitone {ν : Measure α} [IsProbabilityMeasure ν]
    {f : ℕ → α → EReal} (hf : ∀ n, AEMeasurable (f n) ν) (hanti : Antitone f)
    {M : ℝ} (hM : ∀ᵐ y ∂ν, f 0 y ≤ (M : EReal)) :
    erealAverage ν (fun y ↦ ⨅ n, f n y) = ⨅ n, erealAverage ν (f n) := by
  have hMn : ∀ n, ∀ᵐ y ∂ν, f n y ≤ (M : EReal) := fun n ↦
    hM.mono fun y hy ↦ (hanti (Nat.zero_le n) y).trans hy
  rw [erealAverage_eq_sub_lintegral_deficit (AEMeasurable.iInf hf)
    (hM.mono fun y hy ↦ (iInf_le (fun n ↦ f n y) 0).trans hy)]
  have hrhs : (⨅ n, erealAverage ν (f n)) =
      (M : EReal) - ((⨆ n, ∫⁻ y, ((M : EReal) - f n y).toENNReal ∂ν : ℝ≥0∞) : EReal) := by
    rw [EReal.coe_ennreal_iSup, EReal.coe_sub_iSup]
    exact iInf_congr fun n ↦ erealAverage_eq_sub_lintegral_deficit (hf n) (hMn n)
  rw [hrhs]; congr 2
  simp_rw [EReal.coe_sub_iInf, EReal.toENNReal_iSup]
  exact lintegral_iSup' (fun n ↦ measurable_toENNReal.comp_aemeasurable
    ((measurable_ereal_coe_sub M).comp_aemeasurable (hf n)))
    (Eventually.of_forall fun y m n hmn ↦
      EReal.toENNReal_le_toENNReal ((EReal.coe_sub_le_coe_sub_iff M).mpr (hanti hmn y)))

/-- Reverse Fatou inequality for `erealAverage` of uniformly bounded-above sequences. -/
theorem limsup_erealAverage_le {ν : Measure α} [IsProbabilityMeasure ν]
    {f : ℕ → α → EReal} (hf : ∀ n, AEMeasurable (f n) ν)
    {M : ℝ} (hM : ∀ n, ∀ᵐ y ∂ν, f n y ≤ (M : EReal)) :
    limsup (fun n ↦ erealAverage ν (f n)) atTop ≤
      erealAverage ν (fun y ↦ limsup (fun n ↦ f n y) atTop) := by
  let g : ℕ → α → EReal := fun N y ↦ ⨆ k : ℕ, f (N + k) y
  have hg_m : ∀ N, AEMeasurable (g N) ν := fun N ↦ AEMeasurable.iSup fun k ↦ hf (N + k)
  have hg_a : Antitone g := fun N₁ N₂ hN y ↦ iSup_le fun k ↦ by
    rw [show N₂ + k = N₁ + (N₂ - N₁ + k) by omega]; exact le_iSup (fun j ↦ f (N₁ + j) y) _
  have hM_all : ∀ᵐ y ∂ν, ∀ n, f n y ≤ (M : EReal) := ae_all_iff.mpr hM
  have hls : ∀ u : ℕ → EReal, limsup u atTop = ⨅ N : ℕ, ⨆ k : ℕ, u (N + k) := fun u ↦ by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact iInf_congr fun N ↦ le_antisymm
      (iSup₂_le fun n hn ↦ by rw [← Nat.add_sub_of_le hn]; exact le_iSup (fun k ↦ u (N + k)) _)
      (iSup_le fun k ↦ le_iSup₂_of_le (N + k) (Nat.le_add_right N k) le_rfl)
  rw [hls, show (fun y ↦ limsup (fun n ↦ f n y) atTop) = fun y ↦ ⨅ N, g N y from
      funext fun y ↦ hls (fun n ↦ f n y),
    erealAverage_iInf_of_antitone hg_m hg_a (hM_all.mono fun y hy ↦ iSup_le fun k ↦ hy (0 + k))]
  exact iInf_mono fun N ↦ iSup_le fun k ↦ erealAverage_mono_ae (hf (N + k)) (hg_m N)
    (hM_all.mono fun y hy ↦ iSup_le fun j ↦ hy (N + j))
    (Eventually.of_forall fun y ↦ le_iSup (fun j ↦ f (N + j) y) k)

/-- Equality case for `erealAverage`: if `f ≤ M` almost everywhere and `M ≤ erealAverage ν f`,
then `f = M` almost everywhere. -/
theorem ae_eq_coe_of_coe_le_erealAverage {ν : Measure α} [IsProbabilityMeasure ν]
    {f : α → EReal} (hf : AEMeasurable f ν) {M : ℝ}
    (hM : ∀ᵐ y ∂ν, f y ≤ (M : EReal)) (hle : (M : EReal) ≤ erealAverage ν f) :
    ∀ᵐ y ∂ν, f y = (M : EReal) := by
  rw [erealAverage_eq_sub_lintegral_deficit hf hM] at hle
  set D := ∫⁻ y, ((M : EReal) - f y).toENNReal ∂ν
  have hD0 : D = 0 := by
    by_contra hne
    by_cases htop : D = ⊤
    · simp [htop] at hle
    · rw [coe_ennreal_eq_coe_toReal htop, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
      linarith [ENNReal.toReal_pos hne htop]
  have hzero : ∀ᵐ y ∂ν, ((M : EReal) - f y).toENNReal = 0 :=
    (lintegral_eq_zero_iff' (measurable_toENNReal.comp_aemeasurable
      ((measurable_ereal_coe_sub M).comp_aemeasurable hf))).mp hD0
  filter_upwards [hM, hzero] with y hyM hy0
  refine le_antisymm hyM ?_
  have hle0 : (M : EReal) - f y ≤ 0 := by simpa using EReal.toENNReal_le_iff.mp (le_of_eq hy0)
  cases hfy : f y with
  | bot => rw [hfy] at hle0; simp at hle0
  | top => rw [hfy] at hyM; exact absurd hyM (not_le_of_gt (EReal.coe_lt_top M))
  | coe t =>
    rw [hfy, ← EReal.coe_sub] at hle0
    exact EReal.coe_le_coe_iff.mpr (by linarith [show M - t ≤ 0 by exact_mod_cast hle0])

/-- Tonelli exchange for `erealAverage` of a bounded-above jointly measurable function with
respect to two probability measures. -/
theorem erealAverage_prod_swap {β : Type*} [MeasurableSpace β]
    {ν₁ : Measure α} {ν₂ : Measure β} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {f : α → β → EReal} (hf : Measurable (Function.uncurry f))
    {M : ℝ} (hM : ∀ x y, f x y ≤ (M : EReal)) :
    erealAverage ν₁ (fun x ↦ erealAverage ν₂ (fun y ↦ f x y)) =
      erealAverage ν₂ (fun y ↦ erealAverage ν₁ (fun x ↦ f x y)) := by
  have hdef_m : Measurable (fun p : α × β ↦ ((M : EReal) - f p.1 p.2).toENNReal) :=
    measurable_toENNReal.comp ((measurable_ereal_coe_sub M).comp hf)
  have hfx : ∀ x, Measurable (fun y ↦ f x y) := fun x ↦
    hf.comp (measurable_const.prodMk measurable_id)
  have hfy : ∀ y, Measurable (fun x ↦ f x y) := fun y ↦
    hf.comp (measurable_id.prodMk measurable_const)
  have h1 : ∀ x, erealAverage ν₂ (fun y ↦ f x y) =
      (M : EReal) - ((∫⁻ y, ((M : EReal) - f x y).toENNReal ∂ν₂ : ℝ≥0∞) : EReal) := fun x ↦
    erealAverage_eq_sub_lintegral_deficit (hfx x).aemeasurable (Eventually.of_forall (hM x))
  have h2 : ∀ y, erealAverage ν₁ (fun x ↦ f x y) =
      (M : EReal) - ((∫⁻ x, ((M : EReal) - f x y).toENNReal ∂ν₁ : ℝ≥0∞) : EReal) := fun y ↦
    erealAverage_eq_sub_lintegral_deficit (hfy y).aemeasurable (Eventually.of_forall fun x ↦ hM x y)
  have hm1 : Measurable (fun x ↦ erealAverage ν₂ (fun y ↦ f x y)) := by
    simp_rw [h1]; exact (measurable_ereal_coe_sub M).comp
      (continuous_coe_ennreal_ereal.measurable.comp hdef_m.lintegral_prod_right')
  have hm2 : Measurable (fun y ↦ erealAverage ν₁ (fun x ↦ f x y)) := by
    simp_rw [h2]; exact (measurable_ereal_coe_sub M).comp
      (continuous_coe_ennreal_ereal.measurable.comp hdef_m.lintegral_prod_left')
  rw [erealAverage_eq_sub_lintegral_deficit hm1.aemeasurable
      (Eventually.of_forall fun x ↦ erealAverage_le_coe (hfx x).aemeasurable
        (Eventually.of_forall (hM x))),
    erealAverage_eq_sub_lintegral_deficit hm2.aemeasurable
      (Eventually.of_forall fun y ↦ erealAverage_le_coe (hfy y).aemeasurable
        (Eventually.of_forall fun x ↦ hM x y))]
  congr 2; simp_rw [h1, h2, EReal.coe_sub_coe_sub_cancel, EReal.toENNReal_coe]
  exact lintegral_lintegral_swap hdef_m.aemeasurable

end ERealAverage

section Means

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Normalized Lebesgue probability measure on the open ball `ball x r`. -/
def ballMeasure (x : E) (r : ℝ) : Measure E :=
  (volume (ball x r))⁻¹ • volume.restrict (ball x r)

theorem ballMeasure_def (x : E) (r : ℝ) :
    ballMeasure x r = (volume (ball x r))⁻¹ • volume.restrict (ball x r) := by rw [ballMeasure]

theorem isProbabilityMeasure_ballMeasure (x : E) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (ballMeasure x r) := by
  rw [ballMeasure_def]; constructor
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel (Metric.measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne

theorem ae_ballMeasure_of_forall {x : E} {r : ℝ} {p : E → Prop}
    (hp : ∀ y ∈ ball x r, p y) : ∀ᵐ y ∂ballMeasure x r, p y := by
  rw [ballMeasure_def, ae_iff, smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_ball]
  have hemp : {y | ¬p y} ∩ ball x r = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun y ⟨h1, h2⟩ ↦ h1 (hp y h2)
  rw [hemp, measure_empty, mul_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mem_sphere_add_smul {x : E} {r : ℝ} (hr : 0 ≤ r) (θ : sphere (0 : E) 1) :
    x + r • (θ : E) ∈ sphere x r := by
  rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr,
    mem_sphere_zero_iff_norm.mp θ.2, mul_one]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mem_ball_add_smul {x : E} {r t : ℝ} (ht : 0 ≤ t) (htr : t < r)
    (θ : sphere (0 : E) 1) : x + t • (θ : E) ∈ ball x r := by
  simpa [mem_ball, dist_eq_norm, norm_smul, Real.norm_of_nonneg ht,
    mem_sphere_zero_iff_norm.mp θ.2] using htr

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mem_closedBall_add_smul {x : E} {r t : ℝ} (ht : 0 ≤ t) (htr : t ≤ r)
    (θ : sphere (0 : E) 1) : x + t • (θ : E) ∈ closedBall x r := by
  simpa [mem_closedBall, dist_eq_norm, norm_smul, Real.norm_of_nonneg ht,
    mem_sphere_zero_iff_norm.mp θ.2] using htr

/-- Uniform spherical average of `u : E → EReal` over the sphere `sphere x r`. -/
def sphereMean (u : E → EReal) (x : E) (r : ℝ) : EReal :=
  erealAverage (TauCeti.Probability.uniformSphereMeasure E)
    (fun θ : sphere (0 : E) 1 ↦ u (x + r • (θ : E)))

theorem sphereMean_def (u : E → EReal) (x : E) (r : ℝ) :
    sphereMean u x r = erealAverage (TauCeti.Probability.uniformSphereMeasure E)
      (fun θ : sphere (0 : E) 1 ↦ u (x + r • (θ : E))) := by rw [sphereMean]

/-- Normalized volume average of `u : E → EReal` over the open ball `ball x r`. -/
def ballMean (u : E → EReal) (x : E) (r : ℝ) : EReal :=
  erealAverage (ballMeasure x r) u

theorem ballMean_def (u : E → EReal) (x : E) (r : ℝ) :
    ballMean u x r = erealAverage (ballMeasure x r) u := by rw [ballMean]

/-- Bridge between `sphereMean` and the Bochner spherical average with respect to
`volume.toSphere`. -/
theorem sphereMean_coe_of_integrable {f : E → ℝ} {x : E} {r : ℝ}
    (hf : Integrable (fun θ : sphere (0 : E) 1 ↦ f (x + r • (θ : E)))
      (TauCeti.Probability.uniformSphereMeasure E)) :
    sphereMean (fun y ↦ (f y : EReal)) x r =
      ((⨍ θ : sphere (0 : E) 1, f (x + r • (θ : E)) ∂(volume : Measure E).toSphere : ℝ) :
        EReal) := by
  rw [sphereMean_def, erealAverage_coe_of_integrable hf]
  congr 1; rw [MeasureTheory.average, TauCeti.Probability.uniformSphereMeasure_def]

/-- Bridge between `ballMean` and the Bochner ball average `⨍ y in ball x r, f y`. -/
theorem ballMean_coe_of_integrable {f : E → ℝ} {x : E} {r : ℝ} (hr : 0 < r)
    (hf : IntegrableOn f (ball x r) volume) :
    ballMean (fun y ↦ (f y : EReal)) x r =
      ((⨍ y in ball x r, f y ∂(volume : Measure E) : ℝ) : EReal) := by
  have _ : IsProbabilityMeasure (ballMeasure x r) := isProbabilityMeasure_ballMeasure x hr
  have hf' : Integrable f (ballMeasure x r) := by
    rw [ballMeasure_def]
    exact hf.smul_measure (ENNReal.inv_ne_top.mpr (Metric.measure_ball_pos volume x hr).ne')
  rw [ballMean_def, erealAverage_coe_of_integrable hf', MeasureTheory.setAverage_eq]
  congr 1; rw [ballMeasure_def, integral_smul_measure, ENNReal.toReal_inv, Measure.real_def]

/-- Normalized radial probability measure `d · t^{d-1} dt` on `(0, 1)`. -/
def radialUnitMeasure (d : ℕ) : Measure ℝ :=
  (ENNReal.ofReal (1 / (d : ℝ)))⁻¹ •
    ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun t ↦ ENNReal.ofReal (t ^ (d - 1)))

theorem radialUnitMeasure_def (d : ℕ) :
    radialUnitMeasure d = (ENNReal.ofReal (1 / (d : ℝ)))⁻¹ •
      ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun t ↦ ENNReal.ofReal (t ^ (d - 1))) := by
  rw [radialUnitMeasure]

private theorem integral_Ioo_pow_eq (d : ℕ) (hd : 0 < d) {r : ℝ} (hr : 0 < r) :
    ∫ s in Ioo (0 : ℝ) r, s ^ (d - 1) = r ^ d / (d : ℝ) := by
  have hcast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast Nat.sub_add_cancel hd
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
    integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.sub_add_cancel hd, hcast]

theorem isProbabilityMeasure_radialUnitMeasure {d : ℕ} (hd : 0 < d) :
    IsProbabilityMeasure (radialUnitMeasure d) := by
  rw [radialUnitMeasure_def]; constructor
  rw [smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hInt : IntegrableOn (fun s : ℝ ↦ s ^ (d - 1)) (Ioo 0 1) volume :=
    (continuous_pow (d - 1)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hInt
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ pow_nonneg hs.1.le _),
    integral_Ioo_pow_eq d hd zero_lt_one, one_pow]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (one_div_pos.mpr (Nat.cast_pos.mpr hd))).ne' ENNReal.ofReal_ne_top

theorem ae_mem_Ioo_radialUnitMeasure {d : ℕ} :
    ∀ᵐ t ∂radialUnitMeasure d, t ∈ Ioo (0 : ℝ) 1 := by
  rw [radialUnitMeasure_def, ae_iff, smul_apply, smul_eq_mul]
  change _ * ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity _) (Ioo (0 : ℝ) 1)ᶜ = 0
  rw [withDensity_apply _ measurableSet_Ioo.compl]
  simp [Measure.restrict_restrict measurableSet_Ioo.compl]

theorem toSphere_univ_ne_zero [Nontrivial E] : (volume : Measure E).toSphere univ ≠ 0 := by
  intro h0
  have h1 : TauCeti.Probability.uniformSphereMeasure E univ = 1 := measure_univ
  rw [TauCeti.Probability.uniformSphereMeasure_def, smul_apply, smul_eq_mul, h0, mul_zero] at h1
  exact zero_ne_one h1

/-- Polar-coordinates lintegral identity expressing `∫⁻ y, g y ∂ballMeasure x r` in terms of
`uniformSphereMeasure E` and `radialUnitMeasure (Module.finrank ℝ E)`. -/
theorem lintegral_ballMeasure_eq [Nontrivial E] (x : E) {r : ℝ} (hr : 0 < r)
    {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂ballMeasure x r =
      ∫⁻ t, (∫⁻ θ : sphere (0 : E) 1, g (x + (r * t) • (θ : E))
        ∂TauCeti.Probability.uniformSphereMeasure E)
        ∂radialUnitMeasure (Module.finrank ℝ E) := by
  set d := Module.finrank ℝ E
  have hd : 0 < d := Module.finrank_pos
  have hvol_eq : volume (ball x r) = volume (ball (0 : E) r) := by
    have hpre : (fun y ↦ y + x) ⁻¹' ball x r = ball (0 : E) r := by
      ext y; simp [mem_ball, dist_eq_norm]
    rw [← hpre, ← Measure.map_apply (measurable_add_const x) measurableSet_ball,
      map_add_right_eq_self]
  have hvol_p : volume (ball (0 : E) r) =
      ENNReal.ofReal (r ^ d / (d : ℝ)) * (volume : Measure E).toSphere univ := by
    have h1 := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ (μ := (volume : Measure E)) (R := r)
    rw [integral_Ioo_pow_eq d hd hr] at h1
    rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← Measure.real_def, ← h1,
      ENNReal.ofReal_mul (div_nonneg (pow_nonneg hr.le _) (Nat.cast_nonneg _)),
      Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hshift : ∫⁻ y in ball x r, g y = ∫⁻ y in ball (0 : E) r, g (x + y) := by
    have hpre : (fun y ↦ x + y) ⁻¹' ball x r = ball (0 : E) r := by
      ext y; simp [mem_ball, dist_eq_norm]
    calc ∫⁻ y in ball x r, g y
        = ∫⁻ y in ball x r, g y ∂((volume : Measure E).map (fun y ↦ x + y)) := by
            rw [map_add_left_eq_self]
      _ = ∫⁻ y in ball (0 : E) r, g (x + y) := by
            rw [setLIntegral_map measurableSet_ball hg (measurable_const_add x), hpre]
  have hmi : ∀ c : ℝ, Measurable (fun t : ℝ ↦ ∫⁻ θ : sphere (0 : E) 1,
      g (x + (c * t) • (θ : E)) ∂(volume : Measure E).toSphere) := fun c ↦
    (hg.comp (measurable_const.add ((measurable_const.mul measurable_fst).smul
      (measurable_subtype_coe.comp measurable_snd)))).lintegral_prod_right'
  have hpolar : ∫⁻ y in ball (0 : E) r, g (x + y) =
      ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (d - 1)) *
        ∫⁻ θ : sphere (0 : E) 1, g (x + s • (θ : E)) ∂(volume : Measure E).toSphere := by
    have hind_m : Measurable ((ball (0 : E) r).indicator (fun z ↦ g (x + z))) :=
      (hg.comp (measurable_const_add x)).indicator measurableSet_ball
    have hts := TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
      (μ := (volume : Measure E)) hind_m
    rw [← lintegral_indicator measurableSet_ball, hts]
    have hm2 : Measurable (fun p : sphere (0 : E) 1 × ℝ ↦ ENNReal.ofReal (p.2 ^ (d - 1)) *
        (ball (0 : E) r).indicator (fun z ↦ g (x + z)) (p.2 • (p.1 : E))) :=
      (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)).mul
        (hind_m.comp (measurable_snd.smul (measurable_subtype_coe.comp measurable_fst)))
    rw [lintegral_lintegral_swap hm2.aemeasurable]
    have hIoo : (∫⁻ s in Ioi (0 : ℝ), ∫⁻ θ : sphere (0 : E) 1, ENNReal.ofReal (s ^ (d - 1)) *
          (ball (0 : E) r).indicator (fun z ↦ g (x + z)) (s • (θ : E))
          ∂(volume : Measure E).toSphere) =
        ∫⁻ s in Ioo (0 : ℝ) r, ∫⁻ θ : sphere (0 : E) 1, ENNReal.ofReal (s ^ (d - 1)) *
          g (x + s • (θ : E)) ∂(volume : Measure E).toSphere := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : s ∈ Ioo (0 : ℝ) r
      · rw [indicator_of_mem hs, indicator_of_mem hs.1]
        exact lintegral_congr fun θ ↦ by
          have hmem : s • (θ : E) ∈ ball (0 : E) r := by
            simpa [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.1.le,
              mem_sphere_zero_iff_norm.mp θ.2] using hs.2
          rw [indicator_of_mem hmem]
      · rw [indicator_of_notMem hs]
        by_cases hs0 : 0 < s
        · rw [indicator_of_mem hs0]
          have hnot : ∀ θ : sphere (0 : E) 1, s • (θ : E) ∉ ball (0 : E) r := fun θ hm ↦ hs ⟨hs0,
            by simpa [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs0.le,
              mem_sphere_zero_iff_norm.mp θ.2] using hm⟩
          simp [indicator_of_notMem (hnot _)]
        · rw [indicator_of_notMem hs0]
    change (∫⁻ s in Ioi (0 : ℝ), ∫⁻ θ : sphere (0 : E) 1, ENNReal.ofReal (s ^ (d - 1)) *
      (ball (0 : E) r).indicator (fun z ↦ g (x + z)) (s • (θ : E))
      ∂(volume : Measure E).toSphere) = _
    rw [hIoo]
    exact setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦
      lintegral_const_mul _ (hg.comp (measurable_const.add
        (measurable_const.smul measurable_subtype_coe)))
  have hscale : (∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (d - 1)) *
        ∫⁻ θ : sphere (0 : E) 1, g (x + s • (θ : E)) ∂(volume : Measure E).toSphere) =
      ENNReal.ofReal (r ^ d) * ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (d - 1)) *
        ∫⁻ θ : sphere (0 : E) 1, g (x + (r * t) • (θ : E)) ∂(volume : Measure E).toSphere := by
    have hmap : (volume.restrict (Ioo (0 : ℝ) 1)).map (r * ·) =
        ENNReal.ofReal r⁻¹ • volume.restrict (Ioo (0 : ℝ) r) := by
      have h1 : (volume : Measure ℝ).map (r * ·) = ENNReal.ofReal r⁻¹ • volume := by
        simpa [abs_of_pos (inv_pos.mpr hr)] using Real.map_volume_mul_left hr.ne'
      ext s hs
      rw [Measure.map_apply (measurable_const_mul r) hs, smul_apply, smul_eq_mul,
        Measure.restrict_apply hs, Measure.restrict_apply ((measurable_const_mul r) hs)]
      have hpre : (r * ·) ⁻¹' (s ∩ Ioo 0 r) = (r * ·) ⁻¹' s ∩ Ioo 0 1 := by
        ext t; simp only [mem_preimage, mem_inter_iff, mem_Ioo]
        exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, by nlinarith, by nlinarith⟩,
          fun ⟨a, b, c⟩ ↦ ⟨a, by nlinarith, by nlinarith⟩⟩
      rw [← hpre, ← Measure.map_apply (measurable_const_mul r) (hs.inter measurableSet_Ioo),
        h1, smul_apply, smul_eq_mul]
    have hmF : Measurable (fun s : ℝ ↦ ENNReal.ofReal (s ^ (d - 1)) *
        ∫⁻ θ : sphere (0 : E) 1, g (x + s • (θ : E)) ∂(volume : Measure E).toSphere) :=
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul (by simpa using hmi 1)
    have hch := lintegral_map (μ := volume.restrict (Ioo (0 : ℝ) 1)) hmF (measurable_const_mul r)
    rw [hmap, lintegral_smul_measure, smul_eq_mul] at hch
    have hch' : ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (d - 1)) *
          ∫⁻ θ : sphere (0 : E) 1, g (x + s • (θ : E)) ∂(volume : Measure E).toSphere =
        ENNReal.ofReal r * ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((r * t) ^ (d - 1)) *
          ∫⁻ θ : sphere (0 : E) 1, g (x + (r * t) • (θ : E)) ∂(volume : Measure E).toSphere := by
      rw [← hch, ← mul_assoc, ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne',
        ENNReal.ofReal_one, one_mul]
    rw [hch', ← lintegral_const_mul' (ENNReal.ofReal r) _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' (ENNReal.ofReal (r ^ d)) _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg hr.le _), ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul hr.le, ← pow_succ', Nat.sub_add_cancel hd, mul_assoc]
  have hwd : ∫⁻ t, (∫⁻ θ : sphere (0 : E) 1, g (x + (r * t) • (θ : E))
        ∂TauCeti.Probability.uniformSphereMeasure E)
      ∂((volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun t ↦ ENNReal.ofReal (t ^ (d - 1))) =
      ((volume : Measure E).toSphere univ)⁻¹ *
        ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (d - 1)) *
          ∫⁻ θ : sphere (0 : E) 1, g (x + (r * t) • (θ : E)) ∂(volume : Measure E).toSphere := by
    simp_rw [TauCeti.Probability.uniformSphereMeasure_def, lintegral_smul_measure, smul_eq_mul]
    have hmd : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (d - 1))) :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
    have hmf : Measurable (fun t : ℝ ↦ ((volume : Measure E).toSphere univ)⁻¹ *
        ∫⁻ θ : sphere (0 : E) 1, g (x + (r * t) • (θ : E)) ∂(volume : Measure E).toSphere) :=
      measurable_const.mul (hmi r)
    rw [lintegral_withDensity_eq_lintegral_mul _ hmd hmf,
      ← lintegral_const_mul' ((volume : Measure E).toSphere univ)⁻¹ _
        (ENNReal.inv_ne_top.mpr toSphere_univ_ne_zero)]
    exact setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [Pi.mul_apply]; ring
  rw [ballMeasure_def, lintegral_smul_measure, smul_eq_mul, hvol_eq, hvol_p, hshift, hpolar,
    hscale, radialUnitMeasure_def, lintegral_smul_measure, smul_eq_mul, hwd]
  have hdiv : ENNReal.ofReal (r ^ d / (d : ℝ)) =
      ENNReal.ofReal (r ^ d) * ENNReal.ofReal (1 / (d : ℝ)) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.le _)]; congr 1; ring
  rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr
      (div_pos (pow_pos hr d) (Nat.cast_pos.mpr hd))).ne') (Or.inl ENNReal.ofReal_ne_top),
    hdiv, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (pow_pos hr d)).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
  have hcancel : (ENNReal.ofReal (r ^ d))⁻¹ * ENNReal.ofReal (r ^ d) = 1 :=
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (pow_pos hr d)).ne' ENNReal.ofReal_ne_top
  set I := ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (d - 1)) *
    ∫⁻ θ : sphere (0 : E) 1, g (x + (r * t) • (θ : E)) ∂(volume : Measure E).toSphere
  calc _ = (ENNReal.ofReal (1 / (d : ℝ)))⁻¹ * (((volume : Measure E).toSphere univ)⁻¹ * I) *
          ((ENNReal.ofReal (r ^ d))⁻¹ * ENNReal.ofReal (r ^ d)) := by ring
    _ = (ENNReal.ofReal (1 / (d : ℝ)))⁻¹ * (((volume : Measure E).toSphere univ)⁻¹ * I) := by
          rw [hcancel, mul_one]

/-- Tonelli representation expressing `ballMean u x r` as the `radialUnitMeasure`-average of
`t ↦ sphereMean u x (r * t)`. -/
theorem ballMean_eq_erealAverage_sphereMean [Nontrivial E] {u : E → EReal}
    (hu : Measurable u) (x : E) {r : ℝ} (hr : 0 < r)
    {M : ℝ} (hM : ∀ y ∈ ball x r, u y ≤ (M : EReal)) :
    ballMean u x r = erealAverage (radialUnitMeasure (Module.finrank ℝ E))
      (fun t ↦ sphereMean u x (r * t)) := by
  have hd : 0 < Module.finrank ℝ E := Module.finrank_pos
  have _ : IsProbabilityMeasure (ballMeasure x r) := isProbabilityMeasure_ballMeasure x hr
  have _ : IsProbabilityMeasure (radialUnitMeasure (Module.finrank ℝ E)) :=
    isProbabilityMeasure_radialUnitMeasure hd
  have hrad := ae_mem_Ioo_radialUnitMeasure (d := Module.finrank ℝ E)
  have hdef_m : Measurable (fun y : E ↦ ((M : EReal) - u y).toENNReal) :=
    measurable_toENNReal.comp ((measurable_ereal_coe_sub M).comp hu)
  have hsph_eq : ∀ t ∈ Ioo (0 : ℝ) 1, sphereMean u x (r * t) =
      (M : EReal) - ((∫⁻ θ : sphere (0 : E) 1, ((M : EReal) - u (x + (r * t) • (θ : E))).toENNReal
        ∂TauCeti.Probability.uniformSphereMeasure E : ℝ≥0∞) : EReal) := fun t ht ↦ by
    rw [sphereMean_def]
    exact erealAverage_eq_sub_lintegral_deficit
      (hu.comp (measurable_const.add (measurable_const.smul measurable_subtype_coe))).aemeasurable
      (Eventually.of_forall fun θ ↦ hM _ (mem_ball_add_smul (mul_pos hr ht.1).le
        (mul_lt_of_lt_one_right hr ht.2) θ))
  have hsph_m : AEMeasurable (fun t ↦ sphereMean u x (r * t))
      (radialUnitMeasure (Module.finrank ℝ E)) := by
    refine AEMeasurable.congr ?_ (hrad.mono fun t ht ↦ (hsph_eq t ht).symm)
    have h2 : Measurable (fun p : ℝ × sphere (0 : E) 1 ↦
        ((M : EReal) - u (x + (r * p.1) • (p.2 : E))).toENNReal) :=
      hdef_m.comp (measurable_const.add ((measurable_const.mul measurable_fst).smul
        (measurable_subtype_coe.comp measurable_snd)))
    exact ((measurable_ereal_coe_sub M).comp
      (continuous_coe_ennreal_ereal.measurable.comp h2.lintegral_prod_right')).aemeasurable
  have hsph_le : ∀ᵐ t ∂radialUnitMeasure (Module.finrank ℝ E),
      sphereMean u x (r * t) ≤ (M : EReal) := hrad.mono fun t ht ↦ by
    rw [hsph_eq t ht]; simpa using (EReal.coe_sub_le_coe_sub_iff M).mpr (EReal.coe_ennreal_nonneg _)
  rw [ballMean_def, erealAverage_eq_sub_lintegral_deficit hu.aemeasurable
      (ae_ballMeasure_of_forall hM),
    erealAverage_eq_sub_lintegral_deficit hsph_m hsph_le]
  congr 2
  rw [lintegral_ballMeasure_eq x hr hdef_m]
  refine lintegral_congr_ae (hrad.mono fun t ht ↦ ?_)
  dsimp only; rw [hsph_eq t ht, EReal.coe_sub_coe_sub_cancel, EReal.toENNReal_coe]

end Means

/-! ### 2. Subharmonic Functions and Mean-Value Equivalences -/

section SubharmonicDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem upperSemicontinuousOn_add {u v : E → EReal} {s : Set E}
    (hu : UpperSemicontinuousOn u s) (hv : UpperSemicontinuousOn v s)
    (hfu : ∀ x ∈ s, u x < ⊤) (hfv : ∀ x ∈ s, v x < ⊤) :
    UpperSemicontinuousOn (fun x ↦ u x + v x) s :=
  hu.add' hv fun x hx ↦ EReal.continuousAt_add (Or.inl (hfu x hx).ne) (Or.inr (hfv x hx).ne)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurable_ext_of_uscOn {u : E → EReal} {s : Set E} [DecidablePred (· ∈ s)]
    (hs : MeasurableSet s) (hu : UpperSemicontinuousOn u s) :
    Measurable (fun y : E ↦ if y ∈ s then u y else ⊥) := by
  refine measurable_of_Iio fun a ↦ ?_
  have hpre : (fun y : E ↦ if y ∈ s then u y else ⊥) ⁻¹' Iio a =
      (s ∩ u ⁻¹' Iio a) ∪ (if (⊥ : EReal) < a then sᶜ else ∅) := by
    ext y; by_cases hy : y ∈ s <;> simp [hy]
  rw [hpre]
  have hopen : IsOpen ((Subtype.val : s → E) ⁻¹' (u ⁻¹' Iio a)) :=
    isOpen_iff_mem_nhds.mpr fun ⟨y, hy⟩ hyu ↦ by
      rw [nhds_induced]
      rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hu y hy a hyu) with ⟨W, hW, hWK⟩
      exact Filter.mem_of_superset (Filter.preimage_mem_comap hW) fun z hz ↦ hWK ⟨hz, z.2⟩
  rcases isOpen_induced_iff.mp hopen with ⟨V, hV, hVs⟩
  have heq : s ∩ u ⁻¹' Iio a = s ∩ V := by
    ext y; constructor
    · rintro ⟨hys, hyu⟩; exact ⟨hys, show (⟨y, hys⟩ : s) ∈ Subtype.val ⁻¹' V from hVs.symm ▸ hyu⟩
    · rintro ⟨hys, hyV⟩
      exact ⟨hys, show (⟨y, hys⟩ : s) ∈ Subtype.val ⁻¹' (u ⁻¹' Iio a) from hVs ▸ hyV⟩
  rw [heq]
  exact (hs.inter hV.measurableSet).union
    (by split_ifs <;> [exact hs.compl; exact MeasurableSet.empty])

omit [FiniteDimensional ℝ E] in
theorem measurable_sphere_of_uscOn {u : E → EReal} {x : E} {r : ℝ}
    (hu : UpperSemicontinuousOn u (sphere x r)) (hr : 0 ≤ r) :
    Measurable (fun θ : sphere (0 : E) 1 ↦ u (x + r • (θ : E))) := by
  classical
  have hcont : Continuous (fun θ : sphere (0 : E) 1 ↦ x + r • (θ : E)) :=
    continuous_const.add (continuous_const.smul continuous_subtype_val)
  have hm := (measurable_ext_of_uscOn isClosed_sphere.measurableSet hu).comp hcont.measurable
  have heq : (fun θ : sphere (0 : E) 1 ↦ u (x + r • (θ : E))) =
      (fun y : E ↦ if y ∈ sphere x r then u y else ⊥) ∘
        (fun θ : sphere (0 : E) 1 ↦ x + r • (θ : E)) := by
    ext θ; simp only [Function.comp_apply, mem_sphere_add_smul hr θ, ↓reduceIte]
  exact heq ▸ hm

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem exists_upperBound_of_uscOn_compact {u : E → EReal} {K : Set E}
    (hK : IsCompact K) (hu : UpperSemicontinuousOn u K) (hfin : ∀ x ∈ K, u x < ⊤) :
    ∃ M : ℝ, ∀ x ∈ K, u x ≤ (M : EReal) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun _ h ↦ h.elim⟩
  · rcases hu.exists_isMaxOn hne hK with ⟨x₀, hx₀, hmax⟩
    cases hx : u x₀ with
    | bot => exact ⟨0, fun y hy ↦ (hmax hy).trans (hx ▸ bot_le)⟩
    | top => exact absurd (hx ▸ hfin x₀ hx₀) (lt_irrefl _)
    | coe M => exact ⟨M, fun y hy ↦ (hmax hy).trans (hx ▸ le_rfl)⟩

theorem sphereMean_norm_sq [Nontrivial E] (x₀ : E) (r : ℝ) :
    sphereMean (fun y ↦ ((‖y‖ ^ 2 : ℝ) : EReal)) x₀ r = ((‖x₀‖ ^ 2 + r ^ 2 : ℝ) : EReal) := by
  have hint : Integrable (fun θ : sphere (0 : E) 1 ↦ ‖x₀ + r • (θ : E)‖ ^ 2)
      (TauCeti.Probability.uniformSphereMeasure E) :=
    ((continuous_const.add (continuous_const.smul continuous_subtype_val)).norm.pow 2
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [sphereMean_def, erealAverage_coe_of_integrable hint]; congr 1
  have hexp : ∀ θ : sphere (0 : E) 1, ‖x₀ + r • (θ : E)‖ ^ 2 =
      (‖x₀‖ ^ 2 + r ^ 2) + (2 * r) * ⟪x₀, (θ : E)⟫_ℝ := fun θ ↦ by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp θ.2, mul_one,
      sq_abs, inner_smul_right]; ring
  simp_rw [hexp]
  have hint_in : Integrable (fun θ : sphere (0 : E) 1 ↦ ⟪x₀, (θ : E)⟫_ℝ)
      (TauCeti.Probability.uniformSphereMeasure E) :=
    (continuous_const.inner continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add (integrable_const _) (hint_in.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul]
  have hint_id : Integrable (fun θ : sphere (0 : E) 1 ↦ (θ : E))
      (TauCeti.Probability.uniformSphereMeasure E) :=
    continuous_subtype_val.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace (f := fun θ : sphere (0 : E) 1 ↦ (θ : E)))
  have hclm := (innerSL ℝ x₀).integral_comp_comm hint_id
  rw [TauCeti.Probability.integral_coe_uniformSphereMeasure, map_zero] at hclm
  change (‖x₀‖ ^ 2 + r ^ 2) + 2 * r * ∫ θ : sphere (0 : E) 1, innerSL ℝ x₀ (θ : E)
      ∂TauCeti.Probability.uniformSphereMeasure E = ‖x₀‖ ^ 2 + r ^ 2
  rw [hclm, mul_zero, add_zero]

private theorem exists_gt_ballMean_norm_sq [Nontrivial E] (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, ‖x₀‖ ^ 2 < c ∧ ballMean (fun y ↦ ((‖y‖ ^ 2 : ℝ) : EReal)) x₀ r = (c : EReal) := by
  have hd : 0 < Module.finrank ℝ E := Module.finrank_pos
  have _ : IsProbabilityMeasure (radialUnitMeasure (Module.finrank ℝ E)) :=
    isProbabilityMeasure_radialUnitMeasure hd
  have hbd : ∀ y ∈ ball x₀ r, ((‖y‖ ^ 2 : ℝ) : EReal) ≤ (((‖x₀‖ + r) ^ 2 : ℝ) : EReal) := by
    intro y hy
    refine EReal.coe_le_coe_iff.mpr (pow_le_pow_left₀ (norm_nonneg y) ?_ 2)
    have h1 : ‖y - x₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hy
    calc ‖y‖ = ‖x₀ + (y - x₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖x₀‖ + ‖y - x₀‖ := norm_add_le _ _
      _ ≤ ‖x₀‖ + r := by linarith
  have hm : Measurable (fun y : E ↦ ((‖y‖ ^ 2 : ℝ) : EReal)) :=
    continuous_coe_real_ereal.measurable.comp (continuous_norm.pow 2).measurable
  have hbm := ballMean_eq_erealAverage_sphereMean hm x₀ hr hbd
  simp_rw [sphereMean_norm_sq] at hbm
  have hrad_int : Integrable (fun t : ℝ ↦ (r * t) ^ 2)
      (radialUnitMeasure (Module.finrank ℝ E)) :=
    Integrable.of_bound
      ((continuous_const.mul continuous_id).pow 2).aestronglyMeasurable (r ^ 2)
      (ae_mem_Ioo_radialUnitMeasure.mono fun t ht ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
        have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        nlinarith [sq_nonneg r])
  have hf_int : Integrable (fun t : ℝ ↦ ‖x₀‖ ^ 2 + (r * t) ^ 2)
      (radialUnitMeasure (Module.finrank ℝ E)) :=
    (integrable_const (‖x₀‖ ^ 2)).add hrad_int
  refine ⟨∫ t : ℝ, (‖x₀‖ ^ 2 + (r * t) ^ 2) ∂radialUnitMeasure (Module.finrank ℝ E), ?_,
    hbm.trans (erealAverage_coe_of_integrable hf_int)⟩
  rw [integral_add (integrable_const _) hrad_int,
    integral_const, probReal_univ, one_smul, lt_add_iff_pos_right,
    radialUnitMeasure_def, integral_smul_measure, smul_eq_mul]
  refine mul_pos (ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr
      (one_div_pos.mpr (Nat.cast_pos.mpr hd))).ne')) ?_
  have hmd : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (Module.finrank ℝ E - 1))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  rw [integral_withDensity_eq_integral_toReal_smul hmd
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : ∫ t in Ioo (0 : ℝ) 1, (ENNReal.ofReal (t ^ (Module.finrank ℝ E - 1))).toReal •
      (r * t) ^ 2 = ∫ t in Ioo (0 : ℝ) 1, r ^ 2 * t ^ (Module.finrank ℝ E + 1) :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      rw [smul_eq_mul, ENNReal.toReal_ofReal (pow_nonneg ht.1.le _), mul_pow,
        show t ^ (Module.finrank ℝ E - 1) * (r ^ 2 * t ^ 2) =
          r ^ 2 * (t ^ (Module.finrank ℝ E - 1) * t ^ 2) by ring, ← pow_add,
        show Module.finrank ℝ E - 1 + 2 = Module.finrank ℝ E + 1 by omega]
  rw [hcongr, integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero]
  positivity

theorem harmonic_sphereMean_eq [Nontrivial E] {h : E → ℝ} {x₀ : E} {r : ℝ} (hr : 0 < r)
    (hh : HarmonicOnNhd h (ball x₀ r)) (hhc : ContinuousOn h (closedBall x₀ r)) :
    sphereMean (fun y ↦ (h y : EReal)) x₀ r = (h x₀ : EReal) := by
  have hint : Integrable (fun θ : sphere (0 : E) 1 ↦ h (x₀ + r • (θ : E)))
      (TauCeti.Probability.uniformSphereMeasure E) :=
    (hhc.comp_continuous (continuous_const.add (continuous_const.smul continuous_subtype_val))
      fun θ ↦ mem_closedBall_add_smul hr.le le_rfl θ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [sphereMean_coe_of_integrable hint, EReal.coe_eq_coe_iff]
  have hshift : ContinuousOn (fun y : E ↦ h (x₀ + y)) (closedBall (0 : E) r) :=
    hhc.comp (continuous_const.add continuous_id).continuousOn fun y hy ↦ by
      simpa [mem_closedBall, dist_eq_norm] using hy
  have hcont := hshift.integral_toSphere_smul (μ := (volume : Measure E))
  have hlim' : Tendsto (fun ρ : ℝ ↦ ∫ θ : sphere (0 : E) 1, h (x₀ + ρ • (θ : E))
      ∂(volume : Measure E).toSphere) (𝓝[Ioo 0 r] r)
      (𝓝 (∫ θ : sphere (0 : E) 1, h (x₀ + r • (θ : E)) ∂(volume : Measure E).toSphere)) :=
    (hcont r ⟨hr.le, le_rfl⟩).mono_left (nhdsWithin_mono r Ioo_subset_Icc_self)
  have hlim_c : Tendsto (fun ρ : ℝ ↦ ∫ θ : sphere (0 : E) 1, h (x₀ + ρ • (θ : E))
      ∂(volume : Measure E).toSphere) (𝓝[Ioo 0 r] r)
      (𝓝 ((volume : Measure E).toSphere.real univ * h x₀)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ρ hρ ↦ by
      simpa [smul_eq_mul] using ((hh.mono (closedBall_subset_ball hρ.2)).integral_toSphere_eq
        (μ := (volume : Measure E)) hρ.1.le).symm)
  have _ : (𝓝[Ioo (0 : ℝ) r] r).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hr.ne]; exact ⟨hr.le, le_rfl⟩)
  rw [MeasureTheory.average_eq, tendsto_nhds_unique hlim' hlim_c, smul_eq_mul, ← mul_assoc,
    Measure.real_def, inv_mul_cancel₀ (ENNReal.toReal_pos toSphere_univ_ne_zero
      (measure_ne_top _ _)).ne', one_mul]

theorem sphereMean_eq_iInf_continuous_majorant [Nontrivial E] {u : E → EReal}
    {x : E} {r : ℝ} (hr : 0 < r) (hu : UpperSemicontinuousOn u (sphere x r))
    (hfin : ∀ y ∈ sphere x r, u y < ⊤) :
    sphereMean u x r =
      ⨅ (φ : {φ : E → ℝ // ContinuousOn φ (sphere x r) ∧
        ∀ y ∈ sphere x r, u y ≤ (φ y : EReal)}),
        sphereMean (fun y ↦ (φ.1 y : EReal)) x r := by
  classical
  have hm_u := measurable_sphere_of_uscOn hu hr.le
  rcases exists_upperBound_of_uscOn_compact (isCompact_sphere x r) hu hfin with ⟨M, hM⟩
  have hne_s : (univ : Set (sphere (0 : E) 1)).Nonempty :=
    let ⟨v, hv⟩ := NormedSpace.sphere_nonempty.mpr (zero_le_one : (0 : ℝ) ≤ 1)
    ⟨⟨v, hv⟩, mem_univ _⟩
  refine le_antisymm (le_iInf fun φ ↦ ?_) ?_
  · have hφc := φ.2.1.comp_continuous
      (continuous_const.add (continuous_const.smul continuous_subtype_val))
      (mem_sphere_add_smul hr.le)
    rcases isCompact_univ.exists_isMaxOn hne_s hφc.continuousOn with ⟨θ₀, _, hθ₀⟩
    exact erealAverage_mono_ae hm_u.aemeasurable
      (continuous_coe_real_ereal.comp hφc).measurable.aemeasurable
      (Eventually.of_forall fun θ ↦ EReal.coe_le_coe_iff.mpr (hθ₀ (mem_univ θ)))
      (Eventually.of_forall fun θ ↦ φ.2.2 _ (mem_sphere_add_smul hr.le θ))
  · let u_trunc : ℕ → E → EReal := fun k y ↦ max (u y) (-(k : ℝ) : EReal)
    have hanti_k : Antitone (fun k (θ : sphere (0 : E) 1) ↦ u_trunc k (x + r • (θ : E))) :=
      fun k₁ k₂ hk θ ↦ max_le_max_left _ (EReal.coe_le_coe_iff.mpr (by
        have : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk; linarith))
    have hinf_k : ∀ θ : sphere (0 : E) 1,
        (⨅ k : ℕ, u_trunc k (x + r • (θ : E))) = u (x + r • (θ : E)) := fun θ ↦ by
      refine le_antisymm ?_ (le_iInf fun k ↦ le_max_left _ _)
      cases hval : u (x + r • (θ : E)) with
      | bot =>
        refine le_of_forall_gt_imp_ge_of_dense fun (a : EReal) ha ↦ ?_
        cases a with
        | bot => exact absurd ha (lt_irrefl _)
        | top => exact le_top
        | coe t =>
          rcases exists_nat_gt (-t) with ⟨k, hk⟩
          exact (iInf_le _ k).trans (by
            simp only [u_trunc, hval, max_eq_right (bot_le (α := EReal))]
            exact EReal.coe_le_coe_iff.mpr (by linarith))
      | top => exact le_top
      | coe t =>
        rcases exists_nat_gt (-t) with ⟨k, hk⟩
        exact (iInf_le _ k).trans (by
          simp only [u_trunc, hval]
          exact max_le le_rfl (EReal.coe_le_coe_iff.mpr (by linarith)))
    have hmk : ∀ k, AEMeasurable (fun θ : sphere (0 : E) 1 ↦ u_trunc k (x + r • (θ : E)))
        (TauCeti.Probability.uniformSphereMeasure E) :=
      fun k ↦ (hm_u.sup measurable_const).aemeasurable
    have hlim_k : sphereMean u x r = ⨅ k : ℕ, sphereMean (u_trunc k) x r := by
      simp_rw [sphereMean_def]
      rw [← erealAverage_iInf_of_antitone hmk hanti_k (M := max M 0)
        (Eventually.of_forall fun θ ↦ max_le
          ((hM _ (mem_sphere_add_smul hr.le θ)).trans (EReal.coe_le_coe_iff.mpr (le_max_left M 0)))
          (by simp))]
      exact erealAverage_congr_ae (Eventually.of_forall fun θ ↦ (hinf_k θ).symm)
    rw [hlim_k]; refine le_iInf fun k ↦ ?_
    let gk : sphere x r → ℝ := fun y ↦ (u_trunc k y.1).toReal
    have hgk_coe : ∀ y : sphere x r, (gk y : EReal) = u_trunc k y.1 := fun y ↦
      EReal.coe_toReal (ne_of_lt (max_lt (hfin y.1 y.2) (EReal.coe_lt_top _)))
        (ne_of_gt ((EReal.bot_lt_coe _).trans_le (le_max_right _ _)))
    have hgk_usc : UpperSemicontinuous gk := fun y a ha ↦ by
      have h1 : u_trunc k y.1 < (a : EReal) := hgk_coe y ▸ EReal.coe_lt_coe_iff.mpr ha
      rw [nhds_induced]
      rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
        (hu y.1 y.2 (a : EReal) ((le_max_left _ _).trans_lt h1)) with ⟨W, hW, hWK⟩
      exact Filter.mem_of_superset (Filter.preimage_mem_comap hW) fun z hz ↦
        EReal.coe_lt_coe_iff.mp (by
          rw [hgk_coe z]; exact max_lt (hWK ⟨hz, z.2⟩) ((le_max_right _ _).trans_lt h1))
    have hgk_bdd : BddAbove (range gk) := ⟨max M (-(k : ℝ)), by
      rintro _ ⟨y, rfl⟩
      exact EReal.coe_le_coe_iff.mp (by
        rw [hgk_coe y]
        exact max_le ((hM y.1 y.2).trans (EReal.coe_le_coe_iff.mpr (le_max_left _ _)))
          (EReal.coe_le_coe_iff.mpr (le_max_right _ _)))⟩
    let φn : ℕ → E → ℝ := fun n ↦
      Function.extend (Subtype.val : sphere x r → E) (baireSupApprox gk n) 0
    have hφn_pt : ∀ n (θ : sphere (0 : E) 1),
        φn n (x + r • (θ : E)) =
          baireSupApprox gk n ⟨x + r • (θ : E), mem_sphere_add_smul hr.le θ⟩ :=
      fun n θ ↦ Subtype.val_injective.extend_apply _ _ ⟨_, mem_sphere_add_smul hr.le θ⟩
    have h_baire_lim : sphereMean (u_trunc k) x r =
        ⨅ n : ℕ, sphereMean (fun y ↦ (φn n y : EReal)) x r := by
      have hanti_n : Antitone (fun n (θ : sphere (0 : E) 1) ↦ (φn n (x + r • (θ : E)) : EReal)) :=
        fun m n hmn θ ↦ by
          dsimp only; rw [hφn_pt, hφn_pt]
          exact EReal.coe_le_coe_iff.mpr (baireSupApprox_antitone hgk_bdd hmn _)
      have hinf_n : ∀ θ : sphere (0 : E) 1,
          (⨅ n : ℕ, (φn n (x + r • (θ : E)) : EReal)) = u_trunc k (x + r • (θ : E)) := fun θ ↦ by
        let p : sphere x r := ⟨x + r • (θ : E), mem_sphere_add_smul hr.le θ⟩
        have hpt : ∀ n, (φn n (x + r • (θ : E)) : EReal) = (baireSupApprox gk n p : EReal) :=
          fun n ↦ congrArg Real.toEReal (hφn_pt n θ)
        simp_rw [hpt]; rw [← hgk_coe p]
        refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun (a : EReal) ha ↦ ?_)
          (le_iInf fun n ↦ EReal.coe_le_coe_iff.mpr (le_baireSupApprox hgk_bdd n p))
        cases a with
        | bot => exact absurd ha (not_lt_of_ge bot_le)
        | top => exact le_top
        | coe t =>
          rcases ((tendsto_baireSupApprox hgk_bdd hgk_usc p).eventually
            (gt_mem_nhds (EReal.coe_lt_coe_iff.mp ha))).exists with ⟨n, hn⟩
          exact (iInf_le _ n).trans (EReal.coe_le_coe_iff.mpr hn.le)
      have hm_n : ∀ n, AEMeasurable (fun θ : sphere (0 : E) 1 ↦ (φn n (x + r • (θ : E)) : EReal))
          (TauCeti.Probability.uniformSphereMeasure E) := fun n ↦ by
        have hcont : Continuous (fun θ : sphere (0 : E) 1 ↦ φn n (x + r • (θ : E))) := by
          simp_rw [hφn_pt]
          exact (continuous_baireSupApprox hgk_bdd n).comp
            ((continuous_const.add (continuous_const.smul continuous_subtype_val)).subtype_mk _)
        exact (continuous_coe_real_ereal.comp hcont).measurable.aemeasurable
      simp_rw [sphereMean_def]
      rw [← erealAverage_iInf_of_antitone hm_n hanti_n (M := sSup (range gk))
        (Eventually.of_forall fun θ ↦ by
          rw [hφn_pt]
          exact EReal.coe_le_coe_iff.mpr (baireSupApprox_le_sSup_range hgk_bdd 0 _))]
      exact erealAverage_congr_ae (Eventually.of_forall fun θ ↦ (hinf_n θ).symm)
    rw [h_baire_lim]; refine le_iInf fun n ↦ ?_
    have hφn_cont : ContinuousOn (φn n) (sphere x r) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hres : (sphere x r).domRestrict (φn n) = baireSupApprox gk n :=
        funext fun y ↦ Subtype.val_injective.extend_apply _ _ y
      rw [hres]; exact continuous_baireSupApprox hgk_bdd n
    have hφn_ge : ∀ y ∈ sphere x r, u y ≤ (φn n y : EReal) := fun y hy ↦ by
      rw [show φn n y = baireSupApprox gk n ⟨y, hy⟩ from
        Subtype.val_injective.extend_apply _ _ ⟨y, hy⟩]
      exact (le_max_left _ _).trans ((hgk_coe ⟨y, hy⟩).symm.le.trans
        (EReal.coe_le_coe_iff.mpr (le_baireSupApprox hgk_bdd n ⟨y, hy⟩)))
    exact iInf_le (fun φ : {φ : E → ℝ // ContinuousOn φ (sphere x r) ∧
      ∀ y ∈ sphere x r, u y ≤ (φ y : EReal)} ↦ sphereMean (fun y ↦ (φ.1 y : EReal)) x r)
      ⟨φn n, hφn_cont, hφn_ge⟩

/-- An extended-real function `u : E → EReal` is subharmonic on `Ω` if it is upper-semicontinuous
on `Ω`, never takes the value `+∞` on `Ω`, and satisfies the spherical sub-mean-value inequality
on every closed ball contained in `Ω`. -/
def IsSubharmonicOn (u : E → EReal) (Ω : Set E) : Prop :=
  UpperSemicontinuousOn u Ω ∧ (∀ x ∈ Ω, u x < ⊤) ∧
    ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → closedBall x r ⊆ Ω → u x ≤ sphereMean u x r

theorem isSubharmonicOn_iff {u : E → EReal} {Ω : Set E} :
    IsSubharmonicOn u Ω ↔ UpperSemicontinuousOn u Ω ∧ (∀ x ∈ Ω, u x < ⊤) ∧
      ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → closedBall x r ⊆ Ω → u x ≤ sphereMean u x r := by
  rw [IsSubharmonicOn]

theorem IsSubharmonicOn.mono {u : E → EReal} {Ω₁ Ω₂ : Set E}
    (hu : IsSubharmonicOn u Ω₂) (hsub : Ω₁ ⊆ Ω₂) : IsSubharmonicOn u Ω₁ := by
  rw [isSubharmonicOn_iff] at hu ⊢
  exact ⟨hu.1.mono hsub, fun x hx ↦ hu.2.1 x (hsub hx),
    fun x hx r hr hcb ↦ hu.2.2 x (hsub hx) r hr (hcb.trans hsub)⟩

theorem IsSubharmonicOn.le_ballMean [Nontrivial E] {u : E → EReal} {Ω : Set E}
    (hu : IsSubharmonicOn u Ω) {x : E} (hx : x ∈ Ω) {r : ℝ} (hr : 0 < r)
    (hcb : closedBall x r ⊆ Ω) : u x ≤ ballMean u x r := by
  classical
  rw [isSubharmonicOn_iff] at hu
  rcases exists_upperBound_of_uscOn_compact (isCompact_closedBall x r) (hu.1.mono hcb)
      (fun y hy ↦ hu.2.1 y (hcb hy)) with ⟨M, hM⟩
  let u_ext : E → EReal := fun y ↦ if y ∈ closedBall x r then u y else ⊥
  have hm_ext := measurable_ext_of_uscOn isClosed_closedBall.measurableSet (hu.1.mono hcb)
  have hbm_eq : ballMean u x r = ballMean u_ext x r :=
    erealAverage_congr_ae (ae_ballMeasure_of_forall fun y hy ↦ by
      simp only [u_ext, ball_subset_closedBall hy, ↓reduceIte])
  rw [hbm_eq, ballMean_eq_erealAverage_sphereMean hm_ext x hr (M := M) (fun y hy ↦ by
    simp only [ball_subset_closedBall hy, ↓reduceIte]
    exact hM y (ball_subset_closedBall hy))]
  have _ : IsProbabilityMeasure (radialUnitMeasure (Module.finrank ℝ E)) :=
    isProbabilityMeasure_radialUnitMeasure Module.finrank_pos
  have hrad := ae_mem_Ioo_radialUnitMeasure (d := Module.finrank ℝ E)
  have hsph_eq : ∀ t ∈ Ioo (0 : ℝ) 1, sphereMean u_ext x (r * t) = sphereMean u x (r * t) :=
    fun t ht ↦ erealAverage_congr_ae (Eventually.of_forall fun θ ↦ by
      have hmem := mem_closedBall_add_smul (x := x) (mul_pos hr ht.1).le
        (mul_lt_of_lt_one_right hr ht.2).le θ
      simp only [u_ext, hmem, ↓reduceIte])
  cases hux : u x with
  | bot => exact bot_le
  | top => exact absurd (hux ▸ hu.2.1 x hx) (lt_irrefl _)
  | coe c =>
    have hdef_m := measurable_toENNReal.comp ((measurable_ereal_coe_sub M).comp hm_ext)
    have hsph_m : AEMeasurable (fun t ↦ sphereMean u_ext x (r * t))
        (radialUnitMeasure (Module.finrank ℝ E)) := by
      have hrepr : ∀ t ∈ Ioo (0 : ℝ) 1, sphereMean u_ext x (r * t) =
          (M : EReal) - ((∫⁻ θ : sphere (0 : E) 1,
            ((M : EReal) - u_ext (x + (r * t) • (θ : E))).toENNReal
            ∂TauCeti.Probability.uniformSphereMeasure E : ℝ≥0∞) : EReal) := fun t _ ↦
        erealAverage_eq_sub_lintegral_deficit
          (hm_ext.comp (measurable_const.add (measurable_const.smul
            measurable_subtype_coe))).aemeasurable
          (Eventually.of_forall fun θ ↦ by
            change (if x + (r * t) • (θ : E) ∈ closedBall x r then
              u (x + (r * t) • (θ : E)) else ⊥) ≤ (M : EReal)
            split_ifs with hmem
            · exact hM _ hmem
            · exact bot_le)
      refine AEMeasurable.congr ?_ (hrad.mono fun t ht ↦ (hrepr t ht).symm)
      have h2 : Measurable (fun p : ℝ × sphere (0 : E) 1 ↦
          ((M : EReal) - u_ext (x + (r * p.1) • (p.2 : E))).toENNReal) :=
        hdef_m.comp (continuous_const.add ((continuous_const.mul continuous_fst).smul
          (continuous_subtype_val.comp continuous_snd))).measurable
      exact ((measurable_ereal_coe_sub M).comp
        (continuous_coe_ennreal_ereal.measurable.comp h2.lintegral_prod_right')).aemeasurable
    exact coe_le_erealAverage hsph_m
      (hrad.mono fun t ht ↦ by
        rw [hsph_eq t ht, sphereMean_def]
        exact erealAverage_le_coe
          (measurable_sphere_of_uscOn (hu.1.mono ((sphere_subset_closedBall.trans
            (closedBall_subset_closedBall (mul_lt_of_lt_one_right hr ht.2).le)).trans hcb))
            (mul_pos hr ht.1).le).aemeasurable
          (Eventually.of_forall fun θ ↦ hM _ (mem_closedBall_add_smul (mul_pos hr ht.1).le
            (mul_lt_of_lt_one_right hr ht.2).le θ)))
      (hrad.mono fun t ht ↦ by
        rw [hsph_eq t ht, ← hux]
        exact hu.2.2 x hx (r * t) (mul_pos hr ht.1)
          ((closedBall_subset_closedBall (mul_lt_of_lt_one_right hr ht.2).le).trans hcb))

theorem le_of_le_frontier_of_ball_submean [Nontrivial E] {U : Set E}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) {u : E → EReal}
    (hu : UpperSemicontinuousOn u (closure U)) (hfin : ∀ x ∈ closure U, u x < ⊤)
    (hsub : ∀ x ∈ U, ∃ r > 0, closedBall x r ⊆ U ∧ u x ≤ ballMean u x r)
    {M : ℝ} (hbd : ∀ x ∈ frontier U, u x ≤ (M : EReal)) :
    ∀ x ∈ closure U, u x ≤ (M : EReal) := by
  classical
  intro x hx
  cases hux : u x with
  | bot => exact bot_le
  | top => exact absurd (hux ▸ hfin x hx) (lt_irrefl _)
  | coe tx =>
    rcases hUb.subset_closedBall (0 : E) with ⟨R, hRU⟩
    have hR_cl : closure U ⊆ closedBall (0 : E) R := closure_minimal hRU isClosed_closedBall
    have h_eps : ∀ ε : ℝ, 0 < ε → ((tx + ε * ‖x‖ ^ 2 : ℝ) : EReal) ≤
        ((M + ε * R ^ 2 : ℝ) : EReal) := by
      intro ε hε
      let v : E → EReal := fun y ↦ u y + ((ε * ‖y‖ ^ 2 : ℝ) : EReal)
      have hv_usc : UpperSemicontinuousOn v (closure U) :=
        upperSemicontinuousOn_add hu
          ((continuous_coe_real_ereal.comp (continuous_const.mul
            (continuous_norm.pow 2))).continuousOn.upperSemicontinuousOn)
          hfin (fun _ _ ↦ EReal.coe_lt_top _)
      rcases hv_usc.exists_isMaxOn ⟨x, hx⟩ hUb.isCompact_closure with ⟨x₀, hx₀, hmax⟩
      have hx₀_fr : x₀ ∈ frontier U := by
        by_contra hnotfr
        have hx₀U : x₀ ∈ U := by
          rw [frontier, hU.interior_eq] at hnotfr; exact by_contra fun h ↦ hnotfr ⟨hx₀, h⟩
        rcases hsub x₀ hx₀U with ⟨r, hr, hcb, hbm⟩
        cases hux₀ : u x₀ with
        | bot =>
          have h1 : v x ≤ ⊥ := by simpa [v, hux₀] using hmax hx
          have h2 : v x = ((tx + ε * ‖x‖ ^ 2 : ℝ) : EReal) := by
            dsimp only [v]; rw [hux, EReal.coe_add]
          rw [h2] at h1; exact absurd h1 (not_le_of_gt (EReal.bot_lt_coe _))
        | top => exact absurd (hux₀ ▸ hfin x₀ hx₀) (lt_irrefl _)
        | coe t =>
          have _ : IsProbabilityMeasure (ballMeasure x₀ r) := isProbabilityMeasure_ballMeasure x₀ hr
          rcases exists_upperBound_of_uscOn_compact (isCompact_closedBall x₀ r)
              (hu.mono (hcb.trans subset_closure)) (fun y hy ↦ hfin y (subset_closure (hcb hy)))
              with ⟨Mu, hMu⟩
          have hm_u : AEMeasurable u (ballMeasure x₀ r) :=
            (measurable_ext_of_uscOn isClosed_closedBall.measurableSet
              (hu.mono (hcb.trans subset_closure))).aemeasurable.congr
              (ae_ballMeasure_of_forall fun y hy ↦ by
                simp only [ball_subset_closedBall hy, ↓reduceIte])
          have hm_q : Measurable (fun y : E ↦ ((‖y‖ ^ 2 : ℝ) : EReal)) :=
            continuous_coe_real_ereal.measurable.comp (continuous_norm.pow 2).measurable
          have hMq : ∀ᵐ y ∂ballMeasure x₀ r, ((‖y‖ ^ 2 : ℝ) : EReal) ≤
              (((‖x₀‖ + r) ^ 2 : ℝ) : EReal) := ae_ballMeasure_of_forall fun y hy ↦ by
            refine EReal.coe_le_coe_iff.mpr (pow_le_pow_left₀ (norm_nonneg y) ?_ 2)
            have h1 : ‖y - x₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hy
            calc ‖y‖ = ‖x₀ + (y - x₀)‖ := by rw [add_sub_cancel]
              _ ≤ ‖x₀‖ + ‖y - x₀‖ := norm_add_le _ _
              _ ≤ ‖x₀‖ + r := by linarith
          have hv_bm : ballMean v x₀ r = ballMean u x₀ r +
              (ε : EReal) * ballMean (fun y ↦ ((‖y‖ ^ 2 : ℝ) : EReal)) x₀ r := by
            rw [ballMean_def, ballMean_def, ballMean_def]
            have h1 := erealAverage_add hm_u
              (continuous_coe_real_ereal.measurable.comp
                (measurable_const.mul (continuous_norm.pow 2).measurable)).aemeasurable
              (ae_ballMeasure_of_forall fun y hy ↦ hMu y (ball_subset_closedBall hy))
              (hMq.mono fun y hy ↦ EReal.coe_le_coe_iff.mpr
                (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hy) hε.le))
            have h2 := erealAverage_const_mul hε.le hm_q.aemeasurable hMq
            simpa [v, EReal.coe_mul] using
              h1.trans (congrArg (erealAverage (ballMeasure x₀ r) u + ·) h2)
          rcases exists_gt_ballMean_norm_sq x₀ hr with ⟨c, hlt_c, hbm_c⟩
          have hlt_v : v x₀ < ballMean v x₀ r := by
            rw [hv_bm, hbm_c, ← EReal.coe_mul]
            calc v x₀ = (t : EReal) + ((ε * ‖x₀‖ ^ 2 : ℝ) : EReal) := by dsimp only [v]; rw [hux₀]
              _ < (t : EReal) + ((ε * c : ℝ) : EReal) :=
                  (EReal.add_lt_add_iff_coe_left t).mpr
                    (EReal.coe_lt_coe_iff.mpr (mul_lt_mul_of_pos_left hlt_c hε))
              _ ≤ ballMean u x₀ r + ((ε * c : ℝ) : EReal) := add_le_add (hux₀ ▸ hbm) le_rfl
          have hbm_le : ballMean v x₀ r ≤ v x₀ := by
            have hv0 : v x₀ = ((t + ε * ‖x₀‖ ^ 2 : ℝ) : EReal) := by
              dsimp only [v]; rw [hux₀, EReal.coe_add]
            rw [hv0]
            exact erealAverage_le_coe
              (hm_u.add (continuous_coe_real_ereal.measurable.comp
                (measurable_const.mul (continuous_norm.pow 2).measurable)).aemeasurable)
              (ae_ballMeasure_of_forall fun y hy ↦ hv0 ▸
                hmax (subset_closure (hcb (ball_subset_closedBall hy))))
          exact not_lt_of_ge hbm_le hlt_v
      have hnorm_x₀ : ‖x₀‖ ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg x₀)
          (by simpa [mem_closedBall, dist_eq_norm] using hR_cl hx₀) 2
      calc ((tx + ε * ‖x‖ ^ 2 : ℝ) : EReal) = v x := by dsimp only [v]; rw [hux, EReal.coe_add]
        _ ≤ v x₀ := hmax hx
        _ ≤ (M : EReal) + ((ε * R ^ 2 : ℝ) : EReal) :=
            add_le_add (hbd x₀ hx₀_fr)
              (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left hnorm_x₀ hε.le))
        _ = ((M + ε * R ^ 2 : ℝ) : EReal) := (EReal.coe_add _ _).symm
    refine EReal.coe_le_coe_iff.mpr ?_
    by_contra hgt; push Not at hgt
    have h1 := EReal.coe_le_coe_iff.mp
      (h_eps ((tx - M) / (R ^ 2 + 1)) (div_pos (sub_pos.mpr hgt) (by positivity)))
    have hsq : 0 ≤ (tx - M) / (R ^ 2 + 1) * ‖x‖ ^ 2 := by positivity
    have hlt2 : (tx - M) / (R ^ 2 + 1) * R ^ 2 < tx - M := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    linarith

private theorem le_sphereMean_of_ball_submean [Nontrivial E] {u : E → EReal} {x : E} {R : ℝ}
    (hR : 0 < R) (hu : UpperSemicontinuousOn u (closedBall x R))
    (hfin : ∀ y ∈ closedBall x R, u y < ⊤)
    (hsub : ∀ y ∈ ball x R, ∃ r > 0, closedBall y r ⊆ ball x R ∧ u y ≤ ballMean u y r) :
    u x ≤ sphereMean u x R := by
  classical
  rw [sphereMean_eq_iInf_continuous_majorant hR (hu.mono sphere_subset_closedBall)
    (fun y hy ↦ hfin y (sphere_subset_closedBall hy))]
  refine le_iInf fun φ ↦ ?_
  rcases TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere φ.2.1 with
    ⟨h, hh, hhc, heq⟩
  have hcl : closure (ball x R) = closedBall x R := closure_ball x hR.ne'
  have hfr : frontier (ball x R) = sphere x R := frontier_ball x hR.ne'
  let w : E → EReal := fun y ↦ u y + ((-h y : ℝ) : EReal)
  have hw_usc : UpperSemicontinuousOn w (closure (ball x R)) := by
    rw [hcl]
    exact upperSemicontinuousOn_add hu
      (continuous_coe_real_ereal.comp_continuousOn hhc.neg).upperSemicontinuousOn
      hfin (fun _ _ ↦ EReal.coe_lt_top _)
  have hw_fin : ∀ y ∈ closure (ball x R), w y < ⊤ := fun y hy ↦ by
    rw [hcl] at hy; exact EReal.add_lt_top (hfin y hy).ne (EReal.coe_ne_top _)
  have hw_sub : ∀ y ∈ ball x R, ∃ r > 0, closedBall y r ⊆ ball x R ∧ w y ≤ ballMean w y r := by
    intro y hy
    rcases hsub y hy with ⟨r, hr, hcb, hbm⟩
    refine ⟨r, hr, hcb, ?_⟩
    have _ : IsProbabilityMeasure (ballMeasure y r) := isProbabilityMeasure_ballMeasure y hr
    rcases exists_upperBound_of_uscOn_compact (isCompact_closedBall y r)
        (hu.mono (hcb.trans ball_subset_closedBall))
        (fun z hz ↦ hfin z (ball_subset_closedBall (hcb hz))) with ⟨Mu, hMu⟩
    have hm_u : AEMeasurable u (ballMeasure y r) :=
      (measurable_ext_of_uscOn isClosed_closedBall.measurableSet
        (hu.mono (hcb.trans ball_subset_closedBall))).aemeasurable.congr
        (ae_ballMeasure_of_forall fun z hz ↦ by simp only [ball_subset_closedBall hz, ↓reduceIte])
    have hh_c : ContinuousOn (fun z ↦ -h z) (closedBall y r) :=
      (hhc.mono (hcb.trans ball_subset_closedBall)).neg
    rcases (isCompact_closedBall y r).exists_isMaxOn (nonempty_closedBall.mpr hr.le) hh_c with
      ⟨z₀, _, hz₀⟩
    have hm_h : AEMeasurable (fun z ↦ ((-h z : ℝ) : EReal)) (ballMeasure y r) :=
      (measurable_ext_of_uscOn isClosed_closedBall.measurableSet
        (continuous_coe_real_ereal.comp_continuousOn hh_c).upperSemicontinuousOn).aemeasurable.congr
        (ae_ballMeasure_of_forall fun z hz ↦ by
          simp only [Function.comp_apply, ball_subset_closedBall hz, ↓reduceIte])
    have hw_bm : ballMean w y r = ballMean u y r + ballMean (fun z ↦ ((-h z : ℝ) : EReal)) y r :=
      erealAverage_add hm_u hm_h
        (ae_ballMeasure_of_forall fun z hz ↦ hMu z (ball_subset_closedBall hz))
        (ae_ballMeasure_of_forall fun z hz ↦
          EReal.coe_le_coe_iff.mpr (hz₀ (ball_subset_closedBall hz)))
    have hbm_h : ballMean (fun z ↦ ((-h z : ℝ) : EReal)) y r = ((-h y : ℝ) : EReal) := by
      have hint : IntegrableOn (fun z ↦ -h z) (ball y r) volume :=
        (hh_c.integrableOn_compact (isCompact_closedBall y r)).mono_set ball_subset_closedBall
      rw [ballMean_coe_of_integrable hr hint]
      exact congrArg Real.toEReal ((hh.mono hcb).neg.setAverage_ball_eq hr)
    rw [hw_bm, hbm_h]; exact add_le_add hbm le_rfl
  have hw_fr : ∀ y ∈ frontier (ball x R), w y ≤ (0 : EReal) := fun y hy ↦ by
    rw [hfr] at hy
    have hle : u y ≤ (h y : EReal) := by rw [heq hy]; exact φ.2.2 y hy
    calc w y ≤ (h y : EReal) + ((-h y : ℝ) : EReal) := add_le_add hle le_rfl
      _ = (0 : EReal) := by rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
  have hw_x : w x ≤ (0 : EReal) :=
    le_of_le_frontier_of_ball_submean isOpen_ball isBounded_ball hw_usc hw_fin hw_sub hw_fr x
      (by rw [hcl]; exact mem_closedBall_self hR.le)
  have hux_le : u x ≤ (h x : EReal) := by
    calc u x = w x + (h x : EReal) := by
          simp only [w]; rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]
      _ ≤ (0 : EReal) + (h x : EReal) := add_le_add hw_x le_rfl
      _ = (h x : EReal) := zero_add _
  have hsph_eq : sphereMean (fun y ↦ (h y : EReal)) x R =
      sphereMean (fun y ↦ (φ.1 y : EReal)) x R :=
    erealAverage_congr_ae (Eventually.of_forall fun θ ↦ by
      dsimp only; rw [heq (mem_sphere_add_smul hR.le θ)])
  rw [← hsph_eq, harmonic_sphereMean_eq hR hh hhc]; exact hux_le

/-- Equivalence between spherical and ball sub-mean-value inequalities for upper-semicontinuous
`[-∞, ∞)`-valued functions. -/
theorem isSubharmonicOn_iff_ballMean [Nontrivial E] {u : E → EReal} {Ω : Set E} :
    IsSubharmonicOn u Ω ↔ UpperSemicontinuousOn u Ω ∧ (∀ x ∈ Ω, u x < ⊤) ∧
      ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → closedBall x r ⊆ Ω → u x ≤ ballMean u x r := by
  constructor
  · intro hu
    have h := isSubharmonicOn_iff.mp hu
    exact ⟨h.1, h.2.1, fun x hx r hr hcb ↦ hu.le_ballMean hx hr hcb⟩
  · rintro ⟨husc, hfin, hbm⟩
    rw [isSubharmonicOn_iff]
    refine ⟨husc, hfin, fun x _ R hR hcb ↦ le_sphereMean_of_ball_submean hR (husc.mono hcb)
      (fun y hy ↦ hfin y (hcb hy)) fun y hy ↦ ?_⟩
    rcases Metric.isOpen_iff.mp isOpen_ball y hy with ⟨ε, hε, hball⟩
    refine ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hball,
      hbm y (hcb (ball_subset_closedBall hy)) (ε / 2) (half_pos hε)
        (((closedBall_subset_ball (half_lt_self hε)).trans hball).trans
          (ball_subset_closedBall.trans hcb))⟩

/-- Equivalence between `Subharmonic.IsSubharmonicOn` and `TauCeti.SubharmonicOn` for continuous
real-valued functions on an open set. -/
theorem isSubharmonicOn_coe_iff_tauCeti [Nontrivial E] {u : E → ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (huc : ContinuousOn u Ω) :
    IsSubharmonicOn (fun x ↦ (u x : EReal)) Ω ↔ TauCeti.SubharmonicOn u Ω := by
  constructor
  · intro hu
    refine ⟨huc, fun x hx ↦ ?_⟩
    rcases Metric.isOpen_iff.mp hΩ x hx with ⟨ε, hε, hball⟩
    refine Filter.Eventually.frequently ?_
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr
    have hcb : closedBall x r ⊆ Ω := (closedBall_subset_ball hr.2).trans hball
    have hle := hu.le_ballMean hx hr.1 hcb
    have hint : IntegrableOn u (ball x r) volume :=
      ((huc.mono hcb).integrableOn_compact
        (isCompact_closedBall x r)).mono_set ball_subset_closedBall
    rw [ballMean_coe_of_integrable hr.1 hint, EReal.coe_le_coe_iff] at hle
    exact hle
  · intro hu
    rw [isSubharmonicOn_iff]
    refine ⟨(continuous_coe_real_ereal.comp_continuousOn huc).upperSemicontinuousOn,
      fun _ _ ↦ EReal.coe_lt_top _, fun x _ R hR hcb ↦ le_sphereMean_of_ball_submean hR
        ((continuous_coe_real_ereal.comp_continuousOn (huc.mono hcb)).upperSemicontinuousOn)
        (fun _ _ ↦ EReal.coe_lt_top _) fun y hy ↦ ?_⟩
    rcases Metric.isOpen_iff.mp isOpen_ball y hy with ⟨ε, hε, hball⟩
    rcases (hu.frequently_le_setAverage y (hcb (ball_subset_closedBall hy))).and_eventually
      (Ioo_mem_nhdsGT hε) |>.exists with ⟨r, hle, hr0, hrε⟩
    have hcb' : closedBall y r ⊆ ball x R := (closedBall_subset_ball hrε).trans hball
    have hint : IntegrableOn u (ball y r) volume :=
      ((huc.mono (hcb'.trans (ball_subset_closedBall.trans hcb))).integrableOn_compact
        (isCompact_closedBall y r)).mono_set ball_subset_closedBall
    refine ⟨r, hr0, hcb', ?_⟩
    change (u y : EReal) ≤ ballMean (fun z ↦ (u z : EReal)) y r
    rw [ballMean_coe_of_integrable hr0 hint, EReal.coe_le_coe_iff]; exact hle

/-! ### 3. Concrete Non-Vacuity Witnesses -/

/-- The squared norm `x ↦ ‖x‖^2` is subharmonic on every subset of a nontrivial inner product
space. -/
theorem isSubharmonicOn_norm_sq [Nontrivial E] (Ω : Set E) :
    IsSubharmonicOn (fun y ↦ ((‖y‖ ^ 2 : ℝ) : EReal)) Ω := by
  rw [isSubharmonicOn_iff]
  refine ⟨(continuous_coe_real_ereal.comp
      (continuous_norm.pow 2)).continuousOn.upperSemicontinuousOn,
    fun _ _ ↦ EReal.coe_lt_top _, fun x _ r _ _ ↦ ?_⟩
  rw [sphereMean_norm_sq, EReal.coe_le_coe_iff]
  linarith [sq_nonneg r]

/-- Strict sub-mean-value witness: at the origin, the spherical mean of `‖y‖^2` over radius `r > 0`
strictly exceeds its value `0`. -/
theorem zero_lt_sphereMean_norm_sq [Nontrivial E] {r : ℝ} (hr : 0 < r) :
    (0 : EReal) < sphereMean (fun y ↦ ((‖y‖ ^ 2 : ℝ) : EReal)) (0 : E) r := by
  rw [sphereMean_norm_sq, norm_zero, zero_pow two_ne_zero, zero_add]
  exact EReal.coe_lt_coe_iff.mpr (sq_pos_of_pos hr)

/-- Negative witness: `x ↦ -‖x‖^2` is not subharmonic on `univ` in any nontrivial space. -/
theorem not_isSubharmonicOn_neg_norm_sq [Nontrivial E] :
    ¬IsSubharmonicOn (fun y : E ↦ ((-‖y‖ ^ 2 : ℝ) : EReal)) univ := by
  intro h
  have hle := (isSubharmonicOn_iff.mp h).2.2 (0 : E) (mem_univ _) 1 zero_lt_one (subset_univ _)
  have hint : Integrable (fun θ : sphere (0 : E) 1 ↦ -‖(0 : E) + (1 : ℝ) • (θ : E)‖ ^ 2)
      (TauCeti.Probability.uniformSphereMeasure E) :=
    ((continuous_const.add (continuous_const.smul continuous_subtype_val)).norm.pow 2).neg
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [sphereMean_def, erealAverage_coe_of_integrable hint] at hle
  have hcongr : (fun θ : sphere (0 : E) 1 ↦ -‖(0 : E) + (1 : ℝ) • (θ : E)‖ ^ 2) = fun _ ↦ -1 := by
    ext θ; simp [mem_sphere_zero_iff_norm.mp θ.2]
  rw [hcongr, integral_const, probReal_univ, one_smul, norm_zero, zero_pow two_ne_zero, neg_zero,
    EReal.coe_le_coe_iff] at hle
  linarith

end SubharmonicDef

end Subharmonic
