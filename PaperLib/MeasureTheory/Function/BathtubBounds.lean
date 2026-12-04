/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import PaperLib.MeasureTheory.Function.Equimeasurable
public import TauCeti.MeasureTheory.Function.DecreasingRearrangement

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.UniformOn

/-!
# Bathtub Bounds for Box-Constrained Integrals and Periodic Convolutions

On a probability space `(α, μ)`, given a nonnegative integrable function `f : α → ℝ` and a
measurable weight `g : α → ℝ` constrained pointwise to a box `a ≤ g ≤ b` (`a < b`) with prescribed
mean `∫ x, g x ∂μ = c`, the **bathtub principle** bounds the weighted integral `∫ x, f x * g x ∂μ`
from below and above by pairing the decreasing rearrangement `f*` of `f` against extremal
two-valued step functions taking values `{a, b}` on superlevel/sublevel sets of `f`. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

To express these bounds cleanly, we introduce the **rearrangement tail integral**
`PaperLib.MeasureTheory.rearrTailIntegral μ f d :=`
`∫ t in Set.Ioc d 1, (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t).toReal`.
On a probability space, `f*` vanishes on `(1, ∞)`, so
`∫ t in Set.Ioc 0 1, (f* t).toReal = ∫ x, f x ∂μ` and the cumulative integral over `(0, d]` splits
the total integral into `(0, d]` plus `rearrTailIntegral μ f d`.

This module develops:

1. **Rearrangement tail integral and calculus** (`PaperLib.MeasureTheory.rearrTailIntegral`):
   definitional API (`rearrTailIntegral_def`), equality with the interval integral over `d..1`
   (`rearrTailIntegral_eq_intervalIntegral`), nonnegativity, vanishing for `1 ≤ d`, antotonicity on
   `[0, ∞)`, almost-everywhere congruence in `f`, equimeasurable and measure-preserving pullback
   invariance (`MeasurePreserving.rearrTailIntegral_comp`), evaluation on nonnegative constants,
   splitting identity `∫ t in Set.Ioc 0 d, (f* t).toReal + rearrTailIntegral μ f d = ∫ x, f x ∂μ`
   for `d ∈ [0, 1]`, and the half-tail inequality `2 * rearrTailIntegral μ f (1 / 2) ≤ ∫ x, f x ∂μ`
   together with its exact equality characterization: equality holds if and only if `f` is
   `μ`-almost everywhere constant (`two_mul_rearrTailIntegral_half_eq_integral_iff`).
2. **General probability-space bathtub principle**:
   using `TauCeti`'s level-truncation attainment identity
   `MeasureTheory.Measure.lintegral_decreasingRearrangement_eq_lintegral_sub` at level `κ = f*(d)`,
   we first establish sharp upper and lower bounds for `[0, 1]`-valued weights `h` with prescribed
   mean `∫ h ∂μ = d`:
   `rearrTailIntegral μ f (1 - d) ≤ ∫ x, f x * h x ∂μ ≤ ∫ t in Set.Ioc 0 d, (f* t).toReal`.
   Affinely rescaling `g` to `h = (g - a) / (b - a)` yields integrability of `f * g` and the
   general box-constrained bathtub bounds for `a ≤ g ≤ b` (`a < b`) with `∫ g ∂μ = c`:
   `a * ∫ f + (b - a) * rearrTailIntegral μ f ((b - c) / (b - a)) ≤ ∫ f * g ≤ b * ∫ f - (b - a) *`
   `rearrTailIntegral μ f ((c - a) / (b - a))`.
3. **Convolution bathtub bounds on probability groups and `UnitAddCircle`**:
   for any measurable additive group `(G, μ)` with a left- and negation-invariant probability
   measure (such as `UnitAddCircle` with Haar/Lebesgue `volume`), `y ↦ x - y` is measure-preserving,
   so `y ↦ ψ (x - y)` has the same integral and rearrangement tail integral as `ψ`. Applying the
   probability-space bathtub theorem gives uniform-in-`x` convolution bounds for
   `∫ y, ψ (x - y) * ρ y ∂μ`, together with the symmetric box specialization `ρMin + ρMax = 2 * c`
   and the `[0, 2 * c]` specialization `2 * c * γ ≤ ∫ y, ψ (x - y) * ρ y ≤ 2 * c * (∫ ψ - γ)`
   where `γ = rearrTailIntegral volume ψ (1 / 2)`.
4. **Sharpness and non-vacuity witnesses**:
   constant functions on `UnitAddCircle` achieve `2 * rearrTailIntegral volume f (1 / 2) = ∫ f`,
   whereas a two-point step function on `Fin 2` under uniform probability measure achieves strict
   inequality `2 * γ < ∫ f` and exhibits exact attainment of both the lower and upper bathtub
   bounds by anti-monotone and co-monotone `[0, 1]`-valued weights.

## Main definitions

* `PaperLib.MeasureTheory.rearrTailIntegral`: rearrangement tail integral
  `∫ t in Set.Ioc d 1, (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t).toReal`.

## Main results

* `PaperLib.MeasureTheory.rearrTailIntegral_def`,
  `PaperLib.MeasureTheory.rearrTailIntegral_eq_intervalIntegral`,
  `PaperLib.MeasureTheory.rearrTailIntegral_nonneg`,
  `PaperLib.MeasureTheory.rearrTailIntegral_eq_zero_of_one_le`,
  `PaperLib.MeasureTheory.rearrTailIntegral_one`,
  `PaperLib.MeasureTheory.antitoneOn_rearrTailIntegral`,
  `PaperLib.MeasureTheory.rearrTailIntegral_anti`,
  `PaperLib.MeasureTheory.rearrTailIntegral_congr_ae`,
  `PaperLib.MeasureTheory.Equimeasurable.rearrTailIntegral_eq`,
  `PaperLib.MeasureTheory.MeasurePreserving.rearrTailIntegral_comp`,
  `PaperLib.MeasureTheory.rearrTailIntegral_const`,
  `PaperLib.MeasureTheory.rearrTailIntegral_zero`,
  `PaperLib.MeasureTheory.integral_Ioc_zero_rearr_add_rearrTailIntegral`:
  calculus and invariance of `rearrTailIntegral`.
* `PaperLib.MeasureTheory.two_mul_rearrTailIntegral_half_le_integral`,
  `PaperLib.MeasureTheory.two_mul_rearrTailIntegral_half_eq_integral_iff`:
  half-tail inequality and a.e.-constant equality characterization.
* `PaperLib.MeasureTheory.integrable_mul_of_mem_Icc_ae`,
  `PaperLib.MeasureTheory.integral_mul_le_integral_Ioc_decreasingRearrangement`,
  `PaperLib.MeasureTheory.rearrTailIntegral_sub_le_integral_mul`,
  `PaperLib.MeasureTheory.bathtub_lower_bound`,
  `PaperLib.MeasureTheory.bathtub_upper_bound`,
  `PaperLib.MeasureTheory.bathtub_lower_bound_of_le`,
  `PaperLib.MeasureTheory.bathtub_upper_bound_of_le`:
  general probability-space bathtub bounds.
* `PaperLib.MeasureTheory.integrable_convolution_of_mem_Icc_ae`,
  `PaperLib.MeasureTheory.bathtub_convolution_lower_bound`,
  `PaperLib.MeasureTheory.bathtub_convolution_upper_bound`,
  `PaperLib.MeasureTheory.unitAddCircle_integrable_convolution_of_mem_Icc_ae`,
  `PaperLib.MeasureTheory.unitAddCircle_bathtub_convolution_lower_bound`,
  `PaperLib.MeasureTheory.unitAddCircle_bathtub_convolution_upper_bound`,
  `PaperLib.MeasureTheory.unitAddCircle_bathtub_convolution_symmetric_bounds`,
  `PaperLib.MeasureTheory.unitAddCircle_bathtub_convolution_zero_two_mul_bounds`:
  convolution bathtub bounds on probability groups and `UnitAddCircle`.
* `PaperLib.MeasureTheory.two_mul_rearrTailIntegral_half_const_unitAddCircle`,
  `PaperLib.MeasureTheory.exists_two_mul_rearrTailIntegral_half_lt_integral`,
  `PaperLib.MeasureTheory.exists_bathtub_bounds_sharp`:
  sharpness and attainment witnesses.

## References

* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics **14**, American
  Mathematical Society, Providence, RI, 2001, `doi:10.1090/gsm/014` (Theorem 1.14).
* A. Baernstein II, *Symmetrization in Analysis*, New Mathematical Monographs **36**, Cambridge
  University Press, Cambridge, 2019, `doi:10.1017/9781139020244`.

## Tags

bathtub principle, decreasing rearrangement, rearrangement tail integral, periodic convolution,
probability measure
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

public section

namespace PaperLib.MeasureTheory

/-! ### Rearrangement Tail Integral and Auxiliary Rearrangement Calculus -/

section RearrTailIntegral

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The **rearrangement tail integral** of `f : α → ℝ` with respect to `μ` from threshold `d` to
`1`, defined as
`∫ t in Set.Ioc d 1, (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t).toReal`.
On a probability space with nonnegative integrable `f`, this equals the integral of the smallest
`1 - d` mass fraction of `f`. -/
noncomputable def rearrTailIntegral (μ : Measure α) (f : α → ℝ) (d : ℝ) : ℝ :=
  ∫ t in Ioc d 1, (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t).toReal

/-- Definitional unfolding of `PaperLib.MeasureTheory.rearrTailIntegral`. -/
theorem rearrTailIntegral_def (μ : Measure α) (f : α → ℝ) (d : ℝ) :
    rearrTailIntegral μ f d =
      ∫ t in Ioc d 1, (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t).toReal := by
  unfold rearrTailIntegral
  rfl

/-- For `d ≤ 1`, `rearrTailIntegral μ f d` equals the interval integral `∫ t in d..1, ...`. -/
theorem rearrTailIntegral_eq_intervalIntegral (μ : Measure α) (f : α → ℝ) {d : ℝ} (hd : d ≤ 1) :
    rearrTailIntegral μ f d =
      ∫ t in d..1, (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t).toReal := by
  rw [rearrTailIntegral_def, intervalIntegral.integral_of_le hd]

/-- The rearrangement tail integral is always nonnegative. -/
theorem rearrTailIntegral_nonneg (μ : Measure α) (f : α → ℝ) (d : ℝ) :
    0 ≤ rearrTailIntegral μ f d :=
  setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ ENNReal.toReal_nonneg

/-- For `1 ≤ d`, the interval `Set.Ioc d 1` is empty, so `rearrTailIntegral μ f d = 0`. -/
theorem rearrTailIntegral_eq_zero_of_one_le (μ : Measure α) (f : α → ℝ) {d : ℝ} (hd : 1 ≤ d) :
    rearrTailIntegral μ f d = 0 := by
  rw [rearrTailIntegral_def, Ioc_eq_empty_of_le hd, setIntegral_empty]

/-- At `d = 1`, the rearrangement tail integral vanishes. -/
@[simp, grind =]
theorem rearrTailIntegral_one (μ : Measure α) (f : α → ℝ) :
    rearrTailIntegral μ f 1 = 0 :=
  rearrTailIntegral_eq_zero_of_one_le μ f le_rfl

/-- The rearrangement tail integral depends only on the `μ`-almost everywhere equivalence class of
`f`. -/
theorem rearrTailIntegral_congr_ae {μ : Measure α} {f₁ f₂ : α → ℝ} (h : f₁ =ᵐ[μ] f₂) (d : ℝ) :
    rearrTailIntegral μ f₁ d = rearrTailIntegral μ f₂ d := by
  have hof : (fun x ↦ ENNReal.ofReal (f₁ x)) =ᵐ[μ] (fun x ↦ ENNReal.ofReal (f₂ x)) :=
    h.mono fun x hx ↦ congr_arg ENNReal.ofReal hx
  rw [rearrTailIntegral_def, rearrTailIntegral_def, μ.decreasingRearrangement_congr_ae hof]

/-- Equimeasurable nonnegative functions have identical rearrangement tail integrals. -/
theorem Equimeasurable.rearrTailIntegral_eq {μ : Measure α} {ν : Measure β}
    {f : α → ℝ} {g : β → ℝ}
    (h : Equimeasurable (fun x ↦ ENNReal.ofReal (f x)) μ (fun y ↦ ENNReal.ofReal (g y)) ν)
    (d : ℝ) :
    rearrTailIntegral μ f d = rearrTailIntegral ν g d := by
  rw [rearrTailIntegral_def, rearrTailIntegral_def, h.decreasingRearrangement_eq]

/-- Pulling back a `ν`-almost everywhere measurable function along a measure-preserving map
preserves its rearrangement tail integral. -/
theorem MeasurePreserving.rearrTailIntegral_comp {μ : Measure α} {ν : Measure β}
    {φ : α → β} {f : β → ℝ} (hφ : MeasurePreserving φ μ ν)
    (hf : AEMeasurable f ν) (d : ℝ) :
    rearrTailIntegral μ (f ∘ φ) d = rearrTailIntegral ν f d := by
  have heq : Equimeasurable ((fun y ↦ ENNReal.ofReal (f y)) ∘ φ) μ
      (fun y ↦ ENNReal.ofReal (f y)) ν :=
    hφ.equimeasurable_comp (ENNReal.measurable_ofReal.comp_aemeasurable hf)
  exact Equimeasurable.rearrTailIntegral_eq heq d

private theorem ofReal_le_enorm_real (x : ℝ) : ENNReal.ofReal x ≤ ‖x‖ₑ := by
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self x)

/-- On a probability space, the decreasing rearrangement vanishes for all `t ≥ 1`. -/
private theorem decreasingRearrangement_eq_zero_of_one_le {μ : Measure α}
    [IsProbabilityMeasure μ] (f : α → ℝ≥0∞) {t : ℝ} (ht : 1 ≤ t) :
    μ.decreasingRearrangement f t = 0 := by
  rw [← nonpos_iff_eq_zero, μ.decreasingRearrangement_le_iff]
  calc μ {y | 0 < f y} ≤ μ univ := measure_mono (subset_univ _)
    _ = 1 := measure_univ
    _ = ENNReal.ofReal 1 := by simp
    _ ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal ht

/-- On a probability space, the lintegral of `f*` over `(0, 1]` equals the lintegral of `f`. -/
private theorem lintegral_Ioc_zero_one_decreasingRearrangement {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ t in Ioc 0 1, μ.decreasingRearrangement f t = ∫⁻ x, f x ∂μ := by
  have htail : ∫⁻ t in Ioi (1 : ℝ), μ.decreasingRearrangement f t = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0)
      fun t (ht : 1 < t) ↦ decreasingRearrangement_eq_zero_of_one_le f ht.le, lintegral_zero]
  rw [← μ.lintegral_decreasingRearrangement hf, ← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl), htail, add_zero]

/-- For an integrable function `f : α → ℝ`, `f*` is finite at every `t > 0`. -/
private theorem decreasingRearrangement_ofReal_lt_top {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) {t : ℝ} (ht : 0 < t) :
    μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t < ⊤ := by
  have hae : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf.aemeasurable
  have hle : ENNReal.ofReal t * μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t ≤
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
    calc ENNReal.ofReal t * μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t
        = ∫⁻ _ in Ioc 0 t, μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
      _ ≤ ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) s :=
          setLIntegral_mono (μ.measurable_decreasingRearrangement _)
            fun s hs ↦ μ.antitone_decreasingRearrangement _ hs.2
      _ ≤ ∫⁻ s in Ioi 0, μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) s :=
          lintegral_mono_set Ioc_subset_Ioi_self
      _ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ :=
          μ.lintegral_decreasingRearrangement hae
  have hfin : ∫⁻ x, ENNReal.ofReal (f x) ∂μ < ⊤ :=
    (lintegral_mono fun x ↦ ofReal_le_enorm_real (f x)).trans_lt hf.hasFiniteIntegral
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 ht).ne'] at hle
  exact (hle.trans_lt hfin).false

/-- On any measure space, for `f` integrable,
`t ↦ (μ.decreasingRearrangement (ofReal ∘ f) t).toReal` is integrable on `Set.Ioi 0`. -/
private theorem integrableOn_toReal_decreasingRearrangement {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) :
    IntegrableOn (fun t ↦ (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t).toReal)
      (Ioi 0) volume := by
  have hae : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf.aemeasurable
  have hmeas : Measurable (fun t ↦
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t).toReal) :=
    (μ.measurable_decreasingRearrangement _).ennreal_toReal
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle : ∀ t, ‖(μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t).toReal‖ₑ ≤
      μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t := by
    intro t
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  refine (lintegral_mono hle).trans_lt ?_
  rw [μ.lintegral_decreasingRearrangement hae]
  exact (lintegral_mono fun x ↦ ofReal_le_enorm_real (f x)).trans_lt hf.hasFiniteIntegral

/-- For an integrable function `f : α → ℝ` and any measurable `s ⊆ Set.Ioi 0`, the Bochner integral
of `(f* t).toReal` over `s` equals `(∫⁻ t in s, f* t).toReal`. -/
private theorem integral_toReal_decreasingRearrangement_eq_toReal_lintegral {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) {s : Set ℝ} (hms : MeasurableSet s) (hs : s ⊆ Ioi 0) :
    ∫ t in s, (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t).toReal =
      (∫⁻ t in s, μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t).toReal := by
  have hae : ∀ᵐ t ∂volume.restrict s,
      μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t < ⊤ :=
    ae_restrict_of_forall_mem hms fun t ht ↦ decreasingRearrangement_ofReal_lt_top hf (hs ht)
  exact integral_toReal (μ.measurable_decreasingRearrangement _).aemeasurable hae

/-- For integrable `f`, `rearrTailIntegral μ f` is antitone on `[0, ∞)`. -/
theorem antitoneOn_rearrTailIntegral {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ) :
    AntitoneOn (rearrTailIntegral μ f) (Ici 0) := by
  intro d₁ hd₁ d₂ _ h12
  rw [rearrTailIntegral_def, rearrTailIntegral_def]
  exact setIntegral_mono_set
    ((integrableOn_toReal_decreasingRearrangement hf).mono_set
      (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hd₁)))
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (Eventually.of_forall (Ioc_subset_Ioc_left h12))

/-- For `0 ≤ d₁ ≤ d₂` and integrable `f`,
`rearrTailIntegral μ f d₂ ≤ rearrTailIntegral μ f d₁`. -/
theorem rearrTailIntegral_anti {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ)
    {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (h12 : d₁ ≤ d₂) :
    rearrTailIntegral μ f d₂ ≤ rearrTailIntegral μ f d₁ :=
  antitoneOn_rearrTailIntegral hf hd₁ (hd₁.trans h12) h12

/-- For a nonnegative integrable function `f` on a probability space `(α, μ)`, the full
rearrangement tail integral at `d = 0` equals `∫ x, f x ∂μ`. -/
theorem rearrTailIntegral_zero {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Integrable f μ) (hf0 : 0 ≤ᵐ[μ] f) :
    rearrTailIntegral μ f 0 = ∫ x, f x ∂μ := by
  have hae : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf.aemeasurable
  rw [rearrTailIntegral_def,
    integral_toReal_decreasingRearrangement_eq_toReal_lintegral hf measurableSet_Ioc
      Ioc_subset_Ioi_self,
    lintegral_Ioc_zero_one_decreasingRearrangement hae,
    ← integral_eq_lintegral_of_nonneg_ae hf0 hf.aestronglyMeasurable]

/-- On a probability space, the decreasing rearrangement of a constant `c : ℝ≥0∞` equals `c` on
`(-∞, 1)` and `0` on `[1, ∞)`. -/
private theorem decreasingRearrangement_const_prob {μ : Measure α} [IsProbabilityMeasure μ]
    (c : ℝ≥0∞) (t : ℝ) :
    μ.decreasingRearrangement (fun _ ↦ c) t = if ENNReal.ofReal t < 1 then c else 0 := by
  have hfun : (fun _ : α ↦ c) = (univ : Set α).indicator (fun _ ↦ c) := by
    ext x
    simp
  rw [hfun, μ.decreasingRearrangement_indicator univ c t, measure_univ]

/-- On a probability space, the rearrangement tail integral of a nonnegative constant `C` at
`d ∈ [0, 1]` equals `(1 - d) * C`. -/
theorem rearrTailIntegral_const {μ : Measure α} [IsProbabilityMeasure μ]
    {C : ℝ} (hC : 0 ≤ C) {d : ℝ} (hd1 : d ≤ 1) :
    rearrTailIntegral μ (fun _ ↦ C) d = (1 - d) * C := by
  rw [rearrTailIntegral_def, integral_Ioc_eq_integral_Ioo]
  have hcongr : EqOn
      (fun t ↦ (μ.decreasingRearrangement (fun _ : α ↦ ENNReal.ofReal C) t).toReal)
      (fun _ ↦ C) (Ioo d 1) := by
    intro t ht
    dsimp only
    rw [decreasingRearrangement_const_prob,
      ite_eq_left (ENNReal.ofReal_lt_one.2 ht.2), ENNReal.toReal_ofReal hC]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, Real.volume_real_Ioo_of_le
    hd1, smul_eq_mul]

/-- On a probability space, for nonnegative integrable `f` and `d ∈ [0, 1]`, splitting `(0, 1]` at
`d` expresses `∫ x, f x ∂μ` as the sum of the initial integral over `(0, d]` and the tail integral
`rearrTailIntegral μ f d`. -/
theorem integral_Ioc_zero_rearr_add_rearrTailIntegral {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Integrable f μ) (hf0 : 0 ≤ᵐ[μ] f) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    (∫ t in Ioc 0 d, (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t).toReal) +
      rearrTailIntegral μ f d = ∫ x, f x ∂μ := by
  rw [rearrTailIntegral_def, ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc
    ((integrableOn_toReal_decreasingRearrangement hf).mono_set Ioc_subset_Ioi_self)
    ((integrableOn_toReal_decreasingRearrangement hf).mono_set
      (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hd0))),
    Ioc_union_Ioc_eq_Ioc hd0 hd1]
  exact rearrTailIntegral_zero hf hf0

/-! ### Half-Tail Inequality and Constant-Function Characterization -/

private theorem setIntegral_const_Ioc_half_one (κ : ℝ) :
    ∫ _ : ℝ in Ioc (1 / 2 : ℝ) 1, κ = (1 / 2) * κ := by
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul]
  ring

private theorem setIntegral_const_Ioc_zero_half (κ : ℝ) :
    ∫ _ : ℝ in Ioc (0 : ℝ) (1 / 2), κ = (1 / 2) * κ := by
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul]
  ring

private theorem rearrTailIntegral_half_le_half_mul {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) :
    rearrTailIntegral μ f (1 / 2) ≤
      (1 / 2) * (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) (1 / 2)).toReal := by
  set κ : ℝ := (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) (1 / 2)).toReal
  have hFint : IntegrableOn
      (fun t ↦ (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t).toReal)
      (Ioi 0) volume :=
    integrableOn_toReal_decreasingRearrangement hf
  rw [rearrTailIntegral_def]
  calc ∫ t in Ioc (1 / 2) 1,
          (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t).toReal
      ≤ ∫ _ : ℝ in Ioc (1 / 2 : ℝ) 1, κ := by
        refine setIntegral_mono_on
          (hFint.mono_set (Ioc_subset_Ioi_self.trans
            (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2))))
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t ht ↦ ?_
        exact ENNReal.toReal_mono
          (decreasingRearrangement_ofReal_lt_top hf (by norm_num)).ne
          (μ.antitone_decreasingRearrangement _ ht.1.le)
    _ = (1 / 2) * κ := setIntegral_const_Ioc_half_one κ

private theorem half_mul_le_integral_Ioc_half_rearr {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) :
    (1 / 2) * (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) (1 / 2)).toReal ≤
      ∫ t in Ioc 0 (1 / 2),
        (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t).toReal := by
  set κ : ℝ := (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) (1 / 2)).toReal
  have hFint : IntegrableOn
      (fun t ↦ (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t).toReal)
      (Ioi 0) volume :=
    integrableOn_toReal_decreasingRearrangement hf
  calc (1 / 2) * κ
      = ∫ _ : ℝ in Ioc (0 : ℝ) (1 / 2), κ := (setIntegral_const_Ioc_zero_half κ).symm
    _ ≤ ∫ t in Ioc 0 (1 / 2),
          (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t).toReal := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (hFint.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht ↦ ?_
        exact ENNReal.toReal_mono
          (decreasingRearrangement_ofReal_lt_top hf ht.1).ne
          (μ.antitone_decreasingRearrangement _ ht.2)

/-- On a probability space, the decreasing rearrangement tail integral over `(1/2, 1]` satisfies
`2 * rearrTailIntegral μ f (1 / 2) ≤ ∫ x, f x ∂μ` for every nonnegative integrable `f`. -/
theorem two_mul_rearrTailIntegral_half_le_integral {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Integrable f μ) (hf0 : 0 ≤ᵐ[μ] f) :
    2 * rearrTailIntegral μ f (1 / 2) ≤ ∫ x, f x ∂μ := by
  have hsplit := integral_Ioc_zero_rearr_add_rearrTailIntegral hf hf0 (d := 1 / 2)
    (by norm_num) (by norm_num)
  have hle : rearrTailIntegral μ f (1 / 2) ≤
      ∫ t in Ioc 0 (1 / 2), (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t).toReal :=
    (rearrTailIntegral_half_le_half_mul hf).trans (half_mul_le_integral_Ioc_half_rearr hf)
  linarith

/-- On a probability space, if a nonnegative measurable function `f : α → ℝ` has constant decreasing
rearrangement `f* t = c` (with `c < ⊤`) for all `t ∈ (0, 1)`, then `f =ᵐ[μ] fun _ ↦ c.toReal`. -/
private theorem ae_eq_const_of_decreasingRearrangement_eqOn_Ioo {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : AEMeasurable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    {c : ℝ≥0∞} (hc : c < ⊤)
    (heq : ∀ t ∈ Ioo (0 : ℝ) 1, μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t = c) :
    f =ᵐ[μ] fun _ ↦ c.toReal := by
  -- Step 1: `{c < ofReal ∘ f}` has measure zero by equimeasurability with `f*`.
  have hsuper : μ {x | c < ENNReal.ofReal (f x)} = 0 := by
    rw [← μ.volume_restrict_setOf_lt_decreasingRearrangement _ c]
    have hnull : {t : ℝ | c < μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t} ∩
        Ioi 0 ⊆ ∅ := by
      intro t ht
      rcases lt_or_ge t 1 with ht1 | ht1
      · have hlt : c < c := heq t ⟨ht.2, ht1⟩ ▸ ht.1
        exact (lt_irrefl c hlt).elim
      · have htc := decreasingRearrangement_eq_zero_of_one_le (μ := μ)
          (fun x ↦ ENNReal.ofReal (f x)) ht1
        have hlt : c < 0 := htc ▸ ht.1
        exact (not_lt_bot hlt).elim
    rw [Measure.restrict_apply
      (measurableSet_lt measurable_const (μ.measurable_decreasingRearrangement _))]
    exact measure_mono_null hnull measure_empty
  -- Step 2: Every strict sublevel `{b < ofReal ∘ f}` (`b < c`) has full measure `1`.
  have hsub : ∀ b < c, μ {x | b < ENNReal.ofReal (f x)} = 1 := by
    intro b hb
    rw [← μ.volume_restrict_setOf_lt_decreasingRearrangement _ b]
    have hset : {t : ℝ | b < μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t} ∩
        Ioi 0 = Ioo 0 1 := by
      ext t
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
      constructor
      · rintro ⟨hlt, ht0⟩
        refine ⟨ht0, ?_⟩
        by_contra hge
        push Not at hge
        have htc := decreasingRearrangement_eq_zero_of_one_le (μ := μ)
          (fun x ↦ ENNReal.ofReal (f x)) hge
        rw [htc] at hlt
        exact not_lt_bot hlt
      · rintro ⟨ht0, ht1⟩
        exact ⟨(heq t ⟨ht0, ht1⟩).symm ▸ hb, ht0⟩
    rw [Measure.restrict_apply
      (measurableSet_lt measurable_const (μ.measurable_decreasingRearrangement _)),
      hset, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
  -- Step 3: Sandwich `ENNReal.ofReal (f x)` between `c` from above and `c - 1/(n+1)` from below.
  have hle_ae : ∀ᵐ x ∂μ, ENNReal.ofReal (f x) ≤ c :=
    (measure_eq_zero_iff_ae_notMem.1 hsuper).mono fun x hx ↦ not_lt.1 hx
  have hge_ae : ∀ᵐ x ∂μ, c ≤ ENNReal.ofReal (f x) := by
    rcases eq_or_ne c 0 with rfl | hc0
    · exact Eventually.of_forall fun _ ↦ zero_le
    · have hpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hc.ne
      have hof_ae : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) μ :=
        ENNReal.measurable_ofReal.comp_aemeasurable hf
      have hseq : ∀ n : ℕ, ∀ᵐ x ∂μ,
          ENNReal.ofReal (c.toReal - 1 / ((n : ℝ) + 1)) < ENNReal.ofReal (f x) := by
        intro n
        set b : ℝ≥0∞ := ENNReal.ofReal (c.toReal - 1 / ((n : ℝ) + 1))
        have hblt : b < c := by
          change ENNReal.ofReal (c.toReal - 1 / ((n : ℝ) + 1)) < c
          calc ENNReal.ofReal (c.toReal - 1 / ((n : ℝ) + 1))
              < ENNReal.ofReal c.toReal := by
                refine (ENNReal.ofReal_lt_ofReal_iff hpos).2 ?_
                have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                linarith
            _ = c := ENNReal.ofReal_toReal hc.ne
        have hcompl : μ {x | b < ENNReal.ofReal (f x)}ᶜ = 0 := by
          have hm : μ {x | b < ENNReal.ofReal (f x)} = 1 := hsub b hblt
          have hnm : NullMeasurableSet {x | b < ENNReal.ofReal (f x)} μ :=
            hof_ae.nullMeasurable measurableSet_Ioi
          rw [measure_compl₀ hnm (measure_ne_top _ _), measure_univ, hm, tsub_self]
        exact (measure_eq_zero_iff_ae_notMem.1 hcompl).mono fun x hx ↦ by
          simpa only [mem_compl_iff, mem_ofPred_eq, not_not] using hx
      refine (ae_all_iff.2 hseq).mono fun x hx ↦ ?_
      rw [← ENNReal.ofReal_toReal hc.ne]
      refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have hlt' : c.toReal - 1 / ((n : ℝ) + 1) < f x :=
        (ENNReal.ofReal_lt_ofReal_iff'.1 (hx n)).1
      linarith
  filter_upwards [hf0, hle_ae, hge_ae] with x hx0 hle hge
  rw [← ENNReal.toReal_ofReal hx0, le_antisymm hle hge]

/-- **Equality characterization for the half-tail inequality.** For a nonnegative integrable
function `f` on a probability space `(α, μ)`, `2 * rearrTailIntegral μ f (1 / 2) = ∫ x, f x ∂μ`
if and only if `f` is `μ`-almost everywhere constant. -/
theorem two_mul_rearrTailIntegral_half_eq_integral_iff {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Integrable f μ) (hf0 : 0 ≤ᵐ[μ] f) :
    2 * rearrTailIntegral μ f (1 / 2) = ∫ x, f x ∂μ ↔ ∃ C : ℝ, f =ᵐ[μ] fun _ ↦ C := by
  constructor
  · intro heq
    -- Step 1: Squeeze both `∫_{1/2}^1 F` and `∫_0^{1/2} F` to `(1/2) * κ` (`κ = (f*(1/2)).toReal`).
    set F : ℝ → ℝ := fun t ↦
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t).toReal
    set c : ℝ≥0∞ := μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) (1 / 2)
    have hc_lt : c < ⊤ := decreasingRearrangement_ofReal_lt_top hf (by norm_num)
    set κ : ℝ := c.toReal
    have hFint : IntegrableOn F (Ioi 0) volume := integrableOn_toReal_decreasingRearrangement hf
    have hsplit := integral_Ioc_zero_rearr_add_rearrTailIntegral hf hf0 (d := 1 / 2)
      (by norm_num) (by norm_num)
    have htail_le : rearrTailIntegral μ f (1 / 2) ≤ (1 / 2) * κ :=
      rearrTailIntegral_half_le_half_mul hf
    have hhead_ge : (1 / 2) * κ ≤ ∫ t in Ioc 0 (1 / 2), F t :=
      half_mul_le_integral_Ioc_half_rearr hf
    have htail_eq : ∫ t in Ioc (1 / 2) 1, F t = ∫ _ : ℝ in Ioc (1 / 2 : ℝ) 1, κ := by
      rw [setIntegral_const_Ioc_half_one, ← rearrTailIntegral_def]
      linarith
    have hhead_eq : ∫ t in Ioc 0 (1 / 2), F t = ∫ _ : ℝ in Ioc (0 : ℝ) (1 / 2), κ := by
      rw [setIntegral_const_Ioc_zero_half]
      linarith
    -- Step 2: Deduce `F = κ` a.e. on `(0, 1/2]` and `(1/2, 1]` from ordered integral equality.
    have htail_int : IntegrableOn F (Ioc (1 / 2) 1) volume :=
      hFint.mono_set (Ioc_subset_Ioi_self.trans
        (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2)))
    have hhead_int : IntegrableOn F (Ioc 0 (1 / 2)) volume :=
      hFint.mono_set Ioc_subset_Ioi_self
    have hconst_tail : IntegrableOn (fun _ : ℝ ↦ κ) (Ioc (1 / 2) 1) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hconst_head : IntegrableOn (fun _ : ℝ ↦ κ) (Ioc 0 (1 / 2)) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have htail_ae : (fun t ↦ κ - F t) =ᵐ[volume.restrict (Ioc (1 / 2) 1)] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ (hconst_tail.sub htail_int)).1 ?_
      · exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
          sub_nonneg.2 (ENNReal.toReal_mono hc_lt.ne
            (μ.antitone_decreasingRearrangement _ ht.1.le))
      · change ∫ t in Ioc (1 / 2) 1, (κ - F t) = 0
        rw [integral_sub hconst_tail htail_int, htail_eq, sub_self]
    have hhead_ae : (fun t ↦ F t - κ) =ᵐ[volume.restrict (Ioc 0 (1 / 2))] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ (hhead_int.sub hconst_head)).1 ?_
      · exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
          sub_nonneg.2 (ENNReal.toReal_mono (decreasingRearrangement_ofReal_lt_top hf ht.1).ne
            (μ.antitone_decreasingRearrangement _ ht.2))
      · change ∫ t in Ioc 0 (1 / 2), (F t - κ) = 0
        rw [integral_sub hhead_int hconst_head, hhead_eq, sub_self]
    -- Step 3: Antotonicity upgrades a.e. equality on `(0, 1)` to pointwise constancy on `(0, 1)`.
    have hconst_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1,
        μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t = c := by
      intro t ht
      rcases le_or_gt t (1 / 2) with ht1 | ht1
      · refine le_antisymm ?_ (μ.antitone_decreasingRearrangement _ ht1)
        by_contra hgt
        push Not at hgt
        have hsub_ioc : Ioo 0 t ⊆ Ioc 0 (1 / 2) := fun s hs ↦ ⟨hs.1, hs.2.le.trans ht1⟩
        have hpos_meas : (volume.restrict (Ioc 0 (1 / 2))) (Ioo 0 t) ≠ 0 := by
          rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 hsub_ioc,
            Real.volume_Ioo, sub_zero]
          exact (ENNReal.ofReal_pos.2 ht.1).ne'
        have hzero_meas : (volume.restrict (Ioc 0 (1 / 2))) (Ioo 0 t) = 0 := by
          refine measure_mono_null (fun s hs ↦ ?_) hhead_ae
          have hlt_s : c < μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) s :=
            hgt.trans_le (μ.antitone_decreasingRearrangement _ hs.2.le)
          have hFs : κ < F s := ENNReal.toReal_strict_mono
            (decreasingRearrangement_ofReal_lt_top hf hs.1).ne hlt_s
          exact sub_ne_zero.2 hFs.ne'
        exact hpos_meas hzero_meas
      · refine le_antisymm (μ.antitone_decreasingRearrangement _ ht1.le) ?_
        by_contra hlt
        push Not at hlt
        have hsub_ioc : Ioo t 1 ⊆ Ioc (1 / 2) 1 := fun s hs ↦ ⟨ht1.trans hs.1, hs.2.le⟩
        have hpos_meas : (volume.restrict (Ioc (1 / 2) 1)) (Ioo t 1) ≠ 0 := by
          rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 hsub_ioc,
            Real.volume_Ioo]
          exact (ENNReal.ofReal_pos.2 (sub_pos.2 ht.2)).ne'
        have hzero_meas : (volume.restrict (Ioc (1 / 2) 1)) (Ioo t 1) = 0 := by
          refine measure_mono_null (fun s hs ↦ ?_) htail_ae
          have hlt_s : μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) s < c :=
            (μ.antitone_decreasingRearrangement _ hs.1.le).trans_lt hlt
          have hFs : F s < κ := ENNReal.toReal_strict_mono hc_lt.ne hlt_s
          exact sub_ne_zero.2 hFs.ne'
        exact hpos_meas hzero_meas
    exact ⟨κ, ae_eq_const_of_decreasingRearrangement_eqOn_Ioo hf.aemeasurable hf0 hc_lt hconst_Ioo⟩
  · rintro ⟨C, hC⟩
    have hC0 : 0 ≤ C := by
      have hae : ∀ᵐ _ ∂μ, (0 : ℝ) ≤ C := by
        filter_upwards [hf0, hC] with x hx0 hxC
        exact hxC ▸ hx0
      rcases hae.exists with ⟨_, h⟩
      exact h
    rw [rearrTailIntegral_congr_ae hC, rearrTailIntegral_const hC0 (by norm_num),
      integral_congr_ae hC, integral_const, probReal_univ, one_smul]
    ring

end RearrTailIntegral

/-! ### General Probability-Space Bathtub Bounds -/

section BathtubGeneral

variable {α : Type*} [MeasurableSpace α]

private theorem abs_le_max_abs_of_mem_Icc {a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    |x| ≤ max |a| |b| :=
  abs_le.2 ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le a).trans hax),
    hxb.trans ((le_abs_self b).trans (le_max_right _ _))⟩

private theorem integrable_of_mem_Icc_ae {μ : Measure α} [IsProbabilityMeasure μ]
    {g : α → ℝ} (hg : AEStronglyMeasurable g μ) {a b : ℝ}
    (hgb : ∀ᵐ x ∂μ, a ≤ g x ∧ g x ≤ b) :
    Integrable g μ := by
  refine Integrable.of_bound hg (max |a| |b|) ?_
  filter_upwards [hgb] with x ⟨hax, hxb⟩
  rw [Real.norm_eq_abs]
  exact abs_le_max_abs_of_mem_Icc hax hxb

private theorem integral_mem_Icc_zero_one_bounds {μ : Measure α} [IsProbabilityMeasure μ]
    {h : α → ℝ} (hh : AEStronglyMeasurable h μ)
    (hhb : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ 1) :
    Integrable h μ ∧ 0 ≤ ∫ x, h x ∂μ ∧ ∫ x, h x ∂μ ≤ 1 := by
  have hint : Integrable h μ := by
    refine Integrable.of_bound hh 1 ?_
    filter_upwards [hhb] with x ⟨hx0, hx1⟩
    rwa [Real.norm_eq_abs, abs_of_nonneg hx0]
  have hnonneg : 0 ≤ ∫ x, h x ∂μ := integral_nonneg_of_ae (hhb.mono fun _ hx ↦ hx.1)
  have hle : ∫ x, h x ∂μ ≤ 1 := by
    calc ∫ x, h x ∂μ ≤ ∫ _ : α, (1 : ℝ) ∂μ :=
          integral_mono_ae hint (integrable_const 1) (hhb.mono fun _ hx ↦ hx.2)
      _ = 1 := by simp
  exact ⟨hint, hnonneg, hle⟩

/-- If `f : α → ℝ` is integrable and `g : α → ℝ` is `μ`-a.e. strongly measurable with
`a ≤ g x ≤ b` for `μ`-a.e. `x`, then `x ↦ f x * g x` is integrable. -/
theorem integrable_mul_of_mem_Icc_ae {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : AEStronglyMeasurable g μ)
    {a b : ℝ} (hgb : ∀ᵐ x ∂μ, a ≤ g x ∧ g x ≤ b) :
    Integrable (fun x ↦ f x * g x) μ := by
  refine Integrable.mono' (hf.norm.const_mul (max |a| |b|)) (hf.aestronglyMeasurable.mul hg) ?_
  filter_upwards [hgb] with x ⟨hax, hxb⟩
  rw [Real.norm_eq_abs, abs_mul, mul_comm (max |a| |b|), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_le_max_abs_of_mem_Icc hax hxb) (abs_nonneg (f x))

/-- **Bathtub upper bound for `[0, 1]`-valued weights.** On a probability space `(α, μ)`, if
`f : α → ℝ` is integrable, and `h : α → ℝ` is `μ`-a.e. strongly measurable with `0 ≤ h x ≤ 1` for
`μ`-a.e. `x` and `∫ x, h x ∂μ = d`, then
`∫ x, f x * h x ∂μ ≤`
`∫ t in Set.Ioc 0 d, (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t).toReal`. -/
theorem integral_mul_le_integral_Ioc_decreasingRearrangement {μ : Measure α}
    [IsProbabilityMeasure μ] {f h : α → ℝ}
    (hf : Integrable f μ)
    (hh : AEStronglyMeasurable h μ) (hhb : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ 1)
    {d : ℝ} (hd : ∫ x, h x ∂μ = d) :
    ∫ x, f x * h x ∂μ ≤
      ∫ t in Ioc 0 d, (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t).toReal := by
  obtain ⟨hint_h, hnonneg_h, _⟩ := integral_mem_Icc_zero_one_bounds hh hhb
  have hd0 : 0 ≤ d := hd ▸ hnonneg_h
  have hint_fh : Integrable (fun x ↦ f x * h x) μ :=
    integrable_mul_of_mem_Icc_ae hf hh hhb
  rcases eq_or_lt_of_le hd0 with rfl | hdpos
  · -- When `d = 0`, `h = 0` a.e., so both sides vanish.
    have hh0 : h =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hhb.mono fun _ hx ↦ hx.1) hint_h).1 hd
    have hfh0 : (fun x ↦ f x * h x) =ᵐ[μ] (fun _ ↦ (0 : ℝ)) :=
      hh0.mono fun x hx ↦ by simp [hx]
    rw [integral_congr_ae hfh0, integral_zero, Ioc_self, setIntegral_empty]
  · -- For `d > 0`, let `κ = (f* d).toReal` and use Peetre's level-truncation identity.
    set c : ℝ≥0∞ := μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) d
    have hc_lt : c < ⊤ := decreasingRearrangement_ofReal_lt_top hf hdpos
    set κ : ℝ := c.toReal
    have hκ0 : 0 ≤ κ := ENNReal.toReal_nonneg
    have hpos_int : Integrable (fun x ↦ max (f x - κ) 0) μ :=
      (hf.sub (integrable_const κ)).sup (integrable_const 0)
    -- Step 1: Pointwise a.e. inequality `f x * h x ≤ max (f x - κ) 0 + κ * h x`.
    have hpt : (fun x ↦ f x * h x) ≤ᵐ[μ] (fun x ↦ max (f x - κ) 0 + κ * h x) := by
      filter_upwards [hhb] with x ⟨hx0, hx1⟩
      have h1 : (f x - κ) * h x ≤ max (f x - κ) 0 := by
        rcases le_total (f x - κ) 0 with hneg | hnonneg
        · calc (f x - κ) * h x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hx0
            _ ≤ max (f x - κ) 0 := le_max_right _ _
        · calc (f x - κ) * h x ≤ (f x - κ) * 1 := by gcongr
            _ = f x - κ := mul_one _
            _ ≤ max (f x - κ) 0 := le_max_left _ _
      linarith
    -- Step 2: Integrate the pointwise inequality.
    have hstep2 : ∫ x, f x * h x ∂μ ≤ (∫ x, max (f x - κ) 0 ∂μ) + d * κ := by
      calc ∫ x, f x * h x ∂μ
          ≤ ∫ x, (max (f x - κ) 0 + κ * h x) ∂μ :=
            integral_mono_ae hint_fh (hpos_int.add (hint_h.const_mul κ)) hpt
        _ = (∫ x, max (f x - κ) 0 ∂μ) + κ * ∫ x, h x ∂μ := by
            rw [integral_add hpos_int (hint_h.const_mul κ), integral_const_mul]
        _ = (∫ x, max (f x - κ) 0 ∂μ) + d * κ := by
            rw [hd, mul_comm]
    -- Step 3: Identify the RHS with `∫ t in Ioc 0 d, (f* t).toReal` via `TauCeti`.
    have hlhs_fin : ∫⁻ x, (ENNReal.ofReal (f x) - c) ∂μ ≠ ⊤ := by
      have hle : ∫⁻ x, (ENNReal.ofReal (f x) - c) ∂μ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ :=
        lintegral_mono fun x ↦ tsub_le_self.trans (ofReal_le_enorm_real (f x))
      exact (hle.trans_lt hf.hasFiniteIntegral).ne
    have hdk_fin : ENNReal.ofReal d * c ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc_lt.ne
    have hpos_meas : AEStronglyMeasurable (fun x ↦ max (f x - κ) 0) μ :=
      hpos_int.aestronglyMeasurable
    have hsub_eq : (∫ x, max (f x - κ) 0 ∂μ) =
        (∫⁻ x, (ENNReal.ofReal (f x) - c) ∂μ).toReal := by
      have hnonneg_pos : 0 ≤ᵐ[μ] (fun x ↦ max (f x - κ) 0) :=
        Eventually.of_forall fun _ ↦ le_max_right _ _
      rw [integral_eq_lintegral_of_nonneg_ae hnonneg_pos hpos_meas]
      congr 1
      refine lintegral_congr fun x ↦ ?_
      rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le,
        ENNReal.ofReal_sub _ hκ0, ENNReal.ofReal_toReal hc_lt.ne]
    have hae_of : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) μ :=
      ENNReal.measurable_ofReal.comp_aemeasurable hf.aemeasurable
    have hpeetre := μ.lintegral_decreasingRearrangement_eq_lintegral_sub hae_of d
    have hrhs_eq :
        (∫ t in Ioc 0 d, (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t).toReal) =
          (∫ x, max (f x - κ) 0 ∂μ) + d * κ := by
      rw [integral_toReal_decreasingRearrangement_eq_toReal_lintegral hf measurableSet_Ioc
        Ioc_subset_Ioi_self, hpeetre, ENNReal.toReal_add hlhs_fin hdk_fin, hsub_eq,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hd0]
    exact hstep2.trans_eq hrhs_eq.symm

/-- **Bathtub lower bound for `[0, 1]`-valued weights.** On a probability space `(α, μ)`, if
`f : α → ℝ` is integrable with `0 ≤ᵐ[μ] f`, and `h : α → ℝ` is `μ`-a.e. strongly measurable with
`0 ≤ h x ≤ 1` for `μ`-a.e. `x` and `∫ x, h x ∂μ = d`, then
`rearrTailIntegral μ f (1 - d) ≤ ∫ x, f x * h x ∂μ`. -/
theorem rearrTailIntegral_sub_le_integral_mul {μ : Measure α} [IsProbabilityMeasure μ]
    {f h : α → ℝ} (hf : Integrable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (hh : AEStronglyMeasurable h μ) (hhb : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ 1)
    {d : ℝ} (hd : ∫ x, h x ∂μ = d) :
    rearrTailIntegral μ f (1 - d) ≤ ∫ x, f x * h x ∂μ := by
  obtain ⟨hint_h, _, hle_h⟩ := integral_mem_Icc_zero_one_bounds hh hhb
  have hd1 : d ≤ 1 := hd ▸ hle_h
  have h1m_meas : AEStronglyMeasurable (fun x ↦ 1 - h x) μ :=
    aestronglyMeasurable_const.sub hh
  have h1m_bdd : ∀ᵐ x ∂μ, 0 ≤ 1 - h x ∧ 1 - h x ≤ 1 :=
    hhb.mono fun _ hx ↦ ⟨by linarith, by linarith⟩
  have h1m_int : ∫ x, (1 - h x) ∂μ = 1 - d := by
    rw [integral_sub (integrable_const 1) hint_h, integral_const, probReal_univ, one_smul, hd]
  have hupper :=
    integral_mul_le_integral_Ioc_decreasingRearrangement hf h1m_meas h1m_bdd h1m_int
  have hint_fh : Integrable (fun x ↦ f x * h x) μ :=
    integrable_mul_of_mem_Icc_ae hf hh hhb
  have hsub_int : ∫ x, f x * (1 - h x) ∂μ = (∫ x, f x ∂μ) - ∫ x, f x * h x ∂μ := by
    have hfun : (fun x ↦ f x * (1 - h x)) = fun x ↦ f x - f x * h x := by
      ext x; ring
    rw [hfun, integral_sub hf hint_fh]
  have hsplit := integral_Ioc_zero_rearr_add_rearrTailIntegral hf hf0 (sub_nonneg.2 hd1)
    (by linarith)
  linarith

/-- Helper lemma computing the normalized `[0, 1]` weight `h = (g - a) / (b - a)` and its
integrability, measurability, bounds, mean, and affine decomposition of `f * g`. -/
private theorem affine_rescale_weight_aux {μ : Measure α} [IsProbabilityMeasure μ]
    {f g : α → ℝ} (hf : Integrable f μ) (hg : AEStronglyMeasurable g μ)
    {a b c : ℝ} (hab : a < b) (hgb : ∀ᵐ x ∂μ, a ≤ g x ∧ g x ≤ b) (hgc : ∫ x, g x ∂μ = c) :
    let h : α → ℝ := fun x ↦ (g x - a) / (b - a)
    AEStronglyMeasurable h μ ∧ (∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ 1) ∧
      (∫ x, h x ∂μ = (c - a) / (b - a)) ∧
      (∫ x, f x * g x ∂μ = a * (∫ x, f x ∂μ) + (b - a) * (∫ x, f x * h x ∂μ)) := by
  have hba : 0 < b - a := sub_pos.2 hab
  set h : α → ℝ := fun x ↦ (g x - a) / (b - a)
  have hh_meas : AEStronglyMeasurable h μ := by
    have hfun : h = fun x ↦ (b - a)⁻¹ * (g x - a) := by
      ext x; simp only [h, div_eq_inv_mul]
    rw [hfun]
    exact (hg.sub aestronglyMeasurable_const).const_mul (b - a)⁻¹
  have hh_bdd : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ 1 := by
    filter_upwards [hgb] with x ⟨hax, hxb⟩
    exact ⟨div_nonneg (sub_nonneg.2 hax) hba.le,
      (div_le_one hba).2 (sub_le_sub_right hxb a)⟩
  have hint_g : Integrable g μ := integrable_of_mem_Icc_ae hg hgb
  have hh_int : ∫ x, h x ∂μ = (c - a) / (b - a) := by
    simp only [h, integral_div]
    rw [integral_sub hint_g (integrable_const a), hgc, integral_const, probReal_univ, one_smul]
  have hint_fh : Integrable (fun x ↦ f x * h x) μ :=
    integrable_mul_of_mem_Icc_ae hf hh_meas hh_bdd
  have hfg_int : ∫ x, f x * g x ∂μ = a * (∫ x, f x ∂μ) + (b - a) * (∫ x, f x * h x ∂μ) := by
    have hfg_eq : (fun x ↦ f x * g x) = fun x ↦ a * f x + (b - a) * (f x * h x) := by
      ext x
      simp only [h]
      field_simp [hba.ne']
      ring
    rw [hfg_eq, integral_add (hf.const_mul a) (hint_fh.const_mul (b - a)),
      integral_const_mul, integral_const_mul]
  exact ⟨hh_meas, hh_bdd, hh_int, hfg_int⟩

/-- **General box-constrained bathtub lower bound.** On a probability space `(α, μ)`, if
`f : α → ℝ` is integrable with `0 ≤ᵐ[μ] f`, and `g : α → ℝ` is `μ`-a.e. strongly measurable with
`a ≤ g x ≤ b` for `μ`-a.e. `x` (`a < b`) and `∫ x, g x ∂μ = c`, then
`a * ∫ x, f x ∂μ + (b - a) * rearrTailIntegral μ f ((b - c) / (b - a)) ≤ ∫ x, f x * g x ∂μ`. -/
theorem bathtub_lower_bound {μ : Measure α} [IsProbabilityMeasure μ]
    {f g : α → ℝ} (hf : Integrable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (hg : AEStronglyMeasurable g μ) {a b c : ℝ} (hab : a < b)
    (hgb : ∀ᵐ x ∂μ, a ≤ g x ∧ g x ≤ b) (hgc : ∫ x, g x ∂μ = c) :
    a * (∫ x, f x ∂μ) + (b - a) * rearrTailIntegral μ f ((b - c) / (b - a)) ≤
      ∫ x, f x * g x ∂μ := by
  have hba : 0 < b - a := sub_pos.2 hab
  obtain ⟨hh_meas, hh_bdd, hh_int, hfg_int⟩ := affine_rescale_weight_aux hf hg hab hgb hgc
  have hlow := rearrTailIntegral_sub_le_integral_mul hf hf0 hh_meas hh_bdd hh_int
  have h1sub : 1 - (c - a) / (b - a) = (b - c) / (b - a) := by
    field_simp [hba.ne']; ring
  rw [h1sub] at hlow
  rw [hfg_int]
  nlinarith

/-- **General box-constrained bathtub upper bound.** On a probability space `(α, μ)`, if
`f : α → ℝ` is integrable with `0 ≤ᵐ[μ] f`, and `g : α → ℝ` is `μ`-a.e. strongly measurable with
`a ≤ g x ≤ b` for `μ`-a.e. `x` (`a < b`) and `∫ x, g x ∂μ = c`, then
`∫ x, f x * g x ∂μ ≤ b * ∫ x, f x ∂μ - (b - a) * rearrTailIntegral μ f ((c - a) / (b - a))`. -/
theorem bathtub_upper_bound {μ : Measure α} [IsProbabilityMeasure μ]
    {f g : α → ℝ} (hf : Integrable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (hg : AEStronglyMeasurable g μ) {a b c : ℝ} (hab : a < b)
    (hgb : ∀ᵐ x ∂μ, a ≤ g x ∧ g x ≤ b) (hgc : ∫ x, g x ∂μ = c) :
    ∫ x, f x * g x ∂μ ≤
      b * (∫ x, f x ∂μ) - (b - a) * rearrTailIntegral μ f ((c - a) / (b - a)) := by
  obtain ⟨hh_meas, hh_bdd, hh_int, hfg_int⟩ := affine_rescale_weight_aux hf hg hab hgb hgc
  obtain ⟨_, hnonneg_h, hle_h⟩ := integral_mem_Icc_zero_one_bounds hh_meas hh_bdd
  have hd0 : 0 ≤ (c - a) / (b - a) := hh_int ▸ hnonneg_h
  have hd1 : (c - a) / (b - a) ≤ 1 := hh_int ▸ hle_h
  have hup := integral_mul_le_integral_Ioc_decreasingRearrangement hf hh_meas hh_bdd hh_int
  have hsplit := integral_Ioc_zero_rearr_add_rearrTailIntegral hf hf0 hd0 hd1
  rw [hfg_int]
  nlinarith

private theorem integral_mul_eq_const_mul_of_mem_Icc_self {μ : Measure α}
    {f g : α → ℝ} {a : ℝ} (hgb : ∀ᵐ x ∂μ, a ≤ g x ∧ g x ≤ a) :
    ∫ x, f x * g x ∂μ = a * ∫ x, f x ∂μ := by
  have hga : g =ᵐ[μ] fun _ ↦ a := hgb.mono fun _ hx ↦ le_antisymm hx.2 hx.1
  have hfg : (fun x ↦ f x * g x) =ᵐ[μ] (fun x ↦ a * f x) :=
    hga.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, mul_comm]
  rw [integral_congr_ae hfg, integral_const_mul]

/-- **Box-constrained bathtub lower bound for `a ≤ b`.** Extends `bathtub_lower_bound` to the
degenerate case `a = b`, where `g = a` a.e. and both sides equal `a * ∫ x, f x ∂μ`. -/
theorem bathtub_lower_bound_of_le {μ : Measure α} [IsProbabilityMeasure μ]
    {f g : α → ℝ} (hf : Integrable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (hg : AEStronglyMeasurable g μ) {a b c : ℝ} (hab : a ≤ b)
    (hgb : ∀ᵐ x ∂μ, a ≤ g x ∧ g x ≤ b) (hgc : ∫ x, g x ∂μ = c) :
    a * (∫ x, f x ∂μ) + (b - a) * rearrTailIntegral μ f ((b - c) / (b - a)) ≤
      ∫ x, f x * g x ∂μ := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [integral_mul_eq_const_mul_of_mem_Icc_self hgb, sub_self, zero_mul, add_zero]
  · exact bathtub_lower_bound hf hf0 hg hlt hgb hgc

/-- **Box-constrained bathtub upper bound for `a ≤ b`.** Extends `bathtub_upper_bound` to the
degenerate case `a = b`, where `g = b` a.e. and both sides equal `b * ∫ x, f x ∂μ`. -/
theorem bathtub_upper_bound_of_le {μ : Measure α} [IsProbabilityMeasure μ]
    {f g : α → ℝ} (hf : Integrable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (hg : AEStronglyMeasurable g μ) {a b c : ℝ} (hab : a ≤ b)
    (hgb : ∀ᵐ x ∂μ, a ≤ g x ∧ g x ≤ b) (hgc : ∫ x, g x ∂μ = c) :
    ∫ x, f x * g x ∂μ ≤
      b * (∫ x, f x ∂μ) - (b - a) * rearrTailIntegral μ f ((c - a) / (b - a)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [integral_mul_eq_const_mul_of_mem_Icc_self hgb, sub_self, zero_mul, sub_zero]
  · exact bathtub_upper_bound hf hf0 hg hlt hgb hgc

end BathtubGeneral

/-! ### Convolution Bathtub Bounds on Probability Groups and `UnitAddCircle` -/

section BathtubConvolution

variable {G : Type*} [MeasurableSpace G] [AddGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]

/-- On an additive group with a left- and negation-invariant measure `μ`, if `ψ` is integrable and
`ρ` is `μ`-a.e. strongly measurable and `μ`-a.e. bounded in `[ρMin, ρMax]`, then for every `x : G`
the convolution integrand `y ↦ ψ (x - y) * ρ y` is integrable. -/
theorem integrable_convolution_of_mem_Icc_ae {μ : Measure G}
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    {ψ ρ : G → ℝ} (hψ : Integrable ψ μ) (hρ : AEStronglyMeasurable ρ μ)
    {ρMin ρMax : ℝ} (hρb : ∀ᵐ y ∂μ, ρMin ≤ ρ y ∧ ρ y ≤ ρMax) (x : G) :
    Integrable (fun y ↦ ψ (x - y) * ρ y) μ :=
  integrable_mul_of_mem_Icc_ae (hψ.comp_sub_left x) hρ hρb

/-- **Convolution bathtub lower bound on an additive probability group.** For any left- and
negation-invariant probability measure `μ` on `G`, nonnegative integrable `ψ`, and `μ`-a.e.
strongly measurable `ρ` satisfying `ρMin ≤ ρ ≤ ρMax` a.e. (`ρMin < ρMax`) with `∫ y, ρ y ∂μ = c`,
every `x : G` satisfies
`ρMin * ∫ ψ ∂μ + (ρMax - ρMin) * rearrTailIntegral μ ψ ((ρMax - c) / (ρMax - ρMin))`
`≤ ∫ y, ψ (x - y) * ρ y ∂μ`. -/
theorem bathtub_convolution_lower_bound {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    {ψ ρ : G → ℝ} (hψ : Integrable ψ μ) (hψ0 : 0 ≤ᵐ[μ] ψ)
    (hρ : AEStronglyMeasurable ρ μ) {ρMin ρMax c : ℝ} (hρlt : ρMin < ρMax)
    (hρb : ∀ᵐ y ∂μ, ρMin ≤ ρ y ∧ ρ y ≤ ρMax) (hρc : ∫ y, ρ y ∂μ = c) (x : G) :
    ρMin * (∫ y, ψ y ∂μ) +
        (ρMax - ρMin) * rearrTailIntegral μ ψ ((ρMax - c) / (ρMax - ρMin)) ≤
      ∫ y, ψ (x - y) * ρ y ∂μ := by
  have hmp : MeasurePreserving (fun y ↦ x - y) μ μ := Measure.measurePreserving_sub_left μ x
  have hlow := bathtub_lower_bound (hψ.comp_sub_left x) (hmp.quasiMeasurePreserving.ae hψ0)
    hρ hρlt hρb hρc
  have htail : rearrTailIntegral μ (fun y ↦ ψ (x - y)) ((ρMax - c) / (ρMax - ρMin)) =
      rearrTailIntegral μ ψ ((ρMax - c) / (ρMax - ρMin)) :=
    MeasurePreserving.rearrTailIntegral_comp hmp hψ.aemeasurable _
  rwa [integral_sub_left_eq_self ψ μ x, htail] at hlow

/-- **Convolution bathtub upper bound on an additive probability group.** For any left- and
negation-invariant probability measure `μ` on `G`, nonnegative integrable `ψ`, and `μ`-a.e.
strongly measurable `ρ` satisfying `ρMin ≤ ρ ≤ ρMax` a.e. (`ρMin < ρMax`) with `∫ y, ρ y ∂μ = c`,
every `x : G` satisfies
`∫ y, ψ (x - y) * ρ y ∂μ ≤ ρMax * ∫ ψ ∂μ`
`- (ρMax - ρMin) * rearrTailIntegral μ ψ ((c - ρMin) / (ρMax - ρMin))`. -/
theorem bathtub_convolution_upper_bound {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    {ψ ρ : G → ℝ} (hψ : Integrable ψ μ) (hψ0 : 0 ≤ᵐ[μ] ψ)
    (hρ : AEStronglyMeasurable ρ μ) {ρMin ρMax c : ℝ} (hρlt : ρMin < ρMax)
    (hρb : ∀ᵐ y ∂μ, ρMin ≤ ρ y ∧ ρ y ≤ ρMax) (hρc : ∫ y, ρ y ∂μ = c) (x : G) :
    ∫ y, ψ (x - y) * ρ y ∂μ ≤
      ρMax * (∫ y, ψ y ∂μ) -
        (ρMax - ρMin) * rearrTailIntegral μ ψ ((c - ρMin) / (ρMax - ρMin)) := by
  have hmp : MeasurePreserving (fun y ↦ x - y) μ μ := Measure.measurePreserving_sub_left μ x
  have hup := bathtub_upper_bound (hψ.comp_sub_left x) (hmp.quasiMeasurePreserving.ae hψ0)
    hρ hρlt hρb hρc
  have htail : rearrTailIntegral μ (fun y ↦ ψ (x - y)) ((c - ρMin) / (ρMax - ρMin)) =
      rearrTailIntegral μ ψ ((c - ρMin) / (ρMax - ρMin)) :=
    MeasurePreserving.rearrTailIntegral_comp hmp hψ.aemeasurable _
  rwa [integral_sub_left_eq_self ψ μ x, htail] at hup

end BathtubConvolution

section UnitAddCircleBathtub

private theorem isProbabilityMeasure_volume_unitAddCircle :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

/-- Integrability of the periodic convolution integrand `y ↦ ψ (x - y) * ρ y` on `UnitAddCircle`
for integrable `ψ` and a.e. bounded `ρ`. -/
theorem unitAddCircle_integrable_convolution_of_mem_Icc_ae
    {ψ ρ : UnitAddCircle → ℝ} (hψ : Integrable ψ volume) (hρ : AEStronglyMeasurable ρ volume)
    {ρMin ρMax : ℝ} (hρb : ∀ᵐ y, ρMin ≤ ρ y ∧ ρ y ≤ ρMax) (x : UnitAddCircle) :
    Integrable (fun y ↦ ψ (x - y) * ρ y) volume :=
  integrable_convolution_of_mem_Icc_ae hψ hρ hρb x

/-- **Periodic convolution bathtub lower bound on `UnitAddCircle`.** For integrable `ψ ≥ 0` a.e.
and a.e. strongly measurable `ρ` with `ρMin ≤ ρ ≤ ρMax` a.e. (`ρMin < ρMax`) and `∫ y, ρ y = c`,
every `x : UnitAddCircle` satisfies
`ρMin * ∫ ψ + (ρMax - ρMin) * rearrTailIntegral volume ψ ((ρMax - c) / (ρMax - ρMin))`
`≤ ∫ y, ψ (x - y) * ρ y`. -/
theorem unitAddCircle_bathtub_convolution_lower_bound
    {ψ ρ : UnitAddCircle → ℝ} (hψ : Integrable ψ volume) (hψ0 : 0 ≤ᵐ[volume] ψ)
    (hρ : AEStronglyMeasurable ρ volume) {ρMin ρMax c : ℝ} (hρlt : ρMin < ρMax)
    (hρb : ∀ᵐ y, ρMin ≤ ρ y ∧ ρ y ≤ ρMax) (hρc : ∫ y, ρ y = c) (x : UnitAddCircle) :
    ρMin * (∫ y, ψ y) +
        (ρMax - ρMin) * rearrTailIntegral volume ψ ((ρMax - c) / (ρMax - ρMin)) ≤
      ∫ y, ψ (x - y) * ρ y := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    isProbabilityMeasure_volume_unitAddCircle
  exact bathtub_convolution_lower_bound hψ hψ0 hρ hρlt hρb hρc x

/-- **Periodic convolution bathtub upper bound on `UnitAddCircle`.** For integrable `ψ ≥ 0` a.e.
and a.e. strongly measurable `ρ` with `ρMin ≤ ρ ≤ ρMax` a.e. (`ρMin < ρMax`) and `∫ y, ρ y = c`,
every `x : UnitAddCircle` satisfies
`∫ y, ψ (x - y) * ρ y ≤ ρMax * ∫ ψ`
`- (ρMax - ρMin) * rearrTailIntegral volume ψ ((c - ρMin) / (ρMax - ρMin))`. -/
theorem unitAddCircle_bathtub_convolution_upper_bound
    {ψ ρ : UnitAddCircle → ℝ} (hψ : Integrable ψ volume) (hψ0 : 0 ≤ᵐ[volume] ψ)
    (hρ : AEStronglyMeasurable ρ volume) {ρMin ρMax c : ℝ} (hρlt : ρMin < ρMax)
    (hρb : ∀ᵐ y, ρMin ≤ ρ y ∧ ρ y ≤ ρMax) (hρc : ∫ y, ρ y = c) (x : UnitAddCircle) :
    ∫ y, ψ (x - y) * ρ y ≤
      ρMax * (∫ y, ψ y) -
        (ρMax - ρMin) * rearrTailIntegral volume ψ ((c - ρMin) / (ρMax - ρMin)) := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    isProbabilityMeasure_volume_unitAddCircle
  exact bathtub_convolution_upper_bound hψ hψ0 hρ hρlt hρb hρc x

/-- **Symmetric periodic convolution bathtub bounds on `UnitAddCircle`.** When
`ρMin + ρMax = 2 * c` and `ρMin < ρMax`, both tail thresholds equal `1 / 2`, so with
`γ = rearrTailIntegral volume ψ (1 / 2)` one has
`ρMin * ∫ ψ + (ρMax - ρMin) * γ ≤ ∫ y, ψ (x - y) * ρ y ≤ ρMax * ∫ ψ - (ρMax - ρMin) * γ`. -/
theorem unitAddCircle_bathtub_convolution_symmetric_bounds
    {ψ ρ : UnitAddCircle → ℝ} (hψ : Integrable ψ volume) (hψ0 : 0 ≤ᵐ[volume] ψ)
    (hρ : AEStronglyMeasurable ρ volume) {ρMin ρMax c : ℝ} (hρlt : ρMin < ρMax)
    (hsym : ρMin + ρMax = 2 * c)
    (hρb : ∀ᵐ y, ρMin ≤ ρ y ∧ ρ y ≤ ρMax) (hρc : ∫ y, ρ y = c) (x : UnitAddCircle) :
    ρMin * (∫ y, ψ y) + (ρMax - ρMin) * rearrTailIntegral volume ψ (1 / 2) ≤
        ∫ y, ψ (x - y) * ρ y ∧
      ∫ y, ψ (x - y) * ρ y ≤
        ρMax * (∫ y, ψ y) - (ρMax - ρMin) * rearrTailIntegral volume ψ (1 / 2) := by
  have hba : ρMax - ρMin ≠ 0 := (sub_pos.2 hρlt).ne'
  have hfrac1 : (ρMax - c) / (ρMax - ρMin) = 1 / 2 := by
    field_simp [hba]; linarith
  have hfrac2 : (c - ρMin) / (ρMax - ρMin) = 1 / 2 := by
    field_simp [hba]; linarith
  refine ⟨?_, ?_⟩
  · simpa only [hfrac1] using
      unitAddCircle_bathtub_convolution_lower_bound hψ hψ0 hρ hρlt hρb hρc x
  · simpa only [hfrac2] using
      unitAddCircle_bathtub_convolution_upper_bound hψ hψ0 hρ hρlt hρb hρc x

/-- **`[0, 2 * c]` periodic convolution bathtub bounds on `UnitAddCircle`.** For integrable
`ψ ≥ 0` a.e., `c > 0`, and a.e. strongly measurable `ρ` with `0 ≤ ρ ≤ 2 * c` a.e. and
`∫ y, ρ y = c`, every `x : UnitAddCircle` satisfies
`2 * c * γ ≤ ∫ y, ψ (x - y) * ρ y ≤ 2 * c * (∫ y, ψ y - γ)` where
`γ = rearrTailIntegral volume ψ (1 / 2)`. -/
theorem unitAddCircle_bathtub_convolution_zero_two_mul_bounds
    {ψ ρ : UnitAddCircle → ℝ} (hψ : Integrable ψ volume) (hψ0 : 0 ≤ᵐ[volume] ψ)
    (hρ : AEStronglyMeasurable ρ volume) {c : ℝ} (hc : 0 < c)
    (hρb : ∀ᵐ y, 0 ≤ ρ y ∧ ρ y ≤ 2 * c) (hρc : ∫ y, ρ y = c) (x : UnitAddCircle) :
    2 * c * rearrTailIntegral volume ψ (1 / 2) ≤ ∫ y, ψ (x - y) * ρ y ∧
      ∫ y, ψ (x - y) * ρ y ≤
        2 * c * ((∫ y, ψ y) - rearrTailIntegral volume ψ (1 / 2)) := by
  have h := unitAddCircle_bathtub_convolution_symmetric_bounds hψ hψ0 hρ (by linarith)
    (by ring) hρb hρc x
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

end UnitAddCircleBathtub

/-! ### Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- Constant nonnegative functions on `UnitAddCircle` attain equality in the half-tail inequality:
`2 * rearrTailIntegral volume (fun _ ↦ C) (1 / 2) = ∫ _ : UnitAddCircle, C`. -/
theorem two_mul_rearrTailIntegral_half_const_unitAddCircle {C : ℝ} (hC : 0 ≤ C) :
    2 * rearrTailIntegral (volume : Measure UnitAddCircle) (fun _ ↦ C) (1 / 2) =
      ∫ _ : UnitAddCircle, C := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    isProbabilityMeasure_volume_unitAddCircle
  rw [rearrTailIntegral_const hC (by norm_num), integral_const, probReal_univ, one_smul]
  ring

private noncomputable def finTwoUniform : Measure (Fin 2) :=
  ProbabilityTheory.uniformOn (univ : Set (Fin 2))

private theorem finTwoUniform_isProbabilityMeasure : IsProbabilityMeasure finTwoUniform := by
  unfold finTwoUniform
  infer_instance

private theorem finTwoUniform_singleton (i : Fin 2) : finTwoUniform {i} = (2 : ℝ≥0∞)⁻¹ := by
  unfold finTwoUniform
  rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div]
  rfl

private theorem integral_finTwoUniform (g : Fin 2 → ℝ) :
    ∫ i : Fin 2, g i ∂finTwoUniform = (g 0 + g 1) / 2 := by
  have : IsProbabilityMeasure finTwoUniform := finTwoUniform_isProbabilityMeasure
  rw [integral_fintype (hf := Integrable.of_finite)]
  simp only [Fin.sum_univ_two, Measure.real, finTwoUniform_singleton, smul_eq_mul]
  norm_num
  ring

private noncomputable def finTwoStep : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0

private noncomputable def finTwoWeightLow : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1

private noncomputable def finTwoWeightHigh : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0

private theorem decreasingRearrangement_finTwoStep (t : ℝ) :
    finTwoUniform.decreasingRearrangement (fun i ↦ ENNReal.ofReal (finTwoStep i)) t =
      if ENNReal.ofReal t < (2 : ℝ≥0∞)⁻¹ then 2 else 0 := by
  have hfun : (fun i : Fin 2 ↦ ENNReal.ofReal (finTwoStep i)) =
      ({0} : Set (Fin 2)).indicator (fun _ ↦ (2 : ℝ≥0∞)) := by
    ext i
    fin_cases i <;> simp [finTwoStep]
  rw [hfun, finTwoUniform.decreasingRearrangement_indicator {0} 2 t, finTwoUniform_singleton]

private theorem rearrTailIntegral_finTwoStep_half :
    rearrTailIntegral finTwoUniform finTwoStep (1 / 2) = 0 := by
  rw [rearrTailIntegral_def]
  have hzero : EqOn
      (fun t ↦ (finTwoUniform.decreasingRearrangement
        (fun i ↦ ENNReal.ofReal (finTwoStep i)) t).toReal)
      (fun _ ↦ (0 : ℝ)) (Ioc (1 / 2) 1) := by
    intro t ht
    dsimp only
    rw [decreasingRearrangement_finTwoStep]
    have hnot : ¬ ENNReal.ofReal t < (2 : ℝ≥0∞)⁻¹ := by
      rw [not_lt]
      have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      rw [hhalf]
      exact ENNReal.ofReal_le_ofReal ht.1.le
    simp [hnot]
  rw [setIntegral_congr_fun measurableSet_Ioc hzero, integral_zero]

/-- **Strict half-tail inequality witness.** On the nontrivial probability space `Fin 2` equipped
with uniform probability measure, there exists a nonnegative integrable function `f : Fin 2 → ℝ`
satisfying `2 * rearrTailIntegral μ f (1 / 2) < ∫ i, f i ∂μ`. -/
theorem exists_two_mul_rearrTailIntegral_half_lt_integral :
    ∃ (μ : Measure (Fin 2)) (_ : IsProbabilityMeasure μ) (f : Fin 2 → ℝ),
      Integrable f μ ∧ 0 ≤ᵐ[μ] f ∧
        2 * rearrTailIntegral μ f (1 / 2) < ∫ i, f i ∂μ := by
  have : IsProbabilityMeasure finTwoUniform := finTwoUniform_isProbabilityMeasure
  refine ⟨finTwoUniform, finTwoUniform_isProbabilityMeasure, finTwoStep,
    Integrable.of_finite, Eventually.of_forall fun i ↦ by fin_cases i <;> simp [finTwoStep], ?_⟩
  rw [rearrTailIntegral_finTwoStep_half, integral_finTwoUniform]
  norm_num [finTwoStep]

/-- **Sharpness witness for the bathtub lower and upper bounds.** On `Fin 2` with uniform
probability measure, for the non-constant nonnegative function `f(0) = 2, f(1) = 0` and box
`[0, 1]` with prescribed mean `1 / 2`, there exist `[0, 1]`-valued weights `g₁, g₂` with mean
`1 / 2` that attain exact equality in the lower bound (`0`) and the upper bound (`1`),
respectively. -/
theorem exists_bathtub_bounds_sharp :
    ∃ (μ : Measure (Fin 2)) (_ : IsProbabilityMeasure μ) (f g₁ g₂ : Fin 2 → ℝ),
      Integrable f μ ∧ 0 ≤ᵐ[μ] f ∧
      (∀ i, 0 ≤ g₁ i ∧ g₁ i ≤ 1) ∧ (∫ i, g₁ i ∂μ = 1 / 2) ∧
      (∀ i, 0 ≤ g₂ i ∧ g₂ i ≤ 1) ∧ (∫ i, g₂ i ∂μ = 1 / 2) ∧
      (∫ i, f i * g₁ i ∂μ =
        0 * (∫ i, f i ∂μ) + (1 - 0) * rearrTailIntegral μ f ((1 - 1 / 2) / (1 - 0))) ∧
      (∫ i, f i * g₂ i ∂μ =
        1 * (∫ i, f i ∂μ) - (1 - 0) * rearrTailIntegral μ f ((1 / 2 - 0) / (1 - 0))) ∧
      (∫ i, f i * g₁ i ∂μ < ∫ i, f i * g₂ i ∂μ) := by
  have : IsProbabilityMeasure finTwoUniform := finTwoUniform_isProbabilityMeasure
  refine ⟨finTwoUniform, finTwoUniform_isProbabilityMeasure,
    finTwoStep, finTwoWeightLow, finTwoWeightHigh,
    Integrable.of_finite,
    Eventually.of_forall fun i ↦ by fin_cases i <;> simp [finTwoStep],
    fun i ↦ by fin_cases i <;> simp [finTwoWeightLow], ?_,
    fun i ↦ by fin_cases i <;> simp [finTwoWeightHigh], ?_, ?_, ?_, ?_⟩
  · rw [integral_finTwoUniform]; norm_num [finTwoWeightLow]
  · rw [integral_finTwoUniform]; norm_num [finTwoWeightHigh]
  · have hfrac : ((1 : ℝ) - 1 / 2) / (1 - 0) = 1 / 2 := by norm_num
    rw [integral_finTwoUniform, hfrac, rearrTailIntegral_finTwoStep_half]
    norm_num [finTwoStep, finTwoWeightLow]
  · have hfrac : ((1 : ℝ) / 2 - 0) / (1 - 0) = 1 / 2 := by norm_num
    rw [integral_finTwoUniform, integral_finTwoUniform, hfrac, rearrTailIntegral_finTwoStep_half]
    norm_num [finTwoStep, finTwoWeightHigh]
  · rw [integral_finTwoUniform, integral_finTwoUniform]
    norm_num [finTwoStep, finTwoWeightLow, finTwoWeightHigh]

end Witnesses

end PaperLib.MeasureTheory
