module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.MeasureTheory.Function.ExpLogOrlicz.Amemiya
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uncentred Maximal Operators Over Set Families, Young's Inequality, and Layer-Cake Powers

This module develops the uncentred maximal operator `MeasureTheory.uncentredMaximal` and the
uncentred measure-ratio maximal operator `MeasureTheory.uncentredMaximalMeasure` over an arbitrary
family `ℱ : Set (Set α)` of subsets of `(α, μ)`, together with scaled Young integral inequalities,
the `exp`–`log` product bound, `ℝ≥0∞` power layer-cake formulas, and one-dimensional open-interval
witnesses under standard Lean axioms.

## Main declarations

* `MeasureTheory.uncentredMaximal`, `MeasureTheory.uncentredMaximalMeasure`,
  `MeasureTheory.uncentredMaximal_def`, `MeasureTheory.uncentredMaximalMeasure_def`,
  `MeasureTheory.uncentredMaximal_eq_uncentredMaximalMeasure_withDensity`: uncentred maximal
  operators and their `Measure.withDensity` bridge.
* `MeasureTheory.uncentredMaximal_mono_ae`, `MeasureTheory.uncentredMaximal_mono_fun`,
  `MeasureTheory.uncentredMaximal_congr_ae`, `MeasureTheory.uncentredMaximal_mono_family`,
  `MeasureTheory.uncentredMaximalMeasure_mono_family`,
  `MeasureTheory.uncentredMaximalMeasure_mono_measure`, `MeasureTheory.uncentredMaximal_add_le`,
  `MeasureTheory.uncentredMaximalMeasure_add_le`, `MeasureTheory.uncentredMaximal_const_smul`,
  `MeasureTheory.uncentredMaximalMeasure_smul_right`: monotonicity, sublinearity, and scaling.
* `MeasureTheory.uncentredMaximal_le_eLpNormEssSup`,
  `MeasureTheory.uncentredMaximal_eq_iSup_ofReal_integral`,
  `MeasureTheory.setOf_lt_uncentredMaximal`, `MeasureTheory.setOf_lt_uncentredMaximalMeasure`,
  `MeasureTheory.lowerSemicontinuous_uncentredMaximal_of_isOpen`,
  `MeasureTheory.lowerSemicontinuous_uncentredMaximalMeasure_of_isOpen`,
  `MeasureTheory.measurable_uncentredMaximal_of_isOpen`,
  `MeasureTheory.measurable_uncentredMaximalMeasure_of_isOpen`: `L^∞` bound, Bochner averages,
  superlevel unions, lower semicontinuity, and measurability.
* `MeasureTheory.young_integral_ineq`, `MeasureTheory.young_integral_eq_iff`,
  `MeasureTheory.mul_le_lam_exp_add_mul_log`, `MeasureTheory.mul_le_exp_add_log`,
  `MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt`,
  `MeasureTheory.lintegral_ennreal_eq_lintegral_meas_lt`: Young inequalities and layer-cake powers.
* `MeasureTheory.openIntervalsReal`,
  `MeasureTheory.uncentredMaximal_openIntervalsReal_indicator_Ioo_of_mem`,
  `MeasureTheory.uncentredMaximal_openIntervalsReal_indicator_Ioo_of_one_le`,
  `MeasureTheory.lintegral_uncentredMaximal_openIntervalsReal_indicator_Ioo_eq_top`: concrete
  evaluation on `ℝ` and `L^1(ℝ)` endpoint divergence.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Definitions and Basic Algebraic and Order Properties -/

section Basic

variable {α : Type*} [MeasurableSpace α]

/-- The **uncentred maximal operator** associated with a family `ℱ : Set (Set α)` of subsets and a
measure `μ : Measure α`, mapping `f : α → ℝ` and `x : α` to the supremum of the extended-real
averages `(∫⁻ y in F, ‖f y‖ₑ ∂μ) / μ F` over all `F ∈ ℱ` containing `x`. -/
noncomputable def uncentredMaximal (ℱ : Set (Set α)) (μ : Measure α) (f : α → ℝ) (x : α) : ℝ≥0∞ :=
  ⨆ (F ∈ ℱ) (_ : x ∈ F), (∫⁻ y in F, ‖f y‖ₑ ∂μ) / μ F

/-- The **uncentred maximal measure operator** associated with a family `ℱ : Set (Set α)` and a
reference measure `μ : Measure α`, mapping a measure `σ : Measure α` and `x : α` to the supremum of
the measure ratios `σ F / μ F` over all `F ∈ ℱ` containing `x`. -/
noncomputable def uncentredMaximalMeasure (ℱ : Set (Set α)) (μ σ : Measure α) (x : α) : ℝ≥0∞ :=
  ⨆ (F ∈ ℱ) (_ : x ∈ F), σ F / μ F

/-- Definitional unfolding of `MeasureTheory.uncentredMaximal`. -/
theorem uncentredMaximal_def (ℱ : Set (Set α)) (μ : Measure α) (f : α → ℝ) (x : α) :
    uncentredMaximal ℱ μ f x = ⨆ (F ∈ ℱ) (_ : x ∈ F), (∫⁻ y in F, ‖f y‖ₑ ∂μ) / μ F := by rfl

/-- Definitional unfolding of `MeasureTheory.uncentredMaximalMeasure`. -/
theorem uncentredMaximalMeasure_def (ℱ : Set (Set α)) (μ σ : Measure α) (x : α) :
    uncentredMaximalMeasure ℱ μ σ x = ⨆ (F ∈ ℱ) (_ : x ∈ F), σ F / μ F := by rfl

/-- Any average over a set `F ∈ ℱ` containing `x` is bounded above by `uncentredMaximal ℱ μ f x`. -/
theorem le_uncentredMaximal {ℱ : Set (Set α)} {μ : Measure α} {f : α → ℝ} {x : α} {F : Set α}
    (hF : F ∈ ℱ) (hx : x ∈ F) :
    (∫⁻ y in F, ‖f y‖ₑ ∂μ) / μ F ≤ uncentredMaximal ℱ μ f x := by
  rw [uncentredMaximal_def]; exact le_iSup₂_of_le F hF (le_iSup_of_le hx le_rfl)

/-- Upper-bound elimination rule for `MeasureTheory.uncentredMaximal`. -/
theorem uncentredMaximal_le {ℱ : Set (Set α)} {μ : Measure α} {f : α → ℝ} {x : α} {a : ℝ≥0∞}
    (h : ∀ F ∈ ℱ, x ∈ F → (∫⁻ y in F, ‖f y‖ₑ ∂μ) / μ F ≤ a) :
    uncentredMaximal ℱ μ f x ≤ a := by
  rw [uncentredMaximal_def]; exact iSup₂_le fun F hF ↦ iSup_le (h F hF)

/-- Any ratio `σ F / μ F` (`x ∈ F ∈ ℱ`) is bounded by `uncentredMaximalMeasure ℱ μ σ x`. -/
theorem le_uncentredMaximalMeasure {ℱ : Set (Set α)} {μ σ : Measure α} {x : α} {F : Set α}
    (hF : F ∈ ℱ) (hx : x ∈ F) : σ F / μ F ≤ uncentredMaximalMeasure ℱ μ σ x := by
  rw [uncentredMaximalMeasure_def]; exact le_iSup₂_of_le F hF (le_iSup_of_le hx le_rfl)

/-- Upper-bound elimination rule for `MeasureTheory.uncentredMaximalMeasure`. -/
theorem uncentredMaximalMeasure_le {ℱ : Set (Set α)} {μ σ : Measure α} {x : α} {a : ℝ≥0∞}
    (h : ∀ F ∈ ℱ, x ∈ F → σ F / μ F ≤ a) : uncentredMaximalMeasure ℱ μ σ x ≤ a := by
  rw [uncentredMaximalMeasure_def]; exact iSup₂_le fun F hF ↦ iSup_le (h F hF)

/-- On measurable set families `ℱ`, `uncentredMaximal ℱ μ f` agrees with `uncentredMaximalMeasure`
applied to `μ.withDensity (fun y ↦ ‖f y‖ₑ)`. -/
theorem uncentredMaximal_eq_uncentredMaximalMeasure_withDensity {ℱ : Set (Set α)}
    (hℱ : ∀ F ∈ ℱ, MeasurableSet F) (μ : Measure α) (f : α → ℝ) (x : α) :
    uncentredMaximal ℱ μ f x = uncentredMaximalMeasure ℱ μ (μ.withDensity fun y ↦ ‖f y‖ₑ) x := by
  rw [uncentredMaximal_def, uncentredMaximalMeasure_def]
  exact iSup_congr fun F ↦ iSup_congr fun hF ↦ iSup_congr fun _ ↦ by
    rw [withDensity_apply _ (hℱ F hF)]

@[simp] theorem uncentredMaximal_empty (μ : Measure α) (f : α → ℝ) (x : α) :
    uncentredMaximal ∅ μ f x = 0 := by simp [uncentredMaximal_def]

@[simp] theorem uncentredMaximalMeasure_empty (μ σ : Measure α) (x : α) :
    uncentredMaximalMeasure ∅ μ σ x = 0 := by simp [uncentredMaximalMeasure_def]

@[simp] theorem uncentredMaximal_zero (ℱ : Set (Set α)) (μ : Measure α) (x : α) :
    uncentredMaximal ℱ μ 0 x = 0 :=
  le_antisymm (uncentredMaximal_le fun _ _ _ ↦ by simp) zero_le

@[simp] theorem uncentredMaximal_zero_measure (ℱ : Set (Set α)) (f : α → ℝ) (x : α) :
    uncentredMaximal ℱ 0 f x = 0 :=
  le_antisymm (uncentredMaximal_le fun _ _ _ ↦ by simp) zero_le

@[simp] theorem uncentredMaximalMeasure_zero_right (ℱ : Set (Set α)) (μ : Measure α) (x : α) :
    uncentredMaximalMeasure ℱ μ 0 x = 0 :=
  le_antisymm (uncentredMaximalMeasure_le fun _ _ _ ↦ by simp) zero_le

/-- Almost-everywhere norm monotonicity of `MeasureTheory.uncentredMaximal`. -/
theorem uncentredMaximal_mono_ae {ℱ : Set (Set α)} {μ : Measure α} {f g : α → ℝ}
    (hfg : ∀ᵐ y ∂μ, ‖f y‖ ≤ ‖g y‖) (x : α) :
    uncentredMaximal ℱ μ f x ≤ uncentredMaximal ℱ μ g x :=
  uncentredMaximal_le fun F hF hxF ↦ (ENNReal.div_le_div_right (lintegral_mono_ae
    (ae_restrict_of_ae (hfg.mono fun _ hy ↦ by simpa only [eNorm_le_iff_norm_le] using hy)))
    (μ F)).trans (le_uncentredMaximal hF hxF)

/-- Pointwise norm monotonicity of `MeasureTheory.uncentredMaximal`. -/
theorem uncentredMaximal_mono_fun {ℱ : Set (Set α)} {μ : Measure α} {f g : α → ℝ}
    (hfg : ∀ y, ‖f y‖ ≤ ‖g y‖) (x : α) :
    uncentredMaximal ℱ μ f x ≤ uncentredMaximal ℱ μ g x :=
  uncentredMaximal_mono_ae (Filter.Eventually.of_forall hfg) x

/-- Functions whose norms agree `μ`-almost everywhere have equal uncentred maximal functions. -/
theorem uncentredMaximal_congr_ae {ℱ : Set (Set α)} {μ : Measure α} {f g : α → ℝ}
    (hfg : ∀ᵐ y ∂μ, ‖f y‖ = ‖g y‖) (x : α) :
    uncentredMaximal ℱ μ f x = uncentredMaximal ℱ μ g x :=
  le_antisymm (uncentredMaximal_mono_ae (hfg.mono fun _ h ↦ h.le) x)
    (uncentredMaximal_mono_ae (hfg.mono fun _ h ↦ h.ge) x)

@[simp] theorem uncentredMaximal_neg (ℱ : Set (Set α)) (μ : Measure α) (f : α → ℝ) (x : α) :
    uncentredMaximal ℱ μ (-f) x = uncentredMaximal ℱ μ f x :=
  uncentredMaximal_congr_ae (Filter.Eventually.of_forall fun y ↦ norm_neg (f y)) x

@[simp] theorem uncentredMaximal_abs (ℱ : Set (Set α)) (μ : Measure α) (f : α → ℝ) (x : α) :
    uncentredMaximal ℱ μ (fun y ↦ |f y|) x = uncentredMaximal ℱ μ f x :=
  uncentredMaximal_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp) x

/-- Monotonicity of `MeasureTheory.uncentredMaximal` with respect to set-family inclusion. -/
theorem uncentredMaximal_mono_family {ℱ₁ ℱ₂ : Set (Set α)} (hℱ : ℱ₁ ⊆ ℱ₂) (μ : Measure α)
    (f : α → ℝ) (x : α) : uncentredMaximal ℱ₁ μ f x ≤ uncentredMaximal ℱ₂ μ f x :=
  uncentredMaximal_le fun _ hF hxF ↦ le_uncentredMaximal (hℱ hF) hxF

/-- Monotonicity of `MeasureTheory.uncentredMaximalMeasure` with respect to set-family inclusion. -/
theorem uncentredMaximalMeasure_mono_family {ℱ₁ ℱ₂ : Set (Set α)} (hℱ : ℱ₁ ⊆ ℱ₂)
    (μ σ : Measure α) (x : α) :
    uncentredMaximalMeasure ℱ₁ μ σ x ≤ uncentredMaximalMeasure ℱ₂ μ σ x :=
  uncentredMaximalMeasure_le fun _ hF hxF ↦ le_uncentredMaximalMeasure (hℱ hF) hxF

/-- Monotonicity of `MeasureTheory.uncentredMaximalMeasure` in the numerator measure `σ`. -/
theorem uncentredMaximalMeasure_mono_measure (ℱ : Set (Set α)) (μ : Measure α) {σ₁ σ₂ : Measure α}
    (hσ : σ₁ ≤ σ₂) (x : α) :
    uncentredMaximalMeasure ℱ μ σ₁ x ≤ uncentredMaximalMeasure ℱ μ σ₂ x :=
  uncentredMaximalMeasure_le fun F hF hxF ↦
    (ENNReal.div_le_div_right (hσ F) (μ F)).trans (le_uncentredMaximalMeasure hF hxF)

/-- Subadditivity of `MeasureTheory.uncentredMaximal`: only `f` need be `μ`-a.e. measurable. -/
theorem uncentredMaximal_add_le (ℱ : Set (Set α)) (μ : Measure α) {f g : α → ℝ}
    (hf : AEMeasurable f μ) (x : α) :
    uncentredMaximal ℱ μ (f + g) x ≤ uncentredMaximal ℱ μ f x + uncentredMaximal ℱ μ g x :=
  uncentredMaximal_le fun F hF hxF ↦ calc
    (∫⁻ y in F, ‖(f + g) y‖ₑ ∂μ) / μ F ≤ (∫⁻ y in F, (‖f y‖ₑ + ‖g y‖ₑ) ∂μ) / μ F :=
      ENNReal.div_le_div_right (lintegral_mono fun y ↦ eNorm_add_le (f y) (g y)) (μ F)
    _ = (∫⁻ y in F, ‖f y‖ₑ ∂μ) / μ F + (∫⁻ y in F, ‖g y‖ₑ ∂μ) / μ F := by
      rw [lintegral_add_left' hf.eNorm.restrict, ENNReal.add_div]
    _ ≤ uncentredMaximal ℱ μ f x + uncentredMaximal ℱ μ g x :=
      add_le_add (le_uncentredMaximal hF hxF) (le_uncentredMaximal hF hxF)

/-- Subadditivity of `MeasureTheory.uncentredMaximalMeasure` in the numerator measure. -/
theorem uncentredMaximalMeasure_add_le (ℱ : Set (Set α)) (μ σ₁ σ₂ : Measure α) (x : α) :
    uncentredMaximalMeasure ℱ μ (σ₁ + σ₂) x ≤
      uncentredMaximalMeasure ℱ μ σ₁ x + uncentredMaximalMeasure ℱ μ σ₂ x :=
  uncentredMaximalMeasure_le fun F hF hxF ↦ by
    rw [FunLike.coe_add, Pi.add_apply, ENNReal.add_div]
    exact add_le_add (le_uncentredMaximalMeasure hF hxF) (le_uncentredMaximalMeasure hF hxF)

/-- Positive homogeneity of `MeasureTheory.uncentredMaximal` under real scalar multiplication. -/
@[simp] theorem uncentredMaximal_const_smul (ℱ : Set (Set α)) (μ : Measure α) (c : ℝ) (f : α → ℝ)
    (x : α) : uncentredMaximal ℱ μ (c • f) x = ‖c‖ₑ * uncentredMaximal ℱ μ f x := by
  rw [uncentredMaximal_def, uncentredMaximal_def]
  simp only [Pi.smul_apply, eNorm_smul, ENNReal.mul_iSup]
  exact iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ by
    rw [lintegral_const_mul' _ _ eNorm_ne_top, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

/-- Positive homogeneity of `MeasureTheory.uncentredMaximalMeasure` under `ℝ≥0` scaling of `σ`. -/
@[simp] theorem uncentredMaximalMeasure_smul_right (ℱ : Set (Set α)) (μ : Measure α) (c : ℝ≥0)
    (σ : Measure α) (x : α) :
    uncentredMaximalMeasure ℱ μ (c • σ) x = (c : ℝ≥0∞) * uncentredMaximalMeasure ℱ μ σ x := by
  rw [uncentredMaximalMeasure_def, uncentredMaximalMeasure_def]; simp only [ENNReal.mul_iSup]
  exact iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ by
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

end Basic

/-! ### 2. $L^\infty$ Bound, Bochner Averages, and Open-Family Measurability -/

section Regularity
variable {α : Type*} [MeasurableSpace α]

/-- Pointwise `L^∞` bound: `uncentredMaximal ℱ μ f x ≤ eLpNormEssSup f μ`. -/
theorem uncentredMaximal_le_eLpNormEssSup (ℱ : Set (Set α)) (μ : Measure α) (f : α → ℝ) (x : α) :
    uncentredMaximal ℱ μ f x ≤ eLpNormEssSup f μ :=
  uncentredMaximal_le fun F _ _ ↦ ENNReal.div_le_of_le_mul <|
    (lintegral_mono_ae (ae_restrict_of_ae ae_le_eLpNormEssSup)).trans_eq
      (by rw [lintegral_const, Measure.restrict_apply_univ])

/-- On a family `ℱ` of sets of positive finite `μ`-measure on each of which `f` is integrable,
`uncentredMaximal ℱ μ f x` equals `⨆ (F ∈ ℱ) (_ : x ∈ F), ofReal ((μ.real F)⁻¹ * ∫ y in F, ‖f y‖)`.
-/
theorem uncentredMaximal_eq_iSup_ofReal_integral {ℱ : Set (Set α)} {μ : Measure α} {f : α → ℝ}
    (hℱ : ∀ F ∈ ℱ, 0 < μ F ∧ μ F < ⊤ ∧ IntegrableOn f F μ) (x : α) :
    uncentredMaximal ℱ μ f x =
      ⨆ (F ∈ ℱ) (_ : x ∈ F), ENNReal.ofReal ((μ.real F)⁻¹ * ∫ y in F, ‖f y‖ ∂μ) := by
  rw [uncentredMaximal_def]
  refine iSup_congr fun F ↦ iSup_congr fun hF ↦ iSup_congr fun _ ↦ ?_
  obtain ⟨hpos, hlt, hint⟩ := hℱ F hF
  have hreal_pos : 0 < μ.real F := by rw [measureReal_def]; exact ENNReal.toReal_pos hpos.ne' hlt.ne
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hreal_pos.le), ENNReal.ofReal_inv_of_pos hreal_pos,
    measureReal_def, ENNReal.ofReal_toReal hlt.ne, ofReal_integral_norm_eq_lintegral_eNorm hint,
    mul_comm, div_eq_mul_inv]

/-- Strict superlevel sets of `uncentredMaximal ℱ μ f` are unions of members of `ℱ`. -/
theorem setOf_lt_uncentredMaximal (ℱ : Set (Set α)) (μ : Measure α) (f : α → ℝ) (t : ℝ≥0∞) :
    {x : α | t < uncentredMaximal ℱ μ f x} =
      ⋃ (F ∈ ℱ) (_ : t < (∫⁻ y in F, ‖f y‖ₑ ∂μ) / μ F), F := by
  ext x; simp only [Set.mem_ofPred_eq, uncentredMaximal_def, lt_iSup_iff, mem_iUnion, exists_prop]
  tauto

/-- Strict superlevel sets of `uncentredMaximalMeasure ℱ μ σ` are unions of members of `ℱ`. -/
theorem setOf_lt_uncentredMaximalMeasure (ℱ : Set (Set α)) (μ σ : Measure α) (t : ℝ≥0∞) :
    {x : α | t < uncentredMaximalMeasure ℱ μ σ x} = ⋃ (F ∈ ℱ) (_ : t < σ F / μ F), F := by
  ext x
  simp only [Set.mem_ofPred_eq, uncentredMaximalMeasure_def, lt_iSup_iff, mem_iUnion, exists_prop]
  tauto

/-- If every set `F ∈ ℱ` is open, then `uncentredMaximal ℱ μ f` is lower semicontinuous. -/
theorem lowerSemicontinuous_uncentredMaximal_of_isOpen [TopologicalSpace α] {ℱ : Set (Set α)}
    (hℱ : ∀ F ∈ ℱ, IsOpen F) (μ : Measure α) (f : α → ℝ) :
    LowerSemicontinuous (uncentredMaximal ℱ μ f) :=
  lowerSemicontinuous_iff_isOpen_preimage.mpr fun t ↦ by
    change IsOpen {x : α | t < uncentredMaximal ℱ μ f x}; rw [setOf_lt_uncentredMaximal]
    exact isOpen_biUnion fun F hF ↦ isOpen_iUnion fun _ ↦ hℱ F hF

/-- If every set `F ∈ ℱ` is open, then `uncentredMaximalMeasure ℱ μ σ` is lower semicontinuous. -/
theorem lowerSemicontinuous_uncentredMaximalMeasure_of_isOpen [TopologicalSpace α]
    {ℱ : Set (Set α)} (hℱ : ∀ F ∈ ℱ, IsOpen F) (μ σ : Measure α) :
    LowerSemicontinuous (uncentredMaximalMeasure ℱ μ σ) :=
  lowerSemicontinuous_iff_isOpen_preimage.mpr fun t ↦ by
    change IsOpen {x : α | t < uncentredMaximalMeasure ℱ μ σ x}
    rw [setOf_lt_uncentredMaximalMeasure]
    exact isOpen_biUnion fun F hF ↦ isOpen_iUnion fun _ ↦ hℱ F hF

/-- If every set `F ∈ ℱ` is open, then `uncentredMaximal ℱ μ f` is Borel measurable. -/
theorem measurable_uncentredMaximal_of_isOpen [TopologicalSpace α] [OpensMeasurableSpace α]
    {ℱ : Set (Set α)} (hℱ : ∀ F ∈ ℱ, IsOpen F) (μ : Measure α) (f : α → ℝ) :
    Measurable (uncentredMaximal ℱ μ f) :=
  (lowerSemicontinuous_uncentredMaximal_of_isOpen hℱ μ f).measurable

/-- If every set `F ∈ ℱ` is open, then `uncentredMaximalMeasure ℱ μ σ` is Borel measurable. -/
theorem measurable_uncentredMaximalMeasure_of_isOpen [TopologicalSpace α] [OpensMeasurableSpace α]
    {ℱ : Set (Set α)} (hℱ : ∀ F ∈ ℱ, IsOpen F) (μ σ : Measure α) :
    Measurable (uncentredMaximalMeasure ℱ μ σ) :=
  (lowerSemicontinuous_uncentredMaximalMeasure_of_isOpen hℱ μ σ).measurable
end Regularity

/-! ### 3. Young's Integral Inequality and the Exponential-Logarithmic Product Bound -/

section YoungInequality
private lemma real_young_unscaled {ψ ψInv : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Ici 0))
    (hψ_mono : StrictMonoOn ψ (Ici 0)) (hψ0 : ψ 0 = 0) (hψ_top : Tendsto ψ atTop atTop)
    (hinv₁ : ∀ u, 0 ≤ u → ψInv (ψ u) = u) (hinv₂ : ∀ v, 0 ≤ v → ψ (ψInv v) = v)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y ≤ (∫ u in (0 : ℝ)..x, ψ u) + (∫ v in (0 : ℝ)..y, ψInv v) ∧
      (x * y = (∫ u in (0 : ℝ)..x, ψ u) + (∫ v in (0 : ℝ)..y, ψInv v) ↔ y = ψ x) := by
  have hψ_nn : ∀ u, 0 ≤ u → 0 ≤ ψ u := fun u hu ↦
    hψ0 ▸ hψ_mono.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hu) hu
  have hψInv_nn : ∀ v, 0 ≤ v → 0 ≤ ψInv v := fun v hv ↦ by
    obtain ⟨M₀, hM₀⟩ := (tendsto_atTop.mp hψ_top v).exists_forall_of_atTop
    have hmem : v ∈ Icc (ψ 0) (ψ (max M₀ 0)) := ⟨hψ0.symm ▸ hv, hM₀ _ (le_max_left M₀ 0)⟩
    obtain ⟨u, hu, rfl⟩ :=
      intermediate_value_Icc (le_max_right M₀ 0) (hψ_cont.mono Icc_subset_Ici_self) hmem
    rw [hinv₁ u hu.1]; exact hu.1
  let e : Ici (0 : ℝ) ≃o Ici (0 : ℝ) :=
    { toFun := fun z ↦ ⟨ψ z, hψ_nn z z.2⟩, invFun := fun w ↦ ⟨ψInv w, hψInv_nn w w.2⟩
      left_inv := fun z ↦ Subtype.ext (hinv₁ z z.2), right_inv := fun w ↦ Subtype.ext (hinv₂ w w.2)
      map_rel_iff' := fun {z₁ z₂} ↦ by
        simp only [Equiv.coe_fn_mk]; exact hψ_mono.le_iff_le z₁.2 z₂.2 }
  have hψInv_cont : ContinuousOn ψInv (Ici 0) :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp e.symm.continuous)
  let t : ℝ≥0 := ⟨x, hx⟩; let s : ℝ≥0 := ⟨y, hy⟩
  have hi1 : 0 ≤ ∫ u in (0 : ℝ)..x, ψ u :=
    intervalIntegral.integral_nonneg hx fun u hu ↦ hψ_nn u hu.1
  have hi2 : 0 ≤ ∫ v in (0 : ℝ)..y, ψInv v :=
    intervalIntegral.integral_nonneg hy fun v hv ↦ hψInv_nn v hv.1
  have hineq :=
    PaperLib.MeasureTheory.mul_le_integralYoung_add hψ_cont hψInv_cont hψ_mono hψ0 hinv₁ hinv₂ t s
  have heq :=
    PaperLib.MeasureTheory.mul_eq_integralYoung_add_iff hψ_cont hψInv_cont hψ_mono hψ0 hinv₁
      hinv₂ t s
  rw [PaperLib.MeasureTheory.integralYoung_eq_ofReal_intervalIntegral hψ_cont hψ_nn t,
    PaperLib.MeasureTheory.integralYoung_eq_ofReal_intervalIntegral hψInv_cont hψInv_nn s,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal] at hineq heq
  change ENNReal.ofReal x * ENNReal.ofReal y ≤
    ENNReal.ofReal (∫ u in (0 : ℝ)..x, ψ u) + ENNReal.ofReal (∫ v in (0 : ℝ)..y, ψInv v) at hineq
  change (ENNReal.ofReal x * ENNReal.ofReal y =
      ENNReal.ofReal (∫ u in (0 : ℝ)..x, ψ u) + ENNReal.ofReal (∫ v in (0 : ℝ)..y, ψInv v)) ↔
      y = ψ x at heq
  rw [← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_add hi1 hi2,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg hi1 hi2)] at hineq
  rw [← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_add hi1 hi2,
    ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hx hy) (add_nonneg hi1 hi2)] at heq
  exact ⟨hineq, heq⟩

/-- **Scaled Young integral inequality**: if `ψ : ℝ → ℝ` is continuous and strictly increasing on
`[0, ∞)` with `ψ 0 = 0` and `lim_{u → ∞} ψ(u) = ∞`, and `ψInv : ℝ → ℝ` is its inverse on `[0, ∞)`,
then for all `a, b ≥ 0` and `lam > 0`,
`a * b ≤ lam * ∫_{0}^{a} ψ(u) du + lam * ∫_{0}^{b / lam} ψInv(v) dv`. -/
theorem young_integral_ineq {ψ ψInv : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Ici 0))
    (hψ_mono : StrictMonoOn ψ (Ici 0)) (hψ0 : ψ 0 = 0) (hψ_top : Tendsto ψ atTop atTop)
    (hinv₁ : ∀ u, 0 ≤ u → ψInv (ψ u) = u) (hinv₂ : ∀ v, 0 ≤ v → ψ (ψInv v) = v)
    {a b lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hlam : 0 < lam) :
    a * b ≤ lam * (∫ u in (0 : ℝ)..a, ψ u) + lam * (∫ v in (0 : ℝ)..(b / lam), ψInv v) := by
  have hineq := (real_young_unscaled hψ_cont hψ_mono hψ0 hψ_top hinv₁ hinv₂ ha
    (div_nonneg hb hlam.le)).1
  have hmul := mul_le_mul_of_nonneg_left hineq hlam.le
  have hcancel : lam * (a * (b / lam)) = a * b := by
    rw [← mul_assoc, mul_comm lam a, mul_assoc, mul_div_cancel₀ b hlam.ne']
  linarith

/-- Equality holds in `MeasureTheory.young_integral_ineq` if and only if `b = lam * ψ a`. -/
theorem young_integral_eq_iff {ψ ψInv : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Ici 0))
    (hψ_mono : StrictMonoOn ψ (Ici 0)) (hψ0 : ψ 0 = 0) (hψ_top : Tendsto ψ atTop atTop)
    (hinv₁ : ∀ u, 0 ≤ u → ψInv (ψ u) = u) (hinv₂ : ∀ v, 0 ≤ v → ψ (ψInv v) = v)
    {a b lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hlam : 0 < lam) :
    a * b = lam * (∫ u in (0 : ℝ)..a, ψ u) + lam * (∫ v in (0 : ℝ)..(b / lam), ψInv v) ↔
      b = lam * ψ a := by
  have heq := (real_young_unscaled hψ_cont hψ_mono hψ0 hψ_top hinv₁ hinv₂ ha
    (div_nonneg hb hlam.le)).2
  have hscale : a * b = lam * (∫ u in (0 : ℝ)..a, ψ u) + lam * (∫ v in (0 : ℝ)..(b / lam), ψInv v) ↔
      a * (b / lam) = (∫ u in (0 : ℝ)..a, ψ u) + (∫ v in (0 : ℝ)..(b / lam), ψInv v) := by
    have hlhs : a * b = lam * (a * (b / lam)) := by
      rw [← mul_assoc, mul_comm lam a, mul_assoc, mul_div_cancel₀ b hlam.ne']
    rw [hlhs, ← mul_add, mul_right_inj' hlam.ne']
  rw [hscale, heq, div_eq_iff hlam.ne', mul_comm]

/-- **Exponential-logarithmic Young bound**: for all `a, b ≥ 0` and `lam > 0`,
`a * b ≤ 2 * lam * Real.exp (a / 2) + 2 * b * Real.log (b / lam + 1)`. -/
theorem mul_le_exp_add_log {a b lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hlam : 0 < lam) :
    a * b ≤ 2 * lam * Real.exp (a / 2) + 2 * b * Real.log (b / lam + 1) := by
  let ψ : ℝ → ℝ := fun u ↦ Real.exp (u / 2) - 1
  let ψInv : ℝ → ℝ := fun v ↦ 2 * Real.log (v + 1)
  have hψ_cont : Continuous ψ :=
    (Real.continuous_exp.comp (continuous_id.div_const 2)).sub continuous_const
  have hψ_mono : StrictMonoOn ψ (Ici 0) := fun _ _ _ _ hu ↦
    sub_lt_sub_right (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right hu zero_lt_two)) 1
  have hψ_top : Tendsto ψ atTop atTop := Filter.Tendsto.atTop_add
    (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const zero_lt_two)) tendsto_const_nhds
  have hinv₁ : ∀ u, 0 ≤ u → ψInv (ψ u) = u := fun u _ ↦ by
    simp only [ψ, ψInv, sub_add_cancel, Real.log_exp]; ring
  have hinv₂ : ∀ v, 0 ≤ v → ψ (ψInv v) = v := fun v hv ↦ by
    have hmul : 2 * Real.log (v + 1) / 2 = Real.log (v + 1) := by ring
    simp only [ψ, ψInv, hmul, Real.exp_log (by linarith : 0 < v + 1), add_sub_cancel_right]
  have hyoung := young_integral_ineq hψ_cont.continuousOn hψ_mono (by simp [ψ]) hψ_top hinv₁ hinv₂
    ha hb hlam
  have hint_exp : ∫ u in (0 : ℝ)..a, ψ u = 2 * Real.exp (a / 2) - a - 2 := by
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) a,
        HasDerivAt (fun x ↦ 2 * Real.exp (x / 2) - x) (ψ u) u := fun u _ ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ x / 2) ((1 : ℝ) / 2) u := by
        simpa using (hasDerivAt_id' u).div_const (2 : ℝ)
      have hd2 : HasDerivAt (fun x : ℝ ↦ 2 * Real.exp (x / 2)) (Real.exp (u / 2)) u := by
        have h := hd1.exp.const_mul (2 : ℝ)
        rwa [show 2 * (Real.exp (u / 2) * (1 / 2)) = Real.exp (u / 2) by ring] at h
      exact hd2.sub (hasDerivAt_id' u)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hψ_cont.intervalIntegrable 0 a)]
    simp only [zero_div, Real.exp_zero, mul_one, sub_zero]
  have hblam : 0 ≤ b / lam := div_nonneg hb hlam.le
  have hψInv_cont : ContinuousOn ψInv (Icc 0 (b / lam)) := ContinuousOn.const_mul
    (ContinuousOn.log (by fun_prop : Continuous fun v : ℝ ↦ v + 1).continuousOn
      fun v hv ↦ by linarith [hv.1]) 2
  have hint_log : ∫ v in (0 : ℝ)..(b / lam), ψInv v ≤ (b / lam) * (2 * Real.log (b / lam + 1)) := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hblam
      (hψInv_cont.intervalIntegrable_of_Icc hblam) intervalIntegrable_const fun v hv ↦
        mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith [hv.1] : 0 < v + 1)
          (by linarith [hv.2] : v + 1 ≤ b / lam + 1)) zero_le_two
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hmono
  have hterm1 : lam * (∫ u in (0 : ℝ)..a, ψ u) ≤ 2 * lam * Real.exp (a / 2) := by
    rw [hint_exp]; nlinarith
  have hterm2 : lam * (∫ v in (0 : ℝ)..(b / lam), ψInv v) ≤ 2 * b * Real.log (b / lam + 1) := by
    have hm := mul_le_mul_of_nonneg_left hint_log hlam.le
    have hc : lam * ((b / lam) * (2 * Real.log (b / lam + 1))) =
        2 * b * Real.log (b / lam + 1) := by
      rw [← mul_assoc, mul_div_cancel₀ b hlam.ne']; ring
    linarith
  linarith

end YoungInequality

/-! ### 4. Layer-Cake Power Formulas for Extended Nonnegative Functions -/

section LayerCake

private lemma ofReal_mul_lintegral_rpow_Ioi_eq_top {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) = ⊤ := by
  by_contra hfin
  let z := (ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1))).toReal + 1
  have hz_pos : 0 < z := by positivity
  let R : ℝ := z ^ p⁻¹
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hz_pos p⁻¹
  have hdirac := lintegral_rpow_eq_lintegral_meas_lt_mul (Measure.dirac ())
    (Filter.Eventually.of_forall fun _ : Unit ↦ hR_pos.le) measurable_const.aemeasurable hp
  simp only [lintegral_dirac] at hdirac
  have hRp : R ^ p = z := by
    dsimp only [R]; rw [← Real.rpow_mul hz_pos.le, inv_mul_cancel₀ hp.ne', Real.rpow_one]
  rw [hRp] at hdirac
  have hle : ENNReal.ofReal z ≤
      ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) := by
    rw [hdirac]
    refine mul_le_mul_right (lintegral_mono fun t ↦ ?_) _
    have hm : (Measure.dirac () : Measure Unit) {a : Unit | t < R} ≤ 1 :=
      (measure_mono (subset_univ _)).trans_eq (by simp)
    simpa only [one_mul] using mul_le_mul_left hm (ENNReal.ofReal (t ^ (p - 1)))
  have htoReal := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_ofReal hz_pos.le] at htoReal
  dsimp only [z] at htoReal; linarith

/-- **Extended-real layer-cake power formula**: for any measure `μ`, any `μ`-a.e. measurable
function `g : α → ℝ≥0∞`, and any `0 < p`, `∫⁻ x, (g x) ^ p ∂μ` equals
`ENNReal.ofReal p * ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (p - 1)) * μ {x | ENNReal.ofReal t < g x}`.
-/
theorem lintegral_rpow_eq_lintegral_meas_lt {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, (g x) ^ p ∂μ = ENNReal.ofReal p *
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) * μ {x | ENNReal.ofReal t < g x} := by
  let g' : α → ℝ≥0∞ := hg.mk g
  have hg'_meas : Measurable g' := hg.measurable_mk
  have hg_ae : g =ᵐ[μ] g' := hg.ae_eq_mk
  have hlhs_eq : ∫⁻ x, (g x) ^ p ∂μ = ∫⁻ x, (g' x) ^ p ∂μ :=
    lintegral_congr_ae (hg_ae.mono fun _ hx ↦ by dsimp only; rw [hx])
  rw [hlhs_eq, show (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) *
      μ {x | ENNReal.ofReal t < g x}) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) * μ {x | ENNReal.ofReal t < g' x} from
    lintegral_congr fun _ ↦ congrArg _ (measure_congr (hg_ae.mono fun _ hx ↦ by simp [hx]))]
  by_cases htop : μ {x | g' x = ⊤} = 0
  · have hae_ne_top : ∀ᵐ x ∂μ, g' x ≠ ⊤ := by rw [ae_iff]; simpa only [Classical.not_not] using htop
    let f : α → ℝ := fun x ↦ (g' x).toReal
    have hf_nn : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
    have hkey := lintegral_rpow_eq_lintegral_meas_lt_mul μ hf_nn
      hg'_meas.ennreal_toReal.aemeasurable hp
    have hlhs_f : ∫⁻ x, (g' x) ^ p ∂μ = ∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ :=
      lintegral_congr_ae (hae_ne_top.mono fun x hx ↦ by
        dsimp only [f]
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le, ENNReal.ofReal_toReal hx])
    rw [hlhs_f, hkey]; congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [mul_comm]
    exact congrArg _ (measure_congr (hae_ne_top.mono fun _ hx ↦
      (ENNReal.ofReal_lt_iff_lt_toReal ht.le hx).symm))
  · have hlhs_top : ∫⁻ x, (g' x) ^ p ∂μ = ⊤ := eq_top_iff.mpr <| calc ⊤
      _ = ⊤ * μ {x | g' x = ⊤} := (ENNReal.top_mul htop).symm
      _ = ∫⁻ _ in {x | g' x = ⊤}, ⊤ ∂μ := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ x in {x | g' x = ⊤}, (g' x) ^ p ∂μ := setLIntegral_mono'
          (hg'_meas (measurableSet_singleton ⊤)) fun x hx ↦ by
            change g' x = ⊤ at hx; rw [hx, ENNReal.top_rpow_of_pos hp]
      _ ≤ ∫⁻ x, (g' x) ^ p ∂μ := setLIntegral_le_lintegral _ _
    have hm : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (p - 1)) :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const (p - 1))
    have hrhs_top : ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (p - 1)) * μ {x | ENNReal.ofReal t < g' x} = ⊤ :=
      eq_top_iff.mpr <| calc ⊤
        _ = ⊤ * μ {x | g' x = ⊤} := (ENNReal.top_mul htop).symm
        _ = (ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1))) *
              μ {x | g' x = ⊤} := by rw [ofReal_mul_lintegral_rpow_Ioi_eq_top hp]
        _ = ENNReal.ofReal p *
              ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) * μ {x | g' x = ⊤} := by
          rw [mul_assoc, ← lintegral_mul_const _ hm]
        _ ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
              ENNReal.ofReal (t ^ (p - 1)) * μ {x | ENNReal.ofReal t < g' x} :=
          mul_le_mul_right (lintegral_mono fun t ↦ mul_le_mul_right
            (measure_mono fun x hx ↦ by
              change g' x = ⊤ at hx; change ENNReal.ofReal t < g' x
              rw [hx]; exact ENNReal.ofReal_lt_top) _) _
    rw [hlhs_top, hrhs_top]

/-- Special case `p = 1` of `MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt`: for any `μ`-a.e.
measurable `g : α → ℝ≥0∞`, `∫⁻ x, g x ∂μ = ∫⁻ t in Ioi 0, μ {x | ENNReal.ofReal t < g x}`. -/
theorem lintegral_ennreal_eq_lintegral_meas_lt {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) :
    ∫⁻ x, g x ∂μ = ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < g x} := by
  simpa using lintegral_rpow_eq_lintegral_meas_lt μ hg zero_lt_one

end LayerCake

/-! ### 5. Open-Interval Witnesses and $L^1(\mathbb{R})$ Endpoint Divergence -/

section RealWitness

/-- The family of nonempty bounded open intervals `(a, b)` in `ℝ`. -/
def openIntervalsReal : Set (Set ℝ) := {F | ∃ a b : ℝ, a < b ∧ F = Ioo a b}

/-- Definitional unfolding of `MeasureTheory.openIntervalsReal`. -/
theorem openIntervalsReal_def : openIntervalsReal = {F | ∃ a b : ℝ, a < b ∧ F = Ioo a b} := by rfl

@[simp, grind =]
theorem mem_openIntervalsReal_iff {F : Set ℝ} :
    F ∈ openIntervalsReal ↔ ∃ a b : ℝ, a < b ∧ F = Ioo a b := by rw [openIntervalsReal_def]; rfl

private lemma lintegral_enorm_indicator_Ioo_zero_one (s : Set ℝ) :
    ∫⁻ y in s, ‖(Ioo (0 : ℝ) 1).indicator (1 : ℝ → ℝ) y‖ₑ ∂volume = volume (Ioo (0 : ℝ) 1 ∩ s) := by
  have hfn : (fun y : ℝ ↦ ‖(Ioo (0 : ℝ) 1).indicator (1 : ℝ → ℝ) y‖ₑ) =
      (Ioo (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ≥0∞) := by
    ext y; by_cases hy : y ∈ Ioo (0 : ℝ) 1 <;> simp [hy]
  rw [hfn, lintegral_indicator measurableSet_Ioo, setLIntegral_one,
    Measure.restrict_apply measurableSet_Ioo]

/-- On `(0, 1)`, the uncentred maximal function of the indicator `𝟏_{(0, 1)}` over
`openIntervalsReal` with respect to Lebesgue measure equals `1`. -/
theorem uncentredMaximal_openIntervalsReal_indicator_Ioo_of_mem {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    uncentredMaximal openIntervalsReal volume ((Ioo (0 : ℝ) 1).indicator 1) x = 1 := by
  refine le_antisymm ((uncentredMaximal_le_eLpNormEssSup _ _ _ x).trans ?_) ?_
  · rw [eLpNormEssSup_eq_essSup_eNorm]
    refine essSup_le_of_ae_le 1 (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Ioo (0 : ℝ) 1 <;> simp [hy]
  · have hmem : Ioo (0 : ℝ) 1 ∈ openIntervalsReal :=
      mem_openIntervalsReal_iff.mpr ⟨0, 1, zero_lt_one, rfl⟩
    simpa [lintegral_enorm_indicator_Ioo_zero_one, Real.volume_Ioo] using
      le_uncentredMaximal (μ := volume) (f := (Ioo (0 : ℝ) 1).indicator 1) hmem hx

/-- For `x ≥ 1`, the uncentred maximal function of `𝟏_{(0, 1)}` over `openIntervalsReal` with
respect to Lebesgue measure equals `ENNReal.ofReal x⁻¹`. -/
theorem uncentredMaximal_openIntervalsReal_indicator_Ioo_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    uncentredMaximal openIntervalsReal volume ((Ioo (0 : ℝ) 1).indicator 1) x =
      ENNReal.ofReal x⁻¹ := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  refine le_antisymm (uncentredMaximal_le fun F hF hxF ↦ ?_)
    (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  · rcases mem_openIntervalsReal_iff.mp hF with ⟨a, b, hab, rfl⟩
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    rw [lintegral_enorm_indicator_Ioo_zero_one, Ioo_inter_Ioo, Real.volume_Ioo, Real.volume_Ioo]
    have hnum_le : min 1 b - max 0 a ≤ (b - a) * x⁻¹ := by
      rw [min_eq_left (hx.trans hxF.2.le)]
      rcases lt_or_ge a 0 with ha0 | ha0
      · rw [max_eq_left ha0.le, sub_zero, ← div_eq_mul_inv, le_div_iff₀ hx_pos]; linarith [hxF.2]
      · rw [max_eq_right ha0]
        rcases le_or_gt 1 a with ha1 | ha1
        · exact (sub_nonpos.mpr ha1).trans (by positivity)
        · rw [← div_eq_mul_inv, le_div_iff₀ hx_pos]; nlinarith [hxF.2]
    calc ENNReal.ofReal (min 1 b - max 0 a) / ENNReal.ofReal (b - a)
      _ ≤ ENNReal.ofReal ((b - a) * x⁻¹) / ENNReal.ofReal (b - a) :=
        ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hnum_le) _
      _ = ENNReal.ofReal x⁻¹ := by
        rw [ENNReal.ofReal_mul hba_pos.le, mul_comm,
          ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hba_pos).ne' ENNReal.ofReal_ne_top]
  · obtain ⟨n, hn⟩ := exists_nat_gt ((x ^ 2 * ε)⁻¹)
    let δ : ℝ := ((n : ℝ) + 1)⁻¹
    have hδ_pos : 0 < δ := by positivity
    have hxδ_pos : 0 < x + δ := by linarith
    have hmem : Ioo (0 : ℝ) (x + δ) ∈ openIntervalsReal :=
      mem_openIntervalsReal_iff.mpr ⟨0, x + δ, hxδ_pos, rfl⟩
    have hle := le_uncentredMaximal (μ := volume) (f := (Ioo (0 : ℝ) 1).indicator 1) hmem
      ⟨hx_pos, by linarith⟩
    rw [lintegral_enorm_indicator_Ioo_zero_one,
      inter_eq_self_of_subset_left (Ioo_subset_Ioo_right (by linarith)),
      Real.volume_Ioo, Real.volume_Ioo] at hle
    simp only [sub_zero, ENNReal.ofReal_one, one_div, ← ENNReal.ofReal_inv_of_pos hxδ_pos] at hle
    have hdiff : x⁻¹ ≤ (x + δ)⁻¹ + ε := by
      have h1 : x⁻¹ - (x + δ)⁻¹ = δ / (x * (x + δ)) := by field_simp; ring
      have hδ_lt : δ < x ^ 2 * ε :=
        inv_lt_of_inv_lt₀ (by positivity) (by linarith : (x ^ 2 * ε)⁻¹ < (n : ℝ) + 1)
      have h2 : δ / (x * (x + δ)) ≤ ε := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
      linarith
    calc ENNReal.ofReal x⁻¹
      _ ≤ ENNReal.ofReal ((x + δ)⁻¹ + ε) := ENNReal.ofReal_le_ofReal hdiff
      _ = ENNReal.ofReal (x + δ)⁻¹ + ENNReal.ofReal ε :=
        ENNReal.ofReal_add (by positivity) (by positivity)
      _ ≤ uncentredMaximal openIntervalsReal volume ((Ioo (0 : ℝ) 1).indicator 1) x + ε := by
        gcongr; exact ENNReal.ofReal_coe_nnreal.le

private lemma setLIntegral_Ici_one_inv_eq_top :
    ∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal x⁻¹ ∂volume = ⊤ := by
  by_contra hfin
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal x⁻¹ ∂volume).toReal)
  let B : ℕ → Set ℝ := fun k ↦ Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))
  have hdisj : PairwiseDisjoint (↑(Finset.range N) : Set ℕ) B := fun i _ j _ hij ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2.not_ge
        ((pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt h)).trans hx₂.1)
    · exact (hij rfl).elim
    · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2.not_ge
        ((pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt h)).trans hx₁.1)
  have hsub : (⋃ k ∈ Finset.range N, B k) ⊆ Ici (1 : ℝ) := fun x hx ↦ by
    rcases mem_iUnion₂.mp hx with ⟨k, _, hxk⟩
    exact (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hxk.1
  have hblock : ∀ k : ℕ, ENNReal.ofReal (1 / 2) ≤
      ∫⁻ x in B k, ENNReal.ofReal x⁻¹ ∂volume := fun k ↦ by
    calc ENNReal.ofReal (1 / 2)
      _ = ENNReal.ofReal (((2 : ℝ) ^ (k + 1))⁻¹ * (2 : ℝ) ^ k) := by
        congr 1; rw [pow_succ]; field_simp
      _ = ENNReal.ofReal (((2 : ℝ) ^ (k + 1))⁻¹) * volume (B k) := by
        rw [ENNReal.ofReal_mul (by positivity), Real.volume_Ico]; congr 2; ring
      _ = ∫⁻ _ in B k, ENNReal.ofReal (((2 : ℝ) ^ (k + 1))⁻¹) ∂volume := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ x in B k, ENNReal.ofReal x⁻¹ ∂volume :=
        setLIntegral_mono' measurableSet_Ico fun x hx ↦ ENNReal.ofReal_le_ofReal
          (inv_anti₀ ((by positivity : (0 : ℝ) < (2 : ℝ) ^ k).trans_le hx.1) hx.2.le)
  have hsum : (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2) ≤
      ∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal x⁻¹ ∂volume := calc
    (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = ∑ _ ∈ Finset.range N, ENNReal.ofReal (1 / 2) := by simp
    _ ≤ ∑ k ∈ Finset.range N, ∫⁻ x in B k, ENNReal.ofReal x⁻¹ ∂volume :=
      Finset.sum_le_sum fun k _ ↦ hblock k
    _ = ∫⁻ x in ⋃ k ∈ Finset.range N, B k, ENNReal.ofReal x⁻¹ ∂volume :=
      (lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ico) _).symm
    _ ≤ ∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal x⁻¹ ∂volume := lintegral_mono_set hsub
  have htoReal := ENNReal.toReal_mono hfin hsum
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at htoReal
  linarith

/-- **Endpoint `L^1(ℝ)` divergence**: the indicator `𝟏_{(0, 1)}` is integrable on `(ℝ, volume)`,
yet its open-interval uncentred maximal function has infinite Lebesgue integral on `ℝ`. -/
theorem lintegral_uncentredMaximal_openIntervalsReal_indicator_Ioo_eq_top :
    Integrable ((Ioo (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) volume ∧
      ∫⁻ x, uncentredMaximal openIntervalsReal volume ((Ioo (0 : ℝ) 1).indicator 1) x ∂volume =
        ⊤ := by
  refine ⟨(integrable_indicator_iff measurableSet_Ioo).mpr
    (integrableOn_const (by simp [Real.volume_Ioo])), eq_top_iff.mpr ?_⟩
  calc ⊤
    _ = ∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal x⁻¹ ∂volume := setLIntegral_Ici_one_inv_eq_top.symm
    _ = ∫⁻ x in Ici (1 : ℝ),
          uncentredMaximal openIntervalsReal volume ((Ioo (0 : ℝ) 1).indicator 1) x ∂volume :=
      setLIntegral_congr_fun measurableSet_Ici fun _ hx ↦
        (uncentredMaximal_openIntervalsReal_indicator_Ioo_of_one_le hx).symm
    _ ≤ ∫⁻ x, uncentredMaximal openIntervalsReal volume ((Ioo (0 : ℝ) 1).indicator 1) x ∂volume :=
      setLIntegral_le_lintegral _ _

end RealWitness

end MeasureTheory
