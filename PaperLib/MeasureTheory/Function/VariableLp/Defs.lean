module

public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import PaperLib.Analysis.VariableExponent.Lebesgue
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Unbounded Variable Exponents, Extended Modular Calculus, and `VariableExponentLp`

Foundational measure-theoretic and Banach-lattice theory of real variable-exponent Lebesgue spaces
`L^{p(·)}(μ)` on `(α, μ)` without an essential upper bound on `p`: variable exponents
(`PaperLib.MeasureTheory.IsExponent`), extended essential extrema
(`PaperLib.MeasureTheory.essSupENNReal`, `PaperLib.MeasureTheory.essInfENNReal`), conjugate
exponents (`PaperLib.MeasureTheory.conjExponentENNReal`), unbounded-exponent Luxemburg calculus
for the canonical modular `MeasureTheory.eVarLpModular`, seminorms `MeasureTheory.eVarLpNorm` and
`MeasureTheory.varLpNorm`, and membership predicate `MeasureTheory.MemVarLp`, modular–norm power
sandwiches, the solid normed Riesz space `PaperLib.MeasureTheory.VariableExponentLp`, and its
isometric equivalence `PaperLib.MeasureTheory.VariableExponentLp.equivVariableLp` with
`MeasureTheory.VariableLp ℝ p μ` when `[IsBoundedVarExponent p μ]`.

## Main declarations
* `PaperLib.MeasureTheory.IsExponent`, `PaperLib.MeasureTheory.essSupENNReal`,
  `PaperLib.MeasureTheory.essInfENNReal`, `PaperLib.MeasureTheory.le_essInfENNReal_iff`,
  `PaperLib.MeasureTheory.conjExponentENNReal`,
  `PaperLib.MeasureTheory.inv_add_inv_conjExponentENNReal`,
  `PaperLib.MeasureTheory.IsExponent.isBoundedVarExponent_of_essSupENNReal_lt_top`.
* `PaperLib.MeasureTheory.eVarLpModular_convex`,
  `PaperLib.MeasureTheory.memVarLp_iff_exists_modular_lt_top`,
  `PaperLib.MeasureTheory.eVarLpNorm_le_coe_iff_of_isExponent`,
  `PaperLib.MeasureTheory.eVarLpNorm_add_le_of_isExponent`,
  `PaperLib.MeasureTheory.eVarLpNorm_eq_zero_iff_of_isExponent`,
  `PaperLib.MeasureTheory.eVarLpModular_sandwich_of_le_one`,
  `PaperLib.MeasureTheory.eVarLpModular_sandwich_of_one_le`,
  `PaperLib.MeasureTheory.tendsto_eVarLpNorm_zero_iff_modular_of_essSup_lt_top`.
* `PaperLib.MeasureTheory.variableLpSubmodule`, `PaperLib.MeasureTheory.VariableExponentLp`,
  `PaperLib.MeasureTheory.VariableExponentLp.setRestrict`,
  `PaperLib.MeasureTheory.VariableExponentLp.indicator`,
  `PaperLib.MeasureTheory.VariableExponentLp.equivVariableLp`,
  `PaperLib.MeasureTheory.eVarLpNorm_unboundedCountProfile_eq_one_and_modular_lt_one`.
-/

public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
namespace PaperLib.MeasureTheory

/-! ### 1. Variable Exponents, Extended Essential Extrema, and Conjugate Exponents -/

section Exponents

variable {α : Type*} [MeasurableSpace α]
/-- A measurable real-valued function `p : α → ℝ` with `1 ≤ p x` everywhere is a *variable
exponent*. -/
class IsExponent (p : α → ℝ) : Prop where
  /-- Measurability of the variable exponent `p`. -/
  measurable : Measurable p
  /-- Pointwise lower bound `1 ≤ p x` everywhere on `α`. -/
  one_le : ∀ x, 1 ≤ p x
/-- Defining equivalence for `PaperLib.MeasureTheory.IsExponent`. -/
@[grind =] theorem isExponent_iff {p : α → ℝ} :
    IsExponent p ↔ Measurable p ∧ ∀ x, 1 ≤ p x :=
  ⟨fun h ↦ ⟨h.measurable, h.one_le⟩, fun ⟨hm, h1⟩ ↦ ⟨hm, h1⟩⟩
/-- Every constant `r ≥ 1` defines a variable exponent on `α`. -/
theorem IsExponent.const {r : ℝ} (hr : 1 ≤ r) : IsExponent (fun _ : α ↦ r) :=
  ⟨measurable_const, fun _ ↦ hr⟩
/-- Pointwise strict positivity `0 < p x` of a variable exponent. -/
theorem IsExponent.pos {p : α → ℝ} [IsExponent p] (x : α) : 0 < p x :=
  zero_lt_one.trans_le (IsExponent.one_le x)
/-- Pointwise nonnegativity `0 ≤ p x` of a variable exponent. -/
theorem IsExponent.nonneg {p : α → ℝ} [IsExponent p] (x : α) : 0 ≤ p x :=
  (IsExponent.pos (p := p) x).le
/-- Pointwise nonvanishing `p x ≠ 0` of a variable exponent. -/
theorem IsExponent.ne_zero {p : α → ℝ} [IsExponent p] (x : α) : p x ≠ 0 :=
  (IsExponent.pos (p := p) x).ne'
/-- Almost-everywhere lower bound `1 ≤ p x` for a variable exponent. -/
theorem IsExponent.ae_one_le {p : α → ℝ} [IsExponent p] {μ : Measure α} :
    ∀ᵐ x ∂μ, 1 ≤ p x := Eventually.of_forall IsExponent.one_le
/-- Almost-everywhere strict positivity `0 < p x` for a variable exponent. -/
theorem IsExponent.ae_pos {p : α → ℝ} [IsExponent p] {μ : Measure α} :
    ∀ᵐ x ∂μ, 0 < p x := Eventually.of_forall IsExponent.pos
/-- Almost-everywhere nonnegativity `0 ≤ p x` for a variable exponent. -/
theorem IsExponent.ae_nonneg {p : α → ℝ} [IsExponent p] {μ : Measure α} :
    ∀ᵐ x ∂μ, 0 ≤ p x := Eventually.of_forall IsExponent.nonneg
/-- Almost-everywhere measurability of a variable exponent with respect to `μ`. -/
@[fun_prop] theorem IsExponent.aemeasurable {p : α → ℝ} [IsExponent p] {μ : Measure α} :
    AEMeasurable p μ := (IsExponent.measurable (p := p)).aemeasurable
/-- Almost-everywhere strong measurability of a variable exponent with respect to `μ`. -/
@[fun_prop] theorem IsExponent.aestronglyMeasurable {p : α → ℝ} [IsExponent p] {μ : Measure α} :
    AEStronglyMeasurable p μ := (IsExponent.measurable (p := p)).aestronglyMeasurable
/-- The extended essential supremum `essSup (fun x ↦ ENNReal.ofReal (f x)) μ` in `ℝ≥0∞`. -/
def essSupENNReal (f : α → ℝ) (μ : Measure α) : ℝ≥0∞ := essSup (fun x ↦ ENNReal.ofReal (f x)) μ
/-- Definitional unfolding of `PaperLib.MeasureTheory.essSupENNReal`. -/
theorem essSupENNReal_def (f : α → ℝ) (μ : Measure α) :
    essSupENNReal f μ = essSup (fun x ↦ ENNReal.ofReal (f x)) μ := by rfl
/-- The extended essential infimum `sSup {c : ℝ≥0∞ | ∀ᵐ x ∂μ, c ≤ ENNReal.ofReal (f x)}`. -/
def essInfENNReal (f : α → ℝ) (μ : Measure α) : ℝ≥0∞ :=
  sSup {c : ℝ≥0∞ | ∀ᵐ x ∂μ, c ≤ ENNReal.ofReal (f x)}
/-- Definitional unfolding of `PaperLib.MeasureTheory.essInfENNReal`. -/
theorem essInfENNReal_def (f : α → ℝ) (μ : Measure α) :
    essInfENNReal f μ = sSup {c : ℝ≥0∞ | ∀ᵐ x ∂μ, c ≤ ENNReal.ofReal (f x)} := by rfl
/-- Upper-bound characterization of `PaperLib.MeasureTheory.essSupENNReal`. -/
@[grind =] theorem essSupENNReal_le_iff {f : α → ℝ} {μ : Measure α} {c : ℝ≥0∞} :
    essSupENNReal f μ ≤ c ↔ ∀ᵐ x ∂μ, ENNReal.ofReal (f x) ≤ c :=
  ⟨fun h ↦ (ENNReal.ae_le_essSup _).mono fun _ hx ↦ hx.trans h, fun h ↦ essSup_le_of_ae_le c h⟩
/-- Almost everywhere on `μ`, `ENNReal.ofReal (f x) ≤ essSupENNReal f μ`. -/
theorem ae_le_essSupENNReal (f : α → ℝ) (μ : Measure α) :
    ∀ᵐ x ∂μ, ENNReal.ofReal (f x) ≤ essSupENNReal f μ := essSupENNReal_le_iff.mp le_rfl
/-- A variable exponent with `essSupENNReal p μ < ∞` satisfies `IsBoundedVarExponent p μ`. -/
theorem IsExponent.isBoundedVarExponent_of_essSupENNReal_lt_top {p : α → ℝ} [IsExponent p]
    {μ : Measure α} (hsup : essSupENNReal p μ < ∞) : IsBoundedVarExponent p μ where
  aemeasurable := IsExponent.aemeasurable
  one_le := IsExponent.ae_one_le
  bddAbove := ⟨(essSupENNReal p μ).toReal, (ae_le_essSupENNReal p μ).mono fun x hx ↦ by
    simpa [ENNReal.toReal_ofReal (IsExponent.nonneg x)] using ENNReal.toReal_mono hsup.ne hx⟩
/-- Lower-bound characterization of `PaperLib.MeasureTheory.essInfENNReal`. -/
@[grind =] theorem le_essInfENNReal_iff {f : α → ℝ} {μ : Measure α} {c : ℝ≥0∞} :
    c ≤ essInfENNReal f μ ↔ ∀ᵐ x ∂μ, c ≤ ENNReal.ofReal (f x) := by
  refine ⟨fun hc ↦ ?_, fun h ↦ le_sSup h⟩
  have hrat : ∀ q : ℚ, ∀ᵐ x ∂μ,
      ENNReal.ofReal (q : ℝ) < c → ENNReal.ofReal (q : ℝ) ≤ ENNReal.ofReal (f x) := fun q ↦ by
    by_cases hqc : ENNReal.ofReal (q : ℝ) < c
    · obtain ⟨d, hd_mem, hqd⟩ := lt_sSup_iff.mp (hqc.trans_le hc)
      exact hd_mem.mono fun _ hx _ ↦ hqd.le.trans hx
    · exact Eventually.of_forall fun _ h ↦ (hqc h).elim
  filter_upwards [ae_all_iff.mpr hrat] with x hx
  by_contra! hlt
  have hfin : ENNReal.ofReal (f x) ≠ ∞ := ENNReal.ofReal_ne_top
  rcases eq_or_ne c ∞ with rfl | hctop
  · obtain ⟨q, hq⟩ := exists_rat_gt (ENNReal.ofReal (f x)).toReal
    have hq0 : 0 < (q : ℝ) := ENNReal.toReal_nonneg.trans_lt hq
    exact ((ENNReal.ofReal_lt_ofReal_iff hq0).mpr hq).not_ge
      (by simpa [ENNReal.ofReal_toReal hfin] using hx q ENNReal.ofReal_lt_top)
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (ENNReal.toReal_strict_mono hctop hlt)
    have hq0 : 0 < (q : ℝ) := ENNReal.toReal_nonneg.trans_lt hq1
    have hqc : ENNReal.ofReal (q : ℝ) < c := by
      rw [← ENNReal.ofReal_toReal hctop]
      exact (ENNReal.ofReal_lt_ofReal_iff (hq0.trans hq2)).mpr hq2
    exact ((ENNReal.ofReal_lt_ofReal_iff hq0).mpr hq1).not_ge
      (by simpa [ENNReal.ofReal_toReal hfin] using hx q hqc)
/-- Almost everywhere on `μ`, `essInfENNReal f μ ≤ ENNReal.ofReal (f x)`. -/
theorem essInfENNReal_le_ae (f : α → ℝ) (μ : Measure α) :
    ∀ᵐ x ∂μ, essInfENNReal f μ ≤ ENNReal.ofReal (f x) := le_essInfENNReal_iff.mp le_rfl
/-- Almost-everywhere congruence of `PaperLib.MeasureTheory.essSupENNReal`. -/
theorem essSupENNReal_congr_ae {f g : α → ℝ} {μ : Measure α} (hfg : f =ᵐ[μ] g) :
    essSupENNReal f μ = essSupENNReal g μ :=
  essSup_congr_ae (hfg.mono fun _ hx ↦ congrArg ENNReal.ofReal hx)
/-- Almost-everywhere congruence of `PaperLib.MeasureTheory.essInfENNReal`. -/
theorem essInfENNReal_congr_ae {f g : α → ℝ} {μ : Measure α} (hfg : f =ᵐ[μ] g) :
    essInfENNReal f μ = essInfENNReal g μ :=
  le_antisymm
    (le_essInfENNReal_iff.mpr ((essInfENNReal_le_ae f μ).mp (hfg.mono fun _ hx hle ↦ hx ▸ hle)))
    (le_essInfENNReal_iff.mpr
      ((essInfENNReal_le_ae g μ).mp (hfg.mono fun _ hx hle ↦ hx.symm ▸ hle)))
/-- On any nonzero measure `μ`, `essInfENNReal f μ ≤ essSupENNReal f μ`. -/
theorem essInfENNReal_le_essSupENNReal (f : α → ℝ) (μ : Measure α) [NeZero μ] :
    essInfENNReal f μ ≤ essSupENNReal f μ :=
  ((essInfENNReal_le_ae f μ).mp
    ((ae_le_essSupENNReal f μ).mono fun _ hsup hinf ↦ hinf.trans hsup)).exists.choose_spec
/-- On any nonzero measure `μ`, `essInfENNReal f μ < ∞`. -/
theorem essInfENNReal_lt_top (f : α → ℝ) (μ : Measure α) [NeZero μ] : essInfENNReal f μ < ∞ :=
  (essInfENNReal_le_ae f μ).exists.choose_spec.trans_lt ENNReal.ofReal_lt_top
/-- For a variable exponent `p`, `1 ≤ essInfENNReal p μ`. -/
theorem one_le_essInfENNReal (p : α → ℝ) [IsExponent p] (μ : Measure α) : 1 ≤ essInfENNReal p μ :=
  le_essInfENNReal_iff.mpr <| Eventually.of_forall fun x ↦ by
    simpa using ENNReal.ofReal_le_ofReal (IsExponent.one_le x)
/-- For a variable exponent `p` on a nonzero measure `μ`, `1 ≤ essSupENNReal p μ`. -/
theorem one_le_essSupENNReal (p : α → ℝ) [IsExponent p] (μ : Measure α) [NeZero μ] :
    1 ≤ essSupENNReal p μ := (one_le_essInfENNReal p μ).trans (essInfENNReal_le_essSupENNReal p μ)
/-- Evaluation of `PaperLib.MeasureTheory.essSupENNReal` on a constant function for nonzero `μ`. -/
@[simp] theorem essSupENNReal_const {μ : Measure α} [NeZero μ] (r : ℝ) :
    essSupENNReal (fun _ : α ↦ r) μ = ENNReal.ofReal r := essSup_const' _
/-- Evaluation of `PaperLib.MeasureTheory.essInfENNReal` on a constant function for nonzero `μ`. -/
@[simp] theorem essInfENNReal_const {μ : Measure α} [NeZero μ] (r : ℝ) :
    essInfENNReal (fun _ : α ↦ r) μ = ENNReal.ofReal r :=
  le_antisymm (essInfENNReal_le_ae (fun _ : α ↦ r) μ).exists.choose_spec
    (le_essInfENNReal_iff.mpr (Eventually.of_forall fun _ ↦ le_rfl))
/-- On the zero measure, `PaperLib.MeasureTheory.essSupENNReal` vanishes. -/
@[simp, grind =] theorem essSupENNReal_zero_measure (f : α → ℝ) :
    essSupENNReal f (0 : Measure α) = 0 := essSup_measure_zero
/-- On the zero measure, `PaperLib.MeasureTheory.essInfENNReal` equals `∞`. -/
@[simp, grind =] theorem essInfENNReal_zero_measure (f : α → ℝ) :
    essInfENNReal f (0 : Measure α) = ∞ := eq_top_iff.mpr (le_essInfENNReal_iff.mpr (by simp))
/-- Pointwise extended Hölder conjugate exponent `p'(x) ∈ ℝ≥0∞`: `∞` when `p x ≤ 1`, and
`ENNReal.ofReal (p x / (p x - 1))` when `1 < p x`. -/
def conjExponentENNReal {β : Type*} (p : β → ℝ) (x : β) : ℝ≥0∞ :=
  if p x ≤ 1 then ∞ else ENNReal.ofReal (p x / (p x - 1))
/-- Definitional unfolding of `PaperLib.MeasureTheory.conjExponentENNReal`. -/
theorem conjExponentENNReal_def {β : Type*} (p : β → ℝ) (x : β) :
    conjExponentENNReal p x = if p x ≤ 1 then ∞ else ENNReal.ofReal (p x / (p x - 1)) := by rfl
/-- Evaluation of `PaperLib.MeasureTheory.conjExponentENNReal` when `p x ≤ 1`. -/
@[simp] theorem conjExponentENNReal_of_le_one {β : Type*} {p : β → ℝ} {x : β} (hx : p x ≤ 1) :
    conjExponentENNReal p x = ∞ := by simp [conjExponentENNReal, hx]
/-- Evaluation of `PaperLib.MeasureTheory.conjExponentENNReal` when `1 < p x`. -/
theorem conjExponentENNReal_of_one_lt {β : Type*} {p : β → ℝ} {x : β} (hx : 1 < p x) :
    conjExponentENNReal p x = ENNReal.ofReal (p x / (p x - 1)) := by
  simp [conjExponentENNReal, hx.not_ge]
/-- Lower bound `1 ≤ conjExponentENNReal p x` whenever `1 ≤ p x`. -/
theorem one_le_conjExponentENNReal {β : Type*} {p : β → ℝ} {x : β} (hx : 1 ≤ p x) :
    1 ≤ conjExponentENNReal p x := by
  rcases hx.eq_or_lt with h1 | hgt
  · simp [conjExponentENNReal, ← h1]
  · rw [conjExponentENNReal_of_one_lt hgt, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_div (sub_pos.mpr hgt)).mpr (by linarith))
/-- Measurability of `PaperLib.MeasureTheory.conjExponentENNReal` for a variable exponent `p`. -/
@[fun_prop] theorem measurable_conjExponentENNReal (p : α → ℝ) [IsExponent p] :
    Measurable (conjExponentENNReal p) :=
  Measurable.ite (measurableSet_le IsExponent.measurable measurable_const) measurable_const
    ((IsExponent.measurable.div (IsExponent.measurable.sub measurable_const)).ennreal_ofReal)
/-- Extended Hölder reciprocity `(ENNReal.ofReal (p x))⁻¹ + (conjExponentENNReal p x)⁻¹ = 1`
whenever `1 ≤ p x`. -/
theorem inv_add_inv_conjExponentENNReal {β : Type*} {p : β → ℝ} {x : β} (hx : 1 ≤ p x) :
    (ENNReal.ofReal (p x))⁻¹ + (conjExponentENNReal p x)⁻¹ = 1 := by
  rcases hx.eq_or_lt with h1 | hgt
  · simp [conjExponentENNReal, ← h1]
  · have hsub : 0 < p x - 1 := sub_pos.mpr hgt
    have hp0 : 0 < p x := zero_lt_one.trans hgt
    rw [conjExponentENNReal_of_one_lt hgt, ← ENNReal.ofReal_inv_of_pos hp0,
      ← ENNReal.ofReal_inv_of_pos (div_pos hp0 hsub), inv_div,
      ← ENNReal.ofReal_add (inv_pos.mpr hp0).le (div_nonneg hsub.le hp0.le)]
    have hsum : (p x)⁻¹ + (p x - 1) / p x = 1 := by
      rw [← one_div, ← add_div, add_sub_cancel, div_self hp0.ne']
    rw [hsum, ENNReal.ofReal_one]

end Exponents

/-! ### 2. Unbounded-Exponent Modular and Membership API -/
section ModularAndMembership
variable {α : Type*} [MeasurableSpace α]
/-- Real-power `ENNReal.ofReal` representation of `MeasureTheory.eVarLpModular` on `ℝ`. -/
theorem eVarLpModular_eq_lintegral_ofReal {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (f : α → ℝ) (μ : Measure α) :
    eVarLpModular p f μ = ∫⁻ x, ENNReal.ofReal (|f x| ^ p x) ∂μ := lintegral_congr fun x ↦ by
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (f x)) (hp x)]
/-- Scaling identity identifying `eVarLpModular p (fun x ↦ f x / c) μ` with the integrand of
`MeasureTheory.eVarLpNorm` for `0 < c : ℝ≥0`. -/
theorem eVarLpModular_div_coe_eq (p : α → ℝ) (f : α → ℝ) (μ : Measure α)
    {c : ℝ≥0} (hc : 0 < c) :
    eVarLpModular p (fun x ↦ f x / (c : ℝ)) μ =
      ∫⁻ x, (‖f x‖ₑ / (c : ℝ≥0∞)) ^ p x ∂μ := by
  rw [eVarLpModular_def]
  refine lintegral_congr fun x ↦ ?_
  rw [eNorm_eq_nnNorm, nnNorm_div, NNReal.nnNorm_eq, ENNReal.coe_div hc.ne', ← eNorm_eq_nnNorm]
/-- Almost-everywhere measurability of the modular integrand `‖f x‖ₑ ^ p x`. -/
theorem aemeasurable_eVarLpModular_integrand {E : Type*} [SeminormedAddCommGroup E]
    {p : α → ℝ} [IsExponent p] {f : α → E} {μ : Measure α} (hf : AEStronglyMeasurable f μ) :
    AEMeasurable (fun x ↦ (‖f x‖ₑ) ^ p x) μ :=
  hf.eNorm.pow IsExponent.aemeasurable
/-- The modular of the zero function vanishes for any variable exponent `p`. -/
@[simp, grind =] theorem eVarLpModular_zero {E : Type*} [SeminormedAddCommGroup E]
    (p : α → ℝ) [IsExponent p] (μ : Measure α) :
    eVarLpModular p (0 : α → E) μ = 0 := by
  simp [eVarLpModular_def, ENNReal.zero_rpow_of_pos (IsExponent.pos _)]
/-- The modular vanishes identically on the zero measure. -/
@[simp, grind =] theorem eVarLpModular_zero_measure {E : Type*} [SeminormedAddCommGroup E]
    (p : α → ℝ) (f : α → E) : eVarLpModular p f (0 : Measure α) = 0 := by
  simp [eVarLpModular_def]
/-- Negation invariance of `MeasureTheory.eVarLpModular`. -/
@[simp, grind =] theorem eVarLpModular_neg {E : Type*} [SeminormedAddCommGroup E]
    (p : α → ℝ) (f : α → E) (μ : Measure α) : eVarLpModular p (-f) μ = eVarLpModular p f μ := by
  simp [eVarLpModular_def]
/-- Pointwise absolute-value invariance of `MeasureTheory.eVarLpModular` on `ℝ`. -/
@[simp, grind =] theorem eVarLpModular_abs (p : α → ℝ) (f : α → ℝ) (μ : Measure α) :
    eVarLpModular p |f| μ = eVarLpModular p f μ := by
  simp [eVarLpModular_def, eNorm_eq_nnNorm]
/-- Almost-everywhere congruence of `MeasureTheory.eVarLpModular` in the exponent argument. -/
theorem eVarLpModular_congr_exponent_ae {E : Type*} [SeminormedAddCommGroup E]
    {p q : α → ℝ} {f : α → E} {μ : Measure α} (hpq : p =ᵐ[μ] q) :
    eVarLpModular p f μ = eVarLpModular q f μ :=
  lintegral_congr_ae (hpq.mono fun x hx ↦ congrArg (fun r : ℝ ↦ (‖f x‖ₑ) ^ r) hx)
/-- Monotonicity of `MeasureTheory.eVarLpModular` under `μ`-a.e. pointwise domination. -/
theorem eVarLpModular_mono_ae {p : α → ℝ} [IsExponent p] {f g : α → ℝ} {μ : Measure α}
    (hfg : ∀ᵐ x ∂μ, |f x| ≤ |g x|) : eVarLpModular p f μ ≤ eVarLpModular p g μ :=
  lintegral_mono_ae <| hfg.mono fun x hx ↦
    ENNReal.rpow_le_rpow (by simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal hx)
      (IsExponent.nonneg x)
/-- Indicator identity `eVarLpModular p (s.indicator f) μ = eVarLpModular p f (μ.restrict s)`. -/
theorem eVarLpModular_indicator {E : Type*} [SeminormedAddCommGroup E]
    (p : α → ℝ) [IsExponent p] (f : α → E) (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) :
    eVarLpModular p (s.indicator f) μ = eVarLpModular p f (μ.restrict s) := by
  rw [eVarLpModular_def, eVarLpModular_def, ← lintegral_indicator hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hxs : x ∈ s <;> simp [hxs, ENNReal.zero_rpow_of_pos (IsExponent.pos x)]
/-- Balanced convexity of `MeasureTheory.eVarLpModular` for nonnegative weights `a + b ≤ 1`. -/
theorem eVarLpModular_convex_le_one {p : α → ℝ} [IsExponent p] {f g : α → ℝ} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    eVarLpModular p (fun x ↦ a * f x + b * g x) μ ≤
      ENNReal.ofReal a * eVarLpModular p f μ + ENNReal.ofReal b * eVarLpModular p g μ := by
  rcases (add_nonneg ha hb).eq_or_lt with hsum0 | hsum_pos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0; simp [show (fun _ : α ↦ (0 : ℝ)) = 0 from rfl]
  · rw [eVarLpModular_eq_lintegral_ofReal IsExponent.nonneg,
      eVarLpModular_eq_lintegral_ofReal IsExponent.nonneg,
      eVarLpModular_eq_lintegral_ofReal IsExponent.nonneg]
    set s : ℝ := a + b
    have hpt : ∀ x, ENNReal.ofReal (|a * f x + b * g x| ^ p x) ≤
        ENNReal.ofReal a * ENNReal.ofReal (|f x| ^ p x) +
          ENNReal.ofReal b * ENNReal.ofReal (|g x| ^ p x) := fun x ↦ by
      have hp1 : 1 ≤ p x := IsExponent.one_le x
      have hp0 : 0 ≤ p x := IsExponent.nonneg x
      have htri : |a * f x + b * g x| ≤ s * ((a / s) * |f x| + (b / s) * |g x|) := by
        calc |a * f x + b * g x| ≤ a * |f x| + b * |g x| := by
              simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
                abs_add_le (a * f x) (b * g x)
          _ = s * ((a / s) * |f x| + (b / s) * |g x|) := by
              rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hsum_pos.ne',
                ← mul_assoc, mul_div_cancel₀ _ hsum_pos.ne']
      have hw : a / s + b / s = 1 := by rw [← add_div, div_self hsum_pos.ne']
      have hconv := (convexOn_rpow hp1).2 (mem_Ici.mpr (abs_nonneg (f x)))
        (mem_Ici.mpr (abs_nonneg (g x))) (div_nonneg ha hsum_pos.le) (div_nonneg hb hsum_pos.le) hw
      simp only [smul_eq_mul] at hconv
      have hspow : s ^ p x ≤ s := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hsum_pos hab hp1
      have hreal : |a * f x + b * g x| ^ p x ≤ a * |f x| ^ p x + b * |g x| ^ p x := by
        calc |a * f x + b * g x| ^ p x
            ≤ (s * ((a / s) * |f x| + (b / s) * |g x|)) ^ p x :=
              Real.rpow_le_rpow (abs_nonneg _) htri hp0
          _ = s ^ p x * ((a / s) * |f x| + (b / s) * |g x|) ^ p x :=
              Real.mul_rpow hsum_pos.le (by positivity)
          _ ≤ s * ((a / s) * |f x| ^ p x + (b / s) * |g x| ^ p x) :=
              mul_le_mul hspow hconv (by positivity) hsum_pos.le
          _ = a * |f x| ^ p x + b * |g x| ^ p x := by
              rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hsum_pos.ne',
                ← mul_assoc, mul_div_cancel₀ _ hsum_pos.ne']
      exact (ENNReal.ofReal_le_ofReal hreal).trans_eq (by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb])
    have hm_left : AEMeasurable (fun x ↦ ENNReal.ofReal a * ENNReal.ofReal (|f x| ^ p x)) μ :=
      ((hf.norm.aemeasurable.pow IsExponent.aemeasurable).ennreal_ofReal).const_mul _
    refine (lintegral_mono hpt).trans_eq ?_
    rw [lintegral_add_left' hm_left, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
/-- Convexity of `MeasureTheory.eVarLpModular` for nonnegative weights `a + b = 1`. -/
theorem eVarLpModular_convex {p : α → ℝ} [IsExponent p] {f g : α → ℝ} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    eVarLpModular p (fun x ↦ a * f x + b * g x) μ ≤
      ENNReal.ofReal a * eVarLpModular p f μ + ENNReal.ofReal b * eVarLpModular p g μ :=
  eVarLpModular_convex_le_one hf ha hb hab.le
/-- Absolute-value invariance of `MeasureTheory.eVarLpNorm` on `ℝ`. -/
@[simp, grind =] theorem eVarLpNorm_abs (p : α → ℝ) (f : α → ℝ) (μ : Measure α) :
    eVarLpNorm p |f| μ = eVarLpNorm p f μ :=
  eVarLpNorm_congr_enorm_ae (Eventually.of_forall fun _ ↦ by simp [eNorm_eq_nnNorm])
/-- Closure of real `MeasureTheory.MemVarLp` under pointwise absolute value. -/
theorem MemVarLp.abs {p : α → ℝ} {f : α → ℝ} {μ : Measure α} (hf : MemVarLp p f μ) :
    MemVarLp p |f| μ := ⟨hf.1.norm, by simpa using hf.2⟩
private lemma eVarLpModular_div_mul_le_inv_mul {p : α → ℝ} [IsExponent p]
    (f : α → ℝ) (μ : Measure α) (r : ℝ) {M : ℝ≥0} (hM : 1 ≤ M) :
    eVarLpModular p (fun x ↦ f x / ((M : ℝ) * r)) μ ≤
      (M : ℝ≥0∞)⁻¹ * eVarLpModular p (fun x ↦ f x / r) μ := by
  have hMne : (M : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (zero_lt_one.trans_le hM).ne'
  have hpt : ∀ x, (‖f x / ((M : ℝ) * r)‖ₑ) ^ p x ≤
      (M : ℝ≥0∞)⁻¹ * (‖f x / r‖ₑ) ^ p x := fun x ↦ by
    have hdiv : f x / ((M : ℝ) * r) = (f x / r) / (M : ℝ) := by rw [mul_comm (M : ℝ) r, div_div]
    have hinv_pow : ((M : ℝ≥0∞)⁻¹) ^ p x ≤ (M : ℝ≥0∞)⁻¹ := by
      have h1 : (M : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (by exact_mod_cast hM)
      simpa using ENNReal.rpow_le_rpow_of_exponent_ge h1 (IsExponent.one_le x)
    rw [hdiv, eNorm_eq_nnNorm, nnNorm_div, NNReal.nnNorm_eq,
      ENNReal.coe_div (zero_lt_one.trans_le hM).ne', ← eNorm_eq_nnNorm, div_eq_mul_inv, mul_comm,
      ENNReal.mul_rpow_of_nonneg _ _ (IsExponent.nonneg x)]
    exact mul_le_mul_of_nonneg_right hinv_pow zero_le
  exact (lintegral_mono hpt).trans_eq (lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hMne))
/-- If `eVarLpModular p (fun x ↦ f x / r) μ < ∞` for some `r > 0`, then `eVarLpNorm p f μ < ∞`. -/
theorem eVarLpNorm_lt_top_of_modular_div_lt_top {p : α → ℝ} [IsExponent p]
    {f : α → ℝ} {μ : Measure α} {r : ℝ} (hr : 0 < r)
    (hmod : eVarLpModular p (fun x ↦ f x / r) μ < ∞) : eVarLpNorm p f μ < ∞ := by
  lift r to ℝ≥0 using hr.le with r₀
  have hr₀_pos : 0 < r₀ := by exact_mod_cast hr
  let M : ℝ≥0 := max 1 (eVarLpModular p (fun x ↦ f x / r₀) μ).toNNReal
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  have hMne : (M : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hMpos.ne'
  have hmod_le : eVarLpModular p (fun x ↦ f x / r₀) μ ≤ M := by
    rw [← ENNReal.coe_toNNReal hmod.ne]; exact ENNReal.coe_le_coe.mpr (le_max_right _ _)
  have hadm : eVarLpModular p (fun x ↦ f x / ((M * r₀ : ℝ≥0) : ℝ)) μ ≤ 1 :=
    (eVarLpModular_div_mul_le_inv_mul f μ r₀ hM1).trans <|
      (mul_le_mul_of_nonneg_left hmod_le zero_le).trans_eq
        (ENNReal.inv_mul_cancel hMne ENNReal.coe_ne_top)
  rw [eVarLpModular_div_coe_eq p f μ (mul_pos hMpos hr₀_pos)] at hadm
  exact (iInf₂_le_of_le (M * r₀) (mul_pos hMpos hr₀_pos) (iInf_le _ hadm)).trans_lt
    ENNReal.coe_lt_top
/-- Characterization of `MeasureTheory.MemVarLp` by finiteness of a rescaled modular (without
assuming `p` is bounded above):
`MemVarLp p f μ ↔ AEStronglyMeasurable f μ ∧ ∃ r > 0, eVarLpModular p (f / r) μ < ∞`. -/
theorem memVarLp_iff_exists_modular_lt_top {p : α → ℝ} [IsExponent p]
    {f : α → ℝ} {μ : Measure α} : MemVarLp p f μ ↔
      AEStronglyMeasurable f μ ∧ ∃ r : ℝ, 0 < r ∧ eVarLpModular p (fun x ↦ f x / r) μ < ∞ := by
  refine ⟨fun ⟨hf, hlt⟩ ↦ ⟨hf, ?_⟩, fun ⟨hf, r, hr, hmod⟩ ↦
    ⟨hf, eVarLpNorm_lt_top_of_modular_div_lt_top hr hmod⟩⟩
  simp only [eVarLpNorm_def, iInf_lt_iff, exists_prop] at hlt
  obtain ⟨c, hc0, hmod, _⟩ := hlt
  rw [← eVarLpModular_div_coe_eq p f μ hc0] at hmod
  exact ⟨c, NNReal.coe_pos.mpr hc0, hmod.trans_lt ENNReal.one_lt_top⟩

end ModularAndMembership

/-! ### 3. Unbounded-Exponent Luxemburg Norm Calculus, Sandwich, and Norm–Modular Convergence -/
section LuxemburgCalculus
variable {α : Type*} [MeasurableSpace α] {p : α → ℝ} [IsExponent p]
/-- **Threshold attainment** (without boundedness of `p`): for `0 < c` and `μ`-a.e. strongly
measurable `f`, `eVarLpNorm p f μ ≤ c ↔ eVarLpModular p (fun x ↦ f x / c) μ ≤ 1`. -/
theorem eVarLpNorm_le_coe_iff_of_isExponent {f : α → ℝ} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) {c : ℝ≥0} (hc : 0 < c) :
    eVarLpNorm p f μ ≤ (c : ℝ≥0∞) ↔ eVarLpModular p (fun x ↦ f x / c) μ ≤ 1 := by
  refine ⟨fun hle ↦ ?_, fun hint ↦
    iInf₂_le_of_le c hc (iInf_le _ ((eVarLpModular_div_coe_eq p f μ hc).symm.trans_le hint))⟩
  set cSeq : ℕ → ℝ≥0 := fun n ↦ c * (1 + ((n : ℝ≥0) + 1)⁻¹)
  have hc_lt : ∀ n, c < cSeq n := fun n ↦
    lt_mul_of_one_lt_right hc (lt_add_of_pos_right 1 (inv_pos.mpr (by positivity)))
  have hseq_le : ∀ n, eVarLpModular p (fun x ↦ f x / cSeq n) μ ≤ 1 := fun n ↦ by
    have hlt := hle.trans_lt (ENNReal.coe_lt_coe.mpr (hc_lt n))
    simp only [eVarLpNorm_def, iInf_lt_iff, exists_prop] at hlt
    obtain ⟨d, hd0, hd_mod, hdc⟩ := hlt
    rw [← eVarLpModular_div_coe_eq p f μ hd0] at hd_mod
    refine (eVarLpModular_mono_ae (Eventually.of_forall fun x ↦ ?_)).trans hd_mod
    simp only [abs_div, NNReal.abs_eq]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (NNReal.coe_pos.mpr hd0)
      (NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp hdc.le))
  have hae_meas : ∀ n, AEMeasurable (fun x ↦ (‖f x / (cSeq n : ℝ)‖ₑ) ^ p x) μ := fun n ↦
    aemeasurable_eVarLpModular_integrand ((hf.const_smul (cSeq n : ℝ)⁻¹).congr
      (Eventually.of_forall fun x ↦ (div_eq_inv_mul (f x) _).symm))
  have hmono : ∀ x, Monotone (fun n ↦ (‖f x / (cSeq n : ℝ)‖ₑ) ^ p x) := fun x m n hmn ↦ by
    refine ENNReal.rpow_le_rpow (by
      rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ENNReal.coe_le_coe]
      simp only [nnNorm_div, NNReal.nnNorm_eq]
      exact div_le_div_of_nonneg_left zero_le (hc.trans (hc_lt n)) (mul_le_mul_of_nonneg_left
        (add_le_add_right (inv_anti₀ (by positivity) (add_le_add_left (Nat.cast_le.mpr hmn) 1)) 1)
        zero_le)) (IsExponent.nonneg x)
  have hsup : ∀ x, (⨆ n, (‖f x / (cSeq n : ℝ)‖ₑ) ^ p x) = (‖f x / (c : ℝ)‖ₑ) ^ p x := fun x ↦ by
    have h1 : Tendsto (fun n : ℕ ↦ c * (1 + 1 / ((n : ℝ≥0) + 1))) atTop (𝓝 (c * (1 + 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
    have htend_c : Tendsto (fun n ↦ (cSeq n : ℝ)) atTop (𝓝 (c : ℝ)) :=
      NNReal.continuous_coe.continuousAt.tendsto.comp (by simpa [cSeq] using h1)
    have htend_nn : Tendsto (fun n ↦ ‖f x / (cSeq n : ℝ)‖₊ ^ p x) atTop
        (𝓝 (‖f x / (c : ℝ)‖₊ ^ p x)) :=
      (NNReal.continuousAt_rpow_const (Or.inr (IsExponent.nonneg x))).tendsto.comp
        ((tendsto_const_nhds.div htend_c (NNReal.coe_ne_zero.mpr hc.ne')).nnNorm)
    have htend_val : Tendsto (fun n ↦ (‖f x / (cSeq n : ℝ)‖ₑ) ^ p x) atTop
        (𝓝 ((‖f x / (c : ℝ)‖ₑ) ^ p x)) := by
      simpa [eNorm_eq_nnNorm, ENNReal.coe_rpow_of_nonneg _ (IsExponent.nonneg x)] using
        ENNReal.tendsto_coe.mpr htend_nn
    exact tendsto_nhds_unique
      (tendsto_atTop_ciSup (hmono x) ⟨(‖f x / (c : ℝ)‖ₑ) ^ p x, by
        rintro _ ⟨n, rfl⟩
        refine ENNReal.rpow_le_rpow (by
          rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ENNReal.coe_le_coe]
          simp only [nnNorm_div, NNReal.nnNorm_eq]
          exact div_le_div_of_nonneg_left zero_le hc (hc_lt n).le) (IsExponent.nonneg x)⟩) htend_val
  have hmct := lintegral_iSup' hae_meas (Eventually.of_forall hmono)
  simp_rw [hsup] at hmct; rw [eVarLpModular_def, hmct]; exact iSup_le hseq_le
/-- Real-threshold version of `PaperLib.MeasureTheory.eVarLpNorm_le_coe_iff_of_isExponent` for
`0 < r`. -/
theorem eVarLpNorm_le_ofReal_iff {f : α → ℝ} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) {r : ℝ} (hr : 0 < r) :
    eVarLpNorm p f μ ≤ ENNReal.ofReal r ↔ eVarLpModular p (fun x ↦ f x / r) μ ≤ 1 := by
  lift r to ℝ≥0 using hr.le with c
  simpa using eVarLpNorm_le_coe_iff_of_isExponent (p := p) hf (by exact_mod_cast hr : 0 < c)
/-- **Unit-ball characterization** (without boundedness of `p`):
`eVarLpNorm p f μ ≤ 1 ↔ eVarLpModular p f μ ≤ 1`. -/
theorem eVarLpNorm_le_one_iff_of_isExponent {f : α → ℝ} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) :
    eVarLpNorm p f μ ≤ 1 ↔ eVarLpModular p f μ ≤ 1 := by
  simpa using eVarLpNorm_le_coe_iff_of_isExponent (p := p) hf zero_lt_one
/-- **Modular attainment at the Luxemburg norm** when `0 < eVarLpNorm p f μ < ∞`. -/
theorem eVarLpModular_div_eVarLpNorm_le_one_of_isExponent {f : α → ℝ} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) (h0 : eVarLpNorm p f μ ≠ 0)
    (htop : eVarLpNorm p f μ ≠ ∞) :
    eVarLpModular p (fun x ↦ f x / (eVarLpNorm p f μ).toReal) μ ≤ 1 :=
  (eVarLpNorm_le_ofReal_iff hf (ENNReal.toReal_pos h0 htop)).mp
    (ENNReal.ofReal_toReal htop).symm.le
/-- **Nullity characterization** (without boundedness of `p`):
`eVarLpNorm p f μ = 0 ↔ f =ᵐ[μ] 0`. -/
theorem eVarLpNorm_eq_zero_iff_of_isExponent {f : α → ℝ} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) : eVarLpNorm p f μ = 0 ↔ f =ᵐ[μ] 0 := by
  constructor
  · intro h0
    have h_eps : ∀ ε : ℝ≥0, 0 < ε → μ {x | (ε : ℝ) ≤ |f x|} = 0 := fun ε hε ↦ by
      by_contra hμ_ne
      obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, 1 < (M : ℝ≥0∞) * μ {x | (ε : ℝ) ≤ |f x|} := by
        rcases eq_or_ne (μ {x | (ε : ℝ) ≤ |f x|}) ∞ with htop | hfin
        · exact ⟨1, by rw [htop, ENNReal.coe_one, one_mul]; exact ENNReal.one_lt_top⟩
        · lift μ {x | (ε : ℝ) ≤ |f x|} to ℝ≥0 using hfin with m
          have hm0 : 0 < m := pos_iff_ne_zero.mpr (by exact_mod_cast hμ_ne)
          exact ⟨2 / m, by rw [← ENNReal.coe_mul, div_mul_cancel₀ 2 hm0.ne']; norm_cast⟩
      let u : ℝ≥0 := max 2 (M + 1)
      have hu1 : (1 : ℝ) ≤ u := one_le_two.trans (by exact_mod_cast le_max_left 2 (M + 1))
      have hu0 : 0 < u := zero_lt_two.trans_le (le_max_left _ _)
      have hc : 0 < ε / u := div_pos hε hu0
      have hc_real : (0 : ℝ) < ((ε / u : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr hc
      have hint := (eVarLpNorm_le_coe_iff_of_isExponent (p := p) hf hc).mp (h0 ▸ zero_le)
      have hsub : {x | (ε : ℝ) ≤ |f x|} ⊆
          {x | (u : ℝ≥0∞) ≤ (‖f x / ((ε / u : ℝ≥0) : ℝ)‖ₑ) ^ p x} := by
        intro x (hx : (ε : ℝ) ≤ |f x|)
        have hquot : (u : ℝ) ≤ |f x / ((ε / u : ℝ≥0) : ℝ)| := by
          rw [abs_div, abs_of_pos hc_real, le_div_iff₀ hc_real, NNReal.coe_div,
            mul_div_left_comm, div_self (NNReal.coe_ne_zero.mpr hu0.ne'), mul_one]
          exact hx
        have hnn : (u : ℝ≥0∞) ≤ ‖f x / ((ε / u : ℝ≥0) : ℝ)‖ₑ := by
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal hquot
        calc (u : ℝ≥0∞) = (u : ℝ≥0∞) ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
          _ ≤ (u : ℝ≥0∞) ^ p x :=
              ENNReal.rpow_le_rpow_of_exponent_le (by exact_mod_cast hu1) (IsExponent.one_le x)
          _ ≤ (‖f x / ((ε / u : ℝ≥0) : ℝ)‖ₑ) ^ p x :=
              ENNReal.rpow_le_rpow hnn (IsExponent.nonneg x)
      have hMu : (M : ℝ≥0∞) ≤ u := by exact_mod_cast (le_self_add.trans (le_max_right 2 (M + 1)))
      have hm_div : AEStronglyMeasurable (fun x ↦ f x / ((ε / u : ℝ≥0) : ℝ)) μ :=
        (hf.const_smul (((ε / u : ℝ≥0) : ℝ))⁻¹).congr
          (Eventually.of_forall fun x ↦ (div_eq_inv_mul (f x) _).symm)
      have hge := (mul_le_mul_of_nonneg_right hMu zero_le).trans <|
        (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans <|
          mul_meas_ge_le_lintegral₀ (aemeasurable_eVarLpModular_integrand hm_div) u
      exact (hM.trans_le (hge.trans hint)).false
    have hae : ∀ᵐ x ∂μ, ∀ n : ℕ, |f x| < (1 / ((n : ℝ≥0) + 1) : ℝ≥0) :=
      ae_all_iff.mpr fun n ↦ ae_iff.mpr (by simpa only [not_lt] using h_eps _ (by positivity))
    filter_upwards [hae] with x hx
    exact abs_eq_zero.mp <| le_antisymm (le_of_tendsto_of_tendsto' (b := atTop) tendsto_const_nhds
      (NNReal.continuous_coe.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat)
      fun n ↦ (hx n).le) (abs_nonneg _)
  · exact fun hae ↦ (eVarLpNorm_congr_ae hae).trans (eVarLpNorm_zero IsExponent.ae_pos)
/-- **Triangle inequality** for `MeasureTheory.eVarLpNorm` (without boundedness of `p`). -/
theorem eVarLpNorm_add_le_of_isExponent {f g : α → ℝ} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eVarLpNorm p (f + g) μ ≤ eVarLpNorm p f μ + eVarLpNorm p g μ := by
  have hzero : ∀ {u v : α → ℝ}, AEStronglyMeasurable u μ → eVarLpNorm p u μ = 0 →
      eVarLpNorm p (u + v) μ = eVarLpNorm p v μ := fun {u v} hu hu0 ↦
    eVarLpNorm_congr_ae <| ((eVarLpNorm_eq_zero_iff_of_isExponent hu).mp hu0).mono
      fun _ hx ↦ by simp [hx]
  rcases eq_or_ne (eVarLpNorm p f μ) ∞ with hftop | hffin; · simp [hftop]
  rcases eq_or_ne (eVarLpNorm p g μ) ∞ with hgtop | hgfin; · simp [hgtop]
  rcases eq_or_ne (eVarLpNorm p f μ) 0 with hf0 | hf0; · rw [hf0, zero_add, hzero hf hf0]
  rcases eq_or_ne (eVarLpNorm p g μ) 0 with hg0 | hg0
  · rw [hg0, add_zero, add_comm f g, hzero hg hg0]
  lift eVarLpNorm p f μ to ℝ≥0 using hffin with a ha
  lift eVarLpNorm p g μ to ℝ≥0 using hgfin with b hb
  have ha0 : 0 < a := ENNReal.coe_pos.mp (pos_iff_ne_zero.mpr hf0)
  have hb0 : 0 < b := ENNReal.coe_pos.mp (pos_iff_ne_zero.mpr hg0)
  have hab0 : 0 < a + b := add_pos ha0 hb0
  rw [← ENNReal.coe_add, eVarLpNorm_le_coe_iff_of_isExponent (hf.add hg) hab0]
  have hint_f := (eVarLpNorm_le_coe_iff_of_isExponent hf ha0).mp ha.symm.le
  have hint_g := (eVarLpNorm_le_coe_iff_of_isExponent hg hb0).mp hb.symm.le
  have hw : (a : ℝ) / (a + b : ℝ≥0) + (b : ℝ) / (a + b : ℝ≥0) = 1 := by
    rw [← add_div, ← NNReal.coe_add, div_self (NNReal.coe_pos.mpr hab0).ne']
  have hfn : (fun x ↦ (f + g) x / ((a + b : ℝ≥0) : ℝ)) = fun x ↦
      ((a : ℝ) / (a + b : ℝ≥0)) * (f x / a) + ((b : ℝ) / (a + b : ℝ≥0)) * (g x / b) := by
    ext x; simp only [Pi.add_apply, div_mul_div_comm, mul_comm (a : ℝ), mul_comm (b : ℝ),
      mul_div_mul_right _ _ (NNReal.coe_pos.mpr ha0).ne',
      mul_div_mul_right _ _ (NNReal.coe_pos.mpr hb0).ne', add_div]
  have hf_div : AEStronglyMeasurable (fun x ↦ f x / (a : ℝ)) μ :=
    (hf.const_smul (a : ℝ)⁻¹).congr (Eventually.of_forall fun x ↦ (div_eq_inv_mul (f x) _).symm)
  rw [hfn]; refine (eVarLpModular_convex hf_div (by positivity) (by positivity) hw).trans ?_
  calc ENNReal.ofReal ((a : ℝ) / (a + b : ℝ≥0)) * eVarLpModular p (fun x ↦ f x / a) μ +
        ENNReal.ofReal ((b : ℝ) / (a + b : ℝ≥0)) * eVarLpModular p (fun x ↦ g x / b) μ
      ≤ ENNReal.ofReal ((a : ℝ) / (a + b : ℝ≥0)) * 1 +
          ENNReal.ofReal ((b : ℝ) / (a + b : ℝ≥0)) * 1 := by gcongr
    _ = 1 := by
        rw [mul_one, mul_one, ← ENNReal.ofReal_add (by positivity) (by positivity), hw,
          ENNReal.ofReal_one]
/-- If `eVarLpNorm p f μ ≤ 1`, then `eVarLpModular p f μ ≤ eVarLpNorm p f μ`. -/
theorem eVarLpModular_le_eVarLpNorm_of_le_one {f : α → ℝ} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) (hle : eVarLpNorm p f μ ≤ 1) :
    eVarLpModular p f μ ≤ eVarLpNorm p f μ := by
  rcases eq_or_ne (eVarLpNorm p f μ) 0 with h0 | h0
  · rw [h0, eVarLpModular_congr_ae ((eVarLpNorm_eq_zero_iff_of_isExponent hf).mp h0)]; simp
  · have htop : eVarLpNorm p f μ ≠ ∞ := (hle.trans_lt ENNReal.one_lt_top).ne
    set c : ℝ := (eVarLpNorm p f μ).toReal
    have hc0 : 0 < c := ENNReal.toReal_pos h0 htop
    have hc1 : c ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top hle
    have hpt : ∀ x, (‖f x‖ₑ) ^ p x ≤
        ENNReal.ofReal c * (‖f x / c‖ₑ) ^ p x := fun x ↦ by
      have heq : f x = c * (f x / c) := (mul_div_cancel₀ (f x) hc0.ne').symm
      have hcpow : ENNReal.ofReal c ^ p x ≤ ENNReal.ofReal c := by
        simpa using ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.ofReal_le_one.mpr hc1)
          (IsExponent.one_le x)
      conv_lhs => rw [heq]
      rw [eNorm_eq_nnNorm, nnNorm_mul, ENNReal.coe_mul, ← eNorm_eq_nnNorm, ← eNorm_eq_nnNorm,
        Real.eNorm_eq_ofReal_abs, abs_of_pos hc0,
        ENNReal.mul_rpow_of_nonneg _ _ (IsExponent.nonneg x)]
      exact mul_le_mul_of_nonneg_right hcpow zero_le
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_toReal htop]
    exact (mul_le_mul_of_nonneg_left (eVarLpModular_div_eVarLpNorm_le_one_of_isExponent hf h0 htop)
      zero_le).trans_eq (mul_one _)
/-- If `1 ≤ eVarLpModular p f μ`, then `eVarLpNorm p f μ ≤ eVarLpModular p f μ`. -/
theorem eVarLpNorm_le_eVarLpModular_of_one_le_modular {f : α → ℝ} {μ : Measure α}
    (hle : 1 ≤ eVarLpModular p f μ) : eVarLpNorm p f μ ≤ eVarLpModular p f μ := by
  rcases eq_or_ne (eVarLpModular p f μ) ∞ with htop | hfin
  · simp [htop]
  · lift eVarLpModular p f μ to ℝ≥0 using hfin with M hM
    have hM1 : 1 ≤ M := ENNReal.one_le_coe_iff.mp (hM ▸ hle)
    have hM0 : 0 < M := zero_lt_one.trans_le hM1
    have hadm : eVarLpModular p (fun x ↦ f x / M) μ ≤ 1 := by
      have h := eVarLpModular_div_mul_le_inv_mul (p := p) f μ 1 hM1
      simp only [mul_one, div_one, ← hM] at h
      exact h.trans_eq (ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hM0.ne')
        ENNReal.coe_ne_top)
    rw [eVarLpModular_div_coe_eq p f μ hM0] at hadm
    exact iInf₂_le_of_le M hM0 (iInf_le _ hadm)
/-- If `1 < eVarLpNorm p f μ`, then `eVarLpNorm p f μ ≤ eVarLpModular p f μ`. -/
theorem eVarLpNorm_le_eVarLpModular_of_one_lt {f : α → ℝ} {μ : Measure α}
    (hlt : 1 < eVarLpNorm p f μ) : eVarLpNorm p f μ ≤ eVarLpModular p f μ := by
  refine eVarLpNorm_le_eVarLpModular_of_one_le_modular ?_
  by_contra! hmod_lt
  exact hlt.not_ge (iInf₂_le_of_le 1 zero_lt_one (iInf_le _ (by simpa [eVarLpModular_def] using
    hmod_lt.le)))
/-- **Unit-sphere modular attainment** when `essSupENNReal p μ < ∞`: if
`eVarLpNorm p f μ = 1`, then `eVarLpModular p f μ = 1`. -/
theorem eVarLpModular_eq_one_of_eVarLpNorm_eq_one {f : α → ℝ} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) (hsup : essSupENNReal p μ < ∞)
    (hnorm : eVarLpNorm p f μ = 1) : eVarLpModular p f μ = 1 := by
  refine le_antisymm ((eVarLpNorm_le_one_iff_of_isExponent hf).mp hnorm.le) ?_
  by_contra! hlt1
  have hne0 : eVarLpModular p f μ ≠ 0 := fun hmod0 ↦ by
    have hae0 := (lintegral_eq_zero_iff' (aemeasurable_eVarLpModular_integrand hf)).mp hmod0
    have hf0 : f =ᵐ[μ] 0 := hae0.mono fun x hx ↦ eNorm_eq_zero.mp <|
      by_contra fun hne ↦ (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne) eNorm_ne_top).ne' hx
    exact one_ne_zero (hnorm.symm.trans ((eVarLpNorm_eq_zero_iff_of_isExponent hf).mpr hf0))
  set m : ℝ := (eVarLpModular p f μ).toReal
  have hm0 : 0 < m := ENNReal.toReal_pos hne0 (hlt1.trans ENNReal.one_lt_top).ne
  have hm1 : m < 1 := by
    simpa using (ENNReal.toReal_lt_toReal (hlt1.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).mpr
      hlt1
  set P : ℝ := max 1 (essSupENNReal p μ).toReal
  have hP0 : 0 < P := zero_lt_one.trans_le (le_max_left _ _)
  set c : ℝ := m ^ (1 / P)
  have hc0 : 0 < c := Real.rpow_pos_of_pos hm0 _
  have hc1 : c < 1 := Real.rpow_lt_one hm0.le hm1 (one_div_pos.mpr hP0)
  have hcP : c⁻¹ ^ P = m⁻¹ := by
    dsimp [c]; rw [← Real.inv_rpow hm0.le, ← Real.rpow_mul (inv_nonneg.mpr hm0.le),
      one_div_mul_cancel hP0.ne', Real.rpow_one]
  have haeP : ∀ᵐ x ∂μ, p x ≤ P := (ae_le_essSupENNReal p μ).mono fun x hx ↦
    (by simpa [ENNReal.toReal_ofReal (IsExponent.nonneg x)] using
      ENNReal.toReal_mono hsup.ne hx : p x ≤ (essSupENNReal p μ).toReal).trans (le_max_right _ _)
  have hae_bound : ∀ᵐ x ∂μ, (‖f x / c‖ₑ) ^ p x ≤
      ENNReal.ofReal m⁻¹ * (‖f x‖ₑ) ^ p x := haeP.mono fun x hpx ↦ by
    have hpow_le : c⁻¹ ^ p x ≤ m⁻¹ := hcP ▸ Real.rpow_le_rpow_of_exponent_le
      ((one_le_inv₀ hc0).mpr hc1.le) hpx
    rw [div_eq_mul_inv, eNorm_eq_nnNorm, nnNorm_mul, ENNReal.coe_mul, ← eNorm_eq_nnNorm,
      ← eNorm_eq_nnNorm, ENNReal.mul_rpow_of_nonneg _ _ (IsExponent.nonneg x), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr hc0),
      ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hc0)]
    exact ENNReal.ofReal_le_ofReal hpow_le
  have hmod_c : eVarLpModular p (fun x ↦ f x / c) μ ≤ 1 := by
    refine (lintegral_mono_ae hae_bound).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    change ENNReal.ofReal m⁻¹ * eVarLpModular p f μ ≤ 1
    rw [← ENNReal.ofReal_toReal (hlt1.trans ENNReal.one_lt_top).ne,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hm0.le), inv_mul_cancel₀ hm0.ne', ENNReal.ofReal_one]
  have hle_c := (eVarLpNorm_le_ofReal_iff hf hc0).mpr hmod_c
  rw [hnorm] at hle_c; exact hc1.not_ge (ENNReal.one_le_ofReal.mp hle_c)
/-- When `essSupENNReal p μ < ∞` and `1 ≤ eVarLpNorm p f μ`, one has
`eVarLpNorm p f μ ≤ eVarLpModular p f μ`. -/
theorem eVarLpNorm_le_eVarLpModular_of_one_le {f : α → ℝ} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) (hsup : essSupENNReal p μ < ∞)
    (hle : 1 ≤ eVarLpNorm p f μ) : eVarLpNorm p f μ ≤ eVarLpModular p f μ := by
  rcases hle.eq_or_lt with h1 | hgt
  · rw [← h1, eVarLpModular_eq_one_of_eVarLpNorm_eq_one hf hsup h1.symm]
  · exact eVarLpNorm_le_eVarLpModular_of_one_lt hgt
private lemma unit_rescaled_sandwich_aux {f : α → ℝ} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) (hsup : essSupENNReal p μ < ∞)
    (h0 : eVarLpNorm p f μ ≠ 0) (htop : eVarLpNorm p f μ ≠ ∞) {q₁ q₂ : ℝ}
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (hpow : ∀ᵐ x ∂μ, eVarLpNorm p f μ ^ q₁ ≤ eVarLpNorm p f μ ^ p x ∧
      eVarLpNorm p f μ ^ p x ≤ eVarLpNorm p f μ ^ q₂) :
    eVarLpNorm p f μ ^ q₁ ≤ eVarLpModular p f μ ∧
      eVarLpModular p f μ ≤ eVarLpNorm p f μ ^ q₂ := by
  set c : ℝ≥0∞ := eVarLpNorm p f μ
  have hc_pos : 0 < c.toReal := ENNReal.toReal_pos h0 htop
  let g : α → ℝ := c.toReal⁻¹ • f
  have hg_norm : eVarLpNorm p g μ = 1 := by
    rw [eVarLpNorm_const_smul IsExponent.ae_pos, Real.eNorm_eq_ofReal_abs,
      abs_of_pos (inv_pos.mpr hc_pos), ENNReal.ofReal_inv_of_pos hc_pos, ENNReal.ofReal_toReal htop]
    exact ENNReal.inv_mul_cancel h0 htop
  have hg_mod : eVarLpModular p g μ = 1 :=
    eVarLpModular_eq_one_of_eVarLpNorm_eq_one (hf.const_smul _) hsup hg_norm
  have hpt : ∀ x, (‖f x‖ₑ) ^ p x = c ^ p x * (‖g x‖ₑ) ^ p x := fun x ↦ by
    have hfx : f x = c.toReal * g x := by simp [g, mul_inv_cancel_left₀ hc_pos.ne']
    conv_lhs => rw [hfx]
    rw [eNorm_eq_nnNorm, nnNorm_mul, ENNReal.coe_mul, ← eNorm_eq_nnNorm, ← eNorm_eq_nnNorm,
      Real.eNorm_eq_ofReal_abs, abs_of_pos hc_pos, ENNReal.ofReal_toReal htop,
      ENNReal.mul_rpow_of_nonneg _ _ (IsExponent.nonneg x)]
  refine ⟨?_, ?_⟩
  · calc c ^ q₁ = ∫⁻ x, c ^ q₁ * (‖g x‖ₑ) ^ p x ∂μ := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq₁ htop),
            ← eVarLpModular_def, hg_mod, mul_one]
      _ ≤ eVarLpModular p f μ := lintegral_mono_ae (hpow.mono fun x ⟨h1, _⟩ ↦ by
          rw [hpt x]; exact mul_le_mul_of_nonneg_right h1 zero_le)
  · calc eVarLpModular p f μ ≤ ∫⁻ x, c ^ q₂ * (‖g x‖ₑ) ^ p x ∂μ :=
          lintegral_mono_ae (hpow.mono fun x ⟨_, h2⟩ ↦ by
            rw [hpt x]; exact mul_le_mul_of_nonneg_right h2 zero_le)
      _ = c ^ q₂ := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq₂ htop),
            ← eVarLpModular_def, hg_mod, mul_one]
/-- **Two-sided unit-ball modular–norm power sandwich** when `[NeZero μ]` and
`essSupENNReal p μ < ∞`: if `eVarLpNorm p f μ ≤ 1`, then
`eVarLpNorm p f μ ^ p_+ ≤ eVarLpModular p f μ ≤ eVarLpNorm p f μ ^ p_-`. -/
theorem eVarLpModular_sandwich_of_le_one {f : α → ℝ} {μ : Measure α} [NeZero μ]
    (hf : AEStronglyMeasurable f μ) (hsup : essSupENNReal p μ < ∞)
    (hle : eVarLpNorm p f μ ≤ 1) :
    eVarLpNorm p f μ ^ (essSupENNReal p μ).toReal ≤ eVarLpModular p f μ ∧
      eVarLpModular p f μ ≤ eVarLpNorm p f μ ^ (essInfENNReal p μ).toReal := by
  have hp_inf1 : 1 ≤ (essInfENNReal p μ).toReal := by
    simpa using ENNReal.toReal_mono (essInfENNReal_lt_top p μ).ne (one_le_essInfENNReal p μ)
  have hp_sup1 : 1 ≤ (essSupENNReal p μ).toReal := by
    simpa using ENNReal.toReal_mono hsup.ne (one_le_essSupENNReal p μ)
  rcases eq_or_ne (eVarLpNorm p f μ) 0 with h0 | h0
  · rw [h0, ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hp_sup1),
      ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hp_inf1),
      eVarLpModular_congr_ae ((eVarLpNorm_eq_zero_iff_of_isExponent hf).mp h0)]; simp
  · refine unit_rescaled_sandwich_aux hf hsup h0 (hle.trans_lt ENNReal.one_lt_top).ne
      (zero_le_one.trans hp_sup1) (zero_le_one.trans hp_inf1) ?_
    filter_upwards [essInfENNReal_le_ae p μ, ae_le_essSupENNReal p μ] with x h1 h2
    exact ⟨ENNReal.rpow_le_rpow_of_exponent_ge hle (by
        simpa [ENNReal.toReal_ofReal (IsExponent.nonneg x)] using ENNReal.toReal_mono hsup.ne h2),
      ENNReal.rpow_le_rpow_of_exponent_ge hle (by
        simpa [ENNReal.toReal_ofReal (IsExponent.nonneg x)] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top h1)⟩
/-- **Two-sided exterior modular–norm power sandwich** when `[NeZero μ]` and
`essSupENNReal p μ < ∞`: if `1 ≤ eVarLpNorm p f μ`, then
`eVarLpNorm p f μ ^ p_- ≤ eVarLpModular p f μ ≤ eVarLpNorm p f μ ^ p_+`. -/
theorem eVarLpModular_sandwich_of_one_le {f : α → ℝ} {μ : Measure α} [NeZero μ]
    (hf : AEStronglyMeasurable f μ) (hsup : essSupENNReal p μ < ∞)
    (hle : 1 ≤ eVarLpNorm p f μ) :
    eVarLpNorm p f μ ^ (essInfENNReal p μ).toReal ≤ eVarLpModular p f μ ∧
      eVarLpModular p f μ ≤ eVarLpNorm p f μ ^ (essSupENNReal p μ).toReal := by
  have hp_inf1 : 1 ≤ (essInfENNReal p μ).toReal := by
    simpa using ENNReal.toReal_mono (essInfENNReal_lt_top p μ).ne (one_le_essInfENNReal p μ)
  have hp_sup1 : 1 ≤ (essSupENNReal p μ).toReal := by
    simpa using ENNReal.toReal_mono hsup.ne (one_le_essSupENNReal p μ)
  rcases eq_or_ne (eVarLpNorm p f μ) ∞ with htop | hfin
  · have hmod_top : eVarLpModular p f μ = ∞ := by
      by_contra hmod_ne
      exact (eVarLpNorm_lt_top_of_modular_div_lt_top (p := p) zero_lt_one
        (by simpa using lt_top_iff_ne_top.mpr hmod_ne)).ne htop
    rw [htop, hmod_top, ENNReal.top_rpow_of_pos (zero_lt_one.trans_le hp_inf1),
      ENNReal.top_rpow_of_pos (zero_lt_one.trans_le hp_sup1)]; exact ⟨le_rfl, le_rfl⟩
  · refine unit_rescaled_sandwich_aux hf hsup (zero_lt_one.trans_le hle).ne' hfin
      (zero_le_one.trans hp_inf1) (zero_le_one.trans hp_sup1) ?_
    filter_upwards [essInfENNReal_le_ae p μ, ae_le_essSupENNReal p μ] with x h1 h2
    exact ⟨ENNReal.rpow_le_rpow_of_exponent_le hle (by
        simpa [ENNReal.toReal_ofReal (IsExponent.nonneg x)] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top h1),
      ENNReal.rpow_le_rpow_of_exponent_le hle (by
        simpa [ENNReal.toReal_ofReal (IsExponent.nonneg x)] using ENNReal.toReal_mono hsup.ne h2)⟩
/-- **General norm–modular convergence equivalence**: for `μ`-a.e. strongly measurable functions
`F i`, `eVarLpNorm p (F i) μ → 0` iff `eVarLpModular p (r • F i) μ → 0` for all `r > 0`. -/
theorem tendsto_eVarLpNorm_zero_iff_forall_pos {ι : Type*} {l : Filter ι}
    {F : ι → α → ℝ} {μ : Measure α} (hF : ∀ i, AEStronglyMeasurable (F i) μ) :
    Tendsto (fun i ↦ eVarLpNorm p (F i) μ) l (𝓝 0) ↔
      ∀ r : ℝ, 0 < r → Tendsto (fun i ↦ eVarLpModular p (fun x ↦ r * F i x) μ) l (𝓝 0) := by
  constructor
  · intro htend r _
    have hsmul : Tendsto (fun i ↦ eVarLpNorm p (r • F i) μ) l (𝓝 0) := by
      simp_rw [eVarLpNorm_const_smul IsExponent.ae_pos]
      simpa using ENNReal.Tendsto.const_mul htend (Or.inr eNorm_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmul
      (Eventually.of_forall fun _ ↦ zero_le)
      ((hsmul.eventually (Iic_mem_nhds zero_lt_one)).mono fun i hi ↦
        eVarLpModular_le_eVarLpNorm_of_le_one ((hF i).const_smul r) hi)
  · intro hmod; rw [ENNReal.tendsto_nhds_zero]; intro ε hε
    rcases eq_or_ne ε ∞ with rfl | hεtop
    · exact Eventually.of_forall fun _ ↦ le_top
    · lift ε to ℝ≥0 using hεtop with c
      have hc0 : 0 < c := ENNReal.coe_pos.mp hε
      filter_upwards [(hmod (c : ℝ)⁻¹ (inv_pos.mpr (NNReal.coe_pos.mpr hc0))).eventually
        (Iic_mem_nhds zero_lt_one)] with i hi
      exact (eVarLpNorm_le_coe_iff_of_isExponent (hF i) hc0).mpr
        (by simpa [div_eq_inv_mul] using hi)
/-- **Bounded-exponent norm–modular convergence equivalence**: when `essSupENNReal p μ < ∞`,
`eVarLpNorm p (F i) μ → 0 ↔ eVarLpModular p (F i) μ → 0`. -/
theorem tendsto_eVarLpNorm_zero_iff_modular_of_essSup_lt_top {ι : Type*} {l : Filter ι}
    {F : ι → α → ℝ} {μ : Measure α} (hF : ∀ i, AEStronglyMeasurable (F i) μ)
    (hsup : essSupENNReal p μ < ∞) : Tendsto (fun i ↦ eVarLpNorm p (F i) μ) l (𝓝 0) ↔
      Tendsto (fun i ↦ eVarLpModular p (F i) μ) l (𝓝 0) := by
  rw [tendsto_eVarLpNorm_zero_iff_forall_pos hF]
  refine ⟨fun h ↦ by simpa using h 1 zero_lt_one, fun hmod r hr ↦ ?_⟩
  obtain rfl | _ := eq_zero_or_neZero μ
  · simp [tendsto_const_nhds]
  rcases le_or_gt r 1 with hr1 | hr1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmod
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun i ↦ ?_)
    refine eVarLpModular_mono_ae (Eventually.of_forall fun x ↦ ?_)
    rw [abs_mul, abs_of_pos hr]; exact mul_le_of_le_one_left (abs_nonneg _) hr1
  · set P : ℝ := (essSupENNReal p μ).toReal
    have haeP : ∀ᵐ x ∂μ, p x ≤ P := (ae_le_essSupENNReal p μ).mono fun x hx ↦ by
      simpa [P, ENNReal.toReal_ofReal (IsExponent.nonneg x)] using ENNReal.toReal_mono hsup.ne hx
    have hbound : ∀ i, eVarLpModular p (fun x ↦ r * F i x) μ ≤
        ENNReal.ofReal (r ^ P) * eVarLpModular p (F i) μ := fun i ↦ by
      have hae_i : ∀ᵐ x ∂μ, (‖r * F i x‖ₑ) ^ p x ≤
          ENNReal.ofReal (r ^ P) * (‖F i x‖ₑ) ^ p x := haeP.mono fun x hpx ↦ by
        rw [eNorm_eq_nnNorm, nnNorm_mul, ENNReal.coe_mul, ← eNorm_eq_nnNorm, ← eNorm_eq_nnNorm,
          ENNReal.mul_rpow_of_nonneg _ _ (IsExponent.nonneg x)]
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        rw [Real.eNorm_eq_ofReal_abs, abs_of_pos hr, ENNReal.ofReal_rpow_of_pos hr]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hr1.le hpx)
      exact (lintegral_mono_ae hae_i).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
    have hmul : Tendsto (fun i ↦ ENNReal.ofReal (r ^ P) * eVarLpModular p (F i) μ) l (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hmod (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall hbound)
/-- Closure of `MeasureTheory.MemVarLp` under addition (without boundedness of `p`). -/
theorem MemVarLp.add_of_isExponent {f g : α → ℝ} {μ : Measure α}
    (hf : MemVarLp p f μ) (hg : MemVarLp p g μ) : MemVarLp p (f + g) μ :=
  ⟨hf.1.add hg.1,
    (eVarLpNorm_add_le_of_isExponent hf.1 hg.1).trans_lt (ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩)⟩
/-- Closure of `MeasureTheory.MemVarLp` under subtraction (without boundedness of `p`). -/
theorem MemVarLp.sub_of_isExponent {f g : α → ℝ} {μ : Measure α}
    (hf : MemVarLp p f μ) (hg : MemVarLp p g μ) : MemVarLp p (f - g) μ := by
  simpa [sub_eq_add_neg] using MemVarLp.add_of_isExponent hf hg.neg
/-- Solid domination stability of `MeasureTheory.MemVarLp`. -/
theorem MemVarLp.of_ae_le {f g : α → ℝ} {μ : Measure α}
    (hg : MemVarLp p g μ) (hf : AEStronglyMeasurable f μ) (hfg : ∀ᵐ x ∂μ, |f x| ≤ |g x|) :
    MemVarLp p f μ :=
  ⟨hf, (eVarLpNorm_mono_ae IsExponent.ae_nonneg (hfg.mono fun _ hx ↦ by
    simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal hx)).trans_lt hg.2⟩
/-- Closure of `MeasureTheory.MemVarLp` under measurable set indicators. -/
theorem MemVarLp.indicator_of_isExponent {f : α → ℝ} {μ : Measure α} {s : Set α}
    (hs : MeasurableSet s) (hf : MemVarLp p f μ) : MemVarLp p (s.indicator f) μ :=
  MemVarLp.of_ae_le hf (hf.1.indicator hs) (Eventually.of_forall fun x ↦ by
    by_cases hxs : x ∈ s <;> simp [hxs])
/-- Indicator of a finite-measure measurable set belongs to `MeasureTheory.MemVarLp`. -/
theorem memVarLp_indicator_one {μ : Measure α} {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s < ∞) : MemVarLp p (s.indicator (1 : α → ℝ)) μ := by
  refine memVarLp_iff_exists_modular_lt_top.mpr
    ⟨aestronglyMeasurable_const.indicator hs, 1, zero_lt_one, ?_⟩
  have heq : (fun x ↦ s.indicator (1 : α → ℝ) x / (1 : ℝ)) = s.indicator (1 : α → ℝ) := by
    ext; simp
  rw [heq, eVarLpModular_indicator p (1 : α → ℝ) μ hs]; simpa [eVarLpModular_def] using hμs
end LuxemburgCalculus

/-! ### 4. The Normed Solid Riesz Space `VariableExponentLp p μ` -/
section VariableLpSpace
variable {α : Type*} [MeasurableSpace α]
/-- The `ℝ`-submodule of `α →ₘ[μ] ℝ` consisting of classes with `eVarLpNorm p f μ < ∞`. -/
def variableLpSubmodule (p : α → ℝ) [IsExponent p] (μ : Measure α) : Submodule ℝ (α →ₘ[μ] ℝ) where
  carrier := {f : α →ₘ[μ] ℝ | eVarLpNorm p f μ < ∞}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, eVarLpNorm_congr_ae AEEqFun.coeFn_zero,
      eVarLpNorm_zero IsExponent.ae_pos]
    exact ENNReal.zero_lt_top
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, eVarLpNorm_congr_ae (AEEqFun.coeFn_add f g)]
    exact (eVarLpNorm_add_le_of_isExponent f.aestronglyMeasurable g.aestronglyMeasurable).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)
  smul_mem' c f hf := by
    rw [Set.mem_ofPred_eq, eVarLpNorm_congr_ae (AEEqFun.coeFn_smul c f),
      eVarLpNorm_const_smul IsExponent.ae_pos]
    exact ENNReal.mul_lt_top eNorm_lt_top hf
/-- Membership characterization for `PaperLib.MeasureTheory.variableLpSubmodule`. -/
@[simp, grind =] theorem mem_variableLpSubmodule_iff {p : α → ℝ} [IsExponent p] {μ : Measure α}
    {f : α →ₘ[μ] ℝ} : f ∈ variableLpSubmodule p μ ↔ eVarLpNorm p f μ < ∞ := Iff.rfl
/-- The real variable-exponent Lebesgue space `L^{p(·)}(μ)` (without requiring an essential upper
bound on `p`), realized as the space of `μ`-a.e. equivalence classes `f : α →ₘ[μ] ℝ` with
`eVarLpNorm p f μ < ∞`. -/
@[ext]
structure VariableExponentLp (p : α → ℝ) [IsExponent p] (μ : Measure α) : Type _ where
  /-- Underlying `μ`-almost everywhere equivalence class in `α →ₘ[μ] ℝ`. -/
  toAEEqFun : α →ₘ[μ] ℝ
  /-- Finiteness of the extended Luxemburg norm. -/
  eVarLpNorm_lt_top' : eVarLpNorm p toAEEqFun μ < ∞
/-- Construct an element of `VariableExponentLp p μ` from a function satisfying
`MemVarLp p f μ`. -/
def MemVarLp.toVariableExponentLp {p : α → ℝ} [IsExponent p] {f : α → ℝ} {μ : Measure α}
    (hf : MemVarLp p f μ) : VariableExponentLp p μ where
  toAEEqFun := AEEqFun.mk f hf.aestronglyMeasurable
  eVarLpNorm_lt_top' :=
    (eVarLpNorm_congr_ae (AEEqFun.coeFn_mk f hf.aestronglyMeasurable)).trans_lt hf.2

namespace VariableExponentLp

variable {p : α → ℝ} [IsExponent p] {μ : Measure α}
instance instCoeFun : CoeFun (VariableExponentLp p μ) (fun _ ↦ α → ℝ) :=
  ⟨fun f ↦ (f.toAEEqFun : α → ℝ)⟩
/-- Two elements of `VariableExponentLp p μ` are equal if and only if they agree `μ`-almost
everywhere. -/
theorem coeFn_inj {f g : VariableExponentLp p μ} : f = g ↔ (f : α → ℝ) =ᵐ[μ] g :=
  ⟨fun h ↦ h ▸ EventuallyEq.rfl, fun h ↦ VariableExponentLp.ext (AEEqFun.ext h)⟩
/-- Every representative of `f : VariableExponentLp p μ` is strongly measurable. -/
@[fun_prop] protected theorem stronglyMeasurable (f : VariableExponentLp p μ) :
    StronglyMeasurable f := f.toAEEqFun.stronglyMeasurable
/-- Every representative of `f : VariableExponentLp p μ` is `μ`-a.e. strongly measurable. -/
@[fun_prop] protected theorem aestronglyMeasurable (f : VariableExponentLp p μ) :
    AEStronglyMeasurable f μ := f.toAEEqFun.aestronglyMeasurable
/-- Every `f : VariableExponentLp p μ` has finite extended Luxemburg norm. -/
theorem eVarLpNorm_lt_top (f : VariableExponentLp p μ) : eVarLpNorm p f μ < ∞ :=
  f.eVarLpNorm_lt_top'
/-- Extended Luxemburg norm of `f : VariableExponentLp p μ` is not `∞`. -/
theorem eVarLpNorm_ne_top (f : VariableExponentLp p μ) : eVarLpNorm p f μ ≠ ∞ :=
  f.eVarLpNorm_lt_top.ne
/-- Every `f : VariableExponentLp p μ` satisfies `MemVarLp p f μ`. -/
protected theorem memVarLp (f : VariableExponentLp p μ) : MemVarLp p f μ :=
  ⟨f.aestronglyMeasurable, f.eVarLpNorm_lt_top⟩
/-- Almost-everywhere representative specification for `MemVarLp.toVariableExponentLp`. -/
theorem coeFn_toVariableExponentLp {f : α → ℝ} (hf : MemVarLp p f μ) :
    (MemVarLp.toVariableExponentLp hf : α → ℝ) =ᵐ[μ] f :=
  AEEqFun.coeFn_mk f hf.aestronglyMeasurable
instance instZero : Zero (VariableExponentLp p μ) :=
  ⟨⟨0, by exact (variableLpSubmodule p μ).zero_mem⟩⟩
instance instAdd : Add (VariableExponentLp p μ) :=
  ⟨fun f g ↦ ⟨f.toAEEqFun + g.toAEEqFun,
    by exact (variableLpSubmodule p μ).add_mem f.eVarLpNorm_lt_top' g.eVarLpNorm_lt_top'⟩⟩
instance instNeg : Neg (VariableExponentLp p μ) :=
  ⟨fun f ↦ ⟨-f.toAEEqFun, by exact (variableLpSubmodule p μ).neg_mem f.eVarLpNorm_lt_top'⟩⟩
instance instSub : Sub (VariableExponentLp p μ) :=
  ⟨fun f g ↦ ⟨f.toAEEqFun - g.toAEEqFun,
    by exact (variableLpSubmodule p μ).sub_mem f.eVarLpNorm_lt_top' g.eVarLpNorm_lt_top'⟩⟩
instance instSMul : SMul ℝ (VariableExponentLp p μ) :=
  ⟨fun c f ↦ ⟨c • f.toAEEqFun,
    by exact (variableLpSubmodule p μ).smul_mem c f.eVarLpNorm_lt_top'⟩⟩
instance instSMulNat : SMul ℕ (VariableExponentLp p μ) :=
  ⟨fun n f ↦ ⟨n • f.toAEEqFun,
    by exact (variableLpSubmodule p μ).toAddSubgroup.nsmul_mem f.eVarLpNorm_lt_top' n⟩⟩
instance instSMulInt : SMul ℤ (VariableExponentLp p μ) :=
  ⟨fun z f ↦ ⟨z • f.toAEEqFun,
    by exact (variableLpSubmodule p μ).toAddSubgroup.zsmul_mem f.eVarLpNorm_lt_top' z⟩⟩
@[simp, grind =] theorem toAEEqFun_zero : (0 : VariableExponentLp p μ).toAEEqFun = 0 := rfl
@[simp, grind =] theorem toAEEqFun_add (f g : VariableExponentLp p μ) :
    (f + g).toAEEqFun = f.toAEEqFun + g.toAEEqFun := rfl
@[simp, grind =] theorem toAEEqFun_neg (f : VariableExponentLp p μ) :
    (-f).toAEEqFun = -f.toAEEqFun := rfl
@[simp, grind =] theorem toAEEqFun_sub (f g : VariableExponentLp p μ) :
    (f - g).toAEEqFun = f.toAEEqFun - g.toAEEqFun := rfl
@[simp, grind =] theorem toAEEqFun_smul (c : ℝ) (f : VariableExponentLp p μ) :
    (c • f).toAEEqFun = c • f.toAEEqFun := rfl
/-- Almost-everywhere evaluation of `0 : VariableExponentLp p μ`. -/
theorem coeFn_zero : ⇑(0 : VariableExponentLp p μ) =ᵐ[μ] 0 := AEEqFun.coeFn_zero
/-- Almost-everywhere evaluation of `f + g` in `VariableExponentLp p μ`. -/
theorem coeFn_add (f g : VariableExponentLp p μ) : ⇑(f + g) =ᵐ[μ] f + g :=
  AEEqFun.coeFn_add f.toAEEqFun g.toAEEqFun
/-- Almost-everywhere evaluation of `-f` in `VariableExponentLp p μ`. -/
theorem coeFn_neg (f : VariableExponentLp p μ) : ⇑(-f) =ᵐ[μ] -f := AEEqFun.coeFn_neg f.toAEEqFun
/-- Almost-everywhere evaluation of `f - g` in `VariableExponentLp p μ`. -/
theorem coeFn_sub (f g : VariableExponentLp p μ) : ⇑(f - g) =ᵐ[μ] f - g :=
  AEEqFun.coeFn_sub f.toAEEqFun g.toAEEqFun
/-- Almost-everywhere evaluation of `c • f` in `VariableExponentLp p μ`. -/
theorem coeFn_smul (c : ℝ) (f : VariableExponentLp p μ) : ⇑(c • f) =ᵐ[μ] c • ⇑f :=
  AEEqFun.coeFn_smul c f.toAEEqFun
instance instAddCommGroup : AddCommGroup (VariableExponentLp p μ) :=
  Function.Injective.addCommGroup toAEEqFun (fun _ _ ↦ VariableExponentLp.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModule : Module ℝ (VariableExponentLp p μ) :=
  Function.Injective.module ℝ
    { toFun := toAEEqFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ VariableExponentLp.ext) (fun _ _ ↦ rfl)
/-- Canonical `ℝ`-linear equivalence between `VariableExponentLp p μ` and
`variableLpSubmodule p μ`. -/
def equivSubmodule : VariableExponentLp p μ ≃ₗ[ℝ] variableLpSubmodule p μ :=
  { toFun := fun f ↦ ⟨f.toAEEqFun, f.eVarLpNorm_lt_top'⟩, invFun := fun f ↦ ⟨f.1, f.2⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl }
instance instNorm : Norm (VariableExponentLp p μ) :=
  ⟨fun f ↦ (eVarLpNorm p f μ).toReal⟩
/-- Definitional formula for the Luxemburg norm on `VariableExponentLp p μ`. -/
theorem norm_def (f : VariableExponentLp p μ) : ‖f‖ = (eVarLpNorm p f μ).toReal := rfl
/-- Equality of `‖f‖` with `varLpNorm p f μ`. -/
theorem norm_eq_varLpNorm (f : VariableExponentLp p μ) : ‖f‖ = varLpNorm p f μ := by
  rw [norm_def, varLpNorm_def]
/-- Bridge `ENNReal.ofReal ‖f‖ = eVarLpNorm p f μ` for `f : VariableExponentLp p μ`. -/
@[grind =] theorem ennreal_norm_eq_eVarLpNorm (f : VariableExponentLp p μ) :
    ENNReal.ofReal ‖f‖ = eVarLpNorm p f μ := ENNReal.ofReal_toReal f.eVarLpNorm_ne_top
/-- Norm of `MemVarLp.toVariableExponentLp`. -/
@[simp] theorem norm_toVariableExponentLp {f : α → ℝ} (hf : MemVarLp p f μ) :
    ‖MemVarLp.toVariableExponentLp hf‖ = (eVarLpNorm p f μ).toReal := by
  rw [norm_def, eVarLpNorm_congr_ae (coeFn_toVariableExponentLp hf)]
instance instNormedAddCommGroup : NormedAddCommGroup (VariableExponentLp p μ) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := Norm.norm
      map_zero' := by
        change (eVarLpNorm p ((0 : α →ₘ[μ] ℝ) : α → ℝ) μ).toReal = 0
        rw [eVarLpNorm_congr_ae AEEqFun.coeFn_zero, eVarLpNorm_zero IsExponent.ae_pos,
          ENNReal.toReal_zero]
      add_le' := fun f g ↦ by
        change (eVarLpNorm p ((f.toAEEqFun + g.toAEEqFun : α →ₘ[μ] ℝ) : α → ℝ) μ).toReal ≤
          (eVarLpNorm p f μ).toReal + (eVarLpNorm p g μ).toReal
        rw [← ENNReal.toReal_add f.eVarLpNorm_ne_top g.eVarLpNorm_ne_top]
        exact ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨f.eVarLpNorm_ne_top, g.eVarLpNorm_ne_top⟩)
          ((eVarLpNorm_congr_ae (AEEqFun.coeFn_add f.toAEEqFun g.toAEEqFun)).trans_le
            (eVarLpNorm_add_le_of_isExponent f.aestronglyMeasurable g.aestronglyMeasurable))
      neg' := fun f ↦ by
        change (eVarLpNorm p ((-f.toAEEqFun : α →ₘ[μ] ℝ) : α → ℝ) μ).toReal =
          (eVarLpNorm p f μ).toReal
        rw [eVarLpNorm_congr_ae (AEEqFun.coeFn_neg f.toAEEqFun), eVarLpNorm_neg]
      eq_zero_of_map_eq_zero' := fun f hf0 ↦ by
        have he0 : eVarLpNorm p f μ = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).mp hf0).resolve_right f.eVarLpNorm_ne_top
        exact coeFn_inj.mpr (((eVarLpNorm_eq_zero_iff_of_isExponent
          f.aestronglyMeasurable).mp he0).trans coeFn_zero.symm) }
instance instNormedSpace : NormedSpace ℝ (VariableExponentLp p μ) where
  norm_smul_le c f := by
    rw [norm_def, norm_def, eVarLpNorm_congr_ae (coeFn_smul c f),
      eVarLpNorm_const_smul IsExponent.ae_pos, ENNReal.toReal_mul, toReal_eNorm]
/-- Extended norm formula `‖f‖ₑ = eVarLpNorm p f μ` on `VariableExponentLp p μ`. -/
@[simp] theorem enorm_eq_eVarLpNorm (f : VariableExponentLp p μ) :
    ‖f‖ₑ = eVarLpNorm p f μ := by
  rw [← ofReal_norm, ennreal_norm_eq_eVarLpNorm]
/-- Positive-threshold characterization `‖f‖ ≤ c ↔ eVarLpModular p (f / c) μ ≤ 1`. -/
theorem norm_le_iff (f : VariableExponentLp p μ) {c : ℝ} (hc : 0 < c) :
    ‖f‖ ≤ c ↔ eVarLpModular p (fun x ↦ f x / c) μ ≤ 1 := by
  rw [← ENNReal.ofReal_le_ofReal_iff hc.le, ennreal_norm_eq_eVarLpNorm,
    eVarLpNorm_le_ofReal_iff f.aestronglyMeasurable hc]
/-- Unit-ball characterization `‖f‖ ≤ 1 ↔ eVarLpModular p f μ ≤ 1` in
`VariableExponentLp p μ`. -/
theorem norm_le_one_iff (f : VariableExponentLp p μ) : ‖f‖ ≤ 1 ↔ eVarLpModular p f μ ≤ 1 := by
  simpa using f.norm_le_iff zero_lt_one
/-- Unit-sphere modular identity `eVarLpModular p f μ = 1` when `‖f‖ = 1` and
`essSupENNReal p μ < ∞`. -/
theorem modular_eq_one_of_norm_eq_one {f : VariableExponentLp p μ}
    (hsup : essSupENNReal p μ < ∞) (hf : ‖f‖ = 1) : eVarLpModular p f μ = 1 :=
  eVarLpModular_eq_one_of_eVarLpNorm_eq_one f.aestronglyMeasurable hsup
    (by rw [← ennreal_norm_eq_eVarLpNorm, hf, ENNReal.ofReal_one])
/-- Membership of `f.toAEEqFun ⊔ g.toAEEqFun` in `variableLpSubmodule p μ`. -/
theorem sup_mem_variableLpSubmodule (f g : VariableExponentLp p μ) :
    f.toAEEqFun ⊔ g.toAEEqFun ∈ variableLpSubmodule p μ := by
  rw [mem_variableLpSubmodule_iff]
  have hdom : ∀ᵐ x ∂μ, ‖((f.toAEEqFun ⊔ g.toAEEqFun : α →ₘ[μ] ℝ) : α → ℝ) x‖ₑ ≤
      ‖(|f.toAEEqFun| + |g.toAEEqFun| : α →ₘ[μ] ℝ) x‖ₑ := by
    filter_upwards [AEEqFun.coeFn_sup f.toAEEqFun g.toAEEqFun,
      AEEqFun.coeFn_add |f.toAEEqFun| |g.toAEEqFun|,
      AEEqFun.coeFn_abs f.toAEEqFun, AEEqFun.coeFn_abs g.toAEEqFun] with x hsup hadd hfa hga
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hsup, hadd, Pi.add_apply, hfa, hga,
      abs_of_nonneg (add_nonneg (abs_nonneg (f x)) (abs_nonneg (g x))), abs_le]
    exact ⟨by linarith [neg_abs_le (f x), abs_nonneg (g x), le_max_left (f x) (g x)],
      max_le (le_add_of_le_of_nonneg (le_abs_self _) (abs_nonneg _))
        (le_add_of_nonneg_of_le (abs_nonneg _) (le_abs_self _))⟩
  have habs_f : eVarLpNorm p (|f.toAEEqFun| : α →ₘ[μ] ℝ) μ < ∞ :=
    (eVarLpNorm_congr_ae (AEEqFun.coeFn_abs f.toAEEqFun)).trans_lt
      ((eVarLpNorm_abs p (f : α → ℝ) μ).trans_lt f.eVarLpNorm_lt_top)
  have habs_g : eVarLpNorm p (|g.toAEEqFun| : α →ₘ[μ] ℝ) μ < ∞ :=
    (eVarLpNorm_congr_ae (AEEqFun.coeFn_abs g.toAEEqFun)).trans_lt
      ((eVarLpNorm_abs p (g : α → ℝ) μ).trans_lt g.eVarLpNorm_lt_top)
  exact (eVarLpNorm_mono_ae IsExponent.ae_nonneg hdom).trans_lt
    ((variableLpSubmodule p μ).add_mem habs_f habs_g)
/-- Membership of `f.toAEEqFun ⊓ g.toAEEqFun` in `variableLpSubmodule p μ`. -/
theorem inf_mem_variableLpSubmodule (f g : VariableExponentLp p μ) :
    f.toAEEqFun ⊓ g.toAEEqFun ∈ variableLpSubmodule p μ := by
  have heq : f.toAEEqFun ⊓ g.toAEEqFun = -((-f).toAEEqFun ⊔ (-g).toAEEqFun) := by
    ext1; filter_upwards [AEEqFun.coeFn_inf f.toAEEqFun g.toAEEqFun,
      AEEqFun.coeFn_neg ((-f).toAEEqFun ⊔ (-g).toAEEqFun),
      AEEqFun.coeFn_sup (-f).toAEEqFun (-g).toAEEqFun,
      coeFn_neg f, coeFn_neg g] with x hinf hneg hsup hnf hng
    rw [hinf, hneg, Pi.neg_apply, hsup, hnf, hng, Pi.neg_apply, Pi.neg_apply]
    simp only [min_def, max_def]; split_ifs <;> linarith
  rw [heq]; exact (variableLpSubmodule p μ).neg_mem (sup_mem_variableLpSubmodule (-f) (-g))
instance instLattice : Lattice (VariableExponentLp p μ) :=
  { le := fun f g ↦ f.toAEEqFun ≤ g.toAEEqFun, lt := fun f g ↦ f.toAEEqFun < g.toAEEqFun,
    le_refl := fun f ↦ le_refl f.toAEEqFun, le_trans := fun _ _ _ ↦ le_trans,
    lt_iff_le_not_ge := fun _ _ ↦ lt_iff_le_not_ge,
    le_antisymm := fun _ _ h1 h2 ↦ VariableExponentLp.ext (le_antisymm h1 h2),
    sup := fun f g ↦ ⟨f.toAEEqFun ⊔ g.toAEEqFun, by exact sup_mem_variableLpSubmodule f g⟩,
    inf := fun f g ↦ ⟨f.toAEEqFun ⊓ g.toAEEqFun, by exact inf_mem_variableLpSubmodule f g⟩,
    le_sup_left := fun _ _ ↦ le_sup_left, le_sup_right := fun _ _ ↦ le_sup_right,
    sup_le := fun _ _ _ ↦ sup_le, inf_le_left := fun _ _ ↦ inf_le_left,
    inf_le_right := fun _ _ ↦ inf_le_right, le_inf := fun _ _ _ ↦ le_inf }
@[simp, grind =] theorem toAEEqFun_sup (f g : VariableExponentLp p μ) :
    (f ⊔ g).toAEEqFun = f.toAEEqFun ⊔ g.toAEEqFun := rfl
@[simp, grind =] theorem toAEEqFun_inf (f g : VariableExponentLp p μ) :
    (f ⊓ g).toAEEqFun = f.toAEEqFun ⊓ g.toAEEqFun := rfl
/-- Order comparison on `toAEEqFun` agrees with order comparison on `VariableExponentLp p μ`. -/
@[simp, grind =] theorem toAEEqFun_le {f g : VariableExponentLp p μ} :
    f.toAEEqFun ≤ g.toAEEqFun ↔ f ≤ g := Iff.rfl
/-- Order comparison on `VariableExponentLp p μ` agrees with `μ`-a.e. pointwise comparison. -/
@[grind =] theorem coeFn_le {f g : VariableExponentLp p μ} : (f : α → ℝ) ≤ᵐ[μ] g ↔ f ≤ g :=
  AEEqFun.coeFn_le
/-- Nonnegativity in `VariableExponentLp p μ` agrees with `0 ≤ᵐ[μ] f`. -/
theorem nonneg_iff_ae_nonneg {f : VariableExponentLp p μ} : 0 ≤ f ↔ ∀ᵐ x ∂μ, 0 ≤ f x := by
  change (0 : α →ₘ[μ] ℝ) ≤ f.toAEEqFun ↔ ∀ᵐ x ∂μ, 0 ≤ (f.toAEEqFun : α → ℝ) x
  rw [← AEEqFun.coeFn_le]
  exact ⟨fun h ↦ AEEqFun.coeFn_zero.mp (h.mono fun x hx h0 ↦ by rwa [h0, Pi.zero_apply] at hx),
    fun h ↦ AEEqFun.coeFn_zero.mp (h.mono fun x hx h0 ↦ by rwa [h0, Pi.zero_apply])⟩
/-- Almost-everywhere evaluation of `f ⊔ g` in `VariableExponentLp p μ`. -/
theorem coeFn_sup (f g : VariableExponentLp p μ) : ⇑(f ⊔ g) =ᵐ[μ] fun x ↦ f x ⊔ g x :=
  AEEqFun.coeFn_sup f.toAEEqFun g.toAEEqFun
/-- Almost-everywhere evaluation of `f ⊓ g` in `VariableExponentLp p μ`. -/
theorem coeFn_inf (f g : VariableExponentLp p μ) : ⇑(f ⊓ g) =ᵐ[μ] fun x ↦ f x ⊓ g x :=
  AEEqFun.coeFn_inf f.toAEEqFun g.toAEEqFun
/-- Almost-everywhere evaluation of `|f|` in `VariableExponentLp p μ`. -/
theorem coeFn_abs (f : VariableExponentLp p μ) : ⇑|f| =ᵐ[μ] fun x ↦ |f x| := by
  simp_rw [abs]
  filter_upwards [coeFn_sup f (-f), coeFn_neg f] with x hsup hneg
  rw [hsup, hneg, Pi.neg_apply]
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (VariableExponentLp p μ) where
  add_le_add_left f g hfg h := by
    rw [← coeFn_le] at hfg ⊢
    filter_upwards [coeFn_add f h, coeFn_add g h, hfg] with x hfh hgh hx
    rw [hfh, hgh, Pi.add_apply, Pi.add_apply]; exact add_le_add_left hx (h x)
instance instPosSMulMono : PosSMulMono ℝ (VariableExponentLp p μ) where
  smul_le_smul_of_nonneg_left {c} hc {f g} hfg := by
    rw [← coeFn_le] at hfg ⊢
    filter_upwards [coeFn_smul c f, coeFn_smul c g, hfg] with x hcf hcg hx
    rw [hcf, hcg, Pi.smul_apply, Pi.smul_apply]; exact mul_le_mul_of_nonneg_left hx hc
instance instHasSolidNorm : HasSolidNorm (VariableExponentLp p μ) where
  solid f g hfg := by
    rw [← coeFn_le] at hfg
    have hae : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ := by
      filter_upwards [coeFn_abs f, coeFn_abs g, hfg] with x hfa hga hx
      rw [hfa, hga] at hx
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hx
    rw [norm_def, norm_def]
    exact ENNReal.toReal_mono g.eVarLpNorm_ne_top (eVarLpNorm_mono_ae IsExponent.ae_nonneg hae)
/-- Underlying `ℝ`-linear map for measurable set restriction on `VariableExponentLp p μ`. -/
def setRestrictLinearMap (s : Set α) (hs : MeasurableSet s) :
    VariableExponentLp p μ →ₗ[ℝ] VariableExponentLp p μ where
  toFun f := MemVarLp.toVariableExponentLp (MemVarLp.indicator_of_isExponent hs f.memVarLp)
  map_add' f g := coeFn_inj.mpr <| by
    refine (coeFn_toVariableExponentLp
      (MemVarLp.indicator_of_isExponent hs (f + g).memVarLp)).trans ?_
    filter_upwards
      [coeFn_add
          (MemVarLp.toVariableExponentLp (MemVarLp.indicator_of_isExponent hs f.memVarLp))
          (MemVarLp.toVariableExponentLp (MemVarLp.indicator_of_isExponent hs g.memVarLp)),
        coeFn_toVariableExponentLp (MemVarLp.indicator_of_isExponent hs f.memVarLp),
        coeFn_toVariableExponentLp (MemVarLp.indicator_of_isExponent hs g.memVarLp),
        coeFn_add f g] with x hadd hf hg hsum
    rw [hadd, Pi.add_apply, hf, hg]
    by_cases hxs : x ∈ s
    · simp only [Set.indicator_of_mem hxs]; exact hsum
    · simp [hxs]
  map_smul' c f := coeFn_inj.mpr <| by
    refine (coeFn_toVariableExponentLp
      (MemVarLp.indicator_of_isExponent hs (c • f).memVarLp)).trans ?_
    filter_upwards
      [coeFn_smul c
          (MemVarLp.toVariableExponentLp (MemVarLp.indicator_of_isExponent hs f.memVarLp)),
        coeFn_toVariableExponentLp (MemVarLp.indicator_of_isExponent hs f.memVarLp),
        coeFn_smul c f] with x hsmul hf hc
    rw [RingHom.id_apply, hsmul, Pi.smul_apply, hf]
    by_cases hxs : x ∈ s
    · simp only [Set.indicator_of_mem hxs]; exact hc
    · simp [hxs]
/-- Continuous contractive linear restriction `f ↦ [s.indicator f]` on `VariableExponentLp p μ`. -/
def setRestrict (s : Set α) (hs : MeasurableSet s) :
    VariableExponentLp p μ →L[ℝ] VariableExponentLp p μ :=
  (setRestrictLinearMap s hs).mkContinuous 1 fun f ↦ by
    rw [one_mul, norm_def]
    change ‖MemVarLp.toVariableExponentLp (MemVarLp.indicator_of_isExponent hs f.memVarLp)‖ ≤ _
    rw [norm_toVariableExponentLp]
    exact ENNReal.toReal_mono f.eVarLpNorm_ne_top
      (eVarLpNorm_mono_ae IsExponent.ae_nonneg (Eventually.of_forall fun x ↦ by
        by_cases hxs : x ∈ s <;> simp [hxs]))
/-- Almost-everywhere representative of `VariableExponentLp.setRestrict s hs f`. -/
theorem coeFn_setRestrict (s : Set α) (hs : MeasurableSet s) (f : VariableExponentLp p μ) :
    ⇑(setRestrict s hs f) =ᵐ[μ] s.indicator f :=
  coeFn_toVariableExponentLp (MemVarLp.indicator_of_isExponent hs f.memVarLp)
/-- Contractive norm bound `‖setRestrict s hs f‖ ≤ ‖f‖`. -/
theorem norm_setRestrict_apply_le (s : Set α) (hs : MeasurableSet s) (f : VariableExponentLp p μ) :
    ‖setRestrict s hs f‖ ≤ ‖f‖ := by
  rw [norm_def, norm_def]
  exact ENNReal.toReal_mono f.eVarLpNorm_ne_top (eVarLpNorm_mono_ae IsExponent.ae_nonneg
    ((coeFn_setRestrict s hs f).mono fun x hx ↦ by rw [hx]; by_cases hxs : x ∈ s <;> simp [hxs]))
/-- Positivity of `VariableExponentLp.setRestrict`: `0 ≤ f → 0 ≤ setRestrict s hs f`. -/
theorem setRestrict_nonneg (s : Set α) (hs : MeasurableSet s) {f : VariableExponentLp p μ}
    (hf : 0 ≤ f) : 0 ≤ setRestrict s hs f := by
  rw [nonneg_iff_ae_nonneg] at hf ⊢
  filter_upwards [coeFn_setRestrict s hs f, hf] with x hx hfx
  rw [hx]; by_cases hxs : x ∈ s <;> simp [hxs, hfx]
/-- Multiplicative composition `setRestrict s hs ∘ setRestrict t ht = setRestrict (s ∩ t)`. -/
theorem setRestrict_comp (s t : Set α) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (setRestrict (p := p) (μ := μ) s hs).comp (setRestrict t ht) =
      setRestrict (s ∩ t) (hs.inter ht) := by
  ext1 f; refine coeFn_inj.mpr ?_
  filter_upwards [coeFn_setRestrict s hs (setRestrict t ht f), coeFn_setRestrict t ht f,
    coeFn_setRestrict (s ∩ t) (hs.inter ht) f] with x hsx htx hstx
  rw [ContinuousLinearMap.comp_apply, hsx, hstx]
  by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;> simp [hxs, hxt, htx]
/-- Disjointness of `setRestrict` images on disjoint measurable sets. -/
theorem abs_setRestrict_inf_eq_zero (f g : VariableExponentLp p μ) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : Disjoint s t) :
    |setRestrict s hs f| ⊓ |setRestrict t ht g| = 0 := by
  refine coeFn_inj.mpr ?_
  filter_upwards [coeFn_inf |setRestrict s hs f| |setRestrict t ht g|,
    coeFn_abs (setRestrict s hs f), coeFn_abs (setRestrict t ht g),
    coeFn_setRestrict s hs f, coeFn_setRestrict t ht g,
    coeFn_zero (p := p) (μ := μ)] with x hinf haf hag hsf htg h0
  rw [hinf, haf, hag, hsf, htg, h0, Pi.zero_apply]
  by_cases hxs : x ∈ s
  · have hxt : x ∉ t := fun hxt ↦ hst.le_bot ⟨hxs, hxt⟩
    simp [hxs, hxt]
  · simp [hxs]
/-- The indicator element `[s.indicator 1] ∈ VariableExponentLp p μ` of a finite-measure
measurable set. -/
def indicator (s : Set α) (hs : MeasurableSet s) (hμs : μ s < ∞) : VariableExponentLp p μ :=
  MemVarLp.toVariableExponentLp (memVarLp_indicator_one hs hμs)
/-- Almost-everywhere representative of `VariableExponentLp.indicator s hs hμs`. -/
theorem coeFn_indicator (s : Set α) (hs : MeasurableSet s) (hμs : μ s < ∞) :
    ⇑(indicator (p := p) (μ := μ) s hs hμs) =ᵐ[μ] s.indicator 1 :=
  coeFn_toVariableExponentLp (memVarLp_indicator_one hs hμs)
/-- Nonnegativity of `VariableExponentLp.indicator s hs hμs`. -/
theorem indicator_nonneg (s : Set α) (hs : MeasurableSet s) (hμs : μ s < ∞) :
    0 ≤ indicator (p := p) (μ := μ) s hs hμs := by
  rw [nonneg_iff_ae_nonneg]
  filter_upwards [coeFn_indicator (p := p) (μ := μ) s hs hμs] with x hx
  rw [hx]; by_cases hxs : x ∈ s <;> simp [hxs]
/-- Modular evaluation `eVarLpModular p (indicator s hs hμs) μ = μ s`. -/
@[simp] theorem eVarLpModular_indicator_eq (s : Set α) (hs : MeasurableSet s) (hμs : μ s < ∞) :
    eVarLpModular p (indicator (p := p) (μ := μ) s hs hμs) μ = μ s := by
  rw [eVarLpModular_congr_ae (coeFn_indicator (p := p) (μ := μ) s hs hμs),
    eVarLpModular_indicator p 1 μ hs]
  simp [eVarLpModular_def]
/-- Isometric `ℝ`-linear equivalence between `VariableExponentLp p μ` and `VariableLp ℝ p μ`
whenever `p` is essentially bounded above (`[IsBoundedVarExponent p μ]`). -/
def equivVariableLp [IsBoundedVarExponent p μ] :
    VariableExponentLp p μ ≃ₗᵢ[ℝ] VariableLp ℝ p μ where
  toFun f := ⟨f.toAEEqFun, f.eVarLpNorm_lt_top'⟩
  invFun f := ⟨f.val, f.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl
/-- Underlying `AEEqFun` preservation of `VariableExponentLp.equivVariableLp`. -/
@[simp, grind =] theorem toAEEqFun_equivVariableLp [IsBoundedVarExponent p μ]
    (f : VariableExponentLp p μ) :
    ((equivVariableLp f : VariableLp ℝ p μ) : α →ₘ[μ] ℝ) = f.toAEEqFun := by rfl
/-- Underlying `AEEqFun` preservation of `(VariableExponentLp.equivVariableLp).symm`. -/
@[simp, grind =] theorem toAEEqFun_equivVariableLp_symm [IsBoundedVarExponent p μ]
    (f : VariableLp ℝ p μ) :
    (equivVariableLp.symm f).toAEEqFun = (f : α →ₘ[μ] ℝ) := by rfl
/-- Representative equality for `VariableExponentLp.equivVariableLp`. -/
@[grind =] theorem coeFn_equivVariableLp [IsBoundedVarExponent p μ]
    (f : VariableExponentLp p μ) : ⇑(equivVariableLp f) = ⇑f := by rfl
/-- Representative equality for `(VariableExponentLp.equivVariableLp).symm`. -/
@[grind =] theorem coeFn_equivVariableLp_symm [IsBoundedVarExponent p μ]
    (f : VariableLp ℝ p μ) : ⇑(equivVariableLp.symm f) = ⇑f := by rfl

end VariableExponentLp
end VariableLpSpace

/-! ### 5. Non-Vacuity and Endpoint Sharpness Witnesses -/

section NonVacuityAndSharpness

private lemma ae_count_iff_forall {P : ℕ → Prop} : (∀ᵐ n ∂Measure.count, P n) ↔ ∀ n, P n := by
  rw [Filter.Eventually, mem_ae_iff]; simp [Set.eq_univ_iff_forall]
/-- Negative witness for `PaperLib.MeasureTheory.IsExponent`: `0` on `ℝ` is not a variable
exponent. -/
theorem not_isExponent_zero_real : ¬ IsExponent (fun _ : ℝ ↦ (0 : ℝ)) :=
  fun h ↦ absurd (h.one_le 0) (by norm_num)
/-- Unbounded variable exponent `p(n) = n + 1` on `ℕ`. -/
def unboundedCountExponent (n : ℕ) : ℝ := (n : ℝ) + 1
instance instIsExponentUnboundedCountExponent : IsExponent unboundedCountExponent where
  measurable := measurable_of_countable _
  one_le n := by simp [unboundedCountExponent]
/-- Essential supremum of `unboundedCountExponent` under `Measure.count` is `∞`. -/
theorem essSupENNReal_unboundedCountExponent :
    essSupENNReal unboundedCountExponent Measure.count = ∞ := by
  rw [eq_top_iff]
  refine ENNReal.le_of_forall_pos_nnreal_lt fun r _ _ ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (r : ℝ)
  have hle : ENNReal.ofReal (unboundedCountExponent n) ≤
      essSupENNReal unboundedCountExponent Measure.count :=
    (ae_count_iff_forall.mp (ae_le_essSupENNReal unboundedCountExponent Measure.count)) n
  have hrn : (r : ℝ≥0∞) < ENNReal.ofReal (unboundedCountExponent n) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp [unboundedCountExponent]; positivity)).mpr
      (by dsimp [unboundedCountExponent]; linarith)
  exact (hrn.trans_le hle).le
/-- Telescoping test profile `f(n) = (2 (n + 1) (n + 2))⁻¹ ^ (n + 1)⁻¹` on `ℕ`. -/
def unboundedCountProfile (n : ℕ) : ℝ :=
  (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ ^ (((n : ℝ) + 1)⁻¹)
private lemma mul_delta_le_one_add_pow {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ) :
    (m : ℝ) * δ ≤ (1 + δ) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    push_cast; rw [pow_succ]
    have h1 : 1 ≤ (1 + δ) ^ k := one_le_pow₀ (by linarith)
    nlinarith
/-- **Sharpness of `essSupENNReal p μ < ∞` on the Luxemburg unit sphere**: on `(ℕ, Measure.count)`
with `p(n) = n + 1`, `unboundedCountProfile` belongs to `MemVarLp`, has exact Luxemburg norm
`1`, yet satisfies `eVarLpModular p f Measure.count < 1`. -/
theorem eVarLpNorm_unboundedCountProfile_eq_one_and_modular_lt_one :
    MemVarLp unboundedCountExponent unboundedCountProfile Measure.count ∧
      eVarLpNorm unboundedCountExponent unboundedCountProfile Measure.count = 1 ∧
      eVarLpModular unboundedCountExponent unboundedCountProfile Measure.count < 1 := by
  have hterm : ∀ n : ℕ, |unboundedCountProfile n| ^ unboundedCountExponent n =
      (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ := fun n ↦ by
    have hbase : 0 < (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ := by positivity
    have hexp : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp [unboundedCountProfile, unboundedCountExponent]
    rw [abs_of_pos (Real.rpow_pos_of_pos hbase _), ← Real.rpow_mul hbase.le,
      inv_mul_cancel₀ hexp, Real.rpow_one]
  have hmod_le_half : eVarLpModular unboundedCountExponent unboundedCountProfile Measure.count ≤
      ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [eVarLpModular_eq_lintegral_ofReal IsExponent.nonneg, lintegral_count]; simp_rw [hterm]
    refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    have htele : ∀ k : ℕ, (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ =
        (1 / 2 : ℝ) * (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) := fun k ↦ by
      have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp; ring
    simp_rw [htele, ← Finset.mul_sum]
    have hsum : ∑ k ∈ Finset.range N, (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) =
        1 - ((N : ℝ) + 1)⁻¹ := by
      simpa [add_assoc, one_add_one_eq_two] using
        Finset.sum_range_sub' (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) N
    rw [hsum]; have hN : 0 ≤ ((N : ℝ) + 1)⁻¹ := by positivity
    linarith
  have hmod_lt_one :
      eVarLpModular unboundedCountExponent unboundedCountProfile Measure.count < 1 :=
    hmod_le_half.trans_lt (by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num))
  have hmeas : AEStronglyMeasurable unboundedCountProfile Measure.count :=
    (measurable_of_countable _).aestronglyMeasurable
  have hnorm_le_one :
      eVarLpNorm unboundedCountExponent unboundedCountProfile Measure.count ≤ 1 :=
    (eVarLpNorm_le_one_iff_of_isExponent hmeas).mpr hmod_lt_one.le
  have hone_le_norm :
      1 ≤ eVarLpNorm unboundedCountExponent unboundedCountProfile Measure.count := by
    refine le_iInf₂ fun c hc0 ↦ le_iInf fun hmod_c ↦ ?_
    rw [← eVarLpModular_div_coe_eq unboundedCountExponent unboundedCountProfile Measure.count hc0]
      at hmod_c
    by_contra! hclt1
    have hc_real : (c : ℝ) < 1 := by exact_mod_cast hclt1
    have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr hc0
    set δ : ℝ := (c : ℝ)⁻¹ - 1
    have hδ : 0 < δ := sub_pos.mpr ((one_lt_inv₀ hc_pos).mpr hc_real)
    obtain ⟨m, hm⟩ := exists_nat_gt (max 2 (64 / δ ^ 3))
    have hm2 : (2 : ℝ) < m := (le_max_left _ _).trans_lt hm
    have hmbig : 64 / δ ^ 3 < (m : ℝ) := (le_max_right _ _).trans_lt hm
    let N : ℕ := 3 * m
    have hpow_ge : 4 * ((N : ℝ) + 1) * ((N : ℝ) + 2) ≤ ((c : ℝ)⁻¹) ^ (N + 1) := by
      have hlin := mul_delta_le_one_add_pow hδ.le m
      rw [add_sub_cancel 1] at hlin
      have hcube : ((m : ℝ) * δ) ^ 3 ≤ (((c : ℝ)⁻¹) ^ m) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hlin 3
      rw [← pow_mul, mul_comm m 3] at hcube
      have hstep : (((c : ℝ)⁻¹) ^ N) ≤ ((c : ℝ)⁻¹) ^ (N + 1) :=
        pow_le_pow_right₀ ((one_lt_inv₀ hc_pos).mpr hc_real).le (Nat.le_succ N)
      have h64 : 64 < (m : ℝ) * δ ^ 3 := (div_lt_iff₀ (by positivity)).mp hmbig
      have hN1 : (N : ℝ) + 1 ≤ 4 * (m : ℝ) := by dsimp [N]; push_cast; linarith
      have hN2 : (N : ℝ) + 2 ≤ 4 * (m : ℝ) := by dsimp [N]; push_cast; linarith
      have hprod1 : ((N : ℝ) + 1) * ((N : ℝ) + 2) ≤ 16 * (m : ℝ) ^ 2 := by nlinarith
      have hprod2 : 64 * (m : ℝ) ^ 2 ≤ ((m : ℝ) * δ) ^ 3 := by
        calc 64 * (m : ℝ) ^ 2 ≤ ((m : ℝ) * δ ^ 3) * (m : ℝ) ^ 2 := by nlinarith
          _ = ((m : ℝ) * δ) ^ 3 := by ring
      linarith
    have hsingle : (2 : ℝ≥0∞) ≤ eVarLpModular unboundedCountExponent
        (fun n ↦ unboundedCountProfile n / (c : ℝ)) Measure.count := by
      rw [eVarLpModular_eq_lintegral_ofReal IsExponent.nonneg, lintegral_count]
      refine le_trans ?_ (le_tsum _ N)
      have hval : |unboundedCountProfile N / (c : ℝ)| ^ unboundedCountExponent N =
          (2 * ((N : ℝ) + 1) * ((N : ℝ) + 2))⁻¹ * ((c : ℝ)⁻¹) ^ (N + 1) := by
        rw [div_eq_mul_inv, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), hterm N,
          abs_of_pos (inv_pos.mpr hc_pos)]
        congr 1; dsimp [unboundedCountExponent]
        exact_mod_cast Real.rpow_natCast ((c : ℝ)⁻¹) (N + 1)
      rw [hval, ← ENNReal.ofReal_ofNat]; refine ENNReal.ofReal_le_ofReal ?_
      have hden : (0 : ℝ) < 2 * ((N : ℝ) + 1) * ((N : ℝ) + 2) := by positivity
      rw [inv_mul_eq_div, le_div_iff₀ hden]; linarith
    exact absurd (hsingle.trans hmod_c) (by norm_num)
  exact ⟨⟨hmeas, hnorm_le_one.trans_lt ENNReal.one_lt_top⟩,
    le_antisymm hnorm_le_one hone_le_norm, hmod_lt_one⟩
/-- Bounded non-constant variable exponent `p(n) = 1 + (n + 1)⁻¹` on `ℕ`. -/
def boundedHarmonicExponent (n : ℕ) : ℝ := 1 + ((n : ℝ) + 1)⁻¹
instance instIsExponentBoundedHarmonicExponent : IsExponent boundedHarmonicExponent where
  measurable := measurable_of_countable _
  one_le n := by
    dsimp [boundedHarmonicExponent]
    have : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    linarith
/-- Non-vacuity witness for `VariableExponentLp` with a genuinely variable bounded exponent
(`essInfENNReal < essSupENNReal < ∞`) and exact unit-sphere modular attainment. -/
theorem exists_bounded_nonconst_exponent_unit_indicator :
    essInfENNReal boundedHarmonicExponent Measure.count <
        essSupENNReal boundedHarmonicExponent Measure.count ∧
      essSupENNReal boundedHarmonicExponent Measure.count < ∞ ∧
      ∃ f : VariableExponentLp boundedHarmonicExponent Measure.count,
        ‖f‖ = 1 ∧ eVarLpModular boundedHarmonicExponent f Measure.count = 1 := by
  have hsup2 : essSupENNReal boundedHarmonicExponent Measure.count = 2 := by
    refine le_antisymm ?_ ?_
    · rw [essSupENNReal_le_iff, ae_count_iff_forall]; intro n
      have hn : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      rw [← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal (by dsimp [boundedHarmonicExponent]; linarith)
    · have hae := ae_count_iff_forall.mp (ae_le_essSupENNReal boundedHarmonicExponent Measure.count)
      simpa [boundedHarmonicExponent, one_add_one_eq_two] using hae 0
  have hinf1 : essInfENNReal boundedHarmonicExponent Measure.count = 1 := by
    refine le_antisymm ?_ (one_le_essInfENNReal boundedHarmonicExponent Measure.count)
    have hae := ae_count_iff_forall.mp (essInfENNReal_le_ae boundedHarmonicExponent Measure.count)
    have htend : Tendsto (fun n ↦ ENNReal.ofReal (boundedHarmonicExponent n)) atTop (𝓝 1) := by
      have hp_tend : Tendsto (fun n ↦ boundedHarmonicExponent n) atTop (𝓝 1) := by
        simpa [boundedHarmonicExponent, one_div] using
          tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using ENNReal.tendsto_ofReal hp_tend
    exact le_of_tendsto_of_tendsto' (b := atTop) tendsto_const_nhds htend hae
  let f : VariableExponentLp boundedHarmonicExponent Measure.count :=
    VariableExponentLp.indicator {0} (measurableSet_singleton 0) (by simp)
  have hf_mod : eVarLpModular boundedHarmonicExponent f Measure.count = 1 := by simp [f]
  have hf_norm : ‖f‖ = 1 := by
    refine le_antisymm (f.norm_le_one_iff.mpr hf_mod.le) ?_
    by_contra! hlt
    have hle := eVarLpModular_le_eVarLpNorm_of_le_one f.aestronglyMeasurable
      (VariableExponentLp.ennreal_norm_eq_eVarLpNorm (f := f) ▸
        ENNReal.ofReal_le_one.mpr hlt.le)
    rw [hf_mod, ← VariableExponentLp.ennreal_norm_eq_eVarLpNorm] at hle
    exact hlt.not_ge (ENNReal.one_le_ofReal.mp hle)
  exact ⟨by rw [hinf1, hsup2]; norm_num, by rw [hsup2]; exact ENNReal.ofNat_lt_top,
    f, hf_norm, hf_mod⟩
end NonVacuityAndSharpness
end PaperLib.MeasureTheory
end
