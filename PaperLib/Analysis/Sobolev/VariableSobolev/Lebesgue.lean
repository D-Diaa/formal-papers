/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Variable-Exponent Lebesgue Modular and Luxemburg Norm

For a measurable space `(X, μ)`, a real-valued exponent function `q : X → ℝ` with essential bounds
`1 ≤ qMin ≤ q(x) ≤ qMax` almost everywhere, and a real normed space `E`, the variable-exponent
Lebesgue modular is

`varLebesgueModular q f μ = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ q x) ∂μ`,

and the associated extended and real-valued Luxemburg norms are

`eVarLuxemburgNorm q f μ` (the infimum of `c > 0` with
`varLebesgueModular q (fun x ↦ (c : ℝ)⁻¹ • f x) μ ≤ 1`) and
`varLuxemburgNorm q f μ = (eVarLuxemburgNorm q f μ).toReal`.

We establish the fundamental properties of the variable-exponent Lebesgue space `L^{q(·)}(μ)`:
* Sublevel characterization
  `eVarLuxemburgNorm q f μ ≤ ENNReal.ofReal r ↔ varLebesgueModular q (fun x ↦ r⁻¹ • f x) μ ≤ 1`
  via monotone convergence along decreasing sequences `r_n ↓ r`.
* Definiteness `eVarLuxemburgNorm q f μ = 0 ↔ f =ᵐ[μ] 0`, absolute homogeneity, and the
  Minkowski triangle inequality via pointwise convexity of `t ↦ t ^ q(x)` for `q(x) ≥ 1`.
* Equivalence between finite Luxemburg norm and finite modular
  `MemVarLebesgue q f μ ↔ AEStronglyMeasurable f μ ∧ varLebesgueModular q f μ < ⊤`,
  yielding vector space closure and lattice-ideal stability of `MemVarLebesgue q · μ`.
* Unit modular attainment `varLebesgueModular q (fun x ↦ (varLuxemburgNorm q f μ)⁻¹ • f x) μ = 1`
  for nonzero elements of `L^{q(·)}(μ)`, two-sided power bounds
  `min (ν ^ qMax) (ν ^ qMin) ≤ (varLebesgueModular q f μ).toReal ≤ max (ν ^ qMax) (ν ^ qMin)`,
  equivalence of norm and modular convergence to zero, and modular continuity under norm
  convergence.
* Constant-exponent identification and the two-exponent domination inequality
  `varLebesgueModular q f μ ≤`
  `varLebesgueModular (fun _ ↦ qMin) f μ + varLebesgueModular (fun _ ↦ qMax) f μ`.

## Main declarations

* `PaperLib.MeasureTheory.HasEssentialExponentBounds`,
  `PaperLib.MeasureTheory.hasEssentialExponentBounds_iff`: essential bounds
  `1 ≤ qMin ≤ q(x) ≤ qMax` almost everywhere for `q : X → ℝ`.
* `PaperLib.MeasureTheory.varLebesgueModular`, `PaperLib.MeasureTheory.varLebesgueModular_def`:
  variable-exponent Lebesgue modular and basic invariance/monotonicity lemmas.
* `PaperLib.MeasureTheory.eVarLuxemburgNorm`, `PaperLib.MeasureTheory.eVarLuxemburgNorm_def`,
  `PaperLib.MeasureTheory.varLuxemburgNorm`, `PaperLib.MeasureTheory.varLuxemburgNorm_def`,
  `PaperLib.MeasureTheory.MemVarLebesgue`, `PaperLib.MeasureTheory.memVarLebesgue_iff`: extended
  and real-valued Luxemburg norms and variable-exponent Lebesgue space membership.
* `PaperLib.MeasureTheory.eVarLuxemburgNorm_le_ofReal_iff`,
  `PaperLib.MeasureTheory.eVarLuxemburgNorm_eq_zero_iff`,
  `PaperLib.MeasureTheory.eVarLuxemburgNorm_smul`,
  `PaperLib.MeasureTheory.eVarLuxemburgNorm_add_le`: unit-ball characterization and seminorm
  axioms.
* `PaperLib.MeasureTheory.memVarLebesgue_iff_exists_modular_lt_top`,
  `PaperLib.MeasureTheory.memVarLebesgue_iff_modular_lt_top`,
  `PaperLib.MeasureTheory.memVarLebesgue_zero`, `PaperLib.MeasureTheory.memVarLebesgue_add`,
  `PaperLib.MeasureTheory.memVarLebesgue_smul`,
  `PaperLib.MeasureTheory.memVarLebesgue_of_norm_le_ae`: modular membership criteria and closure
  properties.
* `PaperLib.MeasureTheory.varLebesgueModular_apply_inv_varLuxemburgNorm`,
  `PaperLib.MeasureTheory.min_rpow_le_toReal_varLebesgueModular`,
  `PaperLib.MeasureTheory.toReal_varLebesgueModular_le_max_rpow`,
  `PaperLib.MeasureTheory.tendsto_varLuxemburgNorm_sub_iff_tendsto_varLebesgueModular_sub`,
  `PaperLib.MeasureTheory.tendsto_toReal_varLebesgueModular_of_tendsto_sub`: unit modular identity,
  norm–modular power comparisons, and convergence theorems.
* `PaperLib.MeasureTheory.varLebesgueModular_const`,
  `PaperLib.MeasureTheory.varLebesgueModular_le_add_const`: constant-exponent formula and
  two-exponent upper bound.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

section ExponentBounds

variable {X : Type*} [MeasurableSpace X] {q : X → ℝ} {qMin qMax : ℝ} {μ : Measure X}

/-- Essential boundedness of a variable exponent `q : X → ℝ` with respect to a measure `μ`:
`q` is `μ`-almost everywhere measurable, `1 ≤ qMin ≤ qMax`, and `q x ∈ [qMin, qMax]` for
`μ`-almost every `x`. -/
def HasEssentialExponentBounds (q : X → ℝ) (qMin qMax : ℝ) (μ : Measure X) : Prop :=
  AEMeasurable q μ ∧ 1 ≤ qMin ∧ qMin ≤ qMax ∧ ∀ᵐ x ∂μ, q x ∈ Set.Icc qMin qMax

/-- Definitional characterization of `PaperLib.MeasureTheory.HasEssentialExponentBounds`. -/
@[grind =]
theorem hasEssentialExponentBounds_iff :
    HasEssentialExponentBounds q qMin qMax μ ↔
      AEMeasurable q μ ∧ 1 ≤ qMin ∧ qMin ≤ qMax ∧ ∀ᵐ x ∂μ, q x ∈ Set.Icc qMin qMax :=
  Iff.rfl

/-- Almost-everywhere measurability of an essentially bounded variable exponent. -/
theorem HasEssentialExponentBounds.aemeasurable (hq : HasEssentialExponentBounds q qMin qMax μ) :
    AEMeasurable q μ :=
  hq.1

/-- Lower exponent bound `1 ≤ qMin`. -/
theorem HasEssentialExponentBounds.one_le_lower (hq : HasEssentialExponentBounds q qMin qMax μ) :
    1 ≤ qMin :=
  hq.2.1

/-- Ordering `qMin ≤ qMax` between essential lower and upper exponent bounds. -/
theorem HasEssentialExponentBounds.lower_le_upper
    (hq : HasEssentialExponentBounds q qMin qMax μ) :
    qMin ≤ qMax :=
  hq.2.2.1

/-- Almost-everywhere containment `q x ∈ [qMin, qMax]`. -/
theorem HasEssentialExponentBounds.ae_mem_Icc (hq : HasEssentialExponentBounds q qMin qMax μ) :
    ∀ᵐ x ∂μ, q x ∈ Set.Icc qMin qMax :=
  hq.2.2.2

/-- Upper exponent bound `1 ≤ qMax`. -/
theorem HasEssentialExponentBounds.one_le_upper (hq : HasEssentialExponentBounds q qMin qMax μ) :
    1 ≤ qMax :=
  hq.one_le_lower.trans hq.lower_le_upper

/-- Strict positivity `0 < qMin` of the lower exponent bound. -/
theorem HasEssentialExponentBounds.pos_lower (hq : HasEssentialExponentBounds q qMin qMax μ) :
    0 < qMin :=
  zero_lt_one.trans_le hq.one_le_lower

/-- Strict positivity `0 < qMax` of the upper exponent bound. -/
theorem HasEssentialExponentBounds.pos_upper (hq : HasEssentialExponentBounds q qMin qMax μ) :
    0 < qMax :=
  zero_lt_one.trans_le hq.one_le_upper

/-- Almost-everywhere lower bound `1 ≤ q x`. -/
theorem HasEssentialExponentBounds.ae_one_le (hq : HasEssentialExponentBounds q qMin qMax μ) :
    ∀ᵐ x ∂μ, 1 ≤ q x :=
  hq.ae_mem_Icc.mono fun _ hx ↦ hq.one_le_lower.trans hx.1

/-- Almost-everywhere strict positivity `0 < q x`. -/
theorem HasEssentialExponentBounds.ae_pos (hq : HasEssentialExponentBounds q qMin qMax μ) :
    ∀ᵐ x ∂μ, 0 < q x :=
  hq.ae_one_le.mono fun _ hx ↦ zero_lt_one.trans_le hx

/-- Almost-everywhere nonnegativity `0 ≤ q x`. -/
theorem HasEssentialExponentBounds.ae_nonneg (hq : HasEssentialExponentBounds q qMin qMax μ) :
    ∀ᵐ x ∂μ, 0 ≤ q x :=
  hq.ae_one_le.mono fun _ hx ↦ zero_le_one.trans hx

/-- Almost-everywhere upper bound `q x ≤ qMax`. -/
theorem HasEssentialExponentBounds.ae_le_upper (hq : HasEssentialExponentBounds q qMin qMax μ) :
    ∀ᵐ x ∂μ, q x ≤ qMax :=
  hq.ae_mem_Icc.mono fun _ hx ↦ hx.2

/-- A constant exponent `r ≥ 1` satisfies `HasEssentialExponentBounds (fun _ ↦ r) r r μ`. -/
theorem hasEssentialExponentBounds_const {r : ℝ} (hr : 1 ≤ r) (μ : Measure X) :
    HasEssentialExponentBounds (fun _ : X ↦ r) r r μ :=
  ⟨aemeasurable_const, hr, le_rfl, Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩⟩

end ExponentBounds

section Modular

variable {X E F : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- The variable-exponent Lebesgue modular `ρ_{q(·)}(f; μ) = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ q x) ∂μ`
of a function `f : X → E` with respect to an exponent `q : X → ℝ` and measure `μ`. -/
noncomputable def varLebesgueModular (q : X → ℝ) (f : X → E) (μ : Measure X) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ q x) ∂μ

/-- Unfolding identity for `PaperLib.MeasureTheory.varLebesgueModular`. -/
theorem varLebesgueModular_def (q : X → ℝ) (f : X → E) (μ : Measure X) :
    varLebesgueModular q f μ = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ q x) ∂μ := by
  rfl

private lemma aemeasurable_ofReal_norm_rpow {q : X → ℝ} {f : X → E} {μ : Measure X}
    (hq : AEMeasurable q μ) (hf : AEStronglyMeasurable f μ) :
    AEMeasurable (fun x ↦ ENNReal.ofReal (‖f x‖ ^ q x)) μ :=
  ENNReal.measurable_ofReal.comp_aemeasurable (hf.norm.aemeasurable.pow hq)

/-- The modular of the zero function vanishes whenever `q x ≠ 0` almost everywhere. -/
theorem varLebesgueModular_zero_of_ae_ne_zero {q : X → ℝ} {μ : Measure X}
    (hq : ∀ᵐ x ∂μ, q x ≠ 0) :
    varLebesgueModular q (0 : X → E) μ = 0 := by
  rw [varLebesgueModular_def]
  have hae : (fun x ↦ ENNReal.ofReal (‖(0 : X → E) x‖ ^ q x)) =ᵐ[μ] fun _ ↦ 0 :=
    hq.mono fun x hx ↦ by simp [Real.zero_rpow hx]
  rw [lintegral_congr_ae hae, lintegral_zero]

/-- The variable-exponent Lebesgue modular of the zero function vanishes under essential
exponent bounds. -/
theorem varLebesgueModular_zero {q : X → ℝ} {qMin qMax : ℝ} {μ : Measure X}
    (hq : HasEssentialExponentBounds q qMin qMax μ) :
    varLebesgueModular q (0 : X → E) μ = 0 :=
  varLebesgueModular_zero_of_ae_ne_zero (hq.ae_pos.mono fun _ hx ↦ hx.ne')

/-- The variable-exponent Lebesgue modular vanishes on the zero measure. -/
@[simp]
theorem varLebesgueModular_zero_measure (q : X → ℝ) (f : X → E) :
    varLebesgueModular q f (0 : Measure X) = 0 := by
  simp [varLebesgueModular_def]

/-- Negation invariance of `PaperLib.MeasureTheory.varLebesgueModular`. -/
@[simp]
theorem varLebesgueModular_neg (q : X → ℝ) (f : X → E) (μ : Measure X) :
    varLebesgueModular q (-f) μ = varLebesgueModular q f μ := by
  simp [varLebesgueModular_def]

/-- Almost-everywhere norm monotonicity of `PaperLib.MeasureTheory.varLebesgueModular` when
`0 ≤ q x` almost everywhere. -/
theorem varLebesgueModular_mono_ae_of_ae_nonneg {q : X → ℝ} {f : X → E} {g : X → F}
    {μ : Measure X} (hq : ∀ᵐ x ∂μ, 0 ≤ q x) (hfg : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) :
    varLebesgueModular q f μ ≤ varLebesgueModular q g μ := by
  refine lintegral_mono_ae ?_
  filter_upwards [hq, hfg] with x hqx hxg
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hxg hqx)

/-- Almost-everywhere norm monotonicity of `PaperLib.MeasureTheory.varLebesgueModular`. -/
theorem varLebesgueModular_mono_ae {q : X → ℝ} {qMin qMax : ℝ} {f : X → E} {g : X → F}
    {μ : Measure X} (hq : HasEssentialExponentBounds q qMin qMax μ)
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) :
    varLebesgueModular q f μ ≤ varLebesgueModular q g μ :=
  varLebesgueModular_mono_ae_of_ae_nonneg hq.ae_nonneg hfg

/-- Almost-everywhere norm congruence invariance of `PaperLib.MeasureTheory.varLebesgueModular`. -/
theorem varLebesgueModular_congr_norm_ae (q : X → ℝ) {f : X → E} {g : X → F} {μ : Measure X}
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ = ‖g x‖) :
    varLebesgueModular q f μ = varLebesgueModular q g μ :=
  lintegral_congr_ae (hfg.mono fun x hx ↦ by simp [hx])

/-- Almost-everywhere congruence invariance of `PaperLib.MeasureTheory.varLebesgueModular`. -/
theorem varLebesgueModular_congr_ae (q : X → ℝ) {f g : X → E} {μ : Measure X} (hfg : f =ᵐ[μ] g) :
    varLebesgueModular q f μ = varLebesgueModular q g μ :=
  varLebesgueModular_congr_norm_ae q (hfg.mono fun _ hx ↦ by rw [hx])

/-- Almost-everywhere exponent congruence invariance of
`PaperLib.MeasureTheory.varLebesgueModular`. -/
theorem varLebesgueModular_congr_exponent_ae {q₁ q₂ : X → ℝ} {μ : Measure X}
    (hq : q₁ =ᵐ[μ] q₂) (f : X → E) :
    varLebesgueModular q₁ f μ = varLebesgueModular q₂ f μ :=
  lintegral_congr_ae (hq.mono fun _ hx ↦ by simp [hx])

end Modular

section LuxemburgAndSpace

variable {X E F : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The extended variable-exponent Luxemburg norm
`‖f‖_{L^{q(·)}(μ)} = inf {c > 0 : ρ_{q(·)}(f / c; μ) ≤ 1}` in `ℝ≥0∞`. -/
noncomputable def eVarLuxemburgNorm (q : X → ℝ) (f : X → E) (μ : Measure X) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ c : ℝ≥0, 0 < c ∧ r = c ∧
    varLebesgueModular q (fun x ↦ (c : ℝ)⁻¹ • f x) μ ≤ 1}

/-- Unfolding identity for `PaperLib.MeasureTheory.eVarLuxemburgNorm`. -/
theorem eVarLuxemburgNorm_def (q : X → ℝ) (f : X → E) (μ : Measure X) :
    eVarLuxemburgNorm q f μ =
      sInf {r : ℝ≥0∞ | ∃ c : ℝ≥0, 0 < c ∧ r = c ∧
        varLebesgueModular q (fun x ↦ (c : ℝ)⁻¹ • f x) μ ≤ 1} := by
  rfl

/-- The real-valued variable-exponent Luxemburg norm `(eVarLuxemburgNorm q f μ).toReal`. -/
noncomputable def varLuxemburgNorm (q : X → ℝ) (f : X → E) (μ : Measure X) : ℝ :=
  (eVarLuxemburgNorm q f μ).toReal

/-- Unfolding identity for `PaperLib.MeasureTheory.varLuxemburgNorm`. -/
theorem varLuxemburgNorm_def (q : X → ℝ) (f : X → E) (μ : Measure X) :
    varLuxemburgNorm q f μ = (eVarLuxemburgNorm q f μ).toReal := by
  rfl

/-- Nonnegativity of `PaperLib.MeasureTheory.varLuxemburgNorm`. -/
theorem varLuxemburgNorm_nonneg (q : X → ℝ) (f : X → E) (μ : Measure X) :
    0 ≤ varLuxemburgNorm q f μ :=
  ENNReal.toReal_nonneg

/-- Membership in the variable-exponent Lebesgue space `L^{q(·)}(μ)`:
`f` is `μ`-almost everywhere strongly measurable and has finite extended Luxemburg norm. -/
def MemVarLebesgue (q : X → ℝ) (f : X → E) (μ : Measure X) : Prop :=
  AEStronglyMeasurable f μ ∧ eVarLuxemburgNorm q f μ < ⊤

/-- Definitional characterization of `PaperLib.MeasureTheory.MemVarLebesgue`. -/
@[simp, grind =]
theorem memVarLebesgue_iff {q : X → ℝ} {f : X → E} {μ : Measure X} :
    MemVarLebesgue q f μ ↔ AEStronglyMeasurable f μ ∧ eVarLuxemburgNorm q f μ < ⊤ :=
  Iff.rfl

/-- Every function in `MemVarLebesgue q f μ` is `μ`-almost everywhere strongly measurable. -/
theorem MemVarLebesgue.aestronglyMeasurable {q : X → ℝ} {f : X → E} {μ : Measure X}
    (hf : MemVarLebesgue q f μ) : AEStronglyMeasurable f μ :=
  hf.1

/-- Every function in `MemVarLebesgue q f μ` has finite extended Luxemburg norm. -/
theorem MemVarLebesgue.eVarLuxemburgNorm_lt_top {q : X → ℝ} {f : X → E} {μ : Measure X}
    (hf : MemVarLebesgue q f μ) : eVarLuxemburgNorm q f μ < ⊤ :=
  hf.2

/-- Almost-everywhere norm congruence invariance of `PaperLib.MeasureTheory.eVarLuxemburgNorm`. -/
theorem eVarLuxemburgNorm_congr_norm_ae (q : X → ℝ) {f : X → E} {g : X → F} {μ : Measure X}
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ = ‖g x‖) :
    eVarLuxemburgNorm q f μ = eVarLuxemburgNorm q g μ := by
  have hint : ∀ c : ℝ≥0,
      varLebesgueModular q (fun x ↦ (c : ℝ)⁻¹ • f x) μ =
        varLebesgueModular q (fun x ↦ (c : ℝ)⁻¹ • g x) μ := fun c ↦
    varLebesgueModular_congr_norm_ae q (hfg.mono fun x hx ↦ by simp [norm_smul, hx])
  simp_rw [eVarLuxemburgNorm_def, hint]

/-- Almost-everywhere congruence invariance of `PaperLib.MeasureTheory.eVarLuxemburgNorm`. -/
theorem eVarLuxemburgNorm_congr_ae (q : X → ℝ) {f g : X → E} {μ : Measure X} (hfg : f =ᵐ[μ] g) :
    eVarLuxemburgNorm q f μ = eVarLuxemburgNorm q g μ :=
  eVarLuxemburgNorm_congr_norm_ae q (hfg.mono fun _ hx ↦ by rw [hx])

/-- Almost-everywhere congruence invariance of `PaperLib.MeasureTheory.varLuxemburgNorm`. -/
theorem varLuxemburgNorm_congr_ae (q : X → ℝ) {f g : X → E} {μ : Measure X} (hfg : f =ᵐ[μ] g) :
    varLuxemburgNorm q f μ = varLuxemburgNorm q g μ := by
  simp only [varLuxemburgNorm_def, eVarLuxemburgNorm_congr_ae q hfg]

/-- Negation invariance of `PaperLib.MeasureTheory.eVarLuxemburgNorm`. -/
@[simp]
theorem eVarLuxemburgNorm_neg (q : X → ℝ) (f : X → E) (μ : Measure X) :
    eVarLuxemburgNorm q (-f) μ = eVarLuxemburgNorm q f μ :=
  eVarLuxemburgNorm_congr_norm_ae q (Eventually.of_forall fun _ ↦ norm_neg _)

/-- Negation invariance of `PaperLib.MeasureTheory.varLuxemburgNorm`. -/
@[simp]
theorem varLuxemburgNorm_neg (q : X → ℝ) (f : X → E) (μ : Measure X) :
    varLuxemburgNorm q (-f) μ = varLuxemburgNorm q f μ := by
  simp only [varLuxemburgNorm_def, eVarLuxemburgNorm_neg]

/-- Almost-everywhere monotonicity of `PaperLib.MeasureTheory.eVarLuxemburgNorm`. -/
theorem eVarLuxemburgNorm_mono_ae {q : X → ℝ} {qMin qMax : ℝ} {f : X → E} {g : X → F}
    {μ : Measure X} (hq : HasEssentialExponentBounds q qMin qMax μ)
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) :
    eVarLuxemburgNorm q f μ ≤ eVarLuxemburgNorm q g μ := by
  refine le_sInf ?_
  rintro _ ⟨c, hc0, rfl, hmod⟩
  refine sInf_le ⟨c, hc0, rfl, (varLebesgueModular_mono_ae hq ?_).trans hmod⟩
  filter_upwards [hfg] with x hx
  simpa [norm_smul] using mul_le_mul_of_nonneg_left hx (inv_nonneg.2 c.coe_nonneg)

/-- **Sublevel characterization of the Luxemburg norm**: for `0 < r`,
`eVarLuxemburgNorm q f μ ≤ ENNReal.ofReal r ↔ varLebesgueModular q (fun x ↦ r⁻¹ • f x) μ ≤ 1`. -/
theorem eVarLuxemburgNorm_le_ofReal_iff {q : X → ℝ} {qMin qMax : ℝ} {f : X → E} {μ : Measure X}
    (hq : HasEssentialExponentBounds q qMin qMax μ) (hf : AEStronglyMeasurable f μ)
    {r : ℝ} (hr : 0 < r) :
    eVarLuxemburgNorm q f μ ≤ ENNReal.ofReal r ↔
      varLebesgueModular q (fun x ↦ r⁻¹ • f x) μ ≤ 1 := by
  refine ⟨fun hle ↦ ?_, fun hmod ↦ ?_⟩
  · set rSeq : ℕ → ℝ := fun n ↦ r * (1 + ((n : ℝ) + 1)⁻¹)
    have hr_lt : ∀ n, r < rSeq n := fun n ↦
      lt_mul_of_one_lt_right hr (lt_add_of_pos_right 1 (inv_pos.2 (by positivity)))
    have hr_pos : ∀ n, 0 < rSeq n := fun n ↦ hr.trans (hr_lt n)
    have hseq_mod : ∀ n, varLebesgueModular q (fun x ↦ (rSeq n)⁻¹ • f x) μ ≤ 1 := fun n ↦ by
      have hlt : eVarLuxemburgNorm q f μ < ENNReal.ofReal (rSeq n) :=
        hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hr_pos n)).2 (hr_lt n))
      rw [eVarLuxemburgNorm_def, sInf_lt_iff] at hlt
      obtain ⟨_, ⟨c, hc0, rfl, hc_mod⟩, hcr⟩ := hlt
      have hcr_real : (c : ℝ) < rSeq n :=
        (ENNReal.ofReal_lt_ofReal_iff (hr_pos n)).1 (by simpa using hcr)
      refine (varLebesgueModular_mono_ae hq (Eventually.of_forall fun x ↦ ?_)).trans hc_mod
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hr_pos n)),
        abs_of_pos (inv_pos.2 (NNReal.coe_pos.2 hc0))]
      exact mul_le_mul_of_nonneg_right
        ((inv_anti₀ (NNReal.coe_pos.2 hc0) hcr_real.le)) (norm_nonneg _)
    let g : ℕ → X → ℝ≥0∞ := fun n x ↦ ENNReal.ofReal (‖(rSeq n)⁻¹ • f x‖ ^ q x)
    have hg_meas : ∀ n, AEMeasurable (g n) μ := fun n ↦
      aemeasurable_ofReal_norm_rpow hq.aemeasurable (hf.const_smul _)
    have hmono : ∀ᵐ x ∂μ, Monotone (fun n ↦ g n x) := by
      filter_upwards [hq.ae_nonneg] with x hqx m n hmn
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) ?_ hqx)
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hr_pos m)),
        abs_of_pos (inv_pos.2 (hr_pos n))]
      have hr_anti : rSeq n ≤ rSeq m :=
        mul_le_mul_of_nonneg_left
          (add_le_add_right (inv_anti₀ (by positivity) (add_le_add_left (Nat.cast_le.2 hmn) 1)) 1)
          hr.le
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (hr_pos n) hr_anti) (norm_nonneg _)
    have hr_tend : Tendsto rSeq atTop (𝓝 r) := by
      have h1 : Tendsto (fun n : ℕ ↦ r * (1 + 1 / ((n : ℝ) + 1))) atTop (𝓝 (r * (1 + 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
      simpa [rSeq] using h1
    have hsup : ∀ᵐ x ∂μ, (⨆ n, g n x) = ENNReal.ofReal (‖r⁻¹ • f x‖ ^ q x) := by
      filter_upwards [hq.ae_nonneg, hmono] with x hqx hmx
      have htend_norm : Tendsto (fun n ↦ ‖(rSeq n)⁻¹ • f x‖) atTop (𝓝 ‖r⁻¹ • f x‖) := by
        have : Tendsto (fun n ↦ (rSeq n)⁻¹ * ‖f x‖) atTop (𝓝 (r⁻¹ * ‖f x‖)) :=
          (hr_tend.inv₀ hr.ne').mul tendsto_const_nhds
        simpa [norm_smul, abs_of_pos (hr_pos _), abs_of_pos hr] using this
      have htend_g : Tendsto (fun n ↦ g n x) atTop (𝓝 (ENNReal.ofReal (‖r⁻¹ • f x‖ ^ q x))) :=
        (ENNReal.continuous_ofReal.comp (Real.continuous_rpow_const hqx)).continuousAt.tendsto.comp
          htend_norm
      exact tendsto_nhds_unique
        (tendsto_atTop_ciSup hmx ⟨ENNReal.ofReal (‖r⁻¹ • f x‖ ^ q x), by
          rintro _ ⟨n, rfl⟩
          refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) ?_ hqx)
          simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hr_pos n)),
            abs_of_pos (inv_pos.2 hr)]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hr (hr_lt n).le) (norm_nonneg _)⟩)
        htend_g
    rw [varLebesgueModular_def, ← lintegral_congr_ae hsup, lintegral_iSup' hg_meas hmono]
    exact iSup_le hseq_mod
  · let c : ℝ≥0 := ⟨r, hr.le⟩
    have hc : (c : ℝ≥0∞) = ENNReal.ofReal r := (ENNReal.ofReal_eq_coe_nnreal hr.le).symm
    rw [← hc, eVarLuxemburgNorm_def]
    exact sInf_le ⟨c, hr, rfl, hmod⟩

/-- **Unit-ball characterization**: `eVarLuxemburgNorm q f μ ≤ 1 ↔ varLebesgueModular q f μ ≤ 1`. -/
theorem eVarLuxemburgNorm_le_one_iff {q : X → ℝ} {qMin qMax : ℝ} {f : X → E} {μ : Measure X}
    (hq : HasEssentialExponentBounds q qMin qMax μ) (hf : AEStronglyMeasurable f μ) :
    eVarLuxemburgNorm q f μ ≤ 1 ↔ varLebesgueModular q f μ ≤ 1 := by
  simpa using eVarLuxemburgNorm_le_ofReal_iff hq hf zero_lt_one

/-- **Definiteness of the extended Luxemburg norm**: `eVarLuxemburgNorm q f μ = 0 ↔ f =ᵐ[μ] 0`. -/
theorem eVarLuxemburgNorm_eq_zero_iff {q : X → ℝ} {qMin qMax : ℝ} {f : X → E} {μ : Measure X}
    (hq : HasEssentialExponentBounds q qMin qMax μ) (hf : AEStronglyMeasurable f μ) :
    eVarLuxemburgNorm q f μ = 0 ↔ f =ᵐ[μ] 0 := by
  refine ⟨fun h0 ↦ ?_, fun hae ↦ ?_⟩
  · have h_eps : ∀ ε : ℝ, 0 < ε → μ {x | ε ≤ ‖f x‖} = 0 := fun ε hε ↦ by
      by_contra hμ_ne
      let A : Set X := {x | ε ≤ ‖f x‖ ∧ q x ∈ Set.Icc qMin qMax}
      have hμA : μ A = μ {x | ε ≤ ‖f x‖} := by
        refine measure_congr ?_
        filter_upwards [hq.ae_mem_Icc] with x hx
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩
      have hμA_ne : μ A ≠ 0 := hμA ▸ hμ_ne
      obtain ⟨t, ht1, htM⟩ : ∃ t : ℝ, 1 ≤ t ∧ 1 < ENNReal.ofReal t * μ A := by
        rcases eq_or_ne (μ A) ⊤ with htop | hfin
        · refine ⟨2, by norm_num, ?_⟩
          rw [htop, ENNReal.ofReal_ofNat, ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
          exact ENNReal.one_lt_top
        · have hpos : 0 < (μ A).toReal := ENNReal.toReal_pos hμA_ne hfin
          let t : ℝ := max 1 (2 / (μ A).toReal)
          have ht1 : 1 ≤ t := le_max_left _ _
          have ht2 : 2 / (μ A).toReal ≤ t := le_max_right _ _
          refine ⟨t, ht1, ?_⟩
          rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (zero_le_one.trans ht1),
            ← ENNReal.ofReal_one,
            ENNReal.ofReal_lt_ofReal_iff (mul_pos (zero_lt_one.trans_le ht1) hpos)]
          have : 2 ≤ t * (μ A).toReal := (div_le_iff₀ hpos).1 ht2
          linarith
      have hr : 0 < ε / t := div_pos hε (zero_lt_one.trans_le ht1)
      have hint := (eVarLuxemburgNorm_le_ofReal_iff hq hf hr).1 (h0 ▸ zero_le)
      have hsub : ∀ x ∈ A, ENNReal.ofReal t ≤ ENNReal.ofReal (‖(ε / t)⁻¹ • f x‖ ^ q x) := by
        rintro x ⟨hxε, hqx1, _⟩
        refine ENNReal.ofReal_le_ofReal ?_
        have hnorm : t ≤ ‖(ε / t)⁻¹ • f x‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), inv_div, div_mul_eq_mul_div,
            le_div_iff₀ hε]
          exact mul_le_mul_of_nonneg_left hxε (zero_le_one.trans ht1)
        have hq1 : 1 ≤ q x := hq.one_le_lower.trans hqx1
        calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
          _ ≤ t ^ q x := Real.rpow_le_rpow_of_exponent_le ht1 hq1
          _ ≤ ‖(ε / t)⁻¹ • f x‖ ^ q x :=
            Real.rpow_le_rpow (zero_le_one.trans ht1) hnorm (zero_le_one.trans hq1)
      have hbound : ENNReal.ofReal t * μ A ≤ varLebesgueModular q (fun x ↦ (ε / t)⁻¹ • f x) μ := by
        calc ENNReal.ofReal t * μ A = ∫⁻ _ in A, ENNReal.ofReal t ∂μ := by
              rw [setLIntegral_const]
          _ ≤ ∫⁻ x in A, ENNReal.ofReal (‖(ε / t)⁻¹ • f x‖ ^ q x) ∂μ :=
              setLIntegral_mono_ae
                (aemeasurable_ofReal_norm_rpow hq.aemeasurable (hf.const_smul _)).restrict
                (Eventually.of_forall hsub)
          _ ≤ varLebesgueModular q (fun x ↦ (ε / t)⁻¹ • f x) μ := setLIntegral_le_lintegral _ _
      exact not_lt_of_ge (hbound.trans hint) htM
    have hae : ∀ᵐ x ∂μ, ∀ n : ℕ, ‖f x‖ < 1 / ((n : ℝ) + 1) :=
      ae_all_iff.2 fun n ↦ ae_iff.2 (by simpa only [not_lt] using h_eps _ (by positivity))
    filter_upwards [hae] with x hx
    rw [Pi.zero_apply, ← norm_le_zero_iff]
    exact le_of_tendsto_of_tendsto' (b := atTop) tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat fun n ↦ (hx n).le
  · refine nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun c hc _ ↦ ?_
    rw [zero_add, ← ENNReal.ofReal_coe_nnreal,
      eVarLuxemburgNorm_le_ofReal_iff hq hf (NNReal.coe_pos.2 hc)]
    have hsmul : (fun x ↦ ((c : ℝ))⁻¹ • f x) =ᵐ[μ] 0 := hae.mono fun x hx ↦ by simp [hx]
    rw [varLebesgueModular_congr_ae q hsmul, varLebesgueModular_zero hq]
    exact zero_le_one

/-- **Definiteness of the real-valued Luxemburg norm** on `MemVarLebesgue`:
`varLuxemburgNorm q f μ = 0 ↔ f =ᵐ[μ] 0`. -/
theorem varLuxemburgNorm_eq_zero_iff {q : X → ℝ} {qMin qMax : ℝ} {f : X → E} {μ : Measure X}
    (hq : HasEssentialExponentBounds q qMin qMax μ) (hf : MemVarLebesgue q f μ) :
    varLuxemburgNorm q f μ = 0 ↔ f =ᵐ[μ] 0 := by
  rw [varLuxemburgNorm_def, ENNReal.toReal_eq_zero_iff,
    or_iff_left hf.eVarLuxemburgNorm_lt_top.ne,
    eVarLuxemburgNorm_eq_zero_iff hq hf.aestronglyMeasurable]

/-- **Absolute homogeneity of the extended Luxemburg norm**:
`eVarLuxemburgNorm q (fun x ↦ c • f x) μ = ENNReal.ofReal |c| * eVarLuxemburgNorm q f μ`. -/
theorem eVarLuxemburgNorm_smul {q : X → ℝ} {qMin qMax : ℝ} {μ : Measure X}
    (hq : HasEssentialExponentBounds q qMin qMax μ) (c : ℝ) (f : X → E) :
    eVarLuxemburgNorm q (fun x ↦ c • f x) μ = ENNReal.ofReal |c| * eVarLuxemburgNorm q f μ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul, abs_zero, ENNReal.ofReal_zero, zero_mul]
    refine nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun d hd _ ↦ ?_
    rw [zero_add]
    have h0 : (fun _ : X ↦ (d : ℝ)⁻¹ • (0 : E)) = 0 := by ext; simp
    have hmod : varLebesgueModular q (fun _ ↦ (d : ℝ)⁻¹ • (0 : E)) μ ≤ 1 := by
      rw [h0, varLebesgueModular_zero hq]; exact zero_le_one
    exact sInf_le ⟨d, hd, rfl, hmod⟩
  · have hc_abs : 0 < |c| := abs_pos.2 hc
    let a : ℝ≥0 := ⟨|c|, abs_nonneg c⟩
    have ha0 : 0 < a := hc_abs
    have ha_coe : (a : ℝ≥0∞) = ENNReal.ofReal |c| :=
      (ENNReal.ofReal_eq_coe_nnreal (abs_nonneg c)).symm
    have hscale : ∀ (k : ℝ≥0), 0 < k → ∀ (g : X → E),
        eVarLuxemburgNorm q (fun x ↦ (k : ℝ) • g x) μ ≤ (k : ℝ≥0∞) * eVarLuxemburgNorm q g μ := by
      intro k hk g
      rw [← ENNReal.inv_mul_le_iff (ENNReal.coe_ne_zero.2 hk.ne') ENNReal.coe_ne_top,
        eVarLuxemburgNorm_def, eVarLuxemburgNorm_def]
      refine le_sInf ?_
      rintro _ ⟨d, hd0, rfl, hd_mod⟩
      have hkd_mod :
          varLebesgueModular q (fun x ↦ ((k * d : ℝ≥0) : ℝ)⁻¹ • ((k : ℝ) • g x)) μ ≤ 1 := by
        refine (le_of_eq ?_).trans hd_mod
        refine varLebesgueModular_congr_norm_ae q (Eventually.of_forall fun x ↦ ?_)
        simp [NNReal.coe_mul, norm_smul]
        field_simp [(NNReal.coe_pos.2 hk).ne']
      have hmem : ((k * d : ℝ≥0) : ℝ≥0∞) ∈
          {r : ℝ≥0∞ | ∃ b : ℝ≥0, 0 < b ∧ r = b ∧
            varLebesgueModular q (fun x ↦ (b : ℝ)⁻¹ • ((k : ℝ) • g x)) μ ≤ 1} :=
        ⟨k * d, mul_pos hk hd0, rfl, hkd_mod⟩
      calc (k : ℝ≥0∞)⁻¹ * sInf {r : ℝ≥0∞ | ∃ b : ℝ≥0, 0 < b ∧ r = b ∧
              varLebesgueModular q (fun x ↦ (b : ℝ)⁻¹ • ((k : ℝ) • g x)) μ ≤ 1}
          ≤ (k : ℝ≥0∞)⁻¹ * (k * d : ℝ≥0) :=
            mul_le_mul_of_nonneg_left (sInf_le hmem) zero_le
        _ = (d : ℝ≥0∞) := by
            rw [ENNReal.coe_mul, ← mul_assoc,
              ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hk.ne') ENNReal.coe_ne_top, one_mul]
    have hnorm_eq : eVarLuxemburgNorm q (fun x ↦ c • f x) μ =
        eVarLuxemburgNorm q (fun x ↦ (a : ℝ) • f x) μ := by
      refine eVarLuxemburgNorm_congr_norm_ae q (Eventually.of_forall fun x ↦ ?_)
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (NNReal.coe_pos.2 ha0)]
      rfl
    rw [hnorm_eq, ← ha_coe]
    refine le_antisymm (hscale a ha0 f) ?_
    have hinv : eVarLuxemburgNorm q f μ ≤
        (a : ℝ≥0∞)⁻¹ * eVarLuxemburgNorm q (fun x ↦ (a : ℝ) • f x) μ := by
      have h1 := hscale a⁻¹ (inv_pos.2 ha0) (fun x ↦ (a : ℝ) • f x)
      have hcancel : (fun x ↦ ((a⁻¹ : ℝ≥0) : ℝ) • ((a : ℝ) • f x)) = f := by
        ext x
        simp [NNReal.coe_inv, smul_smul, inv_mul_cancel₀ (NNReal.coe_ne_zero.2 ha0.ne')]
      rwa [hcancel, ENNReal.coe_inv ha0.ne'] at h1
    have hmul := mul_le_mul_of_nonneg_left (a := (a : ℝ≥0∞)) hinv zero_le
    rwa [← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 ha0.ne') ENNReal.coe_ne_top, one_mul] at hmul

/-- **Absolute homogeneity of the real-valued Luxemburg norm**:
`varLuxemburgNorm q (fun x ↦ c • f x) μ = |c| * varLuxemburgNorm q f μ`. -/
theorem varLuxemburgNorm_smul {q : X → ℝ} {qMin qMax : ℝ} {μ : Measure X}
    (hq : HasEssentialExponentBounds q qMin qMax μ) (c : ℝ) (f : X → E) :
    varLuxemburgNorm q (fun x ↦ c • f x) μ = |c| * varLuxemburgNorm q f μ := by
  simp only [varLuxemburgNorm_def, eVarLuxemburgNorm_smul hq, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c)]

/-- **Minkowski triangle inequality for the extended Luxemburg norm**:
`eVarLuxemburgNorm q (f + g) μ ≤ eVarLuxemburgNorm q f μ + eVarLuxemburgNorm q g μ`. -/
theorem eVarLuxemburgNorm_add_le {q : X → ℝ} {qMin qMax : ℝ} {f g : X → E} {μ : Measure X}
    (hq : HasEssentialExponentBounds q qMin qMax μ)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eVarLuxemburgNorm q (f + g) μ ≤ eVarLuxemburgNorm q f μ + eVarLuxemburgNorm q g μ := by
  have hzero : ∀ {u v : X → E}, AEStronglyMeasurable u μ → eVarLuxemburgNorm q u μ = 0 →
      eVarLuxemburgNorm q (u + v) μ = eVarLuxemburgNorm q v μ := by
    intro u v hu hu0
    refine eVarLuxemburgNorm_congr_ae q ?_
    filter_upwards [(eVarLuxemburgNorm_eq_zero_iff hq hu).1 hu0] with x hx
    simp [hx]
  rcases eq_or_ne (eVarLuxemburgNorm q f μ) ⊤ with hftop | hffin
  · simp [hftop]
  rcases eq_or_ne (eVarLuxemburgNorm q g μ) ⊤ with hgtop | hgfin
  · simp [hgtop]
  rcases eq_or_ne (eVarLuxemburgNorm q f μ) 0 with hf0 | hf0
  · rw [hf0, zero_add, hzero hf hf0]
  rcases eq_or_ne (eVarLuxemburgNorm q g μ) 0 with hg0 | hg0
  · rw [hg0, add_zero, add_comm f g, hzero hg hg0]
  lift eVarLuxemburgNorm q f μ to ℝ≥0 using hffin with a ha
  lift eVarLuxemburgNorm q g μ to ℝ≥0 using hgfin with b hb
  have ha0 : 0 < a := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hf0)
  have hb0 : 0 < b := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hg0)
  have hab0 : 0 < a + b := add_pos ha0 hb0
  have ha_real : 0 < (a : ℝ) := NNReal.coe_pos.2 ha0
  have hb_real : 0 < (b : ℝ) := NNReal.coe_pos.2 hb0
  have hab_real : 0 < ((a + b : ℝ≥0) : ℝ) := NNReal.coe_pos.2 hab0
  rw [← ENNReal.coe_add, ← ENNReal.ofReal_coe_nnreal,
    eVarLuxemburgNorm_le_ofReal_iff hq (hf.add hg) hab_real]
  have hint_f : varLebesgueModular q (fun x ↦ (a : ℝ)⁻¹ • f x) μ ≤ 1 :=
    (eVarLuxemburgNorm_le_ofReal_iff hq hf ha_real).1
      (by rw [ENNReal.ofReal_coe_nnreal]; exact ha.symm.le)
  have hint_g : varLebesgueModular q (fun x ↦ (b : ℝ)⁻¹ • g x) μ ≤ 1 :=
    (eVarLuxemburgNorm_le_ofReal_iff hq hg hb_real).1
      (by rw [ENNReal.ofReal_coe_nnreal]; exact hb.symm.le)
  let θ₁ : ℝ := (a : ℝ) / ((a + b : ℝ≥0) : ℝ)
  let θ₂ : ℝ := (b : ℝ) / ((a + b : ℝ≥0) : ℝ)
  have hθ₁ : 0 ≤ θ₁ := div_nonneg ha_real.le hab_real.le
  have hθ₂ : 0 ≤ θ₂ := div_nonneg hb_real.le hab_real.le
  have hθ_sum : θ₁ + θ₂ = 1 := by
    simp only [θ₁, θ₂, NNReal.coe_add, ← add_div]
    exact div_self hab_real.ne'
  have hpt : ∀ᵐ x ∂μ,
      ENNReal.ofReal (‖((a + b : ℝ≥0) : ℝ)⁻¹ • (f + g) x‖ ^ q x) ≤
        ENNReal.ofReal θ₁ * ENNReal.ofReal (‖(a : ℝ)⁻¹ • f x‖ ^ q x) +
          ENNReal.ofReal θ₂ * ENNReal.ofReal (‖(b : ℝ)⁻¹ • g x‖ ^ q x) := by
    filter_upwards [hq.ae_one_le] with x hqx
    have hqx0 : 0 ≤ q x := zero_le_one.trans hqx
    have hnorm_le : ‖((a + b : ℝ≥0) : ℝ)⁻¹ • (f + g) x‖ ≤
        θ₁ * ‖(a : ℝ)⁻¹ • f x‖ + θ₂ * ‖(b : ℝ)⁻¹ • g x‖ := by
      have h1 : θ₁ * ‖(a : ℝ)⁻¹ • f x‖ = ((a + b : ℝ≥0) : ℝ)⁻¹ * ‖f x‖ := by
        simp only [θ₁, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha_real)]
        field_simp [ha_real.ne', hab_real.ne']
      have h2 : θ₂ * ‖(b : ℝ)⁻¹ • g x‖ = ((a + b : ℝ≥0) : ℝ)⁻¹ * ‖g x‖ := by
        simp only [θ₂, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hb_real)]
        field_simp [hb_real.ne', hab_real.ne']
      rw [h1, h2, ← mul_add]
      simp only [Pi.add_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hab_real)]
      exact mul_le_mul_of_nonneg_left (norm_add_le (f x) (g x)) (inv_nonneg.2 hab_real.le)
    have hconv := (convexOn_rpow hqx).2 (mem_Ici.2 (norm_nonneg ((a : ℝ)⁻¹ • f x)))
      (mem_Ici.2 (norm_nonneg ((b : ℝ)⁻¹ • g x))) hθ₁ hθ₂ hθ_sum
    simp only [smul_eq_mul] at hconv
    have hrpow_le : ‖((a + b : ℝ≥0) : ℝ)⁻¹ • (f + g) x‖ ^ q x ≤
        θ₁ * ‖(a : ℝ)⁻¹ • f x‖ ^ q x + θ₂ * ‖(b : ℝ)⁻¹ • g x‖ ^ q x :=
      (Real.rpow_le_rpow (norm_nonneg _) hnorm_le hqx0).trans hconv
    rw [← ENNReal.ofReal_mul hθ₁, ← ENNReal.ofReal_mul hθ₂,
      ← ENNReal.ofReal_add (mul_nonneg hθ₁ (Real.rpow_nonneg (norm_nonneg _) _))
        (mul_nonneg hθ₂ (Real.rpow_nonneg (norm_nonneg _) _))]
    exact ENNReal.ofReal_le_ofReal hrpow_le
  have hm₁ : AEMeasurable
      (fun x ↦ ENNReal.ofReal θ₁ * ENNReal.ofReal (‖(a : ℝ)⁻¹ • f x‖ ^ q x)) μ :=
    (aemeasurable_ofReal_norm_rpow hq.aemeasurable (hf.const_smul _)).const_mul _
  rw [varLebesgueModular_def]
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_add_left' hm₁, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ENNReal.ofReal θ₁ * varLebesgueModular q (fun x ↦ (a : ℝ)⁻¹ • f x) μ +
          ENNReal.ofReal θ₂ * varLebesgueModular q (fun x ↦ (b : ℝ)⁻¹ • g x) μ
      ≤ ENNReal.ofReal θ₁ * 1 + ENNReal.ofReal θ₂ * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hint_f zero_le)
          (mul_le_mul_of_nonneg_left hint_g zero_le)
    _ = 1 := by
        rw [mul_one, mul_one, ← ENNReal.ofReal_add hθ₁ hθ₂, hθ_sum, ENNReal.ofReal_one]

/-- **Minkowski triangle inequality for the real-valued Luxemburg norm** on `MemVarLebesgue`. -/
theorem varLuxemburgNorm_add_le {q : X → ℝ} {qMin qMax : ℝ} {f g : X → E} {μ : Measure X}
    (hq : HasEssentialExponentBounds q qMin qMax μ)
    (hf : MemVarLebesgue q f μ) (hg : MemVarLebesgue q g μ) :
    varLuxemburgNorm q (f + g) μ ≤ varLuxemburgNorm q f μ + varLuxemburgNorm q g μ := by
  simp only [varLuxemburgNorm_def]
  rw [← ENNReal.toReal_add hf.eVarLuxemburgNorm_lt_top.ne hg.eVarLuxemburgNorm_lt_top.ne]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨hf.eVarLuxemburgNorm_lt_top.ne, hg.eVarLuxemburgNorm_lt_top.ne⟩)
    (eVarLuxemburgNorm_add_le hq hf.aestronglyMeasurable hg.aestronglyMeasurable)

/-- **Existence-of-scale modular criterion** for membership in `L^{q(·)}(μ)`:
`MemVarLebesgue q f μ` holds iff `f` is `μ`-almost everywhere strongly measurable and
`varLebesgueModular q (fun x ↦ c⁻¹ • f x) μ < ⊤` for some `c > 0`. -/
theorem memVarLebesgue_iff_exists_modular_lt_top {q : X → ℝ} {qMin qMax : ℝ} {f : X → E}
    {μ : Measure X} (hq : HasEssentialExponentBounds q qMin qMax μ) :
    MemVarLebesgue q f μ ↔
      AEStronglyMeasurable f μ ∧
        ∃ c : ℝ, 0 < c ∧ varLebesgueModular q (fun x ↦ c⁻¹ • f x) μ < ⊤ := by
  refine ⟨fun ⟨hf, hlt⟩ ↦ ⟨hf, ?_⟩, fun ⟨hf, c, hc, hmod⟩ ↦ ⟨hf, ?_⟩⟩
  · rw [eVarLuxemburgNorm_def, sInf_lt_iff] at hlt
    obtain ⟨_, ⟨c, hc0, rfl, hc_mod⟩, _⟩ := hlt
    exact ⟨c, NNReal.coe_pos.2 hc0, hc_mod.trans_lt ENNReal.one_lt_top⟩
  · let M := varLebesgueModular q (fun x ↦ c⁻¹ • f x) μ
    let m : ℝ := max 1 M.toReal
    have hm1 : 1 ≤ m := le_max_left _ _
    have hm_pos : 0 < m := zero_lt_one.trans_le hm1
    have hM_le : M ≤ ENNReal.ofReal m := by
      dsimp only [M]
      rw [← ENNReal.ofReal_toReal hmod.ne]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    have hcm_pos : 0 < c * m := mul_pos hc hm_pos
    have hmod_cm : varLebesgueModular q (fun x ↦ (c * m)⁻¹ • f x) μ ≤ 1 := by
      have hpt : ∀ᵐ x ∂μ,
          ENNReal.ofReal (‖(c * m)⁻¹ • f x‖ ^ q x) ≤
            ENNReal.ofReal m⁻¹ * ENNReal.ofReal (‖c⁻¹ • f x‖ ^ q x) := by
        filter_upwards [hq.ae_one_le] with x hqx
        have hnorm : ‖(c * m)⁻¹ • f x‖ = m⁻¹ * ‖c⁻¹ • f x‖ := by
          rw [mul_inv, mul_comm c⁻¹ m⁻¹, mul_smul, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.2 hm_pos)]
        have hpow_le : (m⁻¹) ^ q x ≤ m⁻¹ := by
          calc (m⁻¹) ^ q x ≤ (m⁻¹) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge' (inv_nonneg.2 hm_pos.le)
                  (inv_le_one_of_one_le₀ hm1) zero_le_one hqx
            _ = m⁻¹ := Real.rpow_one _
        rw [hnorm, Real.mul_rpow (inv_nonneg.2 hm_pos.le) (norm_nonneg _),
          ← ENNReal.ofReal_mul (inv_nonneg.2 hm_pos.le)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpow_le
          (Real.rpow_nonneg (norm_nonneg _) _))
      rw [varLebesgueModular_def]
      refine (lintegral_mono_ae hpt).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal m⁻¹ * M
          ≤ ENNReal.ofReal m⁻¹ * ENNReal.ofReal m :=
            mul_le_mul_of_nonneg_left hM_le zero_le
        _ = ENNReal.ofReal (m⁻¹ * m) :=
            (ENNReal.ofReal_mul (inv_nonneg.2 hm_pos.le)).symm
        _ = 1 := by rw [inv_mul_cancel₀ hm_pos.ne', ENNReal.ofReal_one]
    exact ((eVarLuxemburgNorm_le_ofReal_iff hq hf hcm_pos).2 hmod_cm).trans_lt
      ENNReal.ofReal_lt_top

/-- **Modular characterization of membership in `L^{q(·)}(μ)`** under essential bounds
`1 ≤ qMin ≤ q(x) ≤ qMax < ∞`:
`MemVarLebesgue q f μ ↔ AEStronglyMeasurable f μ ∧ varLebesgueModular q f μ < ⊤`. -/
theorem memVarLebesgue_iff_modular_lt_top {q : X → ℝ} {qMin qMax : ℝ} {f : X → E} {μ : Measure X}
    (hq : HasEssentialExponentBounds q qMin qMax μ) :
    MemVarLebesgue q f μ ↔ AEStronglyMeasurable f μ ∧ varLebesgueModular q f μ < ⊤ := by
  refine ⟨fun hmem ↦ ⟨hmem.aestronglyMeasurable, ?_⟩, fun ⟨hf, hmod⟩ ↦ ?_⟩
  · obtain ⟨_, c, hc, hc_mod⟩ := (memVarLebesgue_iff_exists_modular_lt_top hq).1 hmem
    let K : ℝ := max 1 c
    have hK1 : 1 ≤ K := le_max_left _ _
    have hKc : c ≤ K := le_max_right _ _
    have hK_pos : 0 < K := zero_lt_one.trans_le hK1
    have hpt : ∀ᵐ x ∂μ,
        ENNReal.ofReal (‖f x‖ ^ q x) ≤
          ENNReal.ofReal (K ^ qMax) * ENNReal.ofReal (‖c⁻¹ • f x‖ ^ q x) := by
      filter_upwards [hq.ae_mem_Icc] with x ⟨hqx1, hqx2⟩
      have hqx0 : 0 ≤ q x := zero_le_one.trans (hq.one_le_lower.trans hqx1)
      have hnorm : ‖f x‖ = K * ‖K⁻¹ • f x‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hK_pos)]
        rw [← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul]
      have hK_pow : K ^ q x ≤ K ^ qMax := Real.rpow_le_rpow_of_exponent_le hK1 hqx2
      have hinv_le : ‖K⁻¹ • f x‖ ≤ ‖c⁻¹ • f x‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hK_pos),
          abs_of_pos (inv_pos.2 hc)]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hc hKc) (norm_nonneg _)
      rw [hnorm, Real.mul_rpow hK_pos.le (norm_nonneg _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hK_pos.le _)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul hK_pow
        (Real.rpow_le_rpow (norm_nonneg _) hinv_le hqx0)
        (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hK_pos.le _))
    rw [varLebesgueModular_def]
    refine (lintegral_mono_ae hpt).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc_mod
  · exact (memVarLebesgue_iff_exists_modular_lt_top hq).2 ⟨hf, 1, zero_lt_one, by simpa using hmod⟩

/-- The zero function belongs to `MemVarLebesgue q · μ`. -/
theorem memVarLebesgue_zero {q : X → ℝ} {qMin qMax : ℝ} {μ : Measure X}
    (hq : HasEssentialExponentBounds q qMin qMax μ) :
    MemVarLebesgue q (0 : X → E) μ :=
  (memVarLebesgue_iff_modular_lt_top hq).2
    ⟨aestronglyMeasurable_zero, by rw [varLebesgueModular_zero hq]; exact ENNReal.zero_lt_top⟩

/-- Almost-everywhere congruence invariance of `PaperLib.MeasureTheory.MemVarLebesgue`. -/
theorem MemVarLebesgue.congr_ae {q : X → ℝ} {f g : X → E} {μ : Measure X}
    (hf : MemVarLebesgue q f μ) (hfg : f =ᵐ[μ] g) :
    MemVarLebesgue q g μ :=
  ⟨hf.aestronglyMeasurable.congr hfg,
    (eVarLuxemburgNorm_congr_ae q hfg.symm).trans_lt hf.eVarLuxemburgNorm_lt_top⟩

/-- Closure of `MemVarLebesgue q · μ` under negation. -/
theorem memVarLebesgue_neg {q : X → ℝ} {f : X → E} {μ : Measure X}
    (hf : MemVarLebesgue q f μ) :
    MemVarLebesgue q (-f) μ :=
  ⟨hf.aestronglyMeasurable.neg, by simpa using hf.eVarLuxemburgNorm_lt_top⟩

/-- Closure of `MemVarLebesgue q · μ` under addition. -/
theorem memVarLebesgue_add {q : X → ℝ} {qMin qMax : ℝ} {f g : X → E} {μ : Measure X}
    (hq : HasEssentialExponentBounds q qMin qMax μ)
    (hf : MemVarLebesgue q f μ) (hg : MemVarLebesgue q g μ) :
    MemVarLebesgue q (f + g) μ :=
  ⟨hf.aestronglyMeasurable.add hg.aestronglyMeasurable,
    (eVarLuxemburgNorm_add_le hq hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt
      (ENNReal.add_lt_top.2 ⟨hf.eVarLuxemburgNorm_lt_top, hg.eVarLuxemburgNorm_lt_top⟩)⟩

/-- Closure of `MemVarLebesgue q · μ` under subtraction. -/
theorem memVarLebesgue_sub {q : X → ℝ} {qMin qMax : ℝ} {f g : X → E} {μ : Measure X}
    (hq : HasEssentialExponentBounds q qMin qMax μ)
    (hf : MemVarLebesgue q f μ) (hg : MemVarLebesgue q g μ) :
    MemVarLebesgue q (f - g) μ := by
  simpa [sub_eq_add_neg] using memVarLebesgue_add hq hf (memVarLebesgue_neg hg)

/-- Closure of `MemVarLebesgue q · μ` under scalar multiplication. -/
theorem memVarLebesgue_smul {q : X → ℝ} {qMin qMax : ℝ} {μ : Measure X}
    (hq : HasEssentialExponentBounds q qMin qMax μ) (c : ℝ) {f : X → E}
    (hf : MemVarLebesgue q f μ) :
    MemVarLebesgue q (fun x ↦ c • f x) μ :=
  ⟨hf.aestronglyMeasurable.const_smul c,
    (eVarLuxemburgNorm_smul hq c f).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eVarLuxemburgNorm_lt_top)⟩

/-- Lattice-ideal domination: if `f` is `μ`-almost everywhere strongly measurable,
`g ∈ L^{q(·)}(μ)`, and `‖f x‖ ≤ ‖g x‖` almost everywhere, then `f ∈ L^{q(·)}(μ)`. -/
theorem memVarLebesgue_of_norm_le_ae {q : X → ℝ} {qMin qMax : ℝ} {f : X → E} {g : X → F}
    {μ : Measure X} (hq : HasEssentialExponentBounds q qMin qMax μ)
    (hf : AEStronglyMeasurable f μ) (hg : MemVarLebesgue q g μ)
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) :
    MemVarLebesgue q f μ :=
  ⟨hf, (eVarLuxemburgNorm_mono_ae hq hfg).trans_lt hg.eVarLuxemburgNorm_lt_top⟩

end LuxemburgAndSpace

section ModularNormComparison

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Unit modular attainment**: under essential exponent bounds `1 ≤ qMin ≤ q(x) ≤ qMax < ∞`, if
`f` is `μ`-almost everywhere strongly measurable with `0 < eVarLuxemburgNorm q f μ < ⊤`, then
`varLebesgueModular q (fun x ↦ (varLuxemburgNorm q f μ)⁻¹ • f x) μ = 1`. -/
theorem varLebesgueModular_apply_inv_varLuxemburgNorm {q : X → ℝ} {qMin qMax : ℝ} {f : X → E}
    {μ : Measure X} (hq : HasEssentialExponentBounds q qMin qMax μ)
    (hf : AEStronglyMeasurable f μ)
    (h0 : 0 < eVarLuxemburgNorm q f μ) (htop : eVarLuxemburgNorm q f μ < ⊤) :
    varLebesgueModular q (fun x ↦ (varLuxemburgNorm q f μ)⁻¹ • f x) μ = 1 := by
  set ν := varLuxemburgNorm q f μ
  have hν_pos : 0 < ν := ENNReal.toReal_pos h0.ne' htop.ne
  have hν_ofReal : ENNReal.ofReal ν = eVarLuxemburgNorm q f μ := ENNReal.ofReal_toReal htop.ne
  have hle1 : varLebesgueModular q (fun x ↦ ν⁻¹ • f x) μ ≤ 1 :=
    (eVarLuxemburgNorm_le_ofReal_iff hq hf hν_pos).1 hν_ofReal.symm.le
  refine le_antisymm hle1 ?_
  by_contra hlt1
  push Not at hlt1
  have hmod_fin : varLebesgueModular q (fun x ↦ ν⁻¹ • f x) μ ≠ ⊤ :=
    (hlt1.trans ENNReal.one_lt_top).ne
  set M := (varLebesgueModular q (fun x ↦ ν⁻¹ • f x) μ).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hM_lt1 : M < 1 := by
    rw [← ENNReal.ofReal_lt_ofReal_iff zero_lt_one, ENNReal.ofReal_toReal hmod_fin,
      ENNReal.ofReal_one]
    exact hlt1
  obtain ⟨θ, hθ0, hθ1, hM_lt_θ⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ M < θ ^ qMax := by
    rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
    · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      rw [← hM0]
      exact Real.rpow_pos_of_pos (by norm_num) qMax
    · have hqMax_pos : 0 < qMax := hq.pos_upper
      set a := M ^ qMax⁻¹
      have ha0 : 0 < a := Real.rpow_pos_of_pos hM_pos _
      have ha1 : a < 1 := Real.rpow_lt_one hM_nn hM_lt1 (inv_pos.2 hqMax_pos)
      refine ⟨(a + 1) / 2, by linarith, by linarith, ?_⟩
      have ha_pow : a ^ qMax = M := Real.rpow_inv_rpow hM_nn hqMax_pos.ne'
      rw [← ha_pow]
      exact Real.rpow_lt_rpow ha0.le (by linarith) hqMax_pos
  have hr_pos : 0 < θ * ν := mul_pos hθ0 hν_pos
  have hθ_pow_pos : 0 < θ ^ qMax := Real.rpow_pos_of_pos hθ0 qMax
  have hpt : ∀ᵐ x ∂μ,
      ENNReal.ofReal (‖(θ * ν)⁻¹ • f x‖ ^ q x) ≤
        ENNReal.ofReal (θ ^ qMax)⁻¹ * ENNReal.ofReal (‖ν⁻¹ • f x‖ ^ q x) := by
    filter_upwards [hq.ae_mem_Icc] with x ⟨_, hqx2⟩
    have hnorm : ‖(θ * ν)⁻¹ • f x‖ = θ⁻¹ * ‖ν⁻¹ • f x‖ := by
      simp [norm_smul, abs_of_pos hθ0, abs_of_pos hν_pos]
      ring
    have hθ_inv_ge : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ0).2 hθ1.le
    have hθ_pow_le : (θ⁻¹) ^ q x ≤ (θ ^ qMax)⁻¹ := by
      calc (θ⁻¹) ^ q x ≤ (θ⁻¹) ^ qMax := Real.rpow_le_rpow_of_exponent_le hθ_inv_ge hqx2
        _ = (θ ^ qMax)⁻¹ := Real.inv_rpow hθ0.le qMax
    rw [hnorm, Real.mul_rpow (inv_nonneg.2 hθ0.le) (norm_nonneg _),
      ← ENNReal.ofReal_mul (inv_nonneg.2 hθ_pow_pos.le)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hθ_pow_le
      (Real.rpow_nonneg (norm_nonneg _) _))
  have hmod_r : varLebesgueModular q (fun x ↦ (θ * ν)⁻¹ • f x) μ ≤ 1 := by
    rw [varLebesgueModular_def]
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← varLebesgueModular_def,
      ← ENNReal.ofReal_toReal hmod_fin,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hθ_pow_pos.le), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_le_iff₀ hθ_pow_pos, mul_one]
    exact hM_lt_θ.le
  have hle_r := (eVarLuxemburgNorm_le_ofReal_iff hq hf hr_pos).2 hmod_r
  have hlt_ν : ENNReal.ofReal (θ * ν) < eVarLuxemburgNorm q f μ := by
    rw [← hν_ofReal, ENNReal.ofReal_lt_ofReal_iff hν_pos]
    nlinarith
  exact not_lt_of_ge hle_r hlt_ν

private lemma varLebesgueModular_rpow_bounds {q : X → ℝ} {qMin qMax : ℝ} {f : X → E}
    {μ : Measure X} (hq : HasEssentialExponentBounds q qMin qMax μ) (hf : MemVarLebesgue q f μ) :
    let ν := varLuxemburgNorm q f μ
    min (ν ^ qMax) (ν ^ qMin) ≤ (varLebesgueModular q f μ).toReal ∧
      (varLebesgueModular q f μ).toReal ≤ max (ν ^ qMax) (ν ^ qMin) := by
  intro ν
  have hmod_fin : varLebesgueModular q f μ ≠ ⊤ :=
    ((memVarLebesgue_iff_modular_lt_top hq).1 hf).2.ne
  rcases eq_or_lt_of_le (varLuxemburgNorm_nonneg q f μ) with hν0 | hν_pos
  · have hν_eq : ν = 0 := hν0.symm
    have hae0 : f =ᵐ[μ] 0 := (varLuxemburgNorm_eq_zero_iff hq hf).1 hν_eq
    have hmod0 : (varLebesgueModular q f μ).toReal = 0 := by
      rw [varLebesgueModular_congr_ae q hae0, varLebesgueModular_zero hq, ENNReal.toReal_zero]
    rw [hν_eq, hmod0, Real.zero_rpow hq.pos_upper.ne', Real.zero_rpow hq.pos_lower.ne',
      min_self, max_self]
    exact ⟨le_rfl, le_rfl⟩
  · have he0 : 0 < eVarLuxemburgNorm q f μ := by
      by_contra hle
      simp only [not_lt, nonpos_iff_eq_zero] at hle
      have : ν = 0 := by simp [ν, varLuxemburgNorm_def, hle]
      linarith
    have hunit : varLebesgueModular q (fun x ↦ ν⁻¹ • f x) μ = 1 :=
      varLebesgueModular_apply_inv_varLuxemburgNorm hq hf.aestronglyMeasurable he0
        hf.eVarLuxemburgNorm_lt_top
    have hfactor : ∀ x, ‖f x‖ ^ q x = ν ^ q x * ‖ν⁻¹ • f x‖ ^ q x := fun x ↦ by
      have hnorm : ‖f x‖ = ν * ‖ν⁻¹ • f x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hν_pos), ← mul_assoc,
          mul_inv_cancel₀ hν_pos.ne', one_mul]
      rw [hnorm, Real.mul_rpow hν_pos.le (norm_nonneg _)]
    have hbound : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
        (∀ᵐ x ∂μ, a ≤ ν ^ q x ∧ ν ^ q x ≤ b) →
        a ≤ (varLebesgueModular q f μ).toReal ∧ (varLebesgueModular q f μ).toReal ≤ b := by
      intro a b ha hb hab
      have hpt1 : ∀ᵐ x ∂μ,
          ENNReal.ofReal a * ENNReal.ofReal (‖ν⁻¹ • f x‖ ^ q x) ≤
            ENNReal.ofReal (‖f x‖ ^ q x) := by
        filter_upwards [hab] with x ⟨hax, _⟩
        rw [hfactor, ← ENNReal.ofReal_mul ha]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hax (Real.rpow_nonneg (norm_nonneg _) _))
      have hpt2 : ∀ᵐ x ∂μ,
          ENNReal.ofReal (‖f x‖ ^ q x) ≤
            ENNReal.ofReal b * ENNReal.ofReal (‖ν⁻¹ • f x‖ ^ q x) := by
        filter_upwards [hab] with x ⟨_, hxb⟩
        rw [hfactor, ← ENNReal.ofReal_mul hb]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hxb (Real.rpow_nonneg (norm_nonneg _) _))
      have hm_meas : AEMeasurable
          (fun x ↦ ENNReal.ofReal (‖ν⁻¹ • f x‖ ^ q x)) μ :=
        aemeasurable_ofReal_norm_rpow hq.aemeasurable (hf.aestronglyMeasurable.const_smul _)
      have h1 : ENNReal.ofReal a ≤ varLebesgueModular q f μ := by
        calc ENNReal.ofReal a = ENNReal.ofReal a * varLebesgueModular q (fun x ↦ ν⁻¹ • f x) μ := by
              rw [hunit, mul_one]
          _ = ∫⁻ x, ENNReal.ofReal a * ENNReal.ofReal (‖ν⁻¹ • f x‖ ^ q x) ∂μ := by
              rw [varLebesgueModular_def, lintegral_const_mul'' _ hm_meas]
          _ ≤ varLebesgueModular q f μ := lintegral_mono_ae hpt1
      have h2 : varLebesgueModular q f μ ≤ ENNReal.ofReal b := by
        calc varLebesgueModular q f μ
            ≤ ∫⁻ x, ENNReal.ofReal b * ENNReal.ofReal (‖ν⁻¹ • f x‖ ^ q x) ∂μ :=
              lintegral_mono_ae hpt2
          _ = ENNReal.ofReal b * varLebesgueModular q (fun x ↦ ν⁻¹ • f x) μ := by
              rw [varLebesgueModular_def, lintegral_const_mul'' _ hm_meas]
          _ = ENNReal.ofReal b := by rw [hunit, mul_one]
      refine ⟨?_, ?_⟩
      · have := ENNReal.toReal_mono hmod_fin h1
        rwa [ENNReal.toReal_ofReal ha] at this
      · have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
        rwa [ENNReal.toReal_ofReal hb] at this
    rcases le_or_gt ν 1 with hν1 | hν1
    · have hae_rpow : ∀ᵐ x ∂μ, ν ^ qMax ≤ ν ^ q x ∧ ν ^ q x ≤ ν ^ qMin := by
        filter_upwards [hq.ae_mem_Icc] with x ⟨hx1, hx2⟩
        have hqx0 : 0 ≤ q x := zero_le_one.trans (hq.one_le_lower.trans hx1)
        exact ⟨Real.rpow_le_rpow_of_exponent_ge' hν_pos.le hν1 hqx0 hx2,
          Real.rpow_le_rpow_of_exponent_ge' hν_pos.le hν1 hq.pos_lower.le hx1⟩
      have hpow_le : ν ^ qMax ≤ ν ^ qMin :=
        Real.rpow_le_rpow_of_exponent_ge' hν_pos.le hν1 hq.pos_lower.le hq.lower_le_upper
      rw [min_eq_left hpow_le, max_eq_right hpow_le]
      exact hbound (Real.rpow_nonneg hν_pos.le _) (Real.rpow_nonneg hν_pos.le _) hae_rpow
    · have hae_rpow : ∀ᵐ x ∂μ, ν ^ qMin ≤ ν ^ q x ∧ ν ^ q x ≤ ν ^ qMax := by
        filter_upwards [hq.ae_mem_Icc] with x ⟨hx1, hx2⟩
        exact ⟨Real.rpow_le_rpow_of_exponent_le hν1.le hx1,
          Real.rpow_le_rpow_of_exponent_le hν1.le hx2⟩
      have hpow_le : ν ^ qMin ≤ ν ^ qMax :=
        Real.rpow_le_rpow_of_exponent_le hν1.le hq.lower_le_upper
      rw [min_eq_right hpow_le, max_eq_left hpow_le]
      exact hbound (Real.rpow_nonneg hν_pos.le _) (Real.rpow_nonneg hν_pos.le _) hae_rpow

/-- **Modular lower bound in terms of the Luxemburg norm**:
`min (ν ^ qMax) (ν ^ qMin) ≤ (varLebesgueModular q f μ).toReal`
where `ν = varLuxemburgNorm q f μ`. -/
theorem min_rpow_le_toReal_varLebesgueModular {q : X → ℝ} {qMin qMax : ℝ} {f : X → E}
    {μ : Measure X} (hq : HasEssentialExponentBounds q qMin qMax μ) (hf : MemVarLebesgue q f μ) :
    min ((varLuxemburgNorm q f μ) ^ qMax) ((varLuxemburgNorm q f μ) ^ qMin) ≤
      (varLebesgueModular q f μ).toReal :=
  (varLebesgueModular_rpow_bounds hq hf).1

/-- **Modular upper bound in terms of the Luxemburg norm**:
`(varLebesgueModular q f μ).toReal ≤ max (ν ^ qMax) (ν ^ qMin)`
where `ν = varLuxemburgNorm q f μ`. -/
theorem toReal_varLebesgueModular_le_max_rpow {q : X → ℝ} {qMin qMax : ℝ} {f : X → E}
    {μ : Measure X} (hq : HasEssentialExponentBounds q qMin qMax μ) (hf : MemVarLebesgue q f μ) :
    (varLebesgueModular q f μ).toReal ≤
      max ((varLuxemburgNorm q f μ) ^ qMax) ((varLuxemburgNorm q f μ) ^ qMin) :=
  (varLebesgueModular_rpow_bounds hq hf).2

/-- **Equivalence of norm and modular convergence to zero** for sequences in `L^{q(·)}(μ)`:
`varLuxemburgNorm q (fun x ↦ f k x - f x) μ → 0` iff
`varLebesgueModular q (fun x ↦ f k x - f x) μ → 0`. -/
theorem tendsto_varLuxemburgNorm_sub_iff_tendsto_varLebesgueModular_sub
    {q : X → ℝ} {qMin qMax : ℝ} {μ : Measure X}
    (hq : HasEssentialExponentBounds q qMin qMax μ)
    {fSeq : ℕ → X → E} {f : X → E}
    (hf : ∀ k, MemVarLebesgue q (fun x ↦ fSeq k x - f x) μ) :
    Tendsto (fun k ↦ varLuxemburgNorm q (fun x ↦ fSeq k x - f x) μ) atTop (𝓝 0) ↔
      Tendsto (fun k ↦ varLebesgueModular q (fun x ↦ fSeq k x - f x) μ) atTop (𝓝 0) := by
  refine ⟨fun hnorm ↦ ?_, fun hmod ↦ ?_⟩
  · have hmax : Tendsto
        (fun k ↦ max ((varLuxemburgNorm q (fun x ↦ fSeq k x - f x) μ) ^ qMax)
          ((varLuxemburgNorm q (fun x ↦ fSeq k x - f x) μ) ^ qMin))
        atTop (𝓝 0) := by
      have hp1 : Tendsto (fun k ↦ (varLuxemburgNorm q (fun x ↦ fSeq k x - f x) μ) ^ qMax)
          atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.zero_rpow hq.pos_upper.ne'] using
          (Real.continuous_rpow_const hq.pos_upper.le).continuousAt.tendsto.comp hnorm
      have hp2 : Tendsto (fun k ↦ (varLuxemburgNorm q (fun x ↦ fSeq k x - f x) μ) ^ qMin)
          atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.zero_rpow hq.pos_lower.ne'] using
          (Real.continuous_rpow_const hq.pos_lower.le).continuousAt.tendsto.comp hnorm
      simpa using hp1.max hp2
    have htoReal : Tendsto
        (fun k ↦ (varLebesgueModular q (fun x ↦ fSeq k x - f x) μ).toReal) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmax
        (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        (Eventually.of_forall fun k ↦ toReal_varLebesgueModular_le_max_rpow hq (hf k))
    have hofReal : Tendsto
        (fun k ↦ ENNReal.ofReal (varLebesgueModular q (fun x ↦ fSeq k x - f x) μ).toReal)
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp htoReal
    refine hofReal.congr' ?_
    filter_upwards with k
    exact ENNReal.ofReal_toReal ((memVarLebesgue_iff_modular_lt_top hq).1 (hf k)).2.ne
  · have htoReal : Tendsto
        (fun k ↦ (varLebesgueModular q (fun x ↦ fSeq k x - f x) μ).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmod
    have hev_lt1 : ∀ᶠ k in atTop,
        (varLebesgueModular q (fun x ↦ fSeq k x - f x) μ).toReal < 1 :=
      htoReal.eventually (gt_mem_nhds zero_lt_one)
    have hpow_tend : Tendsto
        (fun k ↦ ((varLebesgueModular q (fun x ↦ fSeq k x - f x) μ).toReal) ^ qMax⁻¹)
        atTop (𝓝 0) := by
      have hpos : 0 < qMax⁻¹ := inv_pos.2 hq.pos_upper
      simpa [Function.comp_def, Real.zero_rpow hpos.ne'] using
        (Real.continuous_rpow_const hpos.le).continuousAt.tendsto.comp htoReal
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_tend
      (Eventually.of_forall fun _ ↦ varLuxemburgNorm_nonneg _ _ _) ?_
    filter_upwards [hev_lt1] with k hk1
    have hmin_le : min ((varLuxemburgNorm q (fun x ↦ fSeq k x - f x) μ) ^ qMax)
        ((varLuxemburgNorm q (fun x ↦ fSeq k x - f x) μ) ^ qMin) ≤
        (varLebesgueModular q (fun x ↦ fSeq k x - f x) μ).toReal :=
      min_rpow_le_toReal_varLebesgueModular hq (hf k)
    have hν_lt1 : varLuxemburgNorm q (fun x ↦ fSeq k x - f x) μ < 1 := by
      by_contra hge
      push Not at hge
      have h1 : 1 ≤ (varLuxemburgNorm q (fun x ↦ fSeq k x - f x) μ) ^ qMax :=
        Real.one_le_rpow hge hq.pos_upper.le
      have h2 : 1 ≤ (varLuxemburgNorm q (fun x ↦ fSeq k x - f x) μ) ^ qMin :=
        Real.one_le_rpow hge hq.pos_lower.le
      linarith [le_min h1 h2]
    have hpow_le : (varLuxemburgNorm q (fun x ↦ fSeq k x - f x) μ) ^ qMax ≤
        (varLuxemburgNorm q (fun x ↦ fSeq k x - f x) μ) ^ qMin :=
      Real.rpow_le_rpow_of_exponent_ge' (varLuxemburgNorm_nonneg _ _ _) hν_lt1.le
        hq.pos_lower.le hq.lower_le_upper
    rw [min_eq_left hpow_le] at hmin_le
    calc varLuxemburgNorm q (fun x ↦ fSeq k x - f x) μ
        = ((varLuxemburgNorm q (fun x ↦ fSeq k x - f x) μ) ^ qMax) ^ qMax⁻¹ :=
          (Real.rpow_rpow_inv (varLuxemburgNorm_nonneg _ _ _) hq.pos_upper.ne').symm
      _ ≤ ((varLebesgueModular q (fun x ↦ fSeq k x - f x) μ).toReal) ^ qMax⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg (varLuxemburgNorm_nonneg _ _ _) _) hmin_le
            (inv_pos.2 hq.pos_upper).le

private lemma rpow_one_sub_le_one_sub {u qMax r : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hrq : r ≤ qMax) :
    u ^ (1 - r) ≤ u ^ (1 - qMax) := by
  have hu_inv : 1 ≤ u⁻¹ := (one_le_inv₀ hu0).2 hu1.le
  calc u ^ (1 - r) = u ^ (-(r - 1)) := by ring_nf
    _ = (u⁻¹) ^ (r - 1) := by rw [Real.rpow_neg hu0.le, Real.inv_rpow hu0.le]
    _ ≤ (u⁻¹) ^ (qMax - 1) :=
        Real.rpow_le_rpow_of_exponent_le hu_inv (sub_le_sub_right hrq 1)
    _ = u ^ (-(qMax - 1)) := by rw [Real.rpow_neg hu0.le, Real.inv_rpow hu0.le]
    _ = u ^ (1 - qMax) := by ring_nf

private lemma rpow_add_le_one_add_mul {qMax ε : ℝ} (hqMax : 1 ≤ qMax) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r a b : ℝ}, 1 ≤ r → r ≤ qMax → 0 ≤ a → 0 ≤ b →
      (a + b) ^ r ≤ (1 + ε) * a ^ r + C * b ^ r := by
  have hqMax_pos : 0 < qMax := zero_lt_one.trans_le hqMax
  have h1ε : 1 < 1 + ε := lt_add_of_pos_right 1 hε
  let s : ℝ := (1 + ε) ^ (-(1 / qMax))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (zero_lt_one.trans h1ε) _
  have hs_lt1 : s < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg h1ε (neg_lt_zero.2 (one_div_pos.2 hqMax_pos))
  let t : ℝ := 1 - s
  have ht_pos : 0 < t := sub_pos.2 hs_lt1
  have ht_lt1 : t < 1 := sub_lt_self 1 hs_pos
  refine ⟨t ^ (1 - qMax), Real.rpow_pos_of_pos ht_pos _, ?_⟩
  intro r a b hr1 hrq ha hb
  have hab : a + b = s * (a / s) + t * (b / t) := by
    rw [mul_div_cancel₀ _ hs_pos.ne', mul_div_cancel₀ _ ht_pos.ne']
  have hconv := (convexOn_rpow hr1).2 (mem_Ici.2 (div_nonneg ha hs_pos.le))
    (mem_Ici.2 (div_nonneg hb ht_pos.le)) hs_pos.le ht_pos.le (add_sub_cancel s 1)
  simp only [smul_eq_mul] at hconv
  rw [hab]
  have hs_term : s * (a / s) ^ r = s ^ (1 - r) * a ^ r := by
    rw [Real.div_rpow ha hs_pos.le, Real.rpow_sub hs_pos 1 r, Real.rpow_one]
    ring
  have ht_term : t * (b / t) ^ r = t ^ (1 - r) * b ^ r := by
    rw [Real.div_rpow hb ht_pos.le, Real.rpow_sub ht_pos 1 r, Real.rpow_one]
    ring
  have hs_bound : s ^ (1 - r) ≤ 1 + ε := by
    calc s ^ (1 - r) ≤ s ^ (1 - qMax) := rpow_one_sub_le_one_sub hs_pos hs_lt1 hrq
      _ = (1 + ε) ^ (-(1 / qMax) * (1 - qMax)) := by
          simp only [s, ← Real.rpow_mul (zero_le_one.trans h1ε.le)]
      _ ≤ (1 + ε) ^ (1 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le h1ε.le ?_
          have hexp : -(1 / qMax) * (1 - qMax) = (qMax - 1) / qMax := by ring
          rw [hexp, div_le_one hqMax_pos]
          linarith
      _ = 1 + ε := Real.rpow_one _
  have ht_bound : t ^ (1 - r) ≤ t ^ (1 - qMax) :=
    rpow_one_sub_le_one_sub ht_pos ht_lt1 hrq
  calc (s * (a / s) + t * (b / t)) ^ r
      ≤ s * (a / s) ^ r + t * (b / t) ^ r := hconv
    _ = s ^ (1 - r) * a ^ r + t ^ (1 - r) * b ^ r := by rw [hs_term, ht_term]
    _ ≤ (1 + ε) * a ^ r + t ^ (1 - qMax) * b ^ r :=
        add_le_add (mul_le_mul_of_nonneg_right hs_bound (Real.rpow_nonneg ha _))
          (mul_le_mul_of_nonneg_right ht_bound (Real.rpow_nonneg hb _))

omit [NormedSpace ℝ E] in
private lemma varLebesgueModular_add_le_of_uniform {q : X → ℝ} {qMin qMax : ℝ} {μ : Measure X}
    (hq : HasEssentialExponentBounds q qMin qMax μ) {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (hunif : ∀ {r a b : ℝ}, 1 ≤ r → r ≤ qMax → 0 ≤ a → 0 ≤ b →
      (a + b) ^ r ≤ (1 + ε) * a ^ r + C * b ^ r)
    {u v : X → E} (hu : AEStronglyMeasurable u μ) :
    varLebesgueModular q (fun x ↦ u x + v x) μ ≤
      ENNReal.ofReal (1 + ε) * varLebesgueModular q u μ +
        ENNReal.ofReal C * varLebesgueModular q v μ := by
  have h1ε_nn : 0 ≤ 1 + ε := by linarith
  have hpt : ∀ᵐ x ∂μ,
      ENNReal.ofReal (‖u x + v x‖ ^ q x) ≤
        ENNReal.ofReal (1 + ε) * ENNReal.ofReal (‖u x‖ ^ q x) +
          ENNReal.ofReal C * ENNReal.ofReal (‖v x‖ ^ q x) := by
    filter_upwards [hq.ae_mem_Icc] with x ⟨hqx1, hqx2⟩
    have hq1 : 1 ≤ q x := hq.one_le_lower.trans hqx1
    have hq0 : 0 ≤ q x := zero_le_one.trans hq1
    have hpow : ‖u x + v x‖ ^ q x ≤ (1 + ε) * ‖u x‖ ^ q x + C * ‖v x‖ ^ q x :=
      (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hq0).trans
        (hunif hq1 hqx2 (norm_nonneg _) (norm_nonneg _))
    rw [← ENNReal.ofReal_mul h1ε_nn, ← ENNReal.ofReal_mul hC.le,
      ← ENNReal.ofReal_add (mul_nonneg h1ε_nn (Real.rpow_nonneg (norm_nonneg _) _))
        (mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg _) _))]
    exact ENNReal.ofReal_le_ofReal hpow
  have hm_u : AEMeasurable
      (fun x ↦ ENNReal.ofReal (1 + ε) * ENNReal.ofReal (‖u x‖ ^ q x)) μ :=
    (aemeasurable_ofReal_norm_rpow hq.aemeasurable hu).const_mul _
  rw [varLebesgueModular_def]
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_add_left' hm_u, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

/-- **Modular continuity under norm convergence**: if `f ∈ L^{q(·)}(μ)`, each `fSeq k` is
`μ`-almost everywhere strongly measurable, and
`varLebesgueModular q (fun x ↦ fSeq k x - f x) μ → 0`, then
`(varLebesgueModular q (fSeq k) μ).toReal → (varLebesgueModular q f μ).toReal`. -/
theorem tendsto_toReal_varLebesgueModular_of_tendsto_sub
    {q : X → ℝ} {qMin qMax : ℝ} {μ : Measure X}
    (hq : HasEssentialExponentBounds q qMin qMax μ)
    {fSeq : ℕ → X → E} {f : X → E}
    (hf : MemVarLebesgue q f μ) (hfk : ∀ k, AEStronglyMeasurable (fSeq k) μ)
    (hdiff : Tendsto (fun k ↦ varLebesgueModular q (fun x ↦ fSeq k x - f x) μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (varLebesgueModular q (fSeq k) μ).toReal) atTop
      (𝓝 (varLebesgueModular q f μ).toReal) := by
  have hf_mod_lt : varLebesgueModular q f μ < ⊤ :=
    ((memVarLebesgue_iff_modular_lt_top hq).1 hf).2
  have hdiff_toReal : Tendsto
      (fun k ↦ (varLebesgueModular q (fun x ↦ fSeq k x - f x) μ).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hdiff
  have hev_diff_lt : ∀ᶠ k in atTop,
      varLebesgueModular q (fun x ↦ fSeq k x - f x) μ < ⊤ :=
    hdiff.eventually (gt_mem_nhds ENNReal.zero_lt_top)
  obtain ⟨C₁, hC₁_pos, hunif₁⟩ := rpow_add_le_one_add_mul hq.one_le_upper zero_lt_one
  have hev_fk_lt : ∀ᶠ k in atTop, varLebesgueModular q (fSeq k) μ < ⊤ := by
    filter_upwards [hev_diff_lt] with k hdk
    have hfk_eq : fSeq k = fun x ↦ f x + (fSeq k x - f x) := by ext x; simp
    rw [hfk_eq]
    refine (varLebesgueModular_add_le_of_uniform hq zero_lt_one hC₁_pos hunif₁
      hf.aestronglyMeasurable).trans_lt ?_
    exact ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_mod_lt,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdk⟩
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set M := (varLebesgueModular q f μ).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  let ε : ℝ := δ / (2 * (M + δ + 1))
  have hε_pos : 0 < ε := div_pos hδ (by linarith)
  obtain ⟨C, hC_pos, hunif⟩ := rpow_add_le_one_add_mul hq.one_le_upper hε_pos
  have hC_tend : Tendsto
      (fun k ↦ C * (varLebesgueModular q (fun x ↦ fSeq k x - f x) μ).toReal) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hdiff_toReal
  have hev_all : ∀ᶠ k in atTop,
      C * (varLebesgueModular q (fun x ↦ fSeq k x - f x) μ).toReal < δ / 2 ∧
        varLebesgueModular q (fun x ↦ fSeq k x - f x) μ < ⊤ ∧
        varLebesgueModular q (fSeq k) μ < ⊤ :=
    (hC_tend.eventually (gt_mem_nhds (half_pos hδ))).and (hev_diff_lt.and hev_fk_lt)
  rw [eventually_atTop] at hev_all
  obtain ⟨K₀, hK₀⟩ := hev_all
  refine ⟨K₀, fun k hk ↦ ?_⟩
  obtain ⟨hCk, hdk_lt, hfk_lt⟩ := hK₀ k hk
  set Mk := (varLebesgueModular q (fSeq k) μ).toReal
  set Dk := (varLebesgueModular q (fun x ↦ fSeq k x - f x) μ).toReal
  have hub_enn : varLebesgueModular q (fSeq k) μ ≤
      ENNReal.ofReal (1 + ε) * varLebesgueModular q f μ +
        ENNReal.ofReal C * varLebesgueModular q (fun x ↦ fSeq k x - f x) μ := by
    have hfk_eq : varLebesgueModular q (fSeq k) μ =
        varLebesgueModular q (fun x ↦ f x + (fSeq k x - f x)) μ := by
      congr 1; ext x; simp
    rw [hfk_eq]
    exact varLebesgueModular_add_le_of_uniform hq hε_pos hC_pos hunif hf.aestronglyMeasurable
  have hub : Mk ≤ (1 + ε) * M + C * Dk := by
    have hfin_rhs : ENNReal.ofReal (1 + ε) * varLebesgueModular q f μ +
        ENNReal.ofReal C * varLebesgueModular q (fun x ↦ fSeq k x - f x) μ ≠ ⊤ :=
      ENNReal.add_ne_top.2
        ⟨(ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_mod_lt).ne,
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdk_lt).ne⟩
    have h := ENNReal.toReal_mono hfin_rhs hub_enn
    simpa [Mk, M, Dk, ENNReal.toReal_add, ENNReal.toReal_mul,
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_mod_lt).ne,
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdk_lt).ne,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 + ε),
      ENNReal.toReal_ofReal hC_pos.le] using h
  have hlb_enn : varLebesgueModular q f μ ≤
      ENNReal.ofReal (1 + ε) * varLebesgueModular q (fSeq k) μ +
        ENNReal.ofReal C * varLebesgueModular q (fun x ↦ fSeq k x - f x) μ := by
    have hf_eq : varLebesgueModular q f μ =
        varLebesgueModular q (fun x ↦ fSeq k x + (f x - fSeq k x)) μ := by
      congr 1; ext x; simp
    have hsub_symm : varLebesgueModular q (fun x ↦ f x - fSeq k x) μ =
        varLebesgueModular q (fun x ↦ fSeq k x - f x) μ :=
      varLebesgueModular_congr_norm_ae q (Eventually.of_forall fun x ↦ norm_sub_rev _ _)
    rw [hf_eq, ← hsub_symm]
    exact varLebesgueModular_add_le_of_uniform hq hε_pos hC_pos hunif (hfk k)
  have hlb : M ≤ (1 + ε) * Mk + C * Dk := by
    have hfin_rhs : ENNReal.ofReal (1 + ε) * varLebesgueModular q (fSeq k) μ +
        ENNReal.ofReal C * varLebesgueModular q (fun x ↦ fSeq k x - f x) μ ≠ ⊤ :=
      ENNReal.add_ne_top.2
        ⟨(ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfk_lt).ne,
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdk_lt).ne⟩
    have h := ENNReal.toReal_mono hfin_rhs hlb_enn
    simpa [Mk, M, Dk, ENNReal.toReal_add, ENNReal.toReal_mul,
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfk_lt).ne,
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdk_lt).ne,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 + ε),
      ENNReal.toReal_ofReal hC_pos.le] using h
  have hdenom_ne : 2 * (M + δ + 1) ≠ 0 := by positivity
  have hε_sum : ε * (M + δ + 1) = δ / 2 := by
    dsimp only [ε]
    rw [div_mul_eq_mul_div, show δ * (M + δ + 1) = (δ / 2) * (2 * (M + δ + 1)) by ring,
      mul_div_cancel_right₀ _ hdenom_ne]
  have hεM : ε * M < δ / 2 := by
    have : ε * M < ε * (M + δ + 1) := mul_lt_mul_of_pos_left (by linarith) hε_pos
    linarith
  have hlin : (1 + ε) * M = M + ε * M := by ring
  rw [hlin] at hub
  have hMk_lt : Mk < M + δ := by linarith
  have hεMk : ε * Mk < δ / 2 := by
    have : ε * Mk < ε * (M + δ + 1) := mul_lt_mul_of_pos_left (by linarith) hε_pos
    linarith
  have hlin_lb : (1 + ε) * Mk = Mk + ε * Mk := by ring
  rw [hlin_lb] at hlb
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end ModularNormComparison

section ConstantExponent

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

/-- **Constant-exponent modular formula**: for `0 < r`,
`varLebesgueModular (fun _ ↦ r) f μ = ∫⁻ x, ‖f x‖ₑ ^ r ∂μ`. -/
theorem varLebesgueModular_const {r : ℝ} (hr : 0 < r) (f : X → E) (μ : Measure X) :
    varLebesgueModular (fun _ ↦ r) f μ = ∫⁻ x, ‖f x‖ₑ ^ r ∂μ := by
  rw [varLebesgueModular_def]
  refine lintegral_congr fun x ↦ ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le, ofReal_norm]

/-- **Constant-exponent `L^r` norm power identity**: for `0 < r` and `AEStronglyMeasurable f μ`,
`varLebesgueModular (fun _ ↦ r) f μ = eLpNorm f (ENNReal.ofReal r) μ ^ r`. -/
theorem varLebesgueModular_const_eq_rpow_eLpNorm {r : ℝ} (hr : 0 < r) {f : X → E}
    {μ : Measure X} (hf : AEStronglyMeasurable f μ) :
    varLebesgueModular (fun _ ↦ r) f μ = eLpNorm f (ENNReal.ofReal r) μ ^ r := by
  rw [varLebesgueModular_const hr, eLpNorm_eq_eLpNorm'
    (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hr.le,
    lintegral_rpow_eNorm_eq_rpow_eLpNorm' hr]

/-- **Two-exponent domination**: under essential bounds `1 ≤ qMin ≤ q(x) ≤ qMax` and
`AEStronglyMeasurable f μ`, `varLebesgueModular q f μ` is bounded above by
`varLebesgueModular (fun _ ↦ qMin) f μ + varLebesgueModular (fun _ ↦ qMax) f μ`. -/
theorem varLebesgueModular_le_add_const {q : X → ℝ} {qMin qMax : ℝ} {f : X → E} {μ : Measure X}
    (hq : HasEssentialExponentBounds q qMin qMax μ) (hf : AEStronglyMeasurable f μ) :
    varLebesgueModular q f μ ≤
      varLebesgueModular (fun _ ↦ qMin) f μ + varLebesgueModular (fun _ ↦ qMax) f μ := by
  have hpt : ∀ᵐ x ∂μ,
      ENNReal.ofReal (‖f x‖ ^ q x) ≤
        ENNReal.ofReal (‖f x‖ ^ qMin) + ENNReal.ofReal (‖f x‖ ^ qMax) := by
    filter_upwards [hq.ae_mem_Icc] with x ⟨hx1, hx2⟩
    have hpow : ‖f x‖ ^ q x ≤ ‖f x‖ ^ qMin + ‖f x‖ ^ qMax := by
      rcases le_or_gt ‖f x‖ 1 with hle | hgt
      · have h1 : ‖f x‖ ^ q x ≤ ‖f x‖ ^ qMin :=
          Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hle hq.pos_lower.le hx1
        linarith [Real.rpow_nonneg (norm_nonneg (f x)) qMax]
      · have h2 : ‖f x‖ ^ q x ≤ ‖f x‖ ^ qMax :=
          Real.rpow_le_rpow_of_exponent_le hgt.le hx2
        linarith [Real.rpow_nonneg (norm_nonneg (f x)) qMin]
    rw [← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal hpow
  have hm_min : AEMeasurable (fun x ↦ ENNReal.ofReal (‖f x‖ ^ qMin)) μ :=
    aemeasurable_ofReal_norm_rpow aemeasurable_const hf
  rw [varLebesgueModular_def, varLebesgueModular_def, varLebesgueModular_def]
  exact (lintegral_mono_ae hpt).trans_eq (lintegral_add_left' hm_min _)

end ConstantExponent

end PaperLib.MeasureTheory
