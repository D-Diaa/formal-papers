module

public import TauCeti.MeasureTheory.Integral.MaximalFunction

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Log-Hölder Continuous Exponents and the Class $\mathcal{P}^{\log}$

This module develops local and global $\log$-Hölder continuity for real-valued variable exponents
and defines the canonical class $\mathcal{P}^{\log}$ on normed groups (`MeasureTheory.MemPLog`):
local $\log$-Hölder continuity (`IsLogHolderOnWith`, `IsLogHolderOn`), logarithmic decay at
infinity (`HasLogHolderDecayOnWith`, `HasLogHolderDecayOn`), global $\log$-Hölder continuity
(`IsGloballyLogHolderOnWith`, `IsGloballyLogHolderOn`), and $\mathcal{P}^{\log}$ membership
(`MemPLogOnWith`, `MemPLogOn`, `MemPLog`). It proves uniform continuity, continuity of `p`,
pointwise `p⁻ ≤ p x ≤ p⁺` bounds for open-positive measures, asymptotic convergence
`p → p_inf_inv⁻¹` along `cocompact E` with `p⁻ ≤ p_inf_inv⁻¹ ≤ p⁺`, ball-oscillation estimates,
Diening's inequality `t ^ (c / log(exp 1 + t)) ≤ exp c`, positive/negative witnesses, and
Diening's maximal function counterexample on `ℝ`.

## Main declarations

* `MeasureTheory.IsLogHolderOnWith`, `MeasureTheory.IsLogHolderOn`,
  `MeasureTheory.HasLogHolderDecayOnWith`, `MeasureTheory.HasLogHolderDecayOn`,
  `MeasureTheory.IsGloballyLogHolderOnWith`, `MeasureTheory.IsGloballyLogHolderOn`,
  `MeasureTheory.MemPLogOnWith`, `MeasureTheory.MemPLogOn`, `MeasureTheory.MemPLog`.
* `MeasureTheory.IsLogHolderOnWith.uniformContinuousOn`,
  `MeasureTheory.MemPLogOnWith.continuousOn`, `MeasureTheory.MemPLog.continuous`.
* `MeasureTheory.MemPLog.essInf_toReal_le`, `MeasureTheory.MemPLog.le_essSup_toReal`,
  `MeasureTheory.MemPLog.le_essSup_toReal_of_essSup_ne_top`,
  `MeasureTheory.MemPLogOnWith.tendsto_cocompact`,
  `MeasureTheory.MemPLogOnWith.essInf_toReal_le_inv_and_le_essSup_toReal`.
* `MeasureTheory.IsLogHolderOnWith.abs_sub_le_of_mem_ball`,
  `MeasureTheory.MemPLogOnWith.inv_sub_inv_le_of_mem_ball`,
  `MeasureTheory.rpow_div_log_le_exp`.
* `MeasureTheory.memPLog_two_add_inv_one_add_sq`,
  `MeasureTheory.not_isLogHolderOn_piecewise`,
  `MeasureTheory.diening_maximal_counterexample_real`.

## References

* L. Diening, P. Harjulehto, P. Hästö, M. Růžička, *Lebesgue and Sobolev Spaces with Variable
  Exponents*, Lecture Notes in Mathematics 2017, Springer, 2011, Section 4.1 & Section 4.3.
* J. Bourgain, H. Brezis, P. Mironescu (2001) and H.-M. Nguyen (2006), nonlocal characterizations
  of Sobolev spaces.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory

/-! ### Definitions, `_iff` Unfoldings, and Projections -/

section Defs

/-- Local $\log$-Hölder continuity of `α : E → ℝ` on `Ω` with constant `c ≥ 0`. -/
def IsLogHolderOnWith {E : Type*} [PseudoMetricSpace E]
    (α : E → ℝ) (Ω : Set E) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, |α x - α y| ≤ c / Real.log (Real.exp 1 + (dist x y)⁻¹)

/-- Local $\log$-Hölder continuity of `α : E → ℝ` on `Ω`. -/
def IsLogHolderOn {E : Type*} [PseudoMetricSpace E] (α : E → ℝ) (Ω : Set E) : Prop :=
  ∃ c, IsLogHolderOnWith α Ω c

/-- Logarithmic decay of `α : E → ℝ` on `Ω` toward `α_inf` with constant `c ≥ 0`. -/
def HasLogHolderDecayOnWith {E : Type*} [Norm E]
    (α : E → ℝ) (Ω : Set E) (α_inf c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ x ∈ Ω, |α x - α_inf| ≤ c / Real.log (Real.exp 1 + ‖x‖)

/-- Existence of a logarithmic decay limit `α_inf` for `α : E → ℝ` on `Ω`. -/
def HasLogHolderDecayOn {E : Type*} [Norm E] (α : E → ℝ) (Ω : Set E) : Prop :=
  ∃ α_inf c, HasLogHolderDecayOnWith α Ω α_inf c

/-- Global $\log$-Hölder continuity of `α : E → ℝ` on `Ω` with limit `α_inf` and constant `c`. -/
def IsGloballyLogHolderOnWith {E : Type*} [NormedAddCommGroup E]
    (α : E → ℝ) (Ω : Set E) (α_inf c : ℝ) : Prop :=
  IsLogHolderOnWith α Ω c ∧ HasLogHolderDecayOnWith α Ω α_inf c

/-- Global $\log$-Hölder continuity of `α : E → ℝ` on `Ω`. -/
def IsGloballyLogHolderOn {E : Type*} [NormedAddCommGroup E]
    (α : E → ℝ) (Ω : Set E) : Prop :=
  ∃ α_inf c, IsGloballyLogHolderOnWith α Ω α_inf c

/-- Quantitative membership of `p : E → ℝ` in `\mathcal{P}^{\log}(Ω)` with reciprocal limit
`p_inf_inv` and $\log$-Hölder constant `c`. -/
def MemPLogOnWith {E : Type*} [NormedAddCommGroup E]
    (p : E → ℝ) (Ω : Set E) (p_inf_inv c : ℝ) : Prop :=
  (∀ x ∈ Ω, 1 ≤ p x) ∧ IsGloballyLogHolderOnWith (fun x ↦ (p x)⁻¹) Ω p_inf_inv c

/-- Membership of a variable exponent `p : E → ℝ` in `\mathcal{P}^{\log}(Ω)`. -/
def MemPLogOn {E : Type*} [NormedAddCommGroup E] (p : E → ℝ) (Ω : Set E) : Prop :=
  ∃ p_inf_inv c, MemPLogOnWith p Ω p_inf_inv c

/-- Global membership of a variable exponent `p : E → ℝ` in `\mathcal{P}^{\log}(E)`. -/
def MemPLog {E : Type*} [NormedAddCommGroup E] (p : E → ℝ) : Prop :=
  MemPLogOn p Set.univ

@[simp, grind =] theorem isLogHolderOnWith_iff {E : Type*} [PseudoMetricSpace E]
    {α : E → ℝ} {Ω : Set E} {c : ℝ} :
    IsLogHolderOnWith α Ω c ↔
      0 ≤ c ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, |α x - α y| ≤ c / Real.log (Real.exp 1 + (dist x y)⁻¹) :=
  Iff.rfl

@[simp, grind =] theorem isLogHolderOn_iff {E : Type*} [PseudoMetricSpace E]
    {α : E → ℝ} {Ω : Set E} : IsLogHolderOn α Ω ↔ ∃ c, IsLogHolderOnWith α Ω c := Iff.rfl

@[simp, grind =] theorem hasLogHolderDecayOnWith_iff {E : Type*} [Norm E]
    {α : E → ℝ} {Ω : Set E} {α_inf c : ℝ} :
    HasLogHolderDecayOnWith α Ω α_inf c ↔
      0 ≤ c ∧ ∀ x ∈ Ω, |α x - α_inf| ≤ c / Real.log (Real.exp 1 + ‖x‖) := Iff.rfl

@[simp, grind =] theorem hasLogHolderDecayOn_iff {E : Type*} [Norm E]
    {α : E → ℝ} {Ω : Set E} :
    HasLogHolderDecayOn α Ω ↔ ∃ α_inf c, HasLogHolderDecayOnWith α Ω α_inf c := Iff.rfl

@[simp, grind =] theorem isGloballyLogHolderOnWith_iff {E : Type*} [NormedAddCommGroup E]
    {α : E → ℝ} {Ω : Set E} {α_inf c : ℝ} :
    IsGloballyLogHolderOnWith α Ω α_inf c ↔
      IsLogHolderOnWith α Ω c ∧ HasLogHolderDecayOnWith α Ω α_inf c := Iff.rfl

@[simp, grind =] theorem isGloballyLogHolderOn_iff {E : Type*} [NormedAddCommGroup E]
    {α : E → ℝ} {Ω : Set E} :
    IsGloballyLogHolderOn α Ω ↔ ∃ α_inf c, IsGloballyLogHolderOnWith α Ω α_inf c := Iff.rfl

@[simp, grind =] theorem memPLogOnWith_iff {E : Type*} [NormedAddCommGroup E]
    {p : E → ℝ} {Ω : Set E} {p_inf_inv c : ℝ} :
    MemPLogOnWith p Ω p_inf_inv c ↔
      (∀ x ∈ Ω, 1 ≤ p x) ∧ IsGloballyLogHolderOnWith (fun x ↦ (p x)⁻¹) Ω p_inf_inv c :=
  Iff.rfl

@[simp, grind =] theorem memPLogOn_iff {E : Type*} [NormedAddCommGroup E]
    {p : E → ℝ} {Ω : Set E} :
    MemPLogOn p Ω ↔ ∃ p_inf_inv c, MemPLogOnWith p Ω p_inf_inv c := Iff.rfl

@[simp, grind =] theorem memPLog_iff {E : Type*} [NormedAddCommGroup E] {p : E → ℝ} :
    MemPLog p ↔ MemPLogOn p Set.univ := Iff.rfl

private lemma one_le_log_exp_one_add {t : ℝ} (ht : 0 ≤ t) : 1 ≤ Real.log (Real.exp 1 + t) :=
  (Real.log_exp 1).symm.trans_le <|
    Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right ht)

section Projections

section PseudoMetric
variable {E : Type*} [PseudoMetricSpace E] {α : E → ℝ} {Ω Ω' : Set E} {c c' : ℝ}
/-- Nonnegativity of the $\log$-Hölder constant in `IsLogHolderOnWith`. -/
theorem IsLogHolderOnWith.nonneg (h : IsLogHolderOnWith α Ω c) : 0 ≤ c := h.1

/-- Pointwise $\log$-Hölder modulus bound from `IsLogHolderOnWith`. -/
theorem IsLogHolderOnWith.abs_sub_le (h : IsLogHolderOnWith α Ω c) {x y : E}
    (hx : x ∈ Ω) (hy : y ∈ Ω) : |α x - α y| ≤ c / Real.log (Real.exp 1 + (dist x y)⁻¹) :=
  h.2 x hx y hy

/-- Restricting `IsLogHolderOnWith` to a subset preserves the constant. -/
theorem IsLogHolderOnWith.mono (h : IsLogHolderOnWith α Ω c) (hΩ : Ω' ⊆ Ω) :
    IsLogHolderOnWith α Ω' c := ⟨h.1, fun _ hx _ hy ↦ h.2 _ (hΩ hx) _ (hΩ hy)⟩

/-- Increasing the constant preserves `IsLogHolderOnWith`. -/
theorem IsLogHolderOnWith.mono_const (h : IsLogHolderOnWith α Ω c) (hc : c ≤ c') :
    IsLogHolderOnWith α Ω c' :=
  ⟨h.1.trans hc, fun x hx y hy ↦ (h.2 x hx y hy).trans <| by
    gcongr; exact zero_le_one.trans (one_le_log_exp_one_add (inv_nonneg.2 dist_nonneg))⟩

/-- Unquantified $\log$-Hölder continuity deduced from `IsLogHolderOnWith`. -/
theorem IsLogHolderOnWith.isLogHolderOn (h : IsLogHolderOnWith α Ω c) :
    IsLogHolderOn α Ω := ⟨c, h⟩

/-- Restricting `IsLogHolderOn` to a subset. -/
theorem IsLogHolderOn.mono (h : IsLogHolderOn α Ω) (hΩ : Ω' ⊆ Ω) :
    IsLogHolderOn α Ω' := let ⟨c, hc⟩ := h; ⟨c, hc.mono hΩ⟩

/-- Constant functions satisfy `IsLogHolderOnWith`. -/
theorem isLogHolderOnWith_const (a : ℝ) (Ω : Set E) {c : ℝ} (hc : 0 ≤ c) :
    IsLogHolderOnWith (fun _ ↦ a) Ω c :=
  ⟨hc, fun _ _ _ _ ↦ by
    rw [sub_self, abs_zero]
    exact div_nonneg hc (zero_le_one.trans (one_le_log_exp_one_add (inv_nonneg.2 dist_nonneg)))⟩

/-- Constant functions are $\log$-Hölder continuous on every set. -/
theorem isLogHolderOn_const (a : ℝ) (Ω : Set E) : IsLogHolderOn (fun _ ↦ a) Ω :=
  ⟨0, isLogHolderOnWith_const a Ω le_rfl⟩
end PseudoMetric

section Norm
variable {E : Type*} [Norm E] {α : E → ℝ} {Ω Ω' : Set E} {α_inf c c' : ℝ}
/-- Nonnegativity of the decay constant in `HasLogHolderDecayOnWith`. -/
theorem HasLogHolderDecayOnWith.nonneg (h : HasLogHolderDecayOnWith α Ω α_inf c) : 0 ≤ c := h.1

/-- Pointwise decay bound from `HasLogHolderDecayOnWith`. -/
theorem HasLogHolderDecayOnWith.abs_sub_le (h : HasLogHolderDecayOnWith α Ω α_inf c)
    {x : E} (hx : x ∈ Ω) : |α x - α_inf| ≤ c / Real.log (Real.exp 1 + ‖x‖) := h.2 x hx

/-- Restricting `HasLogHolderDecayOnWith` to a subset. -/
theorem HasLogHolderDecayOnWith.mono (h : HasLogHolderDecayOnWith α Ω α_inf c) (hΩ : Ω' ⊆ Ω) :
    HasLogHolderDecayOnWith α Ω' α_inf c := ⟨h.1, fun _ hx ↦ h.2 _ (hΩ hx)⟩

/-- Increasing the constant preserves `HasLogHolderDecayOnWith`. -/
theorem HasLogHolderDecayOnWith.mono_const {E : Type*} [SeminormedAddGroup E] {α : E → ℝ}
    {Ω : Set E} {α_inf c c' : ℝ} (h : HasLogHolderDecayOnWith α Ω α_inf c) (hc : c ≤ c') :
    HasLogHolderDecayOnWith α Ω α_inf c' :=
  ⟨h.1.trans hc, fun x hx ↦ (h.2 x hx).trans <| by
    gcongr; exact zero_le_one.trans (one_le_log_exp_one_add (norm_nonneg x))⟩

/-- Unquantified decay condition deduced from `HasLogHolderDecayOnWith`. -/
theorem HasLogHolderDecayOnWith.hasLogHolderDecayOn (h : HasLogHolderDecayOnWith α Ω α_inf c) :
    HasLogHolderDecayOn α Ω := ⟨α_inf, c, h⟩

/-- Restricting `HasLogHolderDecayOn` to a subset. -/
theorem HasLogHolderDecayOn.mono (h : HasLogHolderDecayOn α Ω) (hΩ : Ω' ⊆ Ω) :
    HasLogHolderDecayOn α Ω' := let ⟨α_inf, c, hc⟩ := h; ⟨α_inf, c, hc.mono hΩ⟩

/-- Constant functions satisfy `HasLogHolderDecayOnWith`. -/
theorem hasLogHolderDecayOnWith_const {E : Type*} [SeminormedAddGroup E] (a : ℝ) (Ω : Set E)
    {c : ℝ} (hc : 0 ≤ c) : HasLogHolderDecayOnWith (fun _ ↦ a) Ω a c :=
  ⟨hc, fun _ _ ↦ by
    rw [sub_self, abs_zero]
    exact div_nonneg hc (zero_le_one.trans (one_le_log_exp_one_add (norm_nonneg _)))⟩

/-- Constant functions satisfy `HasLogHolderDecayOn`. -/
theorem hasLogHolderDecayOn_const (a : ℝ) (Ω : Set E) : HasLogHolderDecayOn (fun _ ↦ a) Ω :=
  ⟨a, 0, le_rfl, fun _ _ ↦ by rw [sub_self, abs_zero, zero_div]⟩
end Norm

section GlobalAndPLog
variable {E : Type*} [NormedAddCommGroup E] {α p : E → ℝ} {Ω Ω' : Set E} {α_inf p_inf_inv c c' : ℝ}
/-- Local $\log$-Hölder projection from `IsGloballyLogHolderOnWith`. -/
theorem IsGloballyLogHolderOnWith.isLogHolderOnWith
    (h : IsGloballyLogHolderOnWith α Ω α_inf c) : IsLogHolderOnWith α Ω c := h.1

/-- Decay projection from `IsGloballyLogHolderOnWith`. -/
theorem IsGloballyLogHolderOnWith.hasLogHolderDecayOnWith
    (h : IsGloballyLogHolderOnWith α Ω α_inf c) : HasLogHolderDecayOnWith α Ω α_inf c := h.2

/-- Nonnegativity of the constant in `IsGloballyLogHolderOnWith`. -/
theorem IsGloballyLogHolderOnWith.nonneg (h : IsGloballyLogHolderOnWith α Ω α_inf c) : 0 ≤ c :=
  h.1.nonneg

/-- Restricting `IsGloballyLogHolderOnWith` to a subset. -/
theorem IsGloballyLogHolderOnWith.mono (h : IsGloballyLogHolderOnWith α Ω α_inf c)
    (hΩ : Ω' ⊆ Ω) : IsGloballyLogHolderOnWith α Ω' α_inf c := ⟨h.1.mono hΩ, h.2.mono hΩ⟩

/-- Increasing the constant preserves `IsGloballyLogHolderOnWith`. -/
theorem IsGloballyLogHolderOnWith.mono_const (h : IsGloballyLogHolderOnWith α Ω α_inf c)
    (hc : c ≤ c') : IsGloballyLogHolderOnWith α Ω α_inf c' :=
  ⟨h.1.mono_const hc, h.2.mono_const hc⟩

/-- Unquantified global $\log$-Hölder continuity from `IsGloballyLogHolderOnWith`. -/
theorem IsGloballyLogHolderOnWith.isGloballyLogHolderOn
    (h : IsGloballyLogHolderOnWith α Ω α_inf c) : IsGloballyLogHolderOn α Ω := ⟨α_inf, c, h⟩

/-- Local $\log$-Hölder projection from `IsGloballyLogHolderOn`. -/
theorem IsGloballyLogHolderOn.isLogHolderOn (h : IsGloballyLogHolderOn α Ω) :
    IsLogHolderOn α Ω := let ⟨_, _, hc⟩ := h; hc.isLogHolderOnWith.isLogHolderOn

/-- Decay projection from `IsGloballyLogHolderOn`. -/
theorem IsGloballyLogHolderOn.hasLogHolderDecayOn (h : IsGloballyLogHolderOn α Ω) :
    HasLogHolderDecayOn α Ω := let ⟨_, _, hc⟩ := h; hc.hasLogHolderDecayOnWith.hasLogHolderDecayOn

/-- Restricting `IsGloballyLogHolderOn` to a subset. -/
theorem IsGloballyLogHolderOn.mono (h : IsGloballyLogHolderOn α Ω) (hΩ : Ω' ⊆ Ω) :
    IsGloballyLogHolderOn α Ω' := let ⟨α_inf, c, hc⟩ := h; ⟨α_inf, c, hc.mono hΩ⟩

/-- Constant functions satisfy `IsGloballyLogHolderOnWith`. -/
theorem isGloballyLogHolderOnWith_const (a : ℝ) (Ω : Set E) {c : ℝ} (hc : 0 ≤ c) :
    IsGloballyLogHolderOnWith (fun _ ↦ a) Ω a c :=
  ⟨isLogHolderOnWith_const a Ω hc, hasLogHolderDecayOnWith_const a Ω hc⟩

/-- Constant functions are globally $\log$-Hölder continuous on every set. -/
theorem isGloballyLogHolderOn_const (a : ℝ) (Ω : Set E) :
    IsGloballyLogHolderOn (fun _ ↦ a) Ω := ⟨a, 0, isGloballyLogHolderOnWith_const a Ω le_rfl⟩

/-- Lower bound `1 ≤ p x` on `Ω` from `MemPLogOnWith`. -/
theorem MemPLogOnWith.one_le (h : MemPLogOnWith p Ω p_inf_inv c) {x : E} (hx : x ∈ Ω) :
    1 ≤ p x := h.1 x hx

/-- Global $\log$-Hölder projection for `x ↦ (p x)⁻¹` from `MemPLogOnWith`. -/
theorem MemPLogOnWith.isGloballyLogHolderOnWith (h : MemPLogOnWith p Ω p_inf_inv c) :
    IsGloballyLogHolderOnWith (fun x ↦ (p x)⁻¹) Ω p_inf_inv c := h.2

/-- Local $\log$-Hölder projection for `x ↦ (p x)⁻¹` from `MemPLogOnWith`. -/
theorem MemPLogOnWith.isLogHolderOnWith (h : MemPLogOnWith p Ω p_inf_inv c) :
    IsLogHolderOnWith (fun x ↦ (p x)⁻¹) Ω c := h.2.1

/-- Decay projection for `x ↦ (p x)⁻¹` from `MemPLogOnWith`. -/
theorem MemPLogOnWith.hasLogHolderDecayOnWith (h : MemPLogOnWith p Ω p_inf_inv c) :
    HasLogHolderDecayOnWith (fun x ↦ (p x)⁻¹) Ω p_inf_inv c := h.2.2

/-- Nonnegativity of the constant in `MemPLogOnWith`. -/
theorem MemPLogOnWith.nonneg (h : MemPLogOnWith p Ω p_inf_inv c) : 0 ≤ c := h.2.nonneg

/-- Restricting `MemPLogOnWith` to a subset. -/
theorem MemPLogOnWith.mono (h : MemPLogOnWith p Ω p_inf_inv c) (hΩ : Ω' ⊆ Ω) :
    MemPLogOnWith p Ω' p_inf_inv c := ⟨fun x hx ↦ h.1 x (hΩ hx), h.2.mono hΩ⟩

/-- Increasing the constant preserves `MemPLogOnWith`. -/
theorem MemPLogOnWith.mono_const (h : MemPLogOnWith p Ω p_inf_inv c) (hc : c ≤ c') :
    MemPLogOnWith p Ω p_inf_inv c' := ⟨h.1, h.2.mono_const hc⟩

/-- Unquantified membership `MemPLogOn p Ω` from `MemPLogOnWith`. -/
theorem MemPLogOnWith.memPLogOn (h : MemPLogOnWith p Ω p_inf_inv c) : MemPLogOn p Ω :=
  ⟨p_inf_inv, c, h⟩

/-- Global membership `MemPLog p` from `MemPLogOnWith` on `Set.univ`. -/
theorem MemPLogOnWith.memPLog (h : MemPLogOnWith p univ p_inf_inv c) : MemPLog p := h.memPLogOn

/-- Lower bound `1 ≤ p x` on `Ω` from `MemPLogOn`. -/
theorem MemPLogOn.one_le (h : MemPLogOn p Ω) {x : E} (hx : x ∈ Ω) : 1 ≤ p x :=
  let ⟨_, _, hc⟩ := h; hc.one_le hx

/-- Global $\log$-Hölder projection from `MemPLogOn`. -/
theorem MemPLogOn.isGloballyLogHolderOn (h : MemPLogOn p Ω) :
    IsGloballyLogHolderOn (fun x ↦ (p x)⁻¹) Ω :=
  let ⟨_, _, hc⟩ := h; hc.isGloballyLogHolderOnWith.isGloballyLogHolderOn

/-- Local $\log$-Hölder projection from `MemPLogOn`. -/
theorem MemPLogOn.isLogHolderOn (h : MemPLogOn p Ω) : IsLogHolderOn (fun x ↦ (p x)⁻¹) Ω :=
  h.isGloballyLogHolderOn.isLogHolderOn

/-- Decay projection from `MemPLogOn`. -/
theorem MemPLogOn.hasLogHolderDecayOn (h : MemPLogOn p Ω) :
    HasLogHolderDecayOn (fun x ↦ (p x)⁻¹) Ω := h.isGloballyLogHolderOn.hasLogHolderDecayOn

/-- Restricting `MemPLogOn` to a subset. -/
theorem MemPLogOn.mono (h : MemPLogOn p Ω) (hΩ : Ω' ⊆ Ω) : MemPLogOn p Ω' :=
  let ⟨p_inf_inv, c, hc⟩ := h; ⟨p_inf_inv, c, hc.mono hΩ⟩

/-- Pointwise lower bound `1 ≤ p x` from `MemPLog`. -/
theorem MemPLog.one_le (h : MemPLog p) (x : E) : 1 ≤ p x := MemPLogOn.one_le h (mem_univ x)

/-- Restricting `MemPLog` to any subset `Ω`. -/
theorem MemPLog.memPLogOn (h : MemPLog p) (Ω : Set E) : MemPLogOn p Ω :=
  MemPLogOn.mono h (subset_univ Ω)

/-- Global $\log$-Hölder projection from `MemPLog`. -/
theorem MemPLog.isGloballyLogHolderOn (h : MemPLog p) :
    IsGloballyLogHolderOn (fun x ↦ (p x)⁻¹) univ := MemPLogOn.isGloballyLogHolderOn h

/-- Constant exponents `a ≥ 1` belong to `MemPLogOnWith`. -/
theorem memPLogOnWith_const {a : ℝ} (ha : 1 ≤ a) (Ω : Set E) {c : ℝ} (hc : 0 ≤ c) :
    MemPLogOnWith (fun _ ↦ a) Ω a⁻¹ c := ⟨fun _ _ ↦ ha, isGloballyLogHolderOnWith_const a⁻¹ Ω hc⟩

/-- Constant exponents `a ≥ 1` belong to `\mathcal{P}^{\log}`. -/
theorem memPLog_const {a : ℝ} (ha : 1 ≤ a) : MemPLog (fun _ : E ↦ a) :=
  ⟨a⁻¹, 0, memPLogOnWith_const ha univ le_rfl⟩
end GlobalAndPLog

end Projections

end Defs

/-! ### Continuity, Pointwise Bounds, Asymptotics, and Local Estimates -/

section AnalyticProperties

/-- Local $\log$-Hölder continuity implies uniform continuity on `Ω` in any metric space. -/
theorem IsLogHolderOnWith.uniformContinuousOn {E : Type*} [MetricSpace E]
    {α : E → ℝ} {Ω : Set E} {c : ℝ} (h : IsLogHolderOnWith α Ω c) : UniformContinuousOn α Ω := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  refine ⟨(Real.exp (c / ε) + 1)⁻¹, inv_pos.2 (by positivity), fun x hx y hy hxy ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hne
  · simpa only [dist_self] using hε
  have hd_pos : 0 < dist x y := dist_pos.2 hne
  have hinv : Real.exp (c / ε) + 1 < (dist x y)⁻¹ := (lt_inv_comm₀ (by positivity) hd_pos).2 hxy
  have hlog_gt : c / ε < Real.log (Real.exp 1 + (dist x y)⁻¹) := by
    rw [← Real.log_exp (c / ε)]
    exact Real.log_lt_log (Real.exp_pos _) (by linarith [Real.exp_pos (1 : ℝ)])
  have hlog_pos : 0 < Real.log (Real.exp 1 + (dist x y)⁻¹) :=
    zero_lt_one.trans_le (one_le_log_exp_one_add (inv_nonneg.2 dist_nonneg))
  rw [Real.dist_eq]
  refine (h.abs_sub_le hx hy).trans_lt ?_
  rw [div_lt_iff₀ hlog_pos]
  exact ((div_lt_iff₀ hε).1 hlog_gt).trans_eq (mul_comm _ _)

/-- Unquantified local $\log$-Hölder continuity implies uniform continuity on `Ω`. -/
theorem IsLogHolderOn.uniformContinuousOn {E : Type*} [MetricSpace E]
    {α : E → ℝ} {Ω : Set E} (h : IsLogHolderOn α Ω) : UniformContinuousOn α Ω :=
  let ⟨_, hc⟩ := h; hc.uniformContinuousOn

/-- Local $\log$-Hölder continuity implies continuity on `Ω`. -/
theorem IsLogHolderOnWith.continuousOn {E : Type*} [MetricSpace E]
    {α : E → ℝ} {Ω : Set E} {c : ℝ} (h : IsLogHolderOnWith α Ω c) : ContinuousOn α Ω :=
  h.uniformContinuousOn.continuousOn

/-- Exponents satisfying `MemPLogOnWith` are continuous on `Ω`. -/
theorem MemPLogOnWith.continuousOn {E : Type*} [NormedAddCommGroup E]
    {p : E → ℝ} {Ω : Set E} {p_inf_inv c : ℝ} (h : MemPLogOnWith p Ω p_inf_inv c) :
    ContinuousOn p Ω :=
  ((h.isLogHolderOnWith.continuousOn).inv₀ fun x hx ↦
    inv_ne_zero (by linarith [h.one_le hx])).congr fun x _ ↦ (inv_inv (p x)).symm

/-- Exponents satisfying `MemPLogOn` are continuous on `Ω`. -/
theorem MemPLogOn.continuousOn {E : Type*} [NormedAddCommGroup E]
    {p : E → ℝ} {Ω : Set E} (h : MemPLogOn p Ω) : ContinuousOn p Ω :=
  let ⟨_, _, hc⟩ := h; hc.continuousOn

/-- Exponents in `\mathcal{P}^{\log}(E)` are continuous everywhere on `E`. -/
theorem MemPLog.continuous {E : Type*} [NormedAddCommGroup E] {p : E → ℝ} (h : MemPLog p) :
    Continuous p := continuousOn_univ.1 (MemPLogOn.continuousOn h)

private lemma essInf_ofReal_le_of_continuous {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {μ : Measure E} [μ.IsOpenPosMeasure] {p : E → ℝ} (hp : Continuous p) (x : E) :
    essInf (fun y ↦ ENNReal.ofReal (p y)) μ ≤ ENNReal.ofReal (p x) := by
  by_contra! hlt
  obtain ⟨a, hxa, ha_inf⟩ := exists_between hlt
  have hae : ∀ᵐ y ∂μ, a < ENNReal.ofReal (p y) := Filter.eventually_lt_of_lt_liminf ha_inf
  rw [ae_iff] at hae
  exact (isOpen_Iio.preimage (ENNReal.continuous_ofReal.comp hp)).measure_ne_zero μ ⟨x, hxa⟩
    (measure_mono_null (fun _ hy ↦ not_lt.2 hy.le) hae)

private lemma continuous_le_essSup_toReal {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {μ : Measure E} [μ.IsOpenPosMeasure] {p : E → ℝ} (hp : Continuous p)
    (hess : essSup (fun y ↦ ENNReal.ofReal (p y)) μ ≠ ⊤) (x : E) :
    p x ≤ (essSup (fun y ↦ ENNReal.ofReal (p y)) μ).toReal := by
  refine (ENNReal.ofReal_le_iff_le_toReal hess).1 ?_
  by_contra! hlt
  obtain ⟨a, ha_sup, hax⟩ := exists_between hlt
  have hae : ∀ᵐ y ∂μ, ENNReal.ofReal (p y) < a := Filter.eventually_lt_of_limsup_lt ha_sup
  rw [ae_iff] at hae
  exact (isOpen_Ioi.preimage (ENNReal.continuous_ofReal.comp hp)).measure_ne_zero μ ⟨x, hax⟩
    (measure_mono_null (fun _ hy ↦ not_lt.2 hy.le) hae)

private lemma essSup_ofReal_ne_top_of_bddAbove {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {p : E → ℝ} (hbdd : BddAbove (Set.range p)) :
    essSup (fun y ↦ ENNReal.ofReal (p y)) μ ≠ ⊤ := by
  obtain ⟨M, hM⟩ := hbdd
  exact (lt_of_le_of_lt (essSup_le_of_ae_le _
    (.of_forall fun y ↦ ENNReal.ofReal_le_ofReal (hM ⟨y, rfl⟩))) ENNReal.ofReal_lt_top).ne

/-- For `p ∈ \mathcal{P}^{\log}(E)` and an open-positive measure `μ`, `1 ≤ p⁻` and `p⁻ ≤ p x`
at every point `x : E`. -/
theorem MemPLog.essInf_toReal_le {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} [μ.IsOpenPosMeasure] {p : E → ℝ} (hp : MemPLog p) (x : E) :
    1 ≤ (essInf (fun y ↦ ENNReal.ofReal (p y)) μ).toReal ∧
      (essInf (fun y ↦ ENNReal.ofReal (p y)) μ).toReal ≤ p x := by
  have h1 : 1 ≤ essInf (fun y ↦ ENNReal.ofReal (p y)) μ :=
    le_essInf_of_ae_le (1 : ℝ≥0∞) (.of_forall fun y ↦ ENNReal.one_le_ofReal.2 (hp.one_le y))
  have hle : essInf (fun y ↦ ENNReal.ofReal (p y)) μ ≤ ENNReal.ofReal (p x) :=
    essInf_ofReal_le_of_continuous hp.continuous x
  refine ⟨by simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne h1, ?_⟩
  simpa only [ENNReal.toReal_ofReal (zero_le_one.trans (hp.one_le x))] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- For `p ∈ \mathcal{P}^{\log}(E)` with finite essential supremum `p⁺` under an open-positive
measure `μ`, `p x ≤ p⁺` holds at every point `x : E`. -/
theorem MemPLog.le_essSup_toReal_of_essSup_ne_top {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} [μ.IsOpenPosMeasure] {p : E → ℝ} (hp : MemPLog p)
    (hess : essSup (fun y ↦ ENNReal.ofReal (p y)) μ ≠ ⊤) (x : E) :
    p x ≤ (essSup (fun y ↦ ENNReal.ofReal (p y)) μ).toReal :=
  continuous_le_essSup_toReal hp.continuous hess x

/-- For `p ∈ \mathcal{P}^{\log}(E)` and an open-positive measure `μ`, finite essential supremum
implies global boundedness above of `p`. -/
theorem MemPLog.bddAbove_of_essSup_ne_top {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} [μ.IsOpenPosMeasure] {p : E → ℝ} (hp : MemPLog p)
    (hess : essSup (fun y ↦ ENNReal.ofReal (p y)) μ ≠ ⊤) : BddAbove (Set.range p) :=
  ⟨(essSup (fun y ↦ ENNReal.ofReal (p y)) μ).toReal, by
    rintro _ ⟨x, rfl⟩; exact hp.le_essSup_toReal_of_essSup_ne_top hess x⟩

/-- For bounded `p ∈ \mathcal{P}^{\log}(E)` and an open-positive measure `μ`, `p x ≤ p⁺` holds at
every point `x : E`. -/
theorem MemPLog.le_essSup_toReal {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} [μ.IsOpenPosMeasure] {p : E → ℝ} (hp : MemPLog p)
    (hbdd : BddAbove (Set.range p)) (x : E) :
    p x ≤ (essSup (fun y ↦ ENNReal.ofReal (p y)) μ).toReal :=
  hp.le_essSup_toReal_of_essSup_ne_top (essSup_ofReal_ne_top_of_bddAbove hbdd) x

/-- Pointwise sandwich `p⁻ ≤ p x ≤ p⁺` at every point `x : E` when `p ∈ \mathcal{P}^{\log}(E)` is
bounded above and `μ` is open-positive. -/
theorem MemPLog.essInf_toReal_le_and_le_essSup_toReal {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} [μ.IsOpenPosMeasure] {p : E → ℝ} (hp : MemPLog p)
    (hbdd : BddAbove (Set.range p)) (x : E) :
    (essInf (fun y ↦ ENNReal.ofReal (p y)) μ).toReal ≤ p x ∧
      p x ≤ (essSup (fun y ↦ ENNReal.ofReal (p y)) μ).toReal :=
  ⟨(hp.essInf_toReal_le x).2, hp.le_essSup_toReal hbdd x⟩

/-- Logarithmic decay on `univ` yields convergence to `α_inf` along `Filter.comap norm atTop`. -/
theorem HasLogHolderDecayOnWith.tendsto_comap_norm {E : Type*} [Norm E]
    {α : E → ℝ} {α_inf c : ℝ} (h : HasLogHolderDecayOnWith α univ α_inf c) :
    Tendsto α (Filter.comap norm atTop) (𝓝 α_inf) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  refine Filter.eventually_comap.2 (eventually_atTop.2 ⟨Real.exp (c / ε), fun t ht x hx ↦ ?_⟩)
  rw [← hx] at ht
  have hlog_gt : c / ε < Real.log (Real.exp 1 + ‖x‖) := by
    rw [← Real.log_exp (c / ε)]
    exact Real.log_lt_log (Real.exp_pos _) (by linarith [Real.exp_pos (1 : ℝ)])
  have hlog_pos : 0 < Real.log (Real.exp 1 + ‖x‖) :=
    zero_lt_one.trans_le (one_le_log_exp_one_add (le_trans (Real.exp_pos (c / ε)).le ht))
  rw [Real.dist_eq]
  refine (h.abs_sub_le (mem_univ x)).trans_lt ?_
  rw [div_lt_iff₀ hlog_pos]
  exact ((div_lt_iff₀ hε).1 hlog_gt).trans_eq (mul_comm _ _)

/-- In a proper normed group, logarithmic decay on `univ` implies
`Tendsto α (cocompact E) (𝓝 α_inf)`. -/
theorem HasLogHolderDecayOnWith.tendsto_cocompact {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {α : E → ℝ} {α_inf c : ℝ} (h : HasLogHolderDecayOnWith α univ α_inf c) :
    Tendsto α (cocompact E) (𝓝 α_inf) :=
  h.tendsto_comap_norm.comp (tendsto_comap_iff.2 tendsto_norm_cocompact_atTop)

/-- In a proper normed group, `MemPLogOnWith` with `p_inf_inv ≠ 0` implies convergence of `p` to
`p_inf_inv⁻¹` along `cocompact E`. -/
theorem MemPLogOnWith.tendsto_cocompact {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {p : E → ℝ} {p_inf_inv c : ℝ} (h : MemPLogOnWith p univ p_inf_inv c)
    (hp_inf : p_inf_inv ≠ 0) : Tendsto p (cocompact E) (𝓝 p_inf_inv⁻¹) :=
  (h.hasLogHolderDecayOnWith.tendsto_cocompact.inv₀ hp_inf).congr fun x ↦ inv_inv (p x)

/-- For bounded `p` satisfying `MemPLogOnWith p univ p_inf_inv c` on a proper noncompact normed
group with an open-positive measure `μ`, `p⁻ ≤ p_inf_inv⁻¹ ≤ p⁺` and `p → p_inf_inv⁻¹` along
`cocompact E`. -/
theorem MemPLogOnWith.essInf_toReal_le_inv_and_le_essSup_toReal {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [NoncompactSpace E]
    [MeasurableSpace E] {μ : Measure E} [μ.IsOpenPosMeasure]
    {p : E → ℝ} {p_inf_inv c : ℝ} (h : MemPLogOnWith p univ p_inf_inv c)
    (hbdd : BddAbove (Set.range p)) :
    (essInf (fun y ↦ ENNReal.ofReal (p y)) μ).toReal ≤ p_inf_inv⁻¹ ∧
      p_inf_inv⁻¹ ≤ (essSup (fun y ↦ ENNReal.ofReal (p y)) μ).toReal ∧
      0 < p_inf_inv ∧ Tendsto p (cocompact E) (𝓝 p_inf_inv⁻¹) := by
  let p_minus := (essInf (fun y ↦ ENNReal.ofReal (p y)) μ).toReal
  let p_plus := (essSup (fun y ↦ ENNReal.ofReal (p y)) μ).toReal
  have hp : MemPLog p := h.memPLog
  have hp_minus_pos : 0 < p_minus := zero_lt_one.trans_le (hp.essInf_toReal_le 0).1
  have hp_plus_pos : 0 < p_plus :=
    hp_minus_pos.trans_le ((hp.essInf_toReal_le 0).2.trans (hp.le_essSup_toReal hbdd 0))
  have htend : Tendsto (fun x ↦ (p x)⁻¹) (cocompact E) (𝓝 p_inf_inv) :=
    h.hasLogHolderDecayOnWith.tendsto_cocompact
  have hneBot : (cocompact E).NeBot := Filter.cocompact_neBot_iff.mpr ‹NoncompactSpace E›
  have hlo : p_plus⁻¹ ≤ p_inf_inv := le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun x ↦
    inv_anti₀ (hp_minus_pos.trans_le (hp.essInf_toReal_le x).2) (hp.le_essSup_toReal hbdd x)
  have hhi : p_inf_inv ≤ p_minus⁻¹ := le_of_tendsto_of_tendsto' htend tendsto_const_nhds fun x ↦
    inv_anti₀ hp_minus_pos (hp.essInf_toReal_le x).2
  have hpinf_pos : 0 < p_inf_inv := (inv_pos.2 hp_plus_pos).trans_le hlo
  exact ⟨by simpa only [inv_inv] using inv_anti₀ hpinf_pos hhi,
    by simpa only [inv_inv] using inv_anti₀ (inv_pos.2 hp_plus_pos) hlo,
    hpinf_pos, h.tendsto_cocompact hpinf_pos.ne'⟩

/-- Local ball oscillation bound for `IsLogHolderOnWith`: any two points in `Ω ∩ ball x r`
with `0 < r` satisfy `|α y - α z| ≤ c / Real.log (Real.exp 1 + (2 * r)⁻¹)`. -/
theorem IsLogHolderOnWith.abs_sub_le_of_mem_ball {E : Type*} [MetricSpace E]
    {α : E → ℝ} {Ω : Set E} {c r : ℝ} (h : IsLogHolderOnWith α Ω c) (hr : 0 < r)
    {x y z : E} (hyΩ : y ∈ Ω) (hzΩ : z ∈ Ω)
    (hy : y ∈ Metric.ball x r) (hz : z ∈ Metric.ball x r) :
    |α y - α z| ≤ c / Real.log (Real.exp 1 + (2 * r)⁻¹) := by
  have h2r : 0 < 2 * r := by positivity
  have hlog_pos : 0 < Real.log (Real.exp 1 + (2 * r)⁻¹) :=
    zero_lt_one.trans_le (one_le_log_exp_one_add (inv_nonneg.2 h2r.le))
  rcases eq_or_ne y z with rfl | hne
  · rw [sub_self, abs_zero]; exact div_nonneg h.nonneg hlog_pos.le
  · have hd_lt : dist y z < 2 * r := by
      have h1 : dist y x < r := Metric.mem_ball.1 hy
      have h2 : dist z x < r := Metric.mem_ball.1 hz
      rw [dist_comm] at h2; linarith [dist_triangle y x z]
    have hinv_le : (2 * r)⁻¹ ≤ (dist y z)⁻¹ := (inv_le_inv₀ h2r (dist_pos.2 hne)).2 hd_lt.le
    refine (h.abs_sub_le hyΩ hzΩ).trans ?_; gcongr; exact h.nonneg

/-- Ball-center oscillation bound for `MemPLogOnWith`: for `0 < r`, `x ∈ Ω`, and `y ∈ Ω ∩ ball x r`,
`|(p y)⁻¹ - (p x)⁻¹| ≤ c / Real.log (Real.exp 1 + (2 * r)⁻¹)`. -/
theorem MemPLogOnWith.inv_sub_inv_le_of_mem_ball {E : Type*} [NormedAddCommGroup E]
    {p : E → ℝ} {Ω : Set E} {p_inf_inv c r : ℝ} (h : MemPLogOnWith p Ω p_inf_inv c)
    (hr : 0 < r) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) (hyb : y ∈ Metric.ball x r) :
    |(p y)⁻¹ - (p x)⁻¹| ≤ c / Real.log (Real.exp 1 + (2 * r)⁻¹) :=
  h.isLogHolderOnWith.abs_sub_le_of_mem_ball hr hy hx hyb (Metric.mem_ball_self hr)

/-- Global-domain ball-center oscillation bound for `MemPLogOnWith p univ p_inf_inv c`. -/
theorem MemPLogOnWith.inv_sub_inv_le_of_mem_ball_univ {E : Type*} [NormedAddCommGroup E]
    {p : E → ℝ} {p_inf_inv c r : ℝ} (h : MemPLogOnWith p univ p_inf_inv c)
    (hr : 0 < r) (x : E) {y : E} (hyb : y ∈ Metric.ball x r) :
    |(p y)⁻¹ - (p x)⁻¹| ≤ c / Real.log (Real.exp 1 + (2 * r)⁻¹) :=
  h.inv_sub_inv_le_of_mem_ball hr (mem_univ x) (mem_univ y) hyb

/-- Diening's fundamental $\log$-Hölder power inequality: for `1 ≤ t` and `0 ≤ c`,
`t ^ (c / Real.log (Real.exp 1 + t)) ≤ Real.exp c`. -/
theorem rpow_div_log_le_exp {t c : ℝ} (ht : 1 ≤ t) (hc : 0 ≤ c) :
    t ^ (c / Real.log (Real.exp 1 + t)) ≤ Real.exp c := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hlog_pos : 0 < Real.log (Real.exp 1 + t) :=
    zero_lt_one.trans_le (one_le_log_exp_one_add ht_pos.le)
  rw [Real.rpow_def_of_pos ht_pos]
  refine Real.exp_le_exp.2 ?_
  have hdiv : Real.log t / Real.log (Real.exp 1 + t) ≤ 1 :=
    (div_le_one hlog_pos).2 (Real.log_le_log ht_pos (by linarith [Real.exp_pos (1 : ℝ)]))
  calc Real.log t * (c / Real.log (Real.exp 1 + t))
      = c * (Real.log t / Real.log (Real.exp 1 + t)) := by ring
    _ ≤ c * 1 := by gcongr
    _ = c := mul_one c

end AnalyticProperties

/-! ### Witnesses and Diening's Maximal Function Counterexample -/

section Witnesses

private lemma log_exp_one_add_le_two_add {u : ℝ} (hu : 0 ≤ u) :
    Real.log (Real.exp 1 + u) ≤ 2 + u := by
  have h1 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    simpa only [← Real.exp_neg, neg_neg, inv_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 5 / 6)
      (by linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))] : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)))
  have h2 : (Real.exp (1 / 6 : ℝ)) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 := by gcongr
  rw [← Real.exp_nat_mul] at h2; norm_num at h2
  linarith [Real.log_le_sub_one_of_pos (by linarith [Real.exp_pos (1 : ℝ)] : 0 < Real.exp 1 + u)]

/-- Quantitative $\mathcal{P}^{\log}$ witness: `x ↦ 2 + (1 + ‖x‖ ^ 2)⁻¹` belongs to
`MemPLogOnWith _ univ 2⁻¹ 2` on every normed additive commutative group. -/
theorem memPLogOnWith_two_add_inv_one_add_sq {E : Type*} [NormedAddCommGroup E] :
    MemPLogOnWith (fun x : E ↦ 2 + (1 + ‖x‖ ^ 2)⁻¹) univ 2⁻¹ 2 := by
  let p : E → ℝ := fun x ↦ 2 + (1 + ‖x‖ ^ 2)⁻¹
  have hp_ge2 : ∀ x : E, 2 ≤ p x := fun x ↦ by
    linarith [inv_pos.2 (by positivity : 0 < 1 + ‖x‖ ^ 2)]
  have hdecay : HasLogHolderDecayOnWith (fun x ↦ (p x)⁻¹) univ 2⁻¹ 2 := by
    refine ⟨by norm_num, fun x _ ↦ ?_⟩
    have ha_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have hden : 2 * (1 + ‖x‖ ^ 2) + 1 ≠ 0 := by positivity
    have hdiff : (p x)⁻¹ - 2⁻¹ = -(1 / (4 * ‖x‖ ^ 2 + 6)) := by
      dsimp [p]; field_simp [ha_pos.ne', hden]; ring
    rw [hdiff, abs_neg, abs_of_pos (by positivity),
      le_div_iff₀ (zero_lt_one.trans_le (one_le_log_exp_one_add (norm_nonneg x)))]
    have hpoly : Real.log (Real.exp 1 + ‖x‖) ≤ 2 * (4 * ‖x‖ ^ 2 + 6) := by
      have h1 := log_exp_one_add_le_two_add (norm_nonneg x); nlinarith [sq_nonneg (‖x‖ - 1)]
    have hden' : 4 * ‖x‖ ^ 2 + 6 ≠ 0 := by positivity
    exact (mul_le_mul_of_nonneg_left hpoly (by positivity)).trans_eq (by field_simp [hden'])
  have hlog : IsLogHolderOnWith (fun x ↦ (p x)⁻¹) univ 2 := by
    refine ⟨by norm_num, fun x _ y _ ↦ ?_⟩
    rcases eq_or_ne x y with rfl | hne
    · rw [sub_self, abs_zero]
      exact div_nonneg (by norm_num)
        (zero_le_one.trans (one_le_log_exp_one_add (inv_nonneg.2 dist_nonneg)))
    have hd_pos : 0 < dist x y := dist_pos.2 hne
    have hlog_pos : 0 < Real.log (Real.exp 1 + (dist x y)⁻¹) :=
      zero_lt_one.trans_le (one_le_log_exp_one_add (inv_nonneg.2 dist_nonneg))
    rcases lt_or_ge (dist x y) 1 with hd_lt1 | hd_ge1
    · have hlip : |(p x)⁻¹ - (p y)⁻¹| ≤ 4⁻¹ * dist x y := by
        have hpx_pos : 0 < p x := by linarith [hp_ge2 x]
        have hpy_pos : 0 < p y := by linarith [hp_ge2 y]
        have ha_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
        have hb_pos : 0 < 1 + ‖y‖ ^ 2 := by positivity
        have hnorm : |‖y‖ - ‖x‖| ≤ dist x y := by
          rw [abs_sub_comm, dist_eq_norm]; exact abs_norm_sub_norm_le x y
        have hsum_le : ‖y‖ + ‖x‖ ≤ (1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2) := by
          nlinarith [sq_nonneg (‖x‖ - 1 / 2), sq_nonneg (‖y‖ - 1 / 2),
            sq_nonneg ‖x‖, sq_nonneg ‖y‖]
        have hnum : |‖y‖ ^ 2 - ‖x‖ ^ 2| ≤ dist x y * ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) := by
          rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
            mul_comm (dist x y)]
          exact mul_le_mul hsum_le hnorm (abs_nonneg _) (by positivity)
        have hinv_sub : (p x)⁻¹ - (p y)⁻¹ =
            (‖x‖ ^ 2 - ‖y‖ ^ 2) / ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2) * (p x * p y)) := by
          dsimp [p]; field_simp [ha_pos.ne', hb_pos.ne', hpx_pos.ne', hpy_pos.ne']; ring
        rw [hinv_sub, abs_div, abs_sub_comm,
          abs_of_pos (mul_pos (mul_pos ha_pos hb_pos) (mul_pos hpx_pos hpy_pos)), ← div_div]
        have h1 : |‖y‖ ^ 2 - ‖x‖ ^ 2| / ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) ≤ dist x y :=
          (div_le_iff₀ (mul_pos ha_pos hb_pos)).2 hnum
        have hpxy : (4 : ℝ) ≤ p x * p y := by nlinarith [hp_ge2 x, hp_ge2 y]
        exact (div_le_div₀ dist_nonneg h1 (by norm_num) hpxy).trans_eq (by ring)
      have hu_gt1 : 1 < (dist x y)⁻¹ := (one_lt_inv₀ hd_pos).2 hd_lt1
      have hlog_le : Real.log (Real.exp 1 + (dist x y)⁻¹) ≤ 8 * (dist x y)⁻¹ := by
        linarith [log_exp_one_add_le_two_add (inv_nonneg.2 hd_pos.le)]
      refine hlip.trans ?_; rw [le_div_iff₀ hlog_pos]
      exact (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans_eq
        (by field_simp [hd_pos.ne']; norm_num)
    · have hosc : |(p x)⁻¹ - (p y)⁻¹| ≤ 2⁻¹ := by
        have hx0 : 0 < (p x)⁻¹ := inv_pos.2 (by linarith [hp_ge2 x])
        have hy0 : 0 < (p y)⁻¹ := inv_pos.2 (by linarith [hp_ge2 y])
        have hx2 : (p x)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (hp_ge2 x)
        have hy2 : (p y)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (hp_ge2 y)
        rw [abs_sub_le_iff]; constructor <;> linarith
      have hinv_le1 : (dist x y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd_ge1
      have hlog_le4 : Real.log (Real.exp 1 + (dist x y)⁻¹) ≤ 4 := by
        linarith [log_exp_one_add_le_two_add (inv_nonneg.2 hd_pos.le)]
      refine hosc.trans ?_; rw [le_div_iff₀ hlog_pos]; nlinarith
  exact ⟨fun x _ ↦ by linarith [hp_ge2 x], hlog, hdecay⟩

/-- `x ↦ 2 + (1 + ‖x‖ ^ 2)⁻¹` belongs to `\mathcal{P}^{\log}` on every normed group. -/
theorem memPLog_two_add_inv_one_add_sq {E : Type*} [NormedAddCommGroup E] :
    MemPLog (fun x : E ↦ 2 + (1 + ‖x‖ ^ 2)⁻¹) := memPLogOnWith_two_add_inv_one_add_sq.memPLog

/-- The piecewise jump exponent `if x < 0 then 2 else 3` is not $\log$-Hölder continuous on `ℝ`. -/
theorem not_isLogHolderOn_piecewise :
    ¬ IsLogHolderOn (fun x : ℝ ↦ if x < 0 then (2 : ℝ) else 3) univ := by
  rintro ⟨c, _, hbound⟩
  let x : ℝ := -(Real.exp c + 1)⁻¹
  have hx_neg : x < 0 := neg_neg_of_pos (inv_pos.2 (by positivity))
  have h1 : (1 : ℝ) ≤ c / Real.log (Real.exp 1 + (dist x 0)⁻¹) := by
    have hxy := hbound x (mem_univ x) 0 (mem_univ 0)
    simpa [x, hx_neg] using (show (1 : ℝ) = |(2 : ℝ) - 3| by norm_num).trans_le
      (by simpa [x, hx_neg] using hxy)
  have hdist : (dist x 0)⁻¹ = Real.exp c + 1 := by
    rw [Real.dist_eq, sub_zero]; dsimp [x]
    rw [abs_neg, abs_of_pos (inv_pos.2 (by positivity)), inv_inv]
  rw [hdist] at h1
  have hlog_gt : c < Real.log (Real.exp 1 + (Real.exp c + 1)) := by
    nth_rw 1 [← Real.log_exp c]
    exact Real.log_lt_log (Real.exp_pos c) (by linarith [Real.exp_pos (1 : ℝ)])
  have hlog_pos : 0 < Real.log (Real.exp 1 + (Real.exp c + 1)) :=
    zero_lt_one.trans_le (one_le_log_exp_one_add (by positivity))
  linarith [by simpa only [one_mul] using (le_div_iff₀ hlog_pos).1 h1]

/-- The piecewise jump exponent `if x < 0 then 2 else 3` does not belong to `\mathcal{P}^{\log}`. -/
theorem not_memPLog_piecewise : ¬ MemPLog (fun x : ℝ ↦ if x < 0 then (2 : ℝ) else 3) := by
  intro h
  obtain ⟨c, _, hbound⟩ := h.isGloballyLogHolderOn.isLogHolderOn
  apply not_isLogHolderOn_piecewise
  refine ⟨6 * c, by positivity, fun x hx y hy ↦ ?_⟩
  have hdiff : |(if x < 0 then (2 : ℝ) else 3) - (if y < 0 then (2 : ℝ) else 3)| =
      6 * |(if x < 0 then (2 : ℝ) else 3)⁻¹ - (if y < 0 then (2 : ℝ) else 3)⁻¹| := by
    by_cases hx0 : x < 0 <;> by_cases hy0 : y < 0 <;> simp [hx0, hy0] <;> norm_num
  change |(if x < 0 then (2 : ℝ) else 3) - (if y < 0 then (2 : ℝ) else 3)| ≤
    6 * c / Real.log (Real.exp 1 + (dist x y)⁻¹)
  rw [hdiff]
  exact (mul_le_mul_of_nonneg_left (hbound x hx y hy) (by positivity)).trans_eq (by ring)

/-- **Diening's counterexample on `ℝ`**: for `p(x) = 2` (`x < 2`) and `4` (`2 ≤ x`),
`u(x) = |x| ^ (-1/3)` (`2 ≤ x`) and `0` (`x < 2`) has `∫⁻ x, ‖u x‖ₑ ^ p x < ⊤`, while
`∫⁻ x, (TauCeti.maximalFunction volume u x) ^ p x = ⊤`. -/
theorem diening_maximal_counterexample_real :
    let p : ℝ → ℝ := fun x ↦ if x < 2 then 2 else 4
    let u : ℝ → ℝ := fun x ↦ if 2 ≤ x then |x| ^ (-(1 / 3 : ℝ)) else 0
    (∫⁻ x : ℝ, ‖u x‖ₑ ^ p x < ⊤) ∧
      (∫⁻ x : ℝ, TauCeti.maximalFunction volume u x ^ p x = ⊤) := by
  intro p u; constructor
  · have hbound : ∀ x : ℝ, ‖u x‖ₑ ^ p x ≤
        Set.indicator (Ioi (1 : ℝ)) (fun y ↦ ENNReal.ofReal (y ^ (-(4 / 3 : ℝ)))) x := fun x ↦ by
      by_cases hx : 2 ≤ x
      · have hx_pos : 0 < x := by linarith
        have hp4 : p x = 4 := ite_eq_right_iff.2 fun h ↦ (not_lt.2 hx h).elim
        have hu_eq : u x = x ^ (-(1 / 3 : ℝ)) := by simp [u, hx, abs_of_pos hx_pos]
        rw [Set.indicator_of_mem (mem_Ioi.2 (by linarith)), hp4, hu_eq, Real.eNorm_eq_ofReal_abs,
          abs_of_pos (Real.rpow_pos_of_pos hx_pos _),
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hx_pos _), ← Real.rpow_mul hx_pos.le]
        norm_num
      · have hp2 : p x = 2 := ite_eq_left_iff.2 fun h ↦ (hx (not_lt.1 h)).elim
        have hu0 : u x = 0 := ite_eq_right_iff.2 fun h ↦ (hx h).elim
        simp [hu0, hp2]
    refine lt_of_le_of_lt (lintegral_mono hbound) ?_
    rw [lintegral_indicator measurableSet_Ioi,
      TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by norm_num) zero_lt_one]
    exact ENNReal.ofReal_lt_top
  · let c₀ : ℝ := (1 / 6 : ℝ) * (2 : ℝ) ^ (-(1 / 3 : ℝ))
    have hc₀_pos : 0 < c₀ := by positivity
    have hmax_ge : ∀ t : ℝ, 2 < t →
        ENNReal.ofReal (c₀ * t ^ (-(1 / 3 : ℝ))) ≤ TauCeti.maximalFunction volume u (-t) := by
      intro t ht; have ht_pos : 0 < t := by positivity
      refine le_trans ?_
        (TauCeti.setLAverage_le_maximalFunction volume u (-t) (r := 3 * t) (by positivity))
      rw [setLAverage_eq, Real.volume_ball]
      have hsub : Ico t (2 * t) ⊆ Metric.ball (-t) (3 * t) := fun y hy ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hint_ge : ENNReal.ofReal t * ENNReal.ofReal ((2 * t) ^ (-(1 / 3 : ℝ))) ≤
          ∫⁻ y in Metric.ball (-t) (3 * t), ‖u y‖ₑ ∂volume := by
        have h1 : ENNReal.ofReal t * ENNReal.ofReal ((2 * t) ^ (-(1 / 3 : ℝ))) =
            ∫⁻ _ in Ico t (2 * t), ENNReal.ofReal ((2 * t) ^ (-(1 / 3 : ℝ))) ∂volume := by
          rw [setLIntegral_const, Real.volume_Ico, show 2 * t - t = t by ring, mul_comm]
        refine h1 ▸ le_trans (setLIntegral_mono' measurableSet_Ico fun y hy ↦ ?_)
          (lintegral_mono_set hsub)
        have hy_pos : 0 < y := by linarith [hy.1]
        have hu_y : u y = y ^ (-(1 / 3 : ℝ)) := by simp [u, le_trans ht.le hy.1, abs_of_pos hy_pos]
        rw [hu_y, Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.rpow_pos_of_pos hy_pos _)]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hy_pos hy.2.le (by norm_num))
      have hdiv_eq : ENNReal.ofReal (c₀ * t ^ (-(1 / 3 : ℝ))) =
          (ENNReal.ofReal t * ENNReal.ofReal ((2 * t) ^ (-(1 / 3 : ℝ)))) /
            ENNReal.ofReal (2 * (3 * t)) := by
        rw [← ENNReal.ofReal_mul ht_pos.le,
          ← ENNReal.ofReal_div_of_pos (by positivity : 0 < 2 * (3 * t))]
        congr 1; rw [Real.mul_rpow (by norm_num) ht_pos.le]
        dsimp [c₀]; field_simp [ht_pos.ne']; ring
      rw [hdiv_eq]; exact ENNReal.div_le_div_right hint_ge _
    have hpow_ge : ∀ t : ℝ, 2 < t →
        ENNReal.ofReal (c₀ ^ 2) * ENNReal.ofReal (t ^ (-(2 / 3 : ℝ))) ≤
          TauCeti.maximalFunction volume u (-t) ^ p (-t) := fun t ht ↦ by
      have ht_pos : 0 < t := by positivity
      rw [show p (-t) = 2 from ite_eq_left_iff.2 fun h ↦ (h (by linarith)).elim]
      refine le_trans ?_ (ENNReal.rpow_le_rpow (hmax_ge t ht) (by norm_num : (0 : ℝ) ≤ 2))
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
        Real.mul_rpow hc₀_pos.le (Real.rpow_nonneg ht_pos.le _),
        ← Real.rpow_mul ht_pos.le, ← ENNReal.ofReal_mul (sq_nonneg c₀)]
      norm_num
    have hneg_eq : ∫⁻ x : ℝ, TauCeti.maximalFunction volume u x ^ p x =
        ∫⁻ t : ℝ, TauCeti.maximalFunction volume u (-t) ^ p (-t) :=
      ((Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun x ↦ TauCeti.maximalFunction volume u x ^ p x)).symm
    have hdiv_inf : ∫⁻ t in Ioi (2 : ℝ), ENNReal.ofReal (t ^ (-(2 / 3 : ℝ))) = ⊤ := by
      by_contra hne
      have hnn : 0 ≤ᵐ[volume.restrict (Ioi (2 : ℝ))] fun t : ℝ ↦ t ^ (-(2 / 3 : ℝ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact Real.rpow_nonneg (by linarith [mem_Ioi.1 ht]) _
      exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := 2) (s := -(2 / 3 : ℝ)) (by norm_num)
        ((lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hnn).1 hne)
    rw [eq_top_iff, hneg_eq]
    calc
      ⊤ = ENNReal.ofReal (c₀ ^ 2) *
            ∫⁻ t in Ioi (2 : ℝ), ENNReal.ofReal (t ^ (-(2 / 3 : ℝ))) := by
          rw [hdiv_inf, ENNReal.mul_top (ENNReal.ofReal_pos.2 (sq_pos_of_pos hc₀_pos)).ne']
      _ = ∫⁻ t in Ioi (2 : ℝ), ENNReal.ofReal (c₀ ^ 2) * ENNReal.ofReal (t ^ (-(2 / 3 : ℝ))) :=
          (lintegral_const_mul _ (measurable_id.pow_const _).ennreal_ofReal).symm
      _ ≤ ∫⁻ t in Ioi (2 : ℝ), TauCeti.maximalFunction volume u (-t) ^ p (-t) :=
          setLIntegral_mono' measurableSet_Ioi hpow_ge
      _ ≤ ∫⁻ t : ℝ, TauCeti.maximalFunction volume u (-t) ^ p (-t) :=
          setLIntegral_le_lintegral _ _

end Witnesses

end MeasureTheory
