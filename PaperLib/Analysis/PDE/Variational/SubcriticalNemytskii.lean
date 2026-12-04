/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.PDE.Variational.DirichletEnergy
import PaperLib.Analysis.Sobolev.WeightedSobolevInterval.WeakOperator
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.Analysis.Normed.Operator.Compact.Interpolation
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Subcritical Sobolev Gradient Bounds and `C¹` Nemytskii Potentials

This module establishes Poincaré and subcritical Sobolev gradient-control bounds on
`TauCeti.W1p0`, together with `C¹` Fréchet differentiability and weak-to-strong (complete)
continuity of Carathéodory/Nemytskii potentials on `TauCeti.W1p0`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PDE.Variational.inv_lt_inv_add_of_lt_sobolevConjugate`,
  `PDE.Variational.exists_norm_w1p0_le_mul_norm_gradient`,
  `PDE.Variational.exists_eLpNorm_value_le_mul_enorm_gradient`: subcritical inverse-exponent
  criterion, Poincaré norm control, and `ℝ≥0∞` subcritical `eLpNorm` gradient-control estimate on
  bounded open domains.
* `PDE.Variational.hasDerivAt_intervalIntegral_zero`,
  `PDE.Variational.abs_intervalIntegral_zero_le`,
  `PDE.Variational.aestronglyMeasurable_intervalIntegral_zero`: calculus, growth, and
  measurability lemmas for zero-based interval primitives `s ↦ ∫ t in (0 : ℝ)..s, f x t`.
* `PDE.Variational.nemytskiiPotential`, `PDE.Variational.nemytskiiPotential_def`,
  `PDE.Variational.integrable_nemytskii_mul`,
  `PDE.Variational.nemytskiiDeriv`, `PDE.Variational.nemytskiiDeriv_apply`,
  `PDE.Variational.tendsto_nemytskiiDeriv_of_tendsto_toWeakSpace`,
  `PDE.Variational.continuous_nemytskiiDeriv`, `PDE.Variational.hasFDerivAt_nemytskiiPotential`,
  `PDE.Variational.contDiff_nemytskiiPotential`: Carathéodory/Nemytskii potential calculus on
  `W1p0`.
-/

public section

open Filter Topology TopologicalSpace Set MeasureTheory
open scoped NNReal ENNReal InnerProductSpace RealInnerProductSpace

namespace PDE.Variational

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private noncomputable abbrev wVal {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.W1p0 μ Ω p) := TauCeti.W1p.value (u : TauCeti.W1p μ Ω p)

private noncomputable abbrev wGrad {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.W1p0 μ Ω p) := TauCeti.W1p.gradient (u : TauCeti.W1p μ Ω p)

section SubcriticalSobolev

/-- Subcriticality in terms of the Sobolev conjugate exponent `p⋆` implies the inverse-exponent
strict inequality `p⁻¹ < q⁻¹ + d⁻¹` and finiteness `q ≠ ∞`. -/
theorem inv_lt_inv_add_of_lt_sobolevConjugate {d : ℕ} (hd : 0 < d) {p pstar q : ℝ≥0∞}
    (hpstar : pstar⁻¹ + (d : ℝ≥0∞)⁻¹ = p⁻¹) (hq : q < pstar) :
    p⁻¹ < q⁻¹ + (d : ℝ≥0∞)⁻¹ ∧ q ≠ ∞ := by
  refine ⟨?_, ne_top_of_lt hq⟩; rw [← hpstar]
  exact ENNReal.add_lt_add_right (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hd.ne'))
    (ENNReal.inv_lt_inv.mpr hq)

private noncomputable def sobolevScaleConst (μ : Measure E)
    (Ω : Opens E) (δ : ℝ) : ℝ := let d_inv : ℝ := (Module.finrank ℝ E : ℝ)⁻¹
  (ENNReal.ofReal (d_inv * μ.real (Metric.ball (0 : E) 1) ^ (-d_inv) *
    ((1 - δ) / (d_inv - δ)) ^ (1 - δ)) * μ Ω ^ (d_inv - δ)).toReal

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem sobolevScaleConst_nonneg (μ : Measure E) (Ω : Opens E) (δ : ℝ) :
    0 ≤ sobolevScaleConst μ Ω δ := ENNReal.toReal_nonneg

private theorem eLpNorm_value_le_sobolevScaleConst [Nontrivial E] (Ω : Opens E)
    (hΩ : Bornology.IsBounded (Ω : Set E)) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {q_nn : ℝ≥0} (hpq : p ≤ q_nn) (hδn : p.toReal⁻¹ - (q_nn : ℝ)⁻¹ < (Module.finrank ℝ E : ℝ)⁻¹)
    (u : TauCeti.W1p0 μ Ω p) : eLpNorm (wVal u : E → ℝ) q_nn (μ.restrict Ω) ≤
      ENNReal.ofReal (sobolevScaleConst μ Ω (p.toReal⁻¹ - (q_nn : ℝ)⁻¹)) * ‖wGrad u‖ₑ := by
  have hμΩ : μ Ω ≠ ∞ := hΩ.measure_lt_top.ne
  have hle := TauCeti.W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt
    (mu := μ) (Omega := Ω) (p := p) hp_top hμΩ (q := q_nn) hpq rfl hδn
    ((_root_.ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.2)
  exact hle.trans_eq (by rw [sobolevScaleConst, ENNReal.ofReal_toReal (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hδn.le) hμΩ))])

private theorem norm_w1p0_le_one_add_sobolev [Nontrivial E] (Ω : Opens E)
    (hΩ : Bornology.IsBounded (Ω : Set E)) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (u : TauCeti.W1p0 μ Ω p) : ‖u‖ ≤ (sobolevScaleConst μ Ω 0 + 1) * ‖wGrad u‖ := by
  have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by exact_mod_cast Module.finrank_pos
  have hle := eLpNorm_value_le_sobolevScaleConst Ω hΩ hp_top (q_nn := p.toNNReal)
    (by rw [ENNReal.coe_toNNReal hp_top])
    (by simpa [ENNReal.coe_toNNReal_eq_toReal, hp_top] using inv_pos.mpr hd_pos) u
  rw [ENNReal.coe_toNNReal hp_top, ENNReal.coe_toNNReal_eq_toReal, sub_self] at hle
  have hval : ‖wVal u‖ ≤ sobolevScaleConst μ Ω 0 * ‖wGrad u‖ := by
    rw [Lp.norm_def, Lp.norm_def]; conv_rhs => rw [← Lp.eNorm_def]
    refine ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (sobolevScaleConst_nonneg _ _ _) ENNReal.toReal_nonneg) ?_
    rwa [ENNReal.ofReal_mul (sobolevScaleConst_nonneg _ _ _), ENNReal.ofReal_toReal eNorm_ne_top]
  dsimp only [wVal, wGrad] at hval
  exact ((TauCeti.W1p.norm_le_norm_value_add_norm_gradient (u : TauCeti.W1p μ Ω p)).trans
    (add_le_add hval le_rfl)).trans_eq (by ring)

/-- Poincaré gradient control on `W1p0 μ Ω p`: on a bounded open set `Ω`, the full `W^{1,p}` norm
is bounded by a positive constant multiple of `‖∇u‖_{L^p}`. -/
theorem exists_norm_w1p0_le_mul_norm_gradient [Nontrivial E] (Ω : Opens E)
    (hΩ : Bornology.IsBounded (Ω : Set E)) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : TauCeti.W1p0 μ Ω p,
      ‖u‖ ≤ K * ‖TauCeti.W1p.gradient (u : TauCeti.W1p μ Ω p)‖ :=
  ⟨sobolevScaleConst μ Ω 0 + 1,
    add_pos_of_nonneg_of_pos (sobolevScaleConst_nonneg _ _ _) zero_lt_one,
    fun u ↦ norm_w1p0_le_one_add_sobolev Ω hΩ hp_top u⟩

private noncomputable def subcriticalSobolevConst (μ : Measure E)
    (Ω : Opens E) (p q : ℝ≥0∞) : ℝ :=
  if _ : q ≤ p then (μ Ω ^ (1 / q.toReal - 1 / p.toReal)).toReal
  else sobolevScaleConst μ Ω (p.toReal⁻¹ - (q.toNNReal : ℝ)⁻¹)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem subcriticalSobolevConst_nonneg (μ : Measure E)
    (Ω : Opens E) (p q : ℝ≥0∞) : 0 ≤ subcriticalSobolevConst μ Ω p q := by
  unfold subcriticalSobolevConst; split_ifs <;> exact ENNReal.toReal_nonneg

omit [MeasurableSpace E] [BorelSpace E] in
private theorem inv_toReal_sub_inv_lt [Nontrivial E] {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hq1 : 1 ≤ q) (hsub : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹) :
    p.toReal⁻¹ - (q.toNNReal : ℝ)⁻¹ < (Module.finrank ℝ E : ℝ)⁻¹ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hd0 : (Module.finrank ℝ E : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hlt := (ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.mpr hp0)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.inv_ne_top.mpr hq0, ENNReal.inv_ne_top.mpr hd0⟩)).mpr hsub
  rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hq0) (ENNReal.inv_ne_top.mpr hd0),
    ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast] at hlt
  rw [ENNReal.coe_toNNReal_eq_toReal]; linarith

/-- Subcritical Sobolev gradient-control inequality in `ℝ≥0∞`: on a bounded open set `Ω`, for
`1 ≤ p < ∞`, `1 ≤ q < ∞`, and `p⁻¹ < q⁻¹ + (finrank ℝ E)⁻¹`, the `L^q` extended norm of
`W1p.value u` is controlled by a constant multiple of `‖W1p.gradient u‖ₑ`. -/
theorem exists_eLpNorm_value_le_mul_enorm_gradient [Nontrivial E] (Ω : Opens E)
    (hΩ : Bornology.IsBounded (Ω : Set E)) {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hq1 : 1 ≤ q) (hq_top : q ≠ ∞) (hsub : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹) :
    ∃ C : ℝ≥0, ∀ u : TauCeti.W1p0 μ Ω p,
      eLpNorm (TauCeti.W1p.value (u : TauCeti.W1p μ Ω p) : E → ℝ) q (μ.restrict Ω) ≤
        C * ‖TauCeti.W1p.gradient (u : TauCeti.W1p μ Ω p)‖ₑ := by
  have hμΩ : μ Ω ≠ ∞ := hΩ.measure_lt_top.ne
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  by_cases hqp : q ≤ p
  · have hexp : 0 ≤ 1 / q.toReal - 1 / p.toReal := by
      simpa only [one_div] using sub_nonneg.mpr
        (inv_anti₀ (ENNReal.toReal_pos hq0 hq_top) (ENNReal.toReal_mono hp_top hqp))
    have hC_ne : μ Ω ^ (1 / q.toReal - 1 / p.toReal) *
        ENNReal.ofReal (sobolevScaleConst μ Ω 0) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hexp hμΩ) ENNReal.ofReal_ne_top
    refine ⟨(μ Ω ^ (1 / q.toReal - 1 / p.toReal) *
      ENNReal.ofReal (sobolevScaleConst μ Ω 0)).toNNReal, fun u ↦ ?_⟩
    rw [ENNReal.coe_toNNReal hC_ne]
    have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by exact_mod_cast Module.finrank_pos
    have hsob := eLpNorm_value_le_sobolevScaleConst Ω hΩ hp_top (q_nn := p.toNNReal)
      (by rw [ENNReal.coe_toNNReal hp_top])
      (by simpa [ENNReal.coe_toNNReal_eq_toReal, hp_top] using inv_pos.mpr hd_pos) u
    rw [ENNReal.coe_toNNReal hp_top, ENNReal.coe_toNNReal_eq_toReal, sub_self] at hsob
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp (Lp.aestronglyMeasurable (wVal u))
    rw [Measure.restrict_apply_univ, mul_comm] at h1
    exact h1.trans ((by gcongr : μ Ω ^ (1 / q.toReal - 1 / p.toReal) *
      eLpNorm (wVal u : E → ℝ) p (μ.restrict Ω) ≤ μ Ω ^ (1 / q.toReal - 1 / p.toReal) *
      (ENNReal.ofReal (sobolevScaleConst μ Ω 0) * ‖wGrad u‖ₑ)).trans_eq
      (by dsimp only [wGrad]; ring))
  · have hq_eq : (q.toNNReal : ℝ≥0∞) = q := ENNReal.coe_toNNReal hq_top
    refine ⟨(ENNReal.ofReal (sobolevScaleConst μ Ω (p.toReal⁻¹ - (q.toNNReal : ℝ)⁻¹))).toNNReal,
      fun u ↦ ?_⟩
    rw [ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
    have hsob := eLpNorm_value_le_sobolevScaleConst Ω hΩ hp_top (hq_eq ▸ (not_le.mp hqp).le)
      (inv_toReal_sub_inv_lt hq1 hsub) u
    rwa [hq_eq] at hsob

private theorem eLpNorm_value_subcritical_le [Nontrivial E] (Ω : Opens E)
    (hΩ : Bornology.IsBounded (Ω : Set E)) {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hq1 : 1 ≤ q)
    (hp_top : p ≠ ∞) (hq_top : q ≠ ∞) (hsub : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹)
    (u : TauCeti.W1p0 μ Ω p) : eLpNorm (wVal u : E → ℝ) q (μ.restrict Ω) ≤
      ENNReal.ofReal (subcriticalSobolevConst μ Ω p q) * ‖u‖ₑ := by
  have hμΩ : μ Ω ≠ ∞ := hΩ.measure_lt_top.ne
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  by_cases hqp : q ≤ p
  · have hexp : 0 ≤ q.toReal⁻¹ - p.toReal⁻¹ := sub_nonneg.mpr
      (inv_anti₀ (ENNReal.toReal_pos hq0 hq_top) (ENNReal.toReal_mono hp_top hqp))
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp (Lp.aestronglyMeasurable (wVal u))
    rw [Measure.restrict_apply_univ, mul_comm] at h1
    refine h1.trans (mul_le_mul' (le_of_eq ?_)
      (by rw [← Lp.eNorm_def]; exact TauCeti.W1p.enorm_value_le _))
    simp only [subcriticalSobolevConst, hqp, ↓reduceDIte, one_div]
    exact (ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg hexp hμΩ)).symm
  · have hq_eq : (q.toNNReal : ℝ≥0∞) = q := ENNReal.coe_toNNReal hq_top
    have hsob := eLpNorm_value_le_sobolevScaleConst Ω hΩ hp_top
      (hq_eq ▸ (not_le.mp hqp).le) (inv_toReal_sub_inv_lt hq1 hsub) u
    rw [hq_eq] at hsob; refine hsob.trans (mul_le_mul' (le_of_eq ?_)
      (TauCeti.W1p.enorm_gradient_le _)); simp [subcriticalSobolevConst, hqp]

private theorem memLp_value_subcritical [Nontrivial E] (Ω : Opens E)
    (hΩ : Bornology.IsBounded (Ω : Set E)) {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hq1 : 1 ≤ q)
    (hp_top : p ≠ ∞) (hq_top : q ≠ ∞) (hsub : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹)
    (u : TauCeti.W1p0 μ Ω p) :
    MemLp (TauCeti.W1p.value (u : TauCeti.W1p μ Ω p) : E → ℝ) q (μ.restrict Ω) :=
  lt_of_le_of_lt (eLpNorm_value_subcritical_le Ω hΩ hq1 hp_top hq_top hsub u)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)

private theorem value_add_ae (Ω : Opens E) {p : ℝ≥0∞} [Fact (1 ≤ p)] (u v : TauCeti.W1p0 μ Ω p) :
    (wVal (u + v) : E → ℝ) =ᵐ[μ.restrict Ω] fun x ↦ wVal u x + wVal v x := by
  change TauCeti.W1p.value ((u : TauCeti.W1p μ Ω p) + (v : TauCeti.W1p μ Ω p)) =ᵐ[_] _
  rw [TauCeti.W1p.value_add]; exact Lp.coeFn_add _ _

private theorem value_smul_ae (Ω : Opens E) {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℝ)
    (u : TauCeti.W1p0 μ Ω p) :
    (wVal (c • u) : E → ℝ) =ᵐ[μ.restrict Ω] fun x ↦ c * wVal u x := by
  change TauCeti.W1p.value (c • (u : TauCeti.W1p μ Ω p)) =ᵐ[_] _
  rw [TauCeti.W1p.value_smul]; exact (Lp.coeFn_smul c _).mono fun _ h ↦ h

private noncomputable def subcriticalLinearMap [Nontrivial E] (Ω : Opens E)
    (hΩ : Bornology.IsBounded (Ω : Set E)) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp_top : p ≠ ∞) (hq_top : q ≠ ∞) (hsub : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹) :
    TauCeti.W1p0 μ Ω p →ₗ[ℝ] Lp ℝ q (μ.restrict Ω) where
  toFun u := (memLp_value_subcritical Ω hΩ Fact.out hp_top hq_top hsub u).toLp _
  map_add' u v := by rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]; exact value_add_ae Ω u v
  map_smul' c u := by
    rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]; exact value_smul_ae Ω c u

private theorem norm_subcriticalLinearMap_le [Nontrivial E] (Ω : Opens E)
    (hΩ : Bornology.IsBounded (Ω : Set E)) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp_top : p ≠ ∞) (hq_top : q ≠ ∞) (hsub : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹)
    (u : TauCeti.W1p0 μ Ω p) : ‖subcriticalLinearMap (μ := μ) Ω hΩ hp_top hq_top hsub u‖ ≤
      subcriticalSobolevConst μ Ω p q * ‖u‖ := by
  change ‖(memLp_value_subcritical Ω hΩ Fact.out hp_top hq_top hsub u).toLp _‖ ≤ _
  rw [Lp.norm_toLp]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (subcriticalSobolevConst_nonneg μ Ω p q)
    (norm_nonneg u)) ?_; rw [ENNReal.ofReal_mul (subcriticalSobolevConst_nonneg μ Ω p q),
    ofReal_norm]; exact eLpNorm_value_subcritical_le Ω hΩ Fact.out hp_top hq_top hsub u

private noncomputable def subcriticalEmbeddingL (μ : Measure E) [μ.IsAddHaarMeasure]
    (Ω : Opens E) (hΩ : Bornology.IsBounded (Ω : Set E)) [Nontrivial E]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp_top : p ≠ ∞) (hq_top : q ≠ ∞)
    (hsub : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹) :
    TauCeti.W1p0 μ Ω p →L[ℝ] Lp ℝ q (μ.restrict Ω) :=
  LinearMap.mkContinuous (subcriticalLinearMap (μ := μ) Ω hΩ hp_top hq_top hsub)
    (subcriticalSobolevConst μ Ω p q)
    (norm_subcriticalLinearMap_le (μ := μ) Ω hΩ hp_top hq_top hsub)

private theorem coeFn_subcriticalEmbeddingL [Nontrivial E] (Ω : Opens E)
    (hΩ : Bornology.IsBounded (Ω : Set E)) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp_top : p ≠ ∞) (hq_top : q ≠ ∞) (hsub : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹)
    (u : TauCeti.W1p0 μ Ω p) :
    (subcriticalEmbeddingL μ Ω hΩ hp_top hq_top hsub u : E → ℝ) =ᵐ[μ.restrict Ω]
      (TauCeti.W1p.value (u : TauCeti.W1p μ Ω p) : E → ℝ) := by
  rw [subcriticalEmbeddingL, LinearMap.mkContinuous_apply]
  exact (memLp_value_subcritical Ω hΩ Fact.out hp_top hq_top hsub u).coeFn_toLp

private theorem norm_subcriticalEmbeddingL_le [Nontrivial E] (Ω : Opens E)
    (hΩ : Bornology.IsBounded (Ω : Set E)) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp_top : p ≠ ∞) (hq_top : q ≠ ∞) (hsub : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹)
    (u : TauCeti.W1p0 μ Ω p) : ‖subcriticalEmbeddingL μ Ω hΩ hp_top hq_top hsub u‖ ≤
      subcriticalSobolevConst μ Ω p q * ‖u‖ := by
  rw [subcriticalEmbeddingL, LinearMap.mkContinuous_apply]
  exact norm_subcriticalLinearMap_le Ω hΩ hp_top hq_top hsub u

private theorem subcriticalEmbeddingL_injective [Nontrivial E] (Ω : Opens E)
    (hΩ : Bornology.IsBounded (Ω : Set E)) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp_top : p ≠ ∞) (hq_top : q ≠ ∞) (hsub : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹) :
    Function.Injective (subcriticalEmbeddingL μ Ω hΩ hp_top hq_top hsub) := fun u v huv ↦ by
  apply Subtype.ext; apply TauCeti.W1p.ext_value; apply Lp.ext
  filter_upwards [coeFn_subcriticalEmbeddingL Ω hΩ hp_top hq_top hsub u,
    coeFn_subcriticalEmbeddingL Ω hΩ hp_top hq_top hsub v] with _ hu hv; rw [← hu, ← hv, huv]

private theorem isCompactOperator_subcriticalEmbeddingL [Nontrivial E] (Ω : Opens E)
    (hΩ : Bornology.IsBounded (Ω : Set E)) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp_top : p ≠ ∞) (hq_top : q ≠ ∞) (hsub : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹) :
    IsCompactOperator (subcriticalEmbeddingL μ Ω hΩ hp_top hq_top hsub) := by
  have hcomp_p := TauCeti.W1p0.isCompactOperator_valueL (mu := μ) (Omega := Ω) hp_top hΩ
  by_cases hqp : q ≤ p
  · have : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
    exact IsCompactOperator.of_forall_ae_eq_of_le hcomp_p hqp fun u ↦
      (coeFn_subcriticalEmbeddingL Ω hΩ hp_top hq_top hsub u).mono fun _ hx ↦ by
        rw [hx, TauCeti.W1p0.valueL_apply]
  · obtain ⟨s, θ, hs1, hs_top, hs_sub, hθ0, hθ1, hq_interp⟩ :=
      TauCeti.exists_inv_eq_of_inv_lt_inv_add (Fact.out : 1 ≤ q) hq_top (not_le.mp hqp).le hsub
    have : Fact (1 ≤ s) := ⟨hs1⟩
    exact IsCompactOperator.of_forall_ae_eq_of_interpolation hcomp_p
      (subcriticalEmbeddingL μ Ω hΩ hp_top hs_top hs_sub) hθ0 hθ1 hq_interp
      (fun u ↦ (coeFn_subcriticalEmbeddingL Ω hΩ hp_top hq_top hsub u).mono fun _ hx ↦ by
        rw [hx, TauCeti.W1p0.valueL_apply])
      (fun u ↦ by filter_upwards [coeFn_subcriticalEmbeddingL Ω hΩ hp_top hq_top hsub u,
        coeFn_subcriticalEmbeddingL Ω hΩ hp_top hs_top hs_sub u] with _ h1 h2; rw [h1, h2])

end SubcriticalSobolev

section NemytskiiPotential

private noncomputable abbrev nemytskiiPrimitive (f : E → ℝ → ℝ) (x : E) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, f x t

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- Derivative of `s ↦ ∫ t in 0..s, f x t` with respect to the state variable `s`. -/
theorem hasDerivAt_intervalIntegral_zero {f : E → ℝ → ℝ} {x : E}
    (hf : Continuous (f x)) (s : ℝ) :
    HasDerivAt (fun s ↦ ∫ t in (0 : ℝ)..s, f x t) (f x s) s :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 s)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- Growth bound for `∫ t in 0..s, f x t` under polynomial growth of `f x`. -/
theorem abs_intervalIntegral_zero_le {f : E → ℝ → ℝ} {x : E} (hf : Continuous (f x))
    {q a C s : ℝ} (hq : 1 < q)
    (hg : ∀ t : ℝ, |t| ≤ |s| → |f x t| ≤ a + C * |t| ^ (q - 1)) :
    |∫ t in (0 : ℝ)..s, f x t| ≤ a * |s| + (C / q) * |s| ^ q := by
  have hint (g : ℝ → ℝ) (r : ℝ) (hr : 0 ≤ r) (hgc : Continuous g)
      (hgbd : ∀ t ∈ Set.Icc 0 r, |g t| ≤ a + C * t ^ (q - 1)) :
      |∫ t in (0 : ℝ)..r, g t| ≤ a * r + (C / q) * r ^ q := by
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ C * t ^ (q - 1)) volume 0 r :=
      ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hr
        ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)).const_mul C)
    rw [← show (∫ t in (0 : ℝ)..r, (a + C * t ^ (q - 1))) = a * r + (C / q) * r ^ q from by
      rw [intervalIntegral.integral_add intervalIntegrable_const hi2,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm r a,
        intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith), sub_zero, show q - 1 + 1 = q by ring]; ring,
      ← Real.norm_eq_abs]; exact (intervalIntegral.norm_integral_le_integral_norm hr).trans
      (intervalIntegral.integral_mono_on hr (hgc.norm.intervalIntegrable 0 r)
        (intervalIntegrable_const.add hi2) fun t ht ↦ by rw [Real.norm_eq_abs]; exact hgbd t ht)
  by_cases hs : 0 ≤ s
  · rw [abs_of_nonneg hs]; exact hint (f x) s hs hf fun t ht ↦ by
      simpa [abs_of_nonneg ht.1, abs_of_nonneg hs] using
        hg t (by rw [abs_of_nonneg ht.1, abs_of_nonneg hs]; exact ht.2)
  · rw [show (∫ t in (0 : ℝ)..s, f x t) = -∫ t in (0 : ℝ)..(-s), f x (-t) from by
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_comp_neg]; simp,
      abs_neg, abs_of_nonpos (le_of_not_ge hs)]
    exact hint (fun t ↦ f x (-t)) (-s) (by linarith) (hf.comp continuous_neg) fun t ht ↦ by
      simpa [abs_of_nonneg ht.1] using hg (-t)
        (by rw [abs_neg, abs_of_nonneg ht.1, abs_of_nonpos (le_of_not_ge hs)]; exact ht.2)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Spatial measurability of `x ↦ ∫ t in 0..s, f x t` for a Carathéodory integrand `f`. -/
theorem aestronglyMeasurable_intervalIntegral_zero {ν : Measure E} {f : E → ℝ → ℝ}
    (hf_meas : ∀ s : ℝ, AEStronglyMeasurable (fun x ↦ f x s) ν)
    (hf_cont : ∀ᵐ x ∂ν, Continuous (f x)) (s : ℝ) :
    AEStronglyMeasurable (fun x ↦ ∫ t in (0 : ℝ)..s, f x t) ν := by
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  have hq := Measure.quasiMeasurePreserving_fst (μ := ν) (ν := volume.restrict (Set.uIoc 0 s))
  exact (measurable_snd.aestronglyMeasurable.apply_of_forall_of_continuousAt
    (fun t ↦ (hf_meas t).comp_quasiMeasurePreserving hq)
    ((hq.ae hf_cont).mono fun _ h ↦ h.continuousAt)).integral_prod_right'.const_smul
      (if (0 : ℝ) ≤ s then (1 : ℝ) else -1)

private theorem nemytskii_toReal_gt_one {q : ℝ≥0∞} (hq1 : 1 < q) (hq_top : q ≠ ∞) :
    1 < q.toReal := by simpa using (ENNReal.toReal_lt_toReal (by simp) hq_top).mpr hq1

private theorem fact_one_le_conj_nemytskii {q : ℝ≥0∞} (hq1 : 1 < q) (hq_top : q ≠ ∞) :
    Fact (1 ≤ ENNReal.ofReal (q.toReal / (q.toReal - 1))) := by
  have h1 := nemytskii_toReal_gt_one hq1 hq_top
  exact ⟨ENNReal.ofReal_one ▸
    ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ (by linarith)]; linarith)⟩

private theorem holderTriple_nemytskii {q : ℝ≥0∞} (hq1 : 1 < q) (hq_top : q ≠ ∞) :
    ENNReal.HolderTriple (ENNReal.ofReal (q.toReal / (q.toReal - 1))) q 1 := by
  have h1 := nemytskii_toReal_gt_one hq1 hq_top; refine ⟨?_⟩
  rw [inv_one, ← ENNReal.ofReal_inv_of_pos (div_pos (by linarith) (by linarith)), inv_div,
    show q⁻¹ = ENNReal.ofReal q.toReal⁻¹ by rw [ENNReal.ofReal_inv_of_pos (by linarith),
      ENNReal.ofReal_toReal hq_top], ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (q.toReal - 1) / q.toReal + q.toReal⁻¹ = 1 by field_simp; ring, ENNReal.ofReal_one]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem memLp_rpow_sub_one_of_memLp {ν : Measure E} {q : ℝ≥0∞}
    (hq1 : 1 < q) (hq_top : q ≠ ∞) {g : E → ℝ} (hg : MemLp g q ν) :
    have : Fact (1 ≤ ENNReal.ofReal (q.toReal / (q.toReal - 1))) :=
      fact_one_le_conj_nemytskii hq1 hq_top
    MemLp (fun x ↦ |g x| ^ (q.toReal - 1)) (ENNReal.ofReal (q.toReal / (q.toReal - 1))) ν := by
  have := fact_one_le_conj_nemytskii hq1 hq_top; have h1 := nemytskii_toReal_gt_one hq1 hq_top
  have hrpos : 0 < q.toReal / (q.toReal - 1) := div_pos (by linarith) (by linarith)
  have hmeas : AEStronglyMeasurable (fun x ↦ |g x| ^ (q.toReal - 1)) ν :=
    ((hg.aestronglyMeasurable.norm.aemeasurable).pow_const _).aestronglyMeasurable
  have hlin : (∫⁻ x, ‖|g x| ^ (q.toReal - 1)‖ₑ ^ (q.toReal / (q.toReal - 1)) ∂ν) =
      ∫⁻ x, ‖g x‖ₑ ^ q.toReal ∂ν := lintegral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [← Real.norm_eq_abs, Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _),
      Real.eNorm_eq_ofReal_abs (g x), ← Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg
      (by positivity) hrpos.le, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ (by linarith),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)])
  rw [memLp_iff, ← ENNReal.rpow_lt_top_iff_of_pos (ENNReal.toReal_ofReal hrpos.le ▸ hrpos),
    ← eLpNorm_eNorm _ hmeas, TauCeti.eLpNorm_rpow_eq_lintegral (by positivity) ENNReal.ofReal_ne_top
      hmeas.eNorm, ENNReal.toReal_ofReal hrpos.le, hlin, ← TauCeti.eLpNorm_rpow_eq_lintegral
      (zero_lt_one.trans hq1).ne' hq_top hg.aestronglyMeasurable.eNorm,
    eLpNorm_eNorm _ hg.aestronglyMeasurable]
  exact ENNReal.rpow_lt_top_of_nonneg (by linarith) hg.eLpNorm_lt_top.ne

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem memLp_nemytskii_Lp (Ω : Opens E) {q : ℝ≥0∞} (hq1 : 1 < q)
    (hq_top : q ≠ ∞) {f : E → ℝ → ℝ}
    (hf_meas : ∀ s : ℝ, AEStronglyMeasurable (fun x ↦ f x s) (μ.restrict Ω))
    (hf_cont : ∀ᵐ x ∂μ.restrict Ω, Continuous (f x))
    {a : E → ℝ} (ha : MemLp a (ENNReal.ofReal (q.toReal / (q.toReal - 1))) (μ.restrict Ω))
    {C : ℝ}
    (hf_growth : ∀ᵐ x ∂μ.restrict Ω, ∀ s : ℝ, |f x s| ≤ a x + C * |s| ^ (q.toReal - 1))
    (w : Lp ℝ q (μ.restrict Ω)) :
    have : Fact (1 ≤ ENNReal.ofReal (q.toReal / (q.toReal - 1))) :=
      fact_one_le_conj_nemytskii hq1 hq_top
    MemLp (fun x ↦ f x (w x)) (ENNReal.ofReal (q.toReal / (q.toReal - 1))) (μ.restrict Ω) := by
  have := fact_one_le_conj_nemytskii hq1 hq_top
  refine (ha.add ((memLp_rpow_sub_one_of_memLp hq1 hq_top (Lp.memLp w)).const_mul C)).mono
    ((Lp.aestronglyMeasurable w).apply_of_forall_of_continuousAt hf_meas
      (hf_cont.mono fun _ h ↦ h.continuousAt)) (hf_growth.mono fun x hgx ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, Pi.add_apply,
          abs_of_nonneg ((abs_nonneg (f x (w x))).trans (hgx (w x)))]; exact hgx (w x))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem abs_integral_nemytskii_Lp_mul_le (Ω : Opens E) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq1 : 1 < q) (hq_top : q ≠ ∞)
    (F : Lp ℝ (ENNReal.ofReal (q.toReal / (q.toReal - 1))) (μ.restrict Ω))
    (g : Lp ℝ q (μ.restrict Ω)) : |∫ x in Ω, F x * g x ∂μ| ≤ ‖F‖ * ‖g‖ := by
  have := fact_one_le_conj_nemytskii hq1 hq_top; have := holderTriple_nemytskii hq1 hq_top
  have h1 := nemytskii_toReal_gt_one hq1 hq_top; let r := ENNReal.ofReal (q.toReal / (q.toReal - 1))
  have hrpos : 0 < q.toReal / (q.toReal - 1) := div_pos (by linarith) (by linarith)
  have hconj : r.toReal.HolderConjugate q.toReal := by
    dsimp [r]; rw [ENNReal.toReal_ofReal hrpos.le]; exact Real.holderConjugate_iff.mpr
      ⟨by rw [lt_div_iff₀ (by linarith)]; linarith, by field_simp; ring⟩
  have hbound : |∫ x in Ω, F x * g x ∂μ| ≤ ∫ x in Ω, ‖F x‖ * ‖g x‖ ∂μ := by
    rw [← Real.norm_eq_abs]; exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ((Lp.memLp F).norm.integrable_mul
        (Lp.memLp g).norm) (Eventually.of_forall fun x ↦ (norm_mul (F x) (g x)).le))
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hconj (Eventually.of_forall fun _ ↦
    norm_nonneg _) (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (by dsimp [r]; rw [ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]; exact (Lp.memLp F).norm)
    (by rw [ENNReal.ofReal_toReal hq_top]; exact (Lp.memLp g).norm)
  rw [show (∫ x in Ω, ‖F x‖ ^ r.toReal ∂μ) ^ (1 / r.toReal) = ‖F‖ by
      rw [Lp.integral_norm_rpow_eq_norm_rpow (by dsimp [r]; positivity)
        ENNReal.ofReal_ne_top F, ← Real.rpow_mul (norm_nonneg F), mul_one_div_cancel (by
          dsimp [r]; rw [ENNReal.toReal_ofReal hrpos.le]; exact hrpos.ne'), Real.rpow_one],
    show (∫ x in Ω, ‖g x‖ ^ q.toReal ∂μ) ^ (1 / q.toReal) = ‖g‖ by
      rw [Lp.integral_norm_rpow_eq_norm_rpow (zero_lt_one.trans hq1).ne' hq_top g,
        ← Real.rpow_mul (norm_nonneg g), mul_one_div_cancel (by linarith), Real.rpow_one]] at hhold
  exact hbound.trans hhold

private theorem abs_integral_Lp_mul_value_le [Nontrivial E] (Ω : Opens E)
    (hΩ : Bornology.IsBounded (Ω : Set E)) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    (hsub : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹)
    (F : Lp ℝ (ENNReal.ofReal (q.toReal / (q.toReal - 1))) (μ.restrict Ω))
    {g : E → ℝ} (hg : g =ᵐ[μ.restrict Ω] F) (v : TauCeti.W1p0 μ Ω p) :
    |∫ x in Ω, g x * wVal v x ∂μ| ≤ ‖F‖ * subcriticalSobolevConst μ Ω p q * ‖v‖ := by
  have := fact_one_le_conj_nemytskii hq1 hq_top
  let wv := subcriticalEmbeddingL μ Ω hΩ hp_top hq_top hsub v
  have hcongr : (fun x ↦ g x * wVal v x) =ᵐ[μ.restrict Ω] fun x ↦ F x * wv x := by
    filter_upwards [hg, coeFn_subcriticalEmbeddingL Ω hΩ hp_top hq_top hsub v] with _ h1 h2
    dsimp only [wVal] at *; rw [h1, h2]
  rw [integral_congr_ae hcongr]
  exact ((abs_integral_nemytskii_Lp_mul_le Ω hq1 hq_top F wv).trans (mul_le_mul_of_nonneg_left
    (norm_subcriticalEmbeddingL_le Ω hΩ hp_top hq_top hsub v) (norm_nonneg F))).trans_eq (by ring)

/-- The Nemytskii potential `u ↦ ∫ x in Ω, ∫ t in 0..u(x), f x t ∂μ` on `W1p0 μ Ω p`. -/
noncomputable def nemytskiiPotential (μ : Measure E) [μ.IsAddHaarMeasure]
    (Ω : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : E → ℝ → ℝ) (u : TauCeti.W1p0 μ Ω p) : ℝ :=
  ∫ x in Ω, (∫ t in (0 : ℝ)..(TauCeti.W1p.value (u : TauCeti.W1p μ Ω p) x), f x t) ∂μ

/-- Definitional unfolding of `nemytskiiPotential`. -/
theorem nemytskiiPotential_def (Ω : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : E → ℝ → ℝ)
    (u : TauCeti.W1p0 μ Ω p) : nemytskiiPotential μ Ω p f u =
      ∫ x in Ω, (∫ t in (0 : ℝ)..(TauCeti.W1p.value (u : TauCeti.W1p μ Ω p) x), f x t) ∂μ := by
  rw [nemytskiiPotential]

/-- Integrability of `x ↦ f x (u x) * v x` for `u, v ∈ W1p0 μ Ω p` under subcritical growth. -/
theorem integrable_nemytskii_mul [Nontrivial E] (Ω : Opens E)
    (hΩ : Bornology.IsBounded (Ω : Set E)) {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    (hsub : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹) {f : E → ℝ → ℝ}
    (hf_meas : ∀ s : ℝ, AEStronglyMeasurable (fun x ↦ f x s) (μ.restrict Ω))
    (hf_cont : ∀ᵐ x ∂μ.restrict Ω, Continuous (f x))
    {a : E → ℝ} (ha : MemLp a (ENNReal.ofReal (q.toReal / (q.toReal - 1))) (μ.restrict Ω))
    {C : ℝ}
    (hf_growth : ∀ᵐ x ∂μ.restrict Ω, ∀ s : ℝ, |f x s| ≤ a x + C * |s| ^ (q.toReal - 1))
    (u v : TauCeti.W1p0 μ Ω p) :
    Integrable (fun x ↦ f x (TauCeti.W1p.value (u : TauCeti.W1p μ Ω p) x) *
      TauCeti.W1p.value (v : TauCeti.W1p μ Ω p) x) (μ.restrict Ω) := by
  have : Fact (1 ≤ q) := ⟨hq1.le⟩
  have := fact_one_le_conj_nemytskii hq1 hq_top; have := holderTriple_nemytskii hq1 hq_top
  exact ((memLp_nemytskii_Lp Ω hq1 hq_top hf_meas hf_cont ha hf_growth
    (subcriticalEmbeddingL μ Ω hΩ hp_top hq_top hsub u)).integrable_mul
      (memLp_value_subcritical Ω hΩ hq1.le hp_top hq_top hsub v)).congr
        ((coeFn_subcriticalEmbeddingL Ω hΩ hp_top hq_top hsub u).mono fun _ h ↦ by
          rw [Pi.mul_apply, h])

/-- The Fréchet derivative of `nemytskiiPotential μ Ω p f` at `u : W1p0 μ Ω p`. -/
noncomputable def nemytskiiDeriv (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)
    (hΩ : Bornology.IsBounded (Ω : Set E)) [Nontrivial E] {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    (hsub : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹) (f : E → ℝ → ℝ)
    (hf_meas : ∀ s : ℝ, AEStronglyMeasurable (fun x ↦ f x s) (μ.restrict Ω))
    (hf_cont : ∀ᵐ x ∂μ.restrict Ω, Continuous (f x))
    {a : E → ℝ} (ha : MemLp a (ENNReal.ofReal (q.toReal / (q.toReal - 1))) (μ.restrict Ω))
    {C : ℝ}
    (hf_growth : ∀ᵐ x ∂μ.restrict Ω, ∀ s : ℝ, |f x s| ≤ a x + C * |s| ^ (q.toReal - 1))
    (u : TauCeti.W1p0 μ Ω p) : StrongDual ℝ (TauCeti.W1p0 μ Ω p) :=
  have : Fact (1 ≤ q) := ⟨hq1.le⟩
  have := fact_one_le_conj_nemytskii hq1 hq_top
  let wu := subcriticalEmbeddingL μ Ω hΩ hp_top hq_top hsub u
  let F := (memLp_nemytskii_Lp Ω hq1 hq_top hf_meas hf_cont ha hf_growth wu).toLp _
  let hint := integrable_nemytskii_mul Ω hΩ hp_top hq1 hq_top hsub hf_meas hf_cont ha
    hf_growth u
  let T : TauCeti.W1p0 μ Ω p →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∫ x in Ω, f x (wVal u x) * wVal v x ∂μ
      map_add' := fun v w ↦ by
        rw [← integral_add (hint v) (hint w)]; exact integral_congr_ae
          ((value_add_ae Ω v w).mono fun _ h ↦ by dsimp only; rw [h, mul_add])
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]; exact integral_congr_ae
          ((value_smul_ae Ω c v).mono fun _ h ↦ by dsimp only; rw [h]; ring) }
  LinearMap.mkContinuous T (‖F‖ * subcriticalSobolevConst μ Ω p q) fun v ↦ by
    dsimp only [T]; rw [Real.norm_eq_abs]
    refine abs_integral_Lp_mul_value_le Ω hΩ hp_top hq1 hq_top hsub F ?_ v
    filter_upwards [coeFn_subcriticalEmbeddingL Ω hΩ hp_top hq_top hsub u, (memLp_nemytskii_Lp
      Ω hq1 hq_top hf_meas hf_cont ha hf_growth wu).coeFn_toLp] with _ h1 h2; rw [h2, h1]

section

variable [Nontrivial E] (Ω : Opens E) (hΩ : Bornology.IsBounded (Ω : Set E))
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (hq1 : 1 < q)
  (hq_top : q ≠ ∞) (hsub : p⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹) (f : E → ℝ → ℝ)
  (hf_meas : ∀ s : ℝ, AEStronglyMeasurable (fun x ↦ f x s) (μ.restrict Ω))
  (hf_cont : ∀ᵐ x ∂μ.restrict Ω, Continuous (f x))
  {a : E → ℝ} (ha : MemLp a (ENNReal.ofReal (q.toReal / (q.toReal - 1))) (μ.restrict Ω))
  {C : ℝ} (hC : 0 ≤ C)
  (hf_growth : ∀ᵐ x ∂μ.restrict Ω, ∀ s : ℝ, |f x s| ≤ a x + C * |s| ^ (q.toReal - 1))

omit hC in
/-- Evaluation formula for `nemytskiiDeriv`. -/
@[simp] theorem nemytskiiDeriv_apply (u v : TauCeti.W1p0 μ Ω p) :
    nemytskiiDeriv μ Ω hΩ hp_top hq1 hq_top hsub f hf_meas hf_cont ha hf_growth u v =
      ∫ x in Ω, f x (TauCeti.W1p.value (u : TauCeti.W1p μ Ω p) x) *
        TauCeti.W1p.value (v : TauCeti.W1p μ Ω p) x ∂μ := by
  rw [nemytskiiDeriv, LinearMap.mkContinuous_apply]; rfl

section

include hC

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E] hΩ hp_top
  hsub [μ.IsAddHaarMeasure] in
private theorem continuous_nemytskii_toLp_subcritical [Fact (1 ≤ q)] :
    have : Fact (1 ≤ ENNReal.ofReal (q.toReal / (q.toReal - 1))) :=
      fact_one_le_conj_nemytskii hq1 hq_top
    Continuous (fun w : Lp ℝ q (μ.restrict Ω) ↦
      (memLp_nemytskii_Lp Ω hq1 hq_top hf_meas hf_cont ha hf_growth w).toLp
        (fun x ↦ f x (w x))) := by
  have := fact_one_le_conj_nemytskii hq1 hq_top; have h1 := nemytskii_toReal_gt_one hq1 hq_top
  have hdiv : q.toReal / (ENNReal.ofReal (q.toReal / (q.toReal - 1))).toReal = q.toReal - 1 := by
    rw [ENNReal.toReal_ofReal (div_nonneg (by linarith) (by linarith))]; field_simp
  refine continuous_nemytskii_Lp hq_top ENNReal.ofReal_ne_top hf_cont ha hC
    (hf_growth.mono fun _ hgx s ↦ by rw [hdiv, Real.norm_eq_abs, Real.norm_eq_abs]; exact hgx s)
    (memLp_nemytskii_Lp Ω hq1 hq_top hf_meas hf_cont ha hf_growth)

private theorem tendsto_nemytskiiDeriv_of_tendsto_toLp [Fact (1 ≤ q)] {ι : Type*} {l : Filter ι}
    {u : ι → TauCeti.W1p0 μ Ω p} {u₀ : TauCeti.W1p0 μ Ω p}
    (hlim : Tendsto (fun i ↦ subcriticalEmbeddingL μ Ω hΩ hp_top hq_top hsub (u i)) l
      (𝓝 (subcriticalEmbeddingL μ Ω hΩ hp_top hq_top hsub u₀))) :
    Tendsto (fun i ↦ nemytskiiDeriv μ Ω hΩ hp_top hq1 hq_top hsub f hf_meas hf_cont ha
      hf_growth (u i)) l
      (𝓝 (nemytskiiDeriv μ Ω hΩ hp_top hq1 hq_top hsub f hf_meas hf_cont ha hf_growth u₀)) := by
  have := fact_one_le_conj_nemytskii hq1 hq_top
  have hNlim := (continuous_nemytskii_toLp_subcritical Ω hq1 hq_top f hf_meas hf_cont ha hC
    hf_growth).continuousAt.tendsto.comp hlim
  rw [tendsto_iff_norm_sub_tendsto_zero] at hNlim ⊢; let M_of (w : TauCeti.W1p0 μ Ω p) :=
    memLp_nemytskii_Lp Ω hq1 hq_top hf_meas hf_cont ha hf_growth
      (subcriticalEmbeddingL μ Ω hΩ hp_top hq_top hsub w)
  let F_of (w : TauCeti.W1p0 μ Ω p) := (M_of w).toLp _
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg (F_of (u i) - F_of u₀)) (subcriticalSobolevConst_nonneg μ Ω p q))
    fun v ↦ ?_) (by simpa [F_of] using hNlim.mul_const (subcriticalSobolevConst μ Ω p q))
  simp only [sub_apply, nemytskiiDeriv_apply]
  rw [← integral_sub (integrable_nemytskii_mul Ω hΩ hp_top hq1 hq_top hsub hf_meas hf_cont ha
      hf_growth (u i) v)
    (integrable_nemytskii_mul Ω hΩ hp_top hq1 hq_top hsub hf_meas hf_cont ha hf_growth u₀ v)]
  have hae : (fun x ↦ f x (wVal (u i) x) - f x (wVal u₀ x)) =ᵐ[μ.restrict Ω]
      ((F_of (u i) - F_of u₀ : Lp ℝ _ _) : E → ℝ) := by
    filter_upwards [coeFn_subcriticalEmbeddingL Ω hΩ hp_top hq_top hsub (u i),
      coeFn_subcriticalEmbeddingL Ω hΩ hp_top hq_top hsub u₀, (M_of (u i)).coeFn_toLp,
      (M_of u₀).coeFn_toLp, Lp.coeFn_sub (F_of (u i)) (F_of u₀)] with _ h1 h2 h3 h4 h5
    rw [h5, Pi.sub_apply, h3, h4, h1, h2]
  rw [show (fun x ↦ f x (wVal (u i) x) * wVal v x - f x (wVal u₀ x) * wVal v x) = fun x ↦
      (f x (wVal (u i) x) - f x (wVal u₀ x)) * wVal v x by funext _; ring, Real.norm_eq_abs]
  exact abs_integral_Lp_mul_value_le Ω hΩ hp_top hq1 hq_top hsub (F_of (u i) - F_of u₀) hae v

/-- Weak-to-strong continuity (complete continuity) of `nemytskiiDeriv`. -/
theorem tendsto_nemytskiiDeriv_of_tendsto_toWeakSpace {u : ℕ → TauCeti.W1p0 μ Ω p}
    {u₀ : TauCeti.W1p0 μ Ω p}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (TauCeti.W1p0 μ Ω p) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (TauCeti.W1p0 μ Ω p) u₀))) :
    Tendsto (fun n ↦ nemytskiiDeriv μ Ω hΩ hp_top hq1 hq_top hsub f hf_meas hf_cont ha
      hf_growth (u n)) atTop
      (𝓝 (nemytskiiDeriv μ Ω hΩ hp_top hq1 hq_top hsub f hf_meas hf_cont ha
        hf_growth u₀)) := by
  have : Fact (1 ≤ q) := ⟨hq1.le⟩
  exact tendsto_nemytskiiDeriv_of_tendsto_toLp Ω hΩ hp_top hq1 hq_top hsub f hf_meas hf_cont ha hC
    hf_growth
    (PaperLib.IsCompactOperator.tendsto_of_tendsto_toWeakSpace
      (isCompactOperator_subcriticalEmbeddingL Ω hΩ hp_top hq_top hsub) hw)

/-- Continuity of `nemytskiiDeriv` in the strong dual topology. -/
theorem continuous_nemytskiiDeriv :
    Continuous (nemytskiiDeriv μ Ω hΩ hp_top hq1 hq_top hsub f hf_meas hf_cont ha hf_growth) := by
  have : Fact (1 ≤ q) := ⟨hq1.le⟩
  exact continuous_iff_continuousAt.mpr fun _ ↦ tendsto_nemytskiiDeriv_of_tendsto_toLp Ω hΩ hp_top
    hq1 hq_top hsub f hf_meas hf_cont ha hC hf_growth
    (subcriticalEmbeddingL μ Ω hΩ hp_top hq_top hsub).continuous.continuousAt

/-- Fréchet differentiability of `nemytskiiPotential` on `W1p0 μ Ω p`. -/
theorem hasFDerivAt_nemytskiiPotential (u : TauCeti.W1p0 μ Ω p) :
    HasFDerivAt (nemytskiiPotential μ Ω p f)
      (nemytskiiDeriv μ Ω hΩ hp_top hq1 hq_top hsub f hf_meas hf_cont ha hf_growth u) u := by
  have : Fact (1 ≤ q) := ⟨hq1.le⟩
  have h1 := nemytskii_toReal_gt_one hq1 hq_top; have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have := fact_one_le_conj_nemytskii hq1 hq_top; have := holderTriple_nemytskii hq1 hq_top
  refine hasFDerivAt_of_hasDerivAt_add_smul ((continuous_nemytskiiDeriv Ω hΩ hp_top hq1 hq_top
    hsub f hf_meas hf_cont ha hC hf_growth).continuousAt (x := u)) fun h t₀ ↦ ?_
  let F : ℝ → E → ℝ := fun t x ↦ ∫ τ in (0 : ℝ)..(wVal u x + t * wVal h x), f x τ
  let F' : ℝ → E → ℝ := fun t x ↦ f x (wVal u x + t * wVal h x) * wVal h x
  have hvt (t : ℝ) : (wVal (u + t • h) : E → ℝ) =ᵐ[μ.restrict Ω] fun x ↦ wVal u x + t * wVal h x :=
    (value_add_ae Ω u (t • h)).trans ((value_smul_ae Ω t h).mono fun _ h2' ↦ by simp [h2'])
  have hF_eq (t : ℝ) : nemytskiiPotential μ Ω p f (u + t • h) = ∫ x in Ω, F t x ∂μ := by
    rw [nemytskiiPotential_def]
    exact integral_congr_ae ((hvt t).mono fun _ hx ↦ by dsimp only [F, wVal] at *; rw [hx])
  have hF'_eq : nemytskiiDeriv μ Ω hΩ hp_top hq1 hq_top hsub f hf_meas hf_cont ha hf_growth
      (u + t₀ • h) h = ∫ x in Ω, F' t₀ x ∂μ := by
    rw [nemytskiiDeriv_apply]
    exact integral_congr_ae ((hvt t₀).mono fun _ hx ↦ by dsimp only [F', wVal] at *; rw [hx])
  simp_rw [hF_eq]; rw [hF'_eq]
  have hu_mem := memLp_value_subcritical Ω hΩ hq1.le hp_top hq_top hsub u
  have hh_mem := memLp_value_subcritical Ω hΩ hq1.le hp_top hq_top hsub h
  have hlin := hu_mem.add (hh_mem.const_mul t₀)
  let bound : E → ℝ := fun x ↦
    (a x + C * (|wVal u x| + (|t₀| + 1) * |wVal h x|) ^ (q.toReal - 1)) * |wVal h x|
  have hF_meas (t : ℝ) : AEStronglyMeasurable (F t) (μ.restrict Ω) :=
    AEStronglyMeasurable.apply_of_forall_of_continuousAt
      (hu_mem.aestronglyMeasurable.add (hh_mem.aestronglyMeasurable.const_mul t))
      (aestronglyMeasurable_intervalIntegral_zero hf_meas hf_cont)
      (hf_cont.mono fun _ hfx ↦ (hasDerivAt_intervalIntegral_zero hfx _).continuousAt)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := bound)
    (Metric.ball_mem_nhds t₀ zero_lt_one) (Eventually.of_forall hF_meas) ?_ ?_ ?_ ?_ ?_).2
  · exact ((ha.integrable_mul hlin.norm).add ((hlin.integrable_norm_rpow hq0 hq_top).const_mul
      (C / q.toReal))).mono' (hF_meas t₀) (by
        filter_upwards [hf_cont, hf_growth] with _ hfx hgx
        exact (Real.norm_eq_abs _).symm ▸ abs_intervalIntegral_zero_le hfx h1 fun t _ ↦ hgx t)
  · exact (hlin.aestronglyMeasurable.apply_of_forall_of_continuousAt hf_meas
      (hf_cont.mono fun _ hfx ↦ hfx.continuousAt)).mul hh_mem.aestronglyMeasurable
  · filter_upwards [hf_growth] with x hgx t ht; rw [Metric.mem_ball, Real.dist_eq] at ht
    have htab : |t| ≤ |t₀| + 1 := by linarith [abs_sub_abs_le_abs_sub t t₀]
    dsimp only [F', bound]; rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_right ((hgx _).trans ?_) (abs_nonneg _)
    gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul]; gcongr)
  · exact ((ha.add ((memLp_rpow_sub_one_of_memLp hq1 hq_top (hu_mem.norm.add
      (hh_mem.norm.const_mul (|t₀| + 1)))).const_mul C)).integrable_mul hh_mem.norm).congr
        (Eventually.of_forall fun x ↦ by
          dsimp only [bound, wVal]; simp only [Pi.mul_apply, Pi.add_apply, Real.norm_eq_abs]
          rw [abs_of_nonneg (by positivity)])
  · filter_upwards [hf_cont] with x hfx t _
    have hg : HasDerivAt (fun s : ℝ ↦ wVal u x + s * wVal h x) (wVal h x) t := by
      simpa using ((hasDerivAt_id t).mul_const (wVal h x)).const_add (wVal u x)
    exact (hasDerivAt_intervalIntegral_zero hfx _).comp t hg

end

include hΩ hp_top hq1 hq_top hsub hf_meas hf_cont ha hC hf_growth in
/-- `C¹` Fréchet regularity of `nemytskiiPotential` on `W1p0 μ Ω p`. -/
theorem contDiff_nemytskiiPotential : ContDiff ℝ 1 (nemytskiiPotential μ Ω p f) := by
  have hd := hasFDerivAt_nemytskiiPotential Ω hΩ hp_top hq1 hq_top hsub f hf_meas hf_cont ha hC
    hf_growth
  rw [contDiff_one_iff_fderiv, show fderiv ℝ (nemytskiiPotential μ Ω p f) = nemytskiiDeriv μ Ω hΩ
      hp_top hq1 hq_top hsub f hf_meas hf_cont ha hf_growth from by ext u v; rw [(hd u).fderiv]]
  exact ⟨fun u ↦ (hd u).differentiableAt,
    continuous_nemytskiiDeriv Ω hΩ hp_top hq1 hq_top hsub f hf_meas hf_cont ha hC hf_growth⟩

end

end NemytskiiPotential

end PDE.Variational
