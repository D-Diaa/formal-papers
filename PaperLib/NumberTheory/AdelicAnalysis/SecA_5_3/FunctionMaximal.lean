module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_3.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_3.Measurability
import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_3.MeasureMaximal
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.Basic

/-!
# Hardy–Littlewood Maximal Theorems for Functions along D-Sequences

This module proves the local and global weak-type `(1, 1)` and strong-type `(p, p)` (`1 < p < ∞`)
Hardy–Littlewood maximal theorems for functions on locally compact groups equipped with a
D-sequence (Hewitt–Ross Vol. II, §44, Theorem 44.50).

All inequalities are proved with the exact Hewitt–Ross constants for both the supremum maximal
operator `dSeqSupMaximal` and the `limsup` maximal operator `dSeqMaximal`.

## Main declarations

- `MeasureTheory.IsBorelDSequence.measure_inter_lt_dSeqSupMaximal_le` and
  `MeasureTheory.IsBorelDSequence.measure_inter_lt_dSeqMaximal_le`: un-truncated local weak-type
  `(1, 1)` maximal inequalities.
- `MeasureTheory.IsBorelDSequence.measure_inter_lt_dSeqSupMaximal_le_truncated` and
  `MeasureTheory.IsBorelDSequence.measure_inter_lt_dSeqMaximal_le_truncated`: truncated local
  weak-type `(1, 1)` maximal inequalities with splitting parameter `0 < δ < 1`:
  `μ (B ∩ {x | α < M f x}) ≤ C / ((1 - δ) * α) * ∫⁻ x in (B * U 0) ∩ {δ * α < ‖f‖ₑ}, ‖f x‖ₑ ∂μ`.
- `MeasureTheory.IsBorelDSequence.setLIntegral_rpow_dSeqSupMaximal_le` and
  `MeasureTheory.IsBorelDSequence.setLIntegral_rpow_dSeqMaximal_le`: local strong-type `(p, p)`
  maximal inequalities with exact constant `C * p ^ (p + 1) / (p - 1) ^ p`.
- `MeasureTheory.IsBorelDSequence.measure_lt_dSeqSupMaximal_le`,
  `MeasureTheory.IsBorelDSequence.measure_lt_dSeqMaximal_le`,
  `MeasureTheory.IsBorelDSequence.measure_lt_dSeqMaximal_le_two_mul`,
  `MeasureTheory.IsBorelDSequence.measure_lt_dSeqMaximal_le_integral`: global weak-type `(1, 1)`
  maximal inequalities (in `lintegral`, doubled-constant, and Bochner-integral forms) and global
  a.e. finiteness for integrable functions.
- `MeasureTheory.IsBorelDSequence.lintegral_rpow_dSeqSupMaximal_le`,
  `MeasureTheory.IsBorelDSequence.lintegral_rpow_dSeqMaximal_le`,
  `MeasureTheory.IsBorelDSequence.memLp_toReal_dSeqSupMaximal`,
  `MeasureTheory.IsBorelDSequence.memLp_toReal_dSeqMaximal`,
  `MeasureTheory.IsBorelDSequence.integral_rpow_toReal_dSeqSupMaximal_le`,
  `MeasureTheory.IsBorelDSequence.integral_rpow_toReal_dSeqMaximal_le`: global strong-type
  `(p, p)` maximal inequalities in `lintegral`, `MemLp`, and real Bochner-integral forms with
  exact constant `C * p ^ (p + 1) / (p - 1) ^ p`.
-/

public section

noncomputable section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

namespace MeasureTheory

/-! ### Exact Marcinkiewicz constant identity -/

private lemma marcinkiewicz_constant_eq {p : ℝ} (hp : 1 < p) :
    p * ((p - 1) / p) ^ (1 - p) / (p - 1) * p = p ^ (p + 1) / (p - 1) ^ p := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  have h1 : ((p - 1) / p) ^ (1 - p) = (p - 1) ^ (1 - p) / p ^ (1 - p) :=
    Real.div_rpow hp1.le hp0.le (1 - p)
  rw [h1]
  have hden1 : p ^ (1 - p) ≠ 0 := (Real.rpow_pos_of_pos hp0 _).ne'
  have hden2 : (p - 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos hp1 _).ne'
  have hden3 : p - 1 ≠ 0 := hp1.ne'
  have hp1_pow : (p - 1) ^ (1 - p) * (p - 1) ^ p = p - 1 := by
    rw [← Real.rpow_add hp1]
    have hexp : (1 - p) + p = 1 := by ring
    rw [hexp, Real.rpow_one]
  have hcancel : p ^ (p + 1) * p ^ (1 - p) = p * p := by
    rw [← Real.rpow_add hp0]
    have hexp : (p + 1) + (1 - p) = (1 : ℝ) + 1 := by ring
    rw [hexp, Real.rpow_add hp0, Real.rpow_one]
  have hlhs : p * ((p - 1) ^ (1 - p) / p ^ (1 - p)) / (p - 1) * p =
      (p * p * (p - 1) ^ (1 - p)) / (p ^ (1 - p) * (p - 1)) := by
    field_simp
  rw [hlhs, div_eq_div_iff (mul_ne_zero hden1 hden3) hden2]
  calc
    p * p * (p - 1) ^ (1 - p) * (p - 1) ^ p
        = p * p * ((p - 1) ^ (1 - p) * (p - 1) ^ p) := by ring
    _ = p * p * (p - 1) := by rw [hp1_pow]
    _ = p ^ (p + 1) * p ^ (1 - p) * (p - 1) := by rw [hcancel]
    _ = p ^ (p + 1) * (p ^ (1 - p) * (p - 1)) := by ring

/-! ### Local Hardy–Littlewood maximal theorems -/

section LocalFunctionMaximal

variable {G E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  {μ : Measure G} [μ.IsMulLeftInvariant] {U : ℕ → Set G} {C : ℝ≥0} [ENorm E]

/-- Un-truncated local weak-type `(1, 1)` maximal inequality for `dSeqSupMaximal`:
`μ (B ∩ {x | α < dSeqSupMaximal μ U f x}) ≤ C / α * ∫⁻ x in B * U 0, ‖f x‖ₑ ∂μ`. -/
theorem IsBorelDSequence.measure_inter_lt_dSeqSupMaximal_le [SFinite μ]
    (hU : IsBorelDSequence μ U C) {B : Set G} (hBU : μ (B * U 0) ≠ ⊤)
    {f : G → E} {α : ℝ≥0∞} (hα0 : α ≠ 0) (hαtop : α ≠ ⊤) :
    μ (B ∩ {x | α < dSeqSupMaximal μ U f x}) ≤
      (C : ℝ≥0∞) / α * ∫⁻ x in B * U 0, ‖f x‖ₑ ∂μ := by
  let ν : Measure G := μ.withDensity (fun y ↦ ‖f y‖ₑ)
  have heq : dSeqSupMaximal μ U f = dSeqSupMaximalMeasure μ ν U := by
    ext x
    exact dSeqSupMaximal_eq_withDensity hU.measurableSet f x
  rw [heq]
  have hmain := hU.measure_inter_lt_dSeqSupMaximalMeasure_le_mul ν hBU hα0 hαtop
  refine hmain.trans_eq ?_
  rw [withDensity_apply' (fun y ↦ ‖f y‖ₑ) (B * U 0)]

/-- Un-truncated local weak-type `(1, 1)` maximal inequality for `dSeqMaximal`:
`μ (B ∩ {x | α < dSeqMaximal μ U f x}) ≤ C / α * ∫⁻ x in B * U 0, ‖f x‖ₑ ∂μ`. -/
theorem IsBorelDSequence.measure_inter_lt_dSeqMaximal_le [SFinite μ]
    (hU : IsBorelDSequence μ U C) {B : Set G} (hBU : μ (B * U 0) ≠ ⊤)
    {f : G → E} {α : ℝ≥0∞} (hα0 : α ≠ 0) (hαtop : α ≠ ⊤) :
    μ (B ∩ {x | α < dSeqMaximal μ U f x}) ≤
      (C : ℝ≥0∞) / α * ∫⁻ x in B * U 0, ‖f x‖ₑ ∂μ := by
  have hsub : B ∩ {x | α < dSeqMaximal μ U f x} ⊆ B ∩ {x | α < dSeqSupMaximal μ U f x} :=
    fun x ⟨hxB, (hxlt : α < dSeqMaximal μ U f x)⟩ ↦
      ⟨hxB, hxlt.trans_le (dSeqMaximal_le_sup μ U f x)⟩
  exact (measure_mono hsub).trans (hU.measure_inter_lt_dSeqSupMaximal_le hBU hα0 hαtop)

/-- **Truncated local weak-type `(1, 1)` maximal inequality for `dSeqSupMaximal`.**
For any `0 < δ < 1` and `0 < α`, splitting `‖f‖ₑ` at height `δ * α` gives
`μ (B ∩ {x | α < dSeqSupMaximal μ U f x}) ≤
  C / ((1 - δ) * α) * ∫⁻ x in (B * U 0) ∩ {δ * α < ‖f‖ₑ}, ‖f x‖ₑ ∂μ`. -/
theorem IsBorelDSequence.measure_inter_lt_dSeqSupMaximal_le_truncated [SFinite μ]
    (hU : IsBorelDSequence μ U C) {B : Set G} (hBU : μ (B * U 0) ≠ ⊤)
    {f : G → E} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ)
    {α δ : ℝ} (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ (B ∩ {x | ENNReal.ofReal α < dSeqSupMaximal μ U f x}) ≤
      (C : ℝ≥0∞) / ENNReal.ofReal ((1 - δ) * α) *
        ∫⁻ x in (B * U 0) ∩ {x | ENNReal.ofReal (δ * α) < ‖f x‖ₑ}, ‖f x‖ₑ ∂μ := by
  let t : ℝ≥0∞ := ENNReal.ofReal (δ * α)
  let s : ℝ≥0∞ := ENNReal.ofReal ((1 - δ) * α)
  let g : G → ℝ≥0∞ := {x | t < ‖f x‖ₑ}.indicator (fun x ↦ ‖f x‖ₑ)
  have hsum : s + t = ENNReal.ofReal α := by
    rw [← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
    congr 1
    ring
  have hsub : B ∩ {x | ENNReal.ofReal α < dSeqSupMaximal μ U f x} ⊆
      B ∩ {x | s < dSeqSupMaximal μ U g x} := by
    rintro x ⟨hxB, hxlt⟩
    refine ⟨hxB, ?_⟩
    have htr := hU.toIsDSequence.dSeqSupMaximal_le_truncation_add hf t x
    have hlt' : s + t < dSeqSupMaximal μ U g x + t := by
      rw [hsum]
      exact hxlt.trans_le htr
    exact (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).1 hlt'
  have hs0 : s ≠ 0 := (ENNReal.ofReal_pos.2 (by nlinarith)).ne'
  have hstop : s ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmain := hU.measure_inter_lt_dSeqSupMaximal_le (f := g) hBU hs0 hstop
  have hint_eq : (∫⁻ x in B * U 0, ‖g x‖ₑ ∂μ) =
      ∫⁻ x in (B * U 0) ∩ {x | t < ‖f x‖ₑ}, ‖f x‖ₑ ∂μ := by
    have hnull : NullMeasurableSet {x | t < ‖f x‖ₑ} μ :=
      nullMeasurableSet_lt aemeasurable_const hf
    have hnull_r : NullMeasurableSet {x | t < ‖f x‖ₑ} (μ.restrict (B * U 0)) :=
      hnull.mono_ac Measure.restrict_le_self.absolutelyContinuous
    simp only [eNorm_eq_self, g]
    rw [lintegral_indicator₀ hnull_r, Measure.restrict_restrict₀ hnull_r, Set.inter_comm]
  exact (measure_mono hsub).trans (by rwa [hint_eq] at hmain)

/-- **Truncated local weak-type `(1, 1)` maximal inequality for `dSeqMaximal`.**
For any `0 < δ < 1` and `0 < α`,
`μ (B ∩ {x | α < dSeqMaximal μ U f x}) ≤
  C / ((1 - δ) * α) * ∫⁻ x in (B * U 0) ∩ {δ * α < ‖f‖ₑ}, ‖f x‖ₑ ∂μ`. -/
theorem IsBorelDSequence.measure_inter_lt_dSeqMaximal_le_truncated [SFinite μ]
    (hU : IsBorelDSequence μ U C) {B : Set G} (hBU : μ (B * U 0) ≠ ⊤)
    {f : G → E} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ)
    {α δ : ℝ} (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ (B ∩ {x | ENNReal.ofReal α < dSeqMaximal μ U f x}) ≤
      (C : ℝ≥0∞) / ENNReal.ofReal ((1 - δ) * α) *
        ∫⁻ x in (B * U 0) ∩ {x | ENNReal.ofReal (δ * α) < ‖f x‖ₑ}, ‖f x‖ₑ ∂μ := by
  have hsub : B ∩ {x | ENNReal.ofReal α < dSeqMaximal μ U f x} ⊆
      B ∩ {x | ENNReal.ofReal α < dSeqSupMaximal μ U f x} :=
    fun x ⟨hxB, (hxlt : ENNReal.ofReal α < dSeqMaximal μ U f x)⟩ ↦
      ⟨hxB, hxlt.trans_le (dSeqMaximal_le_sup μ U f x)⟩
  exact (measure_mono hsub).trans
    (hU.measure_inter_lt_dSeqSupMaximal_le_truncated hBU hf hα hδ0 hδ1)

/-- **Local strong-type `(p, p)` Hardy–Littlewood maximal theorem for `dSeqSupMaximal`.**
For any `1 < p < ∞`, any set `B` with `μ (B * U 0) < ⊤`, and any function `f` whose extended
norm is `AEMeasurable`,
`∫⁻ x in B, (dSeqSupMaximal μ U f x) ^ p ∂μ ≤
  C * (p ^ (p + 1) / (p - 1) ^ p) * ∫⁻ x in B * U 0, ‖f x‖ₑ ^ p ∂μ`. -/
theorem IsBorelDSequence.setLIntegral_rpow_dSeqSupMaximal_le [MeasurableMul₂ G] [MeasurableInv G]
    [SFinite μ]
    (hU : IsBorelDSequence μ U C) {B : Set G} (hBU : μ (B * U 0) ≠ ⊤)
    {f : G → E} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x in B, dSeqSupMaximal μ U f x ^ p ∂μ ≤
      (C : ℝ≥0∞) * ENNReal.ofReal (p ^ (p + 1) / (p - 1) ^ p) *
        ∫⁻ x in B * U 0, ‖f x‖ₑ ^ p ∂μ := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  let δ : ℝ := (p - 1) / p
  have hδ0 : 0 < δ := div_pos hp1 hp0
  have hδ1 : δ < 1 := by
    rw [div_lt_one hp0]
    linarith
  have h1sub : 1 - δ = p⁻¹ := by
    dsimp only [δ]
    field_simp
    ring
  have hmeas_sup : Measurable (dSeqSupMaximal μ U f) :=
    measurable_dSeqSupMaximal hU.measurableSet hf
  have hdist : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t * (μ.restrict B) {x | ENNReal.ofReal t < dSeqSupMaximal μ U f x} ≤
        ((C : ℝ≥0∞) * ENNReal.ofReal p) *
          ∫⁻ x in {x | ENNReal.ofReal (δ * t) < ‖f x‖ₑ}, ‖f x‖ₑ ∂(μ.restrict (B * U 0)) := by
    intro t ht
    have hS : MeasurableSet {x | ENNReal.ofReal t < dSeqSupMaximal μ U f x} :=
      measurableSet_lt measurable_const hmeas_sup
    rw [Measure.restrict_apply hS, Set.inter_comm]
    have htr := hU.measure_inter_lt_dSeqSupMaximal_le_truncated hBU hf ht hδ0 hδ1
    have hnull : NullMeasurableSet {x | ENNReal.ofReal (δ * t) < ‖f x‖ₑ} μ :=
      nullMeasurableSet_lt aemeasurable_const hf
    have hnull_r : NullMeasurableSet {x | ENNReal.ofReal (δ * t) < ‖f x‖ₑ} (μ.restrict (B * U 0)) :=
      hnull.mono_ac Measure.restrict_le_self.absolutelyContinuous
    have hrestr : (μ.restrict (B * U 0)).restrict {x | ENNReal.ofReal (δ * t) < ‖f x‖ₑ} =
        μ.restrict ((B * U 0) ∩ {x | ENNReal.ofReal (δ * t) < ‖f x‖ₑ}) := by
      rw [Measure.restrict_restrict₀ hnull_r, Set.inter_comm]
    rw [hrestr]
    have hfac : ENNReal.ofReal t * ((C : ℝ≥0∞) / ENNReal.ofReal ((1 - δ) * t)) =
        (C : ℝ≥0∞) * ENNReal.ofReal p := by
      have hprod : ENNReal.ofReal ((1 - δ) * t) = ENNReal.ofReal (1 - δ) * ENNReal.ofReal t :=
        ENNReal.ofReal_mul (by linarith)
      rw [hprod, h1sub, ENNReal.ofReal_inv_of_pos hp0]
      have ht0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
      have htTop : ENNReal.ofReal t ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top))
          (Or.inl (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hp0).ne')), inv_inv]
      calc
        ENNReal.ofReal t * ((ENNReal.ofReal p * (ENNReal.ofReal t)⁻¹) * (C : ℝ≥0∞))
            = (ENNReal.ofReal t * (ENNReal.ofReal t)⁻¹) * ((C : ℝ≥0∞) * ENNReal.ofReal p) := by ring
        _ = (C : ℝ≥0∞) * ENNReal.ofReal p := by rw [ENNReal.mul_inv_cancel ht0 htTop, one_mul]
    calc
      ENNReal.ofReal t * μ (B ∩ {x | ENNReal.ofReal t < dSeqSupMaximal μ U f x})
          ≤ ENNReal.ofReal t * ((C : ℝ≥0∞) / ENNReal.ofReal ((1 - δ) * t) *
              ∫⁻ x in (B * U 0) ∩ {x | ENNReal.ofReal (δ * t) < ‖f x‖ₑ}, ‖f x‖ₑ ∂μ) :=
            mul_le_mul_right htr _
      _ = (ENNReal.ofReal t * ((C : ℝ≥0∞) / ENNReal.ofReal ((1 - δ) * t))) *
            ∫⁻ x in (B * U 0) ∩ {x | ENNReal.ofReal (δ * t) < ‖f x‖ₑ}, ‖f x‖ₑ ∂μ := by
            rw [mul_assoc]
      _ = ((C : ℝ≥0∞) * ENNReal.ofReal p) *
            ∫⁻ x in (B * U 0) ∩ {x | ENNReal.ofReal (δ * t) < ‖f x‖ₑ}, ‖f x‖ₑ ∂μ := by
            rw [hfac]
  have hmarc := TauCeti.lintegral_rpow_le_of_mul_meas_ofReal_lt_le
    (μ := μ.restrict (B * U 0)) (ν := μ.restrict B)
    (f := fun x ↦ ‖f x‖ₑ) (u := dSeqSupMaximal μ U f)
    hf.restrict hmeas_sup.aemeasurable hp hδ0 hdist
  have hconst_eq :
      ENNReal.ofReal (p * δ ^ (1 - p) / (p - 1)) * ((C : ℝ≥0∞) * ENNReal.ofReal p) =
        (C : ℝ≥0∞) * ENNReal.ofReal (p ^ (p + 1) / (p - 1) ^ p) := by
    have hnonneg : 0 ≤ p * δ ^ (1 - p) / (p - 1) := by positivity
    calc
      ENNReal.ofReal (p * δ ^ (1 - p) / (p - 1)) * ((C : ℝ≥0∞) * ENNReal.ofReal p)
          = (C : ℝ≥0∞) * (ENNReal.ofReal (p * δ ^ (1 - p) / (p - 1)) * ENNReal.ofReal p) := by ring
      _ = (C : ℝ≥0∞) * ENNReal.ofReal (p * δ ^ (1 - p) / (p - 1) * p) := by
            rw [← ENNReal.ofReal_mul hnonneg]
      _ = (C : ℝ≥0∞) * ENNReal.ofReal (p ^ (p + 1) / (p - 1) ^ p) := by
            rw [marcinkiewicz_constant_eq hp]
  rwa [hconst_eq] at hmarc

/-- **Local strong-type `(p, p)` Hardy–Littlewood maximal theorem for `dSeqMaximal`.**
For any `1 < p < ∞`, any set `B` with `μ (B * U 0) < ⊤`, and any function `f` whose extended
norm is `AEMeasurable`,
`∫⁻ x in B, (dSeqMaximal μ U f x) ^ p ∂μ ≤
  C * (p ^ (p + 1) / (p - 1) ^ p) * ∫⁻ x in B * U 0, ‖f x‖ₑ ^ p ∂μ`. -/
theorem IsBorelDSequence.setLIntegral_rpow_dSeqMaximal_le [MeasurableMul₂ G] [MeasurableInv G]
    [SFinite μ]
    (hU : IsBorelDSequence μ U C) {B : Set G} (hBU : μ (B * U 0) ≠ ⊤)
    {f : G → E} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x in B, dSeqMaximal μ U f x ^ p ∂μ ≤
      (C : ℝ≥0∞) * ENNReal.ofReal (p ^ (p + 1) / (p - 1) ^ p) *
        ∫⁻ x in B * U 0, ‖f x‖ₑ ^ p ∂μ := by
  have hp0 : (0 : ℝ) ≤ p := by linarith
  refine (lintegral_mono fun x ↦
    ENNReal.rpow_le_rpow (dSeqMaximal_le_sup μ U f x) hp0).trans ?_
  exact hU.setLIntegral_rpow_dSeqSupMaximal_le hBU hf hp

end LocalFunctionMaximal

/-! ### Global Hardy–Littlewood maximal theorems -/

section GlobalFunctionMaximal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ]
  {U : ℕ → Set G} {C : ℝ≥0}

/-- **Global weak-type `(1, 1)` Hardy–Littlewood maximal theorem for `dSeqSupMaximal`.**
When `closure (U 0)` is compact, for every `0 < α < ⊤`,
`μ {x | α < dSeqSupMaximal μ U f x} ≤ C / α * ∫⁻ x, ‖f x‖ₑ ∂μ`. -/
theorem IsBorelDSequence.measure_lt_dSeqSupMaximal_le
    (hU : IsBorelDSequence μ U C) (hK : IsCompact (closure (U 0)))
    {E : Type*} [ENorm E] (f : G → E) {α : ℝ≥0∞} (hα0 : α ≠ 0) (hαtop : α ≠ ⊤) :
    μ {x | α < dSeqSupMaximal μ U f x} ≤ (C : ℝ≥0∞) / α * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  let ν : Measure G := μ.withDensity (fun y ↦ ‖f y‖ₑ)
  have heq : dSeqSupMaximal μ U f = dSeqSupMaximalMeasure μ ν U := by
    ext x
    exact dSeqSupMaximal_eq_withDensity hU.measurableSet f x
  rw [heq]
  refine (hU.measure_lt_dSeqSupMaximalMeasure_le hK ν hα0 hαtop).trans_eq ?_
  rw [withDensity_apply (fun y ↦ ‖f y‖ₑ) MeasurableSet.univ, setLIntegral_univ]

/-- **Global weak-type `(1, 1)` Hardy–Littlewood maximal theorem for `dSeqMaximal`.**
When `closure (U 0)` is compact, for every `0 < α < ⊤`,
`μ {x | α < dSeqMaximal μ U f x} ≤ C / α * ∫⁻ x, ‖f x‖ₑ ∂μ`. -/
theorem IsBorelDSequence.measure_lt_dSeqMaximal_le
    (hU : IsBorelDSequence μ U C) (hK : IsCompact (closure (U 0)))
    {E : Type*} [ENorm E] (f : G → E) {α : ℝ≥0∞} (hα0 : α ≠ 0) (hαtop : α ≠ ⊤) :
    μ {x | α < dSeqMaximal μ U f x} ≤ (C : ℝ≥0∞) / α * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have hsub : {x | α < dSeqMaximal μ U f x} ⊆ {x | α < dSeqSupMaximal μ U f x} :=
    fun x (hx : α < dSeqMaximal μ U f x) ↦ hx.trans_le (dSeqMaximal_le_sup μ U f x)
  exact (measure_mono hsub).trans (hU.measure_lt_dSeqSupMaximal_le hK f hα0 hαtop)

/-- Global weak-type `(1, 1)` bound with doubled constant `2 * C / α`, matching the `δ = 1/2`
truncation form. -/
theorem IsBorelDSequence.measure_lt_dSeqMaximal_le_two_mul
    (hU : IsBorelDSequence μ U C) (hK : IsCompact (closure (U 0)))
    {E : Type*} [ENorm E] (f : G → E) {α : ℝ} (hα : 0 < α) :
    μ {x | ENNReal.ofReal α < dSeqMaximal μ U f x} ≤
      ENNReal.ofReal (2 * (C : ℝ) / α) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have hα0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 hα).ne'
  have hmain := hU.measure_lt_dSeqMaximal_le hK f hα0 ENNReal.ofReal_ne_top
  refine hmain.trans (mul_le_mul_left ?_ _)
  have hle : (C : ℝ≥0∞) / ENNReal.ofReal α ≤ ENNReal.ofReal (2 * (C : ℝ) / α) := by
    rw [ENNReal.ofReal_div_of_pos hα, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_coe_nnreal]
    refine ENNReal.div_le_div_right ?_ _
    have h12 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    simpa using mul_le_mul_left h12 (C : ℝ≥0∞)
  exact hle

/-- Bochner `L¹` form of the global weak-type `(1, 1)` Hardy–Littlewood maximal theorem for
integrable functions. -/
theorem IsBorelDSequence.measure_lt_dSeqMaximal_le_integral
    (hU : IsBorelDSequence μ U C) (hK : IsCompact (closure (U 0)))
    {E : Type*} [NormedAddCommGroup E] {f : G → E} (hf : Integrable f μ)
    {α : ℝ} (hα : 0 < α) :
    μ {x | ENNReal.ofReal α < dSeqMaximal μ U f x} ≤
      ENNReal.ofReal ((C : ℝ) / α * ∫ x, ‖f x‖ ∂μ) := by
  have hα0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 hα).ne'
  have hmain := hU.measure_lt_dSeqMaximal_le hK f hα0 ENNReal.ofReal_ne_top
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hf] at hmain
  refine hmain.trans_eq ?_
  rw [ENNReal.ofReal_mul (div_nonneg C.coe_nonneg hα.le), ENNReal.ofReal_div_of_pos hα,
    ENNReal.ofReal_coe_nnreal]

/-- Global almost-everywhere finiteness of `dSeqSupMaximal` for any function with finite `L¹`
lintegral when `closure (U 0)` is compact. -/
theorem IsBorelDSequence.ae_dSeqSupMaximal_lt_top
    (hU : IsBorelDSequence μ U C) (hK : IsCompact (closure (U 0)))
    {E : Type*} [ENorm E] {f : G → E} (hf : ∫⁻ x, ‖f x‖ₑ ∂μ ≠ ⊤) :
    ∀ᵐ x ∂μ, dSeqSupMaximal μ U f x < ⊤ := by
  rw [ae_iff]
  have hset : {x | ¬ dSeqSupMaximal μ U f x < ⊤} = {x | dSeqSupMaximal μ U f x = ⊤} := by
    ext x
    simp [not_lt, top_le_iff]
  rw [hset]
  have hle : ∀ n : ℕ,
      μ {x | dSeqSupMaximal μ U f x = ⊤} ≤
        ((C : ℝ≥0∞) * ∫⁻ x, ‖f x‖ₑ ∂μ) / ((n + 1 : ℕ) : ℝ≥0∞) := by
    intro n
    have hsub : {x | dSeqSupMaximal μ U f x = ⊤} ⊆
        {x | ((n + 1 : ℕ) : ℝ≥0∞) < dSeqSupMaximal μ U f x} := by
      intro x (hx : dSeqSupMaximal μ U f x = ⊤)
      change ((n + 1 : ℕ) : ℝ≥0∞) < dSeqSupMaximal μ U f x
      rw [hx]
      exact ENNReal.natCast_lt_top (n + 1)
    have hbound := hU.measure_lt_dSeqSupMaximal_le hK f
      (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)) (ENNReal.natCast_ne_top (n + 1))
    calc
      μ {x | dSeqSupMaximal μ U f x = ⊤}
          ≤ (C : ℝ≥0∞) / ((n + 1 : ℕ) : ℝ≥0∞) * ∫⁻ x, ‖f x‖ₑ ∂μ :=
            (measure_mono hsub).trans hbound
      _ = ((C : ℝ≥0∞) * ∫⁻ x, ‖f x‖ₑ ∂μ) / ((n + 1 : ℕ) : ℝ≥0∞) := by
            rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
            ring
  have htend :
      Tendsto (fun n : ℕ ↦ ((C : ℝ≥0∞) * ∫⁻ x, ‖f x‖ₑ ∂μ) / ((n + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 0) := by
    have hfin : (C : ℝ≥0∞) * ∫⁻ x, ‖f x‖ₑ ∂μ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top hf
    have hinv : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ≥0∞))⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simpa only [ENNReal.div_eq_inv_mul, mul_zero] using
      (ENNReal.Tendsto.const_mul hinv (Or.inr hfin)).congr fun n ↦ mul_comm _ _
  exact le_antisymm (ge_of_tendsto' htend hle) bot_le

/-- **Global strong-type `(p, p)` Hardy–Littlewood maximal theorem for `dSeqSupMaximal`.**
For any `1 < p < ∞`, any Borel D-sequence with `closure (U 0)` compact, and any function `f` whose
extended norm is `AEMeasurable`,
`∫⁻ x, (dSeqSupMaximal μ U f x) ^ p ∂μ ≤ C * (p ^ (p + 1) / (p - 1) ^ p) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ`. -/
theorem IsBorelDSequence.lintegral_rpow_dSeqSupMaximal_le [T2Space G]
    (hU : IsBorelDSequence μ U C) (hK : IsCompact (closure (U 0)))
    {E : Type*} [ENorm E] {f : G → E} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ)
    {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, dSeqSupMaximal μ U f x ^ p ∂μ ≤
      (C : ℝ≥0∞) * ENNReal.ofReal (p ^ (p + 1) / (p - 1) ^ p) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  let K : CompactExhaustion G := CompactExhaustion.choice G
  have hmeas_sup : Measurable (dSeqSupMaximal μ U f) :=
    measurable_dSeqSupMaximal hU.measurableSet hf
  have hmono : Monotone fun n : ℕ ↦ (K n).indicator (fun x ↦ dSeqSupMaximal μ U f x ^ p) := by
    intro m n hmn x
    exact Set.indicator_le_indicator_of_subset (K.subset hmn) (fun _ ↦ bot_le) x
  have hsup : (fun x ↦ dSeqSupMaximal μ U f x ^ p) =
      fun x ↦ ⨆ n : ℕ, (K n).indicator (fun y ↦ dSeqSupMaximal μ U f y ^ p) x := by
    ext x
    obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.1 (K.iUnion_eq ▸ Set.mem_univ x)
    refine le_antisymm ?_ (iSup_le fun n ↦ Set.indicator_le_self (K n) _ x)
    have hval : (K n₀).indicator (fun y ↦ dSeqSupMaximal μ U f y ^ p) x =
        dSeqSupMaximal μ U f x ^ p := Set.indicator_of_mem hn₀ _
    rw [← hval]
    exact le_iSup (fun n ↦ (K n).indicator (fun y ↦ dSeqSupMaximal μ U f y ^ p) x) n₀
  rw [hsup, lintegral_iSup
    (fun n ↦ (hmeas_sup.pow_const p).indicator (K.isCompact n).isClosed.measurableSet) hmono]
  refine iSup_le fun n ↦ ?_
  rw [lintegral_indicator (K.isCompact n).isClosed.measurableSet]
  have hcomp : IsCompact (K n * closure (U 0)) := (K.isCompact n).mul hK
  have hμfin : μ (K n * U 0) ≠ ⊤ :=
    ne_top_of_le_ne_top hcomp.measure_lt_top.ne
      (measure_mono (Set.mul_subset_mul_left subset_closure))
  have hloc := hU.setLIntegral_rpow_dSeqSupMaximal_le hμfin hf hp
  refine hloc.trans (mul_le_mul_right ?_ _)
  exact setLIntegral_le_lintegral (K n * U 0) _

/-- **Global strong-type `(p, p)` Hardy–Littlewood maximal theorem for `dSeqMaximal`.**
For any `1 < p < ∞`, any Borel D-sequence with `closure (U 0)` compact, and any function `f` whose
extended norm is `AEMeasurable`,
`∫⁻ x, (dSeqMaximal μ U f x) ^ p ∂μ ≤ C * (p ^ (p + 1) / (p - 1) ^ p) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ`. -/
theorem IsBorelDSequence.lintegral_rpow_dSeqMaximal_le [T2Space G]
    (hU : IsBorelDSequence μ U C) (hK : IsCompact (closure (U 0)))
    {E : Type*} [ENorm E] {f : G → E} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ)
    {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, dSeqMaximal μ U f x ^ p ∂μ ≤
      (C : ℝ≥0∞) * ENNReal.ofReal (p ^ (p + 1) / (p - 1) ^ p) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have hp0 : (0 : ℝ) ≤ p := by linarith
  refine (lintegral_mono fun x ↦
    ENNReal.rpow_le_rpow (dSeqMaximal_le_sup μ U f x) hp0).trans ?_
  exact hU.lintegral_rpow_dSeqSupMaximal_le hK hf hp

/-- `L^p` membership of `(dSeqSupMaximal μ U f ·).toReal` when `f ∈ L^p(μ)` for `1 < p < ∞`. -/
theorem IsBorelDSequence.memLp_toReal_dSeqSupMaximal [T2Space G]
    (hU : IsBorelDSequence μ U C) (hK : IsCompact (closure (U 0)))
    {E : Type*} [NormedAddCommGroup E] {f : G → E} {p : ℝ} (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    MemLp (fun x ↦ (dSeqSupMaximal μ U f x).toReal) (ENNReal.ofReal p) μ := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hp_neTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas_enorm : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ := hf.aestronglyMeasurable.eNorm
  have hmeas_sup : Measurable (dSeqSupMaximal μ U f) :=
    measurable_dSeqSupMaximal hU.measurableSet hmeas_enorm
  have hmeas_real : AEStronglyMeasurable (fun x ↦ (dSeqSupMaximal μ U f x).toReal) μ :=
    hmeas_sup.ennreal_toReal.aestronglyMeasurable
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne0 hp_neTop hmeas_real,
    ENNReal.toReal_ofReal hp0.le]
  have hf_fin : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ < ⊤ := by
    have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne0 hp_neTop
      hf.aestronglyMeasurable).1 hf.eLpNorm_lt_top
    rwa [ENNReal.toReal_ofReal hp0.le] at hlt
  have hbound := hU.lintegral_rpow_dSeqSupMaximal_le hK hmeas_enorm hp
  have hle : ∫⁻ x, ‖(dSeqSupMaximal μ U f x).toReal‖ₑ ^ p ∂μ ≤
      ∫⁻ x, dSeqSupMaximal μ U f x ^ p ∂μ := by
    refine lintegral_mono fun x ↦ ENNReal.rpow_le_rpow ?_ hp0.le
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have hrhs_lt : (C : ℝ≥0∞) * ENNReal.ofReal (p ^ (p + 1) / (p - 1) ^ p) *
      ∫⁻ x, ‖f x‖ₑ ^ p ∂μ < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top) hf_fin
  exact (hle.trans hbound).trans_lt hrhs_lt

/-- `L^p` membership of `(dSeqMaximal μ U f ·).toReal` when `f ∈ L^p(μ)` for `1 < p < ∞`. -/
theorem IsBorelDSequence.memLp_toReal_dSeqMaximal [T2Space G]
    (hU : IsBorelDSequence μ U C) (hK : IsCompact (closure (U 0)))
    {E : Type*} [NormedAddCommGroup E] {f : G → E} {p : ℝ} (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    MemLp (fun x ↦ (dSeqMaximal μ U f x).toReal) (ENNReal.ofReal p) μ := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hp_neTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas_enorm : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ := hf.aestronglyMeasurable.eNorm
  have hmeas_lim : Measurable (dSeqMaximal μ U f) :=
    measurable_dSeqMaximal hU.measurableSet hmeas_enorm
  have hmeas_real : AEStronglyMeasurable (fun x ↦ (dSeqMaximal μ U f x).toReal) μ :=
    hmeas_lim.ennreal_toReal.aestronglyMeasurable
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne0 hp_neTop hmeas_real,
    ENNReal.toReal_ofReal hp0.le]
  have hf_fin : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ < ⊤ := by
    have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne0 hp_neTop
      hf.aestronglyMeasurable).1 hf.eLpNorm_lt_top
    rwa [ENNReal.toReal_ofReal hp0.le] at hlt
  have hbound := hU.lintegral_rpow_dSeqMaximal_le hK hmeas_enorm hp
  have hle : ∫⁻ x, ‖(dSeqMaximal μ U f x).toReal‖ₑ ^ p ∂μ ≤
      ∫⁻ x, dSeqMaximal μ U f x ^ p ∂μ := by
    refine lintegral_mono fun x ↦ ENNReal.rpow_le_rpow ?_ hp0.le
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have hrhs_lt : (C : ℝ≥0∞) * ENNReal.ofReal (p ^ (p + 1) / (p - 1) ^ p) *
      ∫⁻ x, ‖f x‖ₑ ^ p ∂μ < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top) hf_fin
  exact (hle.trans hbound).trans_lt hrhs_lt

/-- Real Bochner-integral form of the global strong-type `(p, p)` Hardy–Littlewood maximal theorem
for `dSeqSupMaximal`:
`∫ x, ((dSeqSupMaximal μ U f x).toReal) ^ p ∂μ ≤
  C * (p ^ (p + 1) / (p - 1) ^ p) * ∫ x, ‖f x‖ ^ p ∂μ`. -/
theorem IsBorelDSequence.integral_rpow_toReal_dSeqSupMaximal_le [T2Space G]
    (hU : IsBorelDSequence μ U C) (hK : IsCompact (closure (U 0)))
    {E : Type*} [NormedAddCommGroup E] {f : G → E} {p : ℝ} (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    ∫ x, (dSeqSupMaximal μ U f x).toReal ^ p ∂μ ≤
      (C : ℝ) * (p ^ (p + 1) / (p - 1) ^ p) * ∫ x, ‖f x‖ ^ p ∂μ := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  have hmeas_enorm : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ := hf.aestronglyMeasurable.eNorm
  have hmeas_sup : Measurable (dSeqSupMaximal μ U f) :=
    measurable_dSeqSupMaximal hU.measurableSet hmeas_enorm
  have hlhs_eq : ∫ x, (dSeqSupMaximal μ U f x).toReal ^ p ∂μ =
      (∫⁻ x, ENNReal.ofReal ((dSeqSupMaximal μ U f x).toReal ^ p) ∂μ).toReal := by
    refine integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p) ?_
    exact (hmeas_sup.ennreal_toReal.pow_const p).aestronglyMeasurable
  have hrhs_eq : ∫ x, ‖f x‖ ^ p ∂μ = (∫⁻ x, ‖f x‖ₑ ^ p ∂μ).toReal := by
    have h1 : ∫ x, ‖f x‖ ^ p ∂μ = (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        (hf.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable
    rw [h1]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
  have hlhs_le : ∫⁻ x, ENNReal.ofReal ((dSeqSupMaximal μ U f x).toReal ^ p) ∂μ ≤
      ∫⁻ x, dSeqSupMaximal μ U f x ^ p ∂μ := by
    refine lintegral_mono fun x ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp0.le
  have hbound := hU.lintegral_rpow_dSeqSupMaximal_le hK hmeas_enorm hp
  have hf_ne_top : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≠ ⊤ := by
    have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
    have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne0 ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable).1 hf.eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal hp0.le] at hlt
    exact hlt.ne
  have hrhs_ne_top : (C : ℝ≥0∞) * ENNReal.ofReal (p ^ (p + 1) / (p - 1) ^ p) *
      ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hf_ne_top
  rw [hlhs_eq, hrhs_eq]
  have htoReal := ENNReal.toReal_mono hrhs_ne_top (hlhs_le.trans hbound)
  refine htoReal.trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (by positivity)]

/-- Real Bochner-integral form of the global strong-type `(p, p)` Hardy–Littlewood maximal theorem
for `dSeqMaximal`:
`∫ x, ((dSeqMaximal μ U f x).toReal) ^ p ∂μ ≤
  C * (p ^ (p + 1) / (p - 1) ^ p) * ∫ x, ‖f x‖ ^ p ∂μ`. -/
theorem IsBorelDSequence.integral_rpow_toReal_dSeqMaximal_le [T2Space G]
    (hU : IsBorelDSequence μ U C) (hK : IsCompact (closure (U 0)))
    {E : Type*} [NormedAddCommGroup E] {f : G → E} {p : ℝ} (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    ∫ x, (dSeqMaximal μ U f x).toReal ^ p ∂μ ≤
      (C : ℝ) * (p ^ (p + 1) / (p - 1) ^ p) * ∫ x, ‖f x‖ ^ p ∂μ := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  have hmeas_enorm : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ := hf.aestronglyMeasurable.eNorm
  have hmeas_lim : Measurable (dSeqMaximal μ U f) :=
    measurable_dSeqMaximal hU.measurableSet hmeas_enorm
  have hlhs_eq : ∫ x, (dSeqMaximal μ U f x).toReal ^ p ∂μ =
      (∫⁻ x, ENNReal.ofReal ((dSeqMaximal μ U f x).toReal ^ p) ∂μ).toReal := by
    refine integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p) ?_
    exact (hmeas_lim.ennreal_toReal.pow_const p).aestronglyMeasurable
  have hrhs_eq : ∫ x, ‖f x‖ ^ p ∂μ = (∫⁻ x, ‖f x‖ₑ ^ p ∂μ).toReal := by
    have h1 : ∫ x, ‖f x‖ ^ p ∂μ = (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        (hf.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable
    rw [h1]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
  have hlhs_le : ∫⁻ x, ENNReal.ofReal ((dSeqMaximal μ U f x).toReal ^ p) ∂μ ≤
      ∫⁻ x, dSeqMaximal μ U f x ^ p ∂μ := by
    refine lintegral_mono fun x ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp0.le
  have hbound := hU.lintegral_rpow_dSeqMaximal_le hK hmeas_enorm hp
  have hf_ne_top : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≠ ⊤ := by
    have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
    have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne0 ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable).1 hf.eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal hp0.le] at hlt
    exact hlt.ne
  have hrhs_ne_top : (C : ℝ≥0∞) * ENNReal.ofReal (p ^ (p + 1) / (p - 1) ^ p) *
      ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hf_ne_top
  rw [hlhs_eq, hrhs_eq]
  have htoReal := ENNReal.toReal_mono hrhs_ne_top (hlhs_le.trans hbound)
  refine htoReal.trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (by positivity)]

end GlobalFunctionMaximal

end MeasureTheory

end
