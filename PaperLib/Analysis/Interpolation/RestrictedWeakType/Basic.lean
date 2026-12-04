module

public import PaperLib.MeasureTheory.Function.LorentzSpace

import PaperLib.MeasureTheory.Function.CalderonNormability
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Restricted Weak-Type Operators, Bilinear Duality, and Dyadic Lorentz Upgrades

For measure spaces `(α, μ)` and `(β, ν)`, exponents `p, q : ℝ≥0∞`, and an operator
`T : (α → ℝ≥0∞) → β → ℝ≥0∞`, this module defines restricted weak type `(p, q)`
(`MeasureTheory.HasRestrictedWeakType`), establishes the bilinear indicator duality bridge,
proves the distribution-integral formula for `L^{p, r}`, and establishes the dyadic
`L^{p, r}(μ) → L^{q, ∞}(ν)` and `(∞, q)` bounded-input Lorentz upgrades for monotone, positively
subhomogeneous, countably subadditive operators.

## Main declarations

* Restricted weak-type predicate & bilinear indicator bridge: `MeasureTheory.HasRestrictedWeakType`,
  `hasRestrictedWeakType_def`, `hasRestrictedWeakType_top_right_iff`,
  `hasRestrictedWeakType_of_ne_top_iff`, `hasRestrictedWeakType_zero_op`,
  `HasRestrictedWeakType.mono_const`, `hasRestrictedWeakType_iff_eLorentzNorm_le`,
  `hasRestrictedWeakType_of_eLpNorm_le`, `hasRestrictedWeakType_of_bilinear_indicator`,
  `setLIntegral_indicator_le_of_hasRestrictedWeakType`.
* Distribution formula & dyadic Lorentz upgrades: `eLorentzNorm_rpow_eq_mul_lintegral_meas_lt`,
  `eLorentzNorm_one_right_eq_mul_lintegral_meas_lt`,
  `setLIntegral_le_eLorentzNorm_one_of_bilinear_indicator`,
  `eLorentzNorm_top_right_le_of_bilinear_indicator`,
  `eLorentzNorm_top_right_le_of_hasRestrictedWeakType_rpow`,
  `eLpNorm_top_le_eLorentzNorm_one_of_hasRestrictedWeakType`,
  `eLorentzNorm_top_right_le_of_hasRestrictedWeakType`,
  `eLorentzNorm_top_right_le_of_hasRestrictedWeakType_top_left`,
  `ae_eq_of_ae_eq_of_hasRestrictedWeakType`.
-/

@[expose] public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Restricted Weak-Type Predicate and Bilinear Indicator Bridge -/

section RestrictedWeakType

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- An operator `T : (α → ℝ≥0∞) → β → ℝ≥0∞` has **restricted weak type `(p, q)`** with constant
`C : ℝ≥0∞` from `(α, μ)` to `(β, ν)` if for every measurable set `E : Set α` with `μ E < ∞`:
* when `q = ∞`, `eLpNorm (T (E.indicator 1)) ∞ ν ≤ C * μ E ^ (1 / p.toReal)`;
* when `q ≠ ∞`, for every `t : ℝ≥0`,
  `(t : ℝ≥0∞) * ν {y | (t : ℝ≥0∞) < T (E.indicator 1) y} ^ (1 / q.toReal) ≤
    C * μ E ^ (1 / p.toReal)`. -/
def HasRestrictedWeakType (T : (α → ℝ≥0∞) → β → ℝ≥0∞) (μ : Measure α) (ν : Measure β)
    (p q C : ℝ≥0∞) : Prop :=
  ∀ E : Set α, MeasurableSet E → μ E < ∞ →
    if q = ∞ then eLpNorm (T (E.indicator 1)) ∞ ν ≤ C * μ E ^ (1 / p.toReal)
    else ∀ t : ℝ≥0,
      (t : ℝ≥0∞) * ν {y | (t : ℝ≥0∞) < T (E.indicator 1) y} ^ (1 / q.toReal) ≤
        C * μ E ^ (1 / p.toReal)

/-- Definitional unfolding of `MeasureTheory.HasRestrictedWeakType`. -/
theorem hasRestrictedWeakType_def (T : (α → ℝ≥0∞) → β → ℝ≥0∞) (μ : Measure α) (ν : Measure β)
    (p q C : ℝ≥0∞) :
    HasRestrictedWeakType T μ ν p q C ↔
      ∀ E : Set α, MeasurableSet E → μ E < ∞ →
        if q = ∞ then eLpNorm (T (E.indicator 1)) ∞ ν ≤ C * μ E ^ (1 / p.toReal)
        else ∀ t : ℝ≥0,
          (t : ℝ≥0∞) * ν {y | (t : ℝ≥0∞) < T (E.indicator 1) y} ^ (1 / q.toReal) ≤
            C * μ E ^ (1 / p.toReal) := Iff.rfl

/-- Characterization of `MeasureTheory.HasRestrictedWeakType` at target exponent `q = ∞`. -/
@[simp, grind =]
theorem hasRestrictedWeakType_top_right_iff {T : (α → ℝ≥0∞) → β → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} {p C : ℝ≥0∞} :
    HasRestrictedWeakType T μ ν p ∞ C ↔
      ∀ E : Set α, MeasurableSet E → μ E < ∞ →
        eLpNorm (T (E.indicator 1)) ∞ ν ≤ C * μ E ^ (1 / p.toReal) := by
  simp [HasRestrictedWeakType]

/-- Characterization of `MeasureTheory.HasRestrictedWeakType` for finite target exponent
`q ≠ ∞`. -/
theorem hasRestrictedWeakType_of_ne_top_iff {T : (α → ℝ≥0∞) → β → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} {p q C : ℝ≥0∞} (hq : q ≠ ∞) :
    HasRestrictedWeakType T μ ν p q C ↔
      ∀ E : Set α, MeasurableSet E → μ E < ∞ → ∀ t : ℝ≥0,
        (t : ℝ≥0∞) * ν {y | (t : ℝ≥0∞) < T (E.indicator 1) y} ^ (1 / q.toReal) ≤
          C * μ E ^ (1 / p.toReal) := by
  simp [HasRestrictedWeakType, hq]

/-- The zero operator satisfies `MeasureTheory.HasRestrictedWeakType` for every `q ≠ 0`. -/
@[simp]
theorem hasRestrictedWeakType_zero_op (μ : Measure α) (ν : Measure β) (p : ℝ≥0∞)
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (C : ℝ≥0∞) :
    HasRestrictedWeakType (0 : (α → ℝ≥0∞) → β → ℝ≥0∞) μ ν p q C := by
  intro E _ _
  split_ifs with hq
  · simp
  · intro t
    simp only [Pi.zero_apply, not_lt_zero, ofPred_false, measure_empty,
      ENNReal.zero_rpow_of_pos (one_div_pos.2 (ENNReal.toReal_pos hq0 hq)), mul_zero, zero_le]

/-- Monotonicity of `MeasureTheory.HasRestrictedWeakType` in the constant `C`. -/
theorem HasRestrictedWeakType.mono_const {T : (α → ℝ≥0∞) → β → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} {p q C C' : ℝ≥0∞}
    (h : HasRestrictedWeakType T μ ν p q C) (hC : C ≤ C') :
    HasRestrictedWeakType T μ ν p q C' := by
  intro E hE hμE
  have h0 := h E hE hμE
  split_ifs at h0 ⊢ with hq
  · exact h0.trans (mul_le_mul_left hC _)
  · exact fun t ↦ (h0 t).trans (mul_le_mul_left hC _)

/-- For `0 < q < ∞`, `HasRestrictedWeakType T μ ν p q C` is equivalent to the weak-`L^q` Lorentz
bound `eLorentzNorm (T (E.indicator 1)) q ∞ ν ≤ C * μ E ^ (1 / p.toReal)` on all finite-measure
measurable sets `E`. -/
theorem hasRestrictedWeakType_iff_eLorentzNorm_le {T : (α → ℝ≥0∞) → β → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} {p q C : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞) :
    HasRestrictedWeakType T μ ν p q C ↔
      ∀ E : Set α, MeasurableSet E → μ E < ∞ →
        eLorentzNorm (T (E.indicator 1)) q ∞ ν ≤ C * μ E ^ (1 / p.toReal) := by
  rw [hasRestrictedWeakType_of_ne_top_iff hqtop]
  refine forall_congr' fun E ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ hq0 hqtop ν, iSup₂_le_iff]
  simp only [mem_Ioi, eNorm_eq_self, ENNReal.toReal_inv, one_div]
  constructor
  · intro h t ht
    have hcoe : (t.toNNReal : ℝ≥0∞) = ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal t ht.le]
    have h' := h t.toNNReal
    rwa [hcoe] at h'
  · intro h t
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · simpa [ENNReal.ofReal_coe_nnreal] using h (t : ℝ) (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))

/-- Strong `(p, q)` indicator boundedness implies `HasRestrictedWeakType T μ ν p q C` for all
`p : ℝ≥0∞` and `q ≠ 0`. -/
theorem hasRestrictedWeakType_of_eLpNorm_le {T : (α → ℝ≥0∞) → β → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} {p q C : ℝ≥0∞} (hq0 : q ≠ 0)
    (h : ∀ E : Set α, MeasurableSet E → μ E < ∞ →
      eLpNorm (T (E.indicator 1)) q ν ≤ C * eLpNorm (E.indicator (1 : α → ℝ≥0∞)) p μ) :
    HasRestrictedWeakType T μ ν p q C := by
  have hind : ∀ E : Set α, MeasurableSet E →
      eLpNorm (E.indicator (1 : α → ℝ≥0∞)) p μ ≤ μ E ^ (1 / p.toReal) := fun E hE ↦ by
    simpa [Pi.one_def] using eLpNorm_indicator_const_le (c := (1 : ℝ≥0∞)) p hE.nullMeasurableSet
  rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [hasRestrictedWeakType_top_right_iff]
    exact fun E hE hμE ↦ (h E hE hμE).trans (mul_le_mul_right (hind E hE) C)
  · rw [hasRestrictedWeakType_iff_eLorentzNorm_le hq0 hqtop]
    intro E hE hμE
    have hbd := (h E hE hμE).trans (mul_le_mul_right (hind E hE) C)
    by_cases hmeas : AEStronglyMeasurable (T (E.indicator 1)) ν
    · exact ((eLorentzNorm_top_right_le_same _ q ν).trans_eq
        (eLorentzNorm_same_eq_eLpNorm hmeas q)).trans hbd
    · rw [eLpNorm_of_not_aestronglyMeasurable hmeas] at hbd
      exact le_top.trans hbd

private lemma essSup_le_of_forall_setLIntegral_le {ν : Measure β} [SigmaFinite ν] {g : β → ℝ≥0∞}
    (hg : AEMeasurable g ν) {M : ℝ≥0∞}
    (h : ∀ F : Set β, MeasurableSet F → ν F < ∞ → ∫⁻ y in F, g y ∂ν ≤ M * ν F) :
    eLpNorm g ∞ ν ≤ M := by
  rw [eLpNorm_exponent_top hg.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
  simp only [eNorm_eq_self]
  rw [essSup_congr_ae hg.ae_eq_mk]
  by_contra! hlt
  obtain ⟨c, hMc, hcg⟩ := exists_between hlt
  set A : Set β := {y | c < hg.mk g y}
  have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hg.measurable_mk
  have hA_pos : 0 < ν A := by
    by_contra! h0
    have hae : hg.mk g ≤ᵐ[ν] fun _ ↦ c :=
      (measure_eq_zero_iff_ae_notMem.1 (nonpos_iff_eq_zero.1 h0)).mono fun y hy ↦ not_lt.1 hy
    exact hcg.not_ge (essSup_le_of_ae_le c hae)
  have hU : A = ⋃ n : ℕ, A ∩ spanningSets ν n := by
    rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
  have hex : ∃ n : ℕ, 0 < ν (A ∩ spanningSets ν n) := by
    by_contra! hall
    refine hA_pos.ne' ?_
    rw [hU]
    exact measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.1 (hall n)
  obtain ⟨n, hn_pos⟩ := hex
  set F : Set β := A ∩ spanningSets ν n
  have hF_meas : MeasurableSet F := hA_meas.inter (measurableSet_spanningSets ν n)
  have hF_fin : ν F < ∞ :=
    (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top ν n)
  have hlow : c * ν F ≤ ∫⁻ y in F, g y ∂ν := by
    calc c * ν F = ∫⁻ _ in F, c ∂ν := (setLIntegral_const F c).symm
      _ ≤ ∫⁻ y in F, hg.mk g y ∂ν := setLIntegral_mono hg.measurable_mk fun y hy ↦ hy.1.le
      _ = ∫⁻ y in F, g y ∂ν := lintegral_congr_ae (ae_restrict_of_ae hg.ae_eq_mk.symm)
  exact hMc.not_ge
    ((ENNReal.mul_le_mul_iff_left hn_pos.ne' hF_fin.ne).1 (hlow.trans (h F hF_meas hF_fin)))

private lemma weakLp_le_of_forall_setLIntegral_le {ν : Measure β} [SigmaFinite ν] {g : β → ℝ≥0∞}
    (hg : AEMeasurable g ν) {q M : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞)
    (h : ∀ F : Set β, MeasurableSet F → ν F < ∞ →
      ∫⁻ y in F, g y ∂ν ≤ M * ν F ^ (1 - 1 / q.toReal)) (t : ℝ≥0) :
    (t : ℝ≥0∞) * ν {y | (t : ℝ≥0∞) < g y} ^ (1 / q.toReal) ≤ M := by
  rcases eq_or_ne t 0 with rfl | ht0; · simp
  rcases eq_or_ne M ∞ with rfl | hMtop; · exact le_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hqinv_pos : 0 < 1 / q.toReal := one_div_pos.2 hq_pos
  set A : Set β := {y | (t : ℝ≥0∞) < hg.mk g y}
  have hA_ae : {y | (t : ℝ≥0∞) < g y} =ᵐ[ν] A :=
    hg.ae_eq_mk.mono fun y hy ↦ by dsimp [A]; rw [hy]
  have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hg.measurable_mk
  have hA_eq : ν {y | (t : ℝ≥0∞) < g y} = ⨆ n : ℕ, ν (A ∩ spanningSets ν n) := by
    rw [measure_congr hA_ae]
    have hU : A = ⋃ n : ℕ, A ∩ spanningSets ν n := by
      rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
    conv_lhs => rw [hU]
    exact Monotone.measure_iUnion fun m n hmn ↦ inter_subset_inter_right A
      (monotone_spanningSets ν hmn)
  have hstep : ∀ n : ℕ, (t : ℝ≥0∞) * ν (A ∩ spanningSets ν n) ^ (1 / q.toReal) ≤ M := fun n ↦ by
    set F : Set β := A ∩ spanningSets ν n
    have hF_meas : MeasurableSet F := hA_meas.inter (measurableSet_spanningSets ν n)
    have hF_fin : ν F < ∞ :=
      (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top ν n)
    rcases eq_or_ne (ν F) 0 with hF0 | hF0
    · rw [hF0, ENNReal.zero_rpow_of_pos hqinv_pos, mul_zero]; exact zero_le
    have hlow : (t : ℝ≥0∞) * ν F ≤ ∫⁻ y in F, g y ∂ν := by
      calc (t : ℝ≥0∞) * ν F = ∫⁻ _ in F, (t : ℝ≥0∞) ∂ν := (setLIntegral_const F _).symm
        _ ≤ ∫⁻ y in F, hg.mk g y ∂ν := setLIntegral_mono hg.measurable_mk fun y hy ↦ hy.1.le
        _ = ∫⁻ y in F, g y ∂ν := lintegral_congr_ae (ae_restrict_of_ae hg.ae_eq_mk.symm)
    have h1 := mul_le_mul_left (hlow.trans (h F hF_meas hF_fin)) (ν F ^ (1 / q.toReal - 1))
    have h2 : (t : ℝ≥0∞) * ν F * ν F ^ (1 / q.toReal - 1) =
        (t : ℝ≥0∞) * ν F ^ (1 / q.toReal) := by
      rw [mul_assoc]
      conv_lhs => rhs; lhs; rw [← ENNReal.rpow_one (ν F)]
      rw [← ENNReal.rpow_add _ _ hF0 hF_fin.ne, add_sub_cancel]
    have h3 : M * ν F ^ (1 - 1 / q.toReal) * ν F ^ (1 / q.toReal - 1) = M := by
      rw [mul_assoc, ← ENNReal.rpow_add _ _ hF0 hF_fin.ne, sub_add_sub_cancel, sub_self,
        ENNReal.rpow_zero, mul_one]
    rwa [h2, h3] at h1
  have ht_pos : (0 : ℝ≥0∞) < (t : ℝ≥0∞) := mod_cast pos_iff_ne_zero.2 ht0
  have hsup_le : ν {y | (t : ℝ≥0∞) < g y} ≤ (M / (t : ℝ≥0∞)) ^ q.toReal := by
    rw [hA_eq]
    refine iSup_le fun n ↦ ?_
    have hn := (ENNReal.le_div_iff_mul_le (Or.inl ht_pos.ne') (Or.inl ENNReal.coe_ne_top)).2
      (mul_comm (t : ℝ≥0∞) _ ▸ hstep n)
    have hr := ENNReal.rpow_le_rpow hn hq_pos.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at hr
  calc (t : ℝ≥0∞) * ν {y | (t : ℝ≥0∞) < g y} ^ (1 / q.toReal)
      ≤ (t : ℝ≥0∞) * ((M / (t : ℝ≥0∞)) ^ q.toReal) ^ (1 / q.toReal) :=
        mul_le_mul_right (ENNReal.rpow_le_rpow hsup_le hqinv_pos.le) _
    _ = M := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one, mul_comm,
          ENNReal.div_mul_cancel ht_pos.ne' ENNReal.coe_ne_top]

/-- **Bilinear indicator criterion for restricted weak type.** On a `σ`-finite target space
`(β, ν)` with `q ≠ 0` (covering every `0 < q ≤ ∞`), if `T (E.indicator 1)` is `ν`-a.e. measurable
and `∫⁻ y in F, T (E.indicator 1) y ∂ν ≤ C * μ E ^ (1 / p.toReal) * ν F ^ (1 - 1 / q.toReal)`
holds for all measurable `E` (`μ E < ∞`) and `F` (`ν F < ∞`), then
`HasRestrictedWeakType T μ ν p q C`. -/
theorem hasRestrictedWeakType_of_bilinear_indicator {T : (α → ℝ≥0∞) → β → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} [SigmaFinite ν] {p q C : ℝ≥0∞} (hq0 : q ≠ 0)
    (hmeas : ∀ E : Set α, MeasurableSet E → μ E < ∞ → AEMeasurable (T (E.indicator 1)) ν)
    (hbil : ∀ E : Set α, MeasurableSet E → μ E < ∞ → ∀ F : Set β, MeasurableSet F → ν F < ∞ →
      ∫⁻ y in F, T (E.indicator 1) y ∂ν ≤
        C * μ E ^ (1 / p.toReal) * ν F ^ (1 - 1 / q.toReal)) :
    HasRestrictedWeakType T μ ν p q C := by
  intro E hE hμE
  split_ifs with hqtop
  · refine essSup_le_of_forall_setLIntegral_le (hmeas E hE hμE) fun F hF hνF ↦ ?_
    simpa [hqtop] using hbil E hE hμE F hF hνF
  · exact weakLp_le_of_forall_setLIntegral_le (hmeas E hE hμE) hq0 hqtop (hbil E hE hμE)

/-- **Dual bilinear indicator bound from restricted weak type (`1 < q ≤ ∞`).** If `1 < q` and
`HasRestrictedWeakType T μ ν p q C`, then for all measurable sets `E` (`μ E < ∞`) and `F`
with `AEMeasurable (T (E.indicator 1)) ν`, O'Neil's Lorentz–Hölder pairing yields
`∫⁻ y in F, T (E.indicator 1) y ∂ν ≤ K_q * C * μ E ^ (1 / p.toReal) * ν F ^ (1 - 1 / q.toReal)`
with `K_∞ = 1` and `K_q = q / (q - 1)` for `1 < q < ∞`. -/
theorem setLIntegral_indicator_le_of_hasRestrictedWeakType
    {T : (α → ℝ≥0∞) → β → ℝ≥0∞} {μ : Measure α} {ν : Measure β} {p q C : ℝ≥0∞} (hq1 : 1 < q)
    (hT : HasRestrictedWeakType T μ ν p q C)
    {E : Set α} (hE : MeasurableSet E) (hμE : μ E < ∞)
    (hg : AEMeasurable (T (E.indicator 1)) ν)
    {F : Set β} (hF : MeasurableSet F) :
    ∫⁻ y in F, T (E.indicator 1) y ∂ν ≤
      (if q = ∞ then 1 else ENNReal.ofReal (q.toReal / (q.toReal - 1))) * C *
        μ E ^ (1 / p.toReal) * ν F ^ (1 - 1 / q.toReal) := by
  rcases eq_or_ne (ν F) 0 with hF0 | hF0
  · simp [Measure.restrict_eq_zero.2 hF0]
  rcases eq_or_ne q ∞ with rfl | hqtop
  · simp only [↓reduceIte, one_mul, ENNReal.toReal_top, div_zero, sub_zero, ENNReal.rpow_one]
    have hbd := (hasRestrictedWeakType_top_right_iff.1 hT) E hE hμE
    rw [eLpNorm_exponent_top hg.aestronglyMeasurable] at hbd
    calc ∫⁻ y in F, T (E.indicator 1) y ∂ν
        ≤ ∫⁻ _ in F, eLpNormEssSup (T (E.indicator 1)) ν ∂ν :=
          lintegral_mono_ae (ae_restrict_of_ae (by
            simpa [eNorm_eq_self] using ae_le_eLpNormEssSup (f := T (E.indicator 1)) (μ := ν)))
      _ = eLpNormEssSup (T (E.indicator 1)) ν * ν F := setLIntegral_const F _
      _ ≤ C * μ E ^ (1 / p.toReal) * ν F := mul_le_mul_left hbd _
  · rw [ite_eq_right_iff.2 fun h ↦ (hqtop h).elim]
    have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
    have hq_real : 1 < q.toReal :=
      ENNReal.toReal_one ▸ (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hqtop).2 hq1
    have hconj : q.HolderConjugate q.conjExponent := ENNReal.HolderConjugate.conjExponent hq1.le
    have hq'0 : q.conjExponent ≠ 0 := hconj.symm.ne_zero
    have hq'top : q.conjExponent ≠ ∞ := hconj.symm.ne_top_iff_ne_one.2 hq1.ne'
    have hinv_eq : (q.conjExponent⁻¹).toReal = 1 - 1 / q.toReal := by
      have hs := congrArg ENNReal.toReal hconj.inv_add_inv_eq_one
      rw [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hq0) (ENNReal.inv_ne_top.2 hq'0),
        ENNReal.toReal_inv, ENNReal.toReal_one, ← one_div] at hs
      linarith
    have hq'_toReal : q.conjExponent.toReal = q.toReal / (q.toReal - 1) := by
      rw [ENNReal.toReal_inv] at hinv_eq
      have hsub : 0 < q.toReal - 1 := sub_pos.2 hq_real
      have h1 : (q.conjExponent.toReal)⁻¹ = (q.toReal - 1) / q.toReal := by
        rw [hinv_eq]; field_simp
      rw [← inv_inv q.conjExponent.toReal, h1, inv_div]
    have hF_meas : AEStronglyMeasurable (F.indicator fun _ : β ↦ (1 : ℝ≥0∞)) ν :=
      aestronglyMeasurable_const.indicator hF
    have hpair := lintegral_enorm_mul_le_eLorentzNorm_mul
      (p₁ := q) (p₂ := q.conjExponent) (q₁ := ∞) (q₂ := 1) hg.aestronglyMeasurable hF_meas
    have hlhs : ∫⁻ y in F, T (E.indicator 1) y ∂ν =
        ∫⁻ y, ‖T (E.indicator 1) y‖ₑ * ‖F.indicator (fun _ : β ↦ (1 : ℝ≥0∞)) y‖ₑ ∂ν := by
      rw [← lintegral_indicator hF]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ F <;> simp [hy]
    have hrhs1 := (hasRestrictedWeakType_iff_eLorentzNorm_le hq0 hqtop).1 hT E hE hμE
    have hrhs2 := eLorentzNorm_indicator F (1 : ℝ≥0∞) hq'0 hq'top one_ne_zero ENNReal.one_ne_top ν
    simp only [ENNReal.toReal_one, div_one, inv_one, ENNReal.rpow_one, eNorm_eq_self,
      mul_one, hinv_eq, hq'_toReal] at hrhs2
    rw [hlhs]
    refine hpair.trans ((mul_le_mul hrhs1 hrhs2.le zero_le zero_le).trans_eq ?_)
    ring

end RestrictedWeakType

/-! ### 2. Distribution Formula and Dyadic Lorentz `L^{p, r} → L^{q, ∞}` Upgrade -/

section LorentzUpgrade

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **General distribution-integral formula for `L^{p, r}`.** For `0 < p < ∞`, `0 < r < ∞`, and
any function `f : α → E`,
`eLorentzNorm f p r μ ^ r = p * ∫⁻ t in Ioi 0, t ^ (r - 1) * μ {ofReal t < ‖f ·‖ₑ} ^ (r / p)`. -/
theorem eLorentzNorm_rpow_eq_mul_lintegral_meas_lt {E : Type*} [ENorm E]
    (f : α → E) {p r : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hr0 : r ≠ 0) (hrtop : r ≠ ∞)
    (μ : Measure α) :
    eLorentzNorm f p r μ ^ r.toReal =
      ENNReal.ofReal p.toReal *
        ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (r.toReal - 1)) *
            μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (r.toReal / p.toReal) := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hr : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
  have hrp : 0 < r.toReal / p.toReal := div_pos hr hp
  have hrinv : (r⁻¹).toReal = r.toReal⁻¹ := ENNReal.toReal_inv r
  rw [eLorentzNorm_eq_lintegral_rpow f hp0 hr0 hrtop μ, ← ENNReal.rpow_mul, hrinv,
    inv_mul_cancel₀ hr.ne', ENNReal.rpow_one]
  set R : ℝ → ℝ≥0∞ := μ.decreasingRearrangement (‖f ·‖ₑ)
  have hR_meas : Measurable R := μ.measurable_decreasingRearrangement _
  set K : ℝ → ℝ → ℝ≥0∞ := fun s t ↦
    {t : ℝ | ENNReal.ofReal t < R s}.indicator
      (fun t ↦ ENNReal.ofReal (s ^ (r.toReal / p.toReal - 1)) *
        ENNReal.ofReal (r.toReal * t ^ (r.toReal - 1))) t
  have hK_meas : Measurable (Function.uncurry K) := by
    have heq : Function.uncurry K = fun z : ℝ × ℝ ↦
        {z : ℝ × ℝ | ENNReal.ofReal z.2 < R z.1}.indicator
          (fun z ↦ ENNReal.ofReal (z.1 ^ (r.toReal / p.toReal - 1)) *
            ENNReal.ofReal (r.toReal * z.2 ^ (r.toReal - 1))) z := by
      ext ⟨s, t⟩; by_cases h : ENNReal.ofReal t < R s <;> simp [K, h]
    rw [heq]
    exact (((measurable_fst.pow_const _).ennreal_ofReal).mul
      (((measurable_snd.pow_const _).const_mul _).ennreal_ofReal)).indicator
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        (hR_meas.comp measurable_fst))
  have hstep1 : ∫⁻ s in Ioi (0 : ℝ),
      (ENNReal.ofReal s ^ (p⁻¹).toReal * R s) ^ r.toReal * (ENNReal.ofReal s)⁻¹ =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), K s t :=
    setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
      have hs_pow : (ENNReal.ofReal s ^ (p⁻¹).toReal) ^ r.toReal * (ENNReal.ofReal s)⁻¹ =
          ENNReal.ofReal (s ^ (r.toReal / p.toReal - 1)) := by
        rw [← ENNReal.rpow_mul, ENNReal.toReal_inv, inv_mul_eq_div,
          ENNReal.ofReal_rpow_of_pos hs, ← ENNReal.ofReal_inv_of_pos hs,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_neg_one,
          ← Real.rpow_add hs, sub_eq_add_neg]
      have hRs : R s ^ r.toReal = ∫⁻ t in Ioi (0 : ℝ),
          {t : ℝ | ENNReal.ofReal t < R s}.indicator
            (fun t ↦ ENNReal.ofReal (r.toReal * t ^ (r.toReal - 1))) t := by
        have hint := TauCeti.lintegral_indicator_ofReal_rpow_Ioi
          (s := r.toReal - 1) (by linarith) one_pos (R s)
        simp only [sub_add_cancel, Real.one_rpow, one_mul, one_div] at hint
        have hmul := congrArg (ENNReal.ofReal r.toReal * ·) hint
        rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne',
          ENNReal.ofReal_one, one_mul, ← lintegral_const_mul _ (by
            exact (by fun_prop : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (r.toReal - 1)))
              |>.indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const))] at hmul
        refine hmul.symm.trans (setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_)
        by_cases htr : ENNReal.ofReal t < R s
        · simp [htr, ENNReal.ofReal_mul hr.le]
        · simp [htr]
      calc (ENNReal.ofReal s ^ (p⁻¹).toReal * R s) ^ r.toReal * (ENNReal.ofReal s)⁻¹
          = ((ENNReal.ofReal s ^ (p⁻¹).toReal) ^ r.toReal * (ENNReal.ofReal s)⁻¹) *
              R s ^ r.toReal := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le]; ring
        _ = ENNReal.ofReal (s ^ (r.toReal / p.toReal - 1)) * ∫⁻ t in Ioi (0 : ℝ),
              {t : ℝ | ENNReal.ofReal t < R s}.indicator
                (fun t ↦ ENNReal.ofReal (r.toReal * t ^ (r.toReal - 1))) t := by
            rw [hs_pow, hRs]
        _ = _ := by
            rw [← lintegral_const_mul _
              ((by fun_prop : Measurable fun t : ℝ ↦
                  ENNReal.ofReal (r.toReal * t ^ (r.toReal - 1))).indicator
                (measurableSet_lt ENNReal.measurable_ofReal measurable_const))]
            exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
              by_cases ht : ENNReal.ofReal t < R s <;> simp [K, ht]
  rw [hstep1]
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := volume.restrict (Ioi (0 : ℝ))) hK_meas.aemeasurable
  rw [hswap]
  have hinner : ∀ t ∈ Ioi (0 : ℝ), (∫⁻ s in Ioi (0 : ℝ), K s t) =
      ENNReal.ofReal p.toReal * (ENNReal.ofReal (t ^ (r.toReal - 1)) *
        μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (r.toReal / p.toReal)) := by
    intro t _
    have hcongr : ∫⁻ s in Ioi (0 : ℝ), K s t =
        ENNReal.ofReal (r.toReal * t ^ (r.toReal - 1)) *
          ∫⁻ s in Ioi (0 : ℝ),
            {s : ℝ | ENNReal.ofReal (1 * s) < μ {x | ENNReal.ofReal t < ‖f x‖ₑ}}.indicator
              (fun s ↦ ENNReal.ofReal (s ^ (r.toReal / p.toReal - 1))) s := by
      rw [← lintegral_const_mul _
        ((by fun_prop : Measurable fun s : ℝ ↦
            ENNReal.ofReal (s ^ (r.toReal / p.toReal - 1))).indicator
          (measurableSet_lt (by fun_prop) measurable_const))]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      simp only [K, one_mul, indicator_apply, mem_ofPred_eq, R, μ.lt_decreasingRearrangement_iff]
      split_ifs <;> ring
    rw [hcongr, TauCeti.lintegral_indicator_ofReal_rpow_Ioi (by linarith) one_pos]
    simp only [sub_add_cancel, Real.one_rpow, one_div]
    have hcoeff : ENNReal.ofReal (r.toReal * t ^ (r.toReal - 1)) *
        ENNReal.ofReal (r.toReal / p.toReal)⁻¹ =
        ENNReal.ofReal p.toReal * ENNReal.ofReal (t ^ (r.toReal - 1)) := by
      rw [ENNReal.ofReal_mul hr.le, mul_right_comm, ← ENNReal.ofReal_mul hr.le]
      congr 2; field_simp
    calc ENNReal.ofReal (r.toReal * t ^ (r.toReal - 1)) *
          (ENNReal.ofReal (r.toReal / p.toReal)⁻¹ *
            μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (r.toReal / p.toReal))
        = (ENNReal.ofReal (r.toReal * t ^ (r.toReal - 1)) *
            ENNReal.ofReal (r.toReal / p.toReal)⁻¹) *
            μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (r.toReal / p.toReal) := by ring
      _ = _ := by rw [hcoeff]; ring
  have hmeas_dist : Measurable fun t : ℝ ↦
      ENNReal.ofReal (t ^ (r.toReal - 1)) *
        μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (r.toReal / p.toReal) :=
    ((measurable_id.pow_const _).ennreal_ofReal).mul
      ((Antitone.measurable fun t₁ t₂ ht ↦
        measure_mono fun x hx ↦ (ENNReal.ofReal_le_ofReal ht).trans_lt hx).pow_const _)
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner, lintegral_const_mul _ hmeas_dist]

/-- **Distribution-integral formula for `L^{p, 1}`.** For `0 < p < ∞` and any `f : α → E`,
`eLorentzNorm f p 1 μ = ENNReal.ofReal p.toReal * ∫⁻ t in Ioi 0, μ {ofReal t < ‖f ·‖ₑ} ^ (1/p)`. -/
theorem eLorentzNorm_one_right_eq_mul_lintegral_meas_lt {E : Type*} [ENorm E]
    (f : α → E) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (μ : Measure α) :
    eLorentzNorm f p 1 μ =
      ENNReal.ofReal p.toReal *
        ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (1 / p.toReal) := by
  simpa using
    eLorentzNorm_rpow_eq_mul_lintegral_meas_lt f hp0 hptop one_ne_zero ENNReal.one_ne_top μ

private def dyadicSet (f : α → ℝ≥0∞) (k : ℤ) : Set α :=
  {x | ENNReal.ofReal ((2 : ℝ) ^ k) < f x}

private lemma measurableSet_dyadicSet {f : α → ℝ≥0∞} (hf : Measurable f) (k : ℤ) :
    MeasurableSet (dyadicSet f k) :=
  measurableSet_lt measurable_const hf

private lemma exists_zpow_two_lt_and_le {r : ℝ} (hr : 0 < r) :
    (2 : ℝ) ^ (⌈Real.logb 2 r⌉ - 1) < r ∧ r ≤ (2 : ℝ) ^ ⌈Real.logb 2 r⌉ := by
  have hlog : (2 : ℝ) ^ Real.logb 2 r = r := Real.rpow_logb two_pos (by norm_num) hr
  constructor
  · have hlt : ((⌈Real.logb 2 r⌉ - 1 : ℤ) : ℝ) < Real.logb 2 r := by
      push_cast; linarith [Int.ceil_lt_add_one (Real.logb 2 r)]
    calc (2 : ℝ) ^ (⌈Real.logb 2 r⌉ - 1)
        = (2 : ℝ) ^ ((⌈Real.logb 2 r⌉ - 1 : ℤ) : ℝ) := (Real.rpow_intCast 2 _).symm
      _ < (2 : ℝ) ^ Real.logb 2 r := (Real.rpow_lt_rpow_left_iff one_lt_two).2 hlt
      _ = r := hlog
  · calc r = (2 : ℝ) ^ Real.logb 2 r := hlog.symm
      _ ≤ (2 : ℝ) ^ (⌈Real.logb 2 r⌉ : ℝ) :=
        (Real.rpow_le_rpow_left_iff one_lt_two).2 (Int.le_ceil _)
      _ = (2 : ℝ) ^ ⌈Real.logb 2 r⌉ := Real.rpow_intCast 2 _

omit [MeasurableSpace α] in
private lemma le_tsum_dyadicSet (f : α → ℝ≥0∞) (x : α) :
    f x ≤ ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) * (dyadicSet f k).indicator 1 x := by
  rcases eq_or_ne (f x) 0 with h0 | h0; · simp [h0]
  rcases eq_or_ne (f x) ∞ with htop | htop
  · rw [htop, ← ENNReal.iSup_natCast]
    refine iSup_le fun n : ℕ ↦ ?_
    have hmem : x ∈ dyadicSet f (n : ℤ) := by simp [dyadicSet, htop]
    have hnat : (n : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ ((n : ℤ) + 1)) := by
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (n : ℝ) ≤ (2 : ℝ) ^ n := mod_cast Nat.lt_two_pow_self.le
        _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ one_le_two (Nat.le_succ n)
        _ = (2 : ℝ) ^ ((n : ℤ) + 1) := by norm_cast
    exact hnat.trans ((by simp [hmem] : ENNReal.ofReal ((2 : ℝ) ^ ((n : ℤ) + 1)) =
      ENNReal.ofReal ((2 : ℝ) ^ ((n : ℤ) + 1)) * (dyadicSet f (n : ℤ)).indicator 1 x).trans_le
        (le_tsum (fun k : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) *
          (dyadicSet f k).indicator 1 x) (n : ℤ)))
  · set r : ℝ := (f x).toReal
    have hr : 0 < r := ENNReal.toReal_pos h0 htop
    have hfx : f x = ENNReal.ofReal r := (ENNReal.ofReal_toReal htop).symm
    obtain ⟨hlt, hle⟩ := exists_zpow_two_lt_and_le hr
    set k : ℤ := ⌈Real.logb 2 r⌉ - 1
    have hmem : x ∈ dyadicSet f k := by
      simp [dyadicSet, hfx, ENNReal.ofReal_lt_ofReal_iff hr, hlt]
    calc f x = ENNReal.ofReal r := hfx
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) :=
        ENNReal.ofReal_le_ofReal (by rwa [sub_add_cancel])
      _ = ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) * (dyadicSet f k).indicator 1 x := by simp [hmem]
      _ ≤ _ := le_tsum (fun j : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ (j + 1)) *
          (dyadicSet f j).indicator 1 x) k

private lemma tsum_dyadic_rpow_meas_rpow_le (μ : Measure α) (f : α → ℝ≥0∞)
    {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ r) * μ (dyadicSet f k) ^ s ≤
      ENNReal.ofReal ((4 : ℝ) ^ r * r / ((2 : ℝ) ^ r - 1)) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (r - 1)) *
          μ {x | ENNReal.ofReal t < f x} ^ s := by
  have h2r_gt : (1 : ℝ) < (2 : ℝ) ^ r := Real.one_lt_rpow one_lt_two hr
  have hdenom : 0 < (2 : ℝ) ^ r - 1 := sub_pos.2 h2r_gt
  have hconst_nn : 0 ≤ (4 : ℝ) ^ r * r / ((2 : ℝ) ^ r - 1) := by positivity
  set g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (r - 1)) * μ {x | ENNReal.ofReal t < f x} ^ s
  have hg_meas : Measurable g :=
    ((measurable_id.pow_const _).ennreal_ofReal).mul
      ((Antitone.measurable fun t₁ t₂ ht ↦
        measure_mono fun x hx ↦ (ENNReal.ofReal_le_ofReal ht).trans_lt hx).pow_const s)
  set S : ℤ → Set ℝ := fun k ↦ Ioc ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k)
  have hS_meas : ∀ k, MeasurableSet (S k) := fun _ ↦ measurableSet_Ioc
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_iff]
    rintro t ⟨hti, htj⟩
    rcases hij.lt_or_gt with hlt | hgt
    · exact (hti.2.trans (zpow_le_zpow_right₀ one_le_two (by omega))).not_gt htj.1
    · exact (htj.2.trans (zpow_le_zpow_right₀ one_le_two (by omega))).not_gt hti.1
  have hS_sub : (⋃ k : ℤ, S k) ⊆ Ioi (0 : ℝ) := by
    rintro t ht; obtain ⟨k, hk⟩ := mem_iUnion.1 ht
    exact (zpow_pos two_pos (k - 1)).trans hk.1
  have hterm : ∀ k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ r) * μ (dyadicSet f k) ^ s ≤
      ENNReal.ofReal ((4 : ℝ) ^ r * r / ((2 : ℝ) ^ r - 1)) * ∫⁻ t in S k, g t := fun k ↦ by
    set a : ℝ := (2 : ℝ) ^ (k - 1)
    have ha : 0 < a := zpow_pos two_pos (k - 1)
    have h2k : (2 : ℝ) ^ k = 2 * a := by
      conv_lhs => rw [show k = k - 1 + 1 by ring, zpow_add_one₀ two_ne_zero, mul_comm]
    have h2k1 : (2 : ℝ) ^ (k + 1) = 4 * a := by
      conv_lhs => rw [show k + 1 = k - 1 + 2 by ring, zpow_add₀ two_ne_zero]
      dsimp [a]; norm_num; ring
    have hint_t : ∫⁻ t in S k, ENNReal.ofReal (t ^ (r - 1)) =
        ENNReal.ofReal (a ^ r * ((2 : ℝ) ^ r - 1) / r) := by
      have h1 : ∫⁻ t in Ioc (0 : ℝ) a, ENNReal.ofReal (t ^ (r - 1)) =
          ENNReal.ofReal (a ^ r / r) := by
        rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm,
          TauCeti.lintegral_ofReal_rpow_Ioo (s := r - 1) (by linarith) ha.le]
        simp
      have h2 : ∫⁻ t in Ioc (0 : ℝ) (2 * a), ENNReal.ofReal (t ^ (r - 1)) =
          ENNReal.ofReal ((2 * a) ^ r / r) := by
        rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm,
          TauCeti.lintegral_ofReal_rpow_Ioo (s := r - 1) (by linarith) (by positivity)]
        simp
      have hsplit : Ioc (0 : ℝ) (2 * a) = Ioc 0 a ∪ Ioc a (2 * a) :=
        (Ioc_union_Ioc_eq_Ioc ha.le (by linarith)).symm
      have hdisj : Disjoint (Ioc (0 : ℝ) a) (Ioc a (2 * a)) :=
        Set.disjoint_left.2 fun _ hx hy ↦ hx.2.not_gt hy.1
      have hadd : (∫⁻ t in Ioc (0 : ℝ) a, ENNReal.ofReal (t ^ (r - 1))) +
          (∫⁻ t in Ioc a (2 * a), ENNReal.ofReal (t ^ (r - 1))) =
          ∫⁻ t in Ioc (0 : ℝ) (2 * a), ENNReal.ofReal (t ^ (r - 1)) := by
        rw [hsplit, lintegral_union measurableSet_Ioc hdisj]
      rw [h1, h2, add_comm] at hadd
      have hval := ENNReal.eq_sub_of_add_eq' ENNReal.ofReal_ne_top hadd
      rw [show S k = Ioc a (2 * a) by simp [S, a, h2k], hval,
        ← ENNReal.ofReal_sub _ (by positivity)]
      congr 1; rw [Real.mul_rpow two_pos.le ha.le]; ring
    have hcoeff : ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ r) =
        ENNReal.ofReal ((4 : ℝ) ^ r * r / ((2 : ℝ) ^ r - 1)) *
          ∫⁻ t in S k, ENNReal.ofReal (t ^ (r - 1)) := by
      rw [hint_t, ← ENNReal.ofReal_mul hconst_nn, h2k1, Real.mul_rpow (by norm_num) ha.le]
      congr 1; field_simp
    rw [hcoeff, mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [mul_comm, ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono hg_meas fun t ht ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_right
      (ENNReal.rpow_le_rpow (measure_mono fun x hx ↦
        (ENNReal.ofReal_le_ofReal ht.2).trans_lt hx) hs) _
  calc ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ r) * μ (dyadicSet f k) ^ s
      ≤ ∑' k : ℤ, ENNReal.ofReal ((4 : ℝ) ^ r * r / ((2 : ℝ) ^ r - 1)) * ∫⁻ t in S k, g t :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal ((4 : ℝ) ^ r * r / ((2 : ℝ) ^ r - 1)) * ∑' k : ℤ, ∫⁻ t in S k, g t :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal ((4 : ℝ) ^ r * r / ((2 : ℝ) ^ r - 1)) * ∫⁻ t in ⋃ k : ℤ, S k, g t := by
        rw [lintegral_iUnion hS_meas hS_disj g]
    _ ≤ _ := mul_le_mul_right (lintegral_mono_set hS_sub) _

private lemma tsum_dyadic_rpow_le_eLorentzNorm_rpow (μ : Measure α) (f : α → ℝ≥0∞)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) {r : ℝ} (hr0 : 0 < r) :
    ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ r) * μ (dyadicSet f k) ^ (r / p.toReal) ≤
      ENNReal.ofReal ((4 : ℝ) ^ r * r / (p.toReal * ((2 : ℝ) ^ r - 1))) *
        eLorentzNorm f p (ENNReal.ofReal r) μ ^ r := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have h2r : 0 < (2 : ℝ) ^ r - 1 := sub_pos.2 (Real.one_lt_rpow one_lt_two hr0)
  have hlor := eLorentzNorm_rpow_eq_mul_lintegral_meas_lt f hp0 hptop
    (ENNReal.ofReal_pos.2 hr0).ne' ENNReal.ofReal_ne_top μ
  simp only [ENNReal.toReal_ofReal hr0.le, eNorm_eq_self] at hlor
  rw [hlor, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show (4 : ℝ) ^ r * r / (p.toReal * ((2 : ℝ) ^ r - 1)) * p.toReal =
      (4 : ℝ) ^ r * r / ((2 : ℝ) ^ r - 1) by field_simp]
  exact tsum_dyadic_rpow_meas_rpow_le μ f hr0 (div_nonneg hr0.le hp.le)

omit [MeasurableSpace α] [MeasurableSpace β] in
private lemma op_zero_eq_zero {T : (α → ℝ≥0∞) → β → ℝ≥0∞}
    (hsmul : ∀ (c : ℝ≥0∞) (g : α → ℝ≥0∞), T (fun x ↦ c * g x) ≤ fun y ↦ c * T g y) :
    T 0 = 0 := by
  ext y
  have h := hsmul 0 0 y
  simp only [zero_mul] at h
  exact nonpos_iff_eq_zero.1 (by simpa [Pi.zero_def] using h)

omit [MeasurableSpace α] [MeasurableSpace β] in
private lemma op_add_le {T : (α → ℝ≥0∞) → β → ℝ≥0∞}
    (hsmul : ∀ (c : ℝ≥0∞) (g : α → ℝ≥0∞), T (fun x ↦ c * g x) ≤ fun y ↦ c * T g y)
    (hsum : ∀ (g : ℕ → α → ℝ≥0∞) (y : β), T (fun x ↦ ∑' n, g n x) y ≤ ∑' n, T (g n) y)
    (g₀ g₁ : α → ℝ≥0∞) (y : β) :
    T (g₀ + g₁) y ≤ T g₀ y + T g₁ y := by
  let G : ℕ → α → ℝ≥0∞
    | 0 => g₀
    | 1 => g₁
    | _ + 2 => 0
  have hG_sum : (fun x ↦ ∑' n, G n x) = g₀ + g₁ := by
    ext x
    rw [tsum_eq_add_tsum_ite 0, tsum_eq_add_tsum_ite 1]
    have htail : (∑' n : ℕ, if n = 1 then 0 else if n = 0 then 0 else G n x) = 0 :=
      tsum_eq_zero_iff.2 fun n ↦ by rcases n with _ | _ | n <;> simp [G]
    simp [G, htail]
  rw [← hG_sum]
  refine (hsum G y).trans ?_
  rw [tsum_eq_add_tsum_ite 0, tsum_eq_add_tsum_ite 1]
  have htail : (∑' n : ℕ, if n = 1 then 0 else if n = 0 then 0 else T (G n) y) = 0 :=
    tsum_eq_zero_iff.2 fun n ↦ by rcases n with _ | _ | n <;> simp [G, op_zero_eq_zero hsmul]
  simp [G, htail]

omit [MeasurableSpace α] [MeasurableSpace β] in
private lemma op_tsum_int_le {T : (α → ℝ≥0∞) → β → ℝ≥0∞}
    (hsum : ∀ (g : ℕ → α → ℝ≥0∞) (y : β), T (fun x ↦ ∑' n, g n x) y ≤ ∑' n, T (g n) y)
    (g : ℤ → α → ℝ≥0∞) (y : β) :
    T (fun x ↦ ∑' k : ℤ, g k x) y ≤ ∑' k : ℤ, T (g k) y := by
  let e : ℕ ≃ ℤ := Equiv.intEquivNat.symm
  have h1 : (fun x ↦ ∑' k : ℤ, g k x) = fun x ↦ ∑' n : ℕ, g (e n) x := by
    ext x; exact (e.tsum_eq fun k ↦ g k x).symm
  rw [h1]
  exact (hsum (fun n ↦ g (e n)) y).trans_eq (e.tsum_eq fun k ↦ T (g k) y)

private lemma tsum_rpow_le_rpow_tsum {ι : Type*} (b : ι → ℝ≥0∞) {r : ℝ} (hr : 1 ≤ r) :
    ∑' i, b i ^ r ≤ (∑' i, b i) ^ r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  set S : ℝ≥0∞ := ∑' i, b i
  rcases eq_or_ne S ∞ with htop | hntop
  · rw [htop, ENNReal.top_rpow_of_pos hr0]; exact le_top
  have hterm : ∀ i, b i ^ r ≤ b i * S ^ (r - 1) := fun i ↦ by
    rcases eq_or_ne (b i) 0 with h0 | h0
    · simp [h0, ENNReal.zero_rpow_of_pos hr0]
    have hbi_le : b i ≤ S := le_tsum b i
    have hbi_top : b i ≠ ∞ := (hbi_le.trans_lt hntop.lt_top).ne
    calc b i ^ r = b i ^ (1 + (r - 1)) := by ring_nf
      _ = b i * b i ^ (r - 1) := by rw [ENNReal.rpow_add _ _ h0 hbi_top, ENNReal.rpow_one]
      _ ≤ b i * S ^ (r - 1) :=
        mul_le_mul_right (ENNReal.rpow_le_rpow hbi_le (sub_nonneg.2 hr)) _
  calc ∑' i, b i ^ r ≤ ∑' i, b i * S ^ (r - 1) := tsum_le_tsum hterm
    _ = S * S ^ (r - 1) := ENNReal.tsum_mul_right
    _ ≤ S ^ r := by
        rcases eq_or_ne S 0 with hS0 | hS0
        · simp [hS0, ENNReal.zero_rpow_of_pos hr0]
        · conv_lhs => lhs; rw [← ENNReal.rpow_one S]
          rw [← ENNReal.rpow_add _ _ hS0 hntop, add_sub_cancel]

private lemma rpow_tsum_le_tsum_rpow {ι : Type*} (a : ι → ℝ≥0∞) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) : (∑' i, a i) ^ r ≤ ∑' i, a i ^ r := by
  have hinv : 1 ≤ r⁻¹ := (one_le_inv₀ hr0).2 hr1
  have h := tsum_rpow_le_rpow_tsum (fun i ↦ a i ^ r) hinv
  have hsimp : (fun i ↦ (a i ^ r) ^ r⁻¹) = a := by
    ext i; rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr0.ne', ENNReal.rpow_one]
  rw [hsimp] at h
  have hrpow := ENNReal.rpow_le_rpow h hr0.le
  rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hr0.ne', ENNReal.rpow_one] at hrpow

private lemma meas_setOf_ofReal_lt_lt_top_of_eLorentzNorm_top_lt_top {μ : Measure α}
    {f : α → ℝ≥0∞} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (hfin : eLorentzNorm f p ∞ μ < ∞) {ε : ℝ} (hε : 0 < ε) :
    μ {x | ENNReal.ofReal ε < f x} < ∞ := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hpinv : 0 < (p⁻¹).toReal := ENNReal.toReal_inv p ▸ inv_pos.2 hp
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt f hp0 hptop μ] at hfin
  have hle : ENNReal.ofReal ε * μ {x | ENNReal.ofReal ε < f x} ^ (p⁻¹).toReal < ∞ :=
    (le_iSup₂_of_le ε hε (by simp [eNorm_eq_self])).trans_lt hfin
  by_contra! htop
  rw [top_le_iff.1 htop, ENNReal.top_rpow_of_pos hpinv,
    ENNReal.mul_top (ENNReal.ofReal_pos.2 hε).ne'] at hle
  exact lt_irrefl _ hle

private lemma meas_dyadicSet_lt_top_of_eLorentzNorm_lt_top {μ : Measure α} {f : α → ℝ≥0∞}
    {p r : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hr0 : r ≠ 0)
    (hfin : eLorentzNorm f p r μ < ∞) (k : ℤ) :
    μ (dyadicSet f k) < ∞ :=
  meas_setOf_ofReal_lt_lt_top_of_eLorentzNorm_top_lt_top hp0 hptop
    ((eLorentzNorm_le_of_exponent_le f hp0 hptop hr0 le_top μ).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin))
    (zpow_pos two_pos k)

/-- **Bilinear `L^{p, 1}` set-integral upgrade (`0 < p < ∞`, arbitrary `q`).** For a monotone,
positively subhomogeneous, countably subadditive operator `T` satisfying the bilinear indicator
bound on finite-measure measurable sets `E, F`, every measurable `f : α → ℝ≥0∞` with
`eLorentzNorm f p 1 μ < ∞` satisfies
`∫⁻ y in F, T f y ∂ν ≤ (4 / p) * C * eLorentzNorm f p 1 μ * ν F ^ (1 - 1 / q.toReal)`. -/
theorem setLIntegral_le_eLorentzNorm_one_of_bilinear_indicator
    {T : (α → ℝ≥0∞) → β → ℝ≥0∞} {μ : Measure α} {ν : Measure β} {p q C : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (hmono : Monotone T)
    (hsmul : ∀ (c : ℝ≥0∞) (g : α → ℝ≥0∞), T (fun x ↦ c * g x) ≤ fun y ↦ c * T g y)
    (hsum : ∀ (g : ℕ → α → ℝ≥0∞) (y : β), T (fun x ↦ ∑' n, g n x) y ≤ ∑' n, T (g n) y)
    (hmeas : ∀ E : Set α, MeasurableSet E → μ E < ∞ → AEMeasurable (T (E.indicator 1)) ν)
    (hbil : ∀ E : Set α, MeasurableSet E → μ E < ∞ → ∀ F : Set β, MeasurableSet F → ν F < ∞ →
      ∫⁻ y in F, T (E.indicator 1) y ∂ν ≤
        C * μ E ^ (1 / p.toReal) * ν F ^ (1 - 1 / q.toReal))
    {f : α → ℝ≥0∞} (hf : Measurable f) (hfin : eLorentzNorm f p 1 μ < ∞)
    {F : Set β} (hF : MeasurableSet F) (hνF : ν F < ∞) :
    ∫⁻ y in F, T f y ∂ν ≤
      ENNReal.ofReal (4 / p.toReal) * C * eLorentzNorm f p 1 μ *
        ν F ^ (1 - 1 / q.toReal) := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hpt : ∀ y : β, T f y ≤
      ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) * T ((dyadicSet f k).indicator 1) y := fun y ↦
    (hmono (le_tsum_dyadicSet f) y).trans
      ((op_tsum_int_le hsum _ y).trans (tsum_le_tsum fun k ↦ hsmul _ _ y))
  have hEk_meas : ∀ k : ℤ, MeasurableSet (dyadicSet f k) := measurableSet_dyadicSet hf
  have hEk_fin : ∀ k : ℤ, μ (dyadicSet f k) < ∞ :=
    meas_dyadicSet_lt_top_of_eLorentzNorm_lt_top hp0 hptop one_ne_zero hfin
  have hdy : ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) * μ (dyadicSet f k) ^ (1 / p.toReal) ≤
      ENNReal.ofReal (4 / p.toReal) * eLorentzNorm f p 1 μ := by
    have h := tsum_dyadic_rpow_le_eLorentzNorm_rpow μ f hp0 hptop one_pos
    simpa [show (4 : ℝ) / (p.toReal * (2 - 1)) = 4 / p.toReal by ring] using h
  calc ∫⁻ y in F, T f y ∂ν
      ≤ ∫⁻ y in F, ∑' k : ℤ,
          ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) * T ((dyadicSet f k).indicator 1) y ∂ν :=
        lintegral_mono hpt
    _ = ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) *
          ∫⁻ y in F, T ((dyadicSet f k).indicator 1) y ∂ν := by
        refine (lintegral_tsum fun k ↦
          (aemeasurable_const.mul (hmeas _ (hEk_meas k) (hEk_fin k))).restrict).trans
          (tsum_congr fun k ↦ lintegral_const_mul'' _ (hmeas _ (hEk_meas k) (hEk_fin k)).restrict)
    _ ≤ ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) *
          (C * μ (dyadicSet f k) ^ (1 / p.toReal) * ν F ^ (1 - 1 / q.toReal)) :=
        tsum_le_tsum fun k ↦ mul_le_mul_right (hbil _ (hEk_meas k) (hEk_fin k) F hF hνF) _
    _ = C * ν F ^ (1 - 1 / q.toReal) *
          ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) * μ (dyadicSet f k) ^ (1 / p.toReal) := by
        rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
    _ ≤ C * ν F ^ (1 - 1 / q.toReal) * (ENNReal.ofReal (4 / p.toReal) * eLorentzNorm f p 1 μ) :=
        mul_le_mul_right hdy _
    _ = _ := by ring

/-- **Lorentz `L^{p, 1} → L^{q, ∞}` upgrade from bilinear indicator bounds (`0 < p < ∞`,
`0 < q ≤ ∞`, including `q = 1` and `q = ∞`).** -/
theorem eLorentzNorm_top_right_le_of_bilinear_indicator
    {T : (α → ℝ≥0∞) → β → ℝ≥0∞} {μ : Measure α} {ν : Measure β} [SigmaFinite ν]
    {p q C : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hq0 : q ≠ 0)
    (hmono : Monotone T)
    (hsmul : ∀ (c : ℝ≥0∞) (g : α → ℝ≥0∞), T (fun x ↦ c * g x) ≤ fun y ↦ c * T g y)
    (hsum : ∀ (g : ℕ → α → ℝ≥0∞) (y : β), T (fun x ↦ ∑' n, g n x) y ≤ ∑' n, T (g n) y)
    (hmeas : ∀ E : Set α, MeasurableSet E → μ E < ∞ → AEMeasurable (T (E.indicator 1)) ν)
    (hbil : ∀ E : Set α, MeasurableSet E → μ E < ∞ → ∀ F : Set β, MeasurableSet F → ν F < ∞ →
      ∫⁻ y in F, T (E.indicator 1) y ∂ν ≤
        C * μ E ^ (1 / p.toReal) * ν F ^ (1 - 1 / q.toReal))
    {f : α → ℝ≥0∞} (hf : Measurable f) (hTf : AEMeasurable (T f) ν)
    (hfin : eLorentzNorm f p 1 μ < ∞) :
    eLorentzNorm (T f) q ∞ ν ≤
      ENNReal.ofReal (4 / p.toReal) * C * eLorentzNorm f p 1 μ := by
  have hset := fun F (hF : MeasurableSet F) (hνF : ν F < ∞) ↦
    setLIntegral_le_eLorentzNorm_one_of_bilinear_indicator hp0 hptop hmono hsmul hsum hmeas hbil
      hf hfin hF hνF
  rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [eLorentzNorm_top_top_eq_eLpNormEssSup, ← eLpNorm_exponent_top hTf.aestronglyMeasurable]
    exact essSup_le_of_forall_setLIntegral_le hTf fun F hF hνF ↦ by simpa using hset F hF hνF
  · rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ hq0 hqtop ν, iSup₂_le_iff]
    intro t (ht : 0 < t)
    have hcoe : (t.toNNReal : ℝ≥0∞) = ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal t ht.le]
    have h1 := weakLp_le_of_forall_setLIntegral_le hTf hq0 hqtop hset t.toNNReal
    rw [hcoe, one_div, ← ENNReal.toReal_inv] at h1
    simpa [eNorm_eq_self] using h1

private lemma eLorentzNorm_top_right_le_of_rpow_setLIntegral_le {ν : Measure β} [SigmaFinite ν]
    {u G : β → ℝ≥0∞} {q M : ℝ≥0∞} {r : ℝ} (hq0 : q ≠ 0) (hqtop : q ≠ ∞)
    (hr0 : 0 < r) (hG_meas : AEMeasurable G ν) (hpt : ∀ y, u y ^ r ≤ G y)
    (hG_set : ∀ F : Set β, MeasurableSet F → ν F < ∞ →
      ∫⁻ y in F, G y ∂ν ≤ M * ν F ^ (1 - r / q.toReal)) :
    eLorentzNorm u q ∞ ν ≤ M ^ r⁻¹ := by
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  set q' : ℝ≥0∞ := ENNReal.ofReal (q.toReal / r)
  have hq'0 : q' ≠ 0 := (ENNReal.ofReal_pos.2 (div_pos hq hr0)).ne'
  have hq'r : q'.toReal = q.toReal / r := ENNReal.toReal_ofReal (div_nonneg hq.le hr0.le)
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ hq0 hqtop ν, iSup₂_le_iff]
  intro t (ht : 0 < t)
  set tr : ℝ≥0 := (t ^ r).toNNReal
  have htr : (tr : ℝ≥0∞) = ENNReal.ofReal (t ^ r) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.rpow_nonneg ht.le r)]
  have hG_weak := weakLp_le_of_forall_setLIntegral_le hG_meas hq'0 ENNReal.ofReal_ne_top
    (by simpa only [hq'r, one_div_div] using hG_set) tr
  rw [htr, hq'r, one_div_div] at hG_weak
  have hsub : {x | ENNReal.ofReal t < ‖u x‖ₑ} ⊆ {y | ENNReal.ofReal (t ^ r) < G y} := fun y hy ↦ by
    simp only [mem_ofPred_eq, eNorm_eq_self] at hy ⊢
    rw [← ENNReal.ofReal_rpow_of_pos ht]
    exact ((ENNReal.rpow_lt_rpow_iff hr0).2 hy).trans_le (hpt y)
  have hle1 : ENNReal.ofReal (t ^ r) * ν {x | ENNReal.ofReal t < ‖u x‖ₑ} ^ (r / q.toReal) ≤ M :=
    (mul_le_mul_right (ENNReal.rpow_le_rpow (measure_mono hsub) (div_nonneg hr0.le hq.le)) _).trans
      hG_weak
  have hle2 := ENNReal.rpow_le_rpow hle1 (inv_nonneg.2 hr0.le)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr0.le),
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht r),
    ← Real.rpow_mul ht.le, mul_inv_cancel₀ hr0.ne', Real.rpow_one,
    ← ENNReal.rpow_mul, div_mul_eq_mul_div, mul_inv_cancel₀ hr0.ne', one_div,
    ← ENNReal.toReal_inv] at hle2

private lemma hasRestrictedWeakType_rpow {T : (α → ℝ≥0∞) → β → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} {p q C : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞)
    {r : ℝ} (hr0 : 0 < r) (hT : HasRestrictedWeakType T μ ν p q C) :
    HasRestrictedWeakType (fun g y ↦ T g y ^ r) μ ν
      (if p = ∞ then ∞ else ENNReal.ofReal (p.toReal / r))
      (ENNReal.ofReal (q.toReal / r)) (C ^ r) := by
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  rw [hasRestrictedWeakType_of_ne_top_iff ENNReal.ofReal_ne_top]
  intro E hE hμE t
  rcases eq_or_ne t 0 with rfl | ht0; · simp
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0)
  set s : ℝ≥0 := ⟨(t : ℝ) ^ r⁻¹, Real.rpow_nonneg ht_pos.le _⟩
  have hs_coe : (s : ℝ) = (t : ℝ) ^ r⁻¹ := rfl
  have hs_rpow : (s : ℝ≥0∞) ^ r = (t : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, hs_coe, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht_pos _),
      ← Real.rpow_mul ht_pos.le, inv_mul_cancel₀ hr0.ne', Real.rpow_one]
  have hset : {y | (t : ℝ≥0∞) < T (E.indicator 1) y ^ r} =
      {y | (s : ℝ≥0∞) < T (E.indicator 1) y} := by
    ext y; simp only [mem_ofPred_eq, ← hs_rpow]; exact ENNReal.rpow_lt_rpow_iff hr0
  have hpow := ENNReal.rpow_le_rpow
    ((hasRestrictedWeakType_of_ne_top_iff hqtop).1 hT E hE hμE s) hr0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
    hs_rpow, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_eq_div, one_div_mul_eq_div] at hpow
  rw [hset, ENNReal.toReal_ofReal (div_nonneg hq.le hr0.le), one_div_div]
  refine hpow.trans_eq ?_; congr 2
  split_ifs with hp
  · simp [hp]
  · rw [ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hr0.le), one_div_div]

private lemma ae_le_eLorentzNorm_rpow_of_hasRestrictedWeakType_top
    {T : (α → ℝ≥0∞) → β → ℝ≥0∞} {μ : Measure α} {ν : Measure β}
    {p C : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hC : C ≠ ∞)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hmono : Monotone T)
    (hsmul : ∀ (c : ℝ≥0∞) (g : α → ℝ≥0∞), T (fun x ↦ c * g x) ≤ fun y ↦ c * T g y)
    (hsum : ∀ (g : ℕ → α → ℝ≥0∞) (y : β), T (fun x ↦ ∑' n, g n x) y ≤ ∑' n, T (g n) y)
    (hT : HasRestrictedWeakType T μ ν p ∞ C)
    {f : α → ℝ≥0∞} (hf : Measurable f) (hfin : eLorentzNorm f p (ENNReal.ofReal r) μ < ∞) :
    ∀ᵐ y ∂ν, T f y ≤
      ENNReal.ofReal (((4 : ℝ) ^ r * r / (p.toReal * ((2 : ℝ) ^ r - 1))) ^ r⁻¹) * C *
        eLorentzNorm f p (ENNReal.ofReal r) μ := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have h2r : 0 < (2 : ℝ) ^ r - 1 := sub_pos.2 (Real.one_lt_rpow one_lt_two hr0)
  have hEk_meas : ∀ k : ℤ, MeasurableSet (dyadicSet f k) := measurableSet_dyadicSet hf
  have hEk_fin : ∀ k : ℤ, μ (dyadicSet f k) < ∞ :=
    meas_dyadicSet_lt_top_of_eLorentzNorm_lt_top hp0 hptop (ENNReal.ofReal_pos.2 hr0).ne' hfin
  have hEk_ae : ∀ k : ℤ, ∀ᵐ y ∂ν, T ((dyadicSet f k).indicator 1) y ≤
      C * μ (dyadicSet f k) ^ (1 / p.toReal) := fun k ↦ by
    have hbd := (hasRestrictedWeakType_top_right_iff.1 hT) _ (hEk_meas k) (hEk_fin k)
    have hfin_rhs : C * μ (dyadicSet f k) ^ (1 / p.toReal) < ∞ :=
      ENNReal.mul_lt_top hC.lt_top
        (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp.le) (hEk_fin k).ne)
    have hmeas_k : AEStronglyMeasurable (T ((dyadicSet f k).indicator 1)) ν :=
      aestronglyMeasurable_of_eLpNorm_ne_top (hbd.trans_lt hfin_rhs).ne
    rw [eLpNorm_exponent_top hmeas_k] at hbd
    have hae : ∀ᵐ y ∂ν, T ((dyadicSet f k).indicator 1) y ≤
        eLpNormEssSup (T ((dyadicSet f k).indicator 1)) ν := by
      simpa [eNorm_eq_self] using
        ae_le_eLpNormEssSup (f := T ((dyadicSet f k).indicator 1)) (μ := ν)
    exact hae.mono fun _ hy ↦ hy.trans hbd
  filter_upwards [ae_all_iff.2 hEk_ae] with y hy
  have hr_bd : T f y ^ r ≤
      ENNReal.ofReal ((4 : ℝ) ^ r * r / (p.toReal * ((2 : ℝ) ^ r - 1))) * C ^ r *
        eLorentzNorm f p (ENNReal.ofReal r) μ ^ r := by
    calc T f y ^ r
        ≤ (∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) *
            T ((dyadicSet f k).indicator 1) y) ^ r :=
          ENNReal.rpow_le_rpow ((hmono (le_tsum_dyadicSet f) y).trans
            ((op_tsum_int_le hsum _ y).trans (tsum_le_tsum fun k ↦ hsmul _ _ y))) hr0.le
      _ ≤ ∑' k : ℤ, (ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) *
            T ((dyadicSet f k).indicator 1) y) ^ r := rpow_tsum_le_tsum_rpow _ hr0 hr1
      _ ≤ ∑' k : ℤ, (ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) *
            (C * μ (dyadicSet f k) ^ (1 / p.toReal))) ^ r :=
          tsum_le_tsum fun k ↦ ENNReal.rpow_le_rpow (mul_le_mul_right (hy k) _) hr0.le
      _ = C ^ r * ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ r) *
            μ (dyadicSet f k) ^ (r / p.toReal) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun k ↦ ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
            ENNReal.ofReal_rpow_of_pos (zpow_pos two_pos _), ← ENNReal.rpow_mul,
            one_div_mul_eq_div]; ring
      _ ≤ C ^ r * (ENNReal.ofReal ((4 : ℝ) ^ r * r / (p.toReal * ((2 : ℝ) ^ r - 1))) *
            eLorentzNorm f p (ENNReal.ofReal r) μ ^ r) :=
          mul_le_mul_right (tsum_dyadic_rpow_le_eLorentzNorm_rpow μ f hp0 hptop hr0) _
      _ = _ := by ring
  have hrpow := ENNReal.rpow_le_rpow hr_bd (inv_nonneg.2 hr0.le)
  rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hr0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr0.le),
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr0.le),
    ← ENNReal.rpow_mul, mul_inv_cancel₀ hr0.ne', ENNReal.rpow_one,
    ← ENNReal.rpow_mul, mul_inv_cancel₀ hr0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_pos (by positivity)] at hrpow

/-- **Quasi-Banach dyadic `L^{p, r} → L^{q, ∞}` upgrade from restricted weak type (`0 < p < ∞`,
`0 < q ≤ ∞`, `0 < r ≤ 1`, and `r < q` when `q ≠ ∞`).** For a monotone, positively subhomogeneous,
countably subadditive operator `T` of restricted weak type `(p, q)` with finite constant `C`, every
measurable `f : α → ℝ≥0∞` with `eLorentzNorm f p (ENNReal.ofReal r) μ < ∞` satisfies a weak-`L^q`
Lorentz bound controlled by `C * eLorentzNorm f p (ENNReal.ofReal r) μ`. -/
theorem eLorentzNorm_top_right_le_of_hasRestrictedWeakType_rpow
    {T : (α → ℝ≥0∞) → β → ℝ≥0∞} {μ : Measure α} {ν : Measure β} [SigmaFinite ν]
    {p q C : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hq0 : q ≠ 0) (hC : C ≠ ∞)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hrq : q ≠ ∞ → r < q.toReal)
    (hmono : Monotone T)
    (hsmul : ∀ (c : ℝ≥0∞) (g : α → ℝ≥0∞), T (fun x ↦ c * g x) ≤ fun y ↦ c * T g y)
    (hsum : ∀ (g : ℕ → α → ℝ≥0∞) (y : β), T (fun x ↦ ∑' n, g n x) y ≤ ∑' n, T (g n) y)
    (hmeas : q ≠ ∞ → ∀ E : Set α, MeasurableSet E → μ E < ∞ → AEMeasurable (T (E.indicator 1)) ν)
    (hT : HasRestrictedWeakType T μ ν p q C)
    {f : α → ℝ≥0∞} (hf : Measurable f) (hfin : eLorentzNorm f p (ENNReal.ofReal r) μ < ∞) :
    eLorentzNorm (T f) q ∞ ν ≤
      ENNReal.ofReal (((4 : ℝ) ^ r * r / (p.toReal * ((2 : ℝ) ^ r - 1)) *
        if q = ∞ then 1 else (q.toReal / r) / (q.toReal / r - 1)) ^ r⁻¹) * C *
        eLorentzNorm f p (ENNReal.ofReal r) μ := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have h2r : 0 < (2 : ℝ) ^ r - 1 := sub_pos.2 (Real.one_lt_rpow one_lt_two hr0)
  rcases eq_or_ne q ∞ with rfl | hqtop
  · simp only [↓reduceIte, mul_one]
    rw [eLorentzNorm_top_top_eq_eLpNormEssSup, eLpNormEssSup_eq_essSup_eNorm]
    simp only [eNorm_eq_self]
    exact essSup_le_of_ae_le _
      ((ae_le_eLorentzNorm_rpow_of_hasRestrictedWeakType_top hp0 hptop hC hr0 hr1
        hmono hsmul hsum hT hf hfin).mono fun _ hy ↦ hy)
  · rw [ite_eq_right_iff.2 fun h ↦ (hqtop h).elim]
    have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    have hqr_gt : 1 < q.toReal / r := (one_lt_div hr0).2 (hrq hqtop)
    set q' : ℝ≥0∞ := ENNReal.ofReal (q.toReal / r)
    have hq'1 : 1 < q' := ENNReal.ofReal_one ▸
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hqr_gt
    have hT' := hasRestrictedWeakType_rpow hq0 hqtop hr0 hT
    rw [ite_eq_right_iff.2 fun h ↦ (hptop h).elim] at hT'
    have hEk_meas : ∀ k : ℤ, MeasurableSet (dyadicSet f k) := measurableSet_dyadicSet hf
    have hEk_fin : ∀ k : ℤ, μ (dyadicSet f k) < ∞ :=
      meas_dyadicSet_lt_top_of_eLorentzNorm_lt_top hp0 hptop (ENNReal.ofReal_pos.2 hr0).ne' hfin
    set G : β → ℝ≥0∞ := fun y ↦
      ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ r) *
        T ((dyadicSet f k).indicator 1) y ^ r
    have hG_meas : AEMeasurable G ν := AEMeasurable.tsum fun k ↦
      aemeasurable_const.mul ((hmeas hqtop _ (hEk_meas k) (hEk_fin k)).pow_const r)
    have hpt : ∀ y : β, T f y ^ r ≤ G y := fun y ↦ by
      calc T f y ^ r
          ≤ (∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) *
              T ((dyadicSet f k).indicator 1) y) ^ r :=
            ENNReal.rpow_le_rpow ((hmono (le_tsum_dyadicSet f) y).trans
              ((op_tsum_int_le hsum _ y).trans (tsum_le_tsum fun k ↦ hsmul _ _ y))) hr0.le
        _ ≤ ∑' k : ℤ, (ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) *
              T ((dyadicSet f k).indicator 1) y) ^ r := rpow_tsum_le_tsum_rpow _ hr0 hr1
        _ = G y := tsum_congr fun k ↦ by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
              ENNReal.ofReal_rpow_of_pos (zpow_pos two_pos _)]
    set K : ℝ := (4 : ℝ) ^ r * r / (p.toReal * ((2 : ℝ) ^ r - 1)) *
      ((q.toReal / r) / (q.toReal / r - 1))
    set M : ℝ≥0∞ := ENNReal.ofReal K * C ^ r * eLorentzNorm f p (ENNReal.ofReal r) μ ^ r
    refine (eLorentzNorm_top_right_le_of_rpow_setLIntegral_le (M := M) hq0 hqtop hr0 hG_meas hpt
      fun F hF _ ↦ ?_).trans_eq ?_
    · calc ∫⁻ y in F, G y ∂ν
          = ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ r) *
              ∫⁻ y in F, T ((dyadicSet f k).indicator 1) y ^ r ∂ν := by
            refine (lintegral_tsum fun k ↦ (aemeasurable_const.mul
              ((hmeas hqtop _ (hEk_meas k) (hEk_fin k)).pow_const r)).restrict).trans
              (tsum_congr fun k ↦ lintegral_const_mul'' _
                ((hmeas hqtop _ (hEk_meas k) (hEk_fin k)).pow_const r).restrict)
        _ ≤ ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ r) *
              (ENNReal.ofReal ((q.toReal / r) / (q.toReal / r - 1)) * C ^ r *
                μ (dyadicSet f k) ^ (r / p.toReal) * ν F ^ (1 - r / q.toReal)) := by
            refine tsum_le_tsum fun k ↦ mul_le_mul_right ?_ _
            have hb := setLIntegral_indicator_le_of_hasRestrictedWeakType hq'1 hT'
              (hEk_meas k) (hEk_fin k)
              ((hmeas hqtop _ (hEk_meas k) (hEk_fin k)).pow_const r) hF
            rw [ite_eq_right_iff.2 fun h ↦ (ENNReal.ofReal_ne_top h).elim,
              ENNReal.toReal_ofReal (div_nonneg hq.le hr0.le),
              ENNReal.toReal_ofReal (div_nonneg hp.le hr0.le), one_div_div, one_div_div] at hb
            exact hb
        _ = ENNReal.ofReal ((q.toReal / r) / (q.toReal / r - 1)) * C ^ r *
              ν F ^ (1 - r / q.toReal) *
              ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ r) *
                μ (dyadicSet f k) ^ (r / p.toReal) := by
            rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
        _ ≤ ENNReal.ofReal ((q.toReal / r) / (q.toReal / r - 1)) * C ^ r *
              ν F ^ (1 - r / q.toReal) *
              (ENNReal.ofReal ((4 : ℝ) ^ r * r / (p.toReal * ((2 : ℝ) ^ r - 1))) *
                eLorentzNorm f p (ENNReal.ofReal r) μ ^ r) :=
            mul_le_mul_right (tsum_dyadic_rpow_le_eLorentzNorm_rpow μ f hp0 hptop hr0) _
        _ = M * ν F ^ (1 - r / q.toReal) := by
            dsimp [M, K]; rw [ENNReal.ofReal_mul (by positivity)]; ring
    · dsimp [M]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr0.le),
        ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr0.le),
        ← ENNReal.rpow_mul, mul_inv_cancel₀ hr0.ne', ENNReal.rpow_one,
        ← ENNReal.rpow_mul, mul_inv_cancel₀ hr0.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_pos (by positivity)]

/-- **Endpoint `L^{p, 1} → L^∞` upgrade from restricted weak type `(p, ∞)` (`0 < p < ∞`).** -/
theorem eLpNorm_top_le_eLorentzNorm_one_of_hasRestrictedWeakType
    {T : (α → ℝ≥0∞) → β → ℝ≥0∞} {μ : Measure α} {ν : Measure β}
    {p C : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hC : C ≠ ∞)
    (hmono : Monotone T)
    (hsmul : ∀ (c : ℝ≥0∞) (g : α → ℝ≥0∞), T (fun x ↦ c * g x) ≤ fun y ↦ c * T g y)
    (hsum : ∀ (g : ℕ → α → ℝ≥0∞) (y : β), T (fun x ↦ ∑' n, g n x) y ≤ ∑' n, T (g n) y)
    (hT : HasRestrictedWeakType T μ ν p ∞ C)
    {f : α → ℝ≥0∞} (hf : Measurable f) (hTf : AEMeasurable (T f) ν)
    (hfin : eLorentzNorm f p 1 μ < ∞) :
    eLpNorm (T f) ∞ ν ≤ ENNReal.ofReal (4 / p.toReal) * C * eLorentzNorm f p 1 μ := by
  rw [eLpNorm_exponent_top hTf.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
  simp only [eNorm_eq_self]
  have hae := ae_le_eLorentzNorm_rpow_of_hasRestrictedWeakType_top hp0 hptop hC one_pos le_rfl
    hmono hsmul hsum hT hf (by simpa using hfin)
  have hae' : ∀ᵐ y ∂ν, T f y ≤ ENNReal.ofReal (4 / p.toReal) * C * eLorentzNorm f p 1 μ := by
    simpa [show (4 : ℝ) / (p.toReal * (2 - 1)) = 4 / p.toReal by ring] using hae
  exact essSup_le_of_ae_le _ (hae'.mono fun _ hy ↦ hy)

/-- **Lorentz `L^{p, 1} → L^{q, ∞}` upgrade from restricted weak type (`0 < p < ∞`,
`1 < q ≤ ∞`).** -/
theorem eLorentzNorm_top_right_le_of_hasRestrictedWeakType
    {T : (α → ℝ≥0∞) → β → ℝ≥0∞} {μ : Measure α} {ν : Measure β} [SigmaFinite ν]
    {p q C : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hq1 : 1 < q) (hC : C ≠ ∞)
    (hmono : Monotone T)
    (hsmul : ∀ (c : ℝ≥0∞) (g : α → ℝ≥0∞), T (fun x ↦ c * g x) ≤ fun y ↦ c * T g y)
    (hsum : ∀ (g : ℕ → α → ℝ≥0∞) (y : β), T (fun x ↦ ∑' n, g n x) y ≤ ∑' n, T (g n) y)
    (hmeas : q ≠ ∞ → ∀ E : Set α, MeasurableSet E → μ E < ∞ → AEMeasurable (T (E.indicator 1)) ν)
    (hT : HasRestrictedWeakType T μ ν p q C)
    {f : α → ℝ≥0∞} (hf : Measurable f) (hfin : eLorentzNorm f p 1 μ < ∞) :
    eLorentzNorm (T f) q ∞ ν ≤
      ENNReal.ofReal (4 / p.toReal * if q = ∞ then 1 else q.toReal / (q.toReal - 1)) * C *
        eLorentzNorm f p 1 μ := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hrq : q ≠ ∞ → (1 : ℝ) < q.toReal := fun hqtop ↦
    ENNReal.toReal_one ▸ (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hqtop).2 hq1
  have h := eLorentzNorm_top_right_le_of_hasRestrictedWeakType_rpow hp0 hptop hq0 hC one_pos le_rfl
    hrq hmono hsmul hsum hmeas hT hf (by simpa using hfin)
  simpa [show (4 : ℝ) / (p.toReal * (2 - 1)) = 4 / p.toReal by ring] using h

omit [MeasurableSpace α] in
private lemma le_tsum_dyadic_below {f : α → ℝ≥0∞} {h : ℝ≥0∞} (hh0 : h ≠ 0) (hhtop : h ≠ ∞)
    (hfb : ∀ x, f x ≤ h) (x : α) :
    f x ≤ ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℤ)) * h.toReal) *
      ({y | ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℤ) - 1) * h.toReal) < f y}).indicator 1 x := by
  have hh_pos : 0 < h.toReal := ENNReal.toReal_pos hh0 hhtop
  rcases eq_or_ne (f x) 0 with h0 | h0; · simp [h0]
  have hfx_top : f x ≠ ∞ := ne_top_of_le_ne_top hhtop (hfb x)
  set a : ℝ := (f x).toReal / h.toReal
  have ha_pos : 0 < a := div_pos (ENNReal.toReal_pos h0 hfx_top) hh_pos
  have hlog_le : Real.logb 2 a ≤ 0 :=
    Real.logb_nonpos one_lt_two ha_pos.le
      ((div_le_one hh_pos).2 (ENNReal.toReal_mono hhtop (hfb x)))
  set m : ℕ := (-⌈Real.logb 2 a⌉).toNat
  have hm_eq : -(m : ℤ) = ⌈Real.logb 2 a⌉ := by
    have hceil_le : ⌈Real.logb 2 a⌉ ≤ 0 := Int.ceil_le.2 (by simpa using hlog_le)
    omega
  obtain ⟨hlt, hle⟩ := exists_zpow_two_lt_and_le ha_pos
  have hmem : x ∈ {y | ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℤ) - 1) * h.toReal) < f y} := by
    rw [mem_ofPred_eq, hm_eq, ← ENNReal.ofReal_toReal hfx_top,
      ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos h0 hfx_top)]
    exact (lt_div_iff₀ hh_pos).1 hlt
  calc f x = ENNReal.ofReal ((f x).toReal) := (ENNReal.ofReal_toReal hfx_top).symm
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℤ)) * h.toReal) :=
        ENNReal.ofReal_le_ofReal (by rw [hm_eq]; exact (div_le_iff₀ hh_pos).1 hle)
    _ = ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℤ)) * h.toReal) *
          ({y | ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℤ) - 1) * h.toReal) < f y}).indicator 1 x := by
        simp [hmem]
    _ ≤ _ := le_tsum (fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℤ)) * h.toReal) *
        ({y | ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℤ) - 1) * h.toReal) < f y}).indicator 1 x) m

/-- **Bounded-input `(∞, q)` dyadic upgrade from restricted weak type `(∞, q)` (`0 < q ≤ ∞`,
`0 < r ≤ 1`, and `r < q` when `q ≠ ∞`).** For a monotone, positively subhomogeneous, countably
subadditive operator `T` of restricted weak type `(∞, q)` with finite constant `C`, every
measurable `f : α → ℝ≥0∞` bounded above by `h < ∞` whose positive superlevel sets have finite
`μ`-measure satisfies a weak-`L^q` Lorentz bound controlled by `C * h`. -/
theorem eLorentzNorm_top_right_le_of_hasRestrictedWeakType_top_left
    {T : (α → ℝ≥0∞) → β → ℝ≥0∞} {μ : Measure α} {ν : Measure β} [SigmaFinite ν]
    {q C : ℝ≥0∞} (hq0 : q ≠ 0) (hC : C ≠ ∞)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hrq : q ≠ ∞ → r < q.toReal)
    (hmono : Monotone T)
    (hsmul : ∀ (c : ℝ≥0∞) (g : α → ℝ≥0∞), T (fun x ↦ c * g x) ≤ fun y ↦ c * T g y)
    (hsum : ∀ (g : ℕ → α → ℝ≥0∞) (y : β), T (fun x ↦ ∑' n, g n x) y ≤ ∑' n, T (g n) y)
    (hmeas : q ≠ ∞ → ∀ E : Set α, MeasurableSet E → μ E < ∞ → AEMeasurable (T (E.indicator 1)) ν)
    (hT : HasRestrictedWeakType T μ ν ∞ q C)
    {f : α → ℝ≥0∞} (hf : Measurable f) {h : ℝ≥0∞} (hhtop : h < ∞) (hfb : ∀ x, f x ≤ h)
    (hfin : ∀ ε : ℝ, 0 < ε → μ {x | ENNReal.ofReal ε < f x} < ∞) :
    eLorentzNorm (T f) q ∞ ν ≤
      ENNReal.ofReal (((1 - (2 : ℝ) ^ (-r))⁻¹ *
        if q = ∞ then 1 else (q.toReal / r) / (q.toReal / r - 1)) ^ r⁻¹) * C * h := by
  rcases eq_or_ne h 0 with rfl | hh0
  · have hf0 : f = 0 := funext fun x ↦ nonpos_iff_eq_zero.1 (hfb x)
    simp [hf0, op_zero_eq_zero hsmul]
  have hh_pos : 0 < h.toReal := ENNReal.toReal_pos hh0 hhtop.ne
  have h2r_lt : (2 : ℝ) ^ (-r) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hr0)
  have h2r_nn : 0 ≤ (2 : ℝ) ^ (-r) := Real.rpow_nonneg two_pos.le _
  have hgeom : (∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℤ)) * h.toReal) ^ r)) =
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-r))⁻¹) * h ^ r := by
    have hterm : ∀ m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℤ)) * h.toReal) ^ r) =
        h ^ r * ENNReal.ofReal (((2 : ℝ) ^ (-r)) ^ m) := fun m ↦ by
      rw [Real.mul_rpow (zpow_nonneg two_pos.le _) hh_pos.le,
        ENNReal.ofReal_mul (Real.rpow_nonneg (zpow_nonneg two_pos.le _) _),
        ← ENNReal.ofReal_rpow_of_pos hh_pos, ENNReal.ofReal_toReal hhtop.ne, mul_comm]
      congr 2
      rw [← Real.rpow_intCast 2 _, ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast _ m,
        ← Real.rpow_mul two_pos.le]; push_cast; ring_nf
    simp_rw [hterm, ENNReal.tsum_mul_left,
      ← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ pow_nonneg h2r_nn m)
        (summable_geometric_of_lt_one h2r_nn h2r_lt),
      tsum_geometric_of_lt_one h2r_nn h2r_lt, mul_comm]
  set E : ℕ → Set α := fun m ↦ {y | ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℤ) - 1) * h.toReal) < f y}
  have hE_meas : ∀ m, MeasurableSet (E m) := fun _ ↦ measurableSet_lt measurable_const hf
  have hE_fin : ∀ m, μ (E m) < ∞ := fun m ↦ hfin _ (mul_pos (zpow_pos two_pos _) hh_pos)
  have hpt : ∀ y : β, T f y ^ r ≤
      ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℤ)) * h.toReal) ^ r) *
        T ((E m).indicator 1) y ^ r := fun y ↦ by
    calc T f y ^ r
        ≤ (∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℤ)) * h.toReal) *
            T ((E m).indicator 1) y) ^ r :=
          ENNReal.rpow_le_rpow ((hmono (le_tsum_dyadic_below hh0 hhtop.ne hfb) y).trans
            ((hsum _ y).trans (tsum_le_tsum fun m ↦ hsmul _ _ y))) hr0.le
      _ ≤ ∑' m : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℤ)) * h.toReal) *
            T ((E m).indicator 1) y) ^ r := rpow_tsum_le_tsum_rpow _ hr0 hr1
      _ = _ := tsum_congr fun m ↦ by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
            ENNReal.ofReal_rpow_of_pos (mul_pos (zpow_pos two_pos _) hh_pos)]
  rcases eq_or_ne q ∞ with rfl | hqtop
  · simp only [↓reduceIte, mul_one]
    rw [eLorentzNorm_top_top_eq_eLpNormEssSup, eLpNormEssSup_eq_essSup_eNorm]
    simp only [eNorm_eq_self]
    have hE_ae : ∀ m : ℕ, ∀ᵐ y ∂ν, T ((E m).indicator 1) y ≤ C := fun m ↦ by
      have hbd := (hasRestrictedWeakType_top_right_iff.1 hT) (E m) (hE_meas m) (hE_fin m)
      simp only [ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, mul_one] at hbd
      have hmeas_m : AEStronglyMeasurable (T ((E m).indicator 1)) ν :=
        aestronglyMeasurable_of_eLpNorm_ne_top (hbd.trans_lt hC.lt_top).ne
      rw [eLpNorm_exponent_top hmeas_m] at hbd
      have hae : ∀ᵐ y ∂ν, T ((E m).indicator 1) y ≤ eLpNormEssSup (T ((E m).indicator 1)) ν := by
        simpa [eNorm_eq_self] using
          ae_le_eLpNormEssSup (f := T ((E m).indicator 1)) (μ := ν)
      exact hae.mono fun _ hy ↦ hy.trans hbd
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_all_iff.2 hE_ae] with y hy
    have hr_bd : T f y ^ r ≤ ENNReal.ofReal ((1 - (2 : ℝ) ^ (-r))⁻¹) * C ^ r * h ^ r := by
      calc T f y ^ r
          ≤ ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℤ)) * h.toReal) ^ r) * C ^ r :=
            (hpt y).trans (tsum_le_tsum fun m ↦
              mul_le_mul_right (ENNReal.rpow_le_rpow (hy m) hr0.le) _)
        _ = (∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℤ)) * h.toReal) ^ r)) * C ^ r :=
            ENNReal.tsum_mul_right
        _ = _ := by rw [hgeom]; ring
    have hrpow := ENNReal.rpow_le_rpow hr_bd (inv_nonneg.2 hr0.le)
    rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hr0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr0.le),
      ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr0.le),
      ← ENNReal.rpow_mul, mul_inv_cancel₀ hr0.ne', ENNReal.rpow_one,
      ← ENNReal.rpow_mul, mul_inv_cancel₀ hr0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_pos (inv_pos.2 (sub_pos.2 h2r_lt))] at hrpow
  · rw [ite_eq_right_iff.2 fun h ↦ (hqtop h).elim]
    have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    have hqr_gt : 1 < q.toReal / r := (one_lt_div hr0).2 (hrq hqtop)
    set q' : ℝ≥0∞ := ENNReal.ofReal (q.toReal / r)
    have hq'1 : 1 < q' := ENNReal.ofReal_one ▸
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hqr_gt
    have hT' := hasRestrictedWeakType_rpow hq0 hqtop hr0 hT
    simp only [↓reduceIte] at hT'
    set G : β → ℝ≥0∞ := fun y ↦
      ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℤ)) * h.toReal) ^ r) *
        T ((E m).indicator 1) y ^ r
    have hG_meas : AEMeasurable G ν := AEMeasurable.tsum fun m ↦
      aemeasurable_const.mul ((hmeas hqtop _ (hE_meas m) (hE_fin m)).pow_const r)
    set K : ℝ := (1 - (2 : ℝ) ^ (-r))⁻¹ * ((q.toReal / r) / (q.toReal / r - 1))
    set M : ℝ≥0∞ := ENNReal.ofReal K * C ^ r * h ^ r
    refine (eLorentzNorm_top_right_le_of_rpow_setLIntegral_le (M := M) hq0 hqtop hr0 hG_meas hpt
      fun F hF _ ↦ ?_).trans_eq ?_
    · calc ∫⁻ y in F, G y ∂ν
          = ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℤ)) * h.toReal) ^ r) *
              ∫⁻ y in F, T ((E m).indicator 1) y ^ r ∂ν := by
            refine (lintegral_tsum fun m ↦ (aemeasurable_const.mul
              ((hmeas hqtop _ (hE_meas m) (hE_fin m)).pow_const r)).restrict).trans
              (tsum_congr fun m ↦ lintegral_const_mul'' _
                ((hmeas hqtop _ (hE_meas m) (hE_fin m)).pow_const r).restrict)
        _ ≤ ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℤ)) * h.toReal) ^ r) *
              (ENNReal.ofReal ((q.toReal / r) / (q.toReal / r - 1)) * C ^ r *
                ν F ^ (1 - r / q.toReal)) := by
            refine tsum_le_tsum fun m ↦ mul_le_mul_right ?_ _
            have hb := setLIntegral_indicator_le_of_hasRestrictedWeakType hq'1 hT'
              (hE_meas m) (hE_fin m) ((hmeas hqtop _ (hE_meas m) (hE_fin m)).pow_const r) hF
            rw [ite_eq_right_iff.2 fun h ↦ (ENNReal.ofReal_ne_top h).elim,
              ENNReal.toReal_ofReal (div_nonneg hq.le hr0.le),
              ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, mul_one, one_div_div] at hb
            exact hb
        _ = (∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℤ)) * h.toReal) ^ r)) *
              (ENNReal.ofReal ((q.toReal / r) / (q.toReal / r - 1)) * C ^ r *
                ν F ^ (1 - r / q.toReal)) := ENNReal.tsum_mul_right
        _ = M * ν F ^ (1 - r / q.toReal) := by
            rw [hgeom]; dsimp [M, K]
            rw [ENNReal.ofReal_mul (inv_nonneg.2 (sub_pos.2 h2r_lt).le)]; ring
    · dsimp [M]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr0.le),
        ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr0.le),
        ← ENNReal.rpow_mul, mul_inv_cancel₀ hr0.ne', ENNReal.rpow_one,
        ← ENNReal.rpow_mul, mul_inv_cancel₀ hr0.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_pos (mul_pos (inv_pos.2 (sub_pos.2 h2r_lt)) (by positivity))]

/-- **Almost-everywhere invariance of restricted weak-type operators.** If `T` is monotone,
positively subhomogeneous, countably subadditive, and of restricted weak type `(p, q)` with
`0 < p < ∞` and `q ≠ 0`, then `f₁ =ᵐ[μ] f₂` implies `T f₁ =ᵐ[ν] T f₂`. -/
theorem ae_eq_of_ae_eq_of_hasRestrictedWeakType {T : (α → ℝ≥0∞) → β → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} {p q C : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hq0 : q ≠ 0)
    (hmono : Monotone T)
    (hsmul : ∀ (c : ℝ≥0∞) (g : α → ℝ≥0∞), T (fun x ↦ c * g x) ≤ fun y ↦ c * T g y)
    (hsum : ∀ (g : ℕ → α → ℝ≥0∞) (y : β), T (fun x ↦ ∑' n, g n x) y ≤ ∑' n, T (g n) y)
    (hT : HasRestrictedWeakType T μ ν p q C) {f₁ f₂ : α → ℝ≥0∞} (hfg : f₁ =ᵐ[μ] f₂) :
    T f₁ =ᵐ[ν] T f₂ := by
  have hp_inv : 0 < 1 / p.toReal := one_div_pos.2 (ENNReal.toReal_pos hp0 hptop)
  obtain ⟨N, hsub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hfg
  have hN_ind_zero : T (N.indicator 1) =ᵐ[ν] 0 := by
    have hbd := hT N hN_meas (by simp [hN_zero])
    rw [hN_zero, ENNReal.zero_rpow_of_pos hp_inv, mul_zero] at hbd
    split_ifs at hbd with hqtop
    · have h0 : eLpNorm (T (N.indicator 1)) ∞ ν = 0 := nonpos_iff_eq_zero.1 hbd
      have hmeas : AEStronglyMeasurable (T (N.indicator 1)) ν :=
        aestronglyMeasurable_of_eLpNorm_ne_top (p := ∞) (by rw [h0]; exact ENNReal.zero_ne_top)
      rw [eLpNorm_exponent_top hmeas] at h0
      exact (by simpa [h0, eNorm_eq_self] using
        ae_le_eLpNormEssSup (f := T (N.indicator 1)) (μ := ν) :
        ∀ᵐ y ∂ν, T (N.indicator 1) y ≤ 0).mono fun _ hy ↦ nonpos_iff_eq_zero.1 hy
    · have hq_inv : 0 < 1 / q.toReal := one_div_pos.2 (ENNReal.toReal_pos hq0 hqtop)
      let tn : ℕ → ℝ≥0 := fun n ↦ ((n : ℝ≥0) + 1)⁻¹
      have hpos : ∀ n : ℕ, ν {y | (tn n : ℝ≥0∞) < T (N.indicator 1) y} = 0 := fun n ↦ by
        have htn0 : (tn n : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (inv_ne_zero (by positivity))
        rcases mul_eq_zero.1 (nonpos_iff_eq_zero.1 (hbd (tn n))) with ht | hm
        · exact (htn0 ht).elim
        · exact ((ENNReal.rpow_eq_zero_iff.1 hm).resolve_right (fun h ↦ hq_inv.not_gt h.2)).1
      refine measure_mono_null (fun y hy ↦ mem_iUnion.2 ?_) (measure_iUnion_null hpos)
      rcases eq_or_ne (T (N.indicator 1) y) ∞ with htop | hntop
      · exact ⟨0, by simp [htop]⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hy hntop)
        refine ⟨n, ?_⟩
        rw [mem_ofPred_eq, ← ENNReal.ofReal_toReal hntop, ← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hy hntop)]
        simpa [tn, one_div] using hn
  have hN_top_zero : T (N.indicator fun _ ↦ ∞) =ᵐ[ν] 0 := by
    have htsum : N.indicator (fun _ : α ↦ (∞ : ℝ≥0∞)) = fun x ↦ ∑' _ : ℕ, N.indicator 1 x := by
      ext x; by_cases hx : x ∈ N
      · simp [hx, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
      · simp [hx]
    filter_upwards [hN_ind_zero] with y hy
    have hle : T (N.indicator fun _ ↦ ∞) y ≤ ∑' _ : ℕ, T (N.indicator 1) y :=
      htsum ▸ hsum (fun _ ↦ N.indicator 1) y
    simp only [Pi.zero_apply] at hy ⊢; rw [hy, tsum_zero] at hle
    exact nonpos_iff_eq_zero.1 hle
  have hle : ∀ {u v : α → ℝ≥0∞}, (∀ x ∉ N, u x = v x) → u ≤ v + N.indicator fun _ ↦ ∞ :=
    fun huv x ↦ by by_cases hx : x ∈ N <;> simp [hx, huv]
  have h1 : f₁ ≤ f₂ + N.indicator fun _ ↦ ∞ := hle fun x hx ↦ by_contra fun h ↦ hx (hsub h)
  have h2 : f₂ ≤ f₁ + N.indicator fun _ ↦ ∞ := hle fun x hx ↦ (by_contra fun h ↦ hx (hsub h)).symm
  filter_upwards [hN_top_zero] with y hy
  simp only [Pi.zero_apply] at hy
  exact le_antisymm
    (((hmono h1 y).trans (op_add_le hsmul hsum _ _ y)).trans_eq (by simp [hy]))
    (((hmono h2 y).trans (op_add_le hsmul hsum _ _ y)).trans_eq (by simp [hy]))

end LorentzUpgrade

end MeasureTheory
