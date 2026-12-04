module

public import PaperLib.MeasureTheory.Function.CalderonNormability
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import PaperLib.MeasureTheory.Function.Basic
import PaperLib.MeasureTheory.Function.LorentzMultiplierDuality
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Lorentz Power Scaling, General Product Hölder, Radial Profiles, and Mixed Completeness

Reusable Lorentz and Calderón–Lorentz functional analysis across arbitrary and Haar measure spaces:

1. **Power-scaling identity**: commutation of `eLorentzNorm` and `MemLorentz` with positive real
   powers `x ↦ ‖f x‖ₑ ^ r` and `x ↦ ‖f x‖ ^ r` (`0 < p < ∞`, `0 < q ≤ ∞`, `0 < r`).
2. **Full staircase inclusion across `0 < p ≤ ∞`**: extension of `eLorentzNorm_le_of_exponent_le`
   and `MemLorentz.mono_exponent` to include `p = ∞` with sharp constant `1` at `p = ∞`.
3. **O'Neil's general Lorentz–Hölder product and dominated inequality**: for `0 < p, q, r ≤ ∞` with
   `p⁻¹ + q⁻¹ = r⁻¹` and `0 < s₁, s₂, s ≤ ∞` with `s₁⁻¹ + s₂⁻¹ = s⁻¹`, `μ`-a.e. dominated products
   `‖h x‖ₑ ≤ ‖f x‖ₑ * ‖g x‖ₑ` satisfy
   `eLorentzNorm h r s μ ≤ 2 ^ (1/r) * eLorentzNorm f p s₁ μ * eLorentzNorm g q s₂ μ`, yielding
   pointwise product and scalar-multiplication closure in `eLorentzNorm` and `MemLorentz`.
4. **Weak-`L^p` radial power profiles on finite-dimensional Haar spaces**: exact evaluation
   `eLorentzNorm (fun x : E ↦ ‖x‖ ^ (-finrank ℝ E / p)) p ∞ μ = μ (ball 0 1) ^ (1/p)`, membership
   in `L^{p,∞}(μ)` for all `0 < p ≤ ∞` (and `‖x‖ ^ (-b) ∈ L^{n/b, ∞}(μ)`), and divergence in
   `L^{p,q}(μ)` for all `0 < p, q < ∞`.
5. **Countable subadditivity and mixed Calderón–Lorentz Riesz–Fischer contraction**: countable
   subadditivity of `eMaximalLorentzNorm` and an iterated Banach fixed-point theorem on closed balls
   in `L^γ(μ; L^{r,q}_{**}(ν))`.

## Main declarations

* `MeasureTheory.eLorentzNorm_enorm_rpow`, `MeasureTheory.eLorentzNorm_norm_rpow`,
  `MeasureTheory.memLorentz_norm_rpow_iff`.
* `MeasureTheory.eLorentzNorm_le_of_exponent_le_full`,
  `MeasureTheory.MemLorentz.mono_exponent_full`.
* `MeasureTheory.eLorentzNorm_le_of_enorm_mul_le`, `MeasureTheory.eLorentzNorm_mul_le`,
  `MeasureTheory.eLorentzNorm_smul_le`, `MeasureTheory.MemLorentz.mul`,
  `MeasureTheory.MemLorentz.smul`.
* `MeasureTheory.eLorentzNorm_norm_rpow_neg_div_top`,
  `MeasureTheory.memLorentz_norm_rpow_neg_div_top`,
  `MeasureTheory.memLorentz_norm_neg_rpow_top_of_pos`,
  `MeasureTheory.memLorentz_norm_neg_rpow_top`,
  `MeasureTheory.eLorentzNorm_norm_rpow_neg_div_eq_top`.
* `MeasureTheory.eMaximalLorentzNorm_tsum_le`,
  `MeasureTheory.exists_mixed_calderon_lorentz_fixedPoint`.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section Helpers

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma eLorentzNorm_eq_zero_of_decreasingRearrangement_eq_zero {E : Type*} [ENorm E]
    {f : α → E} (h0 : ∀ s : ℝ, 0 < s → μ.decreasingRearrangement (‖f ·‖ₑ) s = 0)
    (p q : ℝ≥0∞) : eLorentzNorm f p q μ = 0 := by
  rcases eq_or_ne p 0 with rfl | hp0; · exact eLorentzNorm_exponent_zero_left f q μ
  rcases eq_or_ne q 0 with rfl | hq0; · exact eLorentzNorm_exponent_zero_right f p μ
  rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [eLorentzNorm_top_right f hp0 μ]
    exact le_antisymm (iSup₂_le fun s (hs : 0 < s) ↦ by rw [h0 s hs, mul_zero]) zero_le
  · have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    rw [eLorentzNorm_eq_lintegral_rpow f hp0 hq0 hqtop μ,
      (setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0) fun s (hs : 0 < s) ↦ by
        rw [h0 s hs, mul_zero, ENNReal.zero_rpow_of_pos hq, zero_mul]).trans lintegral_zero,
      ENNReal.zero_rpow_of_pos (ENNReal.toReal_inv q ▸ inv_pos.2 hq)]

private lemma eLorentzNorm_top_left_eq_top_of_essSup_ne_zero {E : Type*} [ENorm E]
    {f : α → E} {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞) (hess : essSup (‖f ·‖ₑ) μ ≠ 0) :
    eLorentzNorm f ∞ q μ = ∞ := by
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  obtain ⟨s₀, hs₀_gt, hs₀⟩ := (((tendsto_order.1
    (μ.tendsto_decreasingRearrangement_nhdsGT_zero (‖f ·‖ₑ))).1 0
      (pos_iff_ne_zero.2 hess)).and self_mem_nhdsWithin).exists
  have hc_ne : μ.decreasingRearrangement (‖f ·‖ₑ) s₀ ^ q.toReal ≠ 0 := by
    rcases eq_or_ne (μ.decreasingRearrangement (‖f ·‖ₑ) s₀) ∞ with htop | hntop
    · rw [htop, ENNReal.top_rpow_of_pos hq]; exact ENNReal.top_ne_zero
    · exact (ENNReal.rpow_pos hs₀_gt hntop).ne'
  have hint_top : ∫⁻ s in Ioi (0 : ℝ),
      μ.decreasingRearrangement (‖f ·‖ₑ) s ^ q.toReal * (ENNReal.ofReal s)⁻¹ = ∞ :=
    top_le_iff.1 <| (by rw [lintegral_const_mul _ ENNReal.measurable_ofReal.fun_inv,
      lintegral_Ioo_ofReal_inv_eq_top hs₀, ENNReal.mul_top hc_ne] :
        ∞ = ∫⁻ s in Ioo (0 : ℝ) s₀,
          μ.decreasingRearrangement (‖f ·‖ₑ) s₀ ^ q.toReal * (ENNReal.ofReal s)⁻¹).le.trans
      ((setLIntegral_mono (((μ.measurable_decreasingRearrangement _).pow_const _).mul
        ENNReal.measurable_ofReal.fun_inv) fun s (hs : s ∈ Ioo (0 : ℝ) s₀) ↦ mul_le_mul_left
        (ENNReal.rpow_le_rpow (μ.antitone_decreasingRearrangement _ hs.2.le) hq.le) _).trans
        (lintegral_mono_set Ioo_subset_Ioi_self))
  rw [eLorentzNorm_eq_lintegral_rpow f ENNReal.top_ne_zero hq0 hqtop μ]
  simp only [ENNReal.inv_top, ENNReal.toReal_zero, ENNReal.rpow_zero, one_mul, hint_top,
    ENNReal.top_rpow_of_pos (ENNReal.toReal_inv q ▸ inv_pos.2 hq)]

end Helpers

section PowerScaling

/-- **Power-scaling identity for `MeasureTheory.eLorentzNorm` (`ENorm` form).** For `0 < p < ∞`,
`0 < q ≤ ∞`, and `0 < r`, raising the extended norm pointwise to the power `r` satisfies
`eLorentzNorm (fun x ↦ ‖f x‖ₑ ^ r) p q μ = eLorentzNorm f (p * ofReal r) (q * ofReal r) μ ^ r`. -/
theorem eLorentzNorm_enorm_rpow {α E : Type*} [MeasurableSpace α] [ENorm E] (f : α → E)
    {p q : ℝ≥0∞} {r : ℝ} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hq0 : q ≠ 0) (hr : 0 < r) (μ : Measure α) :
    eLorentzNorm (fun x ↦ ‖f x‖ₑ ^ r) p q μ =
      eLorentzNorm f (p * ENNReal.ofReal r) (q * ENNReal.ofReal r) μ ^ r := by
  have hr_pos : 0 < ENNReal.ofReal r := ENNReal.ofReal_pos.2 hr
  have hpr0 : p * ENNReal.ofReal r ≠ 0 := mul_ne_zero hp0 hr_pos.ne'
  have hpr_inv : ((p * ENNReal.ofReal r)⁻¹).toReal * r = (p⁻¹).toReal := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le]
    field_simp [(ENNReal.toReal_pos hp0 hptop).ne', hr.ne']
  have hrearr : ∀ s : ℝ, μ.decreasingRearrangement (‖(fun x ↦ ‖f x‖ₑ ^ r) ·‖ₑ) s =
      μ.decreasingRearrangement (‖f ·‖ₑ) s ^ r := fun s ↦ by
    simpa only [eNorm_eq_self] using μ.decreasingRearrangement_rpow (‖f ·‖ₑ) hr s
  rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [ENNReal.top_mul hr_pos.ne', eLorentzNorm_top_right _ hp0 μ,
      eLorentzNorm_top_right _ hpr0 μ, ENNReal.iSup_rpow_of_pos hr]
    refine iSup_congr fun s ↦ ?_
    by_cases hs : s ∈ Ioi (0 : ℝ)
    · simp only [hs, iSup_pos, hrearr s, ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_mul,
        hpr_inv]
    · simp [hs, ENNReal.zero_rpow_of_pos hr]
  · have hqr0 : q * ENNReal.ofReal r ≠ 0 := mul_ne_zero hq0 hr_pos.ne'
    have hqrtop : q * ENNReal.ofReal r ≠ ∞ := ENNReal.mul_ne_top hqtop ENNReal.ofReal_ne_top
    have hqr_toReal : (q * ENNReal.ofReal r).toReal = q.toReal * r := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le]
    have hqr_inv : ((q * ENNReal.ofReal r)⁻¹).toReal * r = (q⁻¹).toReal := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_inv, hqr_toReal]
      field_simp [(ENNReal.toReal_pos hq0 hqtop).ne', hr.ne']
    rw [eLorentzNorm_eq_lintegral_rpow _ hp0 hq0 hqtop μ,
      eLorentzNorm_eq_lintegral_rpow _ hpr0 hqr0 hqrtop μ, ← ENNReal.rpow_mul, hqr_inv]
    congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [hrearr s, hqr_toReal, ← hpr_inv, ENNReal.rpow_mul, ← ENNReal.mul_rpow_of_nonneg _ _ hr.le,
      ← ENNReal.rpow_mul, mul_comm r q.toReal]

/-- **Power-scaling identity for `MeasureTheory.eLorentzNorm` (`Norm` form).** For a seminormed
additive commutative group `E`, `0 < p < ∞`, `0 < q ≤ ∞`, and `0 < r`,
`eLorentzNorm (fun x ↦ ‖f x‖ ^ r) p q μ = eLorentzNorm f (p * ofReal r) (q * ofReal r) μ ^ r`. -/
theorem eLorentzNorm_norm_rpow {α E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]
    (f : α → E) {p q : ℝ≥0∞} {r : ℝ} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hq0 : q ≠ 0) (hr : 0 < r)
    (μ : Measure α) : eLorentzNorm (fun x ↦ ‖f x‖ ^ r) p q μ =
      eLorentzNorm f (p * ENNReal.ofReal r) (q * ENNReal.ofReal r) μ ^ r := by
  have heq : EquimeasurableENorm (fun x ↦ ‖f x‖ ^ r) μ (fun x ↦ ‖f x‖ₑ ^ r) μ :=
    equimeasurableENorm_iff.2 fun _ ↦ by
      congr 1; ext x; simp only [mem_ofPred_eq, eNorm_eq_self, ← ofReal_norm (‖f x‖ ^ r),
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le, ofReal_norm (f x)]
  rw [heq.eLorentzNorm_eq, eLorentzNorm_enorm_rpow f hp0 hptop hq0 hr μ]

/-- **Power-scaling equivalence for `MeasureTheory.MemLorentz`.** For a `μ`-almost everywhere
strongly measurable mapping `f : α → E` into a seminormed additive commutative group, `0 < p < ∞`,
`0 < q ≤ ∞`, and `0 < r`, `fun x ↦ ‖f x‖ ^ r` belongs to `L^{p,q}(μ)` if and only if `f` belongs
to `L^{p * ofReal r, q * ofReal r}(μ)`. -/
theorem memLorentz_norm_rpow_iff {α E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]
    {μ : Measure α} {f : α → E} {p q : ℝ≥0∞} {r : ℝ} (hf : AEStronglyMeasurable f μ)
    (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hq0 : q ≠ 0) (hr : 0 < r) :
    MemLorentz (fun x ↦ ‖f x‖ ^ r) p q μ ↔
      MemLorentz f (p * ENNReal.ofReal r) (q * ENNReal.ofReal r) μ := by
  have hfr : AEStronglyMeasurable (fun x ↦ ‖f x‖ ^ r) μ :=
    (hf.norm.aemeasurable.pow_const r).aestronglyMeasurable
  rw [memLorentz_iff, memLorentz_iff, and_iff_right hfr, and_iff_right hf,
    eLorentzNorm_norm_rpow f hp0 hptop hq0 hr μ, ENNReal.rpow_lt_top_iff_of_pos hr]

end PowerScaling

section FullStaircase

/-- **Full Lorentz exponent staircase across `0 < p ≤ ∞`.** For `p ≠ 0`, `0 < q₁ ≤ q₂ ≤ ∞`, and
every function `f : α → E`, `eLorentzNorm f p q₂ μ ≤ C * eLorentzNorm f p q₁ μ`, where `C = 1`
when `p = ∞` and `C = (q₁ / p) ^ (1/q₁ - 1/q₂)` when `0 < p < ∞`. -/
theorem eLorentzNorm_le_of_exponent_le_full {α E : Type*} [MeasurableSpace α] [ENorm E]
    (f : α → E) {p q₁ q₂ : ℝ≥0∞} (hp0 : p ≠ 0) (hq₁0 : q₁ ≠ 0) (hle : q₁ ≤ q₂) (μ : Measure α) :
    eLorentzNorm f p q₂ μ ≤
      (if p = ∞ then 1
        else ENNReal.ofReal ((q₁.toReal / p.toReal) ^ ((q₁⁻¹).toReal - (q₂⁻¹).toReal))) *
        eLorentzNorm f p q₁ μ := by
  rcases eq_or_ne p ∞ with rfl | hptop
  · simp only [↓reduceIte, one_mul]
    rcases eq_or_ne q₁ ∞ with rfl | hq₁top
    · rw [top_le_iff.1 hle]
    · rcases eq_or_ne (essSup (‖f ·‖ₑ) μ) 0 with hess0 | hess
      · rw [eLorentzNorm_eq_zero_of_decreasingRearrangement_eq_zero (fun s _ ↦ le_antisymm
          ((μ.decreasingRearrangement_le_essSup (‖f ·‖ₑ) s).trans_eq hess0) zero_le)]
        exact zero_le
      · rw [eLorentzNorm_top_left_eq_top_of_essSup_ne_zero hq₁0 hq₁top hess]; exact le_top
  · rw [ite_eq_right_iff.2 fun h ↦ (hptop h).elim]
    exact eLorentzNorm_le_of_exponent_le f hp0 hptop hq₁0 hle μ

/-- **Full Lorentz staircase inclusion (`L^{p,q₁}(μ) ⊆ L^{p,q₂}(μ)` for `0 < p ≤ ∞`).** Whenever
`p ≠ 0` and `0 < q₁ ≤ q₂ ≤ ∞`, membership in `L^{p,q₁}(μ)` implies membership in `L^{p,q₂}(μ)`. -/
theorem MemLorentz.mono_exponent_full {α E : Type*} [MeasurableSpace α] [TopologicalSpace E]
    [ENorm E] {μ : Measure α} {f : α → E} {p q₁ q₂ : ℝ≥0∞} (hf : MemLorentz f p q₁ μ)
    (hp0 : p ≠ 0) (hq₁0 : q₁ ≠ 0) (hle : q₁ ≤ q₂) : MemLorentz f p q₂ μ := by
  rw [memLorentz_iff] at hf ⊢
  refine ⟨hf.1, (eLorentzNorm_le_of_exponent_le_full f hp0 hq₁0 hle μ).trans_lt (ENNReal.mul_lt_top
    (by split_ifs <;> [exact ENNReal.one_lt_top; exact ENNReal.ofReal_lt_top]) hf.2)⟩

end FullStaircase

section GeneralHolder

private lemma decreasingRearrangement_eq_zero_of_eLorentzNorm_eq_zero
    {α E : Type*} [MeasurableSpace α] [ENorm E] {μ : Measure α} {f : α → E} {p s : ℝ≥0∞}
    (hp0 : p ≠ 0) (hs0 : s ≠ 0) (h0 : eLorentzNorm f p s μ = 0) {u : ℝ} (hu : 0 < u) :
    μ.decreasingRearrangement (‖f ·‖ₑ) u = 0 := by
  have htop0 : eLorentzNorm f p ∞ μ = 0 := by
    have hle := eLorentzNorm_le_of_exponent_le_full f hp0 hs0 le_top μ
    rw [h0, mul_zero] at hle; exact nonpos_iff_eq_zero.1 hle
  rw [eLorentzNorm_top_right f hp0 μ] at htop0
  exact (mul_eq_zero.1 (nonpos_iff_eq_zero.1 ((le_iSup₂_of_le u (mem_Ioi.2 hu) le_rfl).trans_eq
    htop0))).resolve_left (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hu) ENNReal.ofReal_ne_top).ne'

private lemma logHaar_mul_rpow_top_left {F G : ℝ → ℝ≥0∞} (hG : Measurable G)
    {s : ℝ≥0∞} (hs0 : s ≠ 0) (hstop : s ≠ ∞) :
    (∫⁻ u in Ioi (0 : ℝ), (F u * G u) ^ s.toReal * (ENNReal.ofReal u)⁻¹) ^ (s⁻¹).toReal ≤
      (⨆ u ∈ Ioi (0 : ℝ), F u) *
        (∫⁻ u in Ioi (0 : ℝ), G u ^ s.toReal * (ENNReal.ofReal u)⁻¹) ^ (s⁻¹).toReal := by
  have hσ : 0 < s.toReal := ENNReal.toReal_pos hs0 hstop
  have hG_int : Measurable fun u : ℝ ↦ G u ^ s.toReal * (ENNReal.ofReal u)⁻¹ :=
    (hG.pow_const _).mul ENNReal.measurable_ofReal.fun_inv
  have hsub : ∫⁻ u in Ioi (0 : ℝ), (F u * G u) ^ s.toReal * (ENNReal.ofReal u)⁻¹ ≤
      (⨆ u ∈ Ioi (0 : ℝ), F u) ^ s.toReal *
        ∫⁻ u in Ioi (0 : ℝ), G u ^ s.toReal * (ENNReal.ofReal u)⁻¹ := by
    rw [← lintegral_const_mul _ hG_int]
    refine setLIntegral_mono (hG_int.const_mul _) fun u (hu : 0 < u) ↦ ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hσ.le, mul_assoc]
    exact mul_le_mul_left (ENNReal.rpow_le_rpow (le_biSup F hu) hσ.le) _
  refine (ENNReal.rpow_le_rpow hsub (ENNReal.toReal_nonneg (a := s⁻¹))).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (ENNReal.toReal_nonneg (a := s⁻¹)), ← ENNReal.rpow_mul,
    ENNReal.toReal_inv s, mul_inv_cancel₀ hσ.ne', ENNReal.rpow_one, ← ENNReal.toReal_inv s]

private lemma logHaar_mul_rpow_le {F G : ℝ → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    {s₁ s₂ s : ℝ≥0∞} (hs₁0 : s₁ ≠ 0) (hs₂0 : s₂ ≠ 0) (hs0 : s ≠ 0) (hstop : s ≠ ∞)
    (hss : s₁⁻¹ + s₂⁻¹ = s⁻¹) :
    (∫⁻ u in Ioi (0 : ℝ), (F u * G u) ^ s.toReal * (ENNReal.ofReal u)⁻¹) ^ (s⁻¹).toReal ≤
      (if s₁ = ∞ then ⨆ u ∈ Ioi (0 : ℝ), F u
        else (∫⁻ u in Ioi (0 : ℝ), F u ^ s₁.toReal * (ENNReal.ofReal u)⁻¹) ^ (s₁⁻¹).toReal) *
      (if s₂ = ∞ then ⨆ u ∈ Ioi (0 : ℝ), G u
        else (∫⁻ u in Ioi (0 : ℝ), G u ^ s₂.toReal * (ENNReal.ofReal u)⁻¹) ^ (s₂⁻¹).toReal) := by
  have hσ : 0 < s.toReal := ENNReal.toReal_pos hs0 hstop
  rcases eq_or_ne s₁ ∞ with rfl | hs₁top
  · have hs₂_eq : s₂ = s := by rw [← inv_inv s₂, ← inv_inv s]; congr 1; simpa using hss
    rw [hs₂_eq, ite_eq_left_iff.2 fun h ↦ (h rfl).elim, ite_eq_right_iff.2 fun h ↦ (hstop h).elim]
    exact logHaar_mul_rpow_top_left hG hs0 hstop
  rcases eq_or_ne s₂ ∞ with rfl | hs₂top
  · have hs₁_eq : s₁ = s := by rw [← inv_inv s₁, ← inv_inv s]; congr 1; simpa using hss
    rw [hs₁_eq, ite_eq_right_iff.2 fun h ↦ (hstop h).elim,
      ite_eq_left_iff.2 fun h ↦ (h rfl).elim, mul_comm]
    simpa only [mul_comm (F _)] using logHaar_mul_rpow_top_left (F := G) hF hs0 hstop
  · rw [ite_eq_right_iff.2 fun h ↦ (hs₁top h).elim, ite_eq_right_iff.2 fun h ↦ (hs₂top h).elim]
    have hσ₁ : 0 < s₁.toReal := ENNReal.toReal_pos hs₁0 hs₁top
    have hσ₂ : 0 < s₂.toReal := ENNReal.toReal_pos hs₂0 hs₂top
    have hss_real : (s₁.toReal)⁻¹ + (s₂.toReal)⁻¹ = (s.toReal)⁻¹ := by
      simpa only [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hs₁0) (ENNReal.inv_ne_top.2 hs₂0),
        ENNReal.toReal_inv] using congrArg ENNReal.toReal hss
    have hconj : (s₁.toReal / s.toReal).HolderConjugate (s₂.toReal / s.toReal) := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div hσ).2 ((inv_lt_inv₀ hσ₁ hσ).1 (by linarith [inv_pos.2 hσ₂])), ?_⟩
      rw [inv_div, inv_div]
      have hmul := congrArg (· * s.toReal) hss_real
      field_simp [hσ₁.ne', hσ₂.ne', hσ.ne'] at hmul ⊢; linarith
    have hrhs : ∀ (H : ℝ → ℝ≥0∞), Measurable H → ∀ (t : ℝ),
        ∫⁻ u, (H u ^ s.toReal) ^ (t / s.toReal) ∂TauCeti.multHaar =
          ∫⁻ u in Ioi (0 : ℝ), H u ^ t * (ENNReal.ofReal u)⁻¹ := fun H hH t ↦ by
      rw [lintegral_multHaar_eq (fun u ↦ (H u ^ s.toReal) ^ (t / s.toReal))
        ((hH.pow_const _).pow_const _)]
      exact setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hσ.ne']
    have hlhs : ∫⁻ u in Ioi (0 : ℝ), (F u * G u) ^ s.toReal * (ENNReal.ofReal u)⁻¹ =
        ∫⁻ u, F u ^ s.toReal * G u ^ s.toReal ∂TauCeti.multHaar := by
      rw [lintegral_multHaar_eq (fun u ↦ F u ^ s.toReal * G u ^ s.toReal)
        ((hF.pow_const _).mul (hG.pow_const _))]
      exact setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hσ.le]
    have hholder : ∫⁻ u in Ioi (0 : ℝ), (F u * G u) ^ s.toReal * (ENNReal.ofReal u)⁻¹ ≤
        (∫⁻ u in Ioi (0 : ℝ), F u ^ s₁.toReal * (ENNReal.ofReal u)⁻¹) ^ (s.toReal / s₁.toReal) *
        (∫⁻ u in Ioi (0 : ℝ), G u ^ s₂.toReal * (ENNReal.ofReal u)⁻¹) ^ (s.toReal / s₂.toReal) := by
      rw [hlhs, ← hrhs F hF s₁.toReal, ← hrhs G hG s₂.toReal, ← one_div_div s₁.toReal s.toReal,
        ← one_div_div s₂.toReal s.toReal]
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq _ hconj
        (hF.pow_const _).aemeasurable (hG.pow_const _).aemeasurable
    refine (ENNReal.rpow_le_rpow hholder (ENNReal.toReal_nonneg (a := s⁻¹))).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (ENNReal.toReal_nonneg (a := s⁻¹)),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    congr 2 <;>
      (rw [ENNReal.toReal_inv, ENNReal.toReal_inv]; field_simp [hσ.ne', hσ₁.ne', hσ₂.ne'])

/-- **O'Neil's general dominated Lorentz–Hölder inequality.** For all nonzero exponents
`p, q, r, s₁, s₂, s ∈ (0, ∞]` satisfying `p⁻¹ + q⁻¹ = r⁻¹` and `s₁⁻¹ + s₂⁻¹ = s⁻¹`, and any
mappings `f : α → E₁`, `g : α → E₂`, `h : α → E₃` with `‖h x‖ₑ ≤ ‖f x‖ₑ * ‖g x‖ₑ` `μ`-almost
everywhere, `eLorentzNorm h r s μ ≤ 2 ^ (1/r) * eLorentzNorm f p s₁ μ * eLorentzNorm g q s₂ μ`. -/
theorem eLorentzNorm_le_of_enorm_mul_le
    {α E₁ E₂ E₃ : Type*} [MeasurableSpace α] [ENorm E₁] [ENorm E₂] [ENorm E₃]
    {μ : Measure α} {f : α → E₁} {g : α → E₂} {h : α → E₃} {p q r s₁ s₂ s : ℝ≥0∞}
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hr0 : r ≠ 0) (hs₁0 : s₁ ≠ 0) (hs₂0 : s₂ ≠ 0) (hs0 : s ≠ 0)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (hss : s₁⁻¹ + s₂⁻¹ = s⁻¹) (hpt : ∀ᵐ x ∂μ, ‖h x‖ₑ ≤ ‖f x‖ₑ * ‖g x‖ₑ) :
    eLorentzNorm h r s μ ≤
      ENNReal.ofReal (2 ^ (r⁻¹).toReal) * eLorentzNorm f p s₁ μ * eLorentzNorm g q s₂ μ := by
  have hrearr_le : ∀ t : ℝ, 0 < t → μ.decreasingRearrangement (‖h ·‖ₑ) t ≤
      μ.decreasingRearrangement (‖f ·‖ₑ) (2⁻¹ * t) *
        μ.decreasingRearrangement (‖g ·‖ₑ) (2⁻¹ * t) := fun t ht ↦ by
    have hsum : t = 2⁻¹ * t + 2⁻¹ * t := by ring
    calc μ.decreasingRearrangement (‖h ·‖ₑ) t
        ≤ μ.decreasingRearrangement (fun x ↦ ‖f x‖ₑ * ‖g x‖ₑ) (2⁻¹ * t + 2⁻¹ * t) := by
          rw [← hsum]; exact μ.decreasingRearrangement_mono_ae hpt t
      _ ≤ _ := μ.decreasingRearrangement_mul_le _ _ (by positivity) (by positivity)
  rcases eq_or_ne (eLorentzNorm f p s₁ μ) 0 with hf0 | _
  · rw [eLorentzNorm_eq_zero_of_decreasingRearrangement_eq_zero (fun t ht ↦ le_antisymm
      ((hrearr_le t ht).trans_eq (by
        rw [decreasingRearrangement_eq_zero_of_eLorentzNorm_eq_zero hp0 hs₁0 hf0 (by positivity),
          zero_mul])) zero_le)]
    exact zero_le
  rcases eq_or_ne (eLorentzNorm g q s₂ μ) 0 with hg0 | _
  · rw [eLorentzNorm_eq_zero_of_decreasingRearrangement_eq_zero (fun t ht ↦ le_antisymm
      ((hrearr_le t ht).trans_eq (by
        rw [decreasingRearrangement_eq_zero_of_eLorentzNorm_eq_zero hq0 hs₂0 hg0 (by positivity),
          mul_zero])) zero_le)]
    exact zero_le
  have hpqr_real : (p⁻¹).toReal + (q⁻¹).toReal = (r⁻¹).toReal := by
    simpa only [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hp0) (ENNReal.inv_ne_top.2 hq0)] using
      congrArg ENNReal.toReal hpqr
  set F : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal u ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) u
  set G : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal u ^ (q⁻¹).toReal * μ.decreasingRearrangement (‖g ·‖ₑ) u
  have hF_meas : Measurable F :=
    (ENNReal.measurable_ofReal.pow_const _).mul (μ.measurable_decreasingRearrangement _)
  have hG_meas : Measurable G :=
    (ENNReal.measurable_ofReal.pow_const _).mul (μ.measurable_decreasingRearrangement _)
  have hH_le : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t ^ (r⁻¹).toReal * μ.decreasingRearrangement (‖h ·‖ₑ) t ≤
        ENNReal.ofReal (2 ^ (r⁻¹).toReal) * (F (2⁻¹ * t) * G (2⁻¹ * t)) := fun t ht ↦ by
    have ht2 : 0 < 2⁻¹ * t := by positivity
    have hscale : ENNReal.ofReal t ^ (r⁻¹).toReal = ENNReal.ofReal (2 ^ (r⁻¹).toReal) *
        ENNReal.ofReal (2⁻¹ * t) ^ (p⁻¹).toReal * ENNReal.ofReal (2⁻¹ * t) ^ (q⁻¹).toReal := by
      rw [ENNReal.ofReal_rpow_of_pos ht, ENNReal.ofReal_rpow_of_pos ht2,
        ENNReal.ofReal_rpow_of_pos ht2, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [mul_assoc, ← Real.rpow_add ht2, hpqr_real, ← Real.mul_rpow two_pos.le ht2.le,
        mul_inv_cancel_left₀ two_ne_zero]
    refine (mul_le_mul_right (hrearr_le t ht) _).trans_eq ?_
    rw [hscale]; dsimp only [F, G]; ring
  rcases eq_or_ne s ∞ with rfl | hstop
  · have hs_inv0 : s₁⁻¹ + s₂⁻¹ = 0 := by simpa using hss
    have hs₁_top : s₁ = ∞ := ENNReal.inv_eq_zero.1 (add_eq_zero.1 hs_inv0).1
    have hs₂_top : s₂ = ∞ := ENNReal.inv_eq_zero.1 (add_eq_zero.1 hs_inv0).2
    subst hs₁_top hs₂_top
    rw [eLorentzNorm_top_right h hr0 μ, eLorentzNorm_top_right f hp0 μ,
      eLorentzNorm_top_right g hq0 μ]
    change (⨆ s ∈ Ioi (0 : ℝ), _) ≤
      ENNReal.ofReal (2 ^ (r⁻¹).toReal) * (⨆ s ∈ Ioi (0 : ℝ), F s) * (⨆ s ∈ Ioi (0 : ℝ), G s)
    rw [mul_assoc]
    exact iSup₂_le fun t (ht : 0 < t) ↦ (hH_le t ht).trans
      (mul_le_mul_right (mul_le_mul' (le_biSup F (mem_Ioi.2 (by positivity)))
        (le_biSup G (mem_Ioi.2 (by positivity)))) _)
  · have hσ : 0 < s.toReal := ENNReal.toReal_pos hs0 hstop
    have hFG2_meas : Measurable fun t : ℝ ↦
        (F (2⁻¹ * t) * G (2⁻¹ * t)) ^ s.toReal * (ENNReal.ofReal t)⁻¹ :=
      (((hF_meas.comp (measurable_id.const_mul 2⁻¹)).mul
        (hG_meas.comp (measurable_id.const_mul 2⁻¹))).pow_const _).mul
          ENNReal.measurable_ofReal.fun_inv
    have hint_dil : ∫⁻ t in Ioi (0 : ℝ),
        (ENNReal.ofReal t ^ (r⁻¹).toReal * μ.decreasingRearrangement (‖h ·‖ₑ) t) ^ s.toReal *
          (ENNReal.ofReal t)⁻¹ ≤
        ENNReal.ofReal (2 ^ (r⁻¹).toReal) ^ s.toReal *
          ∫⁻ u in Ioi (0 : ℝ), (F u * G u) ^ s.toReal * (ENNReal.ofReal u)⁻¹ := by
      rw [← setLIntegral_Ioi_comp_mul_left_mul_inv (fun u ↦ (F u * G u) ^ s.toReal) (c := 2⁻¹)
        (by positivity), ← lintegral_const_mul _ hFG2_meas]
      refine setLIntegral_mono (hFG2_meas.const_mul _) fun t (ht : 0 < t) ↦ ?_
      rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hσ.le]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow (hH_le t ht) hσ.le) _
    have hstep1 := ENNReal.rpow_le_rpow hint_dil (ENNReal.toReal_nonneg (a := s⁻¹))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (ENNReal.toReal_nonneg (a := s⁻¹)), ← ENNReal.rpow_mul,
      ENNReal.toReal_inv s, mul_inv_cancel₀ hσ.ne', ENNReal.rpow_one,
      ← ENNReal.toReal_inv s] at hstep1
    rw [eLorentzNorm_eq_lintegral_rpow h hr0 hs0 hstop μ, mul_assoc]
    refine hstep1.trans (mul_le_mul_right ?_ _)
    refine (logHaar_mul_rpow_le hF_meas hG_meas hs₁0 hs₂0 hs0 hstop hss).trans_eq
      (congrArg₂ _ ?_ ?_)
    · rcases eq_or_ne s₁ ∞ with rfl | hs₁top <;>
        simp [*, eLorentzNorm_top_right, eLorentzNorm_eq_lintegral_rpow, F]
    · rcases eq_or_ne s₂ ∞ with rfl | hs₂top <;>
        simp [*, eLorentzNorm_top_right, eLorentzNorm_eq_lintegral_rpow, G]

private lemma ne_zero_of_inv_add_inv_eq_inv {p q r : ℝ≥0∞} (hr0 : r ≠ 0)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹) : p ≠ 0 ∧ q ≠ 0 := by
  have hne : p⁻¹ + q⁻¹ ≠ ∞ := hpqr ▸ ENNReal.inv_ne_top.2 hr0
  exact ⟨ENNReal.inv_ne_top.1 (ENNReal.add_ne_top.1 hne).1,
    ENNReal.inv_ne_top.1 (ENNReal.add_ne_top.1 hne).2⟩

/-- **O'Neil's Lorentz–Hölder inequality for ring products.** For mappings `f, g : α → R` into a
seminormed ring `R` and exponents satisfying `p⁻¹ + q⁻¹ = r⁻¹` and `s₁⁻¹ + s₂⁻¹ = s⁻¹`,
`eLorentzNorm (f * g) r s μ ≤ 2 ^ (1/r) * eLorentzNorm f p s₁ μ * eLorentzNorm g q s₂ μ`. -/
theorem eLorentzNorm_mul_le {α R : Type*} [MeasurableSpace α] [SeminormedRing R] (f g : α → R)
    {p q r s₁ s₂ s : ℝ≥0∞} (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (hss : s₁⁻¹ + s₂⁻¹ = s⁻¹) (μ : Measure α) :
    eLorentzNorm (f * g) r s μ ≤
      ENNReal.ofReal (2 ^ (r⁻¹).toReal) * eLorentzNorm f p s₁ μ * eLorentzNorm g q s₂ μ := by
  rcases eq_or_ne r 0 with rfl | hr0; · simp
  rcases eq_or_ne s 0 with rfl | hs0; · simp
  obtain ⟨hp0, hq0⟩ := ne_zero_of_inv_add_inv_eq_inv hr0 hpqr
  obtain ⟨hs₁0, hs₂0⟩ := ne_zero_of_inv_add_inv_eq_inv hs0 hss
  exact eLorentzNorm_le_of_enorm_mul_le hp0 hq0 hr0 hs₁0 hs₂0 hs0 hpqr hss (ae_of_all μ fun x ↦ by
    simpa only [Pi.mul_apply, ← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _)] using
      ENNReal.ofReal_le_ofReal (norm_mul_le (f x) (g x)))

/-- **O'Neil's Lorentz–Hölder inequality for pointwise scalar multiplication.** For a scalar
mapping `φ : α → 𝕜`, a vector mapping `f : α → E`, and exponents satisfying `p⁻¹ + q⁻¹ = r⁻¹` and
`s₁⁻¹ + s₂⁻¹ = s⁻¹`,
`eLorentzNorm (φ • f) r s μ ≤ 2 ^ (1/r) * eLorentzNorm φ p s₁ μ * eLorentzNorm f q s₂ μ`. -/
theorem eLorentzNorm_smul_le {α 𝕜 E : Type*} [MeasurableSpace α] [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (φ : α → 𝕜) (f : α → E)
    {p q r s₁ s₂ s : ℝ≥0∞} (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (hss : s₁⁻¹ + s₂⁻¹ = s⁻¹) (μ : Measure α) :
    eLorentzNorm (φ • f) r s μ ≤
      ENNReal.ofReal (2 ^ (r⁻¹).toReal) * eLorentzNorm φ p s₁ μ * eLorentzNorm f q s₂ μ := by
  rcases eq_or_ne r 0 with rfl | hr0; · simp
  rcases eq_or_ne s 0 with rfl | hs0; · simp
  obtain ⟨hp0, hq0⟩ := ne_zero_of_inv_add_inv_eq_inv hr0 hpqr
  obtain ⟨hs₁0, hs₂0⟩ := ne_zero_of_inv_add_inv_eq_inv hs0 hss
  exact eLorentzNorm_le_of_enorm_mul_le hp0 hq0 hr0 hs₁0 hs₂0 hs0 hpqr hss
    (ae_of_all μ fun x ↦ (eNorm_smul (φ x) (f x)).le)

/-- **Closure of `MeasureTheory.MemLorentz` under pointwise ring multiplication.** -/
theorem MemLorentz.mul {α R : Type*} [MeasurableSpace α] [SeminormedRing R] {μ : Measure α}
    {f g : α → R} {p q r s₁ s₂ s : ℝ≥0∞} (hf : MemLorentz f p s₁ μ) (hg : MemLorentz g q s₂ μ)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (hss : s₁⁻¹ + s₂⁻¹ = s⁻¹) : MemLorentz (f * g) r s μ := by
  rw [memLorentz_iff] at hf hg ⊢
  exact ⟨hf.1.mul hg.1, (eLorentzNorm_mul_le f g hpqr hss μ).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2) hg.2)⟩

/-- **Closure of `MeasureTheory.MemLorentz` under pointwise scalar multiplication.** -/
theorem MemLorentz.smul {α 𝕜 E : Type*} [MeasurableSpace α] [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure α} {φ : α → 𝕜} {f : α → E}
    {p q r s₁ s₂ s : ℝ≥0∞} (hφ : MemLorentz φ p s₁ μ) (hf : MemLorentz f q s₂ μ)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (hss : s₁⁻¹ + s₂⁻¹ = s⁻¹) : MemLorentz (φ • f) r s μ := by
  rw [memLorentz_iff] at hφ hf ⊢
  exact ⟨hφ.1.smul hf.1, (eLorentzNorm_smul_le φ f hpqr hss μ).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ.2) hf.2)⟩

end GeneralHolder

section RadialPowerProfile

private lemma meas_gt_norm_rpow_neg_div
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) {t : ℝ} (ht : 0 < t) :
    μ {x : E | ENNReal.ofReal t < ‖‖x‖ ^ (-(Module.finrank ℝ E : ℝ) / p.toReal)‖ₑ} =
      ENNReal.ofReal (t ^ (-p.toReal)) * μ (Metric.ball 0 1) := by
  have hn_pos : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.2 Module.finrank_pos
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hrpow_swap : ∀ {x y a : ℝ}, 0 < x → 0 < y → 0 < a → (x < y ^ (-a) ↔ y < x ^ (-a⁻¹)) :=
    fun {x y a} hx hy ha ↦ ⟨fun h ↦ by
      have h1 := Real.rpow_lt_rpow hx.le h (inv_pos.2 ha)
      rw [← Real.rpow_mul hy.le, neg_mul, mul_inv_cancel₀ ha.ne', Real.rpow_neg_one] at h1
      simpa only [← Real.rpow_neg hx.le] using (lt_inv_comm₀ (Real.rpow_pos_of_pos hx _) hy).1 h1,
    fun h ↦ by
      have h1 := Real.rpow_lt_rpow hy.le h ha
      rw [← Real.rpow_mul hx.le, neg_mul, inv_mul_cancel₀ ha.ne', Real.rpow_neg_one] at h1
      simpa only [← Real.rpow_neg hy.le] using (lt_inv_comm₀ (Real.rpow_pos_of_pos hy _) hx).1 h1⟩
  have hset : {x : E | ENNReal.ofReal t < ‖‖x‖ ^ (-(Module.finrank ℝ E : ℝ) / p.toReal)‖ₑ} =
      Metric.ball 0 (t ^ (-p.toReal / (Module.finrank ℝ E : ℝ))) \ {0} := by
    ext x; simp only [mem_ofPred_eq, Set.mem_sdiff, Metric.mem_ball, dist_zero_right,
      mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨hx_lt, hx0⟩ ↦ ?_⟩
    · have hx0 : x ≠ 0 := by
        rintro rfl; simp [Real.zero_rpow (div_ne_zero (neg_ne_zero.2 hn_pos.ne') hp_pos.ne')] at hx
      have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx0
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hnx.le _),
        ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hnx _), neg_div] at hx
      exact ⟨by simpa only [inv_div, neg_div] using
        (hrpow_swap ht hnx (div_pos hn_pos hp_pos)).1 hx, hx0⟩
    · have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx0
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hnx.le _),
        ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hnx _), neg_div]
      exact (hrpow_swap ht hnx (div_pos hn_pos hp_pos)).2
        (by simpa only [inv_div, neg_div] using hx_lt)
  rw [hset, measure_sdiff_null (measure_singleton (0 : E)),
    μ.addHaar_ball 0 (Real.rpow_pos_of_pos ht _).le]
  congr 2; rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; field_simp [hn_pos.ne']

/-- **Exact weak-`L^p` norm of the radial power profile on a finite-dimensional Haar space.** On a
nontrivial finite-dimensional real normed space `E` equipped with an additive Haar measure `μ` and
for `0 < p < ∞`,
`eLorentzNorm (fun x : E ↦ ‖x‖ ^ (-finrank ℝ E / p)) p ∞ μ = μ (ball 0 1) ^ (1/p)`. -/
theorem eLorentzNorm_norm_rpow_neg_div_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    eLorentzNorm (fun x : E ↦ ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) / p.toReal)) p ∞ μ =
      μ (Metric.ball 0 1) ^ (p⁻¹).toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ hp0 hptop μ]
  have hconst : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t * μ {x : E | ENNReal.ofReal t <
        ‖‖x‖ ^ (-(Module.finrank ℝ E : ℝ) / p.toReal)‖ₑ} ^ (p⁻¹).toReal =
        μ (Metric.ball 0 1) ^ (p⁻¹).toReal := fun t ht ↦ by
    rw [meas_gt_norm_rpow_neg_div μ hp0 hptop ht,
      ENNReal.mul_rpow_of_nonneg _ _ (ENNReal.toReal_nonneg (a := p⁻¹)), ← mul_assoc,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht _), ← Real.rpow_mul ht.le,
      ENNReal.toReal_inv, neg_mul, mul_inv_cancel₀ hp_pos.ne', Real.rpow_neg_one,
      ENNReal.ofReal_inv_of_pos ht,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top, one_mul]
  exact le_antisymm (iSup₂_le fun t (ht : 0 < t) ↦ (hconst t ht).le)
    (le_iSup₂_of_le 1 (mem_Ioi.2 one_pos) (hconst 1 one_pos).ge)

/-- **Weak-`L^p` membership of the radial power profile across `0 < p ≤ ∞`.** On a nontrivial
finite-dimensional real normed space `E` with additive Haar measure `μ` and any `p ≠ 0` (including
`p = ∞`, where the profile is identically `1`),
`fun x : E ↦ ‖x‖ ^ (-finrank ℝ E / p.toReal)` belongs to `L^{p,∞}(μ)`. -/
theorem memLorentz_norm_rpow_neg_div_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) :
    MemLorentz (fun x : E ↦ ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) / p.toReal)) p ∞ μ := by
  rw [memLorentz_iff]; refine ⟨(measurable_norm.pow_const _).aestronglyMeasurable, ?_⟩
  rcases eq_or_ne p ∞ with rfl | hptop
  · simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero]
    rw [eLorentzNorm_top_top_eq_eLpNormEssSup]
    exact (eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all μ fun _ ↦ by simp)).trans_lt
      ENNReal.one_lt_top
  · rw [eLorentzNorm_norm_rpow_neg_div_top μ hp0 hptop]
    exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg measure_ball_lt_top.ne

/-- **Weak-Lorentz membership of `x ↦ ‖x‖ ^ (-b)` for all `b > 0` on nontrivial Haar spaces.** -/
theorem memLorentz_norm_neg_rpow_top_of_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {b : ℝ} (hb0 : 0 < b) :
    MemLorentz (fun x : E ↦ ‖x‖ ^ (-b)) (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / b)) ∞ μ := by
  have hn_pos : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.2 Module.finrank_pos
  have hp_pos : 0 < (Module.finrank ℝ E : ℝ) / b := div_pos hn_pos hb0
  have hmem := memLorentz_norm_rpow_neg_div_top μ (ENNReal.ofReal_pos.2 hp_pos).ne'
  rwa [ENNReal.toReal_ofReal hp_pos.le,
    show -(Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) / b) = -b by
      field_simp [hn_pos.ne', hb0.ne']] at hmem

/-- **Weak-Lorentz membership of Riesz-type radial profiles `x ↦ ‖x‖ ^ (-b)` (`0 < b < n`).** Note
that `0 < b < finrank ℝ E` implies `Nontrivial E` and places `p = finrank ℝ E / b` in `(1, ∞)`. -/
theorem memLorentz_norm_neg_rpow_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {b : ℝ} (hb0 : 0 < b) (hbn : b < (Module.finrank ℝ E : ℝ)) :
    MemLorentz (fun x : E ↦ ‖x‖ ^ (-b)) (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / b)) ∞ μ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.1 (hb0.trans hbn))
  exact memLorentz_norm_neg_rpow_top_of_pos μ hb0

/-- **Sharpness of weak-`L^p` for radial power profiles (`eLorentzNorm = ∞` for `0 < q < ∞`).**
On any nontrivial finite-dimensional real normed space `E` with additive Haar measure `μ` and any
`0 < p < ∞`, `0 < q < ∞`, `eLorentzNorm (fun x : E ↦ ‖x‖ ^ (-finrank ℝ E / p)) p q μ = ∞`. -/
theorem eLorentzNorm_norm_rpow_neg_div_eq_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hq0 : q ≠ 0) (hqtop : q ≠ ∞) :
    eLorentzNorm (fun x : E ↦ ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) / p.toReal)) p q μ = ∞ := by
  set f : E → ℝ := fun x ↦ ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) / p.toReal)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hω_pos : 0 < (μ (Metric.ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  set ωr : ℝ := (μ (Metric.ball (0 : E) 1)).toReal
  set c₀ : ℝ≥0∞ := ENNReal.ofReal ((ωr / 2) ^ (p⁻¹).toReal)
  have hrearr_ge : ∀ s : ℝ, 0 < s →
      c₀ ≤ ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s := fun s hs ↦ by
    set t : ℝ := (ωr / (2 * s)) ^ (p⁻¹).toReal
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hω_pos (by positivity)) _
    have hlt : ENNReal.ofReal t < μ.decreasingRearrangement (‖f ·‖ₑ) s := by
      rw [μ.lt_decreasingRearrangement_iff, meas_gt_norm_rpow_neg_div μ hp0 hptop ht_pos,
        show t ^ (-p.toReal) = 2 * s / ωr by
          dsimp [t]; rw [← Real.rpow_mul (div_pos hω_pos (by positivity)).le, ENNReal.toReal_inv,
            show p.toReal⁻¹ * -p.toReal = -1 by field_simp [hp_pos.ne'],
            Real.rpow_neg_one, inv_div],
        ← ENNReal.ofReal_toReal (a := μ (Metric.ball 0 1)) measure_ball_lt_top.ne,
        ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hω_pos.ne',
        ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      linarith
    have heq_c₀ : c₀ = ENNReal.ofReal s ^ (p⁻¹).toReal * ENNReal.ofReal t := by
      dsimp only [c₀, t]
      rw [ENNReal.ofReal_rpow_of_pos hs, ← ENNReal.ofReal_mul (by positivity),
        ← Real.mul_rpow hs.le (by positivity)]
      congr 2; field_simp [hs.ne']
    exact heq_c₀ ▸ mul_le_mul_right hlt.le _
  have hc_ne : c₀ ^ q.toReal ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (half_pos hω_pos) _))
      ENNReal.ofReal_ne_top).ne'
  have hint_top : ∫⁻ s in Ioi (0 : ℝ),
      (ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s) ^ q.toReal *
        (ENNReal.ofReal s)⁻¹ = ∞ :=
    top_le_iff.1 <| (by rw [lintegral_const_mul _ ENNReal.measurable_ofReal.fun_inv,
      lintegral_Ioo_ofReal_inv_eq_top one_pos, ENNReal.mul_top hc_ne] :
        ∞ = ∫⁻ s in Ioo (0 : ℝ) 1, c₀ ^ q.toReal * (ENNReal.ofReal s)⁻¹).le.trans
      ((setLIntegral_mono ((((ENNReal.measurable_ofReal.pow_const _).mul
        (μ.measurable_decreasingRearrangement _)).pow_const _).mul
        ENNReal.measurable_ofReal.fun_inv) fun s (hs : s ∈ Ioo (0 : ℝ) 1) ↦
          mul_le_mul_left (ENNReal.rpow_le_rpow (hrearr_ge s hs.1) hq_pos.le) _).trans
        (lintegral_mono_set Ioo_subset_Ioi_self))
  rw [eLorentzNorm_eq_lintegral_rpow f hp0 hq0 hqtop μ, hint_top,
    ENNReal.top_rpow_of_pos (ENNReal.toReal_inv q ▸ inv_pos.2 hq_pos)]

end RadialPowerProfile

section MixedCalderonContraction

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

private lemma maximalRearrangement_prod_right_measurable [SFinite ν] {f : α × β → ℝ≥0∞}
    (hf : Measurable f) :
    Measurable fun p : α × ℝ ↦ ν.maximalRearrangement (fun b ↦ f (p.1, b)) p.2 := by
  have heq : ∀ (g : β → ℝ≥0∞) (t : ℝ),
      ν.maximalRearrangement g t = ∫⁻ u in Ioo (0 : ℝ) 1, ν.decreasingRearrangement g (u * t) :=
    fun g t ↦ by
      rcases le_or_gt t 0 with ht | ht
      · rw [ν.maximalRearrangement_of_nonpos g ht, setLIntegral_congr_fun measurableSet_Ioo
            (g := fun _ ↦ essSup g ν) fun u hu ↦
            ν.decreasingRearrangement_of_nonpos g (mul_nonpos_of_nonneg_of_nonpos hu.1.le ht),
          setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
      · exact ν.maximalRearrangement_eq_lintegral_Ioo_zero_one g ht
  simp_rw [heq]
  exact ((_root_.PaperLib.MeasureTheory.Measurable.decreasingRearrangement_prod_right
    (ν := ν) hf).comp
    ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.mul (measurable_snd.comp measurable_fst)))).lintegral_prod_right'
        (ν := volume.restrict (Ioo (0 : ℝ) 1))

private lemma iSup_Ioi_mul_antitone_eq_rat {g : ℝ → ℝ≥0∞} (hg : Antitone g) (c : ℝ) :
    (⨆ s ∈ Ioi (0 : ℝ), ENNReal.ofReal s ^ c * g s) =
      ⨆ q : {q : ℚ // 0 < q}, ENNReal.ofReal (q.1 : ℝ) ^ c * g (q.1 : ℝ) := by
  refine le_antisymm (iSup₂_le fun s (hs : 0 < s) ↦ le_of_forall_lt fun b hb ↦ ?_)
    (iSup_le fun q ↦ le_iSup₂_of_le (q.1 : ℝ) (mem_Ioi.2 (by exact_mod_cast q.2)) le_rfl)
  by_cases hgs : g s = 0; · simp [hgs] at hb
  rcases eq_or_ne (g s) ∞ with htop | htop
  · obtain ⟨q, hq0, hqs⟩ := exists_rat_btwn hs
    have hgq : g (q : ℝ) = ∞ := top_le_iff.1 (htop ▸ hg hqs.le)
    have hle : ENNReal.ofReal (q : ℝ) ^ c * g (q : ℝ) = ∞ := by
      rw [hgq,
        ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hq0) ENNReal.ofReal_ne_top).ne']
    exact ((hb.trans_le le_top).trans_eq hle.symm).trans_le
      (le_iSup (fun r : {q : ℚ // 0 < q} ↦ ENNReal.ofReal (r.1 : ℝ) ^ c * g (r.1 : ℝ))
        ⟨q, by exact_mod_cast hq0⟩)
  · have hcont : ContinuousAt (fun t : ℝ ↦ ENNReal.ofReal t ^ c * g s) s :=
      ENNReal.Tendsto.mul_const ((ENNReal.continuous_rpow_const (y := c)).continuousAt.comp
        ENNReal.continuous_ofReal.continuousAt) (Or.inr htop)
    obtain ⟨δ, _, hδ⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (lt_mem_nhds hb))
    obtain ⟨q, haq, hqs⟩ := exists_rat_btwn (max_lt (half_lt_self hs) (by linarith : s - δ / 2 < s))
    have hdist : dist (q : ℝ) s < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 hqs), neg_sub]
      linarith [le_max_right (s / 2) (s - δ / 2)]
    exact ((hδ hdist).trans_le (mul_le_mul_right (hg hqs.le) _)).trans_le
      (le_iSup (fun r : {q : ℚ // 0 < q} ↦ ENNReal.ofReal (r.1 : ℝ) ^ c * g (r.1 : ℝ))
        ⟨q, by exact_mod_cast (lt_of_lt_of_le (half_pos hs) (le_max_left _ _)).trans haq⟩)

private lemma aemeasurable_eMaximalLorentzNorm_prod_right [SFinite ν]
    {E : Type*} [TopologicalSpace E] [ContinuousENorm E] {f : α × β → E}
    (hf : AEStronglyMeasurable f (μ.prod ν)) (p q : ℝ≥0∞) :
    AEMeasurable (fun a : α ↦ eMaximalLorentzNorm (fun b ↦ f (a, b)) p q ν) μ := by
  have hmeas : Measurable fun a : α ↦ eMaximalLorentzNorm (fun b ↦ ‖hf.mk f (a, b)‖ₑ) p q ν := by
    by_cases hp0 : p = 0; · subst hp0; simp [measurable_const]
    by_cases hq0 : q = 0; · subst hq0; simp [measurable_const]
    have hmax := maximalRearrangement_prod_right_measurable (ν := ν)
      (continuous_eNorm.measurable.comp hf.stronglyMeasurable_mk.eNorm)
    rcases eq_or_ne q ∞ with rfl | hqtop
    · simp_rw [eMaximalLorentzNorm_top_right _ hp0 ν,
        iSup_Ioi_mul_antitone_eq_rat (ν.antitone_maximalRearrangement _) _]
      exact Measurable.iSup fun _ ↦
        measurable_const.mul (hmax.comp (measurable_id.prodMk measurable_const))
    · simp_rw [eMaximalLorentzNorm_eq_lintegral_rpow _ hp0 hq0 hqtop ν]
      exact ((((((ENNReal.measurable_ofReal.comp measurable_snd).pow_const _).mul
        hmax).pow_const _).mul (ENNReal.measurable_ofReal.comp measurable_snd).fun_inv
        ).lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).pow_const _
  refine hmeas.aemeasurable.congr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hf.ae_eq_mk] with a ha
  exact ((equimeasurableENorm_iff.2 fun _ ↦ by simp).eMaximalLorentzNorm_eq p q).trans
    (eMaximalLorentzNorm_congr_ae (Filter.EventuallyEq.symm ha) p q)

private lemma eMaximalLorentzNorm_iSup_monotone {u : ℕ → β → ℝ≥0∞} (hmono : Monotone u)
    {r q : ℝ≥0∞} (hr0 : r ≠ 0) (hq0 : q ≠ 0) :
    eMaximalLorentzNorm (fun b ↦ ⨆ n, u n b) r q ν = ⨆ n, eMaximalLorentzNorm (u n) r q ν := by
  have hrearr : ∀ t : ℝ, ν.decreasingRearrangement (fun b ↦ ⨆ n, u n b) t =
      ⨆ n, ν.decreasingRearrangement (u n) t := fun t ↦ by
    refine le_antisymm (le_of_forall_lt fun c hc ↦ ?_)
      (iSup_le fun n ↦ ν.decreasingRearrangement_mono (fun b ↦ le_iSup (fun k ↦ u k b) n) t)
    rw [Measure.lt_decreasingRearrangement_iff,
      show {b | c < ⨆ n, u n b} = ⋃ n, {b | c < u n b} by ext b; simp [lt_iSup_iff],
      (show Monotone fun n ↦ {b | c < u n b} from
        fun _ _ hmn _ hb ↦ hb.trans_le (hmono hmn _)).measure_iUnion] at hc
    obtain ⟨n, hn⟩ := lt_iSup_iff.1 hc
    exact (ν.lt_decreasingRearrangement_iff.2 hn).trans_le
      (le_iSup (fun k ↦ ν.decreasingRearrangement (u k) t) n)
  have hmax : ∀ t : ℝ, 0 < t → ν.maximalRearrangement (‖(fun b ↦ ⨆ n, u n b) ·‖ₑ) t =
      ⨆ n, ν.maximalRearrangement (‖u n ·‖ₑ) t := fun t ht ↦ by
    simp only [eNorm_eq_self, ν.maximalRearrangement_of_pos _ ht, hrearr]
    rw [lintegral_iSup (fun n ↦ ν.measurable_decreasingRearrangement (u n))
      (fun m n hmn s ↦ ν.decreasingRearrangement_mono (hmono hmn) s), ENNReal.mul_iSup]
  rcases eq_or_ne q ∞ with rfl | hqtop
  · simp_rw [eMaximalLorentzNorm_top_right _ hr0 ν]
    refine le_antisymm (iSup₂_le fun t (ht : 0 < t) ↦ ?_)
      (iSup_le fun n ↦ iSup₂_mono fun t (ht : 0 < t) ↦ mul_le_mul_right
        (by rw [hmax t ht]; exact le_iSup (fun k ↦ ν.maximalRearrangement (‖u k ·‖ₑ) t) n) _)
    rw [hmax t ht, ENNReal.mul_iSup]; exact iSup_mono fun n ↦ le_iSup₂_of_le t ht le_rfl
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    simp_rw [eMaximalLorentzNorm_eq_lintegral_rpow _ hr0 hq0 hqtop ν]
    set G : ℕ → ℝ → ℝ≥0∞ := fun n s ↦
      (ENNReal.ofReal s ^ (r⁻¹).toReal * ν.maximalRearrangement (‖u n ·‖ₑ) s) ^ q.toReal *
        (ENNReal.ofReal s)⁻¹
    have hcongr : ∫⁻ s in Ioi (0 : ℝ),
        (ENNReal.ofReal s ^ (r⁻¹).toReal *
          ν.maximalRearrangement (‖(fun b ↦ ⨆ n, u n b) ·‖ₑ) s) ^ q.toReal *
          (ENNReal.ofReal s)⁻¹ = ∫⁻ s in Ioi (0 : ℝ), ⨆ n, G n s :=
      setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
        rw [hmax s hs, ENNReal.mul_iSup, ENNReal.iSup_rpow_of_pos hq_pos, ENNReal.iSup_mul]
    rw [hcongr, lintegral_iSup (f := G)
      (fun n ↦ (((ENNReal.measurable_ofReal.pow_const _).mul
        (ν.measurable_maximalRearrangement _)).pow_const _).mul ENNReal.measurable_ofReal.fun_inv)
      (fun m n hmn s ↦ mul_le_mul_left (ENNReal.rpow_le_rpow
        (mul_le_mul_right (ν.maximalRearrangement_mono (by simpa using hmono hmn) s) _)
        hq_pos.le) _), ENNReal.iSup_rpow_of_pos (ENNReal.toReal_inv q ▸ inv_pos.2 hq_pos)]

private lemma eMaximalLorentzNorm_tsum_enorm_le {E : Type*} [SeminormedAddCommGroup E]
    {r q : ℝ≥0∞} (hr0 : r ≠ 0) (hq1 : 1 ≤ q) {f : ℕ → β → E}
    (hf : ∀ n, AEStronglyMeasurable (f n) ν) :
    eMaximalLorentzNorm (fun y ↦ ∑' n, ‖f n y‖ₑ) r q ν ≤ ∑' n, eMaximalLorentzNorm (f n) r q ν := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  set u : ℕ → β → ℝ≥0∞ := fun N y ↦ ∑ n ∈ Finset.range N, ‖f n y‖ₑ
  rw [show (fun y ↦ ∑' n, ‖f n y‖ₑ) = fun y ↦ ⨆ N, u N y from
      funext fun _ ↦ ENNReal.tsum_eq_iSup_nat,
    eMaximalLorentzNorm_iSup_monotone
      (fun m n hmn y ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hmn)) hr0 hq0]
  refine iSup_le fun N ↦ ?_
  set uR : ℕ → β → ℝ := fun k y ↦ ∑ n ∈ Finset.range k, ‖f n y‖
  have hfin : ∀ k : ℕ, eMaximalLorentzNorm (uR k) r q ν ≤
      ∑ n ∈ Finset.range k, eMaximalLorentzNorm (f n) r q ν := fun k ↦ by
    induction k with
    | zero => rw [show uR 0 = (0 : β → ℝ) by ext y; simp [uR], eMaximalLorentzNorm_zero]; simp
    | succ k ih =>
      have hsucc : uR (k + 1) = uR k + fun y ↦ ‖f k y‖ := by ext y; simp [uR, Finset.sum_range_succ]
      have hfk_eq : eMaximalLorentzNorm (fun y ↦ ‖f k y‖) r q ν = eMaximalLorentzNorm (f k) r q ν :=
        (equimeasurableENorm_iff.2 fun _ ↦ by
          congr 1; ext y; simp [← ofReal_norm]).eMaximalLorentzNorm_eq r q
      rw [hsucc, Finset.sum_range_succ]
      exact (eMaximalLorentzNorm_add_le hr0 hq1
        (Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ (hf n).norm) (hf k).norm).trans
        (by rw [hfk_eq]; exact add_le_add ih le_rfl)
  have hu_eq : EquimeasurableENorm (u N) ν (uR N) ν :=
    equimeasurableENorm_iff.2 fun _ ↦ by
      congr 1; ext y; simp only [mem_ofPred_eq, u, uR, eNorm_eq_self, ← ofReal_norm]
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
  rw [hu_eq.eMaximalLorentzNorm_eq]; exact (hfin N).trans (sum_le_tsum _)

/-- **Countable subadditivity of Calderón's maximal Lorentz functional.** For `1 < r`, `1 ≤ q`, a
`ν`-almost everywhere strongly measurable mapping `g : β → E`, and a sequence of `ν`-almost
everywhere strongly measurable mappings `f : ℕ → β → E` into a seminormed additive commutative
group satisfying `‖g y‖ₑ ≤ ∑' n, ‖f n y‖ₑ` for `ν`-almost every `y`,
`eMaximalLorentzNorm g r q ν ≤ ∑' n, eMaximalLorentzNorm (f n) r q ν`. -/
theorem eMaximalLorentzNorm_tsum_le {E : Type*} [SeminormedAddCommGroup E]
    {r q : ℝ≥0∞} (hr1 : 1 < r) (hq1 : 1 ≤ q) {g : β → E} {f : ℕ → β → E}
    (hg_meas : AEStronglyMeasurable g ν) (hf : ∀ n, AEStronglyMeasurable (f n) ν)
    (hg : ∀ᵐ y ∂ν, ‖g y‖ₑ ≤ ∑' n, ‖f n y‖ₑ) :
    eMaximalLorentzNorm g r q ν ≤ ∑' n, eMaximalLorentzNorm (f n) r q ν := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr1).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  set S : β → ℝ≥0∞ := fun y ↦ ∑' n, ‖f n y‖ₑ
  have hsub : Submajorizes (‖g ·‖ₑ) ν S ν :=
    (submajorizes_iff_forall_lintegral_sub_le hg_meas.eNorm
      (AEMeasurable.tsum fun n ↦ (hf n).eNorm)).2 fun c ↦
        lintegral_mono_ae (hg.mono fun y hy ↦ tsub_le_tsub_right hy c)
  have hmax_le : ∀ t : ℝ, 0 < t → ν.maximalRearrangement (‖g ·‖ₑ) t ≤
      ν.maximalRearrangement (‖S ·‖ₑ) t := fun t ht ↦ by
    simpa only [eNorm_eq_self] using (submajorizes_iff_maximalRearrangement_le.1 hsub) t ht
  refine (?_ : eMaximalLorentzNorm g r q ν ≤ eMaximalLorentzNorm S r q ν).trans
    (eMaximalLorentzNorm_tsum_enorm_le hr0 hq1 hf)
  rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [eMaximalLorentzNorm_top_right g hr0 ν, eMaximalLorentzNorm_top_right S hr0 ν]
    exact iSup₂_mono fun t (ht : 0 < t) ↦ mul_le_mul_right (hmax_le t ht) _
  · rw [eMaximalLorentzNorm_eq_lintegral_rpow g hr0 hq0 hqtop ν,
      eMaximalLorentzNorm_eq_lintegral_rpow S hr0 hq0 hqtop ν]
    exact ENNReal.rpow_le_rpow (setLIntegral_mono' measurableSet_Ioi fun t ht ↦
      mul_le_mul_left (ENNReal.rpow_le_rpow (mul_le_mul_right (hmax_le t ht) _)
        ENNReal.toReal_nonneg) _) ENNReal.toReal_nonneg

private lemma ae_lt_top_of_eMaximalLorentzNorm_lt_top {g : β → ℝ≥0∞} {r q : ℝ≥0∞}
    (hr1 : 1 < r) (hq1 : 1 ≤ q) (hfin : eMaximalLorentzNorm g r q ν < ∞) : ∀ᵐ b ∂ν, g b < ∞ := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr1).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hweak : eLorentzNorm g r ∞ ν < ∞ :=
    (eLorentzNorm_le_of_exponent_le_full g hr0 hq0 le_top ν).trans_lt (ENNReal.mul_lt_top
      (by split_ifs <;> [exact ENNReal.one_lt_top; exact ENNReal.ofReal_lt_top])
      ((eLorentzNorm_le_eMaximalLorentzNorm g r q ν).trans_lt hfin))
  rcases eq_or_ne r ∞ with rfl | hrtop
  · rw [eLorentzNorm_top_top_eq_eLpNormEssSup, eLpNormEssSup_eq_essSup_eNorm] at hweak
    filter_upwards [ENNReal.ae_le_essSup g] with b hb; exact hb.trans_lt (by simpa using hweak)
  · have hrinv_pos : 0 < (r⁻¹).toReal :=
      ENNReal.toReal_inv r ▸ inv_pos.2 (ENNReal.toReal_pos hr0 hrtop)
    rw [ae_iff]; simp only [not_lt, top_le_iff]; by_contra hc_ne
    have hmul_le : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * ν {b | g b = ∞} ^ (r⁻¹).toReal ≤
        eLorentzNorm g r ∞ ν := fun n ↦ by
      rw [eLorentzNorm_top_right_eq_iSup_meas_lt g hr0 hrtop ν,
        show ((n + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) + 1) by
          rw [← Nat.cast_add_one, ENNReal.ofReal_natCast]]
      have hsub : {b | g b = ∞} ⊆ {b | ENNReal.ofReal ((n : ℝ) + 1) < ‖g b‖ₑ} :=
        fun b (hb : g b = ∞) ↦ by simp [hb]
      exact (mul_le_mul_right (ENNReal.rpow_le_rpow (measure_mono hsub) hrinv_pos.le) _).trans
        (le_iSup₂_of_le ((n : ℝ) + 1) (mem_Ioi.2 (by positivity)) le_rfl)
    have hsup_top : (⨆ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞)) = ∞ :=
      top_le_iff.1 (ENNReal.iSup_natCast ▸ iSup_le fun n : ℕ ↦
        (Nat.cast_le.2 (Nat.le_succ n)).trans (le_iSup (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ≥0∞)) n))
    have hc_pow_ne : ν {b | g b = ∞} ^ (r⁻¹).toReal ≠ 0 := by
      rcases eq_or_ne (ν {b | g b = ∞}) ∞ with htop | hntop
      · rw [htop, ENNReal.top_rpow_of_pos hrinv_pos]; exact ENNReal.top_ne_zero
      · exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hc_ne) hntop).ne'
    exact hweak.not_ge <| by
      calc (∞ : ℝ≥0∞)
          = (⨆ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞)) * ν {b | g b = ∞} ^ (r⁻¹).toReal := by
            rw [hsup_top, ENNReal.top_mul hc_pow_ne]
        _ = ⨆ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * ν {b | g b = ∞} ^ (r⁻¹).toReal := by
            rw [ENNReal.iSup_mul]
        _ ≤ eLorentzNorm g r ∞ ν := iSup_le hmul_le

private lemma eLpNorm_tsum_ennreal_le {γ : ℝ≥0∞} (hγ1 : 1 ≤ γ) {φ : ℕ → α → ℝ≥0∞}
    (hφ : ∀ n, AEMeasurable (φ n) μ) :
    eLpNorm (fun a ↦ ∑' n, φ n a) γ μ ≤ ∑' n, eLpNorm (φ n) γ μ := by
  set S : ℕ → α → ℝ≥0∞ := fun K a ↦ ∑ n ∈ Finset.range K, φ n a
  rw [show (fun a ↦ ∑' n, φ n a) = fun a ↦ ⨆ K, S K a from funext fun _ ↦ ENNReal.tsum_eq_iSup_nat,
    eLpNorm_iSup_eq_iSup_eLpNorm (f := S) (fun K ↦ Finset.aemeasurable_fun_sum _ fun n _ ↦ hφ n)
      (ae_of_all μ fun _ _ _ hmn ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hmn))]
  refine iSup_le fun K ↦ ?_
  rw [show S K = ∑ n ∈ Finset.range K, φ n by ext a; simp [S]]
  exact (eLpNorm_sum_le hγ1).trans (sum_le_tsum _)

private lemma mixedCalderonNorm_tsum_le [SFinite ν] {F : Type*} [NormedAddCommGroup F]
    {γ r q : ℝ≥0∞} (hγ1 : 1 ≤ γ) (hr1 : 1 < r) (hq1 : 1 ≤ q) {g : α → β → F} {f : ℕ → α → β → F}
    (hg_meas : AEStronglyMeasurable (Function.uncurry g) (μ.prod ν))
    (hf_meas : ∀ n, AEStronglyMeasurable (Function.uncurry (f n)) (μ.prod ν))
    (hdom : ∀ᵐ z ∂(μ.prod ν), ‖g z.1 z.2‖ₑ ≤ ∑' n, ‖f n z.1 z.2‖ₑ) :
    eLpNorm (fun a ↦ eMaximalLorentzNorm (g a) r q ν) γ μ ≤
      ∑' n, eLpNorm (fun a ↦ eMaximalLorentzNorm (f n a) r q ν) γ μ := by
  have hg_sec : AEStronglyMeasurable (fun a ↦ eMaximalLorentzNorm (g a) r q ν) μ :=
    (aemeasurable_eMaximalLorentzNorm_prod_right hg_meas r q).aestronglyMeasurable
  have hae_le : ∀ᵐ a ∂μ,
      eMaximalLorentzNorm (g a) r q ν ≤ ∑' n, eMaximalLorentzNorm (f n a) r q ν := by
    filter_upwards [hg_meas.prodMk_left, ae_all_iff.2 fun n ↦ (hf_meas n).prodMk_left,
      Measure.ae_ae_of_ae_prod hdom] with a hga hfa ha_dom
    exact eMaximalLorentzNorm_tsum_le hr1 hq1 hga hfa ha_dom
  exact (eLpNorm_mono_eNorm_ae hg_sec (hae_le.mono fun _ ha ↦ by simpa using ha)).trans
    (eLpNorm_tsum_ennreal_le hγ1 fun n ↦
      aemeasurable_eMaximalLorentzNorm_prod_right (hf_meas n) r q)

private lemma mixedCalderonNorm_add_le [SFinite ν] {F : Type*} [NormedAddCommGroup F]
    {γ r q : ℝ≥0∞} (hγ1 : 1 ≤ γ) (hr1 : 1 < r) (hq1 : 1 ≤ q) {u v : α → β → F}
    (hu : AEStronglyMeasurable (Function.uncurry u) (μ.prod ν))
    (hv : AEStronglyMeasurable (Function.uncurry v) (μ.prod ν)) :
    eLpNorm (fun a ↦ eMaximalLorentzNorm (u a + v a) r q ν) γ μ ≤
      eLpNorm (fun a ↦ eMaximalLorentzNorm (u a) r q ν) γ μ +
        eLpNorm (fun a ↦ eMaximalLorentzNorm (v a) r q ν) γ μ := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr1).ne'
  have huv_sec : AEStronglyMeasurable (fun a ↦ eMaximalLorentzNorm (u a + v a) r q ν) μ :=
    (aemeasurable_eMaximalLorentzNorm_prod_right (hu.add hv) r q).aestronglyMeasurable
  refine (eLpNorm_mono_eNorm_ae huv_sec (g := (fun a ↦ eMaximalLorentzNorm (u a) r q ν) +
      fun a ↦ eMaximalLorentzNorm (v a) r q ν) ?_).trans (eLpNorm_add_le hγ1)
  filter_upwards [hu.prodMk_left, hv.prodMk_left] with a hua hva
  simpa using eMaximalLorentzNorm_add_le hr0 hq1 hua hva

private lemma ae_eq_zero_of_mixedCalderonNorm_eq_zero [SFinite ν]
    {F : Type*} [NormedAddCommGroup F] {γ r q : ℝ≥0∞}
    (hγ1 : 1 ≤ γ) (hr1 : 1 < r) (hq1 : 1 ≤ q) {w : α → β → F}
    (hw : AEStronglyMeasurable (Function.uncurry w) (μ.prod ν))
    (h0 : eLpNorm (fun a ↦ eMaximalLorentzNorm (w a) r q ν) γ μ = 0) :
    Function.uncurry w =ᵐ[μ.prod ν] 0 := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr1).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hae_zero : ∀ᵐ a ∂μ, eMaximalLorentzNorm (w a) r q ν = 0 :=
    (eLpNorm_eq_zero_iff (zero_lt_one.trans_le hγ1).ne').1 h0
  set W := hw.mk (Function.uncurry w)
  have hW_meas : MeasurableSet {z : α × β | W z = 0} := by
    convert measurableSet_eq_fun hw.stronglyMeasurable_mk.norm.measurable
      (measurable_const (a := (0 : ℝ))) using 1; ext z; simp [W]
  refine hw.ae_eq_mk.trans ?_; change ∀ᵐ z ∂(μ.prod ν), W z = 0
  rw [Measure.ae_prod_iff_ae_ae hW_meas]
  filter_upwards [hae_zero, Measure.ae_ae_of_ae_prod hw.ae_eq_mk] with a ha0 ha_mk
  have hlor0 : eLorentzNorm (w a) r q ν = 0 :=
    nonpos_iff_eq_zero.1 ((eLorentzNorm_le_eMaximalLorentzNorm (w a) r q ν).trans_eq ha0)
  have hrearr0 : ∀ s > 0, ν.decreasingRearrangement (‖w a ·‖ₑ) s = 0 := fun s hs ↦
    decreasingRearrangement_eq_zero_of_eLorentzNorm_eq_zero hr0 hq0 hlor0 hs
  have hess0 : essSup (‖w a ·‖ₑ) ν = 0 :=
    tendsto_nhds_unique (ν.tendsto_decreasingRearrangement_nhdsGT_zero (‖w a ·‖ₑ))
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (hrearr0 s hs).symm))
  filter_upwards [ENNReal.ae_le_essSup (‖w a ·‖ₑ), ha_mk] with b hb hb_mk
  have hwb : w a b = W (a, b) := hb_mk
  rw [← hwb, ← eNorm_eq_zero]; exact nonpos_iff_eq_zero.1 (hb.trans_eq hess0)

private lemma ae_summable_norm_of_tsum_mixedCalderonNorm_lt_top [SFinite ν]
    {F : Type*} [NormedAddCommGroup F] {γ r q : ℝ≥0∞}
    (hγ1 : 1 ≤ γ) (hr1 : 1 < r) (hq1 : 1 ≤ q) {d : ℕ → α → β → F}
    (hd_meas : ∀ n, AEStronglyMeasurable (Function.uncurry (d n)) (μ.prod ν))
    (hsum : (∑' n : ℕ, eLpNorm (fun a ↦ eMaximalLorentzNorm (d n a) r q ν) γ μ) < ∞) :
    ∀ᵐ z ∂(μ.prod ν), Summable (fun n ↦ ‖d n z.1 z.2‖) := by
  set D : ℕ → α × β → F := fun n ↦ (hd_meas n).mk (Function.uncurry (d n))
  set T : α × β → ℝ≥0∞ := fun z ↦ ∑' n : ℕ, ‖D n z‖ₑ
  have hT_meas : Measurable T := Measurable.tsum fun n ↦ (hd_meas n).stronglyMeasurable_mk.eNorm
  set φ : ℕ → α → ℝ≥0∞ := fun n a ↦ eMaximalLorentzNorm (fun b ↦ D n (a, b)) r q ν
  have hφ_eq : ∀ n, eLpNorm (φ n) γ μ =
      eLpNorm (fun a ↦ eMaximalLorentzNorm (d n a) r q ν) γ μ := fun n ↦
    eLpNorm_congr_ae ((Measure.ae_ae_of_ae_prod (hd_meas n).ae_eq_mk).mono fun _ ha ↦
      eMaximalLorentzNorm_congr_ae (Filter.EventuallyEq.symm ha) r q)
  have hT_norm : MemLp (fun a ↦ eMaximalLorentzNorm (fun b ↦ T (a, b)) r q ν) γ μ := by
    rw [memLp_iff]
    refine (eLpNorm_mono_eNorm (g := fun a ↦ ∑' n, φ n a)
      (aemeasurable_eMaximalLorentzNorm_prod_right hT_meas.aestronglyMeasurable r
        q).aestronglyMeasurable fun a ↦ by
      rw [eNorm_eq_self]
      exact eMaximalLorentzNorm_tsum_enorm_le (zero_lt_one.trans hr1).ne' hq1 fun n ↦
        ((hd_meas n).stronglyMeasurable_mk.comp_measurable
          measurable_prodMk_left).aestronglyMeasurable).trans_lt ?_
    exact (eLpNorm_tsum_ennreal_le hγ1 fun n ↦ aemeasurable_eMaximalLorentzNorm_prod_right
      (hd_meas n).stronglyMeasurable_mk.aestronglyMeasurable r q).trans_lt
      (tsum_congr hφ_eq ▸ hsum)
  have hae_T_fin : ∀ᵐ z ∂(μ.prod ν), T z < ∞ := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt hT_meas measurable_const)]
    filter_upwards [hT_norm.ae_enorm_lt_top (zero_lt_one.trans_le hγ1).ne'] with a ha
    exact ae_lt_top_of_eMaximalLorentzNorm_lt_top hr1 hq1 (by simpa using ha)
  filter_upwards [hae_T_fin, ae_all_iff.2 fun n ↦ (hd_meas n).ae_eq_mk] with z hz hdz
  have hlt : (∑' n : ℕ, ‖d n z.1 z.2‖ₑ) < ∞ := by
    rwa [tsum_congr fun n ↦ by change ‖Function.uncurry (d n) z‖ₑ = ‖D n z‖ₑ; rw [hdz n]]
  exact (ENNReal.summable_toReal hlt.ne).congr fun n ↦ by simp

/-- **Mixed Calderón–Lorentz Riesz–Fischer contraction theorem.** Let `1 ≤ γ ≤ ∞`, `1 < r ≤ ∞`,
`1 ≤ q ≤ ∞`, `0 ≤ R`, and `0 ≤ θ < 1`, and let `ν` be `s`-finite and `F` be a Banach space. Any
self-map `Φ` of the closed ball of radius `R` in `L^γ(μ; L^{r,q}_{**}(ν))` that is `θ`-contractive
with respect to `u ↦ eLpNorm (fun a ↦ eMaximalLorentzNorm (u a) r q ν) γ μ` admits a fixed point
`u` in the ball, unique up to `(μ.prod ν)`-almost-everywhere equality among all fixed points in the
ball. -/
theorem exists_mixed_calderon_lorentz_fixedPoint
    {F : Type*} [SFinite ν] [NormedAddCommGroup F] [CompleteSpace F]
    {γ r q : ℝ≥0∞} (hγ1 : 1 ≤ γ) (hr1 : 1 < r) (hq1 : 1 ≤ q)
    {R θ : ℝ} (hR : 0 ≤ R) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {Φ : (α → β → F) → (α → β → F)}
    (hmap : ∀ u,
      (AEStronglyMeasurable (Function.uncurry u) (μ.prod ν) ∧
        eLpNorm (fun a ↦ eMaximalLorentzNorm (u a) r q ν) γ μ ≤ ENNReal.ofReal R) →
      (AEStronglyMeasurable (Function.uncurry (Φ u)) (μ.prod ν) ∧
        eLpNorm (fun a ↦ eMaximalLorentzNorm (Φ u a) r q ν) γ μ ≤ ENNReal.ofReal R))
    (hcontr : ∀ u v,
      (AEStronglyMeasurable (Function.uncurry u) (μ.prod ν) ∧
        eLpNorm (fun a ↦ eMaximalLorentzNorm (u a) r q ν) γ μ ≤ ENNReal.ofReal R) →
      (AEStronglyMeasurable (Function.uncurry v) (μ.prod ν) ∧
        eLpNorm (fun a ↦ eMaximalLorentzNorm (v a) r q ν) γ μ ≤ ENNReal.ofReal R) →
      eLpNorm (fun a ↦ eMaximalLorentzNorm (Φ u a - Φ v a) r q ν) γ μ ≤
        ENNReal.ofReal θ * eLpNorm (fun a ↦ eMaximalLorentzNorm (u a - v a) r q ν) γ μ) :
    ∃ u : α → β → F,
      (AEStronglyMeasurable (Function.uncurry u) (μ.prod ν) ∧
        eLpNorm (fun a ↦ eMaximalLorentzNorm (u a) r q ν) γ μ ≤ ENNReal.ofReal R) ∧
      Function.uncurry (Φ u) =ᵐ[μ.prod ν] Function.uncurry u ∧
      ∀ v : α → β → F,
        (AEStronglyMeasurable (Function.uncurry v) (μ.prod ν) ∧
          eLpNorm (fun a ↦ eMaximalLorentzNorm (v a) r q ν) γ μ ≤ ENNReal.ofReal R) →
        Function.uncurry (Φ v) =ᵐ[μ.prod ν] Function.uncurry v →
        Function.uncurry v =ᵐ[μ.prod ν] Function.uncurry u := by
  set inBall : (α → β → F) → Prop := fun w ↦
    AEStronglyMeasurable (Function.uncurry w) (μ.prod ν) ∧
      eLpNorm (fun a ↦ eMaximalLorentzNorm (w a) r q ν) γ μ ≤ ENNReal.ofReal R
  set N : (α → β → F) → ℝ≥0∞ := fun w ↦ eLpNorm (fun a ↦ eMaximalLorentzNorm (w a) r q ν) γ μ
  have hneg_eq : ∀ w : α → β → F, N (-w) = N w := fun w ↦
    congrArg (fun g ↦ eLpNorm g γ μ) (funext fun _ ↦
      (equimeasurableENorm_iff.2 fun _ ↦ by simp).eMaximalLorentzNorm_eq r q)
  have hcongr_ae : ∀ w₁ w₂ : α → β → F,
      Function.uncurry w₁ =ᵐ[μ.prod ν] Function.uncurry w₂ → N w₁ = N w₂ := fun w₁ w₂ h ↦
    eLpNorm_congr_ae ((Measure.ae_ae_of_ae_prod h).mono fun _ ha ↦
      eMaximalLorentzNorm_congr_ae ha r q)
  set seq : ℕ → α → β → F := fun n ↦ Φ^[n] 0
  have hseq_ball : ∀ n : ℕ, inBall (seq n) := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨aestronglyMeasurable_zero, ?_⟩
      rw [show (fun a : α ↦ eMaximalLorentzNorm (seq 0 a) r q ν) = 0 from
        funext fun _ ↦ eMaximalLorentzNorm_zero r q ν, eLpNorm_zero]; exact zero_le
    | succ n ih => simpa only [seq, Function.iterate_succ_apply'] using hmap (seq n) ih
  set d : ℕ → α → β → F := fun n ↦ seq (n + 1) - seq n
  have hd_meas : ∀ n : ℕ, AEStronglyMeasurable (Function.uncurry (d n)) (μ.prod ν) := fun n ↦
    (hseq_ball (n + 1)).1.sub (hseq_ball n).1
  have hd_bound : ∀ n : ℕ, N (d n) ≤ ENNReal.ofReal (θ ^ n * R) := fun n ↦ by
    induction n with
    | zero => rw [show d 0 = seq 1 from sub_zero _, pow_zero, one_mul]; exact (hseq_ball 1).2
    | succ n ih =>
      have hdn : d (n + 1) = Φ (seq (n + 1)) - Φ (seq n) := by
        dsimp only [d, seq]
        rw [Function.iterate_succ_apply' Φ (n + 1) 0, Function.iterate_succ_apply' Φ n 0]
      have hstep : N (d (n + 1)) ≤ ENNReal.ofReal θ * N (d n) := by
        rw [hdn]; exact hcontr (seq (n + 1)) (seq n) (hseq_ball (n + 1)) (hseq_ball n)
      exact hstep.trans ((mul_le_mul_right ih _).trans_eq
        (by rw [← ENNReal.ofReal_mul hθ0, ← mul_assoc, ← pow_succ']))
  have hsum_tail : ∀ K : ℕ, (∑' k : ℕ, ENNReal.ofReal (θ ^ (K + k) * R)) =
      ENNReal.ofReal (θ ^ K * (R / (1 - θ))) := fun K ↦ by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (pow_nonneg hθ0 _) hR)
      (by simpa only [pow_add] using
        ((summable_geometric_of_lt_one hθ0 hθ1).mul_left (θ ^ K)).mul_right R)]
    congr 1; simp_rw [pow_add, mul_assoc]
    rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_lt_one hθ0 hθ1, inv_mul_eq_div]
  have hae_d_sum : ∀ᵐ z ∂(μ.prod ν), Summable (fun n ↦ ‖d n z.1 z.2‖) :=
    ae_summable_norm_of_tsum_mixedCalderonNorm_lt_top hγ1 hr1 hq1 hd_meas
      (((tsum_le_tsum hd_bound).trans_eq (by simpa using hsum_tail 0)).trans_lt
        ENNReal.ofReal_lt_top)
  set u : α → β → F := fun a b ↦ ∑' n : ℕ, d n a b
  have hpart : ∀ (K : ℕ) (z : α × β), ∑ n ∈ Finset.range K, d n z.1 z.2 = seq K z.1 z.2 :=
    fun K z ↦ by
      have htel := Finset.sum_range_sub (fun n ↦ seq n z.1 z.2) K
      rwa [show seq 0 z.1 z.2 = 0 from rfl, sub_zero] at htel
  have hu_tendsto : ∀ᵐ z ∂(μ.prod ν),
      Tendsto (fun K ↦ Function.uncurry (seq K) z) atTop (𝓝 (Function.uncurry u z)) := by
    filter_upwards [hae_d_sum] with z hz
    simpa only [Function.uncurry, hpart _ z] using hz.of_norm.hasSum.tendsto_sum_nat
  have hu_meas : AEStronglyMeasurable (Function.uncurry u) (μ.prod ν) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun K ↦ (hseq_ball K).1) hu_tendsto
  have htail_bound : ∀ K : ℕ, N (u - seq K) ≤ ENNReal.ofReal (θ ^ K * (R / (1 - θ))) := fun K ↦ by
    have hdom_K : ∀ᵐ z ∂(μ.prod ν),
        ‖(u - seq K) z.1 z.2‖ₑ ≤ ∑' k : ℕ, ‖d (K + k) z.1 z.2‖ₑ := by
      filter_upwards [hae_d_sum] with z hz
      have hshift_norm : Summable (fun k ↦ ‖d (K + k) z.1 z.2‖) := by
        simpa only [add_comm K] using (summable_nat_add_iff K).2 hz
      have hsplit : u z.1 z.2 - seq K z.1 z.2 = ∑' k : ℕ, d (K + k) z.1 z.2 := by
        have h1 := hz.of_norm.sum_add_tsum_nat_add K
        rw [hpart K z, show (∑' k : ℕ, d (k + K) z.1 z.2) = ∑' k : ℕ, d (K + k) z.1 z.2 from
          tsum_congr fun k ↦ by rw [add_comm]] at h1
        exact sub_eq_of_eq_add' h1.symm
      rw [Pi.sub_apply, Pi.sub_apply, hsplit, ← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hshift_norm)).trans_eq ?_
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hshift_norm]
      exact tsum_congr fun _ ↦ ofReal_norm _
    exact (mixedCalderonNorm_tsum_le hγ1 hr1 hq1 (hu_meas.sub (hseq_ball K).1)
      (fun k ↦ hd_meas (K + k)) hdom_K).trans
      ((tsum_le_tsum fun k ↦ hd_bound (K + k)).trans_eq (hsum_tail K))
  have htend_tail : Tendsto (fun K ↦ N (u - seq K)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le)
      htail_bound
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp
      (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const (R / (1 - θ)) :
        Tendsto (fun K : ℕ ↦ θ ^ K * (R / (1 - θ))) atTop (𝓝 0))
    rwa [ENNReal.ofReal_zero] at hcomp
  have hu_ball : inBall u := by
    have htend_R : Tendsto (fun K ↦ N (u - seq K) + ENNReal.ofReal R) atTop
        (𝓝 (ENNReal.ofReal R)) := by
      simpa only [zero_add] using htend_tail.add tendsto_const_nhds
    refine ⟨hu_meas, ge_of_tendsto' htend_R fun K ↦ ?_⟩
    exact (congrArg N (sub_add_cancel u (seq K)).symm).trans_le
      ((mixedCalderonNorm_add_le hγ1 hr1 hq1 (hu_meas.sub (hseq_ball K).1) (hseq_ball K).1).trans
        (add_le_add le_rfl (hseq_ball K).2))
  have hΦu_eq : Function.uncurry (Φ u) =ᵐ[μ.prod ν] Function.uncurry u := by
    have hN0 : N (Φ u - u) = 0 := by
      have htend0 : Tendsto
          (fun K ↦ ENNReal.ofReal θ * N (u - seq K) + N (u - seq (K + 1))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun K ↦ ENNReal.ofReal θ * N (u - seq K)) atTop (𝓝 0) := by
          simpa only [mul_zero] using
            ENNReal.Tendsto.const_mul htend_tail (Or.inr ENNReal.ofReal_ne_top)
        have h2 : Tendsto (fun K ↦ N (u - seq (K + 1))) atTop (𝓝 0) :=
          htend_tail.comp (tendsto_add_atTop_nat 1)
        simpa only [add_zero] using h1.add h2
      refine nonpos_iff_eq_zero.1 (ge_of_tendsto' htend0 fun K ↦ ?_)
      have hsplit : Φ u - u = (Φ u - Φ (seq K)) + -(u - seq (K + 1)) := by
        ext a b; simp [seq, Function.iterate_succ_apply', sub_eq_add_neg, add_assoc, add_left_comm,
          add_comm]
      refine ((congrArg N hsplit).trans_le (mixedCalderonNorm_add_le hγ1 hr1 hq1
        ((hmap u hu_ball).1.sub (hmap (seq K) (hseq_ball K)).1)
        (hu_meas.sub (hseq_ball (K + 1)).1).neg)).trans ?_
      change N (Φ u - Φ (seq K)) + N (-(u - seq (K + 1))) ≤ _
      rw [hneg_eq]; exact add_le_add (hcontr u (seq K) hu_ball (hseq_ball K)) le_rfl
    exact (ae_eq_zero_of_mixedCalderonNorm_eq_zero hγ1 hr1 hq1
      ((hmap u hu_ball).1.sub hu_meas) hN0).mono fun _ hz ↦ sub_eq_zero.1 hz
  refine ⟨u, hu_ball, hΦu_eq, fun v hv hv_fix ↦ ?_⟩
  have hvu_fin : N (v - u) < ∞ := by
    refine ((congrArg N (sub_eq_add_neg v u)).trans_le
      (mixedCalderonNorm_add_le hγ1 hr1 hq1 hv.1 hu_meas.neg)).trans_lt ?_
    change N v + N (-u) < ∞; rw [hneg_eq]
    exact ENNReal.add_lt_top.2
      ⟨hv.2.trans_lt ENNReal.ofReal_lt_top, hu_ball.2.trans_lt ENNReal.ofReal_lt_top⟩
  have hvu_le : N (v - u) ≤ ENNReal.ofReal θ * N (v - u) := by
    have hae_sub : Function.uncurry (v - u) =ᵐ[μ.prod ν] Function.uncurry (Φ v - Φ u) :=
      (hv_fix.symm.and hΦu_eq.symm).mono fun z ⟨hzv, hzu⟩ ↦ by
        change Function.uncurry v z - Function.uncurry u z =
          Function.uncurry (Φ v) z - Function.uncurry (Φ u) z
        rw [hzv, hzu]
    conv_lhs => rw [hcongr_ae (v - u) (Φ v - Φ u) hae_sub]
    exact hcontr v u hv hu_ball
  have hvu_zero : N (v - u) = 0 := by
    by_contra hne
    have hθ_lt : ENNReal.ofReal θ < 1 :=
      ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hθ1
    exact ((ENNReal.mul_lt_mul_iff_left hne hvu_fin.ne).2 hθ_lt |>.trans_eq (one_mul _)).not_ge
      hvu_le
  exact (ae_eq_zero_of_mixedCalderonNorm_eq_zero hγ1 hr1 hq1 (hv.1.sub hu_meas) hvu_zero).mono
    fun _ hz ↦ sub_eq_zero.1 hz

end MixedCalderonContraction

end MeasureTheory
