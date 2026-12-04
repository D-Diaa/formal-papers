module

public import PaperLib.MeasureTheory.Integral.TwoWeightHardy.Bradley
public import Mathlib.MeasureTheory.Function.EssSup

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Endpoint ($p = 1$) Two-Weight Hardy Inequalities

Endpoint ($p = 1$, $1 \le q < \infty$) weighted $(L^1(\omega), L^q(h))$ characterizations for the
half-line Hardy operator `eHardyOp` and its conjugate `eConjHardyOp` on $(0, \infty)$:

- `hardyEndpointConst`, `conjHardyEndpointConst`: the Muckenhoupt–Bradley endpoint constants
  `A_{1,q}(h, ω)` and `A^*_{1,q}(h, ω)` involving `essSup (ω ·)⁻¹`.
- Reciprocal involution under `s ↦ s⁻¹`: `essSup_inv_comp_Ioo`, `essSup_inv_comp_Ioi`,
  `hardyEndpointConst_inv_weights`, `conjHardyEndpointConst_inv_weights`.
- Sharp sufficiency, necessity from integrable indicators, exact boundedness characterization, and
  `IsLeast` best-constant theorems for both `eHardyOp` (`ℝ≥0∞`) and complex/real measurable
  functions.
- Bochner real-valued corollaries and concrete power-weight witnesses (`1 ≤ q`).

## Main declarations

- `MeasureTheory.hardyEndpointConst`, `MeasureTheory.conjHardyEndpointConst`,
  `MeasureTheory.hardyEndpointConst_def`, `MeasureTheory.conjHardyEndpointConst_def`,
  `MeasureTheory.mul_le_hardyEndpointConst`, `MeasureTheory.hardyEndpointConst_le_iff`,
  `MeasureTheory.mul_le_conjHardyEndpointConst`,
  `MeasureTheory.conjHardyEndpointConst_le_iff`.
- `MeasureTheory.essSup_inv_comp_Ioo`, `MeasureTheory.essSup_inv_comp_Ioi`,
  `MeasureTheory.hardyEndpointConst_inv_weights`,
  `MeasureTheory.conjHardyEndpointConst_inv_weights`.
- `MeasureTheory.lintegral_eHardyOp_rpow_mul_le_of_one_le`,
  `MeasureTheory.lintegral_eHardyOp_rpow_mul_le_of_ae_lt_top`,
  `MeasureTheory.lintegral_eHardyOp_rpow_mul_le_of_pos_of_ne_top`,
  `MeasureTheory.lintegral_eHardyOp_rpow_mul_le_of_eq_top_of_ae_pos`,
  `MeasureTheory.lintegral_eHardyOp_rpow_mul_le_of_ae_pos_of_ae_lt_top`,
  `MeasureTheory.not_lintegral_eHardyOp_rpow_mul_le_of_top_weight`,
  `MeasureTheory.hardyEndpointConst_le_of_indicator_bound`,
  `MeasureTheory.exists_eHardyOp_bound_iff_hardyEndpointConst_lt_top`,
  `MeasureTheory.exists_complex_hardy_bound_iff_hardyEndpointConst_lt_top`,
  `MeasureTheory.exists_real_hardy_bound_iff_hardyEndpointConst_lt_top`,
  `MeasureTheory.isLeast_hardyEndpointConst`, `MeasureTheory.isLeast_hardyEndpointConst_complex`,
  `MeasureTheory.isLeast_hardyEndpointConst_real`.
- `MeasureTheory.lintegral_eConjHardyOp_rpow_mul_le_of_one_le`,
  `MeasureTheory.lintegral_eConjHardyOp_rpow_mul_le_of_ae_lt_top`,
  `MeasureTheory.lintegral_eConjHardyOp_rpow_mul_le_of_pos_of_ne_top`,
  `MeasureTheory.lintegral_eConjHardyOp_rpow_mul_le_of_eq_top_of_ae_pos`,
  `MeasureTheory.lintegral_eConjHardyOp_rpow_mul_le_of_ae_pos_of_ae_lt_top`,
  `MeasureTheory.conjHardyEndpointConst_le_of_indicator_bound`,
  `MeasureTheory.exists_eConjHardyOp_bound_iff_conjHardyEndpointConst_lt_top`,
  `MeasureTheory.exists_complex_conjHardy_bound_iff_conjHardyEndpointConst_lt_top`,
  `MeasureTheory.exists_real_conjHardy_bound_iff_conjHardyEndpointConst_lt_top`,
  `MeasureTheory.isLeast_conjHardyEndpointConst`,
  `MeasureTheory.isLeast_conjHardyEndpointConst_complex`,
  `MeasureTheory.isLeast_conjHardyEndpointConst_real`.
- `MeasureTheory.lintegral_enorm_hardyOp_rpow_mul_le_of_one_le`,
  `MeasureTheory.lintegral_enorm_conjHardyOp_rpow_mul_le_of_one_le`,
  `MeasureTheory.integral_abs_hardyOp_rpow_mul_le_of_one_le`,
  `MeasureTheory.integral_abs_conjHardyOp_rpow_mul_le_of_one_le`,
  `MeasureTheory.hardyEndpointConst_inv_sq_rpow_neg_inv`,
  `MeasureTheory.conjHardyEndpointConst_one_rpow_inv`,
  `MeasureTheory.lintegral_eHardyOp_rpow_mul_inv_sq_le`.
-/

@[expose] public section
namespace MeasureTheory
open Filter Set
open scoped ENNReal Topology

/-! ### Section 1: Endpoint Hardy Constants and Basic API -/

/-- Endpoint ($p = 1$) two-weight Hardy constant $A_{1,q}(h, \omega)$ for `eHardyOp`. -/
noncomputable def hardyEndpointConst (q : ℝ) (h ω : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ R : Ioi (0 : ℝ), (∫⁻ s in Ioi (R : ℝ), h s) ^ (1 / q) *
    essSup (fun s ↦ (ω s)⁻¹) (volume.restrict (Ioo 0 (R : ℝ)))

/-- Conjugate endpoint ($p = 1$) two-weight Hardy constant $A^*_{1,q}(h, \omega)$ for
`eConjHardyOp`. -/
noncomputable def conjHardyEndpointConst (q : ℝ) (h ω : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ R : Ioi (0 : ℝ), (∫⁻ s in Ioo 0 (R : ℝ), h s) ^ (1 / q) *
    essSup (fun s ↦ (ω s)⁻¹) (volume.restrict (Ioi (R : ℝ)))

theorem hardyEndpointConst_def (q : ℝ) (h ω : ℝ → ℝ≥0∞) :
    hardyEndpointConst q h ω = ⨆ R : Ioi (0 : ℝ), (∫⁻ s in Ioi (R : ℝ), h s) ^ (1 / q) *
      essSup (fun s ↦ (ω s)⁻¹) (volume.restrict (Ioo 0 (R : ℝ))) := rfl

theorem conjHardyEndpointConst_def (q : ℝ) (h ω : ℝ → ℝ≥0∞) :
    conjHardyEndpointConst q h ω = ⨆ R : Ioi (0 : ℝ), (∫⁻ s in Ioo 0 (R : ℝ), h s) ^ (1 / q) *
      essSup (fun s ↦ (ω s)⁻¹) (volume.restrict (Ioi (R : ℝ))) := rfl

theorem mul_le_hardyEndpointConst {q : ℝ} {h ω : ℝ → ℝ≥0∞} {R : ℝ} (hR : 0 < R) :
    (∫⁻ s in Ioi R, h s) ^ (1 / q) * essSup (fun s ↦ (ω s)⁻¹) (volume.restrict (Ioo 0 R)) ≤
      hardyEndpointConst q h ω :=
  le_iSup (fun t : Ioi (0 : ℝ) ↦ (∫⁻ s in Ioi (t : ℝ), h s) ^ (1 / q) *
    essSup (fun s ↦ (ω s)⁻¹) (volume.restrict (Ioo 0 (t : ℝ)))) ⟨R, hR⟩

theorem hardyEndpointConst_le_iff {q : ℝ} {h ω : ℝ → ℝ≥0∞} {C : ℝ≥0∞} :
    hardyEndpointConst q h ω ≤ C ↔ ∀ R : ℝ, 0 < R →
      (∫⁻ s in Ioi R, h s) ^ (1 / q) * essSup (fun s ↦ (ω s)⁻¹) (volume.restrict (Ioo 0 R)) ≤ C :=
  ⟨fun hle _ hR ↦ (mul_le_hardyEndpointConst hR).trans hle,
    fun hC ↦ iSup_le fun R ↦ hC R.1 R.2⟩

theorem mul_le_conjHardyEndpointConst {q : ℝ} {h ω : ℝ → ℝ≥0∞} {R : ℝ} (hR : 0 < R) :
    (∫⁻ s in Ioo 0 R, h s) ^ (1 / q) * essSup (fun s ↦ (ω s)⁻¹) (volume.restrict (Ioi R)) ≤
      conjHardyEndpointConst q h ω :=
  le_iSup (fun t : Ioi (0 : ℝ) ↦ (∫⁻ s in Ioo 0 (t : ℝ), h s) ^ (1 / q) *
    essSup (fun s ↦ (ω s)⁻¹) (volume.restrict (Ioi (t : ℝ)))) ⟨R, hR⟩

theorem conjHardyEndpointConst_le_iff {q : ℝ} {h ω : ℝ → ℝ≥0∞} {C : ℝ≥0∞} :
    conjHardyEndpointConst q h ω ≤ C ↔ ∀ R : ℝ, 0 < R →
      (∫⁻ s in Ioo 0 R, h s) ^ (1 / q) * essSup (fun s ↦ (ω s)⁻¹) (volume.restrict (Ioi R)) ≤ C :=
  ⟨fun hle _ hR ↦ (mul_le_conjHardyEndpointConst hR).trans hle,
    fun hC ↦ iSup_le fun R ↦ hC R.1 R.2⟩

@[simp] theorem hardyEndpointConst_zero_left {q : ℝ} (hq : 0 < q) (ω : ℝ → ℝ≥0∞) :
    hardyEndpointConst q 0 ω = 0 := by
  simp only [hardyEndpointConst_def, Pi.zero_apply, lintegral_zero,
    ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq), zero_mul, iSup_const]

@[simp] theorem conjHardyEndpointConst_zero_left {q : ℝ} (hq : 0 < q) (ω : ℝ → ℝ≥0∞) :
    conjHardyEndpointConst q 0 ω = 0 := by
  simp only [conjHardyEndpointConst_def, Pi.zero_apply, lintegral_zero,
    ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq), zero_mul, iSup_const]

@[simp] theorem hardyEndpointConst_top_right (q : ℝ) (h : ℝ → ℝ≥0∞) :
    hardyEndpointConst q h (fun _ ↦ ⊤) = 0 := by
  have h0 (μ : Measure ℝ) : essSup (fun _ : ℝ ↦ (0 : ℝ≥0∞)) μ = 0 :=
    ENNReal.essSup_eq_zero_iff.mpr (ae_of_all _ fun _ ↦ rfl)
  simp only [hardyEndpointConst_def, ENNReal.inv_top, h0, mul_zero, iSup_const]

@[simp] theorem conjHardyEndpointConst_top_right (q : ℝ) (h : ℝ → ℝ≥0∞) :
    conjHardyEndpointConst q h (fun _ ↦ ⊤) = 0 := by
  have h0 (μ : Measure ℝ) : essSup (fun _ : ℝ ↦ (0 : ℝ≥0∞)) μ = 0 :=
    ENNReal.essSup_eq_zero_iff.mpr (ae_of_all _ fun _ ↦ rfl)
  simp only [conjHardyEndpointConst_def, ENNReal.inv_top, h0, mul_zero, iSup_const]

/-! ### Section 2: Reciprocal Involution (`s ↦ s⁻¹`) -/

private lemma ae_inv_iff_of_lintegral {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hinv : ∀ g : ℝ → ℝ≥0∞, ∫⁻ x in s, g x⁻¹ * ENNReal.ofReal (x⁻¹ ^ 2) = ∫⁻ u in t, g u)
    (hs0 : ∀ x ∈ s, 0 < x) {P : ℝ → Prop} :
    (∀ᵐ x ∂volume.restrict s, P x⁻¹) ↔ (∀ᵐ u ∂volume.restrict t, P u) := by
  constructor
  · intro h
    rw [ae_iff] at h ⊢
    obtain ⟨A, hsub, hAm, hA0⟩ := exists_measurable_superset_of_null h
    let B : Set ℝ := (·⁻¹) ⁻¹' A
    have hBm : MeasurableSet B := measurable_inv hAm
    have hA_ae : ∀ᵐ x ∂volume.restrict s, x ∉ A := ae_iff.mpr (by simpa using hA0)
    have hB_ae : ∀ᵐ x ∂volume.restrict s, B.indicator (1 : ℝ → ℝ≥0∞) x⁻¹ = 0 := by
      filter_upwards [hA_ae] with x hxA
      rw [indicator_of_notMem (by simpa [B, inv_inv] using hxA)]
    have hlint0 : ∫⁻ u in t, B.indicator (1 : ℝ → ℝ≥0∞) u = 0 := by
      rw [← hinv (B.indicator 1)]
      exact lintegral_eq_zero_of_ae_eq_zero
        (hB_ae.mono fun _ hx ↦ by simpa only [Pi.zero_apply] using mul_eq_zero_of_left hx _)
    rw [lintegral_indicator hBm, show (1 : ℝ → ℝ≥0∞) = fun _ ↦ 1 from rfl,
      setLIntegral_const, one_mul, Measure.restrict_apply hBm,
      ← Measure.restrict_apply' ht] at hlint0
    refine measure_mono_null (fun u hu ↦ ?_) hlint0
    by_contra huB
    have hu' : u⁻¹ ∉ A := huB
    exact hu (by simpa [inv_inv] using fun hP ↦ hu' (hsub hP))
  · intro h
    rw [ae_iff] at h ⊢
    obtain ⟨B, hsub, hBm, hB0⟩ := exists_measurable_superset_of_null h
    have hlint0 : ∫⁻ x in s, B.indicator 1 x⁻¹ * ENNReal.ofReal (x⁻¹ ^ 2) = 0 := by
      rw [hinv (B.indicator 1), lintegral_indicator hBm, show (1 : ℝ → ℝ≥0∞) = fun _ ↦ 1 from rfl,
        setLIntegral_const, one_mul, Measure.restrict_apply hBm, ← Measure.restrict_apply' ht, hB0]
    have hm : Measurable (fun x : ℝ ↦ B.indicator (1 : ℝ → ℝ≥0∞) x⁻¹ * ENNReal.ofReal (x⁻¹ ^ 2)) :=
      ((measurable_const.indicator hBm).comp measurable_inv).mul
        (ENNReal.measurable_ofReal.comp (measurable_inv.pow_const 2))
    have hzero := (lintegral_eq_zero_iff hm).mp hlint0
    change ∀ᵐ x ∂volume.restrict s, _ = 0 at hzero
    rw [ae_iff] at hzero
    refine measure_mono_null
      (t := {x | B.indicator (1 : ℝ → ℝ≥0∞) x⁻¹ * ENNReal.ofReal (x⁻¹ ^ 2) ≠ 0} ∪ sᶜ)
      (fun x hx ↦ ?_) (measure_union_null hzero
        (by rw [Measure.restrict_apply hs.compl, compl_inter_self, measure_empty]))
    by_cases hxs : x ∈ s
    · left
      have hxB : x⁻¹ ∈ B := hsub hx
      have hpos : 0 < ENNReal.ofReal (x⁻¹ ^ 2) :=
        ENNReal.ofReal_pos.mpr (sq_pos_of_pos (inv_pos.mpr (hs0 x hxs)))
      change B.indicator (1 : ℝ → ℝ≥0∞) x⁻¹ * ENNReal.ofReal (x⁻¹ ^ 2) ≠ 0
      rw [indicator_of_mem hxB, Pi.one_apply, one_mul]
      exact hpos.ne'
    · exact Or.inr hxs

private lemma ae_Ioo_inv_iff_ae_Ioi {P : ℝ → Prop} {R : ℝ} (hR : 0 < R) :
    (∀ᵐ s ∂volume.restrict (Ioo 0 R), P s⁻¹) ↔
      (∀ᵐ u ∂volume.restrict (Ioi R⁻¹), P u) :=
  ae_inv_iff_of_lintegral measurableSet_Ioo measurableSet_Ioi (lintegral_Ioo_inv_comp hR)
    (fun _ hx ↦ hx.1)

private lemma ae_Ioi_zero_inv_iff {P : ℝ → Prop} :
    (∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), P s⁻¹) ↔
      (∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), P u) :=
  ae_inv_iff_of_lintegral measurableSet_Ioi measurableSet_Ioi lintegral_Ioi_zero_inv_comp
    (fun _ hx ↦ hx)

/-- Essential supremum of `(ω s⁻¹)⁻¹` on `(0, R)` equals that of `(ω u)⁻¹` on `(R⁻¹, ∞)`. -/
theorem essSup_inv_comp_Ioo {ω : ℝ → ℝ≥0∞} {R : ℝ} (hR : 0 < R) :
    essSup (fun s ↦ (ω s⁻¹)⁻¹) (volume.restrict (Ioo 0 R)) =
      essSup (fun u ↦ (ω u)⁻¹) (volume.restrict (Ioi R⁻¹)) := by
  rw [essSup_eq_sInf, essSup_eq_sInf]
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq]
  have h1 : ((volume.restrict (Ioo 0 R)) {x | a < (ω x⁻¹)⁻¹} = 0) ↔
      ∀ᵐ s ∂volume.restrict (Ioo 0 R), (ω s⁻¹)⁻¹ ≤ a := by
    rw [ae_iff]; simp only [not_le]
  have h2 : ((volume.restrict (Ioi R⁻¹)) {x | a < (ω x)⁻¹} = 0) ↔
      ∀ᵐ u ∂volume.restrict (Ioi R⁻¹), (ω u)⁻¹ ≤ a := by
    rw [ae_iff]; simp only [not_le]
  exact h1.trans ((ae_Ioo_inv_iff_ae_Ioi (P := fun u ↦ (ω u)⁻¹ ≤ a) hR).trans h2.symm)

/-- Essential supremum of `(ω s⁻¹)⁻¹` on `(R, ∞)` equals that of `(ω u)⁻¹` on `(0, R⁻¹)`. -/
theorem essSup_inv_comp_Ioi {ω : ℝ → ℝ≥0∞} {R : ℝ} (hR : 0 < R) :
    essSup (fun s ↦ (ω s⁻¹)⁻¹) (volume.restrict (Ioi R)) =
      essSup (fun u ↦ (ω u)⁻¹) (volume.restrict (Ioo 0 R⁻¹)) := by
  simpa only [inv_inv] using
    (essSup_inv_comp_Ioo (ω := fun u ↦ ω u⁻¹) (inv_pos.mpr hR)).symm

/-- Transforming `(h, ω)` under `s ↦ s⁻¹` maps `hardyEndpointConst` to `conjHardyEndpointConst`. -/
theorem hardyEndpointConst_inv_weights (q : ℝ) (h ω : ℝ → ℝ≥0∞) :
    hardyEndpointConst q (fun t ↦ h t⁻¹ * ENNReal.ofReal (t⁻¹ ^ 2)) (fun t ↦ ω t⁻¹) =
      conjHardyEndpointConst q h ω := by
  let e : Ioi (0 : ℝ) ≃ Ioi (0 : ℝ) := ⟨fun t ↦ ⟨t.1⁻¹, inv_pos.mpr t.2⟩,
    fun t ↦ ⟨t.1⁻¹, inv_pos.mpr t.2⟩, fun _ ↦ Subtype.ext (inv_inv _),
    fun _ ↦ Subtype.ext (inv_inv _)⟩
  rw [hardyEndpointConst_def, conjHardyEndpointConst_def, ← e.iSup_comp]
  refine iSup_congr fun ⟨R, hR⟩ ↦ ?_
  have hR' := inv_pos.mpr hR
  change (∫⁻ s in Ioi R⁻¹, h s⁻¹ * ENNReal.ofReal (s⁻¹ ^ 2)) ^ (1 / q) *
      essSup (fun s ↦ (ω s⁻¹)⁻¹) (volume.restrict (Ioo 0 R⁻¹)) = _
  rw [lintegral_Ioi_inv_comp hR' h, essSup_inv_comp_Ioo hR', inv_inv]

/-- Transforming `(h, ω)` under `s ↦ s⁻¹` maps `conjHardyEndpointConst` to `hardyEndpointConst`. -/
theorem conjHardyEndpointConst_inv_weights (q : ℝ) (h ω : ℝ → ℝ≥0∞) :
    conjHardyEndpointConst q (fun t ↦ h t⁻¹ * ENNReal.ofReal (t⁻¹ ^ 2)) (fun t ↦ ω t⁻¹) =
      hardyEndpointConst q h ω := by
  have h1 := hardyEndpointConst_inv_weights q (fun t ↦ h t⁻¹ * ENNReal.ofReal (t⁻¹ ^ 2))
    (fun t ↦ ω t⁻¹)
  rw [← h1]
  refine iSup_congr fun ⟨R, hR⟩ ↦ ?_
  congr 2
  · exact setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      rw [inv_inv, mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow,
        mul_inv_cancel₀ (hR.trans hs).ne', one_pow, ENNReal.ofReal_one, mul_one]
  · simp [inv_inv]

/-! ### Section 3: Forward Endpoint Hardy Theorem (`eHardyOp`) -/

section ForwardEndpoint

private lemma exists_decreasing_rat_seq (s : ℝ) :
    ∃ r : ℕ → ℚ, (∀ n, s < (r n : ℝ)) ∧ Antitone r ∧ ∀ n, (r n : ℝ) < s + (n + 1 : ℝ)⁻¹ := by
  let P : ℕ → ℚ → Prop := fun n q ↦ s < (q : ℝ) ∧ (q : ℝ) < s + (n + 1 : ℝ)⁻¹
  have hex0 : ∃ q : ℚ, P 0 q := exists_rat_btwn (lt_add_of_pos_right s (by positivity))
  have hstep (n : ℕ) (qprev : ℚ) (hqprev : s < (qprev : ℝ)) :
      ∃ q : ℚ, q ≤ qprev ∧ P (n + 1) q := by
    have hlt : s < min (qprev : ℝ) (s + (n + 1 + 1 : ℝ)⁻¹) :=
      lt_min hqprev (lt_add_of_pos_right s (by positivity))
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
    exact ⟨q, Rat.cast_le.mp (h2.le.trans (min_le_left _ _)),
      h1, h2.trans_le ((min_le_right _ _).trans_eq (by push_cast; ring))⟩
  choose r0 hr0 using hex0
  choose rstep hrstep using hstep
  let r : ℕ → ℚ := Nat.rec r0 fun n qprev ↦
    if h : s < (qprev : ℝ) then rstep n qprev h else qprev
  have hr_gt (n : ℕ) : s < Rat.cast (r n) := by
    induction n with
    | zero => exact hr0.1
    | succ n ih =>
      dsimp only [r]; split_ifs with h
      · exact (hrstep n (r n) ih).2.1
      · exact absurd ih h
  have hr_lt (n : ℕ) : Rat.cast (r n) < s + (n + 1 : ℝ)⁻¹ := by
    induction n with
    | zero => exact hr0.2
    | succ n _ =>
      have ih := hr_gt n
      dsimp only [r]; split_ifs with h
      · simpa [Nat.cast_add, Nat.cast_one, add_assoc] using (hrstep n (r n) ih).2.2
      · exact absurd ih h
  have hr_anti : Antitone r := antitone_nat_of_succ_le fun n ↦ by
    have ih := hr_gt n
    change r (n + 1) ≤ r n
    dsimp only [r]; split_ifs with h
    · exact (hrstep n (r n) ih).1
    · exact absurd ih h
  exact ⟨r, hr_gt, hr_anti, hr_lt⟩

private lemma iSup_lintegral_Ioi_rat_eq {h : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (Ioi 0))) {s : ℝ} (hs0 : 0 < s)
    {r : ℕ → ℚ} (hr_gt : ∀ n, s < (r n : ℝ)) (hr_anti : Antitone r)
    (hr_lt : ∀ n, (r n : ℝ) < s + (n + 1 : ℝ)⁻¹) :
    ⨆ n : ℕ, ∫⁻ t in Ioi (r n : ℝ), h t = ∫⁻ t in Ioi s, h t := by
  let h' := hh.mk h
  have hU_eq (u : ℝ) (hu : 0 ≤ u) : ∫⁻ t in Ioi u, h t = ∫⁻ t in Ioi u, h' t :=
    lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hu) hh.ae_eq_mk)
  have hIoi_eq : (⋃ n : ℕ, Ioi (r n : ℝ)) = Ioi s := by
    ext t
    simp only [mem_iUnion, mem_Ioi]
    constructor
    · rintro ⟨n, hn⟩; exact (hr_gt n).trans hn
    · intro ht
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr ht)
      refine ⟨n, (hr_lt n).trans ?_⟩
      simp only [one_div] at hn
      linarith
  have hind_m (n : ℕ) : Measurable ((Ioi (r n : ℝ)).indicator h') :=
    hh.measurable_mk.indicator measurableSet_Ioi
  have hmono : Monotone fun n ↦ (Ioi (r n : ℝ)).indicator h' := fun _ _ hab _ ↦
    indicator_le_indicator_of_subset (Ioi_subset_Ioi (Rat.cast_le.mpr (hr_anti hab)))
      (fun _ ↦ bot_le) _
  calc ⨆ n : ℕ, ∫⁻ t in Ioi (r n : ℝ), h t
      = ⨆ n : ℕ, ∫⁻ t in Ioi (r n : ℝ), h' t := by
        congr 1; ext n; exact hU_eq (r n) (hs0.trans (hr_gt n)).le
    _ = ⨆ n : ℕ, ∫⁻ t, (Ioi (r n : ℝ)).indicator h' t := by
        congr 1; ext n; rw [lintegral_indicator measurableSet_Ioi]
    _ = ∫⁻ t, ⨆ n : ℕ, (Ioi (r n : ℝ)).indicator h' t := (lintegral_iSup hind_m hmono).symm
    _ = ∫⁻ t, (Ioi s).indicator h' t := by
        refine lintegral_congr fun t ↦ ?_
        by_cases ht : t ∈ Ioi s
        · have ht' := ht; rw [← hIoi_eq, mem_iUnion] at ht'
          obtain ⟨n, hn⟩ := ht'
          refine le_antisymm (iSup_le fun _ ↦
            indicator_le_indicator_of_subset (Ioi_subset_Ioi (hr_gt _).le) (fun _ ↦ bot_le) t)
            (le_iSup_of_le n ?_)
          rw [indicator_of_mem hn, indicator_of_mem ht]
        · have hnot : ∀ n, t ∉ Ioi (r n : ℝ) := fun n hn ↦ ht ((hr_gt n).trans hn)
          simp [indicator_of_notMem ht, indicator_of_notMem (hnot _)]
    _ = ∫⁻ t in Ioi s, h' t := by rw [lintegral_indicator measurableSet_Ioi]
    _ = ∫⁻ t in Ioi s, h t := (hU_eq s hs0.le).symm

private lemma ae_lintegral_Ioi_le_hardyEndpointConst_mul {q : ℝ} (hq : 0 < q)
    {h ω : ℝ → ℝ≥0∞} (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hA : hardyEndpointConst q h ω ≠ ⊤) :
    ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      ω s < ⊤ → (∫⁻ t in Ioi s, h t) ^ (1 / q) ≤ hardyEndpointConst q h ω * ω s := by
  have hrat : ∀ r : {r : ℚ // 0 < r}, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      s < (r.1 : ℝ) → ω s < ⊤ →
        (∫⁻ t in Ioi (r.1 : ℝ), h t) ^ (1 / q) ≤ hardyEndpointConst q h ω * ω s := by
    intro ⟨r, hr⟩
    have hr' : (0 : ℝ) < r := Rat.cast_pos.mpr hr
    set U := (∫⁻ t in Ioi (r : ℝ), h t) ^ (1 / q)
    set S := essSup (fun s ↦ (ω s)⁻¹) (volume.restrict (Ioo 0 (r : ℝ)))
    have hUS : U * S ≤ hardyEndpointConst q h ω := mul_le_hardyEndpointConst hr'
    rcases eq_or_ne U 0 with hU0 | hU0
    · exact ae_of_all _ fun _ _ _ ↦ by simp [U, hU0]
    · have hStop : S < ⊤ := by
        by_contra hnot
        rw [not_lt_top_iff] at hnot
        rw [hnot, ENNReal.mul_top hU0] at hUS
        exact hA (top_unique hUS)
      have hae : ∀ᵐ s ∂volume.restrict (Ioo 0 (r : ℝ)), (ω s)⁻¹ ≤ S := ENNReal.ae_le_essSup _
      rw [ae_restrict_iff' measurableSet_Ioo] at hae
      filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hae] with
        s hs0 hs hsr hωlt
      have hsS : (ω s)⁻¹ ≤ S := hs ⟨hs0, hsr⟩
      have hω0 : ω s ≠ 0 := fun h0 ↦ by
        rw [h0, ENNReal.inv_zero] at hsS
        exact hStop.not_ge hsS
      calc U = U * ((ω s)⁻¹ * ω s) := by
            rw [ENNReal.inv_mul_cancel hω0 hωlt.ne, mul_one]
        _ = (U * (ω s)⁻¹) * ω s := by ring
        _ ≤ (U * S) * ω s := by gcongr
        _ ≤ hardyEndpointConst q h ω * ω s := by gcongr
  rw [← ae_all_iff] at hrat
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hrat] with s hs0 hs_rat hωlt
  obtain ⟨r, hr_gt, hr_anti, hr_lt⟩ := exists_decreasing_rat_seq s
  rw [← iSup_lintegral_Ioi_rat_eq hh hs0 hr_gt hr_anti hr_lt,
    ENNReal.iSup_rpow_of_pos (one_div_pos.mpr hq)]
  refine iSup_le fun n ↦ ?_
  have hrpos : 0 < r n := Rat.cast_pos.mp (hs0.trans (hr_gt n))
  exact hs_rat ⟨r n, hrpos⟩ (hr_gt n) hωlt

private lemma lintegral_eHardyOp_rpow_mul_le_minkowski {q : ℝ} (hq : 1 ≤ q) {h f : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    (∫⁻ t in Ioi (0 : ℝ), eHardyOp f t ^ q * h t) ^ (1 / q) ≤
      ∫⁻ s in Ioi (0 : ℝ), f s * (∫⁻ t in Ioi s, h t) ^ (1 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hMink := TauCeti.lintegral_mul_setLIntegral_rpow_le (ν := volume.restrict (Ioi (0 : ℝ)))
    (μ := volume.restrict (Ioi (0 : ℝ))) (R := fun t s ↦ s < t) (w := h) (g := f)
    (measurableSet_lt measurable_snd measurable_fst) hh hf hq
  have hLHS : ∫⁻ t in Ioi (0 : ℝ), eHardyOp f t ^ q * h t =
      ∫⁻ t in Ioi (0 : ℝ), h t * (∫⁻ s in {s | s < t}, f s ∂volume.restrict (Ioi 0)) ^ q :=
    setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [mul_comm (eHardyOp f t ^ q), eHardyOp_def]
      congr 2
      change _ = ∫⁻ s in Iio t, f s ∂volume.restrict (Ioi 0)
      rw [Measure.restrict_restrict measurableSet_Iio,
        show Iio t ∩ Ioi (0 : ℝ) = Ioo 0 t by ext s; simp [and_comm]]
  have hRHS : ∫⁻ s in Ioi (0 : ℝ), f s * (∫⁻ t in Ioi (0 : ℝ), {t | s < t}.indicator h t) ^ q⁻¹ =
      ∫⁻ s in Ioi (0 : ℝ), f s * (∫⁻ t in Ioi s, h t) ^ (1 / q) :=
    setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      rw [one_div]
      congr 2
      change ∫⁻ t in Ioi (0 : ℝ), (Ioi s).indicator h t = _
      rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi hs.le)]
  rw [one_div, ENNReal.rpow_inv_le_iff hq0, hLHS]
  rw [← one_div] at hRHS
  exact hMink.trans_eq (by rw [← one_div, hRHS])

/-- **Endpoint ($p = 1$) two-weight Hardy sufficiency (`eHardyOp`)** when
`0 < hardyEndpointConst q h ω` and `hardyEndpointConst q h ω ≠ ⊤` (with no finiteness hypothesis
on `ω` or `∫ f * ω`). -/
theorem lintegral_eHardyOp_rpow_mul_le_of_pos_of_ne_top {q : ℝ} (hq : 1 ≤ q) {h ω f : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hA0 : 0 < hardyEndpointConst q h ω) (hA : hardyEndpointConst q h ω ≠ ⊤) :
    (∫⁻ t in Ioi (0 : ℝ), eHardyOp f t ^ q * h t) ^ (1 / q) ≤
      hardyEndpointConst q h ω * ∫⁻ s in Ioi (0 : ℝ), f s * ω s := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  refine (lintegral_eHardyOp_rpow_mul_le_minkowski hq hh hf).trans ?_
  have hae := ae_lintegral_Ioi_le_hardyEndpointConst_mul hq0 hh hA
  calc ∫⁻ s in Ioi (0 : ℝ), f s * (∫⁻ t in Ioi s, h t) ^ (1 / q)
      ≤ ∫⁻ s in Ioi (0 : ℝ), hardyEndpointConst q h ω * (f s * ω s) := by
        refine lintegral_mono_ae (hae.mono fun s hs ↦ ?_)
        rcases eq_or_ne (f s) 0 with hf0 | hf0
        · simp [hf0]
        rcases eq_or_ne (ω s) ⊤ with hωt | hωt
        · rw [hωt, ENNReal.mul_top hf0, ENNReal.mul_top hA0.ne']
          exact le_top
        · calc f s * (∫⁻ t in Ioi s, h t) ^ (1 / q)
              ≤ f s * (hardyEndpointConst q h ω * ω s) := by gcongr; exact hs hωt.lt_top
            _ = hardyEndpointConst q h ω * (f s * ω s) := by ring
    _ = hardyEndpointConst q h ω * ∫⁻ s in Ioi (0 : ℝ), f s * ω s :=
        lintegral_const_mul' _ _ hA

/-- **Endpoint ($p = 1$) two-weight Hardy sufficiency (`eHardyOp`)** under finite constant
`hardyEndpointConst q h ω ≠ ⊤` and finite input norm `∫⁻ s in Ioi 0, f s * ω s < ⊤`. -/
theorem lintegral_eHardyOp_rpow_mul_le_of_one_le {q : ℝ} (hq : 1 ≤ q) {h ω f : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hA : hardyEndpointConst q h ω ≠ ⊤)
    (hf_fin : ∫⁻ s in Ioi (0 : ℝ), f s * ω s < ⊤) :
    (∫⁻ t in Ioi (0 : ℝ), eHardyOp f t ^ q * h t) ^ (1 / q) ≤
      hardyEndpointConst q h ω * ∫⁻ s in Ioi (0 : ℝ), f s * ω s := by
  rcases eq_or_ne (hardyEndpointConst q h ω) 0 with hA0 | hA0
  · refine (lintegral_eHardyOp_rpow_mul_le_minkowski hq hh hf).trans ?_
    have hrat : ∀ r : {r : ℚ // 0 < r}, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
        s < (r.1 : ℝ) → f s * (∫⁻ t in Ioi (r.1 : ℝ), h t) ^ (1 / q) = 0 := by
      intro ⟨r, hr⟩
      have hr' : (0 : ℝ) < r := Rat.cast_pos.mpr hr
      set U := (∫⁻ t in Ioi (r : ℝ), h t) ^ (1 / q)
      rcases eq_or_ne U 0 with hU0 | hU0
      · exact ae_of_all _ fun _ _ ↦ by simp [U, hU0]
      · have hS0 : essSup (fun s ↦ (ω s)⁻¹) (volume.restrict (Ioo 0 (r : ℝ))) = 0 := by
          have hmul := (mul_le_hardyEndpointConst hr').trans_eq hA0
          exact (mul_eq_zero.mp (le_antisymm hmul bot_le)).resolve_left hU0
        have hω_top : ∀ᵐ s ∂volume.restrict (Ioo 0 (r : ℝ)), ω s = ⊤ := by
          have hinv0 := ENNReal.essSup_eq_zero_iff.mp hS0
          exact hinv0.mono fun s hs ↦ ENNReal.inv_eq_zero.mp hs
        have hfin_r : ∫⁻ s in Ioo 0 (r : ℝ), f s * ⊤ < ⊤ := by
          calc ∫⁻ s in Ioo 0 (r : ℝ), f s * ⊤
              = ∫⁻ s in Ioo 0 (r : ℝ), f s * ω s :=
                lintegral_congr_ae (hω_top.mono fun s hs ↦ by dsimp only; rw [hs])
            _ ≤ ∫⁻ s in Ioi (0 : ℝ), f s * ω s := lintegral_mono_set Ioo_subset_Ioi_self
            _ < ⊤ := hf_fin
        have hf_ae0 : ∀ᵐ s ∂volume.restrict (Ioo 0 (r : ℝ)), f s = 0 := by
          have hlt := ae_lt_top' ((hf.mono_measure (Measure.restrict_mono
            Ioo_subset_Ioi_self le_rfl)).mul_const ⊤) hfin_r.ne
          refine hlt.mono fun s hs ↦ ?_
          by_contra hfne
          exact hs.ne (ENNReal.mul_top hfne)
        rw [ae_restrict_iff' measurableSet_Ioo] at hf_ae0
        filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hf_ae0] with
          s hs0 hs hsr
        simp [hs ⟨hs0, hsr⟩]
    rw [← ae_all_iff] at hrat
    have hae0 : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
        f s * (∫⁻ t in Ioi s, h t) ^ (1 / q) = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hrat] with s hs0 hs_rat
      obtain ⟨r, hr_gt, hr_anti, hr_lt⟩ := exists_decreasing_rat_seq s
      rw [← iSup_lintegral_Ioi_rat_eq hh hs0 hr_gt hr_anti hr_lt,
        ENNReal.iSup_rpow_of_pos (one_div_pos.mpr (zero_lt_one.trans_le hq)), ENNReal.mul_iSup]
      refine le_antisymm (iSup_le fun n ↦ ?_) bot_le
      have hrpos : 0 < r n := Rat.cast_pos.mp (hs0.trans (hr_gt n))
      exact (hs_rat ⟨r n, hrpos⟩ (hr_gt n)).le
    rw [lintegral_eq_zero_of_ae_eq_zero hae0]
    exact bot_le
  · exact lintegral_eHardyOp_rpow_mul_le_of_pos_of_ne_top hq hh hf (pos_iff_ne_zero.mpr hA0) hA

/-- **Endpoint ($p = 1$) two-weight Hardy sufficiency (`eHardyOp`)** under
`hardyEndpointConst q h ω ≠ ⊤` and `ω < ⊤` a.e. on `(0, ∞)` (with no finiteness hypothesis on
`∫ f * ω`). -/
theorem lintegral_eHardyOp_rpow_mul_le_of_ae_lt_top {q : ℝ} (hq : 1 ≤ q) {h ω f : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hω_lt : ∀ᵐ s ∂volume.restrict (Ioi 0), ω s < ⊤)
    (hA : hardyEndpointConst q h ω ≠ ⊤) :
    (∫⁻ t in Ioi (0 : ℝ), eHardyOp f t ^ q * h t) ^ (1 / q) ≤
      hardyEndpointConst q h ω * ∫⁻ s in Ioi (0 : ℝ), f s * ω s := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  refine (lintegral_eHardyOp_rpow_mul_le_minkowski hq hh hf).trans ?_
  have hae := ae_lintegral_Ioi_le_hardyEndpointConst_mul hq0 hh hA
  calc ∫⁻ s in Ioi (0 : ℝ), f s * (∫⁻ t in Ioi s, h t) ^ (1 / q)
      ≤ ∫⁻ s in Ioi (0 : ℝ), hardyEndpointConst q h ω * (f s * ω s) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae, hω_lt] with s hs hωs
        calc f s * (∫⁻ t in Ioi s, h t) ^ (1 / q)
            ≤ f s * (hardyEndpointConst q h ω * ω s) := by gcongr; exact hs hωs
          _ = hardyEndpointConst q h ω * (f s * ω s) := by ring
    _ = hardyEndpointConst q h ω * ∫⁻ s in Ioi (0 : ℝ), f s * ω s :=
        lintegral_const_mul' _ _ hA

/-- **Endpoint ($p = 1$) two-weight Hardy sufficiency (`eHardyOp`)** in the degenerate case
`hardyEndpointConst q h ω = ⊤` under `0 < ω` a.e. on `(0, ∞)`. -/
theorem lintegral_eHardyOp_rpow_mul_le_of_eq_top_of_ae_pos {q : ℝ} (hq : 0 < q) {h ω f : ℝ → ℝ≥0∞}
    (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hω_pos : ∀ᵐ s ∂volume.restrict (Ioi 0), 0 < ω s)
    (hA : hardyEndpointConst q h ω = ⊤) :
    (∫⁻ t in Ioi (0 : ℝ), eHardyOp f t ^ q * h t) ^ (1 / q) ≤
      hardyEndpointConst q h ω * ∫⁻ s in Ioi (0 : ℝ), f s * ω s := by
  rcases eq_or_ne (∫⁻ s in Ioi (0 : ℝ), f s * ω s) 0 with h0 | hne0
  · have hf0 : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), f s = 0 := by
      have hfw0 := (lintegral_eq_zero_iff' (hf.mul hω)).mp h0
      filter_upwards [hfw0, hω_pos] with s hs hpos
      exact (mul_eq_zero.mp hs).resolve_right hpos.ne'
    have hH0 (t : ℝ) : eHardyOp f t = 0 := by
      rw [eHardyOp_def]
      exact lintegral_eq_zero_of_ae_eq_zero
        (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hf0)
    simp_rw [hH0, ENNReal.zero_rpow_of_pos hq, zero_mul, lintegral_zero,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq)]
    exact bot_le
  · rw [hA, ENNReal.top_mul hne0]
    exact le_top

/-- **Endpoint ($p = 1$) two-weight Hardy sufficiency (`eHardyOp`)** when `0 < ω < ⊤` a.e. on
`(0, ∞)`, holding for arbitrary `hardyEndpointConst q h ω ∈ [0, ∞]`. -/
theorem lintegral_eHardyOp_rpow_mul_le_of_ae_pos_of_ae_lt_top {q : ℝ} (hq : 1 ≤ q)
    {h ω f : ℝ → ℝ≥0∞} (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hω_pos : ∀ᵐ s ∂volume.restrict (Ioi 0), 0 < ω s)
    (hω_lt : ∀ᵐ s ∂volume.restrict (Ioi 0), ω s < ⊤) :
    (∫⁻ t in Ioi (0 : ℝ), eHardyOp f t ^ q * h t) ^ (1 / q) ≤
      hardyEndpointConst q h ω * ∫⁻ s in Ioi (0 : ℝ), f s * ω s := by
  rcases eq_or_ne (hardyEndpointConst q h ω) ⊤ with htop | hne
  · exact lintegral_eHardyOp_rpow_mul_le_of_eq_top_of_ae_pos (zero_lt_one.trans_le hq) hω hf
      hω_pos htop
  · exact lintegral_eHardyOp_rpow_mul_le_of_ae_lt_top hq hh hf hω_lt hne

/-- Counterexample showing that `hardyEndpointConst q h ω ≠ ⊤` and `0 < ω` a.e. do not alone imply
the sharp endpoint Hardy inequality without `∫⁻ f * ω < ⊤`, `ω < ⊤` a.e., or
`0 < hardyEndpointConst q h ω`, because `ω = ⊤` yields `hardyEndpointConst = 0` and `0 * ⊤ = 0`. -/
theorem not_lintegral_eHardyOp_rpow_mul_le_of_top_weight :
    ¬ (∀ (q : ℝ) (h ω f : ℝ → ℝ≥0∞), 1 ≤ q →
      AEMeasurable h (volume.restrict (Ioi 0)) →
      AEMeasurable ω (volume.restrict (Ioi 0)) →
      AEMeasurable f (volume.restrict (Ioi 0)) →
      (hardyEndpointConst q h ω ≠ ⊤ ∧ ∀ᵐ s ∂volume.restrict (Ioi 0), 0 < ω s) →
      (∫⁻ t in Ioi (0 : ℝ), eHardyOp f t ^ q * h t) ^ (1 / q) ≤
        hardyEndpointConst q h ω * ∫⁻ s in Ioi (0 : ℝ), f s * ω s) := by
  intro hfalse
  let h : ℝ → ℝ≥0∞ := (Ioo 1 2).indicator 1
  let ω : ℝ → ℝ≥0∞ := fun _ ↦ ⊤
  let f : ℝ → ℝ≥0∞ := (Ioo 0 1).indicator 1
  have hle := hfalse 1 h ω f le_rfl (measurable_one.indicator measurableSet_Ioo).aemeasurable
    measurable_const.aemeasurable (measurable_one.indicator measurableSet_Ioo).aemeasurable
    ⟨by simp [ω], ae_of_all _ fun _ ↦ ENNReal.zero_lt_top⟩
  have hLHS : 1 ≤ (∫⁻ t in Ioi (0 : ℝ), eHardyOp f t ^ (1 : ℝ) * h t) ^ (1 / (1 : ℝ)) := by
    rw [div_one, ENNReal.rpow_one]
    have hsub : Ioo (1 : ℝ) 2 ⊆ Ioi 0 := fun _ hx ↦ zero_lt_one.trans hx.1
    refine le_trans ?_ (lintegral_mono_set hsub)
    have h1 : ∀ t ∈ Ioo (1 : ℝ) 2, (1 : ℝ≥0∞) ≤ eHardyOp f t ^ (1 : ℝ) * h t := by
      intro t ht
      have he : eHardyOp f t = 1 := by
        rw [eHardyOp_def, lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict
          measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Ioo_right ht.1.le)]
        simp [Real.volume_Ioo]
      simp [he, h, indicator_of_mem ht]
    calc (1 : ℝ≥0∞) = ∫⁻ _ in Ioo (1 : ℝ) 2, 1 := by norm_num [Real.volume_Ioo]
      _ ≤ ∫⁻ t in Ioo (1 : ℝ) 2, eHardyOp f t ^ (1 : ℝ) * h t :=
          setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ h1)
  rw [hardyEndpointConst_top_right, zero_mul] at hle
  exact one_ne_zero (le_antisymm (hLHS.trans hle) bot_le)

private lemma mul_essSup_le_of_subset_bound {S : Set ℝ} {ω : ℝ → ℝ≥0∞} {I C : ℝ≥0∞}
    (hI_top_lt : ∀ τ : ℝ≥0∞, 0 < τ → τ < essSup (fun s ↦ (ω s)⁻¹) (volume.restrict S) → τ ≠ ⊤ →
      I * τ ≤ C) :
    I * essSup (fun s ↦ (ω s)⁻¹) (volume.restrict S) ≤ C := by
  set E := essSup (fun s ↦ (ω s)⁻¹) (volume.restrict S)
  rcases eq_or_ne I 0 with rfl | hI0; · simp
  rcases eq_or_ne E 0 with hE0 | hE0; · simp [E, hE0]
  by_contra hlt
  rw [not_le] at hlt
  rcases eq_or_ne I ⊤ with rfl | hItop
  · let τ := min (E / 2) 1
    have hτ0 : 0 < τ := lt_min (ENNReal.div_pos hE0 (by norm_num)) one_pos
    have hτlt : τ < E := by
      rcases eq_or_ne E ⊤ with hEtop | hEtop
      · simp [τ, hEtop]
      · exact (min_le_left _ _).trans_lt (ENNReal.half_lt_self hE0 hEtop)
    have hτtop : τ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hbad := hI_top_lt τ hτ0 hτlt hτtop
    rw [ENNReal.top_mul hτ0.ne'] at hbad
    rw [top_unique hbad] at hlt
    exact hlt.not_ge le_top
  · obtain ⟨τ, hCτ, hτE⟩ := exists_between (ENNReal.div_lt_of_lt_mul' hlt)
    have hτ0 : 0 < τ := lt_of_le_of_lt bot_le hCτ
    have hle := hI_top_lt τ hτ0 hτE hτE.ne_top
    have hgt : C < I * τ := by
      rw [mul_comm]
      rwa [← ENNReal.div_lt_iff (Or.inl hI0) (Or.inl hItop)]
    exact hgt.not_ge hle

private lemma exists_measurable_subset_lt_inv_of_lt_essSup {B : Set ℝ} (hBm : MeasurableSet B)
    (hB_sub : B ⊆ Ioi 0) {ω : ℝ → ℝ≥0∞} (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    {τ : ℝ≥0∞} (hτE : τ < essSup (fun s ↦ (ω s)⁻¹) (volume.restrict B)) :
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ B ∧ 0 < volume E ∧ volume E < ⊤ ∧
      ∫⁻ s in E, ω s ≤ τ⁻¹ * volume E := by
  let ω' := hω.mk ω
  have hω'_m := hω.measurable_mk
  have hω_ae : ω =ᵐ[volume.restrict B] ω' :=
    ae_restrict_of_ae_restrict_of_subset hB_sub hω.ae_eq_mk
  have hE_eq : essSup (fun s ↦ (ω s)⁻¹) (volume.restrict B) =
      essSup (fun s ↦ (ω' s)⁻¹) (volume.restrict B) :=
    essSup_congr_ae (hω_ae.mono fun _ hs ↦ by simp [hs])
  rw [hE_eq, essSup_eq_sInf] at hτE
  have hpos_all : volume.restrict B {s | τ < (ω' s)⁻¹} ≠ 0 := fun h0 ↦ hτE.not_ge (sInf_le h0)
  have hSm : MeasurableSet {s | τ < (ω' s)⁻¹} := measurableSet_lt measurable_const hω'_m.inv
  have hPm : MeasurableSet (B ∩ {s | τ < (ω' s)⁻¹}) := hBm.inter hSm
  have hvol_pos : 0 < volume (B ∩ {s | τ < (ω' s)⁻¹}) := by
    rw [pos_iff_ne_zero]
    rwa [Measure.restrict_apply hSm, inter_comm] at hpos_all
  have hUnion : B ∩ {s | τ < (ω' s)⁻¹} =
      ⋃ k : ℕ, (B ∩ {s | τ < (ω' s)⁻¹} ∩ Ioo 0 (k + 1 : ℝ)) := by
    ext s
    simp only [mem_inter_iff, mem_iUnion, mem_Ioo, mem_ofPred_eq]
    constructor
    · rintro ⟨hsB, hsτ⟩
      obtain ⟨k, hk⟩ := exists_nat_gt s
      exact ⟨k, ⟨hsB, hsτ⟩, hB_sub hsB, hk.trans (by norm_num)⟩
    · rintro ⟨_, h1, _⟩; exact h1
  have hex : ∃ k : ℕ, 0 < volume (B ∩ {s | τ < (ω' s)⁻¹} ∩ Ioo 0 (k + 1 : ℝ)) := by
    by_contra hnone
    push Not at hnone
    exact hvol_pos.ne' (hUnion ▸ measure_iUnion_null fun k ↦ nonpos_iff_eq_zero.mp (hnone k))
  obtain ⟨k, hk_pos⟩ := hex
  let E := B ∩ {s | τ < (ω' s)⁻¹} ∩ Ioo 0 (k + 1 : ℝ)
  have hEm : MeasurableSet E := hPm.inter measurableSet_Ioo
  have hE_sub : E ⊆ B := fun _ hx ↦ hx.1.1
  have hE_lt : volume E < ⊤ :=
    (measure_mono (inter_subset_right : E ⊆ Ioo 0 (k + 1 : ℝ))).trans_lt (by simp)
  have hint : ∫⁻ s in E, ω s ≤ τ⁻¹ * volume E := by
    rw [lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset (hE_sub.trans hB_sub) hω.ae_eq_mk)]
    calc ∫⁻ s in E, ω' s ≤ ∫⁻ _ in E, τ⁻¹ := setLIntegral_mono_ae' hEm (ae_of_all _ fun s hs ↦
          (ENNReal.lt_inv_iff_lt_inv.mp hs.1.2).le)
      _ = τ⁻¹ * volume E := setLIntegral_const _ _
  exact ⟨E, hEm, hE_sub, hk_pos, hE_lt, hint⟩

private lemma endpoint_necessity_core {B : Set ℝ} (hBm : MeasurableSet B)
    (hB_sub : B ⊆ Ioi 0) {ω : ℝ → ℝ≥0∞} (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    {I C : ℝ≥0∞} (hbound : ∀ E : Set ℝ, MeasurableSet E → E ⊆ B → 0 < volume E → volume E < ⊤ →
      ∫⁻ s in E, ω s < ⊤ → volume E * I ≤ C * ∫⁻ s in E, ω s) :
    I * essSup (fun s ↦ (ω s)⁻¹) (volume.restrict B) ≤ C := by
  refine mul_essSup_le_of_subset_bound fun τ hτ0 hτE hτtop ↦ ?_
  obtain ⟨E, hEm, hE_sub, hvol_pos, hvol_lt, hint⟩ :=
    exists_measurable_subset_lt_inv_of_lt_essSup hBm hB_sub hω hτE
  have hint_lt : ∫⁻ s in E, ω s < ⊤ :=
    hint.trans_lt (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hτ0) hvol_lt)
  have hle : I * volume E ≤ (τ⁻¹ * C) * volume E := by
    calc I * volume E = volume E * I := mul_comm _ _
      _ ≤ C * ∫⁻ s in E, ω s := hbound E hEm hE_sub hvol_pos hvol_lt hint_lt
      _ ≤ C * (τ⁻¹ * volume E) := mul_le_mul_right hint C
      _ = (τ⁻¹ * C) * volume E := by ring
  have hI_le : I ≤ τ⁻¹ * C := (ENNReal.mul_le_mul_iff_left hvol_pos.ne' hvol_lt.ne).mp hle
  calc I * τ ≤ (τ⁻¹ * C) * τ := by gcongr
    _ = C * (τ⁻¹ * τ) := by ring
    _ = C := by rw [ENNReal.inv_mul_cancel hτ0.ne' hτtop, mul_one]

private lemma indicator_mul_eq_setLIntegral {E : Set ℝ} (hEm : MeasurableSet E)
    (hE_sub : E ⊆ Ioi 0) (ω : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioi (0 : ℝ), E.indicator 1 s * ω s = ∫⁻ s in E, ω s := by
  have h1 : ∀ s, E.indicator (1 : ℝ → ℝ≥0∞) s * ω s = E.indicator ω s := fun s ↦ by
    by_cases hs : s ∈ E <;> simp [hs]
  simp_rw [h1]
  rw [lintegral_indicator hEm, Measure.restrict_restrict hEm, inter_eq_left.mpr hE_sub]

/-- **Endpoint ($p = 1$) two-weight Hardy necessity (`eHardyOp`)** from finite-measure
integrable measurable indicator functions `f = E.indicator 1`. -/
theorem hardyEndpointConst_le_of_indicator_bound {q : ℝ} (hq : 0 < q) {h ω : ℝ → ℝ≥0∞}
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) {C : ℝ≥0∞}
    (hC : ∀ E : Set ℝ, MeasurableSet E → E ⊆ Ioi 0 → volume E < ⊤ → ∫⁻ s in E, ω s < ⊤ →
      (∫⁻ t in Ioi (0 : ℝ), eHardyOp (E.indicator 1) t ^ q * h t) ^ (1 / q) ≤
        C * ∫⁻ s in Ioi (0 : ℝ), E.indicator 1 s * ω s) :
    hardyEndpointConst q h ω ≤ C := by
  rw [hardyEndpointConst_le_iff]
  intro R hR
  refine endpoint_necessity_core measurableSet_Ioo Ioo_subset_Ioi_self hω
    fun E hEm hE_sub _ hvol_lt hint_lt ↦ ?_
  have htest := hC E hEm (hE_sub.trans Ioo_subset_Ioi_self) hvol_lt hint_lt
  rw [indicator_mul_eq_setLIntegral hEm (hE_sub.trans Ioo_subset_Ioi_self) ω] at htest
  refine le_trans ?_ htest
  rw [one_div, ENNReal.le_rpow_inv_iff hq, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    ← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one,
    ← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hq.le hvol_lt.ne).ne]
  refine le_trans ?_ (lintegral_mono_set (Ioi_subset_Ioi hR.le))
  refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht ↦ ?_)
  have he : eHardyOp (E.indicator 1) t = volume E := by
    rw [eHardyOp_def, lintegral_indicator hEm, Measure.restrict_restrict hEm,
      inter_eq_left.mpr (hE_sub.trans (Ioo_subset_Ioo_right ht.le))]
    simp
  rw [he]

/-- **Endpoint ($p = 1$) two-weight Hardy necessity (`eHardyOp`)** from all measurable
`f : ℝ → ℝ≥0∞`. -/
theorem hardyEndpointConst_le_of_eHardyOp_bound {q : ℝ} (hq : 0 < q) {h ω : ℝ → ℝ≥0∞}
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) {C : ℝ≥0∞}
    (hC : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      (∫⁻ t in Ioi (0 : ℝ), eHardyOp f t ^ q * h t) ^ (1 / q) ≤
        C * ∫⁻ s in Ioi (0 : ℝ), f s * ω s) :
    hardyEndpointConst q h ω ≤ C :=
  hardyEndpointConst_le_of_indicator_bound hq hω fun E hEm _ _ _ ↦
    hC (E.indicator 1) (measurable_one.indicator hEm)

private lemma enorm_setIntegral_indicator_one {𝕜 : Type*} [RCLike 𝕜] {E s : Set ℝ}
    (hEm : MeasurableSet E) (hvol_lt : volume E < ⊤) :
    ‖∫ x in s, E.indicator (fun _ ↦ (1 : 𝕜)) x‖ₑ = ∫⁻ x in s, E.indicator (1 : ℝ → ℝ≥0∞) x := by
  rw [setIntegral_indicator hEm, integral_const, eNorm_smul, Real.eNorm_eq_ofReal_abs,
    Measure.real_def, abs_of_nonneg ENNReal.toReal_nonneg, eNorm_one, mul_one,
    Measure.restrict_apply_univ,
    ENNReal.ofReal_toReal (lt_of_le_of_lt (measure_mono inter_subset_right) hvol_lt).ne,
    lintegral_indicator hEm, Measure.restrict_restrict hEm,
    show (1 : ℝ → ℝ≥0∞) = fun _ ↦ 1 from rfl, setLIntegral_const, one_mul, inter_comm]

/-- **Endpoint ($p = 1$) two-weight Hardy necessity** from all measurable complex functions
`f : ℝ → ℂ`. -/
theorem hardyEndpointConst_le_of_complex_bound {q : ℝ} (hq : 0 < q) {h ω : ℝ → ℝ≥0∞}
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) {C : ℝ≥0∞}
    (hC : ∀ f : ℝ → ℂ, Measurable f →
      (∫⁻ t in Ioi (0 : ℝ), ‖∫ s in Ioo 0 t, f s‖ₑ ^ q * h t) ^ (1 / q) ≤
        C * ∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ * ω s) :
    hardyEndpointConst q h ω ≤ C := by
  refine hardyEndpointConst_le_of_indicator_bound hq hω fun E hEm _ hvol_lt _ ↦ ?_
  let f : ℝ → ℂ := E.indicator (fun _ ↦ (1 : ℂ))
  have hnorm (s : ℝ) : ‖f s‖ₑ = E.indicator (1 : ℝ → ℝ≥0∞) s := by
    by_cases hs : s ∈ E <;> simp [f, hs]
  have he (t : ℝ) : ‖∫ s in Ioo 0 t, f s‖ₑ = eHardyOp (E.indicator 1) t := by
    simpa [f, eHardyOp_def] using
      enorm_setIntegral_indicator_one (𝕜 := ℂ) (s := Ioo 0 t) hEm hvol_lt
  simpa only [he, hnorm] using hC f (measurable_const.indicator hEm)

/-- **Endpoint ($p = 1$) two-weight Hardy necessity** from all measurable real functions
`f : ℝ → ℝ` via `hardyOp`. -/
theorem hardyEndpointConst_le_of_real_bound {q : ℝ} (hq : 0 < q) {h ω : ℝ → ℝ≥0∞}
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) {C : ℝ≥0∞}
    (hC : ∀ f : ℝ → ℝ, Measurable f →
      (∫⁻ t in Ioi (0 : ℝ), ‖hardyOp f t‖ₑ ^ q * h t) ^ (1 / q) ≤
        C * ∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ * ω s) :
    hardyEndpointConst q h ω ≤ C := by
  refine hardyEndpointConst_le_of_indicator_bound hq hω fun E hEm _ hvol_lt _ ↦ ?_
  let f : ℝ → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hnorm (s : ℝ) : ‖f s‖ₑ = E.indicator (1 : ℝ → ℝ≥0∞) s := by
    by_cases hs : s ∈ E <;> simp [f, hs]
  have he (t : ℝ) : ‖hardyOp f t‖ₑ = eHardyOp (E.indicator 1) t := by
    simpa [f, hardyOp_def, eHardyOp_def] using
      enorm_setIntegral_indicator_one (𝕜 := ℝ) (s := Ioo 0 t) hEm hvol_lt
  simpa only [he, hnorm] using hC f (measurable_const.indicator hEm)

/-- **Exact characterization (`eHardyOp`, `1 ≤ q`)**: when `ω < ⊤` a.e. on `(0, ∞)`, a
finite constant `C < ⊤` exists iff `hardyEndpointConst q h ω < ⊤`. -/
theorem exists_eHardyOp_bound_iff_hardyEndpointConst_lt_top {q : ℝ} (hq : 1 ≤ q)
    {h ω : ℝ → ℝ≥0∞} (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hω_lt : ∀ᵐ s ∂volume.restrict (Ioi 0), ω s < ⊤) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : ℝ → ℝ≥0∞, AEMeasurable f (volume.restrict (Ioi 0)) →
      (∫⁻ t in Ioi (0 : ℝ), eHardyOp f t ^ q * h t) ^ (1 / q) ≤
        C * ∫⁻ s in Ioi (0 : ℝ), f s * ω s) ↔ hardyEndpointConst q h ω < ⊤ :=
  ⟨fun ⟨_, hCtop, hC⟩ ↦ (hardyEndpointConst_le_of_eHardyOp_bound (zero_lt_one.trans_le hq) hω
      fun f hf ↦ hC f hf.aemeasurable).trans_lt hCtop,
    fun hA ↦ ⟨hardyEndpointConst q h ω, hA, fun _ hf ↦
      lintegral_eHardyOp_rpow_mul_le_of_ae_lt_top hq hh hf hω_lt hA.ne⟩⟩

/-- **Exact characterization (complex measurable `f : ℝ → ℂ`, `1 ≤ q`)**: when `ω < ⊤` a.e.,
a finite bound exists iff `hardyEndpointConst q h ω < ⊤`. -/
theorem exists_complex_hardy_bound_iff_hardyEndpointConst_lt_top {q : ℝ} (hq : 1 ≤ q)
    {h ω : ℝ → ℝ≥0∞} (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hω_lt : ∀ᵐ s ∂volume.restrict (Ioi 0), ω s < ⊤) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : ℝ → ℂ, Measurable f →
      (∫⁻ t in Ioi (0 : ℝ), ‖∫ s in Ioo 0 t, f s‖ₑ ^ q * h t) ^ (1 / q) ≤
        C * ∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ * ω s) ↔ hardyEndpointConst q h ω < ⊤ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  refine ⟨fun ⟨_, hCtop, hC⟩ ↦
      (hardyEndpointConst_le_of_complex_bound hq0 hω hC).trans_lt hCtop, fun hA ↦ ?_⟩
  refine ⟨hardyEndpointConst q h ω, hA, fun f hf ↦ ?_⟩
  refine le_trans ?_
    (lintegral_eHardyOp_rpow_mul_le_of_ae_lt_top hq hh hf.eNorm.aemeasurable hω_lt hA.ne)
  gcongr with t
  rw [eHardyOp_def]
  exact eNorm_integral_le_lintegral_eNorm _

/-- **Exact characterization (real measurable `f : ℝ → ℝ`, `1 ≤ q`)**: when `ω < ⊤` a.e.,
a finite bound for `hardyOp` exists iff `hardyEndpointConst q h ω < ⊤`. -/
theorem exists_real_hardy_bound_iff_hardyEndpointConst_lt_top {q : ℝ} (hq : 1 ≤ q)
    {h ω : ℝ → ℝ≥0∞} (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hω_lt : ∀ᵐ s ∂volume.restrict (Ioi 0), ω s < ⊤) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : ℝ → ℝ, Measurable f →
      (∫⁻ t in Ioi (0 : ℝ), ‖hardyOp f t‖ₑ ^ q * h t) ^ (1 / q) ≤
        C * ∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ * ω s) ↔ hardyEndpointConst q h ω < ⊤ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  refine ⟨fun ⟨_, hCtop, hC⟩ ↦
      (hardyEndpointConst_le_of_real_bound hq0 hω hC).trans_lt hCtop, fun hA ↦ ?_⟩
  refine ⟨hardyEndpointConst q h ω, hA, fun f hf ↦ ?_⟩
  refine le_trans ?_
    (lintegral_eHardyOp_rpow_mul_le_of_ae_lt_top hq hh hf.eNorm.aemeasurable hω_lt hA.ne)
  gcongr with t
  exact enorm_hardyOp_le_eHardyOp_enorm f t

/-- **Best constant (`eHardyOp`)**: when `0 < ω < ⊤` a.e. on `(0, ∞)`, `hardyEndpointConst q h ω`
is the least constant in the `(L^1(ω), L^q(h))` endpoint Hardy inequality. -/
theorem isLeast_hardyEndpointConst {q : ℝ} (hq : 1 ≤ q) {h ω : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hω_pos : ∀ᵐ s ∂volume.restrict (Ioi 0), 0 < ω s)
    (hω_lt : ∀ᵐ s ∂volume.restrict (Ioi 0), ω s < ⊤) :
    IsLeast {C : ℝ≥0∞ | ∀ f : ℝ → ℝ≥0∞, Measurable f →
      (∫⁻ t in Ioi (0 : ℝ), eHardyOp f t ^ q * h t) ^ (1 / q) ≤
        C * ∫⁻ s in Ioi (0 : ℝ), f s * ω s} (hardyEndpointConst q h ω) :=
  ⟨fun _ hf ↦ lintegral_eHardyOp_rpow_mul_le_of_ae_pos_of_ae_lt_top hq hh hω hf.aemeasurable
      hω_pos hω_lt,
    fun _ hC ↦ hardyEndpointConst_le_of_eHardyOp_bound (zero_lt_one.trans_le hq) hω hC⟩

/-- **Best constant (complex `f : ℝ → ℂ`)**: when `0 < ω < ⊤` a.e. on `(0, ∞)`,
`hardyEndpointConst q h ω` is the least constant for complex measurable functions. -/
theorem isLeast_hardyEndpointConst_complex {q : ℝ} (hq : 1 ≤ q) {h ω : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hω_pos : ∀ᵐ s ∂volume.restrict (Ioi 0), 0 < ω s)
    (hω_lt : ∀ᵐ s ∂volume.restrict (Ioi 0), ω s < ⊤) :
    IsLeast {C : ℝ≥0∞ | ∀ f : ℝ → ℂ, Measurable f →
      (∫⁻ t in Ioi (0 : ℝ), ‖∫ s in Ioo 0 t, f s‖ₑ ^ q * h t) ^ (1 / q) ≤
        C * ∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ * ω s} (hardyEndpointConst q h ω) :=
  ⟨fun f hf ↦ by
    have h1 := lintegral_eHardyOp_rpow_mul_le_of_ae_pos_of_ae_lt_top hq hh hω
      hf.eNorm.aemeasurable hω_pos hω_lt
    refine le_trans ?_ h1
    have hq0 : 0 < q := zero_lt_one.trans_le hq
    gcongr with t
    rw [eHardyOp_def]
    exact eNorm_integral_le_lintegral_eNorm _,
    fun _ hC ↦ hardyEndpointConst_le_of_complex_bound (zero_lt_one.trans_le hq) hω hC⟩

/-- **Best constant (real `f : ℝ → ℝ`)**: when `0 < ω < ⊤` a.e. on `(0, ∞)`,
`hardyEndpointConst q h ω` is the least constant for `hardyOp`. -/
theorem isLeast_hardyEndpointConst_real {q : ℝ} (hq : 1 ≤ q) {h ω : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hω_pos : ∀ᵐ s ∂volume.restrict (Ioi 0), 0 < ω s)
    (hω_lt : ∀ᵐ s ∂volume.restrict (Ioi 0), ω s < ⊤) :
    IsLeast {C : ℝ≥0∞ | ∀ f : ℝ → ℝ, Measurable f →
      (∫⁻ t in Ioi (0 : ℝ), ‖hardyOp f t‖ₑ ^ q * h t) ^ (1 / q) ≤
        C * ∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ * ω s} (hardyEndpointConst q h ω) :=
  ⟨fun f hf ↦ by
    have h1 := lintegral_eHardyOp_rpow_mul_le_of_ae_pos_of_ae_lt_top hq hh hω
      hf.eNorm.aemeasurable hω_pos hω_lt
    refine le_trans ?_ h1
    have hq0 : 0 < q := zero_lt_one.trans_le hq
    gcongr with t
    exact enorm_hardyOp_le_eHardyOp_enorm f t,
    fun _ hC ↦ hardyEndpointConst_le_of_real_bound (zero_lt_one.trans_le hq) hω hC⟩

end ForwardEndpoint

/-! ### Section 4: Conjugate Endpoint Hardy Theorem (`eConjHardyOp`) -/

section ConjugateEndpoint

private lemma aemeasurable_inv_mul_sq' {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    AEMeasurable (fun s ↦ f s⁻¹ * ENNReal.ofReal (s⁻¹ ^ 2)) (volume.restrict (Ioi 0)) :=
  (aemeasurable_comp_inv_Ioi hf).mul
    (ENNReal.measurable_ofReal.comp (measurable_inv.pow_const 2)).aemeasurable

private lemma lintegral_conj_eq_forward (q : ℝ) (h f : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), eConjHardyOp f t ^ q * h t =
      ∫⁻ t in Ioi (0 : ℝ), eHardyOp (fun s ↦ f s⁻¹ * ENNReal.ofReal (s⁻¹ ^ 2)) t ^ q *
        (h t⁻¹ * ENNReal.ofReal (t⁻¹ ^ 2)) := by
  rw [← lintegral_Ioi_zero_inv_comp (fun u ↦ eConjHardyOp f u ^ q * h u)]
  exact setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
    rw [eHardyOp_inv_mul_sq f ht]; ring

private lemma lintegral_inv_mul_eq (f ω : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioi (0 : ℝ), (f s⁻¹ * ENNReal.ofReal (s⁻¹ ^ 2)) * ω s⁻¹ =
      ∫⁻ s in Ioi (0 : ℝ), f s * ω s := by
  rw [← lintegral_Ioi_zero_inv_comp (fun u ↦ f u * ω u)]
  exact setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

/-- **Conjugate endpoint ($p = 1$) two-weight Hardy sufficiency (`eConjHardyOp`)** when
`0 < conjHardyEndpointConst q h ω < ⊤`. -/
theorem lintegral_eConjHardyOp_rpow_mul_le_of_pos_of_ne_top {q : ℝ} (hq : 1 ≤ q)
    {h ω f : ℝ → ℝ≥0∞} (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hA0 : 0 < conjHardyEndpointConst q h ω) (hA : conjHardyEndpointConst q h ω ≠ ⊤) :
    (∫⁻ t in Ioi (0 : ℝ), eConjHardyOp f t ^ q * h t) ^ (1 / q) ≤
      conjHardyEndpointConst q h ω * ∫⁻ s in Ioi (0 : ℝ), f s * ω s := by
  rw [lintegral_conj_eq_forward, ← hardyEndpointConst_inv_weights q h ω, ← lintegral_inv_mul_eq f ω]
  exact lintegral_eHardyOp_rpow_mul_le_of_pos_of_ne_top hq (aemeasurable_inv_mul_sq' hh)
    (aemeasurable_inv_mul_sq' hf) (by rwa [hardyEndpointConst_inv_weights])
    (by rwa [hardyEndpointConst_inv_weights])

/-- **Conjugate endpoint ($p = 1$) two-weight Hardy sufficiency (`eConjHardyOp`)** under finite
constant `conjHardyEndpointConst q h ω ≠ ⊤` and finite input norm `∫⁻ s in Ioi 0, f s * ω s < ⊤`. -/
theorem lintegral_eConjHardyOp_rpow_mul_le_of_one_le {q : ℝ} (hq : 1 ≤ q) {h ω f : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hA : conjHardyEndpointConst q h ω ≠ ⊤)
    (hf_fin : ∫⁻ s in Ioi (0 : ℝ), f s * ω s < ⊤) :
    (∫⁻ t in Ioi (0 : ℝ), eConjHardyOp f t ^ q * h t) ^ (1 / q) ≤
      conjHardyEndpointConst q h ω * ∫⁻ s in Ioi (0 : ℝ), f s * ω s := by
  rw [lintegral_conj_eq_forward, ← hardyEndpointConst_inv_weights q h ω, ← lintegral_inv_mul_eq f ω]
  exact lintegral_eHardyOp_rpow_mul_le_of_one_le hq (aemeasurable_inv_mul_sq' hh)
    (aemeasurable_inv_mul_sq' hf) (by rwa [hardyEndpointConst_inv_weights])
    (by rwa [lintegral_inv_mul_eq])

/-- **Conjugate endpoint ($p = 1$) two-weight Hardy sufficiency (`eConjHardyOp`)** under
`conjHardyEndpointConst q h ω ≠ ⊤` and `ω < ⊤` a.e. on `(0, ∞)`. -/
theorem lintegral_eConjHardyOp_rpow_mul_le_of_ae_lt_top {q : ℝ} (hq : 1 ≤ q) {h ω f : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hω_lt : ∀ᵐ s ∂volume.restrict (Ioi 0), ω s < ⊤)
    (hA : conjHardyEndpointConst q h ω ≠ ⊤) :
    (∫⁻ t in Ioi (0 : ℝ), eConjHardyOp f t ^ q * h t) ^ (1 / q) ≤
      conjHardyEndpointConst q h ω * ∫⁻ s in Ioi (0 : ℝ), f s * ω s := by
  rw [lintegral_conj_eq_forward, ← hardyEndpointConst_inv_weights q h ω, ← lintegral_inv_mul_eq f ω]
  exact lintegral_eHardyOp_rpow_mul_le_of_ae_lt_top hq (aemeasurable_inv_mul_sq' hh)
    (aemeasurable_inv_mul_sq' hf) (ae_Ioi_zero_inv_iff.mpr hω_lt)
    (by rwa [hardyEndpointConst_inv_weights])

/-- **Conjugate endpoint ($p = 1$) two-weight Hardy sufficiency (`eConjHardyOp`)** when
`conjHardyEndpointConst q h ω = ⊤` and `0 < ω` a.e. on `(0, ∞)`. -/
theorem lintegral_eConjHardyOp_rpow_mul_le_of_eq_top_of_ae_pos {q : ℝ} (hq : 0 < q)
    {h ω f : ℝ → ℝ≥0∞} (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hω_pos : ∀ᵐ s ∂volume.restrict (Ioi 0), 0 < ω s)
    (hA : conjHardyEndpointConst q h ω = ⊤) :
    (∫⁻ t in Ioi (0 : ℝ), eConjHardyOp f t ^ q * h t) ^ (1 / q) ≤
      conjHardyEndpointConst q h ω * ∫⁻ s in Ioi (0 : ℝ), f s * ω s := by
  rw [lintegral_conj_eq_forward, ← hardyEndpointConst_inv_weights q h ω, ← lintegral_inv_mul_eq f ω]
  exact lintegral_eHardyOp_rpow_mul_le_of_eq_top_of_ae_pos hq (aemeasurable_comp_inv_Ioi hω)
    (aemeasurable_inv_mul_sq' hf) (ae_Ioi_zero_inv_iff.mpr hω_pos)
    (by rwa [hardyEndpointConst_inv_weights])

/-- **Conjugate endpoint ($p = 1$) two-weight Hardy sufficiency (`eConjHardyOp`)** when
`0 < ω < ⊤` a.e. on `(0, ∞)`. -/
theorem lintegral_eConjHardyOp_rpow_mul_le_of_ae_pos_of_ae_lt_top {q : ℝ} (hq : 1 ≤ q)
    {h ω f : ℝ → ℝ≥0∞} (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hω_pos : ∀ᵐ s ∂volume.restrict (Ioi 0), 0 < ω s)
    (hω_lt : ∀ᵐ s ∂volume.restrict (Ioi 0), ω s < ⊤) :
    (∫⁻ t in Ioi (0 : ℝ), eConjHardyOp f t ^ q * h t) ^ (1 / q) ≤
      conjHardyEndpointConst q h ω * ∫⁻ s in Ioi (0 : ℝ), f s * ω s := by
  rcases eq_or_ne (conjHardyEndpointConst q h ω) ⊤ with htop | hne
  · exact lintegral_eConjHardyOp_rpow_mul_le_of_eq_top_of_ae_pos (zero_lt_one.trans_le hq) hω hf
      hω_pos htop
  · exact lintegral_eConjHardyOp_rpow_mul_le_of_ae_lt_top hq hh hf hω_lt hne

/-- **Conjugate endpoint ($p = 1$) two-weight Hardy necessity (`eConjHardyOp`)** from
finite-measure integrable measurable indicator functions `f = E.indicator 1`. -/
theorem conjHardyEndpointConst_le_of_indicator_bound {q : ℝ} (hq : 0 < q) {h ω : ℝ → ℝ≥0∞}
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) {C : ℝ≥0∞}
    (hC : ∀ E : Set ℝ, MeasurableSet E → E ⊆ Ioi 0 → volume E < ⊤ → ∫⁻ s in E, ω s < ⊤ →
      (∫⁻ t in Ioi (0 : ℝ), eConjHardyOp (E.indicator 1) t ^ q * h t) ^ (1 / q) ≤
        C * ∫⁻ s in Ioi (0 : ℝ), E.indicator 1 s * ω s) :
    conjHardyEndpointConst q h ω ≤ C := by
  rw [conjHardyEndpointConst_le_iff]
  intro R hR
  refine endpoint_necessity_core measurableSet_Ioi (Ioi_subset_Ioi hR.le) hω
    fun E hEm hE_sub _ hvol_lt hint_lt ↦ ?_
  have htest := hC E hEm (hE_sub.trans (Ioi_subset_Ioi hR.le)) hvol_lt hint_lt
  rw [indicator_mul_eq_setLIntegral hEm (hE_sub.trans (Ioi_subset_Ioi hR.le)) ω] at htest
  refine le_trans ?_ htest
  rw [one_div, ENNReal.le_rpow_inv_iff hq, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    ← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one,
    ← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hq.le hvol_lt.ne).ne]
  refine le_trans ?_ (lintegral_mono_set (Ioo_subset_Ioi_self : Ioo 0 R ⊆ Ioi 0))
  refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun t ht ↦ ?_)
  have he : eConjHardyOp (E.indicator 1) t = volume E := by
    rw [eConjHardyOp_def, lintegral_indicator hEm, Measure.restrict_restrict hEm,
      inter_eq_left.mpr (hE_sub.trans (Ioi_subset_Ioi ht.2.le))]
    simp
  rw [he]

/-- **Conjugate endpoint ($p = 1$) two-weight Hardy necessity (`eConjHardyOp`)** from all
measurable `f : ℝ → ℝ≥0∞`. -/
theorem conjHardyEndpointConst_le_of_eConjHardyOp_bound {q : ℝ} (hq : 0 < q) {h ω : ℝ → ℝ≥0∞}
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) {C : ℝ≥0∞}
    (hC : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      (∫⁻ t in Ioi (0 : ℝ), eConjHardyOp f t ^ q * h t) ^ (1 / q) ≤
        C * ∫⁻ s in Ioi (0 : ℝ), f s * ω s) :
    conjHardyEndpointConst q h ω ≤ C :=
  conjHardyEndpointConst_le_of_indicator_bound hq hω fun E hEm _ _ _ ↦
    hC (E.indicator 1) (measurable_one.indicator hEm)

/-- **Conjugate endpoint ($p = 1$) two-weight Hardy necessity** from all measurable complex
functions `f : ℝ → ℂ`. -/
theorem conjHardyEndpointConst_le_of_complex_bound {q : ℝ} (hq : 0 < q) {h ω : ℝ → ℝ≥0∞}
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) {C : ℝ≥0∞}
    (hC : ∀ f : ℝ → ℂ, Measurable f →
      (∫⁻ t in Ioi (0 : ℝ), ‖∫ s in Ioi t, f s‖ₑ ^ q * h t) ^ (1 / q) ≤
        C * ∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ * ω s) :
    conjHardyEndpointConst q h ω ≤ C := by
  refine conjHardyEndpointConst_le_of_indicator_bound hq hω fun E hEm _ hvol_lt _ ↦ ?_
  let f : ℝ → ℂ := E.indicator (fun _ ↦ (1 : ℂ))
  have hnorm (s : ℝ) : ‖f s‖ₑ = E.indicator (1 : ℝ → ℝ≥0∞) s := by
    by_cases hs : s ∈ E <;> simp [f, hs]
  have he (t : ℝ) : ‖∫ s in Ioi t, f s‖ₑ = eConjHardyOp (E.indicator 1) t := by
    simpa [f, eConjHardyOp_def] using
      enorm_setIntegral_indicator_one (𝕜 := ℂ) (s := Ioi t) hEm hvol_lt
  simpa only [he, hnorm] using hC f (measurable_const.indicator hEm)

/-- **Conjugate endpoint ($p = 1$) two-weight Hardy necessity** from all measurable real
functions `f : ℝ → ℝ` via `conjHardyOp`. -/
theorem conjHardyEndpointConst_le_of_real_bound {q : ℝ} (hq : 0 < q) {h ω : ℝ → ℝ≥0∞}
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) {C : ℝ≥0∞}
    (hC : ∀ f : ℝ → ℝ, Measurable f →
      (∫⁻ t in Ioi (0 : ℝ), ‖conjHardyOp f t‖ₑ ^ q * h t) ^ (1 / q) ≤
        C * ∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ * ω s) :
    conjHardyEndpointConst q h ω ≤ C := by
  refine conjHardyEndpointConst_le_of_indicator_bound hq hω fun E hEm _ hvol_lt _ ↦ ?_
  let f : ℝ → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hnorm (s : ℝ) : ‖f s‖ₑ = E.indicator (1 : ℝ → ℝ≥0∞) s := by
    by_cases hs : s ∈ E <;> simp [f, hs]
  have he (t : ℝ) : ‖conjHardyOp f t‖ₑ = eConjHardyOp (E.indicator 1) t := by
    simpa [f, conjHardyOp_def, eConjHardyOp_def] using
      enorm_setIntegral_indicator_one (𝕜 := ℝ) (s := Ioi t) hEm hvol_lt
  simpa only [he, hnorm] using hC f (measurable_const.indicator hEm)

/-- **Exact characterization (`eConjHardyOp`, `1 ≤ q`)**: when `ω < ⊤` a.e. on `(0, ∞)`, a
finite constant `C < ⊤` exists iff `conjHardyEndpointConst q h ω < ⊤`. -/
theorem exists_eConjHardyOp_bound_iff_conjHardyEndpointConst_lt_top {q : ℝ} (hq : 1 ≤ q)
    {h ω : ℝ → ℝ≥0∞} (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hω_lt : ∀ᵐ s ∂volume.restrict (Ioi 0), ω s < ⊤) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : ℝ → ℝ≥0∞, AEMeasurable f (volume.restrict (Ioi 0)) →
      (∫⁻ t in Ioi (0 : ℝ), eConjHardyOp f t ^ q * h t) ^ (1 / q) ≤
        C * ∫⁻ s in Ioi (0 : ℝ), f s * ω s) ↔ conjHardyEndpointConst q h ω < ⊤ :=
  ⟨fun ⟨_, hCtop, hC⟩ ↦ (conjHardyEndpointConst_le_of_eConjHardyOp_bound
      (zero_lt_one.trans_le hq) hω fun f hf ↦ hC f hf.aemeasurable).trans_lt hCtop,
    fun hA ↦ ⟨conjHardyEndpointConst q h ω, hA, fun _ hf ↦
      lintegral_eConjHardyOp_rpow_mul_le_of_ae_lt_top hq hh hf hω_lt hA.ne⟩⟩

/-- **Exact characterization (conjugate complex measurable `f : ℝ → ℂ`, `1 ≤ q`)**: when
`ω < ⊤` a.e., a finite bound exists iff `conjHardyEndpointConst q h ω < ⊤`. -/
theorem exists_complex_conjHardy_bound_iff_conjHardyEndpointConst_lt_top {q : ℝ} (hq : 1 ≤ q)
    {h ω : ℝ → ℝ≥0∞} (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hω_lt : ∀ᵐ s ∂volume.restrict (Ioi 0), ω s < ⊤) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : ℝ → ℂ, Measurable f →
      (∫⁻ t in Ioi (0 : ℝ), ‖∫ s in Ioi t, f s‖ₑ ^ q * h t) ^ (1 / q) ≤
        C * ∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ * ω s) ↔ conjHardyEndpointConst q h ω < ⊤ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  refine ⟨fun ⟨_, hCtop, hC⟩ ↦
      (conjHardyEndpointConst_le_of_complex_bound hq0 hω hC).trans_lt hCtop, fun hA ↦ ?_⟩
  refine ⟨conjHardyEndpointConst q h ω, hA, fun f hf ↦ ?_⟩
  refine le_trans ?_
    (lintegral_eConjHardyOp_rpow_mul_le_of_ae_lt_top hq hh hf.eNorm.aemeasurable hω_lt hA.ne)
  gcongr with t
  rw [eConjHardyOp_def]
  exact eNorm_integral_le_lintegral_eNorm _

/-- **Exact characterization (conjugate real measurable `f : ℝ → ℝ`, `1 ≤ q`)**: when
`ω < ⊤` a.e., a finite bound for `conjHardyOp` exists iff `conjHardyEndpointConst q h ω < ⊤`. -/
theorem exists_real_conjHardy_bound_iff_conjHardyEndpointConst_lt_top {q : ℝ} (hq : 1 ≤ q)
    {h ω : ℝ → ℝ≥0∞} (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hω_lt : ∀ᵐ s ∂volume.restrict (Ioi 0), ω s < ⊤) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : ℝ → ℝ, Measurable f →
      (∫⁻ t in Ioi (0 : ℝ), ‖conjHardyOp f t‖ₑ ^ q * h t) ^ (1 / q) ≤
        C * ∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ * ω s) ↔ conjHardyEndpointConst q h ω < ⊤ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  refine ⟨fun ⟨_, hCtop, hC⟩ ↦
      (conjHardyEndpointConst_le_of_real_bound hq0 hω hC).trans_lt hCtop, fun hA ↦ ?_⟩
  refine ⟨conjHardyEndpointConst q h ω, hA, fun f hf ↦ ?_⟩
  refine le_trans ?_
    (lintegral_eConjHardyOp_rpow_mul_le_of_ae_lt_top hq hh hf.eNorm.aemeasurable hω_lt hA.ne)
  gcongr with t
  exact enorm_conjHardyOp_le_eConjHardyOp_enorm f t

/-- **Best constant (`eConjHardyOp`)**: when `0 < ω < ⊤` a.e. on `(0, ∞)`,
`conjHardyEndpointConst q h ω` is the least constant in the conjugate endpoint Hardy inequality. -/
theorem isLeast_conjHardyEndpointConst {q : ℝ} (hq : 1 ≤ q) {h ω : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hω_pos : ∀ᵐ s ∂volume.restrict (Ioi 0), 0 < ω s)
    (hω_lt : ∀ᵐ s ∂volume.restrict (Ioi 0), ω s < ⊤) :
    IsLeast {C : ℝ≥0∞ | ∀ f : ℝ → ℝ≥0∞, Measurable f →
      (∫⁻ t in Ioi (0 : ℝ), eConjHardyOp f t ^ q * h t) ^ (1 / q) ≤
        C * ∫⁻ s in Ioi (0 : ℝ), f s * ω s} (conjHardyEndpointConst q h ω) :=
  ⟨fun _ hf ↦ lintegral_eConjHardyOp_rpow_mul_le_of_ae_pos_of_ae_lt_top hq hh hω hf.aemeasurable
      hω_pos hω_lt,
    fun _ hC ↦ conjHardyEndpointConst_le_of_eConjHardyOp_bound (zero_lt_one.trans_le hq) hω hC⟩

/-- **Best constant (conjugate complex `f : ℝ → ℂ`)**: when `0 < ω < ⊤` a.e. on `(0, ∞)`,
`conjHardyEndpointConst q h ω` is the least constant for complex measurable functions. -/
theorem isLeast_conjHardyEndpointConst_complex {q : ℝ} (hq : 1 ≤ q) {h ω : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hω_pos : ∀ᵐ s ∂volume.restrict (Ioi 0), 0 < ω s)
    (hω_lt : ∀ᵐ s ∂volume.restrict (Ioi 0), ω s < ⊤) :
    IsLeast {C : ℝ≥0∞ | ∀ f : ℝ → ℂ, Measurable f →
      (∫⁻ t in Ioi (0 : ℝ), ‖∫ s in Ioi t, f s‖ₑ ^ q * h t) ^ (1 / q) ≤
        C * ∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ * ω s} (conjHardyEndpointConst q h ω) :=
  ⟨fun f hf ↦ by
    have h1 := lintegral_eConjHardyOp_rpow_mul_le_of_ae_pos_of_ae_lt_top hq hh hω
      hf.eNorm.aemeasurable hω_pos hω_lt
    refine le_trans ?_ h1
    have hq0 : 0 < q := zero_lt_one.trans_le hq
    gcongr with t
    rw [eConjHardyOp_def]
    exact eNorm_integral_le_lintegral_eNorm _,
    fun _ hC ↦ conjHardyEndpointConst_le_of_complex_bound (zero_lt_one.trans_le hq) hω hC⟩

/-- **Best constant (conjugate real `f : ℝ → ℝ`)**: when `0 < ω < ⊤` a.e. on `(0, ∞)`,
`conjHardyEndpointConst q h ω` is the least constant for `conjHardyOp`. -/
theorem isLeast_conjHardyEndpointConst_real {q : ℝ} (hq : 1 ≤ q) {h ω : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hω_pos : ∀ᵐ s ∂volume.restrict (Ioi 0), 0 < ω s)
    (hω_lt : ∀ᵐ s ∂volume.restrict (Ioi 0), ω s < ⊤) :
    IsLeast {C : ℝ≥0∞ | ∀ f : ℝ → ℝ, Measurable f →
      (∫⁻ t in Ioi (0 : ℝ), ‖conjHardyOp f t‖ₑ ^ q * h t) ^ (1 / q) ≤
        C * ∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ * ω s} (conjHardyEndpointConst q h ω) :=
  ⟨fun f hf ↦ by
    have h1 := lintegral_eConjHardyOp_rpow_mul_le_of_ae_pos_of_ae_lt_top hq hh hω
      hf.eNorm.aemeasurable hω_pos hω_lt
    refine le_trans ?_ h1
    have hq0 : 0 < q := zero_lt_one.trans_le hq
    gcongr with t
    exact enorm_conjHardyOp_le_eConjHardyOp_enorm f t,
    fun _ hC ↦ conjHardyEndpointConst_le_of_real_bound (zero_lt_one.trans_le hq) hω hC⟩

end ConjugateEndpoint

/-! ### Section 5: Bochner Corollaries and Concrete Power-Weight Witnesses (`1 ≤ q`) -/

section BochnerAndWitness

/-- Extended-norm endpoint ($p = 1$) Hardy inequality for the real-valued Hardy operator
`hardyOp`. -/
theorem lintegral_enorm_hardyOp_rpow_mul_le_of_one_le {q : ℝ} (hq : 1 ≤ q) {h ω : ℝ → ℝ≥0∞}
    {f : ℝ → ℝ} (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hA : hardyEndpointConst q h ω < ⊤)
    (hf_fin : ∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ * ω s < ⊤) :
    (∫⁻ t in Ioi (0 : ℝ), ‖hardyOp f t‖ₑ ^ q * h t) ^ (1 / q) ≤
      hardyEndpointConst q h ω * ∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ * ω s := by
  refine le_trans ?_ (lintegral_eHardyOp_rpow_mul_le_of_one_le hq hh hf.eNorm hA.ne hf_fin)
  have hq0 := zero_lt_one.trans_le hq
  gcongr with t
  exact enorm_hardyOp_le_eHardyOp_enorm f t

/-- Extended-norm endpoint ($p = 1$) Hardy inequality for the real-valued conjugate Hardy operator
`conjHardyOp`. -/
theorem lintegral_enorm_conjHardyOp_rpow_mul_le_of_one_le {q : ℝ} (hq : 1 ≤ q) {h ω : ℝ → ℝ≥0∞}
    {f : ℝ → ℝ} (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hA : conjHardyEndpointConst q h ω < ⊤)
    (hf_fin : ∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ * ω s < ⊤) :
    (∫⁻ t in Ioi (0 : ℝ), ‖conjHardyOp f t‖ₑ ^ q * h t) ^ (1 / q) ≤
      conjHardyEndpointConst q h ω * ∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ * ω s := by
  refine le_trans ?_ (lintegral_eConjHardyOp_rpow_mul_le_of_one_le hq hh hf.eNorm hA.ne hf_fin)
  have hq0 := zero_lt_one.trans_le hq
  gcongr with t
  exact enorm_conjHardyOp_le_eConjHardyOp_enorm f t

private lemma lintegral_enorm_mul_ofReal_eq {u v : ℝ → ℝ}
    (hv0 : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ v t)
    (hint : IntegrableOn (fun t ↦ |u t| * v t) (Ioi 0)) :
    ∫⁻ t in Ioi (0 : ℝ), ‖u t‖ₑ * ENNReal.ofReal (v t) =
      ENNReal.ofReal (∫ t in Ioi (0 : ℝ), |u t| * v t) := by
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (hv0.mono fun _ ht ↦ mul_nonneg (abs_nonneg _) ht)]
  exact lintegral_congr_ae (hv0.mono fun _ _ ↦ by
    dsimp only; rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul (abs_nonneg _)])

private lemma integral_abs_rpow_mul_le_of_lintegral_one {q : ℝ} (hq : 1 ≤ q) {h ω f T : ℝ → ℝ}
    {A : ℝ≥0∞} (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hh0 : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ h t) (hω0 : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ ω t)
    (hfin_f : IntegrableOn (fun s ↦ |f s| * ω s) (Ioi 0)) (hA : A < ⊤)
    (hmeas_T : AEMeasurable T (volume.restrict (Ioi 0)))
    (hmain : (∫⁻ t in Ioi (0 : ℝ), ‖T t‖ₑ ^ q * ENNReal.ofReal (h t)) ^ (1 / q) ≤
      A * ∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ * ENNReal.ofReal (ω s)) :
    IntegrableOn (fun t ↦ |T t| ^ q * h t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), |T t| ^ q * h t) ^ (1 / q) ≤
        A.toReal * (∫ s in Ioi (0 : ℝ), |f s| * ω s) := by
  have hq0 := zero_lt_one.trans_le hq
  have hF_eq := lintegral_enorm_mul_ofReal_eq hω0 hfin_f
  have hint : IntegrableOn (fun t ↦ |T t| ^ q * h t) (Ioi 0) :=
    ⟨((hmeas_T.norm.pow_const q).mul hh).aestronglyMeasurable, by
      rw [HasFiniteIntegral, show ∫⁻ t in Ioi (0 : ℝ), ‖|T t| ^ q * h t‖ₑ =
          ∫⁻ t in Ioi (0 : ℝ), ‖T t‖ₑ ^ q * ENNReal.ofReal (h t) from
        lintegral_congr_ae (hh0.mono fun _ ht ↦ by
          dsimp only; rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) ht),
            ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le])]
      exact lt_top_iff_ne_top.mpr <| (ENNReal.rpow_eq_top_iff_of_pos (one_div_pos.mpr hq0)).not.mp
        (hmain.trans_lt (by rw [hF_eq]; exact ENNReal.mul_lt_top hA ENNReal.ofReal_lt_top)).ne⟩
  refine ⟨hint, ?_⟩
  have hI_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), |T t| ^ q * h t := setIntegral_nonneg_ae measurableSet_Ioi
    ((ae_restrict_iff' measurableSet_Ioi).mp
      (hh0.mono fun _ ht ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) ht))
  have hF_nn : 0 ≤ ∫ s in Ioi (0 : ℝ), |f s| * ω s := setIntegral_nonneg_ae measurableSet_Ioi
    ((ae_restrict_iff' measurableSet_Ioi).mp
      (hω0.mono fun _ hs ↦ mul_nonneg (abs_nonneg _) hs))
  have hI_eq : ∫⁻ t in Ioi (0 : ℝ), ‖T t‖ₑ ^ q * ENNReal.ofReal (h t) =
      ENNReal.ofReal (∫ t in Ioi (0 : ℝ), |T t| ^ q * h t) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (hh0.mono fun _ ht ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) ht)]
    exact lintegral_congr_ae (hh0.mono fun _ _ ↦ by
      dsimp only; rw [Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le,
        ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)])
  rw [hI_eq, hF_eq, ENNReal.ofReal_rpow_of_nonneg hI_nn (one_div_pos.mpr hq0).le,
    ← ENNReal.ofReal_toReal hA.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hmain
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg hF_nn)).mp hmain

/-- Real-valued Bochner endpoint ($p = 1$) Hardy inequality for `hardyOp` under nonnegative
weights `h, ω`. -/
theorem integral_abs_hardyOp_rpow_mul_le_of_one_le {q : ℝ} (hq : 1 ≤ q) {h ω f : ℝ → ℝ}
    (hh : AEMeasurable h (volume.restrict (Ioi 0))) (hh0 : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ h t)
    (hω0 : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ ω t)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hfin_f : IntegrableOn (fun s ↦ |f s| * ω s) (Ioi 0))
    (hA : hardyEndpointConst q (fun t ↦ ENNReal.ofReal (h t)) (fun t ↦ ENNReal.ofReal (ω t)) < ⊤)
    (hmeas_H : AEMeasurable (hardyOp f) (volume.restrict (Ioi 0))) :
    IntegrableOn (fun t ↦ |hardyOp f t| ^ q * h t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), |hardyOp f t| ^ q * h t) ^ (1 / q) ≤
        (hardyEndpointConst q (fun t ↦ ENNReal.ofReal (h t))
          (fun t ↦ ENNReal.ofReal (ω t))).toReal *
          ∫ s in Ioi (0 : ℝ), |f s| * ω s :=
  integral_abs_rpow_mul_le_of_lintegral_one hq hh hh0 hω0 hfin_f hA hmeas_H
    (lintegral_enorm_hardyOp_rpow_mul_le_of_one_le hq hh.ennreal_ofReal hf hA
      ((lintegral_enorm_mul_ofReal_eq hω0 hfin_f).symm ▸ ENNReal.ofReal_lt_top))

/-- Real-valued Bochner endpoint ($p = 1$) Hardy inequality for `conjHardyOp` under nonnegative
weights `h, ω`. -/
theorem integral_abs_conjHardyOp_rpow_mul_le_of_one_le {q : ℝ} (hq : 1 ≤ q) {h ω f : ℝ → ℝ}
    (hh : AEMeasurable h (volume.restrict (Ioi 0))) (hh0 : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ h t)
    (hω0 : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ ω t)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hfin_f : IntegrableOn (fun s ↦ |f s| * ω s) (Ioi 0))
    (hA : conjHardyEndpointConst q (fun t ↦ ENNReal.ofReal (h t))
      (fun t ↦ ENNReal.ofReal (ω t)) < ⊤)
    (hmeas_H : AEMeasurable (conjHardyOp f) (volume.restrict (Ioi 0))) :
    IntegrableOn (fun t ↦ |conjHardyOp f t| ^ q * h t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), |conjHardyOp f t| ^ q * h t) ^ (1 / q) ≤
        (conjHardyEndpointConst q (fun t ↦ ENNReal.ofReal (h t))
          (fun t ↦ ENNReal.ofReal (ω t))).toReal *
          ∫ s in Ioi (0 : ℝ), |f s| * ω s :=
  integral_abs_rpow_mul_le_of_lintegral_one hq hh hh0 hω0 hfin_f hA hmeas_H
    (lintegral_enorm_conjHardyOp_rpow_mul_le_of_one_le hq hh.ennreal_ofReal hf hA
      ((lintegral_enorm_mul_ofReal_eq hω0 hfin_f).symm ▸ ENNReal.ofReal_lt_top))

/-- Concrete power-weight witness: for `0 < q`, `h(t) = t⁻²`, and `ω(t) = t^(-1/q)`, the
forward endpoint constant equals `1`. -/
theorem hardyEndpointConst_inv_sq_rpow_neg_inv {q : ℝ} (hq : 0 < q) :
    hardyEndpointConst q (fun t ↦ ENNReal.ofReal (t⁻¹ ^ 2))
      (fun t ↦ ENNReal.ofReal (t ^ (-(1 / q)))) = 1 := by
  have hprod (R : ℝ) (hR : 0 < R) :
      (∫⁻ s in Ioi R, ENNReal.ofReal (s⁻¹ ^ 2)) ^ (1 / q) *
        essSup (fun s ↦ (ENNReal.ofReal (s ^ (-(1 / q))))⁻¹) (volume.restrict (Ioo 0 R)) = 1 := by
    have h1 : (∫⁻ s in Ioi R, ENNReal.ofReal (s⁻¹ ^ 2)) ^ (1 / q) =
        ENNReal.ofReal (R ^ (-(1 / q))) := by
      have hi : ∫⁻ s in Ioi R, ENNReal.ofReal (s⁻¹ ^ 2) = ENNReal.ofReal R⁻¹ := by
        simpa using lintegral_Ioi_inv_comp hR (fun _ ↦ (1 : ℝ≥0∞))
      rw [hi, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hR), Real.inv_rpow hR.le,
        ← Real.rpow_neg hR.le]
    have h2 : essSup (fun s ↦ (ENNReal.ofReal (s ^ (-(1 / q))))⁻¹)
        (volume.restrict (Ioo 0 R)) = ENNReal.ofReal (R ^ (1 / q)) := by
      refine le_antisymm ?_ ?_
      · refine essSup_le_of_ae_le _ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.rpow_neg hs.1.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hs.1 _),
          inv_inv]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hs.1.le hs.2.le (one_div_pos.mpr hq).le)
      · rw [essSup_eq_sInf]
        refine le_sInf fun a ha ↦ ?_
        by_contra hlt
        rw [not_le] at hlt
        have hatop : a ≠ ⊤ := hlt.ne_top
        have hba : a.toReal < R ^ (1 / q) := (ENNReal.lt_ofReal_iff_toReal_lt hatop).mp hlt
        let R' : ℝ := if a.toReal ≤ 0 then R / 2 else (a.toReal ^ q + R) / 2
        have hR'0 : 0 < R' := by
          by_cases ha0 : a.toReal ≤ 0
          · simp [R', ha0, hR]
          · simp only [R', ha0, ↓reduceIte]
            linarith [Real.rpow_pos_of_pos (not_le.mp ha0) q]
        have hR'R : R' < R := by
          by_cases ha0 : a.toReal ≤ 0
          · simp [R', ha0]; linarith
          · have hbq : a.toReal ^ q < R := by
              calc a.toReal ^ q < (R ^ (1 / q)) ^ q := Real.rpow_lt_rpow
                    (not_le.mp ha0).le hba hq
                _ = R := by rw [← Real.rpow_mul hR.le, one_div_mul_cancel hq.ne', Real.rpow_one]
            simp only [R', ha0, ↓reduceIte]; linarith
        have hsub : Ioo R' R ⊆ {x | a < (ENNReal.ofReal (x ^ (-(1 / q))))⁻¹} ∩ Ioo 0 R :=
          fun s hs ↦ by
          refine ⟨?_, hR'0.trans hs.1, hs.2⟩
          rw [Set.mem_ofPred_eq, Real.rpow_neg (hR'0.trans hs.1).le,
            ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (hR'0.trans hs.1) _), inv_inv]
          by_cases ha0 : a.toReal ≤ 0
          · have ha_eq0 : a = 0 := by
              rw [← ENNReal.ofReal_toReal hatop, ENNReal.ofReal_eq_zero.mpr ha0]
            rw [ha_eq0]
            exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (hR'0.trans hs.1) _)
          · have hlt_rpow : a.toReal < s ^ (1 / q) := by
              have hbq : a.toReal ^ q < s := by
                have hs' : R' < s := hs.1
                simp only [R', ha0, ↓reduceIte] at hs'
                have hbq' : a.toReal ^ q < R := by
                  calc a.toReal ^ q < (R ^ (1 / q)) ^ q := Real.rpow_lt_rpow
                        (not_le.mp ha0).le hba hq
                    _ = R := by rw [← Real.rpow_mul hR.le, one_div_mul_cancel hq.ne', Real.rpow_one]
                linarith
              calc a.toReal = (a.toReal ^ q) ^ (1 / q) := by
                    rw [← Real.rpow_mul (not_le.mp ha0).le, mul_one_div_cancel hq.ne',
                      Real.rpow_one]
                _ < s ^ (1 / q) := Real.rpow_lt_rpow
                    (Real.rpow_nonneg (not_le.mp ha0).le _) hbq (one_div_pos.mpr hq)
            exact (ENNReal.lt_ofReal_iff_toReal_lt hatop).mpr hlt_rpow
        have ha' : volume ({x | a < (ENNReal.ofReal (x ^ (-(1 / q))))⁻¹} ∩ Ioo 0 R) = 0 := by
          simpa [Measure.restrict_apply' measurableSet_Ioo] using ha
        have hvol0 : volume (Ioo R' R) = 0 := measure_mono_null hsub ha'
        rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0
        linarith
    rw [h1, h2, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), ← Real.rpow_add hR,
      neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  rw [hardyEndpointConst_def]
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, one_pos⟩⟩
  rw [show (fun R : Ioi (0 : ℝ) ↦ (∫⁻ s in Ioi (R : ℝ), ENNReal.ofReal (s⁻¹ ^ 2)) ^ (1 / q) *
      essSup (fun s ↦ (ENNReal.ofReal (s ^ (-(1 / q))))⁻¹)
        (volume.restrict (Ioo 0 (R : ℝ)))) = fun _ ↦ 1 from funext fun ⟨R, hR⟩ ↦ hprod R hR]
  exact ciSup_const

/-- Concrete conjugate power-weight witness: for `0 < q`, `h = 1`, and `ω(t) = t^(1/q)`, the
conjugate endpoint constant equals `1`. -/
theorem conjHardyEndpointConst_one_rpow_inv {q : ℝ} (hq : 0 < q) :
    conjHardyEndpointConst q 1 (fun t ↦ ENNReal.ofReal (t ^ (1 / q))) = 1 := by
  rw [← hardyEndpointConst_inv_weights q (1 : ℝ → ℝ≥0∞) (fun t ↦ ENNReal.ofReal (t ^ (1 / q)))]
  rw [← hardyEndpointConst_inv_sq_rpow_neg_inv hq, hardyEndpointConst_def, hardyEndpointConst_def]
  refine iSup_congr fun ⟨R, _⟩ ↦ ?_
  simp only [Pi.one_apply, one_mul]
  congr 1
  refine essSup_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.inv_rpow hs.1.le, Real.rpow_neg hs.1.le]

/-- Concrete endpoint Hardy inequality (`1 ≤ q`) with `h(t) = t⁻²`, `ω(t) = t^(-1/q)`, and sharp
constant `1`. -/
theorem lintegral_eHardyOp_rpow_mul_inv_sq_le {q : ℝ} (hq : 1 ≤ q) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    (∫⁻ t in Ioi (0 : ℝ), eHardyOp f t ^ q * ENNReal.ofReal (t⁻¹ ^ 2)) ^ (1 / q) ≤
      ∫⁻ s in Ioi (0 : ℝ), f s * ENNReal.ofReal (s ^ (-(1 / q))) := by
  have hq0 := zero_lt_one.trans_le hq
  have hA := hardyEndpointConst_inv_sq_rpow_neg_inv hq0
  have hmeas : AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal (t⁻¹ ^ 2)) (volume.restrict (Ioi 0)) :=
    (ENNReal.measurable_ofReal.comp (measurable_inv.pow_const 2)).aemeasurable
  have h1 := lintegral_eHardyOp_rpow_mul_le_of_pos_of_ne_top hq hmeas hf
    (by rw [hA]; exact zero_lt_one) (by rw [hA]; exact ENNReal.one_ne_top)
  simpa only [hA, one_mul] using h1

end BochnerAndWitness

end MeasureTheory
