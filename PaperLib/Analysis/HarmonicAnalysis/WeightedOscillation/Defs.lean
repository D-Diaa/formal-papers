module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.WeightedMaximal
public import PaperLib.Analysis.HarmonicAnalysis.WeightedOscillation.LowerOsc

import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Integral.Average

/-!
# Weighted $\mathrm{BMO}_p(w)$ and $\mathrm{BLO}_p(w)$ Spaces

Defines the weighted oscillation seminorms and function spaces `weightedBMOpSeminorm`,
`weightedBMOSeminorm`, `MemWeightedBMOp`, `MemWeightedBMO`, `weightedBLOpSeminorm`,
`weightedBLOSeminorm`, `MemWeightedBLOp`, and `MemWeightedBLO`, proves their basic seminorm API,
verifies the $A_1$ Hölder inclusions $\mathrm{BMO}_p(w) \subseteq \mathrm{BMO}(w)$ and
$\mathrm{BLO}_p(w) \subseteq \mathrm{BLO}(w)$ ($1 \le p$), and establishes
$\mathrm{BLO}(w) \subseteq \mathrm{BMO}(w)$ (`weightedBMOSeminorm_le_two_mul_weightedBLOSeminorm`).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section WeightedOscHelper

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Weighted $L^1$-to-$L^p(w^{1-p})$ Hölder bound** on a measurable set `S` of positive finite
`μ.withDensity w`-measure (`1 ≤ p`). -/
theorem setLIntegral_div_le_rpow_setLIntegral_rpow_mul_weight_div
    {w : X → ℝ≥0∞} (hw : AEMeasurable w μ) {S : Set X} (hS : MeasurableSet S)
    (hν_pos : 0 < (μ.withDensity w) S) (hν_top : (μ.withDensity w) S < ∞)
    {g : X → ℝ≥0∞} (hg : AEMeasurable g (μ.restrict S)) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x in S, g x ∂μ) / (μ.withDensity w) S ≤
      ((∫⁻ x in S, g x ^ p * w x ^ (1 - p) ∂μ) / (μ.withDensity w) S) ^ (1 / p) := by
  rcases eq_or_lt_of_le hp with rfl | hp1; · simp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp1).mpr rfl
  let q := p / (p - 1); have hq0 : 0 < q := hpq.symm.pos; let νS := (μ.withDensity w) S
  have hw_fin := ae_lt_top' hw.restrict (ne_of_lt (by rwa [← withDensity_apply w hS]))
  by_cases hzero : ∃ᵐ x ∂μ.restrict S, w x = 0 ∧ 0 < g x
  · have hinf : ∫⁻ x in S, g x ^ p * w x ^ (1 - p) ∂μ = ∞ := by
      by_contra hlt
      exact hzero ((ae_lt_top' ((hg.pow_const p).mul (hw.restrict.pow_const (1 - p))) hlt).mono
        fun x hx ⟨hxw, hxg⟩ ↦ lt_irrefl ∞ (by
          dsimp only [Pi.mul_apply] at hx
          rwa [hxw, ENNReal.zero_rpow_of_neg (sub_neg.mpr hp1),
            ENNReal.mul_top (ENNReal.rpow_pos_of_nonneg hxg hp0.le).ne'] at hx))
    rw [hinf, ENNReal.top_div_of_ne_top hν_top.ne, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0)]
    exact le_top
  have hsplit : ∀ᵐ x ∂μ.restrict S, g x = (g x * w x ^ ((1 - p) / p)) * w x ^ (1 / q) := by
    filter_upwards [hw_fin, not_frequently.mp hzero] with x hx_top hx_not
    by_cases hxw : w x = 0
    · simp [show g x = 0 from by_contra fun hne ↦ hx_not ⟨hxw, pos_iff_ne_zero.mpr hne⟩]
    rw [mul_assoc, ← ENNReal.rpow_add _ _ hxw hx_top.ne,
      show (1 - p) / p + 1 / q = 0 by dsimp [q]; field_simp [hp0.ne']; ring,
      ENNReal.rpow_zero, mul_one]
  have hhold := (lintegral_congr_ae hsplit).le.trans (ENNReal.lintegral_mul_le_Lp_mul_Lq
    (μ.restrict S) hpq (hg.mul (hw.restrict.pow_const _)) (hw.restrict.pow_const _))
  have hlhs : ∫⁻ x in S, (g x * w x ^ ((1 - p) / p)) ^ p ∂μ =
      ∫⁻ x in S, g x ^ p * w x ^ (1 - p) ∂μ := lintegral_congr_ae (hw_fin.mono fun x _ ↦ by
    dsimp only; rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
      div_mul_cancel₀ _ hp0.ne'])
  have hrhs : ∫⁻ x in S, (w x ^ (1 / q)) ^ q ∂μ = νS := by
    change ∫⁻ x in S, (w x ^ (1 / q)) ^ q ∂μ = (μ.withDensity w) S
    rw [withDensity_apply w hS]; exact lintegral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one])
  rw [hlhs, hrhs] at hhold
  have hinv : νS ^ (1 / q) / νS = (νS ^ (1 / p))⁻¹ := by
    have h1q : 1 / q + -1 = -(1 / p) := by
      have := hpq.inv_add_inv_eq_one; simp only [one_div] at this ⊢; linarith
    change νS ^ (1 / q) / νS = (νS ^ (1 / p))⁻¹
    rw [ENNReal.div_eq_inv_mul, ← ENNReal.rpow_neg_one (x := νS),
      ← ENNReal.rpow_add _ _ hν_pos.ne' hν_top.ne, add_comm, h1q, ENNReal.rpow_neg]
  calc (∫⁻ x in S, g x ∂μ) / νS
    _ ≤ ((∫⁻ x in S, g x ^ p * w x ^ (1 - p) ∂μ) ^ (1 / p) * νS ^ (1 / q)) / νS :=
        ENNReal.div_le_div_right hhold νS
    _ = ((∫⁻ x in S, g x ^ p * w x ^ (1 - p) ∂μ) / νS) ^ (1 / p) := by
        rw [mul_div_assoc, hinv, ← ENNReal.inv_rpow,
          ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.div_eq_inv_mul, mul_comm]

private noncomputable def weightedOscSeminorm [PseudoMetricSpace X] (g : X → ℝ → X → ℝ≥0∞)
    (p : ℝ) (w : X → ℝ≥0∞) (μ : Measure X) : ℝ≥0∞ :=
  ⨆ (c : X) (r : ℝ),
    ((∫⁻ x in ball c r, g c r x ^ p * w x ^ (1 - p) ∂μ) / (μ.withDensity w) (ball c r)) ^ (1 / p)

private lemma weightedOscSeminorm_congr_ae [PseudoMetricSpace X] {g₁ g₂ : X → ℝ → X → ℝ≥0∞}
    {p : ℝ} {w : X → ℝ≥0∞} {μ : Measure X}
    (hg : ∀ c r, ∀ᵐ x ∂μ.restrict (ball c r), g₁ c r x = g₂ c r x) :
    weightedOscSeminorm g₁ p w μ = weightedOscSeminorm g₂ p w μ :=
  iSup_congr fun c ↦ iSup_congr fun r ↦ by
    congr 2; exact lintegral_congr_ae ((hg c r).mono fun x hx ↦ by dsimp only; rw [hx])

private lemma weightedOscSeminorm_congr_weight [PseudoMetricSpace X] {g : X → ℝ → X → ℝ≥0∞}
    {p : ℝ} {w₁ w₂ : X → ℝ≥0∞} (hw : w₁ =ᵐ[μ] w₂) :
    weightedOscSeminorm g p w₁ μ = weightedOscSeminorm g p w₂ μ :=
  iSup_congr fun c ↦ iSup_congr fun r ↦ by
    rw [withDensity_congr_ae hw]; congr 2
    exact lintegral_congr_ae ((ae_restrict_of_ae hw).mono fun x hx ↦ by simp only [hx])

private lemma weightedOscSeminorm_const_smul [PseudoMetricSpace X] {g g' : X → ℝ → X → ℝ≥0∞}
    {c₀ : ℝ≥0∞} (hc₀ : c₀ ≠ ∞) {p : ℝ} (hp : 0 < p) (w : X → ℝ≥0∞) (μ : Measure X)
    (hg : ∀ c r, ∀ᵐ x ∂μ.restrict (ball c r), g' c r x = c₀ * g c r x) :
    weightedOscSeminorm g' p w μ = c₀ * weightedOscSeminorm g p w μ := by
  simp only [weightedOscSeminorm]
  have hmul : ∀ c r, (∫⁻ x in ball c r, g' c r x ^ p * w x ^ (1 - p) ∂μ) =
      c₀ ^ p * ∫⁻ x in ball c r, g c r x ^ p * w x ^ (1 - p) ∂μ := fun c r ↦ by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le hc₀)]
    exact lintegral_congr_ae ((hg c r).mono fun x hx ↦ by
      dsimp only; rw [hx, ENNReal.mul_rpow_of_nonneg _ _ hp.le, mul_assoc])
  simp_rw [hmul, mul_div_assoc, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one, ENNReal.mul_iSup]

private lemma weightedOscSeminorm_one_le_of_withDensity [PseudoMetricSpace X]
    [OpensMeasurableSpace X] {g : X → ℝ → X → ℝ≥0∞}
    (hg : ∀ c r, AEMeasurable (g c r) (μ.restrict (ball c r))) {p : ℝ} (hp : 1 ≤ p)
    {w : X → ℝ≥0∞} (hw : AEMeasurable w μ) (hν : ∀ (c : X) {r : ℝ}, 0 < r →
      (μ.withDensity w) (ball c r) = 0 ∨ (μ.withDensity w) (ball c r) = ∞ →
        (∫⁻ x in ball c r, g c r x ∂μ) / (μ.withDensity w) (ball c r) ≤
          ((∫⁻ x in ball c r, g c r x ^ p * w x ^ (1 - p) ∂μ) /
            (μ.withDensity w) (ball c r)) ^ (1 / p)) :
    weightedOscSeminorm g 1 w μ ≤ weightedOscSeminorm g p w μ := by
  refine iSup₂_le fun c r ↦ ?_
  simp only [ENNReal.rpow_one, sub_self, ENNReal.rpow_zero, mul_one, div_one]
  rcases le_or_gt r 0 with hr | hr; · simp [ball_eq_empty.2 hr]
  rcases eq_or_ne ((μ.withDensity w) (ball c r)) ∞ with hν_top | hν_top
  · exact (hν c hr (Or.inr hν_top)).trans (le_iSup₂_of_le c r le_rfl)
  rcases eq_or_ne ((μ.withDensity w) (ball c r)) 0 with hν0 | hν0
  · exact (hν c hr (Or.inl hν0)).trans (le_iSup₂_of_le c r le_rfl)
  exact (setLIntegral_div_le_rpow_setLIntegral_rpow_mul_weight_div hw measurableSet_ball
    (pos_iff_ne_zero.mpr hν0) (lt_top_iff_ne_top.mpr hν_top) (hg c r) hp).trans
    (le_iSup₂_of_le c r le_rfl)

private lemma weightedOscSeminorm_one_le_of_a1 [PseudoMetricSpace X] [OpensMeasurableSpace X]
    {g : X → ℝ → X → ℝ≥0∞} (hg : ∀ c r, AEMeasurable (g c r) (μ.restrict (ball c r)))
    {p : ℝ} (hp : 1 ≤ p) {w : X → ℝ≥0∞} (hw : IsMuckenhouptOne μ w) :
    weightedOscSeminorm g 1 w μ ≤ weightedOscSeminorm g p w μ :=
  weightedOscSeminorm_one_le_of_withDensity hg hp hw.1 fun c {r} _ h ↦ by
    rcases h with hν0 | hνt
    · have hμ0 : μ (ball c r) = 0 := by_contra fun hp0 ↦
        (withDensity_ball_pos hw.1 (hw.2.1.mono fun _ h ↦ h.1) (pos_iff_ne_zero.mpr hp0)).ne' hν0
      simp [Measure.restrict_eq_zero.2 hμ0]
    · simp [hνt]

end WeightedOscHelper

section WeightedBMO

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {μ : Measure X} {p : ℝ} {w w₁ w₂ : X → ℝ≥0∞} {f g : X → F} {a : ℝ≥0∞}

/-- The **weighted $\mathrm{BMO}_p(w)$ seminorm** of `f : X → F` with weight `w` and `μ`. -/
noncomputable def weightedBMOpSeminorm (p : ℝ) (w : X → ℝ≥0∞) (f : X → F)
    (μ : Measure X) : ℝ≥0∞ :=
  ⨆ (c : X) (r : ℝ),
    ((∫⁻ x in ball c r, ‖f x - ⨍ z in ball c r, f z ∂μ‖ₑ ^ p * w x ^ (1 - p) ∂μ) /
      (μ.withDensity w) (ball c r)) ^ (1 / p)

/-- The **weighted $\mathrm{BMO}(w)$ seminorm** (`p = 1`) of `f : X → F`. -/
noncomputable def weightedBMOSeminorm (w : X → ℝ≥0∞) (f : X → F) (μ : Measure X) : ℝ≥0∞ :=
  weightedBMOpSeminorm 1 w f μ

theorem weightedBMOpSeminorm_def (p : ℝ) (w : X → ℝ≥0∞) (f : X → F) (μ : Measure X) :
    weightedBMOpSeminorm p w f μ = ⨆ (c : X) (r : ℝ),
      ((∫⁻ x in ball c r, ‖f x - ⨍ z in ball c r, f z ∂μ‖ₑ ^ p * w x ^ (1 - p) ∂μ) /
        (μ.withDensity w) (ball c r)) ^ (1 / p) := by rfl

theorem weightedBMOSeminorm_def (w : X → ℝ≥0∞) (f : X → F) (μ : Measure X) :
    weightedBMOSeminorm w f μ = weightedBMOpSeminorm 1 w f μ := by rfl

@[simp] theorem weightedBMOSeminorm_eq_weightedBMOpSeminorm_one (w : X → ℝ≥0∞) (f : X → F)
    (μ : Measure X) : weightedBMOSeminorm w f μ = weightedBMOpSeminorm 1 w f μ := by rfl

theorem weightedBMOpSeminorm_one_eq_iSup (w : X → ℝ≥0∞) (f : X → F) (μ : Measure X) :
    weightedBMOpSeminorm 1 w f μ = ⨆ (c : X) (r : ℝ),
      (∫⁻ x in ball c r, ‖f x - ⨍ z in ball c r, f z ∂μ‖ₑ ∂μ) /
        (μ.withDensity w) (ball c r) := by simp [weightedBMOpSeminorm_def]

theorem ball_le_weightedBMOpSeminorm (p : ℝ) (w : X → ℝ≥0∞) (f : X → F) (μ : Measure X)
    (c : X) (r : ℝ) :
    ((∫⁻ x in ball c r, ‖f x - ⨍ z in ball c r, f z ∂μ‖ₑ ^ p * w x ^ (1 - p) ∂μ) /
      (μ.withDensity w) (ball c r)) ^ (1 / p) ≤ weightedBMOpSeminorm p w f μ :=
  le_iSup₂_of_le c r le_rfl

theorem ball_le_weightedBMOSeminorm (w : X → ℝ≥0∞) (f : X → F) (μ : Measure X) (c : X) (r : ℝ) :
    (∫⁻ x in ball c r, ‖f x - ⨍ z in ball c r, f z ∂μ‖ₑ ∂μ) / (μ.withDensity w) (ball c r) ≤
      weightedBMOSeminorm w f μ := by
  simpa [weightedBMOSeminorm_def] using ball_le_weightedBMOpSeminorm 1 w f μ c r

theorem weightedBMOpSeminorm_le_iff : weightedBMOpSeminorm p w f μ ≤ a ↔ ∀ c r,
    ((∫⁻ x in ball c r, ‖f x - ⨍ z in ball c r, f z ∂μ‖ₑ ^ p * w x ^ (1 - p) ∂μ) /
      (μ.withDensity w) (ball c r)) ^ (1 / p) ≤ a := iSup₂_le_iff

theorem weightedBMOpSeminorm_le (h : ∀ c r,
    ((∫⁻ x in ball c r, ‖f x - ⨍ z in ball c r, f z ∂μ‖ₑ ^ p * w x ^ (1 - p) ∂μ) /
      (μ.withDensity w) (ball c r)) ^ (1 / p) ≤ a) : weightedBMOpSeminorm p w f μ ≤ a :=
  weightedBMOpSeminorm_le_iff.2 h

theorem weightedBMOSeminorm_le_iff : weightedBMOSeminorm w f μ ≤ a ↔ ∀ c r,
    (∫⁻ x in ball c r, ‖f x - ⨍ z in ball c r, f z ∂μ‖ₑ ∂μ) /
      (μ.withDensity w) (ball c r) ≤ a := by
  simpa only [weightedBMOSeminorm_def, weightedBMOpSeminorm_one_eq_iSup] using iSup₂_le_iff

theorem weightedBMOSeminorm_le (h : ∀ c r,
    (∫⁻ x in ball c r, ‖f x - ⨍ z in ball c r, f z ∂μ‖ₑ ∂μ) /
      (μ.withDensity w) (ball c r) ≤ a) : weightedBMOSeminorm w f μ ≤ a :=
  weightedBMOSeminorm_le_iff.2 h

theorem weightedBMOpSeminorm_congr_ae (h : f =ᵐ[μ] g) :
    weightedBMOpSeminorm p w f μ = weightedBMOpSeminorm p w g μ :=
  weightedOscSeminorm_congr_ae fun _ _ ↦ (ae_restrict_of_ae h).mono fun _ hx ↦ by
    rw [hx, average_congr (ae_restrict_of_ae h)]

theorem weightedBMOSeminorm_congr_ae (h : f =ᵐ[μ] g) :
    weightedBMOSeminorm w f μ = weightedBMOSeminorm w g μ := weightedBMOpSeminorm_congr_ae h

theorem weightedBMOpSeminorm_congr_weight_ae (hw : w₁ =ᵐ[μ] w₂) :
    weightedBMOpSeminorm p w₁ f μ = weightedBMOpSeminorm p w₂ f μ :=
  weightedOscSeminorm_congr_weight hw

theorem weightedBMOSeminorm_congr_weight_ae (hw : w₁ =ᵐ[μ] w₂) :
    weightedBMOSeminorm w₁ f μ = weightedBMOSeminorm w₂ f μ :=
  weightedBMOpSeminorm_congr_weight_ae hw

@[simp] theorem weightedBMOpSeminorm_const_one (f : X → F) (μ : Measure X) :
    weightedBMOpSeminorm 1 (fun _ ↦ (1 : ℝ≥0∞)) f μ = TauCeti.bmoSeminorm f μ := by
  have hw1 : (μ.withDensity fun _ ↦ (1 : ℝ≥0∞)) = μ := by
    rw [show (fun _ : X ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
  refine le_antisymm ?_ (TauCeti.bmoSeminorm_le fun c r ↦ ?_)
  · rw [weightedBMOpSeminorm_one_eq_iSup, hw1]; exact iSup₂_le fun c r ↦ by
      simpa only [← setLAverage_eq] using
        TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ c r
  · rw [setLAverage_eq]
    exact le_trans (by rw [hw1]) (ball_le_weightedBMOSeminorm (fun _ ↦ 1) f μ c r)

theorem weightedBMOSeminorm_const_one (f : X → F) (μ : Measure X) :
    weightedBMOSeminorm (fun _ ↦ (1 : ℝ≥0∞)) f μ = TauCeti.bmoSeminorm f μ :=
  weightedBMOpSeminorm_const_one f μ

@[simp] theorem weightedBMOpSeminorm_zero {p : ℝ} (hp : 0 < p) (w : X → ℝ≥0∞) (μ : Measure X) :
    weightedBMOpSeminorm p w (0 : X → F) μ = 0 := by simp [weightedBMOpSeminorm_def, hp]

theorem weightedBMOSeminorm_zero (w : X → ℝ≥0∞) (μ : Measure X) :
    weightedBMOSeminorm w (0 : X → F) μ = 0 := weightedBMOpSeminorm_zero one_pos w μ

@[simp] theorem weightedBMOpSeminorm_const [ProperSpace X] [IsFiniteMeasureOnCompacts μ]
    [CompleteSpace F] {p : ℝ} (hp : 0 < p) (w : X → ℝ≥0∞) (b : F) :
    weightedBMOpSeminorm p w (fun _ : X ↦ b) μ = 0 :=
  nonpos_iff_eq_zero.mp (weightedBMOpSeminorm_le fun c r ↦ by
    rcases eq_or_ne (μ (ball c r)) 0 with h0 | h0; · simp [Measure.restrict_eq_zero.2 h0, hp]
    · rw [setAverage_const h0 measure_ball_lt_top.ne]; simp [hp])

theorem weightedBMOSeminorm_const [ProperSpace X] [IsFiniteMeasureOnCompacts μ]
    [CompleteSpace F] (w : X → ℝ≥0∞) (b : F) :
    weightedBMOSeminorm w (fun _ : X ↦ b) μ = 0 := weightedBMOpSeminorm_const one_pos w b

@[simp] theorem weightedBMOpSeminorm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] [SMulCommClass ℝ 𝕜 F] {p : ℝ} (hp : 0 < p) (w : X → ℝ≥0∞)
    (k : 𝕜) (f : X → F) (μ : Measure X) :
    weightedBMOpSeminorm p w (k • f) μ = ‖k‖ₑ * weightedBMOpSeminorm p w f μ :=
  weightedOscSeminorm_const_smul eNorm_ne_top hp w μ fun _ _ ↦ .of_forall fun _ ↦ by
    simp only [Pi.smul_apply]
    rw [setAverage_eq, integral_smul, smul_comm, ← setAverage_eq, ← smul_sub, eNorm_smul]

theorem weightedBMOSeminorm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] [SMulCommClass ℝ 𝕜 F] (w : X → ℝ≥0∞) (k : 𝕜) (f : X → F)
    (μ : Measure X) : weightedBMOSeminorm w (k • f) μ = ‖k‖ₑ * weightedBMOSeminorm w f μ :=
  weightedBMOpSeminorm_const_smul one_pos w k f μ

theorem weightedBMOSeminorm_neg (w : X → ℝ≥0∞) (f : X → F) (μ : Measure X) :
    weightedBMOSeminorm w (-f) μ = weightedBMOSeminorm w f μ := by
  simpa using weightedBMOSeminorm_const_smul w (-1 : ℝ) f μ

@[simp] theorem weightedBMOpSeminorm_add_const [ProperSpace X] [IsFiniteMeasureOnCompacts μ]
    [OpensMeasurableSpace X] [CompleteSpace F] {p : ℝ} (hp : 1 ≤ p) {w : X → ℝ≥0∞}
    (hw : AEMeasurable w μ) {f : X → F} (hf : AEStronglyMeasurable f μ) (b : F) :
    weightedBMOpSeminorm p w (fun y ↦ f y + b) μ = weightedBMOpSeminorm p w f μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  simp only [weightedBMOpSeminorm_def]; refine iSup_congr fun c ↦ iSup_congr fun r ↦ ?_
  set B := ball c r; rcases eq_or_ne (μ B) 0 with h0 | h0; · simp [Measure.restrict_eq_zero.2 h0]
  have hBt : μ B ≠ ∞ := measure_ball_lt_top.ne
  have : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.mpr hBt
  by_cases hfi : IntegrableOn f B μ
  · have havg : ⨍ z in B, (f z + b) ∂μ = ⨍ z in B, f z ∂μ + b := by
      have h := average_add hfi (integrable_const b); simp only [Pi.add_apply] at h
      rw [h, setAverage_const h0 hBt]
    simp only [havg, add_sub_add_right_eq_sub]
  · have htop_pair : ∀ (g : X → F), AEStronglyMeasurable g μ → ¬ IntegrableOn g B μ →
        ((∫⁻ x in B, ‖g x - ⨍ z in B, g z ∂μ‖ₑ ^ p * w x ^ (1 - p) ∂μ) /
          (μ.withDensity w) B) ^ (1 / p) = if (μ.withDensity w) B = ∞ then 0 else ∞ := by
      intro g hg hgi; split_ifs with hνt; · simp [hνt, hp0]
      have hosc : ∫⁻ x in B, ‖g x - ⨍ z in B, g z ∂μ‖ₑ ∂μ = ∞ := by
        rw [← measure_mul_setLAverage _ hBt,
          TauCeti.setLAverage_enorm_sub_const_eq_top hg.restrict hBt hgi _, ENNReal.mul_top h0]
      rcases eq_or_ne ((μ.withDensity w) B) 0 with hν0 | hν0
      · rcases lt_or_eq_of_le hp with hp1 | rfl
        · have hw0 : w =ᵐ[μ.restrict B] 0 := by
            rwa [withDensity_apply _ measurableSet_ball, lintegral_eq_zero_iff' hw.restrict] at hν0
          have hinf : ∫⁻ x in B, ‖g x - ⨍ z in B, g z ∂μ‖ₑ ^ p * w x ^ (1 - p) ∂μ = ∞ :=
            by_contra fun hfin ↦ hgi ((integrable_const (⨍ z in B, g z ∂μ)).congr (by
              have hAE : AEMeasurable (fun x ↦ ‖g x - ⨍ z in B, g z ∂μ‖ₑ ^ p * w x ^ (1 - p))
                  (μ.restrict B) :=
                ((hg.restrict.sub
                  (aestronglyMeasurable_const (b := ⨍ z in B, g z ∂μ))).eNorm.pow_const p).mul
                  (hw.restrict.pow_const (1 - p))
              filter_upwards [ae_lt_top' hAE hfin, hw0] with x hlt hwx
              symm; by_contra hne; change w x = 0 at hwx
              rw [hwx, ENNReal.zero_rpow_of_neg (sub_neg.mpr hp1), ENNReal.mul_top
                (ENNReal.rpow_pos_of_nonneg (eNorm_pos.mpr (sub_ne_zero.mpr hne)) hp0.le).ne']
                at hlt
              exact lt_irrefl ∞ hlt))
          rw [hinf, hν0, ENNReal.div_zero ENNReal.top_ne_zero,
            ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0)]
        · simp [hosc, hν0, ENNReal.div_zero ENNReal.top_ne_zero]
      · have hhold := setLIntegral_div_le_rpow_setLIntegral_rpow_mul_weight_div hw
          measurableSet_ball (pos_iff_ne_zero.mpr hν0) (lt_top_iff_ne_top.mpr hνt)
          (hg.restrict.sub (aestronglyMeasurable_const (b := ⨍ z in B, g z ∂μ))).eNorm hp
        dsimp only [Pi.sub_apply] at hhold
        rw [hosc, ENNReal.top_div_of_ne_top hνt] at hhold; exact top_le_iff.mp hhold
    rw [htop_pair (fun y ↦ f y + b) (hf.add aestronglyMeasurable_const)
      (fun h ↦ hfi (integrable_add_const_iff.1 h)), htop_pair f hf hfi]

/-- A function `f : X → F` belongs to **weighted $\mathrm{BMO}_p(w)$** (`MemWeightedBMOp`). -/
def MemWeightedBMOp (p : ℝ) (w : X → ℝ≥0∞) (f : X → F) (μ : Measure X) : Prop :=
  LocallyIntegrable f μ ∧ weightedBMOpSeminorm p w f μ < ∞

/-- A function `f : X → F` belongs to **weighted $\mathrm{BMO}(w)$** (`MemWeightedBMO`). -/
def MemWeightedBMO (w : X → ℝ≥0∞) (f : X → F) (μ : Measure X) : Prop :=
  MemWeightedBMOp 1 w f μ

theorem memWeightedBMOp_def (p : ℝ) (w : X → ℝ≥0∞) (f : X → F) (μ : Measure X) :
    MemWeightedBMOp p w f μ = (LocallyIntegrable f μ ∧ weightedBMOpSeminorm p w f μ < ∞) := by
  rfl

theorem memWeightedBMO_def (w : X → ℝ≥0∞) (f : X → F) (μ : Measure X) :
    MemWeightedBMO w f μ = MemWeightedBMOp 1 w f μ := by rfl

@[simp, grind =] theorem memWeightedBMOp_iff :
    MemWeightedBMOp p w f μ ↔ LocallyIntegrable f μ ∧ weightedBMOpSeminorm p w f μ < ∞ := Iff.rfl

theorem memWeightedBMO_iff :
    MemWeightedBMO w f μ ↔ LocallyIntegrable f μ ∧ weightedBMOSeminorm w f μ < ∞ := Iff.rfl

theorem MemWeightedBMOp.locallyIntegrable (hf : MemWeightedBMOp p w f μ) :
    LocallyIntegrable f μ := hf.1

theorem MemWeightedBMOp.seminorm_lt_top (hf : MemWeightedBMOp p w f μ) :
    weightedBMOpSeminorm p w f μ < ∞ := hf.2

theorem MemWeightedBMO.locallyIntegrable (hf : MemWeightedBMO w f μ) :
    LocallyIntegrable f μ := hf.1

theorem MemWeightedBMO.seminorm_lt_top (hf : MemWeightedBMO w f μ) :
    weightedBMOSeminorm w f μ < ∞ := hf.2

theorem MemWeightedBMOp.congr_ae (hf : MemWeightedBMOp p w f μ) (h : f =ᵐ[μ] g) :
    MemWeightedBMOp p w g μ := ⟨hf.1.congr h, weightedBMOpSeminorm_congr_ae h ▸ hf.2⟩

theorem MemWeightedBMO.congr_ae (hf : MemWeightedBMO w f μ) (h : f =ᵐ[μ] g) :
    MemWeightedBMO w g μ := MemWeightedBMOp.congr_ae hf h

theorem memWeightedBMOp_zero {p : ℝ} (hp : 0 < p) (w : X → ℝ≥0∞) :
    MemWeightedBMOp p w (0 : X → F) μ := ⟨locallyIntegrable_zero, by simp [hp]⟩

theorem memWeightedBMO_zero (w : X → ℝ≥0∞) : MemWeightedBMO w (0 : X → F) μ :=
  memWeightedBMOp_zero one_pos w

theorem memWeightedBMOp_const [ProperSpace X] [IsFiniteMeasureOnCompacts μ] [CompleteSpace F]
    {p : ℝ} (hp : 0 < p) (w : X → ℝ≥0∞) (b : F) : MemWeightedBMOp p w (fun _ : X ↦ b) μ :=
  ⟨locallyIntegrable_const b, by simp [hp]⟩

theorem memWeightedBMO_const [ProperSpace X] [IsFiniteMeasureOnCompacts μ] [CompleteSpace F]
    (w : X → ℝ≥0∞) (b : F) : MemWeightedBMO w (fun _ : X ↦ b) μ :=
  memWeightedBMOp_const one_pos w b

theorem MemWeightedBMOp.const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] [SMulCommClass ℝ 𝕜 F] {p : ℝ} (hp : 0 < p)
    (hf : MemWeightedBMOp p w f μ) (k : 𝕜) : MemWeightedBMOp p w (k • f) μ :=
  ⟨hf.1.smul k, by
    rw [weightedBMOpSeminorm_const_smul hp]; exact ENNReal.mul_lt_top eNorm_lt_top hf.2⟩

theorem MemWeightedBMO.const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] [SMulCommClass ℝ 𝕜 F] (hf : MemWeightedBMO w f μ) (k : 𝕜) :
    MemWeightedBMO w (k • f) μ := MemWeightedBMOp.const_smul one_pos hf k

theorem MemWeightedBMO.neg (hf : MemWeightedBMO w f μ) : MemWeightedBMO w (-f) μ := by
  simpa using hf.const_smul (-1 : ℝ)

theorem memWeightedBMO_const_one_iff :
    MemWeightedBMO (fun _ ↦ (1 : ℝ≥0∞)) f μ ↔ TauCeti.MemBMO f μ := by
  simp only [memWeightedBMO_iff, TauCeti.memBMO_iff, weightedBMOSeminorm_const_one]

theorem setLIntegral_enorm_sub_setAverage_div_le_weightedBMOp [OpensMeasurableSpace X]
    {p : ℝ} (hp : 1 ≤ p) {w : X → ℝ≥0∞} (hw : AEMeasurable w μ) {f : X → F}
    (hf : AEStronglyMeasurable f μ) {c : X} {r : ℝ} (hν_pos : 0 < (μ.withDensity w) (ball c r))
    (hν_top : (μ.withDensity w) (ball c r) < ∞) :
    (∫⁻ x in ball c r, ‖f x - ⨍ z in ball c r, f z ∂μ‖ₑ ∂μ) /
        (μ.withDensity w) (ball c r) ≤ weightedBMOpSeminorm p w f μ :=
  (setLIntegral_div_le_rpow_setLIntegral_rpow_mul_weight_div hw measurableSet_ball hν_pos hν_top
    (hf.sub aestronglyMeasurable_const).eNorm.restrict hp).trans
    (ball_le_weightedBMOpSeminorm p w f μ c r)

theorem IsMuckenhouptOne.weightedBMOSeminorm_le_weightedBMOpSeminorm [OpensMeasurableSpace X]
    {p : ℝ} (hp : 1 ≤ p) {w : X → ℝ≥0∞} (hw : IsMuckenhouptOne μ w) {f : X → F}
    (hf : AEStronglyMeasurable f μ) :
    weightedBMOSeminorm w f μ ≤ weightedBMOpSeminorm p w f μ :=
  weightedOscSeminorm_one_le_of_a1
    (fun _ _ ↦ (hf.sub aestronglyMeasurable_const).eNorm.restrict) hp hw

theorem weightedBMOSeminorm_le_weightedBMOpSeminorm_of_withDensity [OpensMeasurableSpace X]
    {p : ℝ} (hp : 1 ≤ p) {w : X → ℝ≥0∞} (hw : AEMeasurable w μ) {f : X → F}
    (hf : AEStronglyMeasurable f μ) (hν : ∀ (c : X) {r : ℝ}, 0 < r →
      0 < (μ.withDensity w) (ball c r) ∧ (μ.withDensity w) (ball c r) < ∞) :
    weightedBMOSeminorm w f μ ≤ weightedBMOpSeminorm p w f μ :=
  weightedOscSeminorm_one_le_of_withDensity
    (fun _ _ ↦ (hf.sub aestronglyMeasurable_const).eNorm.restrict) hp hw
    (fun c {_r} hr h ↦ h.elim (fun h0 ↦ absurd h0 (hν c hr).1.ne')
      (fun ht ↦ absurd ht (hν c hr).2.ne))

theorem IsMuckenhouptOne.memWeightedBMO_of_memWeightedBMOp [OpensMeasurableSpace X]
    [SecondCountableTopology X] {p : ℝ} (hp : 1 ≤ p) {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptOne μ w) {f : X → F} (hf : MemWeightedBMOp p w f μ) :
    MemWeightedBMO w f μ :=
  ⟨hf.1, (hw.weightedBMOSeminorm_le_weightedBMOpSeminorm hp hf.1.aestronglyMeasurable).trans_lt
    hf.2⟩

end WeightedBMO

section WeightedBLO

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {p : ℝ}
  {w w₁ w₂ : X → ℝ≥0∞} {f g : X → ℝ} {a : ℝ≥0∞}

/-- The **weighted $\mathrm{BLO}_p(w)$ seminorm** of `f : X → ℝ`. -/
noncomputable def weightedBLOpSeminorm (p : ℝ) (w : X → ℝ≥0∞) (f : X → ℝ)
    (μ : Measure X) : ℝ≥0∞ :=
  ⨆ (c : X) (r : ℝ),
    ((∫⁻ x in ball c r, eLowerOsc f (ball c r) μ x ^ p * w x ^ (1 - p) ∂μ) /
      (μ.withDensity w) (ball c r)) ^ (1 / p)

/-- The **weighted $\mathrm{BLO}(w)$ seminorm** (`p = 1`) of `f : X → ℝ`. -/
noncomputable def weightedBLOSeminorm (w : X → ℝ≥0∞) (f : X → ℝ) (μ : Measure X) : ℝ≥0∞ :=
  weightedBLOpSeminorm 1 w f μ

theorem weightedBLOpSeminorm_def (p : ℝ) (w : X → ℝ≥0∞) (f : X → ℝ) (μ : Measure X) :
    weightedBLOpSeminorm p w f μ = ⨆ (c : X) (r : ℝ),
      ((∫⁻ x in ball c r, eLowerOsc f (ball c r) μ x ^ p * w x ^ (1 - p) ∂μ) /
        (μ.withDensity w) (ball c r)) ^ (1 / p) := by rfl

theorem weightedBLOSeminorm_def (w : X → ℝ≥0∞) (f : X → ℝ) (μ : Measure X) :
    weightedBLOSeminorm w f μ = weightedBLOpSeminorm 1 w f μ := by rfl

@[simp] theorem weightedBLOSeminorm_eq_weightedBLOpSeminorm_one (w : X → ℝ≥0∞) (f : X → ℝ)
    (μ : Measure X) : weightedBLOSeminorm w f μ = weightedBLOpSeminorm 1 w f μ := by rfl

theorem weightedBLOpSeminorm_one_eq_iSup (w : X → ℝ≥0∞) (f : X → ℝ) (μ : Measure X) :
    weightedBLOpSeminorm 1 w f μ = ⨆ (c : X) (r : ℝ),
      (∫⁻ x in ball c r, eLowerOsc f (ball c r) μ x ∂μ) / (μ.withDensity w) (ball c r) := by
  simp [weightedBLOpSeminorm_def]

theorem ball_le_weightedBLOpSeminorm (p : ℝ) (w : X → ℝ≥0∞) (f : X → ℝ) (μ : Measure X)
    (c : X) (r : ℝ) :
    ((∫⁻ x in ball c r, eLowerOsc f (ball c r) μ x ^ p * w x ^ (1 - p) ∂μ) /
      (μ.withDensity w) (ball c r)) ^ (1 / p) ≤ weightedBLOpSeminorm p w f μ :=
  le_iSup₂_of_le c r le_rfl

theorem ball_le_weightedBLOSeminorm (w : X → ℝ≥0∞) (f : X → ℝ) (μ : Measure X) (c : X) (r : ℝ) :
    (∫⁻ x in ball c r, eLowerOsc f (ball c r) μ x ∂μ) / (μ.withDensity w) (ball c r) ≤
      weightedBLOSeminorm w f μ := by
  simpa [weightedBLOSeminorm_def] using ball_le_weightedBLOpSeminorm 1 w f μ c r

theorem weightedBLOpSeminorm_le_iff : weightedBLOpSeminorm p w f μ ≤ a ↔ ∀ c r,
    ((∫⁻ x in ball c r, eLowerOsc f (ball c r) μ x ^ p * w x ^ (1 - p) ∂μ) /
      (μ.withDensity w) (ball c r)) ^ (1 / p) ≤ a := iSup₂_le_iff

theorem weightedBLOpSeminorm_le (h : ∀ c r,
    ((∫⁻ x in ball c r, eLowerOsc f (ball c r) μ x ^ p * w x ^ (1 - p) ∂μ) /
      (μ.withDensity w) (ball c r)) ^ (1 / p) ≤ a) : weightedBLOpSeminorm p w f μ ≤ a :=
  weightedBLOpSeminorm_le_iff.2 h

theorem weightedBLOSeminorm_le_iff : weightedBLOSeminorm w f μ ≤ a ↔ ∀ c r,
    (∫⁻ x in ball c r, eLowerOsc f (ball c r) μ x ∂μ) / (μ.withDensity w) (ball c r) ≤ a := by
  simpa only [weightedBLOSeminorm_def, weightedBLOpSeminorm_one_eq_iSup] using iSup₂_le_iff

theorem weightedBLOSeminorm_le (h : ∀ c r,
    (∫⁻ x in ball c r, eLowerOsc f (ball c r) μ x ∂μ) /
      (μ.withDensity w) (ball c r) ≤ a) : weightedBLOSeminorm w f μ ≤ a :=
  weightedBLOSeminorm_le_iff.2 h

theorem weightedBLOpSeminorm_congr_ae (h : f =ᵐ[μ] g) :
    weightedBLOpSeminorm p w f μ = weightedBLOpSeminorm p w g μ :=
  weightedOscSeminorm_congr_ae fun _ _ ↦ eLowerOsc_congr_ae (ae_restrict_of_ae h)

theorem weightedBLOSeminorm_congr_ae (h : f =ᵐ[μ] g) :
    weightedBLOSeminorm w f μ = weightedBLOSeminorm w g μ := weightedBLOpSeminorm_congr_ae h

theorem weightedBLOpSeminorm_congr_weight_ae (hw : w₁ =ᵐ[μ] w₂) :
    weightedBLOpSeminorm p w₁ f μ = weightedBLOpSeminorm p w₂ f μ :=
  weightedOscSeminorm_congr_weight hw

theorem weightedBLOSeminorm_congr_weight_ae (hw : w₁ =ᵐ[μ] w₂) :
    weightedBLOSeminorm w₁ f μ = weightedBLOSeminorm w₂ f μ :=
  weightedBLOpSeminorm_congr_weight_ae hw

@[simp] theorem weightedBLOpSeminorm_const_one (f : X → ℝ) (μ : Measure X) :
    weightedBLOpSeminorm 1 (fun _ ↦ (1 : ℝ≥0∞)) f μ = metricBLOSeminorm f μ := by
  have hw1 : (μ.withDensity fun _ ↦ (1 : ℝ≥0∞)) = μ := by
    rw [show (fun _ : X ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
  simp only [weightedBLOpSeminorm_one_eq_iSup, hw1, metricBLOSeminorm_def, setLAverage_eq]

theorem weightedBLOSeminorm_const_one (f : X → ℝ) (μ : Measure X) :
    weightedBLOSeminorm (fun _ ↦ (1 : ℝ≥0∞)) f μ = metricBLOSeminorm f μ :=
  weightedBLOpSeminorm_const_one f μ

@[simp] theorem weightedBLOpSeminorm_const {p : ℝ} (hp : 0 < p) (w : X → ℝ≥0∞) (b : ℝ)
    (μ : Measure X) : weightedBLOpSeminorm p w (fun _ : X ↦ b) μ = 0 := by
  simp [weightedBLOpSeminorm_def, hp]

theorem weightedBLOSeminorm_const (w : X → ℝ≥0∞) (b : ℝ) (μ : Measure X) :
    weightedBLOSeminorm w (fun _ : X ↦ b) μ = 0 := weightedBLOpSeminorm_const one_pos w b μ

@[simp] theorem weightedBLOpSeminorm_zero {p : ℝ} (hp : 0 < p) (w : X → ℝ≥0∞) (μ : Measure X) :
    weightedBLOpSeminorm p w (0 : X → ℝ) μ = 0 := weightedBLOpSeminorm_const hp w 0 μ

theorem weightedBLOSeminorm_zero (w : X → ℝ≥0∞) (μ : Measure X) :
    weightedBLOSeminorm w (0 : X → ℝ) μ = 0 := weightedBLOpSeminorm_zero one_pos w μ

@[simp] theorem weightedBLOpSeminorm_add_const (p : ℝ) (w : X → ℝ≥0∞) (f : X → ℝ) (b : ℝ)
    (μ : Measure X) :
    weightedBLOpSeminorm p w (fun y ↦ f y + b) μ = weightedBLOpSeminorm p w f μ := by
  simp [weightedBLOpSeminorm_def]

theorem weightedBLOSeminorm_add_const (w : X → ℝ≥0∞) (f : X → ℝ) (b : ℝ) (μ : Measure X) :
    weightedBLOSeminorm w (fun y ↦ f y + b) μ = weightedBLOSeminorm w f μ :=
  weightedBLOpSeminorm_add_const 1 w f b μ

@[simp] theorem weightedBLOpSeminorm_const_smul_of_nonneg {p : ℝ} (hp : 0 < p) (w : X → ℝ≥0∞)
    {k : ℝ} (hk : 0 ≤ k) (f : X → ℝ) (μ : Measure X) :
    weightedBLOpSeminorm p w (fun y ↦ k * f y) μ =
      ENNReal.ofReal k * weightedBLOpSeminorm p w f μ :=
  weightedOscSeminorm_const_smul ENNReal.ofReal_ne_top hp w μ fun c r ↦
    .of_forall fun x ↦ eLowerOsc_const_smul_of_nonneg hk f (ball c r) μ x

theorem weightedBLOSeminorm_const_smul_of_nonneg (w : X → ℝ≥0∞) {k : ℝ} (hk : 0 ≤ k)
    (f : X → ℝ) (μ : Measure X) :
    weightedBLOSeminorm w (fun y ↦ k * f y) μ = ENNReal.ofReal k * weightedBLOSeminorm w f μ :=
  weightedBLOpSeminorm_const_smul_of_nonneg one_pos w hk f μ

/-- **Weighted BMO is controlled by twice weighted BLO**:
`weightedBMOSeminorm w f μ ≤ 2 * weightedBLOSeminorm w f μ`. -/
theorem weightedBMOSeminorm_le_two_mul_weightedBLOSeminorm [ProperSpace X]
    [IsFiniteMeasureOnCompacts μ] {f : X → ℝ} (hf : AEStronglyMeasurable f μ) (w : X → ℝ≥0∞) :
    weightedBMOSeminorm w f μ ≤ 2 * weightedBLOSeminorm w f μ := by
  refine weightedBMOSeminorm_le fun c r ↦ ?_; set B := ball c r
  rcases eq_or_ne (μ B) 0 with h0 | h0; · simp [Measure.restrict_eq_zero.2 h0]
  have htop : μ B ≠ ∞ := measure_ball_lt_top.ne
  rcases eq_or_ne ((μ.withDensity w) B) ∞ with hν_top | hν_top; · simp [hν_top]
  rcases eq_or_ne ((μ.withDensity w) B) 0 with hν0 | hν0
  · by_cases hzero : ∫⁻ y in B, eLowerOsc f B μ y ∂μ = 0
    · obtain ⟨m₀, _, heq⟩ := integrableOn_of_setLIntegral_eLowerOsc_lt_top hf h0 htop
        (hzero ▸ ENNReal.zero_lt_top)
      have hz : ∫⁻ y in B, ‖f y - m₀‖ₑ ∂μ = 0 := by rwa [lintegral_congr_ae heq]
      have hae : (fun y ↦ ‖f y - m₀‖ₑ) =ᵐ[μ.restrict B] 0 :=
        (lintegral_eq_zero_iff' (hf.restrict.sub aestronglyMeasurable_const).eNorm).1 hz
      have hfm : f =ᵐ[μ.restrict B] fun _ ↦ m₀ :=
        hae.mono fun _ hy ↦ sub_eq_zero.mp (eNorm_eq_zero.mp hy)
      have havg : ⨍ z in B, f z ∂μ = m₀ := by rw [average_congr hfm, setAverage_const h0 htop]
      simp [havg, lintegral_congr_ae hae]
    · have hbl_top : weightedBLOSeminorm w f μ = ∞ := top_le_iff.mp <|
        (by rw [hν0, ENNReal.div_zero hzero] : ∞ = (∫⁻ y in B, eLowerOsc f B μ y ∂μ) /
          (μ.withDensity w) B).trans_le (ball_le_weightedBLOSeminorm w f μ c r)
      rw [hbl_top]; exact le_top.trans (by simp)
  · rcases eq_or_lt_of_le (le_top : weightedBLOSeminorm w f μ ≤ ∞) with hblo | hblo
    · rw [hblo]; exact le_top.trans (by simp)
    have hint_lt : ∫⁻ y in B, eLowerOsc f B μ y ∂μ < ∞ := by
      by_contra hge; rw [not_lt, top_le_iff] at hge
      have hlt := (ball_le_weightedBLOSeminorm w f μ c r).trans_lt hblo
      rw [hge, ENNReal.top_div_of_ne_top hν_top] at hlt; exact lt_irrefl ∞ hlt
    obtain ⟨m₀, hf_int, heq⟩ := integrableOn_of_setLIntegral_eLowerOsc_lt_top hf h0 htop hint_lt
    have hosc_le : ∫⁻ y in B, ‖f y - ⨍ z in B, f z ∂μ‖ₑ ∂μ ≤
        2 * ∫⁻ y in B, eLowerOsc f B μ y ∂μ := by
      rw [← measure_mul_setLAverage _ htop, ← measure_mul_setLAverage _ htop,
        ← laverage_congr heq, mul_left_comm]
      exact mul_le_mul_right (TauCeti.setLAverage_enorm_sub_setAverage_le hf_int m₀) _
    calc (∫⁻ y in B, ‖f y - ⨍ z in B, f z ∂μ‖ₑ ∂μ) / (μ.withDensity w) B
      _ ≤ (2 * ∫⁻ y in B, eLowerOsc f B μ y ∂μ) / (μ.withDensity w) B :=
          ENNReal.div_le_div_right hosc_le _
      _ ≤ 2 * weightedBLOSeminorm w f μ := by
          rw [mul_div_assoc]; exact mul_le_mul_right (ball_le_weightedBLOSeminorm w f μ c r) 2

/-- A function `f : X → ℝ` belongs to **weighted $\mathrm{BLO}_p(w)$** (`MemWeightedBLOp`). -/
def MemWeightedBLOp (p : ℝ) (w : X → ℝ≥0∞) (f : X → ℝ) (μ : Measure X) : Prop :=
  LocallyIntegrable f μ ∧ weightedBLOpSeminorm p w f μ < ∞

/-- A function `f : X → ℝ` belongs to **weighted $\mathrm{BLO}(w)$** (`MemWeightedBLO`). -/
def MemWeightedBLO (w : X → ℝ≥0∞) (f : X → ℝ) (μ : Measure X) : Prop :=
  MemWeightedBLOp 1 w f μ

theorem memWeightedBLOp_def (p : ℝ) (w : X → ℝ≥0∞) (f : X → ℝ) (μ : Measure X) :
    MemWeightedBLOp p w f μ = (LocallyIntegrable f μ ∧ weightedBLOpSeminorm p w f μ < ∞) := by
  rfl

theorem memWeightedBLO_def (w : X → ℝ≥0∞) (f : X → ℝ) (μ : Measure X) :
    MemWeightedBLO w f μ = MemWeightedBLOp 1 w f μ := by rfl

@[simp, grind =] theorem memWeightedBLOp_iff :
    MemWeightedBLOp p w f μ ↔ LocallyIntegrable f μ ∧ weightedBLOpSeminorm p w f μ < ∞ := Iff.rfl

theorem memWeightedBLO_iff :
    MemWeightedBLO w f μ ↔ LocallyIntegrable f μ ∧ weightedBLOSeminorm w f μ < ∞ := Iff.rfl

theorem MemWeightedBLOp.locallyIntegrable (hf : MemWeightedBLOp p w f μ) :
    LocallyIntegrable f μ := hf.1

theorem MemWeightedBLOp.seminorm_lt_top (hf : MemWeightedBLOp p w f μ) :
    weightedBLOpSeminorm p w f μ < ∞ := hf.2

theorem MemWeightedBLO.locallyIntegrable (hf : MemWeightedBLO w f μ) :
    LocallyIntegrable f μ := hf.1

theorem MemWeightedBLO.seminorm_lt_top (hf : MemWeightedBLO w f μ) :
    weightedBLOSeminorm w f μ < ∞ := hf.2

theorem MemWeightedBLOp.congr_ae (hf : MemWeightedBLOp p w f μ) (h : f =ᵐ[μ] g) :
    MemWeightedBLOp p w g μ := ⟨hf.1.congr h, weightedBLOpSeminorm_congr_ae h ▸ hf.2⟩

theorem MemWeightedBLO.congr_ae (hf : MemWeightedBLO w f μ) (h : f =ᵐ[μ] g) :
    MemWeightedBLO w g μ := MemWeightedBLOp.congr_ae hf h

theorem memWeightedBLOp_zero {p : ℝ} (hp : 0 < p) (w : X → ℝ≥0∞) :
    MemWeightedBLOp p w (0 : X → ℝ) μ := ⟨locallyIntegrable_zero, by simp [hp]⟩

theorem memWeightedBLO_zero (w : X → ℝ≥0∞) : MemWeightedBLO w (0 : X → ℝ) μ :=
  memWeightedBLOp_zero one_pos w

theorem memWeightedBLOp_const [IsLocallyFiniteMeasure μ] {p : ℝ} (hp : 0 < p)
    (w : X → ℝ≥0∞) (b : ℝ) : MemWeightedBLOp p w (fun _ : X ↦ b) μ :=
  ⟨locallyIntegrable_const b, by simp [hp]⟩

theorem memWeightedBLO_const [IsLocallyFiniteMeasure μ] (w : X → ℝ≥0∞) (b : ℝ) :
    MemWeightedBLO w (fun _ : X ↦ b) μ := memWeightedBLOp_const one_pos w b

theorem MemWeightedBLOp.const_smul_of_nonneg {p : ℝ} (hp : 0 < p)
    (hf : MemWeightedBLOp p w f μ) {k : ℝ} (hk : 0 ≤ k) :
    MemWeightedBLOp p w (fun y ↦ k * f y) μ :=
  ⟨hf.1.smul k, by
    rw [weightedBLOpSeminorm_const_smul_of_nonneg hp w hk]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2⟩

theorem MemWeightedBLO.const_smul_of_nonneg (hf : MemWeightedBLO w f μ) {k : ℝ} (hk : 0 ≤ k) :
    MemWeightedBLO w (fun y ↦ k * f y) μ := MemWeightedBLOp.const_smul_of_nonneg one_pos hf hk

theorem memWeightedBLO_const_one_iff :
    MemWeightedBLO (fun _ ↦ (1 : ℝ≥0∞)) f μ ↔ MemMetricBLO f μ := by
  simp only [memWeightedBLO_iff, memMetricBLO_iff, weightedBLOSeminorm_const_one]

theorem MemWeightedBLO.memWeightedBMO [ProperSpace X] [IsFiniteMeasureOnCompacts μ]
    (hf : MemWeightedBLO w f μ) : MemWeightedBMO w f μ :=
  ⟨hf.1, (weightedBMOSeminorm_le_two_mul_weightedBLOSeminorm
    hf.1.aestronglyMeasurable w).trans_lt (ENNReal.mul_lt_top (by simp) hf.2)⟩

theorem setLIntegral_eLowerOsc_div_le_weightedBLOp [OpensMeasurableSpace X] {p : ℝ} (hp : 1 ≤ p)
    {w : X → ℝ≥0∞} (hw : AEMeasurable w μ) {f : X → ℝ} (hf : AEMeasurable f μ)
    {c : X} {r : ℝ} (hν_pos : 0 < (μ.withDensity w) (ball c r))
    (hν_top : (μ.withDensity w) (ball c r) < ∞) :
    (∫⁻ x in ball c r, eLowerOsc f (ball c r) μ x ∂μ) / (μ.withDensity w) (ball c r) ≤
      weightedBLOpSeminorm p w f μ :=
  (setLIntegral_div_le_rpow_setLIntegral_rpow_mul_weight_div hw measurableSet_ball hν_pos hν_top
    (aemeasurable_eLowerOsc hf.restrict) hp).trans (ball_le_weightedBLOpSeminorm p w f μ c r)

theorem IsMuckenhouptOne.weightedBLOSeminorm_le_weightedBLOpSeminorm [OpensMeasurableSpace X]
    {p : ℝ} (hp : 1 ≤ p) {w : X → ℝ≥0∞} (hw : IsMuckenhouptOne μ w) {f : X → ℝ}
    (hf : AEMeasurable f μ) : weightedBLOSeminorm w f μ ≤ weightedBLOpSeminorm p w f μ :=
  weightedOscSeminorm_one_le_of_a1 (fun _ _ ↦ aemeasurable_eLowerOsc hf.restrict) hp hw

theorem weightedBLOSeminorm_le_weightedBLOpSeminorm_of_withDensity [OpensMeasurableSpace X]
    {p : ℝ} (hp : 1 ≤ p) {w : X → ℝ≥0∞} (hw : AEMeasurable w μ) {f : X → ℝ}
    (hf : AEMeasurable f μ) (hν : ∀ (c : X) {r : ℝ}, 0 < r →
      0 < (μ.withDensity w) (ball c r) ∧ (μ.withDensity w) (ball c r) < ∞) :
    weightedBLOSeminorm w f μ ≤ weightedBLOpSeminorm p w f μ :=
  weightedOscSeminorm_one_le_of_withDensity (fun _ _ ↦ aemeasurable_eLowerOsc hf.restrict) hp hw
    (fun c {_r} hr h ↦ h.elim (fun h0 ↦ absurd h0 (hν c hr).1.ne')
      (fun ht ↦ absurd ht (hν c hr).2.ne))

theorem IsMuckenhouptOne.memWeightedBLO_of_memWeightedBLOp [OpensMeasurableSpace X]
    [SecondCountableTopology X] {p : ℝ} (hp : 1 ≤ p) {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptOne μ w) {f : X → ℝ} (hf : MemWeightedBLOp p w f μ) :
    MemWeightedBLO w f μ :=
  ⟨hf.1, (hw.weightedBLOSeminorm_le_weightedBLOpSeminorm hp
    hf.1.aestronglyMeasurable.aemeasurable).trans_lt hf.2⟩

end WeightedBLO

end MeasureTheory

end
