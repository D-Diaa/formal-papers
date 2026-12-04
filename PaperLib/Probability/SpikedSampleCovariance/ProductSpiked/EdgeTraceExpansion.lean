/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.EdgeKurtosis

/-!
# Finite-Sample `O(1)` Bai–Silverstein Edge Trace Expansion

This file proves the finite-sample `O(1)` expansion of `𝔼[tr((ofRealMat A)^powC * (R - D))]`
against the deterministic functional `edgeE n hA κBar (-detBeta P A W z / z) z powC`, with an
explicit `O(n⁻¹/³)` error bound `edgeTraceErr` (under entry truncation `K ≤ 4 n^{1/3}`).

## Main definitions

* `ProbabilityTheory.edgeTraceRemBound`: explicit `O(n⁻¹/³)` bound on the seven per-column
  concentration and leave-one-out remainder terms.
* `ProbabilityTheory.edgeTraceErr`: explicit error bound combining two-resolvent trace replacement,
  excess-kurtosis replacement, and `edgeTraceRemBound`.

## Main results

* `ProbabilityTheory.norm_integral_trace_sub_edgeE_le`:
  `‖𝔼[tr((ofRealMat A) ^ powC * (R - D))] - edgeE ...‖` bounded by `edgeTraceErr`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology BigOperators
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

namespace ProbabilityTheory

/-! ### Explicit error bound `edgeTraceErr` and monotonicity helpers -/

section EdgeTraceErrDef

/-- Explicit `O(n⁻¹/³)` remainder bound (for `K = O(n^{1/3})`) controlling the seven
leave-one-out / concentration remainder terms in each column of the edge trace expansion. -/
def edgeTraceRemBound (p n : ℕ) (K M₄ aNorm : ℝ) (powC : ℕ) (z : ℂ) : ℝ :=
  let Bb := ‖z‖ / z.im
  let cRat := (p : ℝ) / (n : ℝ)
  let bNorm := aNorm ^ (powC + 1) / z.im
  let qDetBd := cRat * aNorm ^ (powC + 1) / z.im ^ 2
  let varA := 4 * M₄ * cRat * aNorm ^ 4 * Bb ^ 2 *
    (1 + cRat ^ 2 * aNorm ^ 2 * Bb ^ 2 / z.im ^ 2) / z.im ^ 4
  let varB := 4 * M₄ * cRat * aNorm ^ 2 * bNorm ^ 2 * Bb ^ 2 *
    (1 + cRat ^ 2 * aNorm ^ 2 * Bb ^ 2 / z.im ^ 2) / z.im ^ 4
  let biasB := Bb * aNorm * bNorm / ((n : ℝ) * z.im ^ 2) +
    √(betaErrSq p n M₄ aNorm z) *
      √(4 * M₄ * cRat * aNorm ^ 2 * bNorm ^ 2 / ((n : ℝ) * z.im ^ 4) +
        2 * (cRat * aNorm * bNorm / z.im ^ 2) ^ 2)
  Bb * √(betaErrSq p n M₄ aNorm z) *
      √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) *
        (aNorm * (bNorm / z.im ^ 2)) ^ 2) / (n : ℝ) +
  Bb ^ 2 * √(varA / (n : ℝ) ^ 2) * √(2 * ((bNorm / z.im) ^ 2 + varB)) +
  Bb ^ 2 * (aNorm / z.im) *
      √(2 * (2 * ((bNorm / z.im) ^ 2 + varB) / (n : ℝ) ^ 2 + biasB ^ 2)) +
  Bb ^ 2 * qDetBd * √(betaErrSq p n M₄ aNorm z) *
      √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) *
        (aNorm * (aNorm / z.im ^ 2)) ^ 2) / (n : ℝ) +
  Bb ^ 3 * (n : ℝ) * √(deltaFourthErr p n K M₄ aNorm z) *
      √(quadTraceErrSq p n M₄ aNorm (aNorm ^ powC / z.im) z) +
  Bb ^ 4 * (n : ℝ) * qDetBd * √(deltaFourthErr p n K M₄ aNorm z) *
      √(deltaSqErr p n M₄ aNorm z) +
  Bb ^ 3 * qDetBd * (2 * ((aNorm / z.im) ^ 2 + varA) / (n : ℝ))

/-- Definitional formula for `edgeTraceRemBound`. -/
theorem edgeTraceRemBound_def (p n : ℕ) (K M₄ aNorm : ℝ) (powC : ℕ) (z : ℂ) :
    edgeTraceRemBound p n K M₄ aNorm powC z =
      let Bb := ‖z‖ / z.im
      let cRat := (p : ℝ) / (n : ℝ)
      let bNorm := aNorm ^ (powC + 1) / z.im
      let qDetBd := cRat * aNorm ^ (powC + 1) / z.im ^ 2
      let varA := 4 * M₄ * cRat * aNorm ^ 4 * Bb ^ 2 *
        (1 + cRat ^ 2 * aNorm ^ 2 * Bb ^ 2 / z.im ^ 2) / z.im ^ 4
      let varB := 4 * M₄ * cRat * aNorm ^ 2 * bNorm ^ 2 * Bb ^ 2 *
        (1 + cRat ^ 2 * aNorm ^ 2 * Bb ^ 2 / z.im ^ 2) / z.im ^ 4
      let biasB := Bb * aNorm * bNorm / ((n : ℝ) * z.im ^ 2) +
        √(betaErrSq p n M₄ aNorm z) *
          √(4 * M₄ * cRat * aNorm ^ 2 * bNorm ^ 2 / ((n : ℝ) * z.im ^ 4) +
            2 * (cRat * aNorm * bNorm / z.im ^ 2) ^ 2)
      Bb * √(betaErrSq p n M₄ aNorm z) *
          √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) *
            (aNorm * (bNorm / z.im ^ 2)) ^ 2) / (n : ℝ) +
      Bb ^ 2 * √(varA / (n : ℝ) ^ 2) * √(2 * ((bNorm / z.im) ^ 2 + varB)) +
      Bb ^ 2 * (aNorm / z.im) *
          √(2 * (2 * ((bNorm / z.im) ^ 2 + varB) / (n : ℝ) ^ 2 + biasB ^ 2)) +
      Bb ^ 2 * qDetBd * √(betaErrSq p n M₄ aNorm z) *
          √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) *
            (aNorm * (aNorm / z.im ^ 2)) ^ 2) / (n : ℝ) +
      Bb ^ 3 * (n : ℝ) * √(deltaFourthErr p n K M₄ aNorm z) *
          √(quadTraceErrSq p n M₄ aNorm (aNorm ^ powC / z.im) z) +
      Bb ^ 4 * (n : ℝ) * qDetBd * √(deltaFourthErr p n K M₄ aNorm z) *
          √(deltaSqErr p n M₄ aNorm z) +
      Bb ^ 3 * qDetBd * (2 * ((aNorm / z.im) ^ 2 + varA) / (n : ℝ)) := rfl

/-- `edgeTraceRemBound` vanishes when `aNorm = 0`. -/
@[simp] theorem edgeTraceRemBound_zero_aNorm (p n : ℕ) (K M₄ : ℝ) (powC : ℕ) (z : ℂ) :
    edgeTraceRemBound p n K M₄ 0 powC z = 0 := by
  simp [edgeTraceRemBound]

/-- Explicit `O(n⁻¹/³)` error bound (for `K = O(n^{1/3})`) for the finite-sample edge trace
expansion `𝔼[tr(A^{powC} (R - D))] = edgeE + O(n⁻¹/³)`. -/
def edgeTraceErr (p n : ℕ) (K M₄ aNorm cJ : ℝ) (powC : ℕ) (z : ℂ) : ℝ :=
  let Bb := ‖z‖ / z.im
  let bNorm := aNorm ^ (powC + 1) / z.im
  let qDetBd := ((p : ℝ) / (n : ℝ)) * aNorm ^ (powC + 1) / z.im ^ 2
  Bb ^ 2 * (2 * aNorm * bNorm / ((n : ℝ) * z.im ^ 2) +
      cJ⁻¹ * twoResErr p n M₄ aNorm bNorm z) +
  Bb ^ 2 * kurtosisErr p n M₄ aNorm (aNorm ^ powC / z.im) z +
  Bb ^ 3 * qDetBd * (2 * aNorm * aNorm / ((n : ℝ) * z.im ^ 2) +
      cJ⁻¹ * twoResErr p n M₄ aNorm aNorm z) +
  Bb ^ 3 * qDetBd * kurtosisErr p n M₄ aNorm 1 z +
  edgeTraceRemBound p n K M₄ aNorm powC z

/-- Definitional formula for `edgeTraceErr`. -/
theorem edgeTraceErr_def (p n : ℕ) (K M₄ aNorm cJ : ℝ) (powC : ℕ) (z : ℂ) :
    edgeTraceErr p n K M₄ aNorm cJ powC z =
      let Bb := ‖z‖ / z.im
      let bNorm := aNorm ^ (powC + 1) / z.im
      let qDetBd := ((p : ℝ) / (n : ℝ)) * aNorm ^ (powC + 1) / z.im ^ 2
      Bb ^ 2 * (2 * aNorm * bNorm / ((n : ℝ) * z.im ^ 2) +
          cJ⁻¹ * twoResErr p n M₄ aNorm bNorm z) +
      Bb ^ 2 * kurtosisErr p n M₄ aNorm (aNorm ^ powC / z.im) z +
      Bb ^ 3 * qDetBd * (2 * aNorm * aNorm / ((n : ℝ) * z.im ^ 2) +
          cJ⁻¹ * twoResErr p n M₄ aNorm aNorm z) +
      Bb ^ 3 * qDetBd * kurtosisErr p n M₄ aNorm 1 z +
      edgeTraceRemBound p n K M₄ aNorm powC z := rfl

/-- `edgeTraceErr` vanishes when `aNorm = 0`. -/
@[simp] theorem edgeTraceErr_zero_aNorm (p n : ℕ) (K M₄ cJ : ℝ) (powC : ℕ) (z : ℂ) :
    edgeTraceErr p n K M₄ 0 cJ powC z = 0 := by
  simp [edgeTraceErr]

/-- Nonnegativity of `edgeTraceErr`. -/
theorem edgeTraceErr_nonneg {p n : ℕ} {K M₄ aNorm cJ : ℝ}
    (hM4 : 0 ≤ M₄) (ha : 0 ≤ aNorm) (hcJ : 0 ≤ cJ) {powC : ℕ} {z : ℂ} (hz : 0 < z.im) :
    0 ≤ edgeTraceErr p n K M₄ aNorm cJ powC z := by
  have h1 : 0 ≤ twoResErr p n M₄ aNorm (aNorm ^ (powC + 1) / z.im) z := by
    rw [twoResErr_def]; positivity
  have h2 : 0 ≤ twoResErr p n M₄ aNorm aNorm z := by
    rw [twoResErr_def]; positivity
  have h3 : 0 ≤ kurtosisErr p n M₄ aNorm (aNorm ^ powC / z.im) z :=
    kurtosisErr_nonneg hM4 ha (by positivity) hz
  have h4 : 0 ≤ kurtosisErr p n M₄ aNorm 1 z :=
    kurtosisErr_nonneg hM4 ha zero_le_one hz
  have hrem : 0 ≤ edgeTraceRemBound p n K M₄ aNorm powC z := by
    rw [edgeTraceRemBound_def]; dsimp only; positivity
  rw [edgeTraceErr_def]
  dsimp only
  positivity

private lemma quadTraceErrSq_mono_cNorm {p n : ℕ} {M₄ aNorm c₁ c₂ : ℝ}
    (hM4 : 0 ≤ M₄) (ha : 0 ≤ aNorm) (hc1 : 0 ≤ c₁) (hle : c₁ ≤ c₂)
    {z : ℂ} (hz : 0 < z.im) :
    quadTraceErrSq p n M₄ aNorm c₁ z ≤ quadTraceErrSq p n M₄ aNorm c₂ z := by
  rw [quadTraceErrSq_def, quadTraceErrSq_def]
  gcongr

private lemma twoResErr_mono_m2Norm {p n : ℕ} {M₄ aNorm m₁ m₂ : ℝ}
    (hM4 : 0 ≤ M₄) (ha : 0 ≤ aNorm) (hm1 : 0 ≤ m₁) (hle : m₁ ≤ m₂)
    {z : ℂ} (hz : 0 < z.im) :
    twoResErr p n M₄ aNorm m₁ z ≤ twoResErr p n M₄ aNorm m₂ z := by
  have _ := quadTraceErrSq_mono_cNorm (p := p) (n := n) (M₄ := M₄) (aNorm := aNorm)
    (c₁ := aNorm / z.im) (c₂ := aNorm / z.im) hM4 ha (by positivity) le_rfl hz
  rw [twoResErr_def, twoResErr_def]
  gcongr

end EdgeTraceErrDef

/-! ### Bounded `AEMeasurable` calculus and deterministic trace helpers -/

section DetHelpers

private def IsBddMeas {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℂ) : Prop :=
  AEMeasurable f P ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖f ω‖ ≤ C

private lemma IsBddMeas.of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℂ}
    {C : ℝ} (hm : AEMeasurable f P) (hC : ∀ ω, ‖f ω‖ ≤ C) : IsBddMeas P f :=
  ⟨hm, max C 0, le_max_right _ _, fun ω ↦ (hC ω).trans (le_max_left _ _)⟩

private lemma IsBddMeas.const {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (c : ℂ) :
    IsBddMeas P (fun _ ↦ c) :=
  ⟨aemeasurable_const, ‖c‖, norm_nonneg c, fun _ ↦ le_rfl⟩

private lemma IsBddMeas.sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℂ}
    (hf : IsBddMeas P f) (hg : IsBddMeas P g) : IsBddMeas P (fun ω ↦ f ω - g ω) := by
  rcases hf with ⟨hfm, Cf, hCf, hfb⟩
  rcases hg with ⟨hgm, Cg, hCg, hgb⟩
  exact ⟨hfm.sub hgm, Cf + Cg, add_nonneg hCf hCg,
    fun ω ↦ (norm_sub_le _ _).trans (add_le_add (hfb ω) (hgb ω))⟩

private lemma IsBddMeas.mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℂ}
    (hf : IsBddMeas P f) (hg : IsBddMeas P g) : IsBddMeas P (fun ω ↦ f ω * g ω) := by
  rcases hf with ⟨hfm, Cf, hCf, hfb⟩
  rcases hg with ⟨hgm, Cg, hCg, hgb⟩
  exact ⟨hfm.mul hgm, Cf * Cg, mul_nonneg hCf hCg, fun ω ↦ by
    rw [norm_mul]; exact mul_le_mul (hfb ω) (hgb ω) (norm_nonneg _) hCf⟩

private lemma IsBddMeas.const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} (c : ℂ) (hf : IsBddMeas P f) : IsBddMeas P (fun ω ↦ c * f ω) :=
  (IsBddMeas.const P c).mul hf

private lemma IsBddMeas.neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℂ}
    (hf : IsBddMeas P f) : IsBddMeas P (fun ω ↦ -f ω) := by
  rcases hf with ⟨hfm, Cf, hCf, hfb⟩
  exact ⟨hfm.neg, Cf, hCf, fun ω ↦ by rw [norm_neg]; exact hfb ω⟩

private lemma IsBddMeas.pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℂ}
    (hf : IsBddMeas P f) (k : ℕ) : IsBddMeas P (fun ω ↦ (f ω) ^ k) := by
  rcases hf with ⟨hfm, Cf, hCf, hfb⟩
  exact ⟨hfm.pow_const k, Cf ^ k, pow_nonneg hCf k, fun ω ↦ by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hfb ω) k⟩

private lemma IsBddMeas.integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℂ} (hf : IsBddMeas P f) : Integrable f P := by
  rcases hf with ⟨hfm, C, _, hfb⟩
  exact Integrable.of_bound hfm.aestronglyMeasurable C (.of_forall hfb)

private lemma IsBddMeas.integrable_norm_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℂ} (hf : IsBddMeas P f) (k : ℕ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ k) P := by
  rcases hf with ⟨hfm, C, hC, hfb⟩
  exact Integrable.of_bound (hfm.norm.pow_const k).aestronglyMeasurable (C ^ k)
    (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hfb ω) k)

private lemma norm_trace_mul_res_le {p n : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (M : Matrix (Fin p) (Fin n) ℝ) (B : Matrix (Fin p) (Fin p) ℂ) {z : ℂ} (hz : 0 < z.im) :
    ‖(B * anisotropicResolvent A M z).trace‖ ≤ (p : ℝ) * (‖B‖ / z.im) := by
  have hop : ‖B * anisotropicResolvent A M z‖ ≤ ‖B‖ / z.im := by
    calc _ ≤ ‖B‖ * z.im⁻¹ := (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_left (l2_opNorm_anisotropicResolvent_le A M hz) (norm_nonneg _))
      _ = ‖B‖ / z.im := by ring
  exact (norm_sum_le _ _).trans <|
    (Finset.sum_le_sum fun i _ ↦ (norm_entry_le_l2_opNorm _ i i).trans hop).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])

private lemma measurable_trace_mul_res {p n : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin p) ℂ) (z : ℂ) :
    Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦ (B * anisotropicResolvent A M z).trace) :=
  Finset.measurable_fun_sum Finset.univ fun i _ ↦
    (Matrix.measurable_apply (i := i) (j := i)).comp
      (measurable_matMul.comp (measurable_const.prodMk (measurable_anisotropicResolvent A z)))

private lemma integral_add_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b c d : Ω → ℂ} (ha : Integrable a P) (hb : Integrable b P)
    (hc : Integrable c P) (hd : Integrable d P) :
    Integrable (fun ω ↦ (a ω + b ω) + (c ω + d ω)) P ∧
      ∫ ω, ((a ω + b ω) + (c ω + d ω)) ∂P =
        ((∫ ω, a ω ∂P) + ∫ ω, b ω ∂P) + ((∫ ω, c ω ∂P) + ∫ ω, d ω ∂P) := by
  have hab : Integrable (fun ω ↦ a ω + b ω) P := ha.add hb
  have hcd : Integrable (fun ω ↦ c ω + d ω) P := hc.add hd
  exact ⟨hab.add hcd, by rw [integral_add hab hcd, integral_add ha hb, integral_add hc hd]⟩

private lemma integral_split16 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 : Ω → ℂ}
    (hpt : ∀ ω, F ω =
      ((f1 ω + f2 ω) + (f3 ω + f4 ω)) + ((f5 ω + f6 ω) + (f7 ω + f8 ω)) +
      (((f9 ω + f10 ω) + (f11 ω + f12 ω)) + ((f13 ω + f14 ω) + (f15 ω + f16 ω))))
    (h1 : Integrable f1 P) (h2 : Integrable f2 P) (h3 : Integrable f3 P) (h4 : Integrable f4 P)
    (h5 : Integrable f5 P) (h6 : Integrable f6 P) (h7 : Integrable f7 P) (h8 : Integrable f8 P)
    (h9 : Integrable f9 P) (h10 : Integrable f10 P) (h11 : Integrable f11 P)
    (h12 : Integrable f12 P) (h13 : Integrable f13 P) (h14 : Integrable f14 P)
    (h15 : Integrable f15 P) (h16 : Integrable f16 P) :
    ∫ ω, F ω ∂P =
      (((∫ ω, f1 ω ∂P) + ∫ ω, f2 ω ∂P) + ((∫ ω, f3 ω ∂P) + ∫ ω, f4 ω ∂P)) +
      (((∫ ω, f5 ω ∂P) + ∫ ω, f6 ω ∂P) + ((∫ ω, f7 ω ∂P) + ∫ ω, f8 ω ∂P)) +
      ((((∫ ω, f9 ω ∂P) + ∫ ω, f10 ω ∂P) +
          ((∫ ω, f11 ω ∂P) + ∫ ω, f12 ω ∂P)) +
        (((∫ ω, f13 ω ∂P) + ∫ ω, f14 ω ∂P) +
          ((∫ ω, f15 ω ∂P) + ∫ ω, f16 ω ∂P))) := by
  obtain ⟨g1, e1⟩ := integral_add_four h1 h2 h3 h4
  obtain ⟨g2, e2⟩ := integral_add_four h5 h6 h7 h8
  obtain ⟨g3, e3⟩ := integral_add_four h9 h10 h11 h12
  obtain ⟨g4, e4⟩ := integral_add_four h13 h14 h15 h16
  have h12 : Integrable (fun ω ↦
      ((f1 ω + f2 ω) + (f3 ω + f4 ω)) + ((f5 ω + f6 ω) + (f7 ω + f8 ω))) P := g1.add g2
  have h34 : Integrable (fun ω ↦ ((f9 ω + f10 ω) + (f11 ω + f12 ω)) +
      ((f13 ω + f14 ω) + (f15 ω + f16 ω))) P := g3.add g4
  rw [integral_congr_ae (.of_forall hpt), integral_add h12 h34,
    integral_add g1 g2, integral_add g3 g4, e1, e2, e3, e4]

private lemma measurable_and_bound_res_mul_res {p n : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin p) ℂ) {bBd : ℝ} (hB : ‖B‖ ≤ bBd) {z : ℂ} (hz : 0 < z.im) :
    Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦
        anisotropicResolvent A M z * B * anisotropicResolvent A M z) ∧
      ∀ M : Matrix (Fin p) (Fin n) ℝ,
        ‖anisotropicResolvent A M z * B * anisotropicResolvent A M z‖ ≤ bBd / z.im ^ 2 := by
  have hbBd : 0 ≤ bBd := (norm_nonneg B).trans hB
  refine ⟨?_, fun M ↦ ?_⟩
  · exact measurable_matMul.comp
      ((measurable_matMul.comp
        ((measurable_anisotropicResolvent A z).prodMk measurable_const)).prodMk
        (measurable_anisotropicResolvent A z))
  · have hR := l2_opNorm_anisotropicResolvent_le A M hz
    have h1 : ‖anisotropicResolvent A M z * B * anisotropicResolvent A M z‖ ≤
        ‖anisotropicResolvent A M z‖ * ‖B‖ * ‖anisotropicResolvent A M z‖ :=
      (Matrix.l2_opNorm_mul _ _).trans <|
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    calc _ ≤ z.im⁻¹ * bBd * z.im⁻¹ := h1.trans (by gcongr)
      _ = bBd / z.im ^ 2 := by ring

private lemma measurable_and_bound_leaveOneOut_gSub {p n : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (g : ℂ) {z : ℂ} (hz : 0 < z.im) :
    Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦
        ((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A M z).trace - g) ∧
      ∀ M : Matrix (Fin p) (Fin n) ℝ,
        ‖((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A M z).trace - g‖ ≤
          ((p : ℝ) / (n : ℝ)) * (‖ofRealMat A‖ / z.im) + ‖g‖ := by
  refine ⟨?_, fun M ↦ ?_⟩
  · exact (measurable_const.mul ((Finset.measurable_fun_sum Finset.univ fun i _ ↦
      Matrix.measurable_apply (i := i) (j := i)).comp
      (measurable_matMul.comp (measurable_const.prodMk
        (measurable_anisotropicResolvent A z))))).sub measurable_const
  · refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (n : ℝ)⁻¹ * ‖(ofRealMat A * anisotropicResolvent A M z).trace‖
        ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (‖ofRealMat A‖ / z.im)) := by
          gcongr; exact norm_trace_mul_res_le A M (ofRealMat A) hz
      _ = ((p : ℝ) / (n : ℝ)) * (‖ofRealMat A‖ / z.im) := by ring

private lemma det_traces_eq_edge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW_m : AEMeasurable W P) (powC : ℕ)
    {z : ℂ} (hz : 0 < z.im) :
    let b := detBeta P A W z
    let m := -b / z
    let D := detResolvent P A W z
    let C := (ofRealMat A) ^ powC
    ((n : ℂ)⁻¹) * (ofRealMat A * D * C * D).trace = edgeT1 n hA m z powC ∧
    ((n : ℂ)⁻¹) * (ofRealMat A * D * ofRealMat A * D).trace = edgeT1 n hA m z 1 ∧
    b ^ 2 * (((n : ℂ)⁻¹) * (ofRealMat A * D * ofRealMat A * D).trace) = edgeJ n hA m z ∧
    (1 - edgeJ n hA m z)⁻¹ *
      (((n : ℂ)⁻¹) * (ofRealMat A * D * (ofRealMat A * D * C) * D).trace) =
      edgeT2 n hA m z powC := by
  intro b m D C
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hb_im : b.im ≤ 0 := (detBeta_spec hA hW_m hz).2.2.1
  have hzm : -z * m = b := by dsimp only [m]; field_simp [hz_ne]
  have hne : ∀ i : Fin p, b * (hA.isHermitian.eigenvalues i : ℂ) - z ≠ 0 := fun i h ↦ by
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      Complex.zero_im] at him
    have hle : b.im * hA.isHermitian.eigenvalues i ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hb_im (hA.eigenvalues_nonneg i)
    linarith
  have hAD : ofRealMat A * D = D * ofRealMat A := by
    simpa [pow_one] using ofRealMat_pow_mul_detResolvent_comm (P := P) (A := A) W z 1
  have hCD : C * D = D * C := ofRealMat_pow_mul_detResolvent_comm (P := P) (A := A) W z powC
  have htr1 : (ofRealMat A * D * C * D).trace =
      ∑ i : Fin p, (hA.isHermitian.eigenvalues i : ℂ) ^ (powC + 1) *
        (b * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ 2 := by
    have hmat : ofRealMat A * D * C * D = (ofRealMat A) ^ (powC + 1) * D ^ 2 := by
      calc ofRealMat A * D * C * D
          = ofRealMat A * (D * C) * D := by simp only [Matrix.mul_assoc]
        _ = ofRealMat A * (C * D) * D := by rw [← hCD]
        _ = (ofRealMat A * C) * (D * D) := by simp only [Matrix.mul_assoc]
        _ = (ofRealMat A) ^ (powC + 1) * D ^ 2 := by rw [pow_succ', sq]
    rw [hmat]; dsimp only [D]; rw [detResolvent_def]
    exact trace_ofRealMat_pow_mul_inv_pow hA hne (powC + 1) 2
  have htrA2 : (ofRealMat A * D * ofRealMat A * D).trace =
      ∑ i : Fin p, (hA.isHermitian.eigenvalues i : ℂ) ^ 2 *
        (b * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ 2 := by
    have hmat : ofRealMat A * D * ofRealMat A * D = (ofRealMat A) ^ 2 * D ^ 2 := by
      calc ofRealMat A * D * ofRealMat A * D
          = ofRealMat A * (D * ofRealMat A) * D := by simp only [Matrix.mul_assoc]
        _ = ofRealMat A * (ofRealMat A * D) * D := by rw [← hAD]
        _ = (ofRealMat A * ofRealMat A) * (D * D) := by simp only [Matrix.mul_assoc]
        _ = (ofRealMat A) ^ 2 * D ^ 2 := by rw [sq, sq]
    rw [hmat]; dsimp only [D]; rw [detResolvent_def]
    exact trace_ofRealMat_pow_mul_inv_pow hA hne 2 2
  have htr3 : (ofRealMat A * D * (ofRealMat A * D * C) * D).trace =
      ∑ i : Fin p, (hA.isHermitian.eigenvalues i : ℂ) ^ (powC + 2) *
        (b * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ 3 := by
    have hmat : ofRealMat A * D * (ofRealMat A * D * C) * D =
        (ofRealMat A) ^ (powC + 2) * D ^ 3 := by
      calc ofRealMat A * D * (ofRealMat A * D * C) * D
          = ofRealMat A * ((D * ofRealMat A) * ((D * C) * D)) := by simp only [Matrix.mul_assoc]
        _ = ofRealMat A * ((ofRealMat A * D) * ((C * D) * D)) := by rw [← hAD, ← hCD]
        _ = ofRealMat A * (ofRealMat A * ((D * C) * (D * D))) := by simp only [Matrix.mul_assoc]
        _ = ofRealMat A * (ofRealMat A * ((C * D) * (D * D))) := by rw [← hCD]
        _ = (ofRealMat A * (ofRealMat A * C)) * (D * (D * D)) := by simp only [Matrix.mul_assoc]
        _ = (ofRealMat A) ^ (powC + 2) * D ^ 3 := by
              rw [show powC + 2 = (powC + 1) + 1 from rfl, pow_succ', pow_succ', pow_succ', sq]
    rw [hmat]; dsimp only [D]; rw [detResolvent_def]
    exact trace_ofRealMat_pow_mul_inv_pow hA hne (powC + 2) 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [edgeT1_def, htr1]; simp_rw [hzm]
  · rw [edgeT1_def, htrA2]; simp_rw [hzm]
  · rw [edgeJ_def, htrA2]; simp_rw [hzm]
    congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_eq_mul_inv, mul_pow]
  · rw [edgeT2_def, htr3]; simp_rw [hzm]

private lemma colVec_quadForm_DCRj_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    (W : Ω → Matrix (Fin p) (Fin n) ℝ) (M : Matrix (Fin p) (Fin n) ℝ)
    (j : Fin n) (powC : ℕ) (z : ℂ) :
    let D := detResolvent P A W z
    let C := (ofRealMat A) ^ powC
    let Rj := anisotropicLeaveOneOutResolvent A M j z
    let v := anisotropicColVec A M j
    star v ⬝ᵥ ((D * C * Rj) *ᵥ v) = star v ⬝ᵥ ((Rj * (D * C)) *ᵥ v) := by
  intro D C Rj v
  have hv : star v = v := star_anisotropicColVec A M j
  have hA_sym : (ofRealMat A)ᵀ = ofRealMat A := by
    rw [← ofRealMat_transpose]
    exact congrArg ofRealMat (by simpa [Matrix.IsHermitian] using hA.isHermitian.eq)
  have hDC_sym : (D * C)ᵀ = D * C := by
    rw [Matrix.transpose_mul, show Cᵀ = C by dsimp only [C]; rw [Matrix.transpose_pow, hA_sym],
      transpose_detResolvent hA W z, ofRealMat_pow_mul_detResolvent_comm (P := P) (A := A) W z powC]
  have htr : (D * C * Rj)ᵀ = Rj * (D * C) := by
    dsimp only [Rj, anisotropicLeaveOneOutResolvent_def]
    rw [Matrix.transpose_mul, transpose_anisotropicResolvent, hDC_sym]
  calc star v ⬝ᵥ ((D * C * Rj) *ᵥ v)
      = v ⬝ᵥ ((D * C * Rj) *ᵥ v) := by rw [hv]
    _ = (v ᵥ* (D * C * Rj)) ⬝ᵥ v := by rw [Matrix.dotProduct_mulVec]
    _ = v ⬝ᵥ ((D * C * Rj)ᵀ *ᵥ v) := by rw [dotProduct_comm, Matrix.mulVec_transpose]
    _ = star v ⬝ᵥ ((Rj * (D * C)) *ᵥ v) := by rw [hv, htr]

private lemma norm_integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℂ} (hf : AEMeasurable f P) (hg : AEMeasurable g P)
    (hf_sq : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P)
    (hg_sq : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P) :
    ‖∫ ω, f ω * g ω ∂P‖ ≤
      √(∫ ω, ‖f ω‖ ^ 2 ∂P) * √(∫ ω, ‖g ω‖ ^ 2 ∂P) := by
  have h1 : MemLp (fun ω ↦ ‖f ω‖) 2 P :=
    (memLp_two_iff_integrable_sq hf.norm.aestronglyMeasurable).2 hf_sq
  have h2 : MemLp (fun ω ↦ ‖g ω‖) 2 P :=
    (memLp_two_iff_integrable_sq hg.norm.aestronglyMeasurable).2 hg_sq
  have hcs := integral_mul_le_sqrt_mul_sqrt h1 h2 (fun ω ↦ norm_nonneg (f ω))
    (fun ω ↦ norm_nonneg (g ω))
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [norm_mul] using hcs

private lemma aemeasurable_trace_mul_leaveOneOut {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ} {K M₄ : ℝ} (A : Matrix (Fin p) (Fin p) ℝ)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (B : Matrix (Fin p) (Fin p) ℂ) (j : Fin n) {z : ℂ} (hz : 0 < z.im) :
    AEMeasurable (fun ω ↦ (B * anisotropicLeaveOneOutResolvent A (W ω) j z).trace) P ∧
      ∀ ω, ‖(B * anisotropicLeaveOneOutResolvent A (W ω) j z).trace‖ ≤
        (p : ℝ) * (‖B‖ / z.im) := by
  refine ⟨?_, fun ω ↦ norm_trace_mul_res_le A (zeroColP (W ω) j) B hz⟩
  exact ((Finset.measurable_fun_sum Finset.univ fun i _ ↦
        Matrix.measurable_apply (i := i) (j := i)).comp
      (measurable_matMul.comp (measurable_const.prodMk
        (measurable_anisotropicResolvent A z)))).comp_aemeasurable
      ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)

private lemma aemeasurable_unscaled_quadForm_and_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p n : ℕ} (hn : 0 < n) {K M₄ C_F : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    {F : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin p) ℂ}
    (hFm : Measurable F) (hFb : ∀ M, ‖F M‖ ≤ C_F) (j : Fin n) :
    AEMeasurable (fun ω ↦ star (anisotropicColVec A (W ω) j) ⬝ᵥ
        (F (zeroColP (W ω) j) *ᵥ anisotropicColVec A (W ω) j)) P ∧
      ∀ ω, ‖star (anisotropicColVec A (W ω) j) ⬝ᵥ
          (F (zeroColP (W ω) j) *ᵥ anisotropicColVec A (W ω) j)‖ ≤
        (p : ℝ) * K ^ 2 * (‖A‖ * C_F) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmb := aemeasurable_colVec_quadForm_and_bound hA hW hFm hFb j
  refine ⟨?_, fun ω ↦ norm_colVec_quadForm_le hA (W ω) (F (zeroColP (W ω) j)) j
    (fun i ↦ hW.2 ω i j) (hFb (zeroColP (W ω) j))⟩
  have hrew : (fun ω ↦ star (anisotropicColVec A (W ω) j) ⬝ᵥ
        (F (zeroColP (W ω) j) *ᵥ anisotropicColVec A (W ω) j)) =
      fun ω ↦ (n : ℂ) * (((n : ℂ)⁻¹) * (star (anisotropicColVec A (W ω) j) ⬝ᵥ
        (F (zeroColP (W ω) j) *ᵥ anisotropicColVec A (W ω) j))) := funext fun ω ↦ by
    rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
  rw [hrew]
  exact aemeasurable_const.mul hmb.1

private lemma integrable_trace_mul_twoRes {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    {X : Ω → Matrix (Fin p) (Fin n) ℝ} (hX : AEMeasurable X P)
    (M₂ : Matrix (Fin p) (Fin p) ℂ) {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun ω ↦ (ofRealMat A * anisotropicResolvent A (X ω) z * M₂ *
        anisotropicResolvent A (X ω) z).trace) P := by
  have hm : AEMeasurable (fun ω ↦ (ofRealMat A * anisotropicResolvent A (X ω) z * M₂ *
      anisotropicResolvent A (X ω) z).trace) P :=
    ((Finset.measurable_fun_sum Finset.univ fun i _ ↦
      Matrix.measurable_apply (i := i) (j := i)).comp
      (measurable_matMul.comp ((measurable_matMul.comp ((measurable_matMul.comp
        (measurable_const.prodMk (measurable_anisotropicResolvent A z))).prodMk
        measurable_const)).prodMk (measurable_anisotropicResolvent A z)))).comp_aemeasurable hX
  refine Integrable.of_bound hm.aestronglyMeasurable
    ((p : ℝ) * (‖ofRealMat A‖ * z.im⁻¹ * ‖M₂‖ * z.im⁻¹))
    (.of_forall fun ω ↦ ?_)
  have hop : ‖ofRealMat A * anisotropicResolvent A (X ω) z * M₂ *
      anisotropicResolvent A (X ω) z‖ ≤
      ‖ofRealMat A‖ * z.im⁻¹ * ‖M₂‖ * z.im⁻¹ := by
    have hR := l2_opNorm_anisotropicResolvent_le A (X ω) hz
    have h1 : ‖ofRealMat A * anisotropicResolvent A (X ω) z * M₂ *
        anisotropicResolvent A (X ω) z‖ ≤
        ‖ofRealMat A‖ * ‖anisotropicResolvent A (X ω) z‖ * ‖M₂‖ *
          ‖anisotropicResolvent A (X ω) z‖ :=
      (Matrix.l2_opNorm_mul _ _).trans <|
        mul_le_mul_of_nonneg_right
          ((Matrix.l2_opNorm_mul _ _).trans <|
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
          (norm_nonneg _)
    exact h1.trans (by gcongr)
  exact (norm_sum_le _ _).trans <|
    (Finset.sum_le_sum fun i _ ↦ (norm_entry_le_l2_opNorm _ i i).trans hop).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])

private lemma isBddMeas_gFull {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) {W : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hW_m : AEMeasurable W P) {z : ℂ} (hz : 0 < z.im) :
    IsBddMeas P
      (fun ω ↦ ((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω) z).trace) := by
  refine IsBddMeas.of_le (C := (n : ℝ)⁻¹ * ((p : ℝ) * (‖ofRealMat A‖ / z.im)))
    (aemeasurable_const.mul (((Finset.measurable_fun_sum Finset.univ fun i _ ↦
      Matrix.measurable_apply (i := i) (j := i)).comp
      (measurable_matMul.comp (measurable_const.prodMk
        (measurable_anisotropicResolvent A z)))).comp_aemeasurable hW_m)) fun ω ↦ ?_
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_trace_mul_res_le A (W ω) (ofRealMat A) hz) (by positivity)

private lemma det_opNorm_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW_m : AEMeasurable W P) (powC : ℕ)
    {z : ℂ} (hz : 0 < z.im) :
    let D := detResolvent P A W z
    let C := (ofRealMat A) ^ powC
    ‖D * C‖ ≤ ‖A‖ ^ powC / z.im ∧
    ‖ofRealMat A * D * C‖ ≤ ‖A‖ ^ (powC + 1) / z.im ∧
    ‖((n : ℂ)⁻¹) * (ofRealMat A * D * C * D).trace‖ ≤
      ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ (powC + 1) / z.im ^ 2 := by
  intro D C
  have hD_norm : ‖D‖ ≤ z.im⁻¹ := l2_opNorm_detResolvent_le hA hW_m hz
  have hA_op : ‖ofRealMat A‖ ≤ ‖A‖ := l2_opNorm_ofRealMat_le A
  have hC_op : ‖C‖ ≤ ‖A‖ ^ powC := l2_opNorm_ofRealMat_pow_le A powC
  have hDC : ‖D * C‖ ≤ ‖A‖ ^ powC / z.im := by
    calc ‖D * C‖ ≤ ‖D‖ * ‖C‖ := Matrix.l2_opNorm_mul D C
      _ ≤ z.im⁻¹ * ‖A‖ ^ powC := mul_le_mul hD_norm hC_op (norm_nonneg _) (by positivity)
      _ = ‖A‖ ^ powC / z.im := by ring
  have hADC : ‖ofRealMat A * D * C‖ ≤ ‖A‖ ^ (powC + 1) / z.im := by
    calc ‖ofRealMat A * D * C‖
        ≤ ‖ofRealMat A‖ * ‖D * C‖ := by
          rw [Matrix.mul_assoc]; exact Matrix.l2_opNorm_mul _ _
      _ ≤ ‖A‖ * (‖A‖ ^ powC / z.im) :=
          mul_le_mul hA_op hDC (norm_nonneg _) (norm_nonneg A)
      _ = ‖A‖ ^ (powC + 1) / z.im := by rw [pow_succ']; ring
  refine ⟨hDC, hADC, ?_⟩
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hop : ‖ofRealMat A * D * C * D‖ ≤ (‖A‖ ^ (powC + 1) / z.im) / z.im := by
    calc ‖ofRealMat A * D * C * D‖
        ≤ ‖ofRealMat A * D * C‖ * ‖D‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖A‖ ^ (powC + 1) / z.im) * z.im⁻¹ :=
          mul_le_mul hADC hD_norm (norm_nonneg _) (by positivity)
      _ = (‖A‖ ^ (powC + 1) / z.im) / z.im := by ring
  have htr : ‖(ofRealMat A * D * C * D).trace‖ ≤
      (p : ℝ) * ((‖A‖ ^ (powC + 1) / z.im) / z.im) :=
    (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum fun i _ ↦ (norm_entry_le_l2_opNorm _ i i).trans hop).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
  calc (n : ℝ)⁻¹ * ‖(ofRealMat A * D * C * D).trace‖
      ≤ (n : ℝ)⁻¹ * ((p : ℝ) * ((‖A‖ ^ (powC + 1) / z.im) / z.im)) := by gcongr
    _ = ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ (powC + 1) / z.im ^ 2 := by ring

private lemma measurable_and_bound_DC_res {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW_m : AEMeasurable W P) (powC : ℕ)
    {z : ℂ} (hz : 0 < z.im) :
    let F : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin p) ℂ := fun M ↦
      detResolvent P A W z * (ofRealMat A) ^ powC * anisotropicResolvent A M z
    Measurable F ∧ ∀ M, ‖F M‖ ≤ ‖A‖ ^ powC / z.im ^ 2 := by
  intro F
  have hDC := (det_opNorm_bounds hA hW_m powC hz).1
  refine ⟨measurable_matMul.comp (measurable_const.prodMk (measurable_anisotropicResolvent A z)),
    fun M ↦ ?_⟩
  calc ‖F M‖ ≤ ‖detResolvent P A W z * (ofRealMat A) ^ powC‖ *
        ‖anisotropicResolvent A M z‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖A‖ ^ powC / z.im) * z.im⁻¹ := mul_le_mul hDC
        (l2_opNorm_anisotropicResolvent_le A M hz) (norm_nonneg _) (by positivity)
    _ = ‖A‖ ^ powC / z.im ^ 2 := by ring

end DetHelpers

/-! ### Exact expectation decomposition `edgeTrace_split` -/

section EdgeTraceSplit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private def edgeTraceRemCol {p n : ℕ} (P : Measure Ω) (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Ω → Matrix (Fin p) (Fin n) ℝ) (powC : ℕ) (j : Fin n) (z : ℂ) : ℂ :=
  let b := detBeta P A W z
  let D := detResolvent P A W z
  let C := (ofRealMat A) ^ powC
  let R : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦ anisotropicResolvent A (W ω) z
  let Rj : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦
    anisotropicLeaveOneOutResolvent A (W ω) j z
  let v : Ω → Fin p → ℂ := fun ω ↦ anisotropicColVec A (W ω) j
  let β : Ω → ℂ := fun ω ↦ anisotropicBeta A (W ω) j z
  let g_full : Ω → ℂ := fun ω ↦ ((n : ℂ)⁻¹) * (ofRealMat A * R ω).trace
  let g : ℂ := ((n : ℂ)⁻¹) * ∫ ω', (ofRealMat A * R ω').trace ∂P
  let gj : Ω → ℂ := fun ω ↦ ((n : ℂ)⁻¹) * (ofRealMat A * Rj ω).trace
  let δ : Ω → ℂ := fun ω ↦ anisotropicQuadForm A (W ω) j z - g
  let Qj : Ω → ℂ := fun ω ↦ star (v ω) ⬝ᵥ ((D * C * Rj ω) *ᵥ v ω)
  let qj : Ω → ℂ := fun ω ↦ (ofRealMat A * D * C * Rj ω).trace
  let q_det : ℂ := (ofRealMat A * D * C * D).trace
  let μ_q : ℂ := ∫ ω', (ofRealMat A * D * C * R ω').trace ∂P
  let Wj : Ω → ℂ := fun ω ↦
    ((n : ℂ)⁻¹) * (star (v ω) ⬝ᵥ ((Rj ω * (ofRealMat A * D * C) * Rj ω) *ᵥ v ω))
  let Uj : Ω → ℂ := fun ω ↦
    ((n : ℂ)⁻¹) * (star (v ω) ⬝ᵥ ((Rj ω * ofRealMat A * Rj ω) *ᵥ v ω))
  (-b) * (∫ ω, (β ω - b) * Wj ω ∂P) +
  b ^ 2 * (∫ ω, (g_full ω - g) * (qj ω - μ_q) ∂P) +
  b ^ 2 * (∫ ω, (β ω * Uj ω) * (((n : ℂ)⁻¹) * qj ω - ((n : ℂ)⁻¹) * q_det) ∂P) +
  b ^ 2 * (((n : ℂ)⁻¹) * q_det) * (∫ ω, (β ω - b) * Uj ω ∂P) -
  b ^ 2 * (n : ℂ) *
    (∫ ω, β ω * (δ ω) ^ 2 * (((n : ℂ)⁻¹) * Qj ω - ((n : ℂ)⁻¹) * q_det) ∂P) +
  b ^ 3 * (n : ℂ) * (((n : ℂ)⁻¹) * q_det) * (∫ ω, β ω * (δ ω) ^ 3 ∂P) -
  b ^ 3 * (n : ℂ) * (((n : ℂ)⁻¹) * q_det) * (∫ ω, (gj ω - g) ^ 2 ∂P)

private lemma edgeTrace_col_alg
    {b β Wj Uj qFull qj Qj q_det μ_q g g_full gj γ_sub_g δ nc : ℂ}
    (hnc : nc ≠ 0) (hq : qFull = qj - β * Wj) (hβ : β - b = -b * β * δ)
    (hg : gj - g = (g_full - g) + nc⁻¹ * (β * Uj)) (hδ : δ = γ_sub_g + (gj - g)) :
    b * qFull - β * Qj =
      ((-b ^ 2 * Wj + (-b) * ((β - b) * Wj)) +
        (b * (qj - Qj) + b ^ 2 * (γ_sub_g * (Qj - qj)))) +
      ((b ^ 2 * (γ_sub_g * qj) + b ^ 2 * ((gj - g) * (Qj - qj))) +
        (b ^ 2 * ((g_full - g) * (qj - μ_q)) + b ^ 2 * μ_q * (g_full - g))) +
      (((b ^ 2 * ((β * Uj) * (nc⁻¹ * qj - nc⁻¹ * q_det)) +
          b ^ 2 * (nc⁻¹ * q_det) * ((β - b) * Uj)) +
        (b ^ 3 * (nc⁻¹ * q_det) * Uj +
          -(b ^ 2 * nc * (β * δ ^ 2 * (nc⁻¹ * Qj - nc⁻¹ * q_det))))) +
       ((b ^ 3 * nc * (nc⁻¹ * q_det) * (β * δ ^ 3) +
          -(b ^ 3 * nc * (nc⁻¹ * q_det) * γ_sub_g ^ 2)) +
        (-(2 * b ^ 3 * nc * (nc⁻¹ * q_det) * (γ_sub_g * (gj - g))) +
          -(b ^ 3 * nc * (nc⁻¹ * q_det) * (gj - g) ^ 2)))) := by
  have hβ2 : β = b - b ^ 2 * δ + b ^ 2 * β * δ ^ 2 := by
    linear_combination hβ - b * δ * hβ
  rw [hq]
  field_simp [hnc] at hg ⊢
  linear_combination
    -nc * Qj * hβ2 - nc * b ^ 2 * δ ^ 2 * q_det * hβ +
    b ^ 2 * qj * hg + nc * b ^ 2 * Qj * hδ -
    nc * b ^ 3 * q_det * (δ + γ_sub_g + (gj - g)) * hδ

private lemma edgeTrace_split_col {p n : ℕ} (hn : 0 < n) {K M₄ : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (powC : ℕ) (j : Fin n) {z : ℂ} (hz : 0 < z.im) :
    let b := detBeta P A W z
    let D := detResolvent P A W z
    let C := (ofRealMat A) ^ powC
    let S := ofRealMat (CFC.sqrt A)
    let R : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦ anisotropicResolvent A (W ω) z
    let Rj : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦
      anisotropicLeaveOneOutResolvent A (W ω) j z
    let v : Ω → Fin p → ℂ := fun ω ↦ anisotropicColVec A (W ω) j
    let q_det : ℂ := (ofRealMat A * D * C * D).trace
    (∫ ω, (b * (ofRealMat A * D * C * R ω).trace -
        anisotropicBeta A (W ω) j z * (star (v ω) ⬝ᵥ ((D * C * Rj ω) *ᵥ v ω))) ∂P) =
      b ^ 2 * (((n : ℂ)⁻¹) *
        ∫ ω, (ofRealMat A * Rj ω * (ofRealMat A * D * C) * Rj ω).trace ∂P) +
      b ^ 2 * (((n : ℂ)⁻¹) * ∑ a : Fin p, (((∫ ω, W ω a j ^ 4 ∂P) - 3 : ℝ) : ℂ) *
          ∫ ω, (S * Rj ω * S) a a * (S * (D * C) * Rj ω * S) a a ∂P) -
      b ^ 3 * (((n : ℂ)⁻¹) * q_det) * (((n : ℂ)⁻¹) *
        ∫ ω, (ofRealMat A * Rj ω * ofRealMat A * Rj ω).trace ∂P) -
      b ^ 3 * (((n : ℂ)⁻¹) * q_det) * (((n : ℂ)⁻¹) * ∑ a : Fin p,
        (((∫ ω, W ω a j ^ 4 ∂P) - 3 : ℝ) : ℂ) *
          ∫ ω, (S * Rj ω * S) a a * (S * Rj ω * S) a a ∂P) +
      edgeTraceRemCol P A W powC j z := by
  intro b D C S R Rj v q_det
  let β : Ω → ℂ := fun ω ↦ anisotropicBeta A (W ω) j z
  let g_full : Ω → ℂ := fun ω ↦ ((n : ℂ)⁻¹) * (ofRealMat A * R ω).trace
  let g : ℂ := ((n : ℂ)⁻¹) * ∫ ω', (ofRealMat A * R ω').trace ∂P
  let gj : Ω → ℂ := fun ω ↦ ((n : ℂ)⁻¹) * (ofRealMat A * Rj ω).trace
  let δ : Ω → ℂ := fun ω ↦ anisotropicQuadForm A (W ω) j z - g
  let γ_sub_g : Ω → ℂ := fun ω ↦ anisotropicQuadForm A (W ω) j z - gj ω
  let Qj : Ω → ℂ := fun ω ↦ star (v ω) ⬝ᵥ ((D * C * Rj ω) *ᵥ v ω)
  let qj : Ω → ℂ := fun ω ↦ (ofRealMat A * D * C * Rj ω).trace
  let μ_q : ℂ := ∫ ω', (ofRealMat A * D * C * R ω').trace ∂P
  let Wj : Ω → ℂ := fun ω ↦
    ((n : ℂ)⁻¹) * (star (v ω) ⬝ᵥ ((Rj ω * (ofRealMat A * D * C) * Rj ω) *ᵥ v ω))
  let Uj : Ω → ℂ := fun ω ↦
    ((n : ℂ)⁻¹) * (star (v ω) ⬝ᵥ ((Rj ω * ofRealMat A * Rj ω) *ᵥ v ω))
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hb_den : 1 + g ≠ 0 := (detBeta_spec hA hW.1.aemeasurable hz).1
  have hA_op : ‖ofRealMat A‖ ≤ ‖A‖ := l2_opNorm_ofRealMat_le A
  obtain ⟨_, hADC_op, _⟩ := det_opNorm_bounds hA hW.1.aemeasurable powC hz
  have hFW := measurable_and_bound_res_mul_res (n := n) A (ofRealMat A * D * C) hADC_op hz
  have hFU := measurable_and_bound_res_mul_res (n := n) A (ofRealMat A) hA_op hz
  have hFQ := measurable_and_bound_DC_res hA hW.1.aemeasurable powC hz
  have hφg := measurable_and_bound_leaveOneOut_gSub (n := n) A g hz
  have hBgfull : IsBddMeas P g_full := isBddMeas_gFull A hW.1.aemeasurable hz
  have hBβ : IsBddMeas P β := IsBddMeas.of_le (aemeasurable_anisotropicBeta hA hW j hz)
    fun ω ↦ (norm_anisotropicBeta_le_and_im_nonpos A (W ω) j hz).1
  have hBW : IsBddMeas P Wj :=
    have h := aemeasurable_colVec_quadForm_and_bound hA hW hFW.1 hFW.2 j; IsBddMeas.of_le h.1 h.2
  have hBU : IsBddMeas P Uj :=
    have h := aemeasurable_colVec_quadForm_and_bound hA hW hFU.1 hFU.2 j; IsBddMeas.of_le h.1 h.2
  have hBQ : IsBddMeas P Qj :=
    have h := aemeasurable_unscaled_quadForm_and_bound hn hA hW hFQ.1 hFQ.2 j
    IsBddMeas.of_le h.1 h.2
  have hBγ : IsBddMeas P (fun ω ↦ anisotropicQuadForm A (W ω) j z) :=
    have h := aemeasurable_colVec_quadForm_and_bound hA hW
      (measurable_anisotropicResolvent A z)
      (fun M ↦ l2_opNorm_anisotropicResolvent_le A M hz) j
    IsBddMeas.of_le h.1 h.2
  have hBq : IsBddMeas P qj :=
    have h := aemeasurable_trace_mul_leaveOneOut A hW (ofRealMat A * D * C) j hz
    IsBddMeas.of_le h.1 h.2
  have hBgj : IsBddMeas P gj :=
    have h := aemeasurable_trace_mul_leaveOneOut A hW (ofRealMat A) j hz
    (IsBddMeas.of_le h.1 h.2).const_mul ((n : ℂ)⁻¹)
  have hBδ : IsBddMeas P δ := hBγ.sub (IsBddMeas.const P g)
  have hBγsub : IsBddMeas P γ_sub_g := hBγ.sub hBgj
  -- Evaluate the 9 key expectations before building the 16-term split
  have hE_W : ∫ ω, Wj ω ∂P = ((n : ℂ)⁻¹) *
      ∫ ω, (ofRealMat A * Rj ω * (ofRealMat A * D * C) * Rj ω).trace ∂P := by
    have h1 := integral_colVec_quadForm_eq_integral_trace hA hW j hFW.1 hFW.2
    dsimp only [Wj, v, Rj, anisotropicLeaveOneOutResolvent_def]; rw [integral_const_mul, h1]
    congr 1; refine integral_congr_ae (.of_forall fun ω ↦ ?_); simp only [Matrix.mul_assoc]
  have hE_U : ∫ ω, Uj ω ∂P =
      ((n : ℂ)⁻¹) * ∫ ω, (ofRealMat A * Rj ω * ofRealMat A * Rj ω).trace ∂P := by
    have h1 := integral_colVec_quadForm_eq_integral_trace hA hW j hFU.1 hFU.2
    dsimp only [Uj, v, Rj, anisotropicLeaveOneOutResolvent_def]; rw [integral_const_mul, h1]
    congr 1; refine integral_congr_ae (.of_forall fun ω ↦ ?_); simp only [Matrix.mul_assoc]
  have hE_3 : ∫ ω, (qj ω - Qj ω) ∂P = 0 := by
    have h1 := integral_colVec_quadForm_eq_integral_trace hA hW j hFQ.1 hFQ.2
    rw [integral_sub hBq.integrable hBQ.integrable,
      show ∫ ω, Qj ω ∂P = ∫ ω, (ofRealMat A * (D * C * Rj ω)).trace ∂P from h1]
    have heq : (fun ω ↦ (ofRealMat A * (D * C * Rj ω)).trace) = qj := funext fun ω ↦ by
      simp only [qj, Matrix.mul_assoc]
    rw [heq, sub_self]
  let q0 : Ω → ℂ := fun ω ↦
    star (v ω) ⬝ᵥ (Rj ω *ᵥ v ω) - (ofRealMat A * Rj ω).trace
  have hE_4 : ∫ ω, γ_sub_g ω * (Qj ω - qj ω) ∂P =
      2 * (((n : ℂ)⁻¹) *
        ∫ ω, (ofRealMat A * Rj ω * (ofRealMat A * D * C) * Rj ω).trace ∂P) +
      ((n : ℂ)⁻¹) * ∑ a : Fin p, (((∫ ω, W ω a j ^ 4 ∂P) - 3 : ℝ) : ℂ) *
        ∫ ω, (S * Rj ω * S) a a * (S * (D * C) * Rj ω * S) a a ∂P := by
    have hcov := integral_colVec_quadForm_cov_eq hA hW (D * C) j hz
    have hrew : (fun ω ↦ γ_sub_g ω * (Qj ω - qj ω)) =
        fun ω ↦ ((n : ℂ)⁻¹) * (q0 ω * (star (v ω) ⬝ᵥ (((D * C) * Rj ω) *ᵥ v ω) -
          (ofRealMat A * (D * C) * Rj ω).trace)) := funext fun ω ↦ by
      dsimp only [γ_sub_g, Qj, qj, gj, q0, anisotropicQuadForm_def]
      rw [show ofRealMat A * (D * C) * Rj ω = ofRealMat A * D * C * Rj ω by
        simp only [Matrix.mul_assoc]]; ring
    rw [hrew, integral_const_mul, hcov, mul_add]; congr 1
    rw [mul_left_comm]; congr 2
    refine integral_congr_ae (.of_forall fun ω ↦ ?_); simp only [Rj, Matrix.mul_assoc]
  have hE_5 : ∫ ω, γ_sub_g ω * qj ω ∂P = 0 := by
    have h0 := integral_colVec_quadForm_sub_trace_mul_leaveOneOut_eq_zero hA hW j
      (measurable_anisotropicResolvent A z) (fun M ↦ l2_opNorm_anisotropicResolvent_le A M hz)
      (measurable_trace_mul_res (n := n) A (ofRealMat A * D * C) z)
      (fun M ↦ norm_trace_mul_res_le A M (ofRealMat A * D * C) hz)
    have hrew : (fun ω ↦ γ_sub_g ω * qj ω) =
        fun ω ↦ ((n : ℂ)⁻¹) * (q0 ω * (ofRealMat A * D * C * Rj ω).trace) :=
      funext fun ω ↦ by dsimp only [γ_sub_g, qj, gj, q0, anisotropicQuadForm_def]; ring
    rw [hrew, integral_const_mul]
    dsimp only [q0, v, Rj, anisotropicLeaveOneOutResolvent_def]; rw [h0, mul_zero]
  have hE_6 : ∫ ω, (gj ω - g) * (Qj ω - qj ω) ∂P = 0 := by
    have h0 := integral_colVec_quadForm_sub_trace_mul_leaveOneOut_eq_zero hA hW j
      hFQ.1 hFQ.2 hφg.1 hφg.2
    have hrew : (fun ω ↦ (gj ω - g) * (Qj ω - qj ω)) =
        fun ω ↦ (star (v ω) ⬝ᵥ ((D * C * Rj ω) *ᵥ v ω) -
          (ofRealMat A * (D * C * Rj ω)).trace) * (gj ω - g) := funext fun ω ↦ by
      dsimp only [gj, Qj, qj]
      rw [show ofRealMat A * (D * C * Rj ω) = ofRealMat A * D * C * Rj ω by
        simp only [Matrix.mul_assoc]]; ring
    rw [hrew]
    dsimp only [v, D, C, Rj, gj, anisotropicLeaveOneOutResolvent_def]; exact h0
  have hE_8 : ∫ ω, (g_full ω - g) ∂P = 0 := by
    rw [integral_sub hBgfull.integrable (integrable_const g),
      integral_const, probReal_univ, one_smul]
    dsimp only [g_full, g]; rw [integral_const_mul, sub_self]
  have hE_14 : (n : ℂ) * ∫ ω, (γ_sub_g ω) ^ 2 ∂P =
      2 * (((n : ℂ)⁻¹) * ∫ ω, (ofRealMat A * Rj ω * ofRealMat A * Rj ω).trace ∂P) +
      ((n : ℂ)⁻¹) * ∑ a : Fin p, (((∫ ω, W ω a j ^ 4 ∂P) - 3 : ℝ) : ℂ) *
        ∫ ω, (S * Rj ω * S) a a * (S * Rj ω * S) a a ∂P := by
    have hcov := integral_colVec_quadForm_cov_eq hA hW (1 : Matrix (Fin p) (Fin p) ℂ) j hz
    simp only [Matrix.one_mul, Matrix.mul_one] at hcov
    have hrew : (fun ω ↦ (γ_sub_g ω) ^ 2) =
        fun ω ↦ (((n : ℂ)⁻¹) ^ 2) * (q0 ω * q0 ω) :=
      funext fun ω ↦ by dsimp only [γ_sub_g, gj, q0, anisotropicQuadForm_def]; ring
    rw [hrew, integral_const_mul, hcov, ← mul_assoc, sq, ← mul_assoc, mul_inv_cancel₀ hn_ne,
      one_mul, mul_add, mul_left_comm ((n : ℂ)⁻¹) 2]
  have hE_15 : ∫ ω, γ_sub_g ω * (gj ω - g) ∂P = 0 := by
    have h0 := integral_colVec_quadForm_sub_trace_mul_leaveOneOut_eq_zero hA hW j
      (measurable_anisotropicResolvent A z) (fun M ↦ l2_opNorm_anisotropicResolvent_le A M hz)
      hφg.1 hφg.2
    have hrew : (fun ω ↦ γ_sub_g ω * (gj ω - g)) =
        fun ω ↦ ((n : ℂ)⁻¹) * (q0 ω * (gj ω - g)) := funext fun ω ↦ by
      dsimp only [γ_sub_g, gj, q0, anisotropicQuadForm_def]; ring
    rw [hrew, integral_const_mul]
    dsimp only [q0, v, Rj, gj, anisotropicLeaveOneOutResolvent_def]; rw [h0, mul_zero]
  -- 16 integrable summands
  let qn : ℂ := ((n : ℂ)⁻¹) * q_det
  let f1 : Ω → ℂ := fun ω ↦ -b ^ 2 * Wj ω
  let f2 : Ω → ℂ := fun ω ↦ (-b) * ((β ω - b) * Wj ω)
  let f3 : Ω → ℂ := fun ω ↦ b * (qj ω - Qj ω)
  let f4 : Ω → ℂ := fun ω ↦ b ^ 2 * (γ_sub_g ω * (Qj ω - qj ω))
  let f5 : Ω → ℂ := fun ω ↦ b ^ 2 * (γ_sub_g ω * qj ω)
  let f6 : Ω → ℂ := fun ω ↦ b ^ 2 * ((gj ω - g) * (Qj ω - qj ω))
  let f7 : Ω → ℂ := fun ω ↦ b ^ 2 * ((g_full ω - g) * (qj ω - μ_q))
  let f8 : Ω → ℂ := fun ω ↦ b ^ 2 * μ_q * (g_full ω - g)
  let f9 : Ω → ℂ := fun ω ↦ b ^ 2 * ((β ω * Uj ω) * (((n : ℂ)⁻¹) * qj ω - qn))
  let f10 : Ω → ℂ := fun ω ↦ b ^ 2 * qn * ((β ω - b) * Uj ω)
  let f11 : Ω → ℂ := fun ω ↦ b ^ 3 * qn * Uj ω
  let f12 : Ω → ℂ := fun ω ↦
    -(b ^ 2 * (n : ℂ) * (β ω * (δ ω) ^ 2 * (((n : ℂ)⁻¹) * Qj ω - qn)))
  let f13 : Ω → ℂ := fun ω ↦ b ^ 3 * (n : ℂ) * qn * (β ω * (δ ω) ^ 3)
  let f14 : Ω → ℂ := fun ω ↦ -(b ^ 3 * (n : ℂ) * qn * (γ_sub_g ω) ^ 2)
  let f15 : Ω → ℂ := fun ω ↦ -(2 * b ^ 3 * (n : ℂ) * qn * (γ_sub_g ω * (gj ω - g)))
  let f16 : Ω → ℂ := fun ω ↦ -(b ^ 3 * (n : ℂ) * qn * (gj ω - g) ^ 2)
  have hpt_j : ∀ ω, b * (ofRealMat A * D * C * R ω).trace - β ω * Qj ω =
      ((f1 ω + f2 ω) + (f3 ω + f4 ω)) + ((f5 ω + f6 ω) + (f7 ω + f8 ω)) +
      (((f9 ω + f10 ω) + (f11 ω + f12 ω)) +
        ((f13 ω + f14 ω) + (f15 ω + f16 ω))) := fun ω ↦ by
    have hq : (ofRealMat A * D * C * R ω).trace = qj ω - β ω * Wj ω := by
      have h := trace_mul_anisotropicResolvent_sub_leaveOneOut A (W ω) (ofRealMat A * D * C) j
        hz.ne'
      dsimp only [qj, Wj, R, Rj, v, β]; linear_combination h
    have hβ : β ω - b = -b * β ω * δ ω := by
      have h1 : 1 + anisotropicQuadForm A (W ω) j z ≠ 0 :=
        one_add_anisotropicQuadForm_ne_zero A (W ω) j hz.ne'
      change (1 + anisotropicQuadForm A (W ω) j z)⁻¹ - (1 + g)⁻¹ =
        -(1 + g)⁻¹ * (1 + anisotropicQuadForm A (W ω) j z)⁻¹ *
          (anisotropicQuadForm A (W ω) j z - g)
      field_simp [h1, hb_den]; ring
    have hg : gj ω - g = (g_full ω - g) + ((n : ℂ)⁻¹) * (β ω * Uj ω) := by
      have h := trace_mul_anisotropicResolvent_sub_leaveOneOut A (W ω) (ofRealMat A) j hz.ne'
      dsimp only [gj, g_full, Uj, R, Rj, v, β]; linear_combination -((n : ℂ)⁻¹) * h
    have hδ : δ ω = γ_sub_g ω + (gj ω - g) := by dsimp only [δ, γ_sub_g]; ring
    exact edgeTrace_col_alg hn_ne hq hβ hg hδ
  rw [integral_split16 hpt_j
    (hBW.const_mul _).integrable
    (((hBβ.sub (IsBddMeas.const P b)).mul hBW).const_mul _).integrable
    ((hBq.sub hBQ).const_mul _).integrable
    ((hBγsub.mul (hBQ.sub hBq)).const_mul _).integrable
    ((hBγsub.mul hBq).const_mul _).integrable
    (((hBgj.sub (IsBddMeas.const P g)).mul (hBQ.sub hBq)).const_mul _).integrable
    (((hBgfull.sub (IsBddMeas.const P g)).mul
      (hBq.sub (IsBddMeas.const P μ_q))).const_mul _).integrable
    ((hBgfull.sub (IsBddMeas.const P g)).const_mul _).integrable
    (((hBβ.mul hBU).mul ((hBq.const_mul _).sub (IsBddMeas.const P _))).const_mul _).integrable
    (((hBβ.sub (IsBddMeas.const P b)).mul hBU).const_mul _).integrable
    (hBU.const_mul _).integrable
    ((((hBβ.mul (hBδ.pow 2)).mul ((hBQ.const_mul _).sub
      (IsBddMeas.const P _))).const_mul _).neg).integrable
    ((hBβ.mul (hBδ.pow 3)).const_mul _).integrable
    (((hBγsub.pow 2).const_mul _).neg).integrable
    (((hBγsub.mul (hBgj.sub (IsBddMeas.const P g))).const_mul _).neg).integrable
    ((((hBgj.sub (IsBddMeas.const P g)).pow 2).const_mul _).neg).integrable]
  dsimp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, qn,
    edgeTraceRemCol]
  simp only [integral_neg, integral_const_mul]
  rw [hE_W, hE_U, hE_3, hE_4, hE_5, hE_6, hE_8, hE_15]
  have h14' : b ^ 3 * (n : ℂ) * (((n : ℂ)⁻¹) * q_det) * ∫ ω, (γ_sub_g ω) ^ 2 ∂P =
      b ^ 3 * (((n : ℂ)⁻¹) * q_det) * ((n : ℂ) * ∫ ω, (γ_sub_g ω) ^ 2 ∂P) := by ring
  rw [h14', hE_14]
  ring

private lemma edgeTrace_split {p n : ℕ} (hn : 0 < n) {K M₄ : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (powC : ℕ) {z : ℂ} (hz : 0 < z.im) :
    let b := detBeta P A W z
    let D := detResolvent P A W z
    let C := (ofRealMat A) ^ powC
    let S := ofRealMat (CFC.sqrt A)
    let R : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦ anisotropicResolvent A (W ω) z
    let Rj : Fin n → Ω → Matrix (Fin p) (Fin p) ℂ := fun j ω ↦
      anisotropicLeaveOneOutResolvent A (W ω) j z
    let q_det : ℂ := (ofRealMat A * D * C * D).trace
    (∫ ω, (C * (R ω - D)).trace ∂P) =
      b ^ 2 * (((n : ℂ)⁻¹) * ∑ j : Fin n, ((n : ℂ)⁻¹) *
        ∫ ω, (ofRealMat A * Rj j ω * (ofRealMat A * D * C) * Rj j ω).trace ∂P) +
      b ^ 2 * (((n : ℂ)⁻¹) * ∑ j : Fin n, ((n : ℂ)⁻¹) * ∑ a : Fin p,
        (((∫ ω, W ω a j ^ 4 ∂P) - 3 : ℝ) : ℂ) *
          ∫ ω, (S * Rj j ω * S) a a * (S * (D * C) * Rj j ω * S) a a ∂P) -
      b ^ 3 * (((n : ℂ)⁻¹) * q_det) * (((n : ℂ)⁻¹) * ∑ j : Fin n, ((n : ℂ)⁻¹) *
        ∫ ω, (ofRealMat A * Rj j ω * ofRealMat A * Rj j ω).trace ∂P) -
      b ^ 3 * (((n : ℂ)⁻¹) * q_det) *
        (((n : ℂ)⁻¹) * ∑ j : Fin n, ((n : ℂ)⁻¹) * ∑ a : Fin p,
        (((∫ ω, W ω a j ^ 4 ∂P) - 3 : ℝ) : ℂ) *
          ∫ ω, (S * Rj j ω * S) a a * (S * Rj j ω * S) a a ∂P) +
      ((n : ℂ)⁻¹) * ∑ j : Fin n, edgeTraceRemCol P A W powC j z := by
  intro b D C S R Rj q_det
  let v : Fin n → Ω → Fin p → ℂ := fun j ω ↦ anisotropicColVec A (W ω) j
  let β : Fin n → Ω → ℂ := fun j ω ↦ anisotropicBeta A (W ω) j z
  let Qj : Fin n → Ω → ℂ := fun j ω ↦ star (v j ω) ⬝ᵥ ((D * C * Rj j ω) *ᵥ v j ω)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hb_im : b.im ≤ 0 := (detBeta_spec hA hW.1.aemeasurable hz).2.2.1
  have hCD : C * D = D * C := ofRealMat_pow_mul_detResolvent_comm (P := P) (A := A) W z powC
  have hAD : ofRealMat A * D = D * ofRealMat A := by
    simpa [pow_one] using ofRealMat_pow_mul_detResolvent_comm (P := P) (A := A) W z 1
  have hAC : C * ofRealMat A = ofRealMat A * C := by
    dsimp only [C]; rw [← pow_succ, ← pow_succ']
  have hCDA : C * D * ofRealMat A = ofRealMat A * D * C := by
    calc C * D * ofRealMat A = D * (C * ofRealMat A) := by rw [hCD, Matrix.mul_assoc]
      _ = D * ofRealMat A * C := by rw [hAC, Matrix.mul_assoc]
      _ = ofRealMat A * D * C := by rw [hAD]
  have hpt_base : ∀ ω, (C * (R ω - D)).trace =
      ((n : ℂ)⁻¹) * ∑ j : Fin n,
        (b * (ofRealMat A * D * C * R ω).trace - β j ω * Qj j ω) := by
    intro ω
    have hsub' : R ω - D = b • (D * ofRealMat A * R ω) -
        ((n : ℂ)⁻¹) • ∑ j : Fin n, β j ω •
          (D * Matrix.vecMulVec (v j ω) (star (v j ω)) * Rj j ω) := by
      dsimp only [R, Rj, v, β, D, b]; rw [detResolvent_def]
      exact anisotropicResolvent_sub_det hA (W ω) hz hb_im
    have h1 : C * (R ω - D) = b • (ofRealMat A * D * C * R ω) -
        ((n : ℂ)⁻¹) • ∑ j : Fin n, β j ω •
          (C * D * Matrix.vecMulVec (v j ω) (star (v j ω)) * Rj j ω) := by
      rw [hsub', Matrix.mul_sub]; congr 1
      · rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hCDA]
      · simp only [Matrix.mul_smul, Matrix.mul_sum, Matrix.mul_assoc]
    rw [h1, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
      smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.trace_smul, smul_eq_mul]; congr 1
    have htr_v : (C * D * Matrix.vecMulVec (v j ω) (star (v j ω)) * Rj j ω).trace =
        star (v j ω) ⬝ᵥ ((Rj j ω * (D * C)) *ᵥ v j ω) := by
      calc (C * D * Matrix.vecMulVec (v j ω) (star (v j ω)) * Rj j ω).trace
          = (Matrix.vecMulVec (v j ω) (star (v j ω)) * (Rj j ω * (D * C))).trace := by
              rw [hCD, show D * C * Matrix.vecMulVec (v j ω) (star (v j ω)) * Rj j ω =
                  (D * C) * (Matrix.vecMulVec (v j ω) (star (v j ω)) * Rj j ω) by
                    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
              simp only [Matrix.mul_assoc]
        _ = star (v j ω) ⬝ᵥ ((Rj j ω * (D * C)) *ᵥ v j ω) := by
              rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm,
                ← Matrix.dotProduct_mulVec]
    rw [htr_v, ← colVec_quadForm_DCRj_eq hA W (W ω) j powC z]
  have hFQ := measurable_and_bound_DC_res hA hW.1.aemeasurable powC hz
  have hterm_int : ∀ j : Fin n,
      Integrable (fun ω ↦ b * (ofRealMat A * D * C * R ω).trace - β j ω * Qj j ω) P := by
    intro j
    have hQ_mb := aemeasurable_unscaled_quadForm_and_bound hn hA hW hFQ.1 hFQ.2 j
    have hβQ : Integrable (fun ω ↦ β j ω * Qj j ω) P :=
      ((IsBddMeas.of_le (aemeasurable_anisotropicBeta hA hW j hz)
        fun ω ↦ (norm_anisotropicBeta_le_and_im_nonpos A (W ω) j hz).1).mul
        (IsBddMeas.of_le hQ_mb.1 hQ_mb.2)).integrable
    exact ((integrable_trace_mul_anisotropicResolvent A hW.1.aemeasurable
      (ofRealMat A * D * C) hz).const_mul b).sub hβQ
  rw [integral_congr_ae (.of_forall hpt_base), integral_const_mul,
    integral_finsetSum Finset.univ fun j _ ↦ hterm_int j,
    Finset.sum_congr rfl fun j _ ↦ edgeTrace_split_col hn hA hW powC j hz]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end EdgeTraceSplit

/-! ### Norm bounds for main-term replacements and remainder terms -/

section EdgeTraceBounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma norm_integral_beta_sub_mul_quadForm_le {p n : ℕ} (hn : 0 < n) (hp : p ≠ 0)
    {K M₄ bBd : ℝ} (hbBd : 0 ≤ bBd) {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (B : Matrix (Fin p) (Fin p) ℂ) (hB : ‖B‖ ≤ bBd) (j : Fin n) {z : ℂ} (hz : 0 < z.im) :
    let b := detBeta P A W z
    let Rj : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦
      anisotropicLeaveOneOutResolvent A (W ω) j z
    let v : Ω → Fin p → ℂ := fun ω ↦ anisotropicColVec A (W ω) j
    ‖∫ ω, (anisotropicBeta A (W ω) j z - b) *
        (((n : ℂ)⁻¹) * (star (v ω) ⬝ᵥ ((Rj ω * B * Rj ω) *ᵥ v ω))) ∂P‖ ≤
      √(betaErrSq p n M₄ ‖A‖ z) *
        √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) *
          (‖A‖ * (bBd / z.im ^ 2)) ^ 2) / (n : ℝ) := by
  intro b Rj v
  let Q : Ω → ℂ := fun ω ↦
    ((n : ℂ)⁻¹) * (star (v ω) ⬝ᵥ ((Rj ω * B * Rj ω) *ᵥ v ω))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hM4_nn, _⟩ := m4_and_K_nonneg hW hp j
  have hBβ : IsBddMeas P (fun ω ↦ anisotropicBeta A (W ω) j z) :=
    IsBddMeas.of_le (aemeasurable_anisotropicBeta hA hW j hz)
      fun ω ↦ (norm_anisotropicBeta_le_and_im_nonpos A (W ω) j hz).1
  have hF := measurable_and_bound_res_mul_res (n := n) A B hB hz
  have hQ_mb := aemeasurable_colVec_quadForm_and_bound hA hW hF.1 hF.2 j
  have hBQ : IsBddMeas P Q := IsBddMeas.of_le hQ_mb.1 hQ_mb.2
  have hQ_sq_bd : ∫ ω, ‖Q ω‖ ^ 2 ∂P ≤
      2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) *
        (‖A‖ * (bBd / z.im ^ 2)) ^ 2 / (n : ℝ) ^ 2 := by
    have h1 := integral_norm_colVec_quadForm_sq_le hA hW j hF.1 (by positivity) hF.2
    have hrew : ∀ ω, ‖Q ω‖ ^ 2 = ((n : ℝ) ^ 2)⁻¹ *
        ‖star (v ω) ⬝ᵥ ((Rj ω * B * Rj ω) *ᵥ v ω)‖ ^ 2 := fun ω ↦ by
      dsimp only [Q]; rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
    simp_rw [hrew]; rw [integral_const_mul, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hBβsub := hBβ.sub (IsBddMeas.const P b)
  have hcs := norm_integral_mul_le_sqrt_mul_sqrt hBβsub.1 hBQ.1
    (hBβsub.integrable_norm_pow 2) (hBQ.integrable_norm_pow 2)
  have hβsub_sq_bd := integral_norm_anisotropicBeta_sub_detBeta_sq_le hn hA hW j hz
  calc ‖∫ ω, (anisotropicBeta A (W ω) j z - b) * Q ω ∂P‖
      ≤ √(∫ ω, ‖anisotropicBeta A (W ω) j z - b‖ ^ 2 ∂P) *
          √(∫ ω, ‖Q ω‖ ^ 2 ∂P) := hcs
    _ ≤ √(betaErrSq p n M₄ ‖A‖ z) *
          √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) *
            (‖A‖ * (bBd / z.im ^ 2)) ^ 2 / (n : ℝ) ^ 2) := by gcongr
    _ = √(betaErrSq p n M₄ ‖A‖ z) *
          √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) *
            (‖A‖ * (bBd / z.im ^ 2)) ^ 2) / (n : ℝ) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq hn_pos.le]; ring

private lemma norm_edgeTrace_rem_col_le {p n : ℕ} (hn : 0 < n) (hp : p ≠ 0) {K M₄ : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (powC : ℕ) (j : Fin n) {z : ℂ} (hz : 0 < z.im) :
    ‖edgeTraceRemCol P A W powC j z‖ ≤ edgeTraceRemBound p n K M₄ ‖A‖ powC z := by
  dsimp only [edgeTraceRemCol, edgeTraceRemBound]
  set b := detBeta P A W z
  set D := detResolvent P A W z
  set C := (ofRealMat A) ^ powC
  let R : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦ anisotropicResolvent A (W ω) z
  let Rj : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦
    anisotropicLeaveOneOutResolvent A (W ω) j z
  let v : Ω → Fin p → ℂ := fun ω ↦ anisotropicColVec A (W ω) j
  let β : Ω → ℂ := fun ω ↦ anisotropicBeta A (W ω) j z
  let g_full : Ω → ℂ := fun ω ↦ ((n : ℂ)⁻¹) * (ofRealMat A * R ω).trace
  let g : ℂ := ((n : ℂ)⁻¹) * ∫ ω', (ofRealMat A * R ω').trace ∂P
  let gj : Ω → ℂ := fun ω ↦ ((n : ℂ)⁻¹) * (ofRealMat A * Rj ω).trace
  let δ : Ω → ℂ := fun ω ↦ anisotropicQuadForm A (W ω) j z - g
  let Qj : Ω → ℂ := fun ω ↦ star (v ω) ⬝ᵥ ((D * C * Rj ω) *ᵥ v ω)
  let qj : Ω → ℂ := fun ω ↦ (ofRealMat A * D * C * Rj ω).trace
  let q_det : ℂ := (ofRealMat A * D * C * D).trace
  let qn : ℂ := ((n : ℂ)⁻¹) * q_det
  let μ_q : ℂ := ∫ ω', (ofRealMat A * D * C * R ω').trace ∂P
  let Wj : Ω → ℂ := fun ω ↦
    ((n : ℂ)⁻¹) * (star (v ω) ⬝ᵥ ((Rj ω * (ofRealMat A * D * C) * Rj ω) *ᵥ v ω))
  let Uj : Ω → ℂ := fun ω ↦
    ((n : ℂ)⁻¹) * (star (v ω) ⬝ᵥ ((Rj ω * ofRealMat A * Rj ω) *ᵥ v ω))
  set Bb := ‖z‖ / z.im
  set cRat := (p : ℝ) / (n : ℝ)
  set bNorm := ‖A‖ ^ (powC + 1) / z.im
  set qDetBd := cRat * ‖A‖ ^ (powC + 1) / z.im ^ 2
  set varA := 4 * M₄ * cRat * ‖A‖ ^ 4 * Bb ^ 2 *
    (1 + cRat ^ 2 * ‖A‖ ^ 2 * Bb ^ 2 / z.im ^ 2) / z.im ^ 4
  set varB := 4 * M₄ * cRat * ‖A‖ ^ 2 * bNorm ^ 2 * Bb ^ 2 *
    (1 + cRat ^ 2 * ‖A‖ ^ 2 * Bb ^ 2 / z.im ^ 2) / z.im ^ 4
  set biasB := Bb * ‖A‖ * bNorm / ((n : ℝ) * z.im ^ 2) +
    √(betaErrSq p n M₄ ‖A‖ z) *
      √(4 * M₄ * cRat * ‖A‖ ^ 2 * bNorm ^ 2 / ((n : ℝ) * z.im ^ 4) +
        2 * (cRat * ‖A‖ * bNorm / z.im ^ 2) ^ 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hM4_nn, _⟩ := m4_and_K_nonneg hW hp j
  have hb_norm : ‖b‖ ≤ Bb := (detBeta_spec hA hW.1.aemeasurable hz).2.1
  have hA_op : ‖ofRealMat A‖ ≤ ‖A‖ := l2_opNorm_ofRealMat_le A
  obtain ⟨hDC_op, hADC_op, hqDet_norm⟩ := det_opNorm_bounds hA hW.1.aemeasurable powC hz
  have hβ_bd : ∀ ω, ‖β ω‖ ≤ Bb := fun ω ↦
    (norm_anisotropicBeta_le_and_im_nonpos A (W ω) j hz).1
  have hBβ : IsBddMeas P β := IsBddMeas.of_le (aemeasurable_anisotropicBeta hA hW j hz) hβ_bd
  have hBq : IsBddMeas P qj := by
    have h := aemeasurable_trace_mul_leaveOneOut A hW (ofRealMat A * D * C) j hz
    exact IsBddMeas.of_le h.1 h.2
  -- R₁: `-b * 𝔼[(β - b) * W_j]`
  have hR1 : ‖(-b) * (∫ ω, (β ω - b) * Wj ω ∂P)‖ ≤
      Bb * √(betaErrSq p n M₄ ‖A‖ z) *
        √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) *
          (‖A‖ * (bNorm / z.im ^ 2)) ^ 2) / (n : ℝ) := by
    rw [norm_mul, norm_neg]
    have h1 := norm_integral_beta_sub_mul_quadForm_le hn hp (by positivity) hA hW
      (ofRealMat A * D * C) hADC_op j hz
    calc ‖b‖ * ‖∫ ω, (β ω - b) * Wj ω ∂P‖
        ≤ Bb * (√(betaErrSq p n M₄ ‖A‖ z) *
            √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) *
              (‖A‖ * (bNorm / z.im ^ 2)) ^ 2) / (n : ℝ)) :=
          mul_le_mul hb_norm h1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  -- R₂: `b² * 𝔼[(g_full - g) * (q_j - μ_q)]`
  have hR2 : ‖b ^ 2 * (∫ ω, (g_full ω - g) * (qj ω - μ_q) ∂P)‖ ≤
      Bb ^ 2 * √(varA / (n : ℝ) ^ 2) * √(2 * ((bNorm / z.im) ^ 2 + varB)) := by
    have hBgfull : IsBddMeas P g_full := isBddMeas_gFull A hW.1.aemeasurable hz
    have h1_bd : ∫ ω, ‖g_full ω - g‖ ^ 2 ∂P ≤ varA / (n : ℝ) ^ 2 := by
      have hvar := integral_norm_trace_mul_anisotropicResolvent_sub_integral_sq_le hn hA hW
        (ofRealMat A) hz
      have heq : (fun ω ↦ ‖g_full ω - g‖ ^ 2) = fun ω ↦
          ‖((n : ℂ)⁻¹) * (ofRealMat A * R ω).trace -
            ∫ ω', ((n : ℂ)⁻¹) * (ofRealMat A * R ω').trace ∂P‖ ^ 2 := by
        ext ω; dsimp only [g_full, g]; rw [integral_const_mul]
      rw [heq]
      refine hvar.trans ?_
      calc 4 * M₄ * cRat * ‖A‖ ^ 2 * ‖ofRealMat A‖ ^ 2 * Bb ^ 2 *
              (1 + cRat ^ 2 * ‖A‖ ^ 2 * Bb ^ 2 / z.im ^ 2) / ((n : ℝ) ^ 2 * z.im ^ 4)
          ≤ 4 * M₄ * cRat * ‖A‖ ^ 2 * ‖A‖ ^ 2 * Bb ^ 2 *
              (1 + cRat ^ 2 * ‖A‖ ^ 2 * Bb ^ 2 / z.im ^ 2) /
              ((n : ℝ) ^ 2 * z.im ^ 4) := by gcongr
        _ = varA / (n : ℝ) ^ 2 := by dsimp only [varA]; ring
    have h2_bd : ∫ ω, ‖qj ω - μ_q‖ ^ 2 ∂P ≤ 2 * ((bNorm / z.im) ^ 2 + varB) := by
      have hvar := integral_norm_leaveOneOutTrace_sub_integral_sq_le hn hA hW
        (ofRealMat A * D * C) j hz
      refine hvar.trans ?_; dsimp only [varB]; gcongr
    have hB1 := hBgfull.sub (IsBddMeas.const P g)
    have hB2 := hBq.sub (IsBddMeas.const P μ_q)
    rw [norm_mul, norm_pow]
    have hcs := norm_integral_mul_le_sqrt_mul_sqrt hB1.1 hB2.1
      (hB1.integrable_norm_pow 2) (hB2.integrable_norm_pow 2)
    calc ‖b‖ ^ 2 * ‖∫ ω, (g_full ω - g) * (qj ω - μ_q) ∂P‖
        ≤ Bb ^ 2 * (√(∫ ω, ‖g_full ω - g‖ ^ 2 ∂P) *
            √(∫ ω, ‖qj ω - μ_q‖ ^ 2 ∂P)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb_norm 2) hcs
            (norm_nonneg _) (by positivity)
      _ ≤ Bb ^ 2 * (√(varA / (n : ℝ) ^ 2) * √(2 * ((bNorm / z.im) ^ 2 + varB))) := by gcongr
      _ = Bb ^ 2 * √(varA / (n : ℝ) ^ 2) * √(2 * ((bNorm / z.im) ^ 2 + varB)) := by ring
  -- R₃: `b² * 𝔼[(β * U_j) * (n⁻¹ q_j - n⁻¹ q_det)]`
  have hR3 : ‖b ^ 2 * (∫ ω, (β ω * Uj ω) * (((n : ℂ)⁻¹) * qj ω - qn) ∂P)‖ ≤
      Bb ^ 2 * (‖A‖ / z.im) *
        √(2 * (2 * ((bNorm / z.im) ^ 2 + varB) / (n : ℝ) ^ 2 + biasB ^ 2)) := by
    let qsub : Ω → ℂ := fun ω ↦ ((n : ℂ)⁻¹) * qj ω - qn
    have hβU_bd : ∀ ω, ‖β ω * Uj ω‖ ≤ ‖A‖ / z.im := fun ω ↦ by
      have h1 := norm_anisotropicBeta_mul_colVec_quadForm_le A (W ω) (ofRealMat A) j hz
      have heq : β ω * Uj ω = ((n : ℂ)⁻¹) * β ω *
          (star (v ω) ⬝ᵥ ((Rj ω * ofRealMat A * Rj ω) *ᵥ v ω)) := by dsimp only [Uj]; ring
      rw [heq]; exact h1.trans (div_le_div_of_nonneg_right hA_op hz.le)
    have hBqsub : IsBddMeas P qsub := (hBq.const_mul _).sub (IsBddMeas.const P _)
    have hqsub_sq_bd : ∫ ω, ‖qsub ω‖ ^ 2 ∂P ≤
        2 * (2 * ((bNorm / z.im) ^ 2 + varB) / (n : ℝ) ^ 2 + biasB ^ 2) := by
      have h1 := integral_norm_leaveOneOutTrace_sub_det_sq_le hn hA hW (ofRealMat A * D * C) j hz
      refine h1.trans ?_; dsimp only [varB, biasB]; gcongr
    have hmem : MemLp (fun ω ↦ ‖qsub ω‖) 2 P :=
      (memLp_two_iff_integrable_sq hBqsub.1.norm.aestronglyMeasurable).2
        (hBqsub.integrable_norm_pow 2)
    have hcs1 : ∫ ω, ‖qsub ω‖ ∂P ≤ √(∫ ω, ‖qsub ω‖ ^ 2 ∂P) := by
      simpa [probReal_univ] using integral_mul_le_sqrt_mul_sqrt hmem (memLp_const (1 : ℝ))
        (fun _ ↦ norm_nonneg _) (fun _ ↦ zero_le_one)
    rw [norm_mul, norm_pow]
    have hint_le : ‖∫ ω, (β ω * Uj ω) * qsub ω ∂P‖ ≤
        (‖A‖ / z.im) * √(∫ ω, ‖qsub ω‖ ^ 2 ∂P) := by
      calc _ ≤ ∫ ω, ‖(β ω * Uj ω) * qsub ω‖ ∂P := norm_integral_le_integral_norm _
        _ ≤ ∫ ω, (‖A‖ / z.im) * ‖qsub ω‖ ∂P :=
              integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
                ((hmem.integrable one_le_two).const_mul _) (.of_forall fun ω ↦ by
                  dsimp only; rw [norm_mul]
                  exact mul_le_mul_of_nonneg_right (hβU_bd ω) (norm_nonneg _))
        _ = (‖A‖ / z.im) * ∫ ω, ‖qsub ω‖ ∂P := integral_const_mul _ _
        _ ≤ (‖A‖ / z.im) * √(∫ ω, ‖qsub ω‖ ^ 2 ∂P) :=
              mul_le_mul_of_nonneg_left hcs1 (by positivity)
    calc ‖b‖ ^ 2 * ‖∫ ω, (β ω * Uj ω) * qsub ω ∂P‖
        ≤ Bb ^ 2 * ((‖A‖ / z.im) * √(∫ ω, ‖qsub ω‖ ^ 2 ∂P)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb_norm 2) hint_le
            (norm_nonneg _) (by positivity)
      _ ≤ Bb ^ 2 * ((‖A‖ / z.im) *
            √(2 * (2 * ((bNorm / z.im) ^ 2 + varB) / (n : ℝ) ^ 2 + biasB ^ 2))) := by gcongr
      _ = Bb ^ 2 * (‖A‖ / z.im) *
            √(2 * (2 * ((bNorm / z.im) ^ 2 + varB) / (n : ℝ) ^ 2 + biasB ^ 2)) := by ring
  -- R₄: `b² * (n⁻¹ q_det) * 𝔼[(β - b) * U_j]`
  have hR4 : ‖b ^ 2 * qn * (∫ ω, (β ω - b) * Uj ω ∂P)‖ ≤
      Bb ^ 2 * qDetBd * √(betaErrSq p n M₄ ‖A‖ z) *
        √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) *
          (‖A‖ * (‖A‖ / z.im ^ 2)) ^ 2) / (n : ℝ) := by
    rw [norm_mul, norm_mul, norm_pow]
    have h1 := norm_integral_beta_sub_mul_quadForm_le hn hp (norm_nonneg A) hA hW
      (ofRealMat A) hA_op j hz
    calc ‖b‖ ^ 2 * ‖qn‖ * ‖∫ ω, (β ω - b) * Uj ω ∂P‖
        ≤ Bb ^ 2 * qDetBd * (√(betaErrSq p n M₄ ‖A‖ z) *
            √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) *
              (‖A‖ * (‖A‖ / z.im ^ 2)) ^ 2) / (n : ℝ)) :=
          mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb_norm 2) hqDet_norm
            (norm_nonneg _) (by positivity)) h1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  -- Shared `δ` and `β δ²` L²/L⁴ bounds for R₅ and R₆
  have hBδ : IsBddMeas P δ := by
    have h := aemeasurable_colVec_quadForm_and_bound hA hW
      (measurable_anisotropicResolvent A z)
      (fun M ↦ l2_opNorm_anisotropicResolvent_le A M hz) j
    exact (IsBddMeas.of_le h.1 h.2).sub (IsBddMeas.const P g)
  have hBβδ2 : IsBddMeas P (fun ω ↦ β ω * (δ ω) ^ 2) := hBβ.mul (hBδ.pow 2)
  have hδ2_bd : ∫ ω, ‖δ ω‖ ^ 2 ∂P ≤ deltaSqErr p n M₄ ‖A‖ z :=
    integral_norm_anisotropicDelta_sq_le hn hA hW j hz
  have hδ4_bd : ∫ ω, ‖δ ω‖ ^ 4 ∂P ≤ deltaFourthErr p n K M₄ ‖A‖ z :=
    integral_norm_anisotropicDelta_pow_four_le hn hA hW j hz
  have hβδ2_sq_bd : ∫ ω, ‖β ω * (δ ω) ^ 2‖ ^ 2 ∂P ≤
      Bb ^ 2 * deltaFourthErr p n K M₄ ‖A‖ z := by
    calc ∫ ω, ‖β ω * (δ ω) ^ 2‖ ^ 2 ∂P
        ≤ ∫ ω, Bb ^ 2 * ‖δ ω‖ ^ 4 ∂P :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
            ((hBδ.integrable_norm_pow 4).const_mul _)
            (.of_forall fun ω ↦ by
              dsimp only
              rw [norm_mul, norm_pow, mul_pow, show (‖δ ω‖ ^ 2) ^ 2 = ‖δ ω‖ ^ 4 by ring]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (norm_nonneg _) (hβ_bd ω) 2) (by positivity))
      _ = Bb ^ 2 * ∫ ω, ‖δ ω‖ ^ 4 ∂P := integral_const_mul _ _
      _ ≤ Bb ^ 2 * deltaFourthErr p n K M₄ ‖A‖ z := by gcongr
  -- R₅: `b² n 𝔼[β * δ² * (n⁻¹ Q_j - n⁻¹ q_det)]`
  have hR5 : ‖b ^ 2 * (n : ℂ) *
      (∫ ω, β ω * (δ ω) ^ 2 * (((n : ℂ)⁻¹) * Qj ω - qn) ∂P)‖ ≤
      Bb ^ 3 * (n : ℝ) * √(deltaFourthErr p n K M₄ ‖A‖ z) *
        √(quadTraceErrSq p n M₄ ‖A‖ (‖A‖ ^ powC / z.im) z) := by
    let Qsub : Ω → ℂ := fun ω ↦ ((n : ℂ)⁻¹) * Qj ω - qn
    have hFQ := measurable_and_bound_DC_res hA hW.1.aemeasurable powC hz
    have hBQsub : IsBddMeas P Qsub := by
      have h := aemeasurable_colVec_quadForm_and_bound hA hW hFQ.1 hFQ.2 j
      exact (IsBddMeas.of_le h.1 h.2).sub (IsBddMeas.const P _)
    have hQsub_sq_bd : ∫ ω, ‖Qsub ω‖ ^ 2 ∂P ≤
        quadTraceErrSq p n M₄ ‖A‖ (‖A‖ ^ powC / z.im) z := by
      have h1 := integral_norm_colVec_quadForm_sub_detTrace_sq_le hn hA hW (D * C) j hz
      have heq : (fun ω ↦ ‖Qsub ω‖ ^ 2) = fun ω ↦
          ‖((n : ℂ)⁻¹) * (star (v ω) ⬝ᵥ ((Rj ω * (D * C)) *ᵥ v ω)) -
            ((n : ℂ)⁻¹) * (ofRealMat A * D * (D * C)).trace‖ ^ 2 := funext fun ω ↦ by
        have htr_eq : (ofRealMat A * D * (D * C)).trace = q_det := by
          dsimp only [q_det]
          rw [← Matrix.mul_assoc (ofRealMat A * D) D C,
            show ofRealMat A * D * D * C = ofRealMat A * D * (C * D) by
              rw [ofRealMat_pow_mul_detResolvent_comm (P := P) (A := A) W z powC,
                Matrix.mul_assoc]]
          simp only [Matrix.mul_assoc]
        dsimp only [Qsub, qn, Qj]
        rw [htr_eq, colVec_quadForm_DCRj_eq hA W (W ω) j powC z]
      rw [heq]
      exact h1.trans (quadTraceErrSq_mono_cNorm hM4_nn (norm_nonneg A) (norm_nonneg _) hDC_op hz)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    have hcs := norm_integral_mul_le_sqrt_mul_sqrt hBβδ2.1 hBQsub.1
      (hBβδ2.integrable_norm_pow 2) (hBQsub.integrable_norm_pow 2)
    calc ‖b‖ ^ 2 * (n : ℝ) * ‖∫ ω, β ω * (δ ω) ^ 2 * Qsub ω ∂P‖
        ≤ Bb ^ 2 * (n : ℝ) *
            (√(∫ ω, ‖β ω * (δ ω) ^ 2‖ ^ 2 ∂P) * √(∫ ω, ‖Qsub ω‖ ^ 2 ∂P)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb_norm 2)
            hn_pos.le) hcs (norm_nonneg _) (by positivity)
      _ ≤ Bb ^ 2 * (n : ℝ) * (√(Bb ^ 2 * deltaFourthErr p n K M₄ ‖A‖ z) *
            √(quadTraceErrSq p n M₄ ‖A‖ (‖A‖ ^ powC / z.im) z)) := by gcongr
      _ = Bb ^ 3 * (n : ℝ) * √(deltaFourthErr p n K M₄ ‖A‖ z) *
            √(quadTraceErrSq p n M₄ ‖A‖ (‖A‖ ^ powC / z.im) z) := by
          rw [Real.sqrt_mul (sq_nonneg Bb), Real.sqrt_sq (by positivity)]; ring
  -- R₆: `b³ n (n⁻¹ q_det) 𝔼[β * δ³]`
  have hR6 : ‖b ^ 3 * (n : ℂ) * qn * (∫ ω, β ω * (δ ω) ^ 3 ∂P)‖ ≤
      Bb ^ 4 * (n : ℝ) * qDetBd * √(deltaFourthErr p n K M₄ ‖A‖ z) *
        √(deltaSqErr p n M₄ ‖A‖ z) := by
    have hrew : (fun ω ↦ β ω * (δ ω) ^ 3) = fun ω ↦ (β ω * (δ ω) ^ 2) * δ ω :=
      funext fun ω ↦ by ring
    rw [hrew, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    have hcs := norm_integral_mul_le_sqrt_mul_sqrt hBβδ2.1 hBδ.1
      (hBβδ2.integrable_norm_pow 2) (hBδ.integrable_norm_pow 2)
    calc ‖b‖ ^ 3 * (n : ℝ) * ‖qn‖ * ‖∫ ω, (β ω * (δ ω) ^ 2) * δ ω ∂P‖
        ≤ Bb ^ 3 * (n : ℝ) * qDetBd * (√(∫ ω, ‖β ω * (δ ω) ^ 2‖ ^ 2 ∂P) *
            √(∫ ω, ‖δ ω‖ ^ 2 ∂P)) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) hb_norm 3) hn_pos.le) hqDet_norm
            (norm_nonneg _) (by positivity)) hcs (norm_nonneg _) (by positivity)
      _ ≤ Bb ^ 3 * (n : ℝ) * qDetBd * (√(Bb ^ 2 * deltaFourthErr p n K M₄ ‖A‖ z) *
            √(deltaSqErr p n M₄ ‖A‖ z)) := by gcongr
      _ = Bb ^ 4 * (n : ℝ) * qDetBd * √(deltaFourthErr p n K M₄ ‖A‖ z) *
            √(deltaSqErr p n M₄ ‖A‖ z) := by
          rw [Real.sqrt_mul (sq_nonneg Bb), Real.sqrt_sq (by positivity)]; ring
  -- R₇: `b³ n (n⁻¹ q_det) 𝔼[(g_j - g)²]`
  have hR7 : ‖b ^ 3 * (n : ℂ) * qn * (∫ ω, (gj ω - g) ^ 2 ∂P)‖ ≤
      Bb ^ 3 * qDetBd * (2 * ((‖A‖ / z.im) ^ 2 + varA) / (n : ℝ)) := by
    have hvar := integral_norm_leaveOneOutTrace_sub_integral_sq_le hn hA hW (ofRealMat A) j hz
    have hgj_sq : ∫ ω, ‖gj ω - g‖ ^ 2 ∂P ≤
        2 * ((‖A‖ / z.im) ^ 2 + varA) / (n : ℝ) ^ 2 := by
      have hrew : ∀ ω, ‖gj ω - g‖ ^ 2 = ((n : ℝ) ^ 2)⁻¹ *
          ‖(ofRealMat A * Rj ω).trace - ∫ ω', (ofRealMat A * R ω').trace ∂P‖ ^ 2 := by
        intro ω; dsimp only [gj, g]
        rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
      simp_rw [hrew]; rw [integral_const_mul, ← div_eq_inv_mul]
      refine (div_le_div_of_nonneg_right hvar (by positivity)).trans ?_
      have hnum : 2 * ((‖ofRealMat A‖ / z.im) ^ 2 +
            4 * M₄ * cRat * ‖A‖ ^ 2 * ‖ofRealMat A‖ ^ 2 * Bb ^ 2 *
              (1 + cRat ^ 2 * ‖A‖ ^ 2 * Bb ^ 2 / z.im ^ 2) / z.im ^ 4) ≤
          2 * ((‖A‖ / z.im) ^ 2 + varA) := by
        calc _ ≤ 2 * ((‖A‖ / z.im) ^ 2 +
                4 * M₄ * cRat * ‖A‖ ^ 2 * ‖A‖ ^ 2 * Bb ^ 2 *
                  (1 + cRat ^ 2 * ‖A‖ ^ 2 * Bb ^ 2 / z.im ^ 2) / z.im ^ 4) := by gcongr
          _ = 2 * ((‖A‖ / z.im) ^ 2 + varA) := by dsimp only [varA]; ring
      exact div_le_div_of_nonneg_right hnum (by positivity)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    have hint_le : ‖∫ ω, (gj ω - g) ^ 2 ∂P‖ ≤
        2 * ((‖A‖ / z.im) ^ 2 + varA) / (n : ℝ) ^ 2 := by
      calc ‖∫ ω, (gj ω - g) ^ 2 ∂P‖
          ≤ ∫ ω, ‖(gj ω - g) ^ 2‖ ∂P := norm_integral_le_integral_norm _
        _ = ∫ ω, ‖gj ω - g‖ ^ 2 ∂P := by simp_rw [norm_pow]
        _ ≤ 2 * ((‖A‖ / z.im) ^ 2 + varA) / (n : ℝ) ^ 2 := hgj_sq
    calc ‖b‖ ^ 3 * (n : ℝ) * ‖qn‖ * ‖∫ ω, (gj ω - g) ^ 2 ∂P‖
        ≤ Bb ^ 3 * (n : ℝ) * qDetBd * (2 * ((‖A‖ / z.im) ^ 2 + varA) / (n : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) hb_norm 3) hn_pos.le) hqDet_norm
            (norm_nonneg _) (by positivity)) hint_le (norm_nonneg _) (by positivity)
      _ = Bb ^ 3 * qDetBd * (2 * ((‖A‖ / z.im) ^ 2 + varA) / (n : ℝ)) := by
          field_simp [hn_pos.ne']
  -- Combine R₁..R₇ via the triangle inequality
  refine (norm_sub_le _ _).trans <| add_le_add ?_ hR7
  refine (norm_add_le _ _).trans <| add_le_add ?_ hR6
  refine (norm_sub_le _ _).trans <| add_le_add ?_ hR5
  refine (norm_add_le _ _).trans <| add_le_add ?_ hR4
  refine (norm_add_le _ _).trans <| add_le_add ?_ hR3
  exact (norm_add_le _ _).trans (add_le_add hR1 hR2)

/-- **Finite-sample `O(1)` Bai–Silverstein edge trace expansion**: for every power `powC : ℕ`,
`‖𝔼[tr((ofRealMat A)^powC * (R - D))] - edgeE n hA κBar (-detBeta / z) z powC‖`
is bounded by `edgeTraceErr p n K M₄ ‖A‖ cJ powC z`. -/
theorem norm_integral_trace_sub_edgeE_le {p n : ℕ} (hn : 0 < n) {K M₄ cJ : ℝ} (hcJ : 0 < cJ)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (powC : ℕ) {z : ℂ} (hz : 0 < z.im)
    (hJ : cJ ≤ ‖1 - edgeJ n hA (-detBeta P A W z / z) z‖) :
    let κBar : Fin p → ℝ := fun a ↦
      (n : ℝ)⁻¹ * ∑ j : Fin n, ((∫ ω, W ω a j ^ 4 ∂P) - 3)
    ‖(∫ ω, ((ofRealMat A) ^ powC *
          (anisotropicResolvent A (W ω) z - detResolvent P A W z)).trace ∂P) -
        edgeE n hA κBar (-detBeta P A W z / z) z powC‖ ≤
      edgeTraceErr p n K M₄ ‖A‖ cJ powC z := by
  intro κBar
  by_cases hp : p = 0
  · subst hp
    have hA0 : ‖A‖ = 0 := by rw [Subsingleton.elim A 0, norm_zero]
    rw [hA0, edgeTraceErr_zero_aNorm]
    simp [edgeE_def, edgeT1_def, edgeT2_def, edgeK_def, edgeK0_def, Matrix.trace]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hM4_nn, _⟩ := m4_and_K_nonneg hW hp ⟨0, hn⟩
  set b := detBeta P A W z
  set m := -b / z
  set D := detResolvent P A W z
  set C := (ofRealMat A) ^ powC
  set S := ofRealMat (CFC.sqrt A)
  set Bb := ‖z‖ / z.im
  set cRat := (p : ℝ) / (n : ℝ)
  set bNorm := ‖A‖ ^ (powC + 1) / z.im
  set qDetBd := cRat * ‖A‖ ^ (powC + 1) / z.im ^ 2
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hzm : -z * m = b := by dsimp only [m]; field_simp [hz_ne]
  have hb_norm : ‖b‖ ≤ Bb := (detBeta_spec hA hW.1.aemeasurable hz).2.1
  have hA_op : ‖ofRealMat A‖ ≤ ‖A‖ := l2_opNorm_ofRealMat_le A
  obtain ⟨_, hADC_op, hqDet_norm⟩ := det_opNorm_bounds hA hW.1.aemeasurable powC hz
  have hdet := det_traces_eq_edge hA hW.1.aemeasurable powC hz
  have h1J_ne : 1 - edgeJ n hA m z ≠ 0 := fun h ↦ by
    have : cJ ≤ 0 := by simpa [h] using hJ
    linarith
  -- Helper: leave-one-out replacement + two-resolvent trace bound for any `M₂`
  have htwoRes_loo : ∀ (M₂ : Matrix (Fin p) (Fin p) ℂ) (m2Bd : ℝ),
      0 ≤ m2Bd → ‖M₂‖ ≤ m2Bd →
      ‖(((n : ℂ)⁻¹) * ∑ j : Fin n, ((n : ℂ)⁻¹) *
          ∫ ω, (ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z * M₂ *
            anisotropicLeaveOneOutResolvent A (W ω) j z).trace ∂P) -
        (1 - edgeJ n hA m z)⁻¹ * (((n : ℂ)⁻¹) * (ofRealMat A * D * M₂ * D).trace)‖ ≤
      2 * ‖A‖ * m2Bd / ((n : ℝ) * z.im ^ 2) +
        cJ⁻¹ * twoResErr p n M₄ ‖A‖ m2Bd z := by
    intro M₂ m2Bd _ hM2_op
    let R : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦ anisotropicResolvent A (W ω) z
    set T_full := ((n : ℂ)⁻¹) * ∫ ω, (ofRealMat A * R ω * M₂ * R ω).trace ∂P
    have hloo : ‖(((n : ℂ)⁻¹) * ∑ j : Fin n, ((n : ℂ)⁻¹) *
          ∫ ω, (ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z * M₂ *
            anisotropicLeaveOneOutResolvent A (W ω) j z).trace ∂P) - T_full‖ ≤
        2 * ‖A‖ * m2Bd / ((n : ℝ) * z.im ^ 2) := by
      have havg : T_full = ((n : ℂ)⁻¹) * ∑ _j : Fin n, T_full := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
      conv_lhs => rw [havg, ← mul_sub, ← Finset.sum_sub_distrib]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hcol_bd : ∀ j : Fin n, ‖((n : ℂ)⁻¹) *
            (∫ ω, (ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z * M₂ *
              anisotropicLeaveOneOutResolvent A (W ω) j z).trace ∂P) - T_full‖ ≤
          2 * ‖A‖ * m2Bd / ((n : ℝ) * z.im ^ 2) := fun j ↦ by
        let Rj : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦
          anisotropicLeaveOneOutResolvent A (W ω) j z
        dsimp only [T_full]
        rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
        have hI_R := integrable_trace_mul_twoRes A hW.1.aemeasurable M₂ hz
        have hI_Rj : Integrable (fun ω ↦ (ofRealMat A * Rj ω * M₂ * Rj ω).trace) P := by
          simpa only [Rj, anisotropicLeaveOneOutResolvent_def, Function.comp_apply] using
            integrable_trace_mul_twoRes A
              ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable) M₂ hz
        rw [← integral_sub hI_Rj hI_R]
        have hpt : ∀ ω, ‖(ofRealMat A * Rj ω * M₂ * Rj ω).trace -
            (ofRealMat A * R ω * M₂ * R ω).trace‖ ≤
              2 * ‖A‖ * m2Bd / z.im ^ 2 := fun ω ↦ by
          rw [← Matrix.trace_sub,
            show ofRealMat A * Rj ω * M₂ * Rj ω - ofRealMat A * R ω * M₂ * R ω =
              -(ofRealMat A * (R ω * M₂ * R ω - Rj ω * M₂ * Rj ω)) by noncomm_ring,
            Matrix.trace_neg, norm_neg]
          exact (norm_trace_mul_resolvent_mul_resolvent_sub_leaveOneOut_le A (W ω)
            (ofRealMat A) M₂ j hz).trans (by gcongr)
        have hint_le : ‖∫ ω, ((ofRealMat A * Rj ω * M₂ * Rj ω).trace -
            (ofRealMat A * R ω * M₂ * R ω).trace) ∂P‖ ≤
              2 * ‖A‖ * m2Bd / z.im ^ 2 := by
          simpa [probReal_univ] using norm_integral_le_of_norm_le_const (μ := P) (.of_forall hpt)
        calc (n : ℝ)⁻¹ * ‖∫ ω, ((ofRealMat A * Rj ω * M₂ * Rj ω).trace -
                (ofRealMat A * R ω * M₂ * R ω).trace) ∂P‖
            ≤ (n : ℝ)⁻¹ * (2 * ‖A‖ * m2Bd / z.im ^ 2) := by gcongr
          _ = 2 * ‖A‖ * m2Bd / ((n : ℝ) * z.im ^ 2) := by ring
      refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <|
        Finset.sum_le_sum fun j _ ↦ hcol_bd j) (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    have htwo : ‖T_full - (1 - edgeJ n hA m z)⁻¹ *
          (((n : ℂ)⁻¹) * (ofRealMat A * D * M₂ * D).trace)‖ ≤
        cJ⁻¹ * twoResErr p n M₄ ‖A‖ m2Bd z := by
      have h1 := norm_integral_twoResolventTrace_sub_le hn hA hW M₂ hz
      dsimp only at h1
      rw [hdet.2.2.1] at h1
      have hfac : T_full - (1 - edgeJ n hA m z)⁻¹ *
            (((n : ℂ)⁻¹) * (ofRealMat A * D * M₂ * D).trace) =
          (1 - edgeJ n hA m z)⁻¹ * ((1 - edgeJ n hA m z) * T_full -
            ((n : ℂ)⁻¹) * (ofRealMat A * D * M₂ * D).trace) := by
        field_simp [h1J_ne]
      rw [hfac, norm_mul, norm_inv]
      exact mul_le_mul (inv_anti₀ hcJ hJ)
        (h1.trans (twoResErr_mono_m2Norm hM4_nn (norm_nonneg A) (norm_nonneg M₂) hM2_op hz))
        (norm_nonneg _) (by positivity)
    exact (norm_sub_le_norm_sub_add_norm_sub _ T_full _).trans (add_le_add hloo htwo)
  -- Apply `edgeTrace_split` and combine M₁..M₄ + averaged remainders
  have hsplit := edgeTrace_split hn hA hW powC hz
  dsimp only at hsplit
  rw [hsplit, edgeE_def]
  simp_rw [hzm]
  rw [← hdet.1, ← hdet.2.1, ← hdet.2.2.2]
  set T_DC_loo := ((n : ℂ)⁻¹) * ∑ j : Fin n, ((n : ℂ)⁻¹) *
    ∫ ω, (ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z *
      (ofRealMat A * D * C) * anisotropicLeaveOneOutResolvent A (W ω) j z).trace ∂P
  set T_A_loo := ((n : ℂ)⁻¹) * ∑ j : Fin n, ((n : ℂ)⁻¹) *
    ∫ ω, (ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z *
      ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z).trace ∂P
  set K_avg := ((n : ℂ)⁻¹) * ∑ j : Fin n, ((n : ℂ)⁻¹) * ∑ a : Fin p,
    (((∫ ω, W ω a j ^ 4 ∂P) - 3 : ℝ) : ℂ) *
      ∫ ω, (S * anisotropicLeaveOneOutResolvent A (W ω) j z * S) a a *
        (S * (D * C) * anisotropicLeaveOneOutResolvent A (W ω) j z * S) a a ∂P
  set K0_avg := ((n : ℂ)⁻¹) * ∑ j : Fin n, ((n : ℂ)⁻¹) * ∑ a : Fin p,
    (((∫ ω, W ω a j ^ 4 ∂P) - 3 : ℝ) : ℂ) *
      ∫ ω, (S * anisotropicLeaveOneOutResolvent A (W ω) j z * S) a a *
        (S * anisotropicLeaveOneOutResolvent A (W ω) j z * S) a a ∂P
  set q_avg := ((n : ℂ)⁻¹) * (ofRealMat A * D * C * D).trace
  set T_DC_det := (1 - edgeJ n hA m z)⁻¹ *
    (((n : ℂ)⁻¹) * (ofRealMat A * D * (ofRealMat A * D * C) * D).trace)
  set T_A_det := (1 - edgeJ n hA m z)⁻¹ *
    (((n : ℂ)⁻¹) * (ofRealMat A * D * ofRealMat A * D).trace)
  set Rem : ℂ := ((n : ℂ)⁻¹) * ∑ j : Fin n, edgeTraceRemCol P A W powC j z
  have hM1 : ‖b ^ 2 * (T_DC_loo - T_DC_det)‖ ≤
      Bb ^ 2 * (2 * ‖A‖ * bNorm / ((n : ℝ) * z.im ^ 2) +
        cJ⁻¹ * twoResErr p n M₄ ‖A‖ bNorm z) := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb_norm 2)
      (htwoRes_loo (ofRealMat A * D * C) bNorm (by positivity) hADC_op)
      (norm_nonneg _) (by positivity)
  have hM2 : ‖b ^ 2 * (K_avg - edgeK n hA κBar m z powC)‖ ≤
      Bb ^ 2 * kurtosisErr p n M₄ ‖A‖ (‖A‖ ^ powC / z.im) z := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb_norm 2)
      (norm_avg_kurtosis_sub_edgeK_le hn hA hW powC hz) (norm_nonneg _) (by positivity)
  have hM3 : ‖b ^ 3 * q_avg * (T_A_loo - T_A_det)‖ ≤
      Bb ^ 3 * qDetBd * (2 * ‖A‖ * ‖A‖ / ((n : ℝ) * z.im ^ 2) +
        cJ⁻¹ * twoResErr p n M₄ ‖A‖ ‖A‖ z) := by
    rw [norm_mul, norm_mul, norm_pow]
    exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb_norm 3) hqDet_norm
        (norm_nonneg _) (by positivity))
      (htwoRes_loo (ofRealMat A) ‖A‖ (norm_nonneg A) hA_op) (norm_nonneg _) (by positivity)
  have hM4 : ‖b ^ 3 * q_avg * (K0_avg - edgeK0 n hA κBar m z)‖ ≤
      Bb ^ 3 * qDetBd * kurtosisErr p n M₄ ‖A‖ 1 z := by
    rw [norm_mul, norm_mul, norm_pow]
    exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb_norm 3) hqDet_norm
        (norm_nonneg _) (by positivity))
      (norm_avg_kurtosis_sub_edgeK0_le hn hA hW hz) (norm_nonneg _) (by positivity)
  have hRem : ‖Rem‖ ≤ edgeTraceRemBound p n K M₄ ‖A‖ powC z := by
    dsimp only [Rem]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <|
      Finset.sum_le_sum fun j _ ↦ norm_edgeTrace_rem_col_le hn hp hA hW powC j hz)
      (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hgroup : (b ^ 2 * T_DC_loo + b ^ 2 * K_avg - b ^ 3 * q_avg * T_A_loo -
        b ^ 3 * q_avg * K0_avg + Rem) -
      (b ^ 2 * T_DC_det - b ^ 3 * q_avg * T_A_det + b ^ 2 * edgeK n hA κBar m z powC -
        b ^ 3 * q_avg * edgeK0 n hA κBar m z) =
      b ^ 2 * (T_DC_loo - T_DC_det) + b ^ 2 * (K_avg - edgeK n hA κBar m z powC) -
      b ^ 3 * q_avg * (T_A_loo - T_A_det) - b ^ 3 * q_avg * (K0_avg - edgeK0 n hA κBar m z) +
      Rem := by ring
  change ‖(b ^ 2 * T_DC_loo + b ^ 2 * K_avg - b ^ 3 * q_avg * T_A_loo -
      b ^ 3 * q_avg * K0_avg + Rem) -
    (b ^ 2 * T_DC_det - b ^ 3 * q_avg * T_A_det + b ^ 2 * edgeK n hA κBar m z powC -
      b ^ 3 * q_avg * edgeK0 n hA κBar m z)‖ ≤ _
  rw [hgroup, edgeTraceErr_def]
  dsimp only
  have htri : ‖b ^ 2 * (T_DC_loo - T_DC_det) + b ^ 2 * (K_avg - edgeK n hA κBar m z powC) -
        b ^ 3 * q_avg * (T_A_loo - T_A_det) -
        b ^ 3 * q_avg * (K0_avg - edgeK0 n hA κBar m z) + Rem‖ ≤
      ‖b ^ 2 * (T_DC_loo - T_DC_det)‖ + ‖b ^ 2 * (K_avg - edgeK n hA κBar m z powC)‖ +
      ‖b ^ 3 * q_avg * (T_A_loo - T_A_det)‖ +
      ‖b ^ 3 * q_avg * (K0_avg - edgeK0 n hA κBar m z)‖ + ‖Rem‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    exact norm_add_le _ _
  linarith [htri, hM1, hM2, hM3, hM4, hRem]

end EdgeTraceBounds

end ProbabilityTheory
