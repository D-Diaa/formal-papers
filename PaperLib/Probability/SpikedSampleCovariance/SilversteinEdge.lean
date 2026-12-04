module

public import PaperLib.Probability.SpikedSampleCovariance.EnsembleFoundations
public import PaperLib.Probability.SpikedSampleCovariance.GeneralizedMarchenkoPastur
public import PaperLib.Probability.SpikedSampleCovariance.PhaseTransition

import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# Silverstein–Choi Right Bulk Edge, Spike Transfer Map, and Eigenvalue Sandwich

For a compactly supported Borel probability measure `H` on `[0, ∞)`
(`ProbabilityTheory.IsCompactNonnegProbMeasure`) and aspect ratio `c ≥ 0`, we develop the
Silverstein threshold calculus and prove the Silverstein–Choi (1995) exact right support edge
characterization of `generalizedMarchenkoPasturMeasure c H`, the Silverstein self-composition
identity, the Baik–Silverstein isotropic spike limit, and the bulk-edge sandwich convergence lemma
for Hermitian random matrices.

## Main declarations

- `ProbabilityTheory.silversteinThresholdIntegral`, `ProbabilityTheory.silversteinSpikeThreshold`,
  `ProbabilityTheory.silversteinPsi`, `ProbabilityTheory.generalizedMPBulkEdge`: the Silverstein
  threshold integral `J_{c, H}(x) = c ∫ (t / (t - x))² dH(t)`, critical spike threshold
  `λ*(c, H) = inf {x > u_H | J_{c, H}(x) ≤ 1}`, spike transfer map
  `ψ_{c, H}(x) = x (1 + c ∫ t / (x - t) dH(t))`, and right bulk edge
  `b_{c, H} = inf_{x > λ*(c, H)} ψ_{c, H}(x)`, with complete monotonicity, continuity, strict
  supercriticality, and Dirac specialization APIs.
- `ProbabilityTheory.upperSupportEdge_generalizedMarchenkoPasturMeasure_eq_generalizedMPBulkEdge`:
  Silverstein–Choi (1995) exact right support edge theorem `u_{F_{c, H}} = b_{c, H}` for `c > 0`.
- `ProbabilityTheory.generalizedMPBulkEdge_le_silversteinSpikeThreshold_generalizedMP`: iterated
  threshold dominance `b_{c₁, H} ≤ λ*(c₂, F_{c₁, H})`.
- `ProbabilityTheory.silversteinPsi_generalizedMarchenkoPasturMeasure_self`: Silverstein
  self-composition identity `ψ_{c, F_{c, H}}(ψ_{c, H}(x)) = ψ_{c, H}(x)² / x` for
  `x > λ*(c, H)`.
- `ProbabilityTheory.isotropicSpikeSampleLimit`,
  `ProbabilityTheory.isotropicSpikeSampleLimit_eq_mul_bbpTopEigenvalue`: closed-form
  Baik–Silverstein isotropic spike sample limit and its equivalence with `σ² · bbpTopEigenvalue`.
- `ProbabilityTheory.HasLimitingSpectralDistributionInProb.tendstoInMeasure_nthEigenvalue_of_ge`:
  fixed-index bulk-edge sandwich convergence in probability for Hermitian random matrices.
- `ProbabilityTheory.generalizedMarchenkoPasturMeasure_one_dirac_one_singleton`,
  `ProbabilityTheory.cdf_generalizedMarchenkoPasturMeasure_one_dirac_one_half_lt_one`:
  atomlessness and strict sub-unit CDF bound at `1 / 2` for `F_{1, δ₁}`.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace ProbabilityTheory

/-! ### Silverstein threshold integral and critical spike threshold -/

section SilversteinThreshold

/-- Silverstein threshold integral `J_{c, H}(x) = c ∫ (t / (t - x))² dH(t)`. -/
noncomputable def silversteinThresholdIntegral (c : ℝ) (H : Measure ℝ) (x : ℝ) : ℝ :=
  c * ∫ t : ℝ, (t / (t - x)) ^ 2 ∂H

/-- Definitional formula for `silversteinThresholdIntegral`. -/
theorem silversteinThresholdIntegral_def (c : ℝ) (H : Measure ℝ) (x : ℝ) :
    silversteinThresholdIntegral c H x = c * ∫ t : ℝ, (t / (t - x)) ^ 2 ∂H := (rfl)

/-- At `c = 0`, `silversteinThresholdIntegral 0 H x = 0`. -/
@[simp, grind =]
theorem silversteinThresholdIntegral_zero_left (H : Measure ℝ) (x : ℝ) :
    silversteinThresholdIntegral 0 H x = 0 := by rw [silversteinThresholdIntegral_def, zero_mul]

/-- For `0 ≤ c`, `silversteinThresholdIntegral c H x` is nonnegative. -/
theorem silversteinThresholdIntegral_nonneg {c : ℝ} (hc : 0 ≤ c) (H : Measure ℝ) (x : ℝ) :
    0 ≤ silversteinThresholdIntegral c H x :=
  mul_nonneg hc (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Above `upperSupportEdge H`, the threshold integrand `t ↦ (t / (t - x))²` is `H`-integrable. -/
theorem integrable_silversteinThresholdKernel {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    {x : ℝ} (hx : upperSupportEdge H < x) :
    Integrable (fun t : ℝ ↦ (t / (t - x)) ^ 2) H :=
  hH.integrable_of_continuousOn <|
    (continuousOn_id.div (continuousOn_id.sub continuousOn_const) fun _ ht ↦
      sub_ne_zero.mpr (ht.2.trans_lt hx).ne).pow 2

/-- Evaluation of `silversteinThresholdIntegral` at a Dirac measure `Measure.dirac σSq`. -/
@[simp, grind =]
theorem silversteinThresholdIntegral_dirac (c σSq x : ℝ) :
    silversteinThresholdIntegral c (Measure.dirac σSq) x = c * (σSq / (σSq - x)) ^ 2 := by
  rw [silversteinThresholdIntegral_def, integral_dirac]

/-- At `Measure.dirac 0`, `silversteinThresholdIntegral` vanishes identically. -/
theorem silversteinThresholdIntegral_dirac_zero (c x : ℝ) :
    silversteinThresholdIntegral c (Measure.dirac 0) x = 0 := by simp

private theorem div_sub_sq_eq (t x : ℝ) : (t / (t - x)) ^ 2 = (t / (x - t)) ^ 2 := by
  rw [div_pow, div_pow, show (t - x) ^ 2 = (x - t) ^ 2 by ring]

private theorem silversteinThresholdIntegral_eq_sub {c : ℝ} {H : Measure ℝ} {x : ℝ} :
    silversteinThresholdIntegral c H x = c * ∫ t : ℝ, (t / (x - t)) ^ 2 ∂H := by
  rw [silversteinThresholdIntegral_def]
  congr 1; exact integral_congr_ae (ae_of_all _ fun t ↦ div_sub_sq_eq t x)

/-- For `0 ≤ c`, `silversteinThresholdIntegral c H` is antitone on `(upperSupportEdge H, ∞)`. -/
theorem antitoneOn_silversteinThresholdIntegral {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    {c : ℝ} (hc : 0 ≤ c) :
    AntitoneOn (silversteinThresholdIntegral c H) (Ioi (upperSupportEdge H)) := by
  intro x₁ hx₁ x₂ hx₂ hle
  rw [silversteinThresholdIntegral_def, silversteinThresholdIntegral_def]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae (integrable_silversteinThresholdKernel hH hx₂)
    (integrable_silversteinThresholdKernel hH hx₁) ?_) hc
  filter_upwards [hH.ae_mem_Icc_upperSupportEdge] with t ⟨ht0, htu⟩
  rw [div_sub_sq_eq t x₁, div_sub_sq_eq t x₂]
  have h1 : 0 < x₁ - t := sub_pos.mpr (htu.trans_lt hx₁)
  exact pow_le_pow_left₀ (div_nonneg ht0 (by linarith))
    (div_le_div_of_nonneg_left ht0 h1 (by linarith)) 2

/-- For `0 < c` and `0 < upperSupportEdge H`, `silversteinThresholdIntegral c H` is strictly
antitone on `(upperSupportEdge H, ∞)`. -/
theorem strictAntiOn_silversteinThresholdIntegral {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) (hu : 0 < upperSupportEdge H) {c : ℝ} (hc : 0 < c) :
    StrictAntiOn (silversteinThresholdIntegral c H) (Ioi (upperSupportEdge H)) := by
  have := hH.isProbabilityMeasure
  intro x₁ hx₁ x₂ hx₂ hlt
  have hx₁' : upperSupportEdge H < x₁ := hx₁
  have hx₂' : upperSupportEdge H < x₂ := hx₂
  rw [silversteinThresholdIntegral_def, silversteinThresholdIntegral_def]
  refine mul_lt_mul_of_pos_left ?_ hc
  have hint1 := integrable_silversteinThresholdKernel hH hx₁'
  have hint2 := integrable_silversteinThresholdKernel hH hx₂'
  rw [← sub_pos, ← integral_sub hint1 hint2]
  let u := upperSupportEdge H
  let S : Set ℝ := Ioo (u / 2) (u + 1)
  have hS_pos : 0 < H.real S := ENNReal.toReal_pos
    ((Measure.mem_support_iff_forall u).mp hH.mem_support_upperSupportEdge S
      (isOpen_Ioo.mem_nhds ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩)).ne'
    (measure_ne_top H S)
  let δ : ℝ := (u / 2) ^ 2 * ((x₂ - x₁) * (x₁ + x₂ - 2 * u)) / (x₁ ^ 2 * x₂ ^ 2)
  have hδ_pos : 0 < δ := by
    have hx₁_pos : 0 < x₁ := hu.trans hx₁'; have hx₂_pos : 0 < x₂ := hu.trans hx₂'
    have : 0 < x₁ + x₂ - 2 * u := by dsimp [u]; linarith
    have : 0 < x₂ - x₁ := sub_pos.mpr hlt
    dsimp [δ]; positivity
  have hind_eq : ∫ t : ℝ, S.indicator (fun _ : ℝ ↦ δ) t ∂H = H.real S * δ := by
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul]
  have hle : ∫ t : ℝ, S.indicator (fun _ : ℝ ↦ δ) t ∂H ≤
      ∫ t : ℝ, ((t / (t - x₁)) ^ 2 - (t / (t - x₂)) ^ 2) ∂H := by
    refine integral_mono_ae ((integrable_const δ).indicator measurableSet_Ioo) (hint1.sub hint2) ?_
    filter_upwards [hH.ae_mem_Icc_upperSupportEdge] with t ⟨ht0, htu⟩
    have h1 : 0 < x₁ - t := sub_pos.mpr (htu.trans_lt hx₁')
    have h2 : 0 < x₂ - t := sub_pos.mpr (htu.trans_lt hx₂')
    have hdiff_eq : (t / (t - x₁)) ^ 2 - (t / (t - x₂)) ^ 2 =
        t ^ 2 * ((x₂ - x₁) * (x₁ + x₂ - 2 * t)) / ((x₁ - t) ^ 2 * (x₂ - t) ^ 2) := by
      field_simp [show t - x₁ ≠ 0 by linarith, show t - x₂ ≠ 0 by linarith, h1.ne', h2.ne']; ring
    by_cases htS : t ∈ S
    · rw [indicator_of_mem htS, hdiff_eq]
      have hnum : (u / 2) ^ 2 * ((x₂ - x₁) * (x₁ + x₂ - 2 * u)) ≤
          t ^ 2 * ((x₂ - x₁) * (x₁ + x₂ - 2 * t)) :=
        mul_le_mul (pow_le_pow_left₀ (by dsimp [u]; positivity) htS.1.le 2)
          (mul_le_mul_of_nonneg_left (by dsimp [u]; linarith) (sub_nonneg.mpr hlt.le))
          (mul_nonneg (sub_nonneg.mpr hlt.le) (by dsimp [u]; linarith)) (sq_nonneg t)
      have hden : (x₁ - t) ^ 2 * (x₂ - t) ^ 2 ≤ x₁ ^ 2 * x₂ ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ h1.le (by linarith) 2)
          (pow_le_pow_left₀ h2.le (by linarith) 2) (sq_nonneg _) (sq_nonneg _)
      exact div_le_div₀ (mul_nonneg (sq_nonneg t) (mul_nonneg (sub_nonneg.mpr hlt.le)
        (by linarith))) hnum (mul_pos (sq_pos_of_pos h1) (sq_pos_of_pos h2)) hden
    · rw [indicator_of_notMem htS, hdiff_eq]
      exact div_nonneg (mul_nonneg (sq_nonneg t) (mul_nonneg (sub_nonneg.mpr hlt.le)
        (by linarith))) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith [mul_pos hS_pos hδ_pos]

/-- For `0 ≤ c` and any `x > upperSupportEdge H * (1 + √c)`, the threshold integral satisfies
`silversteinThresholdIntegral c H x < 1`. -/
theorem silversteinThresholdIntegral_lt_one_of_large {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {c : ℝ} (hc : 0 ≤ c) {x : ℝ}
    (hx : upperSupportEdge H * (1 + Real.sqrt c) < x) :
    silversteinThresholdIntegral c H x < 1 := by
  have := hH.isProbabilityMeasure
  have hu : 0 ≤ upperSupportEdge H := hH.upperSupportEdge_nonneg
  have hux : upperSupportEdge H < x := by linarith [mul_nonneg hu (Real.sqrt_nonneg c)]
  rw [silversteinThresholdIntegral_eq_sub]
  have hgap : 0 < x - upperSupportEdge H := sub_pos.mpr hux
  have hint : Integrable (fun t : ℝ ↦ (t / (x - t)) ^ 2) H :=
    (integrable_silversteinThresholdKernel hH hux).congr <| ae_of_all _ fun t ↦ div_sub_sq_eq t x
  have hle :
      ∫ t : ℝ, (t / (x - t)) ^ 2 ∂H ≤ (upperSupportEdge H / (x - upperSupportEdge H)) ^ 2 := by
    simpa [probReal_univ] using integral_mono_ae hint (integrable_const _) <|
      hH.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦
        pow_le_pow_left₀ (div_nonneg ht.1 (sub_pos.mpr (ht.2.trans_lt hux)).le)
          (div_le_div₀ hu ht.2 hgap (by linarith [ht.2])) 2
  rw [div_pow] at hle
  refine ((mul_le_mul_of_nonneg_left hle hc).trans_eq (mul_div_assoc ..).symm).trans_lt ?_
  rw [div_lt_one (sq_pos_of_pos hgap),
    ← show (upperSupportEdge H * Real.sqrt c) ^ 2 = c * upperSupportEdge H ^ 2 by
      rw [mul_pow, Real.sq_sqrt hc, mul_comm]]
  exact pow_lt_pow_left₀ (by linarith) (mul_nonneg hu (Real.sqrt_nonneg c)) two_ne_zero

/-- Silverstein critical spike threshold
`λ*(c, H) = sInf {x : ℝ | upperSupportEdge H < x ∧ silversteinThresholdIntegral c H x ≤ 1}`. -/
noncomputable def silversteinSpikeThreshold (c : ℝ) (H : Measure ℝ) : ℝ :=
  sInf {x : ℝ | upperSupportEdge H < x ∧ silversteinThresholdIntegral c H x ≤ 1}

/-- Definitional formula for `silversteinSpikeThreshold`. -/
theorem silversteinSpikeThreshold_def (c : ℝ) (H : Measure ℝ) :
    silversteinSpikeThreshold c H =
      sInf {x : ℝ | upperSupportEdge H < x ∧ silversteinThresholdIntegral c H x ≤ 1} := (rfl)

/-- At `c = 0`, `silversteinSpikeThreshold 0 H = upperSupportEdge H`. -/
@[simp, grind =]
theorem silversteinSpikeThreshold_zero_left (H : Measure ℝ) :
    silversteinSpikeThreshold 0 H = upperSupportEdge H := by
  rw [silversteinSpikeThreshold_def,
    show {x : ℝ | upperSupportEdge H < x ∧ silversteinThresholdIntegral 0 H x ≤ 1} =
      Ioi (upperSupportEdge H) by ext x; simp, csInf_Ioi]

private theorem silversteinSpikeThreshold_set_nonempty {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) (c : ℝ) :
    {x : ℝ | upperSupportEdge H < x ∧ silversteinThresholdIntegral c H x ≤ 1}.Nonempty := by
  rcases le_or_gt 0 c with hc | hc
  · exact ⟨upperSupportEdge H * (1 + Real.sqrt c) + 1,
      by linarith [mul_nonneg hH.upperSupportEdge_nonneg (Real.sqrt_nonneg c)],
      (silversteinThresholdIntegral_lt_one_of_large hH hc (by linarith)).le⟩
  · exact ⟨upperSupportEdge H + 1, by linarith,
      (mul_nonpos_of_nonpos_of_nonneg hc.le (integral_nonneg fun _ ↦ sq_nonneg _)).trans
        zero_le_one⟩

/-- For every `IsCompactNonnegProbMeasure H` and `c : ℝ`,
`upperSupportEdge H ≤ silversteinSpikeThreshold c H`. -/
theorem upperSupportEdge_le_silversteinSpikeThreshold {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) (c : ℝ) :
    upperSupportEdge H ≤ silversteinSpikeThreshold c H :=
  le_csInf (silversteinSpikeThreshold_set_nonempty hH c) fun _ hx ↦ hx.1.le

/-- Upper bound `silversteinSpikeThreshold c H ≤ upperSupportEdge H * (1 + √c)` for `0 ≤ c`. -/
theorem silversteinSpikeThreshold_le_mul_one_add_sqrt {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {c : ℝ} (hc : 0 ≤ c) :
    silversteinSpikeThreshold c H ≤ upperSupportEdge H * (1 + Real.sqrt c) := by
  rw [silversteinSpikeThreshold_def]
  refine le_of_forall_pos_le_add fun ε hε ↦ csInf_le ⟨upperSupportEdge H, fun _ hx ↦ hx.1.le⟩ ?_
  exact ⟨by linarith [mul_nonneg hH.upperSupportEdge_nonneg (Real.sqrt_nonneg c)],
    (silversteinThresholdIntegral_lt_one_of_large hH hc (by linarith)).le⟩

/-- Strictly above the Silverstein threshold (`silversteinSpikeThreshold c H < x`), the threshold
integral satisfies `silversteinThresholdIntegral c H x < 1`. -/
theorem silversteinThresholdIntegral_lt_one_of_gt_spikeThreshold {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {c : ℝ} (hc : 0 ≤ c) {x : ℝ}
    (hx : silversteinSpikeThreshold c H < x) :
    silversteinThresholdIntegral c H x < 1 := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · rcases hH.upperSupportEdge_nonneg.eq_or_lt with hu0 | hu_pos
    · rw [silversteinThresholdIntegral_def]
      have hzero : ∫ t : ℝ, (t / (t - x)) ^ 2 ∂H = 0 := integral_eq_zero_of_ae <|
        hH.ae_mem_Icc_upperSupportEdge.mono fun t ⟨ht0, htu⟩ ↦ by simp [show t = 0 by linarith]
      rw [hzero, mul_zero]; exact zero_lt_one
    · rw [silversteinSpikeThreshold_def] at hx
      obtain ⟨x₁, ⟨hx₁_gt, hJ₁⟩, hx₁_lt⟩ :=
        exists_lt_of_csInf_lt (silversteinSpikeThreshold_set_nonempty hH c) hx
      exact (strictAntiOn_silversteinThresholdIntegral hH hu_pos hc_pos hx₁_gt
        (hx₁_gt.trans hx₁_lt) hx₁_lt).trans_le hJ₁

/-- At `Measure.dirac 0`, `silversteinSpikeThreshold c (Measure.dirac 0) = 0`. -/
@[simp, grind =]
theorem silversteinSpikeThreshold_dirac_zero (c : ℝ) :
    silversteinSpikeThreshold c (Measure.dirac 0) = 0 := by
  rw [silversteinSpikeThreshold_def,
    show {x : ℝ | upperSupportEdge (Measure.dirac (0 : ℝ)) < x ∧
      silversteinThresholdIntegral c (Measure.dirac 0) x ≤ 1} = Ioi 0 by ext x; simp, csInf_Ioi]

/-- Closed-form Dirac evaluation `silversteinSpikeThreshold c (Measure.dirac σSq) = σSq * (1 + √c)`
for `0 ≤ c` and `0 ≤ σSq`. -/
theorem silversteinSpikeThreshold_dirac {c σSq : ℝ} (hc : 0 ≤ c) (hσ : 0 ≤ σSq) :
    silversteinSpikeThreshold c (Measure.dirac σSq) = σSq * (1 + Real.sqrt c) := by
  have hH := isCompactNonnegProbMeasure_dirac hσ
  refine le_antisymm
    (by simpa only [upperSupportEdge_dirac] using
      silversteinSpikeThreshold_le_mul_one_add_sqrt hH hc)
    (le_csInf (silversteinSpikeThreshold_set_nonempty hH c) fun x ⟨hx_gt, hJ⟩ ↦ ?_)
  rw [upperSupportEdge_dirac] at hx_gt
  rw [silversteinThresholdIntegral_dirac, div_sub_sq_eq, div_pow, ← mul_div_assoc,
    div_le_one (sq_pos_of_pos (sub_pos.mpr hx_gt))] at hJ
  have hsq : (σSq * Real.sqrt c) ^ 2 ≤ (x - σSq) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc, mul_comm]; exact hJ
  linarith [le_of_sq_le_sq hsq (sub_nonneg.mpr hx_gt.le)]

end SilversteinThreshold

/-! ### Silverstein spike transfer map and generalized Marchenko–Pastur bulk edge -/

section SilversteinPsiAndBulkEdge

/-- Silverstein spike transfer map `ψ_{c, H}(x) = x (1 + c ∫ t / (x - t) dH(t))`. -/
noncomputable def silversteinPsi (c : ℝ) (H : Measure ℝ) (x : ℝ) : ℝ :=
  x * (1 + c * ∫ t : ℝ, t / (x - t) ∂H)

/-- Definitional formula for `silversteinPsi`. -/
theorem silversteinPsi_def (c : ℝ) (H : Measure ℝ) (x : ℝ) :
    silversteinPsi c H x = x * (1 + c * ∫ t : ℝ, t / (x - t) ∂H) := (rfl)

/-- At `c = 0`, `silversteinPsi 0 H x = x`. -/
@[simp, grind =]
theorem silversteinPsi_zero_left (H : Measure ℝ) (x : ℝ) :
    silversteinPsi 0 H x = x := by rw [silversteinPsi_def, zero_mul, add_zero, mul_one]

/-- Evaluation of `silversteinPsi` at a Dirac measure `Measure.dirac σSq`. -/
@[simp, grind =]
theorem silversteinPsi_dirac (c σSq x : ℝ) :
    silversteinPsi c (Measure.dirac σSq) x = x * (1 + c * σSq / (x - σSq)) := by
  rw [silversteinPsi_def, integral_dirac, mul_div_assoc]

/-- At `Measure.dirac 0`, `silversteinPsi c (Measure.dirac 0) x = x`. -/
theorem silversteinPsi_dirac_zero (c x : ℝ) :
    silversteinPsi c (Measure.dirac 0) x = x := by simp

/-- Above `upperSupportEdge H`, the transfer integrand `t ↦ t / (x - t)` is `H`-integrable. -/
theorem integrable_silversteinPsiKernel {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    {x : ℝ} (hx : upperSupportEdge H < x) :
    Integrable (fun t : ℝ ↦ t / (x - t)) H :=
  hH.integrable_of_continuousOn <|
    continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun _ ht ↦
      sub_ne_zero.mpr (ht.2.trans_lt hx).ne'

/-- `silversteinPsi c H` is continuous on `(upperSupportEdge H, ∞)`. -/
theorem continuousOn_silversteinPsi {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H) (c : ℝ) :
    ContinuousOn (silversteinPsi c H) (Ioi (upperSupportEdge H)) := by
  have := hH.isProbabilityMeasure
  intro x₀ hx₀
  have hx₀' : upperSupportEdge H < x₀ := hx₀
  have hcont_int : ContinuousAt (fun x : ℝ ↦ ∫ t : ℝ, t / (x - t) ∂H) x₀ := by
    let δ : ℝ := (x₀ - upperSupportEdge H) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hx₀')
    refine continuousAt_of_dominated (F := fun x t : ℝ ↦ t / (x - t))
      (bound := fun _ ↦ upperSupportEdge H / δ) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [Ioo_mem_nhds (show x₀ - δ < x₀ by linarith)
        (show x₀ < x₀ + δ by linarith)] with x hx
      exact (integrable_silversteinPsiKernel hH
        (by dsimp [δ] at hx; linarith [hx.1])).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhds (show x₀ - δ < x₀ by linarith)
        (show x₀ < x₀ + δ by linarith)] with x hx
      filter_upwards [hH.ae_mem_Icc_upperSupportEdge] with t ⟨ht0, htu⟩
      have hxt : δ ≤ x - t := by dsimp [δ] at hx ⊢; linarith [hx.1]
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht0 (hδ.trans_le hxt).le)]
      exact div_le_div₀ hH.upperSupportEdge_nonneg htu hδ hxt
    · filter_upwards [hH.ae_mem_Icc_upperSupportEdge] with t ⟨_, htu⟩
      exact continuousAt_const.div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.mpr (htu.trans_lt hx₀').ne')
  exact (continuousAt_id.mul (continuousAt_const.add
    (continuousAt_const.mul hcont_int))).continuousWithinAt

/-- Exact difference formula for the Silverstein spike transfer map above `upperSupportEdge H`:
`ψ_{c, H}(x₂) - ψ_{c, H}(x₁) = (x₂ - x₁) (1 - c ∫ t² / ((x₁ - t)(x₂ - t)) dH(t))`. -/
theorem silversteinPsi_sub_eq {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H) (c : ℝ)
    {x₁ x₂ : ℝ} (hx₁ : upperSupportEdge H < x₁) (hx₂ : upperSupportEdge H < x₂) :
    silversteinPsi c H x₂ - silversteinPsi c H x₁ =
      (x₂ - x₁) * (1 - c * ∫ t : ℝ, t ^ 2 / ((x₁ - t) * (x₂ - t)) ∂H) := by
  have hint_diff : x₂ * ∫ t : ℝ, t / (x₂ - t) ∂H - x₁ * ∫ t : ℝ, t / (x₁ - t) ∂H =
      -(x₂ - x₁) * ∫ t : ℝ, t ^ 2 / ((x₁ - t) * (x₂ - t)) ∂H := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((integrable_silversteinPsiKernel hH hx₂).const_mul x₂)
        ((integrable_silversteinPsiKernel hH hx₁).const_mul x₁), ← integral_const_mul]
    refine integral_congr_ae <| hH.ae_mem_Icc_upperSupportEdge.mono fun t ⟨_, htu⟩ ↦ ?_
    field_simp [sub_ne_zero.mpr (htu.trans_lt hx₁).ne', sub_ne_zero.mpr (htu.trans_lt hx₂).ne']
    ring
  rw [silversteinPsi_def, silversteinPsi_def]; linear_combination c * hint_diff

private theorem silversteinPsi_lt_of_threshold_sum_lt_two {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {c : ℝ} (hc : 0 ≤ c) {x₁ x₂ : ℝ}
    (hx₁ : upperSupportEdge H < x₁) (hx₂ : upperSupportEdge H < x₂) (hlt : x₁ < x₂)
    (hsum : silversteinThresholdIntegral c H x₁ + silversteinThresholdIntegral c H x₂ < 2) :
    silversteinPsi c H x₁ < silversteinPsi c H x₂ := by
  rw [← sub_pos, silversteinPsi_sub_eq hH c hx₁ hx₂]
  refine mul_pos (sub_pos.mpr hlt) (sub_pos.mpr ?_)
  have h1 := integrable_silversteinThresholdKernel hH hx₁
  have h2 := integrable_silversteinThresholdKernel hH hx₂
  have hprod : Integrable (fun t : ℝ ↦ t ^ 2 / ((x₁ - t) * (x₂ - t))) H :=
    hH.integrable_of_continuousOn <| (continuousOn_id.pow 2).div
      ((continuousOn_const.sub continuousOn_id).mul (continuousOn_const.sub continuousOn_id))
      fun _ ht ↦ mul_ne_zero (sub_ne_zero.mpr (ht.2.trans_lt hx₁).ne')
        (sub_ne_zero.mpr (ht.2.trans_lt hx₂).ne')
  have hle : ∫ t : ℝ, t ^ 2 / ((x₁ - t) * (x₂ - t)) ∂H ≤
      ((∫ t : ℝ, (t / (t - x₁)) ^ 2 ∂H) + ∫ t : ℝ, (t / (t - x₂)) ^ 2 ∂H) / 2 := by
    rw [← integral_add h1 h2, ← integral_div]
    refine integral_mono_ae hprod ((h1.add h2).div_const 2) ?_
    filter_upwards [hH.ae_mem_Icc_upperSupportEdge] with t ⟨_, htu⟩
    rw [div_sub_sq_eq t x₁, div_sub_sq_eq t x₂,
      show t ^ 2 / ((x₁ - t) * (x₂ - t)) = (t / (x₁ - t)) * (t / (x₂ - t)) by
        field_simp [sub_ne_zero.mpr (htu.trans_lt hx₁).ne',
          sub_ne_zero.mpr (htu.trans_lt hx₂).ne']]
    nlinarith [sq_nonneg (t / (x₁ - t) - t / (x₂ - t))]
  rw [silversteinThresholdIntegral_def, silversteinThresholdIntegral_def] at hsum
  linarith [mul_le_mul_of_nonneg_left hle hc]

/-- For `0 ≤ c`, `silversteinPsi c H` is strictly increasing on
`(silversteinSpikeThreshold c H, ∞)`. -/
theorem strictMonoOn_silversteinPsi_Ioi_spikeThreshold {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {c : ℝ} (hc : 0 ≤ c) :
    StrictMonoOn (silversteinPsi c H) (Ioi (silversteinSpikeThreshold c H)) := fun _ hx₁ _ hx₂ hlt ↦
  let hth := upperSupportEdge_le_silversteinSpikeThreshold hH c
  silversteinPsi_lt_of_threshold_sum_lt_two hH hc (hth.trans_lt hx₁) (hth.trans_lt hx₂) hlt
    (by linarith [silversteinThresholdIntegral_lt_one_of_gt_spikeThreshold hH hc hx₁,
      silversteinThresholdIntegral_lt_one_of_gt_spikeThreshold hH hc hx₂])

/-- For `0 ≤ c` and `silversteinSpikeThreshold c H < x`, `0 < silversteinPsi c H x`. -/
theorem silversteinPsi_pos_of_gt_spikeThreshold {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    {c : ℝ} (hc : 0 ≤ c) {x : ℝ} (hx : silversteinSpikeThreshold c H < x) :
    0 < silversteinPsi c H x := by
  have hux := (upperSupportEdge_le_silversteinSpikeThreshold hH c).trans_lt hx
  rw [silversteinPsi_def]
  refine mul_pos (hH.upperSupportEdge_nonneg.trans_lt hux) ?_
  have hint_nn : 0 ≤ ∫ t : ℝ, t / (x - t) ∂H := integral_nonneg_of_ae <|
    hH.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦
      div_nonneg ht.1 (sub_pos.mpr (ht.2.trans_lt hux)).le
  linarith [mul_nonneg hc hint_nn]

/-- Right bulk edge `b_{c, H} = sInf (silversteinPsi c H '' Ioi (silversteinSpikeThreshold c H))`
of the generalized Marchenko–Pastur distribution. -/
noncomputable def generalizedMPBulkEdge (c : ℝ) (H : Measure ℝ) : ℝ :=
  sInf (silversteinPsi c H '' Ioi (silversteinSpikeThreshold c H))

/-- Definitional formula for `generalizedMPBulkEdge`. -/
theorem generalizedMPBulkEdge_def (c : ℝ) (H : Measure ℝ) :
    generalizedMPBulkEdge c H =
      sInf (silversteinPsi c H '' Ioi (silversteinSpikeThreshold c H)) := (rfl)

/-- For `0 < c` and `silversteinSpikeThreshold c H < x`, the upper support edge of
`generalizedMarchenkoPasturMeasure c H` is strictly less than `silversteinPsi c H x`. -/
theorem upperSupportEdge_generalizedMarchenkoPasturMeasure_lt_silversteinPsi {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {c : ℝ} (hc : 0 < c) {x : ℝ}
    (hx : silversteinSpikeThreshold c H < x) :
    upperSupportEdge (generalizedMarchenkoPasturMeasure c H) < silversteinPsi c H x := by
  let x₁ : ℝ := (silversteinSpikeThreshold c H + x) / 2
  have hx₁_gt : silversteinSpikeThreshold c H < x₁ := by dsimp [x₁]; linarith
  have hux₁ := (upperSupportEdge_le_silversteinSpikeThreshold hH c).trans_lt hx₁_gt
  have hJ₁ : c * ∫ t : ℝ, (t / (x₁ - t)) ^ 2 ∂H < 1 := by
    rw [← silversteinThresholdIntegral_eq_sub]
    exact silversteinThresholdIntegral_lt_one_of_gt_spikeThreshold hH hc.le hx₁_gt
  exact (upperSupportEdge_generalizedMarchenkoPasturMeasure_le_of_threshold_lt_one hc hH hux₁
    hJ₁).trans_lt (strictMonoOn_silversteinPsi_Ioi_spikeThreshold hH hc.le hx₁_gt hx
    (by dsimp [x₁]; linarith))

/-- For `0 < c`, `upperSupportEdge (generalizedMarchenkoPasturMeasure c H) ≤
generalizedMPBulkEdge c H`. -/
theorem upperSupportEdge_le_generalizedMPBulkEdge {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {c : ℝ} (hc : 0 < c) :
    upperSupportEdge (generalizedMarchenkoPasturMeasure c H) ≤ generalizedMPBulkEdge c H := by
  refine le_csInf ⟨_, silversteinSpikeThreshold c H + 1, by simp, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (upperSupportEdge_generalizedMarchenkoPasturMeasure_lt_silversteinPsi hH hc hx).le

/-- Strict supercritical separation: for `0 ≤ c` and `silversteinSpikeThreshold c H < x`,
`generalizedMPBulkEdge c H < silversteinPsi c H x`. -/
theorem generalizedMPBulkEdge_lt_silversteinPsi {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {c : ℝ} (hc : 0 ≤ c) {x : ℝ}
    (hx : silversteinSpikeThreshold c H < x) :
    generalizedMPBulkEdge c H < silversteinPsi c H x := by
  let x₁ : ℝ := (silversteinSpikeThreshold c H + x) / 2
  have hx₁_gt : silversteinSpikeThreshold c H < x₁ := by dsimp [x₁]; linarith
  refine lt_of_le_of_lt (csInf_le ⟨0, fun _ ⟨w, hw, h⟩ ↦
    h ▸ (silversteinPsi_pos_of_gt_spikeThreshold hH hc hw).le⟩ ⟨x₁, hx₁_gt, rfl⟩)
    (strictMonoOn_silversteinPsi_Ioi_spikeThreshold hH hc hx₁_gt hx (by dsimp [x₁]; linarith))

/-- For `0 ≤ c`, `generalizedMPBulkEdge c H` is nonnegative. -/
theorem generalizedMPBulkEdge_nonneg {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H) {c : ℝ}
    (hc : 0 ≤ c) : 0 ≤ generalizedMPBulkEdge c H := by
  refine le_csInf ⟨_, silversteinSpikeThreshold c H + 1, by simp, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  exact (silversteinPsi_pos_of_gt_spikeThreshold hH hc hw).le

/-- At `Measure.dirac 0`, `generalizedMPBulkEdge c (Measure.dirac 0) = 0`. -/
@[simp, grind =]
theorem generalizedMPBulkEdge_dirac_zero (c : ℝ) :
    generalizedMPBulkEdge c (Measure.dirac 0) = 0 := by
  rw [generalizedMPBulkEdge_def, silversteinSpikeThreshold_dirac_zero,
    show silversteinPsi c (Measure.dirac 0) '' Ioi 0 = Ioi 0 by ext y; simp, csInf_Ioi]

/-- Closed-form Dirac evaluation `generalizedMPBulkEdge c (Measure.dirac σSq) =
σSq * marchenkoPasturUpperEdge c` for `0 ≤ c` and `0 ≤ σSq`. -/
theorem generalizedMPBulkEdge_dirac {c σSq : ℝ} (hc : 0 ≤ c) (hσ : 0 ≤ σSq) :
    generalizedMPBulkEdge c (Measure.dirac σSq) = σSq * marchenkoPasturUpperEdge c := by
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · simp
  · rcases hc.eq_or_lt with rfl | hc_pos
    · rw [generalizedMPBulkEdge_def, silversteinSpikeThreshold_zero_left, upperSupportEdge_dirac,
        marchenkoPasturUpperEdge_zero, mul_one,
        show silversteinPsi 0 (Measure.dirac σSq) '' Ioi σSq = Ioi σSq by ext y; simp, csInf_Ioi]
    · have hH := isCompactNonnegProbMeasure_dirac hσ_pos.le
      set t₀ : ℝ := σSq * (1 + Real.sqrt c)
      have hth : silversteinSpikeThreshold c (Measure.dirac σSq) = t₀ :=
        silversteinSpikeThreshold_dirac hc_pos.le hσ_pos.le
      have ht₀_gt : σSq < t₀ := by dsimp [t₀]; nlinarith [Real.sqrt_pos.mpr hc_pos]
      have hval : silversteinPsi c (Measure.dirac σSq) t₀ = σSq * marchenkoPasturUpperEdge c := by
        rw [silversteinPsi_dirac, marchenkoPasturUpperEdge_eq_of_nonneg hc_pos.le,
          show t₀ - σSq = σSq * Real.sqrt c by dsimp [t₀]; ring]
        field_simp [hσ_pos.ne', (Real.sqrt_pos.mpr hc_pos).ne']
        dsimp [t₀]; linear_combination -σSq * Real.sq_sqrt hc_pos.le
      refine le_antisymm ?_ ?_
      · rw [← hval, generalizedMPBulkEdge_def, hth]
        have hcont := (continuousOn_silversteinPsi hH c).continuousAt
          (isOpen_Ioi.mem_nhds (by rwa [upperSupportEdge_dirac]))
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
        have hcs : sInf (silversteinPsi c (Measure.dirac σSq) '' Ioi t₀) ≤
            silversteinPsi c (Measure.dirac σSq) (t₀ + δ / 2) :=
          csInf_le ⟨0, fun _ ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸
            (silversteinPsi_pos_of_gt_spikeThreshold hH hc_pos.le (by rwa [hth])).le⟩
            ⟨t₀ + δ / 2, by simp [half_pos hδ_pos], rfl⟩
        have hd := hδ (x := t₀ + δ / 2) (by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
          exact half_lt_self hδ_pos)
        rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
      · rw [generalizedMPBulkEdge_def, hth]
        refine le_csInf ⟨_, t₀ + 1, by simp, rfl⟩ fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ ?_
        have hx_gt : σSq < x := ht₀_gt.trans hx
        rw [silversteinPsi_dirac, marchenkoPasturUpperEdge_eq_of_nonneg hc_pos.le]
        have hdiff : x * (1 + c * σSq / (x - σSq)) - σSq * (1 + 2 * Real.sqrt c + c) =
            (x - t₀) ^ 2 / (x - σSq) := by
          field_simp [(sub_pos.mpr hx_gt).ne']; dsimp [t₀]
          linear_combination -(σSq ^ 2 * Real.sq_sqrt hc_pos.le)
        linarith [div_nonneg (sq_nonneg (x - t₀)) (sub_pos.mpr hx_gt).le]

/-- Closed-form bulk-edge evaluation `generalizedMPBulkEdge 1 (Measure.dirac 1) = 4`. -/
theorem generalizedMPBulkEdge_one_dirac_one :
    generalizedMPBulkEdge 1 (Measure.dirac 1) = 4 := by
  rw [generalizedMPBulkEdge_dirac zero_le_one zero_le_one, marchenkoPasturUpperEdge_def]; norm_num

end SilversteinPsiAndBulkEdge

/-! ### Silverstein–Choi (1995) exact right support edge and self-composition -/

section SilversteinChoiRightEdge

private lemma upperSupportEdge_companion_le {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {c : ℝ} (hc : 0 < c) :
    upperSupportEdge (generalizedCompanionMPMeasure c H) ≤
      upperSupportEdge (generalizedMarchenkoPasturMeasure c H) := by
  let μ := generalizedMarchenkoPasturMeasure c H
  have hμ := isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hc hH
  have := hμ.isProbabilityMeasure
  let μb := generalizedCompanionMPMeasure c H
  have hμb := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc.le hH
  have := hμb.isProbabilityMeasure
  rw [upperSupportEdge_def]
  refine csSup_le hμb.support_nonempty fun w hw ↦ ?_
  suffices hsub : μb.support ⊆ Icc 0 (upperSupportEdge μ) from (hsub hw).2
  refine support_subset_Icc_of_measure_Ioo_eq_zero ?_ ?_
  · intro a b _ hb0
    exact measure_mono_null (show Ioo a b ⊆ μb.supportᶜ from
      fun x hx hsupp ↦ by
        have hx0 : 0 ≤ x := hμb.support_subset_Ici hsupp
        linarith [hx.2])
      Measure.measure_compl_support
  · intro a b hua hab
    have ha_pos : 0 < a := lt_of_le_of_lt hμ.upperSupportEdge_nonneg hua
    let δ : ℝ := a - upperSupportEdge μ
    have hδ : 0 < δ := sub_pos.mpr hua
    refine measure_Ioo_eq_zero_of_im_resolventTransform_le_mul hab
      ⟨c * δ⁻¹ ^ 2 + |c - 1| / a ^ 2, by positivity, fun η ⟨hη_pos, _⟩ u ⟨hau, _⟩ ↦ ?_⟩
    have hz_im : 0 < (((u : ℂ) + (η : ℂ) * I)).im := by simp [hη_pos]
    rw [resolventTransform_generalizedCompanionMPMeasure_eq_add_div hc hH hz_im,
      add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    have him_μ : |(resolventTransform μ ((u : ℂ) + (η : ℂ) * I)).im| ≤ δ⁻¹ ^ 2 * η := by
      rw [MeasureTheory.im_resolventTransform]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ div_nonneg hη_pos.le (by positivity))]
      have hint : Integrable (fun x : ℝ ↦ η / ((x - u) ^ 2 + η ^ 2)) μ :=
        hμ.integrable_of_continuousOn <| continuousOn_const.div
          (((continuousOn_id.sub continuousOn_const).pow 2).add continuousOn_const)
          fun _ _ ↦ by positivity
      calc ∫ x : ℝ, η / ((x - u) ^ 2 + η ^ 2) ∂μ ≤ ∫ _ : ℝ, δ⁻¹ ^ 2 * η ∂μ := by
            refine integral_mono_ae hint (integrable_const _) ?_
            filter_upwards [hμ.ae_mem_Icc_upperSupportEdge] with t ⟨_, htu⟩
            have hlb : δ ^ 2 ≤ (t - u) ^ 2 + η ^ 2 := by
              have h1 : δ ≤ u - t := by dsimp [δ]; linarith
              nlinarith [pow_le_pow_left₀ hδ.le h1 2, sq_nonneg η,
                show (u - t) ^ 2 = (t - u) ^ 2 by ring]
            exact (div_le_div_of_nonneg_left hη_pos.le (sq_pos_of_pos hδ) hlb).trans_eq
              (by rw [div_eq_mul_inv, inv_pow, mul_comm])
        _ = δ⁻¹ ^ 2 * η := by simp
    have him_div : |(((c : ℂ) - 1) / ((u : ℂ) + (η : ℂ) * I)).im| ≤ |c - 1| / a ^ 2 * η := by
      rw [show (c : ℂ) - 1 = ((c - 1 : ℝ) : ℂ) by push_cast; rfl, div_eq_mul_inv, mul_im,
        ofReal_re, ofReal_im, zero_mul, add_zero, abs_mul, Complex.inv_im, abs_div, abs_neg,
        add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
        add_zero, zero_add, abs_of_pos hη_pos, abs_of_nonneg (Complex.normSq_nonneg _)]
      have hlb : a ^ 2 ≤ Complex.normSq ((u : ℂ) + (η : ℂ) * I) := by
        rw [Complex.normSq_apply]; simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
          I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add, ← sq]
        linarith [pow_le_pow_left₀ ha_pos.le hau 2, sq_nonneg η]
      calc |c - 1| * (η / Complex.normSq ((u : ℂ) + (η : ℂ) * I))
          ≤ |c - 1| * (η / a ^ 2) := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hη_pos.le (sq_pos_of_pos ha_pos) hlb) (abs_nonneg _)
        _ = |c - 1| / a ^ 2 * η := by ring
    calc |c * (resolventTransform μ ((u : ℂ) + (η : ℂ) * I)).im +
          (((c : ℂ) - 1) / ((u : ℂ) + (η : ℂ) * I)).im|
        ≤ c * |(resolventTransform μ ((u : ℂ) + (η : ℂ) * I)).im| +
            |(((c : ℂ) - 1) / ((u : ℂ) + (η : ℂ) * I)).im| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos hc])
      _ ≤ c * (δ⁻¹ ^ 2 * η) + |c - 1| / a ^ 2 * η :=
          add_le_add (mul_le_mul_of_nonneg_left him_μ hc.le) him_div
      _ = (c * δ⁻¹ ^ 2 + |c - 1| / a ^ 2) * η := by ring

private noncomputable def companionNegInvStieltjes (μb : Measure ℝ) (w : ℝ) : ℝ :=
  -(∫ s : ℝ, (s - w)⁻¹ ∂μb)⁻¹

private lemma x_lipschitz_on_Icc {μb : Measure ℝ} (hμb : IsCompactNonnegProbMeasure μb)
    {a b : ℝ} (hua : upperSupportEdge μb < a) (hab : a < b) :
    (∀ w ∈ Icc a b,
      (∫ s : ℝ, (s - w)⁻¹ ∂μb) < 0 ∧ 0 < companionNegInvStieltjes μb w) ∧
    ContinuousOn (companionNegInvStieltjes μb) (Icc a b) ∧
    StrictMonoOn (companionNegInvStieltjes μb) (Icc a b) ∧
    0 < b ^ 2 / (a - upperSupportEdge μb) ^ 2 ∧
    (∀ w₁ ∈ Icc a b, ∀ w₂ ∈ Icc a b, w₁ ≤ w₂ →
      companionNegInvStieltjes μb w₂ - companionNegInvStieltjes μb w₁ ≤
        (b ^ 2 / (a - upperSupportEdge μb) ^ 2) * (w₂ - w₁)) := by
  let m : ℝ → ℝ := fun w ↦ ∫ s : ℝ, (s - w)⁻¹ ∂μb
  let x : ℝ → ℝ := companionNegInvStieltjes μb
  let δ : ℝ := a - upperSupportEdge μb
  let L : ℝ := b ^ 2 / δ ^ 2
  have := hμb.isProbabilityMeasure
  have hδ : 0 < δ := sub_pos.mpr hua
  have ha_pos : 0 < a := lt_of_le_of_lt hμb.upperSupportEdge_nonneg hua
  have hb_pos : 0 < b := ha_pos.trans hab
  have hL_pos : 0 < L := by positivity
  have hint : ∀ w ∈ Icc a b, Integrable (fun s : ℝ ↦ (s - w)⁻¹) μb := fun w hw ↦
    hμb.integrable_of_continuousOn (ContinuousOn.inv₀
      (continuousOn_id.sub continuousOn_const) fun _ hs ↦ by linarith [hs.2, hw.1])
  have hm_ub : ∀ w ∈ Icc a b, m w ≤ -w⁻¹ := fun w hw ↦ by
    calc m w ≤ ∫ _ : ℝ, -w⁻¹ ∂μb := integral_mono_ae (hint w hw) (integrable_const _) <|
          hμb.ae_mem_Icc_upperSupportEdge.mono fun s ⟨hs0, hsu⟩ ↦ by
            dsimp only
            rw [show (s - w)⁻¹ = -(w - s)⁻¹ by rw [← neg_sub w s, inv_neg], neg_le_neg_iff]
            exact inv_anti₀ (by linarith [hw.1]) (by linarith)
      _ = -w⁻¹ := by simp
  have hm_neg : ∀ w ∈ Icc a b, m w < 0 := fun w hw ↦ by
    linarith [hm_ub w hw, inv_pos.mpr (lt_of_lt_of_le ha_pos hw.1)]
  have hm_diff : ∀ w₁ ∈ Icc a b, ∀ w₂ ∈ Icc a b, w₁ ≤ w₂ →
      (w₂ - w₁) / b ^ 2 ≤ m w₂ - m w₁ ∧ m w₂ - m w₁ ≤ δ⁻¹ ^ 2 * (w₂ - w₁) := by
    intro w₁ hw₁ w₂ hw₂ hw12
    rw [show m w₂ - m w₁ = ∫ s : ℝ, ((s - w₂)⁻¹ - (s - w₁)⁻¹) ∂μb from
      (integral_sub (hint w₂ hw₂) (hint w₁ hw₁)).symm]
    refine ⟨?_, ?_⟩
    · calc (w₂ - w₁) / b ^ 2 = ∫ _ : ℝ, (w₂ - w₁) / b ^ 2 ∂μb := by simp
        _ ≤ _ := integral_mono_ae (integrable_const _) ((hint w₂ hw₂).sub (hint w₁ hw₁)) <|
            hμb.ae_mem_Icc_upperSupportEdge.mono fun s ⟨hs0, hsu⟩ ↦ by
              dsimp only [Pi.sub_apply]
              have h1 : 0 < w₁ - s := by linarith [hw₁.1]
              have h2 : 0 < w₂ - s := by linarith [hw₂.1]
              rw [show (s - w₂)⁻¹ - (s - w₁)⁻¹ = (w₂ - w₁) / ((w₁ - s) * (w₂ - s)) by
                rw [← neg_sub w₂ s, inv_neg, ← neg_sub w₁ s, inv_neg, sub_neg_eq_add]
                field_simp [h1.ne', h2.ne']; ring]
              exact div_le_div_of_nonneg_left (sub_nonneg.mpr hw12) (mul_pos h1 h2)
                ((mul_le_mul (by linarith [hw₁.2]) (by linarith [hw₂.2]) h2.le hb_pos.le).trans_eq
                  (sq b).symm)
    · calc _ ≤ ∫ _ : ℝ, δ⁻¹ ^ 2 * (w₂ - w₁) ∂μb :=
            integral_mono_ae ((hint w₂ hw₂).sub (hint w₁ hw₁)) (integrable_const _) <|
              hμb.ae_mem_Icc_upperSupportEdge.mono fun s ⟨_, hsu⟩ ↦ by
                dsimp only [Pi.sub_apply]
                have h1 : δ ≤ w₁ - s := by dsimp [δ]; linarith [hw₁.1]
                have h2 : δ ≤ w₂ - s := by dsimp [δ]; linarith [hw₂.1]
                rw [show (s - w₂)⁻¹ - (s - w₁)⁻¹ = (w₂ - w₁) / ((w₁ - s) * (w₂ - s)) by
                  rw [← neg_sub w₂ s, inv_neg, ← neg_sub w₁ s, inv_neg, sub_neg_eq_add]
                  field_simp [(hδ.trans_le h1).ne', (hδ.trans_le h2).ne']; ring,
                  div_eq_mul_inv, mul_comm, mul_inv]
                simpa [sq] using mul_le_mul_of_nonneg_right
                  (mul_le_mul (inv_anti₀ hδ h1) (inv_anti₀ hδ h2)
                    (inv_nonneg.mpr (hδ.trans_le h2).le) (inv_nonneg.mpr hδ.le))
                  (sub_nonneg.mpr hw12)
        _ = δ⁻¹ ^ 2 * (w₂ - w₁) := by simp
  have hlip : ∀ w₁ ∈ Icc a b, ∀ w₂ ∈ Icc a b, w₁ ≤ w₂ →
      (w₂ - w₁) / b ^ 2 / (m w₁ * m w₂) ≤ x w₂ - x w₁ ∧ x w₂ - x w₁ ≤ L * (w₂ - w₁) := by
    intro w₁ hw₁ w₂ hw₂ hw12
    have hm1 := hm_neg w₁ hw₁; have hm2 := hm_neg w₂ hw₂
    have halg : x w₂ - x w₁ = (m w₂ - m w₁) / (m w₁ * m w₂) := by
      change -(m w₂)⁻¹ - -(m w₁)⁻¹ = _
      field_simp [hm1.ne, hm2.ne]; ring
    rw [halg]
    obtain ⟨hd_lb, hd_le⟩ := hm_diff w₁ hw₁ w₂ hw₂ hw12
    have hprod_pos : 0 < m w₁ * m w₂ := mul_pos_of_neg_of_neg hm1 hm2
    have hprod_lb : (b ^ 2)⁻¹ ≤ m w₁ * m w₂ := by
      have hb1 : b⁻¹ ≤ -m w₁ :=
        (inv_anti₀ (lt_of_lt_of_le ha_pos hw₁.1) hw₁.2).trans (by linarith [hm_ub w₁ hw₁])
      have hb2 : b⁻¹ ≤ -m w₂ :=
        (inv_anti₀ (lt_of_lt_of_le ha_pos hw₂.1) hw₂.2).trans (by linarith [hm_ub w₂ hw₂])
      calc (b ^ 2)⁻¹ = b⁻¹ * b⁻¹ := by rw [← inv_pow, sq]
        _ ≤ (-m w₁) * (-m w₂) :=
            mul_le_mul hb1 hb2 (inv_nonneg.mpr hb_pos.le) (neg_nonneg.mpr hm1.le)
        _ = m w₁ * m w₂ := neg_mul_neg _ _
    refine ⟨div_le_div_of_nonneg_right hd_lb hprod_pos.le, ?_⟩
    calc (m w₂ - m w₁) / (m w₁ * m w₂)
        ≤ (δ⁻¹ ^ 2 * (w₂ - w₁)) / (b ^ 2)⁻¹ :=
          (div_le_div_of_nonneg_left
            ((div_nonneg (sub_nonneg.mpr hw12) (sq_nonneg b)).trans hd_lb)
            (by positivity) hprod_lb).trans (div_le_div_of_nonneg_right hd_le (by positivity))
      _ = L * (w₂ - w₁) := by dsimp [L]; field_simp [hδ.ne', hb_pos.ne']
  have hsmono : StrictMonoOn x (Icc a b) := fun w₁ hw₁ w₂ hw₂ hw12 ↦ by
    have hpos : 0 < (w₂ - w₁) / b ^ 2 / (m w₁ * m w₂) :=
      div_pos (div_pos (sub_pos.mpr hw12) (sq_pos_of_pos hb_pos))
        (mul_pos_of_neg_of_neg (hm_neg w₁ hw₁) (hm_neg w₂ hw₂))
    linarith [(hlip w₁ hw₁ w₂ hw₂ hw12.le).1]
  have hcont : ContinuousOn x (Icc a b) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨L, hL_pos.le⟩)
      fun w₁ hw₁ w₂ hw₂ ↦ ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total w₁ w₂ with hle | hle
    · rw [abs_sub_comm (x w₁), abs_of_nonneg (sub_nonneg.mpr (hsmono.monotoneOn hw₁ hw₂ hle)),
        abs_sub_comm w₁, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact (hlip w₁ hw₁ w₂ hw₂ hle).2
    · rw [abs_of_nonneg (sub_nonneg.mpr (hsmono.monotoneOn hw₂ hw₁ hle)),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact (hlip w₂ hw₂ w₁ hw₁ hle).2
  exact ⟨fun w hw ↦ ⟨hm_neg w hw, neg_pos.mpr (inv_lt_zero.mpr (hm_neg w hw))⟩,
    hcont, hsmono, hL_pos, fun w₁ hw₁ w₂ hw₂ hw12 ↦ (hlip w₁ hw₁ w₂ hw₂ hw12).2⟩

private lemma lintegral_inv_sq_lipschitz_top {a b : ℝ} (hab : a < b)
    {x : ℝ → ℝ} (hcont : ContinuousOn x (Icc a b))
    (hmono : MonotoneOn x (Icc a b)) {L : ℝ} (hL_pos : 0 < L)
    (hlip : ∀ w₁ ∈ Icc a b, ∀ w₂ ∈ Icc a b, w₁ ≤ w₂ → x w₂ - x w₁ ≤ L * (w₂ - w₁))
    {t : ℝ} (ht_gt : x a < t) (ht_lt : t < x b) :
    ∫⁻ w in Icc a b, (ENNReal.ofReal ((x w - t) ^ 2))⁻¹ = ⊤ := by
  obtain ⟨ws, hws_mem, hx_ws⟩ := intermediate_value_Icc hab.le hcont ⟨ht_gt.le, ht_lt.le⟩
  have hws_gt_a : a < ws := lt_of_le_of_ne hws_mem.1 fun h ↦ by subst h; linarith
  by_contra hne_top
  let V : ℝ := (∫⁻ w in Icc a b, (ENNReal.ofReal ((x w - t) ^ 2))⁻¹).toReal
  let δ : ℝ := min (ws - a) ((L ^ 2 * (V + 1))⁻¹)
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hws_gt_a) (by positivity)
  have hsub : Icc (ws - δ) ws ⊆ Icc a b := fun _ ⟨hw1, hw2⟩ ↦
    ⟨by linarith [min_le_left (ws - a) ((L ^ 2 * (V + 1))⁻¹)], hw2.trans hws_mem.2⟩
  have hlb : ENNReal.ofReal ((L ^ 2 * δ)⁻¹) ≤
      ∫⁻ w in Icc a b, (ENNReal.ofReal ((x w - t) ^ 2))⁻¹ := by
    calc ENNReal.ofReal ((L ^ 2 * δ)⁻¹)
        = ENNReal.ofReal ((L ^ 2 * δ ^ 2)⁻¹) * ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hL_pos.ne', hδ_pos.ne']
      _ = ∫⁻ _ in Icc (ws - δ) ws, ENNReal.ofReal ((L ^ 2 * δ ^ 2)⁻¹) := by
          rw [setLIntegral_const, Real.volume_Icc, sub_sub_cancel]
      _ ≤ ∫⁻ w in Icc (ws - δ) ws, (ENNReal.ofReal ((x w - t) ^ 2))⁻¹ := by
          refine setLIntegral_mono' measurableSet_Icc fun w hw ↦ ?_
          have h1 : x w ≤ t := hx_ws ▸ hmono (hsub hw) hws_mem hw.2
          have h2 : t - x w ≤ L * δ := (show t - x w = x ws - x w by rw [hx_ws]).trans_le <|
            (hlip w (hsub hw) ws hws_mem hw.2).trans
              (mul_le_mul_of_nonneg_left (by linarith [hw.1]) hL_pos.le)
          rw [ENNReal.ofReal_inv_of_pos (by positivity)]
          exact ENNReal.inv_le_inv.mpr <| ENNReal.ofReal_le_ofReal <| by
            rw [show (x w - t) ^ 2 = (t - x w) ^ 2 by ring, ← mul_pow]
            exact pow_le_pow_left₀ (by linarith) h2 2
      _ ≤ _ := lintegral_mono_set hsub
  have hle_raw := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hne_top).mpr hlb
  rw [ENNReal.toReal_ofReal (by positivity)] at hle_raw
  have hmul : L ^ 2 * δ ≤ (V + 1)⁻¹ :=
    (mul_le_mul_of_nonneg_left (min_le_right (ws - a) ((L ^ 2 * (V + 1))⁻¹))
      (sq_nonneg L)).trans_eq (by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hL_pos.ne'), one_mul])
  have hinv := inv_anti₀ (by positivity) hmul; rw [inv_inv] at hinv
  linarith

private noncomputable def verticalStep (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private lemma verticalStep_pos (n : ℕ) : 0 < verticalStep n := by dsimp [verticalStep]; positivity

private lemma tendsto_verticalStep_zero : Tendsto verticalStep atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_resolventTransform_vertical {μ : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) {w : ℝ} (hw : upperSupportEdge μ < w) :
    Tendsto (fun n : ℕ ↦ resolventTransform μ ((w : ℂ) + (verticalStep n : ℂ) * I))
      atTop (𝓝 ((∫ s : ℝ, (s - w)⁻¹ ∂μ : ℝ) : ℂ)) := by
  have := hμ.isProbabilityMeasure
  have hnotMem : (w : ℂ) ∉ algebraMap ℝ ℂ '' μ.support := by
    rintro ⟨s, hs, hsw⟩
    have hEq : s = w := ofReal_injective hsw
    linarith [(hμ.support_subset_Icc_upperSupportEdge hs).2]
  have hz : Tendsto (fun n : ℕ ↦ (w : ℂ) + (verticalStep n : ℂ) * I) atTop (𝓝 (w : ℂ)) := by
    simpa using (tendsto_const_nhds (x := (w : ℂ))).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_verticalStep_zero).mul
        (tendsto_const_nhds (x := I)))
  have hval : resolventTransform μ (w : ℂ) = ((∫ s : ℝ, (s - w)⁻¹ ∂μ : ℝ) : ℂ) := by
    have hint : Integrable (fun s : ℝ ↦ (s - w)⁻¹) μ :=
      hμ.integrable_of_continuousOn (ContinuousOn.inv₀
        (continuousOn_id.sub continuousOn_const) fun _ hs ↦ by linarith [hs.2])
    rw [resolventTransform_apply]
    conv_rhs => rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint]
    exact integral_congr_ae (ae_of_all _ fun s ↦ by simp [resolvent, Ring.inverse_eq_inv'])
  rw [← hval]
  exact (hasDerivAt_resolventTransform (w : ℂ) hnotMem).continuousAt.tendsto.comp hz

private lemma tendsto_generalizedCompanionMPStieltjes_vertical {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {c : ℝ} (hc : 0 < c) {w : ℝ}
    (hw : upperSupportEdge (generalizedCompanionMPMeasure c H) < w) :
    Tendsto (fun n : ℕ ↦ generalizedCompanionMPStieltjes c H ((w : ℂ) + (verticalStep n : ℂ) * I))
      atTop (𝓝 ((∫ s : ℝ, (s - w)⁻¹ ∂generalizedCompanionMPMeasure c H : ℝ) : ℂ)) :=
  (tendsto_resolventTransform_vertical
    (isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc.le hH) hw).congr fun n ↦
    resolventTransform_generalizedCompanionMPMeasure hc.le hH (by simp [verticalStep_pos n])

private lemma uhp_inv_normSq_le_one {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.im) :
    ∫⁻ t : ℝ, ENNReal.ofReal (c * t ^ 2) *
      (ENNReal.ofReal (Complex.normSq (-(generalizedCompanionMPStieltjes c H z)⁻¹ - (t : ℂ))))⁻¹
      ∂H ≤ 1 := by
  let m := generalizedCompanionMPStieltjes c H z
  have := hH.isProbabilityMeasure
  have hm_im : 0 < m.im := im_generalizedCompanionMPStieltjes_pos hc.le hH hz
  have hm_ne : m ≠ 0 := fun h0 ↦ by simp [h0] at hm_im
  have hns_pos : 0 < Complex.normSq m := Complex.normSq_pos.mpr hm_ne
  have him_lhs : (-m⁻¹).im = m.im / Complex.normSq m := by rw [neg_im, inv_im, neg_div, neg_neg]
  have hint : Integrable (fun t : ℝ ↦ (t : ℂ) / (1 + (t : ℂ) * m)) H :=
    hH.integrable_of_continuousOn <| Complex.continuous_ofReal.continuousOn.div
      (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
      fun t _ h0 ↦ by
        have him0 := congrArg Complex.im h0
        simp only [add_im, one_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_add,
          zero_im] at him0
        rcases mul_eq_zero.mp him0 with ht0 | hm0
        · simp [ht0] at h0
        · linarith
  have him_int : ((∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H)).im =
      -m.im * ∫ t : ℝ, t ^ 2 / Complex.normSq (1 + (t : ℂ) * m) ∂H := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [Complex.imCLM_apply, div_eq_mul_inv, mul_im, ofReal_re, ofReal_im, zero_mul,
      add_zero, inv_im, add_im, one_im, zero_add]; ring
  have him_eq := congrArg Complex.im (neg_inv_generalizedCompanionMPStieltjes_eq hc.le hH hz)
  rw [him_lhs, sub_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, him_int] at him_eq
  have hreal_le : ∫ t : ℝ, c * t ^ 2 / Complex.normSq (-m⁻¹ - (t : ℂ)) ∂H ≤ 1 := by
    have heq_int : (∫ t : ℝ, c * t ^ 2 / Complex.normSq (-m⁻¹ - (t : ℂ)) ∂H) =
        Complex.normSq m * (c * ∫ t : ℝ, t ^ 2 / Complex.normSq (1 + (t : ℂ) * m) ∂H) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only
      rw [show 1 + (t : ℂ) * m = -m * (-m⁻¹ - (t : ℂ)) by field_simp [hm_ne]; ring,
        map_mul, Complex.normSq_neg]
      field_simp [hns_pos.ne']
    rw [heq_int]
    have h2 : c * (∫ t : ℝ, t ^ 2 / Complex.normSq (1 + (t : ℂ) * m) ∂H) ≤ (Complex.normSq m)⁻¹ :=
      le_of_mul_le_mul_left (by rw [← div_eq_mul_inv]; linarith) hm_im
    exact (mul_le_mul_of_nonneg_left h2 hns_pos.le).trans_eq (mul_inv_cancel₀ hns_pos.ne')
  have hden_pos : ∀ t : ℝ, 0 < Complex.normSq (-m⁻¹ - (t : ℂ)) := fun t ↦ by
    rw [Complex.normSq_pos, sub_ne_zero]; intro h0
    have him0 := congrArg Complex.im h0; rw [him_lhs, ofReal_im] at him0
    linarith [div_pos hm_im hns_pos]
  have hint_f : Integrable (fun t : ℝ ↦ c * t ^ 2 / Complex.normSq (-m⁻¹ - (t : ℂ))) H :=
    hH.integrable_of_continuousOn <| (continuousOn_const.mul (continuousOn_id.pow 2)).div
      (Complex.continuous_normSq.comp_continuousOn
        (continuousOn_const.sub Complex.continuous_ofReal.continuousOn))
      fun t _ ↦ (hden_pos t).ne'
  have hcongr : (∫⁻ t : ℝ, ENNReal.ofReal (c * t ^ 2) *
      (ENNReal.ofReal (Complex.normSq (-m⁻¹ - (t : ℂ))))⁻¹ ∂H) =
      ∫⁻ t : ℝ, ENNReal.ofReal (c * t ^ 2 / Complex.normSq (-m⁻¹ - (t : ℂ))) ∂H :=
    lintegral_congr fun t ↦ by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity : 0 ≤ c * t ^ 2),
        ENNReal.ofReal_inv_of_pos (hden_pos t)]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_f
    (ae_of_all _ fun _ ↦ div_nonneg (by positivity) (Complex.normSq_nonneg _))]
  simpa using ENNReal.ofReal_le_ofReal hreal_le

private lemma lintegral_boundary_bound_one {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {c : ℝ} (hc : 0 < c) {w : ℝ}
    (hw : upperSupportEdge (generalizedCompanionMPMeasure c H) < w)
    (hm₀_neg : (∫ s : ℝ, (s - w)⁻¹ ∂generalizedCompanionMPMeasure c H) < 0) :
    ∫⁻ t : ℝ, ENNReal.ofReal (c * t ^ 2) *
      (ENNReal.ofReal ((companionNegInvStieltjes (generalizedCompanionMPMeasure c H) w - t) ^ 2))⁻¹
      ∂H ≤ 1 := by
  let m₀ : ℝ := ∫ s : ℝ, (s - w)⁻¹ ∂generalizedCompanionMPMeasure c H
  set x₀ : ℝ := companionNegInvStieltjes (generalizedCompanionMPMeasure c H) w
  let mseq : ℕ → ℂ :=
    fun n ↦ generalizedCompanionMPStieltjes c H ((w : ℂ) + (verticalStep n : ℂ) * I)
  have hxseq_lim : Tendsto (fun n ↦ -(mseq n)⁻¹) atTop (𝓝 (x₀ : ℂ)) := by
    rw [show (x₀ : ℂ) = -(m₀ : ℂ)⁻¹ by dsimp [x₀, companionNegInvStieltjes, m₀]; push_cast; rfl]
    exact ((tendsto_generalizedCompanionMPStieltjes_vertical hH hc hw).inv₀
      (ofReal_ne_zero.mpr hm₀_neg.ne)).neg
  let fn : ℕ → ℝ → ℝ≥0∞ := fun n t ↦
    ENNReal.ofReal (c * t ^ 2) * (ENNReal.ofReal (Complex.normSq (-(mseq n)⁻¹ - (t : ℂ))))⁻¹
  have hpt : ∀ t : ℝ, Tendsto (fun n ↦ fn n t) atTop
      (𝓝 (ENNReal.ofReal (c * t ^ 2) * (ENNReal.ofReal ((x₀ - t) ^ 2))⁻¹)) := fun t ↦ by
    have hns : Tendsto (fun n ↦ Complex.normSq (-(mseq n)⁻¹ - (t : ℂ))) atTop
        (𝓝 ((x₀ - t) ^ 2)) := by
      have h1 := Complex.continuous_normSq.continuousAt.tendsto.comp
        (hxseq_lim.sub (tendsto_const_nhds (x := (t : ℂ))))
      rwa [show Complex.normSq ((x₀ : ℂ) - (t : ℂ)) = (x₀ - t) ^ 2 by
        rw [show (x₀ : ℂ) - (t : ℂ) = ((x₀ - t : ℝ) : ℂ) by push_cast; rfl,
          Complex.normSq_ofReal, sq]] at h1
    exact ENNReal.Tendsto.const_mul
      (continuous_inv.continuousAt.tendsto.comp (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        hns)) (Or.inr ENNReal.ofReal_ne_top)
  simp_rw [fun t ↦ (hpt t).liminf_eq.symm]
  exact (lintegral_liminf_le fun n ↦ by fun_prop).trans <|
    liminf_le_of_frequently_le' <| Frequently.of_forall fun n ↦
      uhp_inv_normSq_le_one hH hc (by simp [verticalStep_pos n])

private lemma tonelli_no_crossing {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    {c : ℝ} (hc : 0 < c) {a b : ℝ} (hab : a < b)
    {x : ℝ → ℝ} (hx_pos : ∀ w ∈ Icc a b, 0 < x w) (hcont : ContinuousOn x (Icc a b))
    (hfub_bnd : ∀ w ∈ Icc a b,
      ∫⁻ t : ℝ, ENNReal.ofReal (c * t ^ 2) * (ENNReal.ofReal ((x w - t) ^ 2))⁻¹ ∂H ≤ 1)
    (hsing : ∀ t : ℝ, x a < t → t < x b →
      ∫⁻ w in Icc a b, (ENNReal.ofReal ((x w - t) ^ 2))⁻¹ = ⊤) :
    H (Ioo (x a) (x b)) = 0 := by
  have := hH.isProbabilityMeasure
  let x_ext : ℝ → ℝ := fun w ↦ x (max a (min b w))
  have hx_ext_eq : ∀ w ∈ Icc a b, x_ext w = x w := fun w ⟨hw1, hw2⟩ ↦ by
    simp [x_ext, min_eq_right hw2, max_eq_right hw1]
  have hx_ext_cont : Continuous x_ext :=
    hcont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun _ ↦ ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  let F : ℝ → ℝ → ℝ≥0∞ := fun w t ↦
    ENNReal.ofReal (c * t ^ 2) * (ENNReal.ofReal ((x_ext w - t) ^ 2))⁻¹
  have hF_meas : Measurable (Function.uncurry F) := by
    change Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (c * p.2 ^ 2) * (ENNReal.ofReal ((x_ext p.1 - p.2) ^ 2))⁻¹
    fun_prop
  let ν : Measure ℝ := volume.restrict (Icc a b)
  have hfin : (∫⁻ t : ℝ, ∫⁻ w : ℝ, F w t ∂ν ∂H) ≤ ENNReal.ofReal (b - a) := by
    rw [← lintegral_lintegral_swap (μ := ν) (ν := H) hF_meas.aemeasurable]
    calc (∫⁻ w : ℝ, ∫⁻ t : ℝ, F w t ∂H ∂ν) ≤ ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂ν :=
          setLIntegral_mono' measurableSet_Icc fun w hw ↦
            (lintegral_congr fun _ ↦ by
              dsimp only [F]; rw [hx_ext_eq w hw]).trans_le (hfub_bnd w hw)
      _ = ENNReal.ofReal (b - a) := by rw [setLIntegral_const, one_mul, Real.volume_Icc]
  by_contra hpos_meas
  have htop_lhs : ∫⁻ t : ℝ, ∫⁻ w : ℝ, F w t ∂ν ∂H = ⊤ := eq_top_iff.mpr <|
    calc ⊤ = ∫⁻ _ in Ioo (x a) (x b), (⊤ : ℝ≥0∞) ∂H := by
          rw [setLIntegral_const, ENNReal.top_mul hpos_meas]
      _ ≤ ∫⁻ t in Ioo (x a) (x b), ∫⁻ w : ℝ, F w t ∂ν ∂H :=
          setLIntegral_mono' measurableSet_Ioo fun t ⟨ht1, ht2⟩ ↦ by
            have ht_pos : 0 < t := (hx_pos a ⟨le_rfl, hab.le⟩).trans ht1
            have hpull : ∫⁻ w : ℝ, F w t ∂ν = ENNReal.ofReal (c * t ^ 2) *
                ∫⁻ w in Icc a b, (ENNReal.ofReal ((x w - t) ^ 2))⁻¹ := by
              dsimp only [F, ν]; rw [lintegral_const_mul _ (by fun_prop)]
              exact congrArg _ (setLIntegral_congr_fun measurableSet_Icc fun w hw ↦ by
                rw [hx_ext_eq w hw])
            rw [hpull, hsing t ht1 ht2,
              ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
      _ ≤ _ := setLIntegral_le_lintegral _ _
  rw [htop_lhs] at hfin
  exact ENNReal.ofReal_ne_top (top_unique hfin)

private lemma upperSupportEdge_lt_companionNegInvStieltjes {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {c : ℝ} (hc : 0 < c) {y : ℝ}
    (hy : upperSupportEdge (generalizedCompanionMPMeasure c H) < y) :
    upperSupportEdge H < companionNegInvStieltjes (generalizedCompanionMPMeasure c H) y := by
  let ub := upperSupportEdge (generalizedCompanionMPMeasure c H)
  have hμb := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc.le hH
  have := hμb.isProbabilityMeasure
  let y₁ : ℝ := (ub + y) / 2
  have hub_y₁ : ub < y₁ := by dsimp [y₁]; linarith
  have hy₁_y : y₁ < y := by dsimp [y₁]; linarith
  let b : ℝ := max (y + 1) (ub + upperSupportEdge H + 1)
  have hy_b : y < b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hy₁_b : y₁ < b := hy₁_y.trans hy_b
  let m : ℝ → ℝ := fun w ↦ ∫ s : ℝ, (s - w)⁻¹ ∂generalizedCompanionMPMeasure c H
  let x : ℝ → ℝ := companionNegInvStieltjes (generalizedCompanionMPMeasure c H)
  obtain ⟨hmx, hcont, hsmono, hL_pos, hlip⟩ := x_lipschitz_on_Icc hμb hub_y₁ hy₁_b
  have hxb_gt : upperSupportEdge H < x b := by
    have hb_sub : upperSupportEdge H + 1 ≤ b - ub := by
      linarith [le_max_right (y + 1) (ub + upperSupportEdge H + 1)]
    have hb_ub_pos : 0 < b - ub := by linarith [hH.upperSupportEdge_nonneg]
    have hint_b : Integrable (fun s : ℝ ↦ (s - b)⁻¹) (generalizedCompanionMPMeasure c H) :=
      hμb.integrable_of_continuousOn (ContinuousOn.inv₀
        (continuousOn_id.sub continuousOn_const) fun _ hs ↦ by
          have hs2 : _ ≤ ub := hs.2; linarith)
    have hmb_ge : -(b - ub)⁻¹ ≤ m b := by
      calc -(b - ub)⁻¹ = ∫ _ : ℝ, -(b - ub)⁻¹ ∂generalizedCompanionMPMeasure c H := by simp
        _ ≤ m b := integral_mono_ae (integrable_const _) hint_b <|
            hμb.ae_mem_Icc_upperSupportEdge.mono fun s ⟨_, hsu⟩ ↦ by
              dsimp only
              rw [show (s - b)⁻¹ = -(b - s)⁻¹ by rw [← neg_sub b s, inv_neg], neg_le_neg_iff]
              exact inv_anti₀ hb_ub_pos (by have : s ≤ ub := hsu; linarith)
    have hinv := inv_anti₀ (neg_pos.mpr (hmx b ⟨hy₁_b.le, le_rfl⟩).1)
      (show -m b ≤ (b - ub)⁻¹ by linarith)
    rw [inv_inv, show (-m b)⁻¹ = x b by
      dsimp [x, companionNegInvStieltjes, m]; rw [inv_neg]] at hinv
    linarith
  have hx_y₁_lt_y : x y₁ < x y := hsmono ⟨le_rfl, hy₁_b.le⟩ ⟨hy₁_y.le, hy_b.le⟩ hy₁_y
  by_contra! hx_y_le
  have hzero : H (Ioo (x y₁) (x b)) = 0 :=
    tonelli_no_crossing hH hc hy₁_b (fun w hw ↦ (hmx w hw).2) hcont
      (fun w hw ↦ lintegral_boundary_bound_one hH hc (lt_of_lt_of_le hub_y₁ hw.1) (hmx w hw).1)
      (fun t ht1 ht2 ↦
        lintegral_inv_sq_lipschitz_top hy₁_b hcont hsmono.monotoneOn hL_pos hlip ht1 ht2)
  exact (Measure.mem_support_iff.mp hH.mem_support_upperSupportEdge) <|
    Filter.eventually_smallSets.mpr ⟨Ioo (x y₁) (x b),
      Ioo_mem_nhds (hx_y₁_lt_y.trans_le hx_y_le) hxb_gt,
      fun _ hu hpos ↦ hpos.ne' (measure_mono_null hu hzero)⟩

private lemma boundary_silversteinThresholdIntegral_le_one {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {c : ℝ} (hc : 0 < c) {w : ℝ}
    (hw : upperSupportEdge (generalizedCompanionMPMeasure c H) < w)
    (hx₀ : upperSupportEdge H < companionNegInvStieltjes (generalizedCompanionMPMeasure c H) w)
    (hm₀_neg : (∫ s : ℝ, (s - w)⁻¹ ∂generalizedCompanionMPMeasure c H) < 0) :
    silversteinThresholdIntegral c H
      (companionNegInvStieltjes (generalizedCompanionMPMeasure c H) w) ≤ 1 := by
  set x₀ : ℝ := companionNegInvStieltjes (generalizedCompanionMPMeasure c H) w
  rw [silversteinThresholdIntegral_def, ← integral_const_mul]
  have hnn_J : 0 ≤ᶠ[ae H] fun t : ℝ ↦ c * (t / (t - x₀)) ^ 2 :=
    ae_of_all _ fun _ ↦ mul_nonneg hc.le (sq_nonneg _)
  have hcongr_J : (∫⁻ t : ℝ, ENNReal.ofReal (c * (t / (t - x₀)) ^ 2) ∂H) =
      ∫⁻ t : ℝ, ENNReal.ofReal (c * t ^ 2) * (ENNReal.ofReal ((x₀ - t) ^ 2))⁻¹ ∂H :=
    lintegral_congr_ae <| hH.ae_mem_Icc_upperSupportEdge.mono fun t ⟨_, htu⟩ ↦ by
      dsimp only
      rw [show c * (t / (t - x₀)) ^ 2 = (c * t ^ 2) * ((x₀ - t) ^ 2)⁻¹ by
          rw [div_sub_sq_eq, div_pow, div_eq_mul_inv]; ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (sq_pos_of_pos (by linarith))]
  have hof_le : ENNReal.ofReal (∫ t : ℝ, c * (t / (t - x₀)) ^ 2 ∂H) ≤ 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal
      ((integrable_silversteinThresholdKernel hH hx₀).const_mul c) hnn_J, hcongr_J]
    exact lintegral_boundary_bound_one hH hc hw hm₀_neg
  have hto := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top ENNReal.one_ne_top).mpr hof_le
  rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn_J), ENNReal.toReal_one] at hto

private lemma boundary_silversteinPsi_eq {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {c : ℝ} (hc : 0 < c) {w : ℝ}
    (hw : upperSupportEdge (generalizedCompanionMPMeasure c H) < w)
    (hx₀ : upperSupportEdge H < companionNegInvStieltjes (generalizedCompanionMPMeasure c H) w) :
    silversteinPsi c H (companionNegInvStieltjes (generalizedCompanionMPMeasure c H) w) = w ∧
    silversteinThresholdIntegral c H
      (companionNegInvStieltjes (generalizedCompanionMPMeasure c H) w) ≤ 1 := by
  let m₀ : ℝ := ∫ s : ℝ, (s - w)⁻¹ ∂generalizedCompanionMPMeasure c H
  set x₀ : ℝ := companionNegInvStieltjes (generalizedCompanionMPMeasure c H) w
  have := hH.isProbabilityMeasure
  have hx₀_pos : 0 < x₀ := lt_of_le_of_lt hH.upperSupportEdge_nonneg hx₀
  have hm₀_eq : m₀ = -x₀⁻¹ := by
    dsimp [x₀, companionNegInvStieltjes, m₀]; rw [inv_neg, neg_neg, inv_inv]
  have hm₀_neg : m₀ < 0 := by rw [hm₀_eq]; exact neg_lt_zero.mpr (inv_pos.mpr hx₀_pos)
  let mseq : ℕ → ℂ :=
    fun n ↦ generalizedCompanionMPStieltjes c H ((w : ℂ) + (verticalStep n : ℂ) * I)
  have hmseq_lim := tendsto_generalizedCompanionMPStieltjes_vertical hH hc hw
  have hδ : 0 < 1 - upperSupportEdge H / x₀ := sub_pos.mpr ((div_lt_one hx₀_pos).mpr hx₀)
  let r₀ : ℝ := (1 - upperSupportEdge H / x₀) / (2 * (upperSupportEdge H + 1))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hmseq_lim r₀
    (div_pos hδ (by linarith [hH.upperSupportEdge_nonneg]))
  have hden_lb : ∀ n, ∀ t ∈ Icc 0 (upperSupportEdge H),
      (1 - upperSupportEdge H / x₀) / 2 ≤ ‖1 + (t : ℂ) * mseq (n + N)‖ := fun n t ⟨ht0, htu⟩ ↦ by
    have hdist : ‖mseq (n + N) - (m₀ : ℂ)‖ < r₀ := by
      simpa [dist_eq_norm] using hN (n + N) (Nat.le_add_left N n)
    have h1 : 1 - upperSupportEdge H / x₀ ≤ ‖1 + (t : ℂ) * (m₀ : ℂ)‖ := by
      rw [show 1 + (t : ℂ) * (m₀ : ℂ) = ((1 - t / x₀ : ℝ) : ℂ) by rw [hm₀_eq]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr ((div_lt_one hx₀_pos).mpr (htu.trans_lt hx₀)))]
      linarith [div_le_div_of_nonneg_right htu hx₀_pos.le]
    have h2 : ‖(t : ℂ) * (mseq (n + N) - (m₀ : ℂ))‖ ≤ (1 - upperSupportEdge H / x₀) / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
      calc t * ‖mseq (n + N) - (m₀ : ℂ)‖
          ≤ (upperSupportEdge H + 1) * r₀ := mul_le_mul (by linarith) hdist.le (norm_nonneg _)
            (by linarith [hH.upperSupportEdge_nonneg])
        _ = (1 - upperSupportEdge H / x₀) / 2 := by
            dsimp [r₀]
            field_simp [show upperSupportEdge H + 1 ≠ 0 by linarith [hH.upperSupportEdge_nonneg]]
    have htri := norm_sub_le (1 + (t : ℂ) * mseq (n + N)) ((t : ℂ) * (mseq (n + N) - (m₀ : ℂ)))
    rw [show (1 + (t : ℂ) * mseq (n + N)) - (t : ℂ) * (mseq (n + N) - (m₀ : ℂ)) =
      1 + (t : ℂ) * (m₀ : ℂ) by ring] at htri
    linarith
  have hint_lim : Tendsto (fun n ↦ ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * mseq (n + N)) ∂H)
      atTop (𝓝 (∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * (m₀ : ℂ)) ∂H)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ upperSupportEdge H / ((1 - upperSupportEdge H / x₀) / 2))
      (fun n ↦ (hH.integrable_of_continuousOn <| Complex.continuous_ofReal.continuousOn.div
        (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
        fun t ht h0 ↦ by
          have hlb := hden_lb n t ht
          dsimp only [Pi.add_apply, Pi.mul_apply] at h0
          change 1 + (t : ℂ) * mseq (n + N) = 0 at h0
          rw [h0, norm_zero] at hlb; linarith).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ hH.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact div_le_div₀ hH.upperSupportEdge_nonneg ht.2 (half_pos hδ) (hden_lb n t ht))
      (hH.ae_mem_Icc_upperSupportEdge.mono fun t ⟨_, htu⟩ ↦ tendsto_const_nhds.div
        (tendsto_const_nhds.add ((hmseq_lim.comp (tendsto_add_atTop_nat N)).const_mul _)) <| by
          rw [show 1 + (t : ℂ) * (m₀ : ℂ) = ((1 - t / x₀ : ℝ) : ℂ) by rw [hm₀_eq]; push_cast; ring,
            ofReal_ne_zero]
          exact (sub_pos.mpr ((div_lt_one hx₀_pos).mpr (htu.trans_lt hx₀))).ne')
  have hz_sub_lim : Tendsto (fun n ↦ ((w : ℂ) + (verticalStep (n + N) : ℂ) * I) -
        (c : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * mseq (n + N)) ∂H)
      atTop (𝓝 ((w : ℂ) - (c : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * (m₀ : ℂ)) ∂H)) := by
    have hw_lim : Tendsto (fun n ↦ (w : ℂ) + (verticalStep (n + N) : ℂ) * I) atTop (𝓝 (w : ℂ)) := by
      simpa using (tendsto_const_nhds (x := (w : ℂ))).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_verticalStep_zero.comp (tendsto_add_atTop_nat N))).mul
          (tendsto_const_nhds (x := I)))
    exact hw_lim.sub (hint_lim.const_mul _)
  have hlim_eq : -(m₀ : ℂ)⁻¹ =
      (w : ℂ) - (c : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * (m₀ : ℂ)) ∂H :=
    tendsto_nhds_unique
      (((hmseq_lim.comp (tendsto_add_atTop_nat N)).inv₀ (ofReal_ne_zero.mpr hm₀_neg.ne)).neg)
      (hz_sub_lim.congr fun n ↦
        (neg_inv_generalizedCompanionMPStieltjes_eq hc.le hH (by simp [verticalStep_pos])).symm)
  have hpsi_eq : silversteinPsi c H x₀ = w := by
    have hre := congrArg Complex.re hlim_eq
    have hint_real : Integrable (fun t : ℝ ↦ t / (1 + t * m₀)) H :=
      hH.integrable_of_continuousOn (continuousOn_id.div
        (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) fun t ⟨_, htu⟩ ↦ by
          rw [hm₀_eq, show 1 + t * -x₀⁻¹ = 1 - t / x₀ by ring]
          exact (sub_pos.mpr ((div_lt_one hx₀_pos).mpr (htu.trans_lt hx₀))).ne')
    have hint_re : ((∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * (m₀ : ℂ)) ∂H)).re =
        x₀ * ∫ t : ℝ, t / (x₀ - t) ∂H := by
      have hc2 : (∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * (m₀ : ℂ)) ∂H) =
          Complex.ofRealCLM (∫ t : ℝ, t / (1 + t * m₀) ∂H) := by
        rw [← Complex.ofRealCLM.integral_comp_comm hint_real]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp)
      rw [hc2, Complex.ofRealCLM_apply, ofReal_re, ← integral_const_mul]
      refine integral_congr_ae <| hH.ae_mem_Icc_upperSupportEdge.mono fun t ⟨_, htu⟩ ↦ ?_
      dsimp only
      rw [hm₀_eq, show 1 + t * -x₀⁻¹ = (x₀ - t) / x₀ by field_simp [hx₀_pos.ne']; ring,
        div_div_eq_mul_div, mul_comm, mul_div_assoc]
    rw [show (-(m₀ : ℂ)⁻¹).re = x₀ by
        rw [show -(m₀ : ℂ)⁻¹ = (x₀ : ℂ) by dsimp [x₀, companionNegInvStieltjes, m₀]; push_cast; rfl,
          ofReal_re],
      sub_re, ofReal_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hint_re] at hre
    rw [silversteinPsi_def]; linarith
  exact ⟨hpsi_eq, boundary_silversteinThresholdIntegral_le_one hH hc hw hx₀ hm₀_neg⟩

private lemma generalizedMPBulkEdge_le_silversteinPsi_of_thresholdIntegral_le_one
    {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H) {c : ℝ} (hc : 0 ≤ c)
    {x₀ : ℝ} (hx₀ : upperSupportEdge H < x₀) (hJ : silversteinThresholdIntegral c H x₀ ≤ 1) :
    generalizedMPBulkEdge c H ≤ silversteinPsi c H x₀ := by
  have hth_le : silversteinSpikeThreshold c H ≤ x₀ :=
    csInf_le ⟨0, fun _ h ↦ hH.upperSupportEdge_nonneg.trans h.1.le⟩ ⟨hx₀, hJ⟩
  rcases lt_or_eq_of_le hth_le with hlt | heq
  · exact (generalizedMPBulkEdge_lt_silversteinPsi hH hc hlt).le
  · refine le_of_tendsto_of_tendsto' (tendsto_const_nhds (f := atTop))
      (((continuousOn_silversteinPsi hH c).continuousAt (Ioi_mem_nhds hx₀)).tendsto.comp
        (by simpa using (tendsto_const_nhds (x := x₀)).add tendsto_verticalStep_zero)) fun n ↦
      (generalizedMPBulkEdge_lt_silversteinPsi hH hc
        (by rw [heq]; linarith [verticalStep_pos n])).le

/-- **Silverstein–Choi (1995) Exact Right Support Edge Theorem**: for every compactly supported
Borel probability measure `H` on `[0, ∞)` and every `c > 0`,
`upperSupportEdge (generalizedMarchenkoPasturMeasure c H) = generalizedMPBulkEdge c H`. -/
theorem upperSupportEdge_generalizedMarchenkoPasturMeasure_eq_generalizedMPBulkEdge
    {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H) {c : ℝ} (hc : 0 < c) :
    upperSupportEdge (generalizedMarchenkoPasturMeasure c H) = generalizedMPBulkEdge c H := by
  refine le_antisymm (upperSupportEdge_le_generalizedMPBulkEdge hH hc) ?_
  by_contra! hlt
  let y : ℝ := (upperSupportEdge (generalizedMarchenkoPasturMeasure c H) +
    generalizedMPBulkEdge c H) / 2
  have hub_y : upperSupportEdge (generalizedCompanionMPMeasure c H) < y :=
    (upperSupportEdge_companion_le hH hc).trans_lt (by dsimp [y]; linarith)
  have hx_gt := upperSupportEdge_lt_companionNegInvStieltjes hH hc hub_y
  obtain ⟨hpsi_eq, hJ_le⟩ := boundary_silversteinPsi_eq hH hc hub_y hx_gt
  have hbe_le := generalizedMPBulkEdge_le_silversteinPsi_of_thresholdIntegral_le_one
    hH hc.le hx_gt hJ_le
  rw [hpsi_eq] at hbe_le; dsimp [y] at hbe_le; linarith

/-- Unconditional iterated threshold dominance:
`generalizedMPBulkEdge c₁ H ≤ silversteinSpikeThreshold c₂ (generalizedMarchenkoPasturMeasure c₁ H)`
for every `c₁ > 0`, `c₂ : ℝ`, and `IsCompactNonnegProbMeasure H`. -/
theorem generalizedMPBulkEdge_le_silversteinSpikeThreshold_generalizedMP
    {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H) {c₁ : ℝ} (hc₁ : 0 < c₁) (c₂ : ℝ) :
    generalizedMPBulkEdge c₁ H ≤
      silversteinSpikeThreshold c₂ (generalizedMarchenkoPasturMeasure c₁ H) := by
  rw [← upperSupportEdge_generalizedMarchenkoPasturMeasure_eq_generalizedMPBulkEdge hH hc₁]
  exact upperSupportEdge_le_silversteinSpikeThreshold
    (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hc₁ hH) c₂

/-- **Silverstein self-composition identity**: for `0 < c`, `IsCompactNonnegProbMeasure H`, and
`silversteinSpikeThreshold c H < x`,
`silversteinPsi c (generalizedMarchenkoPasturMeasure c H) (silversteinPsi c H x) =
(silversteinPsi c H x) ^ 2 / x`. -/
theorem silversteinPsi_generalizedMarchenkoPasturMeasure_self {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {c : ℝ} (hc : 0 < c) {x : ℝ}
    (hx : silversteinSpikeThreshold c H < x) :
    silversteinPsi c (generalizedMarchenkoPasturMeasure c H) (silversteinPsi c H x) =
      (silversteinPsi c H x) ^ 2 / x := by
  let μ := generalizedMarchenkoPasturMeasure c H
  let μb := generalizedCompanionMPMeasure c H
  let y := silversteinPsi c H x
  have hμ := isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hc hH
  have := hμ.isProbabilityMeasure
  have hμb := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc.le hH
  have hux := (upperSupportEdge_le_silversteinSpikeThreshold hH c).trans_lt hx
  have hx_pos : 0 < x := hH.upperSupportEdge_nonneg.trans_lt hux
  have huμ_y : upperSupportEdge μ < y :=
    upperSupportEdge_generalizedMarchenkoPasturMeasure_lt_silversteinPsi hH hc hx
  have hy_pos : 0 < y := hμ.upperSupportEdge_nonneg.trans_lt huμ_y
  have hub_y : upperSupportEdge μb < y := (upperSupportEdge_companion_le hH hc).trans_lt huμ_y
  set x₀ : ℝ := companionNegInvStieltjes μb y
  have hx₀_gt := upperSupportEdge_lt_companionNegInvStieltjes hH hc hub_y
  obtain ⟨hpsi_eq, hJ₀⟩ := boundary_silversteinPsi_eq hH hc hub_y hx₀_gt
  have hJx := silversteinThresholdIntegral_lt_one_of_gt_spikeThreshold hH hc.le hx
  have hx₀_eq : x₀ = x := by
    rcases lt_trichotomy x₀ x with hlt | heq | hgt
    · exact absurd hpsi_eq (ne_of_lt (silversteinPsi_lt_of_threshold_sum_lt_two hH hc.le hx₀_gt
        hux hlt (by linarith)))
    · exact heq
    · exact absurd hpsi_eq.symm (ne_of_lt (silversteinPsi_lt_of_threshold_sum_lt_two hH hc.le hux
        hx₀_gt hgt (by linarith)))
  have hmb_eq : ∫ s : ℝ, (s - y)⁻¹ ∂μb = -x⁻¹ := by
    have h1 : -(∫ s : ℝ, (s - y)⁻¹ ∂μb)⁻¹ = x := hx₀_eq
    simpa [inv_neg, neg_neg, inv_inv] using congrArg (fun r : ℝ ↦ -r⁻¹) h1
  have hz : Tendsto (fun n : ℕ ↦ (y : ℂ) + (verticalStep n : ℂ) * I) atTop (𝓝 (y : ℂ)) := by
    simpa using (tendsto_const_nhds (x := (y : ℂ))).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_verticalStep_zero).mul
        (tendsto_const_nhds (x := I)))
  have hlim_eq : ((-x⁻¹ : ℝ) : ℂ) =
      (c : ℂ) * ((∫ s : ℝ, (s - y)⁻¹ ∂μ : ℝ) : ℂ) + ((c : ℂ) - 1) / (y : ℂ) :=
    tendsto_nhds_unique (hmb_eq ▸ tendsto_resolventTransform_vertical hμb hub_y) <|
      (((tendsto_resolventTransform_vertical hμ huμ_y).const_mul (c : ℂ)).add
        (tendsto_const_nhds.div hz (ofReal_ne_zero.mpr hy_pos.ne'))).congr fun n ↦
        (resolventTransform_generalizedCompanionMPMeasure_eq_add_div hc hH
          (by simp [verticalStep_pos n])).symm
  have hre : -x⁻¹ = c * (∫ s : ℝ, (s - y)⁻¹ ∂μ) + (c - 1) / y := by
    have h1 := congrArg Complex.re hlim_eq
    rw [show ((c : ℂ) - 1) / (y : ℂ) = (((c - 1) / y : ℝ) : ℂ) by push_cast; rfl] at h1
    simpa using h1
  have hint_sub : Integrable (fun s : ℝ ↦ (s - y)⁻¹) μ :=
    hμ.integrable_of_continuousOn (ContinuousOn.inv₀
      (continuousOn_id.sub continuousOn_const) fun _ hs ↦ by linarith [hs.2])
  have hint_rel : ∫ s : ℝ, s / (y - s) ∂μ = -y * (∫ s : ℝ, (s - y)⁻¹ ∂μ) - 1 := by
    have hcongr : (∫ s : ℝ, s / (y - s) ∂μ) = ∫ s : ℝ, (-y * (s - y)⁻¹ - 1) ∂μ :=
      integral_congr_ae <| hμ.ae_mem_Icc_upperSupportEdge.mono fun s ⟨_, hsu⟩ ↦ by
        field_simp [sub_ne_zero.mpr (hsu.trans_lt huμ_y).ne',
          sub_ne_zero.mpr (hsu.trans_lt huμ_y).ne]; ring
    rw [hcongr, integral_sub (hint_sub.const_mul (-y)) (integrable_const 1), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  rw [silversteinPsi_def, hint_rel,
    show y * (1 + c * (-y * (∫ s : ℝ, (s - y)⁻¹ ∂μ) - 1)) =
      y * (1 - c - y * (c * ∫ s : ℝ, (s - y)⁻¹ ∂μ)) by ring,
    show c * ∫ s : ℝ, (s - y)⁻¹ ∂μ = -x⁻¹ - (c - 1) / y by linarith]
  field_simp [hx_pos.ne', hy_pos.ne']; ring

end SilversteinChoiRightEdge

/-! ### Isotropic Baik–Silverstein sample limit, bulk-edge sandwich, and standard MP CDF witness -/

section IsotropicLimitAndBulkSandwich

/-- Closed-form Baik–Silverstein isotropic sample eigenvalue limit for aspect ratio `c`,
bulk variance `σSq`, and population spike `α`. -/
noncomputable def isotropicSpikeSampleLimit (c σSq α : ℝ) : ℝ :=
  if σSq * (1 + Real.sqrt c) < α then α * (1 + c * σSq / (α - σSq))
  else σSq * marchenkoPasturUpperEdge c

/-- Definitional formula for `isotropicSpikeSampleLimit`. -/
theorem isotropicSpikeSampleLimit_def (c σSq α : ℝ) :
    isotropicSpikeSampleLimit c σSq α =
      if σSq * (1 + Real.sqrt c) < α then α * (1 + c * σSq / (α - σSq))
      else σSq * marchenkoPasturUpperEdge c := (rfl)

/-- Supercritical branch of `isotropicSpikeSampleLimit`. -/
theorem isotropicSpikeSampleLimit_of_gt {c σSq α : ℝ} (h : σSq * (1 + Real.sqrt c) < α) :
    isotropicSpikeSampleLimit c σSq α = α * (1 + c * σSq / (α - σSq)) := by
  rw [isotropicSpikeSampleLimit_def, ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]

/-- Subcritical/critical branch of `isotropicSpikeSampleLimit`. -/
theorem isotropicSpikeSampleLimit_of_le {c σSq α : ℝ} (h : α ≤ σSq * (1 + Real.sqrt c)) :
    isotropicSpikeSampleLimit c σSq α = σSq * marchenkoPasturUpperEdge c := by
  rw [isotropicSpikeSampleLimit_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)]

/-- For `0 < σSq`, `isotropicSpikeSampleLimit c σSq (σSq * (1 + θ)) = σSq * bbpTopEigenvalue c θ`.
-/
theorem isotropicSpikeSampleLimit_eq_mul_bbpTopEigenvalue {c σSq θ : ℝ} (hσ : 0 < σSq) :
    isotropicSpikeSampleLimit c σSq (σSq * (1 + θ)) = σSq * bbpTopEigenvalue c θ := by
  by_cases hθ : Real.sqrt c < θ
  · rw [isotropicSpikeSampleLimit_of_gt (mul_lt_mul_of_pos_left (by linarith) hσ),
      bbpTopEigenvalue_of_gt hθ, bbpOutlier_def, show σSq * (1 + θ) - σSq = σSq * θ by ring]
    field_simp [hσ.ne', ((Real.sqrt_nonneg c).trans_lt hθ).ne']
  · have hle : θ ≤ Real.sqrt c := not_lt.mp hθ
    rw [isotropicSpikeSampleLimit_of_le (mul_le_mul_of_nonneg_left (by linarith) hσ.le),
      bbpTopEigenvalue_of_le hle]

/-- Concrete evaluation `isotropicSpikeSampleLimit 1 1 4 = 16 / 3`. -/
theorem isotropicSpikeSampleLimit_one_one_four :
    isotropicSpikeSampleLimit 1 1 4 = 16 / 3 := by
  rw [isotropicSpikeSampleLimit_of_gt (by norm_num)]; norm_num

private lemma exists_atom_free_in_Ioo (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a < b) : ∃ t ∈ Ioo a b, μ {t} = 0 := by
  have hcount : Set.Countable {t : ℝ | 0 < μ {t}} := by
    simpa [Set.ofPred_eq_eq_singleton] using
      Measure.countable_meas_level_set_pos (μ := μ) measurable_id
  have hunc : ¬ (Ioo a b).Countable := fun hc ↦
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' <| by
      simpa [Real.volume_Ioo] using hc.measure_zero (μ := volume)
  obtain ⟨t, ht, ht0⟩ := Set.not_subset.mp (fun hsub ↦ hunc (hcount.mono hsub))
  exact ⟨t, ht, nonpos_iff_eq_zero.mp (le_of_not_gt ht0)⟩

private lemma one_sub_div_le_cdf_spectralMeasure_of_nthEigenvalue_le
    {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q] {W : Matrix q q ℝ}
    (hW : W.IsHermitian) {j : ℕ} (hj : j < Fintype.card q) {t : ℝ}
    (hjt : hW.nthEigenvalue j ≤ t) :
    1 - (j : ℝ) / (Fintype.card q : ℝ) ≤ cdf (W.spectralMeasure hW : Measure ℝ) t := by
  classical
  rw [hW.nthEigenvalue_of_lt hj] at hjt
  have hcard_le : Fintype.card q - j ≤
      (Finset.univ.filter fun m : Fin (Fintype.card q) ↦ hW.eigenvalues₀ m ≤ t).card :=
    (Fin.card_Ici (⟨j, hj⟩ : Fin (Fintype.card q))).symm.trans_le <| Finset.card_le_card
      fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hW.eigenvalues₀_antitone (Finset.mem_Ici.mp hm)).trans hjt⟩
  have hpos : (0 : ℝ) < Fintype.card q := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  rw [cdf_eq_real, hW.spectralMeasure_real_Iic t]
  calc 1 - (j : ℝ) / (Fintype.card q : ℝ)
      = ((Fintype.card q : ℝ) - (j : ℝ)) / (Fintype.card q : ℝ) := by field_simp [hpos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right
        (by rw [← Nat.cast_sub hj.le]; exact Nat.cast_le.mpr hcard_le) hpos.le

private lemma pos_Ioc_upperSupportEdge {F : Measure ℝ} (hF : IsCompactNonnegProbMeasure F)
    {ε : ℝ} (hε : 0 < ε) :
    0 < F (Ioc (upperSupportEdge F - ε) (upperSupportEdge F)) := by
  have := hF.isProbabilityMeasure
  let u := upperSupportEdge F
  have hIoi : F (Ioi u) = 0 :=
    measure_mono_null (show Ioi u ⊆ (Icc 0 u)ᶜ from fun _ hx hmem ↦ not_lt_of_ge hmem.2 hx)
      (ae_iff.mp hF.ae_mem_Icc_upperSupportEdge)
  have hpos_open : 0 < F (Ioo (u - ε) (u + ε)) :=
    (Measure.mem_support_iff_forall u).mp hF.mem_support_upperSupportEdge _
      (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  have hle := (measure_mono (μ := F) (show Ioo (u - ε) (u + ε) ⊆ Ioc (u - ε) u ∪ Ioi u from
    fun x ⟨hx1, _⟩ ↦ le_or_gt x u |>.imp (fun hle ↦ ⟨hx1, hle⟩) id)).trans (measure_union_le _ _)
  rw [hIoi, add_zero] at hle
  exact hpos_open.trans_le hle

/-- Fixed-index bulk-edge sandwich convergence for Hermitian random matrices: if the empirical
spectral distribution converges in probability to a compactly supported nonnegative probability
measure `F` with upper support edge `b`, `p k → ∞`, and `(hA k ω).nthEigenvalue r₁` converges in
probability to `b`, then `(hA k ω).nthEigenvalue j` converges in probability to `b` for every
`j ≥ r₁`. -/
theorem HasLimitingSpectralDistributionInProb.tendstoInMeasure_nthEigenvalue_of_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) [∀ k, Nonempty (Fin (p k))]
    {A : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ} {hA : ∀ k ω, (A k ω).IsHermitian}
    {F : Measure ℝ} (hF : IsCompactNonnegProbMeasure F)
    (hLSD : HasLimitingSpectralDistributionInProb P hA F)
    {b : ℝ} (hb : upperSupportEdge F = b) {r₁ j : ℕ} (hrj : r₁ ≤ j)
    (hr₁ : TendstoInMeasure P (fun k ω ↦ (hA k ω).nthEigenvalue r₁) atTop (fun _ ↦ b)) :
    TendstoInMeasure P (fun k ω ↦ (hA k ω).nthEigenvalue j) atTop (fun _ ↦ b) := by
  have := hF.isProbabilityMeasure
  rw [tendstoInMeasure_iff_norm] at hr₁ ⊢
  intro ε hε
  obtain ⟨t, ht_mem, ht_zero⟩ := exists_atom_free_in_Ioo F (a := b - ε) (b := b - ε / 2)
    (by linarith)
  set δ : ℝ := (F (Ioc (b - ε / 2) b)).toReal
  have hδ_pos : 0 < δ := ENNReal.toReal_pos
    (hb ▸ pos_Ioc_upperSupportEdge hF (half_pos hε)).ne' (measure_ne_top F _)
  have hFt_le : cdf F t ≤ 1 - δ := by
    rw [cdf_eq_real, Measure.real]
    have hdisj : Disjoint (Iic t) (Ioc (b - ε / 2) b) :=
      Set.disjoint_left.mpr fun _ (hx1 : _ ≤ t) hx2 ↦ by linarith [ht_mem.2, hx2.1]
    have hreal := ENNReal.toReal_mono ENNReal.one_ne_top <|
      (measure_union hdisj measurableSet_Ioc (μ := F)).symm.trans_le
        ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
    rw [ENNReal.toReal_add (measure_ne_top F _) (measure_ne_top F _), ENNReal.toReal_one] at hreal
    linarith
  have hcdf_lim := tendstoInMeasure_iff_norm.mp
    (((hasLimitingSpectralDistributionInProb_iff ..).mp hLSD).2 t ht_zero) (δ / 3) (by positivity)
  have hdiv_small : ∀ᶠ k in atTop, (j : ℝ) / (p k : ℝ) < δ / 2 := by
    have h0 : Tendsto (fun k ↦ (j : ℝ) / (p k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hp)
    filter_upwards [Metric.tendsto_nhds.mp h0 (δ / 2) (half_pos hδ_pos)] with k hk
    rw [Real.dist_eq, sub_zero] at hk; exact (le_abs_self _).trans_lt hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hr₁ ε hε).add hcdf_lim) (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hp.eventually_gt_atTop j, hdiv_small] with k hjp hdiv
  have hjp_card : j < Fintype.card (Fin (p k)) := by simpa using hjp
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, Set.mem_union] at hω ⊢
  rcases abs_cases ((hA k ω).nthEigenvalue j - b) with ⟨hpos, _⟩ | ⟨hneg, _⟩
  · exact Or.inl <| (hpos ▸ hω).trans
      ((sub_le_sub_right ((hA k ω).nthEigenvalue_le_nthEigenvalue hrj hjp_card) b).trans
        (le_abs_self _))
  · have hcdf_ge := one_sub_div_le_cdf_spectralMeasure_of_nthEigenvalue_le (hA k ω) hjp_card
      (t := t) (by linarith [ht_mem.1, hneg ▸ hω])
    rw [Fintype.card_fin] at hcdf_ge
    exact Or.inr <| (show δ / 3 ≤ cdf ((A k ω).spectralMeasure (hA k ω) : Measure ℝ) t - cdf F t by
      linarith).trans (le_abs_self _)

/-- The standard Marchenko–Pastur law `generalizedMarchenkoPasturMeasure 1 (Measure.dirac 1)` is
atomless. -/
theorem generalizedMarchenkoPasturMeasure_one_dirac_one_singleton (x : ℝ) :
    generalizedMarchenkoPasturMeasure 1 (Measure.dirac 1) {x} = 0 := by
  rw [generalizedMarchenkoPasturMeasure_one_dirac_one, marchenkoPasturMeasure_of_pos zero_lt_one]
  simp [withDensity_apply _ (measurableSet_singleton x)]

/-- At `x = 1 / 2`, the CDF of `generalizedMarchenkoPasturMeasure 1 (Measure.dirac 1)` is strictly
less than `1`. -/
theorem cdf_generalizedMarchenkoPasturMeasure_one_dirac_one_half_lt_one :
    cdf (generalizedMarchenkoPasturMeasure 1 (Measure.dirac 1)) (1 / 2) < 1 := by
  have := isProbabilityMeasure_marchenkoPasturMeasure zero_le_one
  rw [generalizedMarchenkoPasturMeasure_one_dirac_one, cdf_eq_real]
  have h1_supp : (1 : ℝ) ∈ (marchenkoPasturMeasure 1).support := by
    have hcoe : marchenkoPasturMeasure (1 : ℝ) = TauCeti.Probability.marchenkoPastur 1 :=
      marchenkoPasturMeasure_coe_nnreal 1
    rw [hcoe, TauCeti.Probability.support_marchenkoPastur_one]; norm_num
  have hpos : 0 < (marchenkoPasturMeasure 1).real (Ioi (1 / 2 : ℝ)) :=
    ENNReal.toReal_pos
      ((Measure.mem_support_iff_forall (1 : ℝ)).mp h1_supp _
        (isOpen_Ioi.mem_nhds (by norm_num))).ne'
      (measure_ne_top _ _)
  rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi]
  linarith

end IsotropicLimitAndBulkSandwich

end ProbabilityTheory
