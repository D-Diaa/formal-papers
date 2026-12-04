module

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian

import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Yang–Barron Mixture Covering Bounds for Relative Entropy

This module develops finite uniform mixture measures, reference-measure domination bounds for the
Kullback–Leibler divergence `InformationTheory.klDiv`, the KL centroid (Golden Formula) identity
and optimality inequality, the Yang–Barron (1999) mixture covering bound for average relative
entropy and mutual information, and its product-Gaussian regression corollary.

## Main declarations

* `uniformMixture`, `uniformMixture_def`, `uniformMixture_apply`, `uniformMixture_empty`,
  `uniformMixture_singleton`, `uniformMixture_const`, `isFiniteMeasure_uniformMixture`,
  `isProbabilityMeasure_uniformMixture`, `smul_le_uniformMixture`,
  `absolutelyContinuous_uniformMixture`, `uniformMixture_absolutelyContinuous`,
  `integrable_uniformMixture_iff`, `integral_uniformMixture`:
  finite uniform mixtures `(|s| : ℝ≥0∞)⁻¹ • ∑ i ∈ s, P i` and their measure-theoretic API.
* `klDiv_le_of_smul_le_right`, `klDiv_ne_top_of_smul_le_right`,
  `toReal_klDiv_le_of_smul_le_right`:
  domination bound `klDiv Q R ≤ ENNReal.ofReal (-Real.log c) + klDiv Q P` when `c • P ≤ R`.
* `klDiv_uniformMixture_le`, `klDiv_uniformMixture_self_le`, `klDiv_uniformMixture_ne_top`,
  `toReal_klDiv_uniformMixture_le`, `avg_klDiv_uniformMixture_le`:
  pointwise and averaged Yang–Barron covering bounds against `uniformMixture`.
* `klDiv_uniformMixture_left_ne_top_iff`, `avg_klDiv_uniformMixture_add_eq`,
  `avg_klDiv_uniformMixture_ennreal_add_eq`, `avg_klDiv_uniformMixture_self_le`,
  `avg_klDiv_uniformMixture_ennreal_self_le`, `avg_klDiv_uniformMixture_self_le_log_add`:
  Golden Formula centroid identity (real and unconditional `ℝ≥0∞` forms), centroid optimality,
  and the Yang–Barron mutual-information covering theorem.
* `toReal_klDiv_pi_gaussianReal_same_var`, `klDiv_pi_gaussianReal_uniformMixture_ne_top`,
  `avg_klDiv_pi_gaussianReal_uniformMixture_le`,
  `avg_klDiv_pi_gaussianReal_uniformMixture_self_le`:
  product-Gaussian regression corollaries reusing `toReal_klDiv_pi_gaussianReal`.
* `klDiv_dirac_false_uniformMixture_bool`, `toReal_klDiv_dirac_false_uniformMixture_bool`,
  `avg_klDiv_dirac_uniformMixture_bool`, `toReal_klDiv_uniformMixture_const_bool`,
  `toReal_klDiv_uniformMixture_const_bool_lt`, `gaussianPair_uniformMixture_witness`:
  tightness (`log 2`), strict slack (`0 < log 2`), and Gaussian (`0 < I ≤ 1/8 < log 2`) witnesses.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Finite uniform mixture measures -/

section UniformMixture

variable {Y ι : Type*} [MeasurableSpace Y]

/-- The **finite uniform mixture** of a family of measures `P : ι → Measure Y` over a finite
index set `s : Finset ι`, defined as `(|s| : ℝ≥0∞)⁻¹ • ∑ i ∈ s, P i`. -/
noncomputable def uniformMixture (s : Finset ι) (P : ι → Measure Y) : Measure Y :=
  (s.card : ℝ≥0∞)⁻¹ • ∑ i ∈ s, P i

/-- Definitional unfolding of `uniformMixture`. -/
theorem uniformMixture_def (s : Finset ι) (P : ι → Measure Y) :
    uniformMixture s P = (s.card : ℝ≥0∞)⁻¹ • ∑ i ∈ s, P i := by rfl

/-- Evaluation of `uniformMixture s P` on any set `A : Set Y`. -/
@[simp, grind =]
theorem uniformMixture_apply (s : Finset ι) (P : ι → Measure Y) (A : Set Y) :
    uniformMixture s P A = (s.card : ℝ≥0∞)⁻¹ * ∑ i ∈ s, P i A := by
  simp [uniformMixture_def]

/-- The uniform mixture over the empty index set is the zero measure. -/
@[simp, grind =]
theorem uniformMixture_empty (P : ι → Measure Y) : uniformMixture (∅ : Finset ι) P = 0 := by
  simp [uniformMixture_def]

/-- The uniform mixture over a singleton `{i}` equals the component measure `P i`. -/
@[simp, grind =]
theorem uniformMixture_singleton (i : ι) (P : ι → Measure Y) :
    uniformMixture ({i} : Finset ι) P = P i := by
  simp [uniformMixture_def]

/-- The uniform mixture of a constant family over a nonempty finite set recovers the measure. -/
theorem uniformMixture_const {s : Finset ι} (hs : s.Nonempty) (μ : Measure Y) :
    uniformMixture s (fun _ ↦ μ) = μ := by
  ext A _
  rw [uniformMixture_apply, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hs.card_pos.ne') (ENNReal.natCast_ne_top s.card),
    one_mul]

/-- A finite uniform mixture of finite measures is a finite measure. -/
theorem isFiniteMeasure_uniformMixture {s : Finset ι} {P : ι → Measure Y}
    (hP : ∀ i ∈ s, IsFiniteMeasure (P i)) : IsFiniteMeasure (uniformMixture s P) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [uniformMixture_empty]; infer_instance
  · exact ⟨by
      rw [uniformMixture_apply]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr hs.card_pos))
        (ENNReal.sum_lt_top.mpr fun i hi ↦ (hP i hi).measure_univ_lt_top)⟩

/-- A finite uniform mixture of probability measures over a nonempty index set is a probability
measure. -/
theorem isProbabilityMeasure_uniformMixture {s : Finset ι} (hs : s.Nonempty) {P : ι → Measure Y}
    (hP : ∀ i ∈ s, IsProbabilityMeasure (P i)) : IsProbabilityMeasure (uniformMixture s P) :=
  ⟨by
    rw [uniformMixture_apply, Finset.sum_congr rfl fun i hi ↦ (hP i hi).measure_univ,
      Finset.sum_const, nsmul_eq_mul, mul_one,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hs.card_pos.ne')
        (ENNReal.natCast_ne_top s.card)]⟩

/-- Each component scaled by `(|s| : ℝ≥0∞)⁻¹` is dominated by the uniform mixture. -/
theorem smul_le_uniformMixture {s : Finset ι} {i : ι} (hi : i ∈ s) (P : ι → Measure Y) :
    (s.card : ℝ≥0∞)⁻¹ • P i ≤ uniformMixture s P :=
  Measure.le_iff'.mpr fun A ↦ by
    rw [smul_apply, smul_eq_mul, uniformMixture_apply]
    exact mul_le_mul_right (Finset.single_le_sum_of_canonicallyOrdered (f := fun j ↦ P j A) hi) _

/-- Any measure absolutely continuous with respect to one component `P i` (`i ∈ s`) is absolutely
continuous with respect to `uniformMixture s P`. -/
theorem absolutelyContinuous_uniformMixture {s : Finset ι} {i : ι} (hi : i ∈ s)
    {Q : Measure Y} {P : ι → Measure Y} (hQ : Q ≪ P i) : Q ≪ uniformMixture s P :=
  (hQ.trans (Measure.absolutelyContinuous_smul
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top s.card)))).trans
    (Measure.absolutelyContinuous_of_le (smul_le_uniformMixture hi P))

/-- If every component `P i` (`i ∈ s`) is absolutely continuous with respect to `ν`, then so is
`uniformMixture s P`. -/
theorem uniformMixture_absolutelyContinuous {s : Finset ι} {P : ι → Measure Y} {ν : Measure Y}
    (hP : ∀ i ∈ s, P i ≪ ν) : uniformMixture s P ≪ ν :=
  Measure.AbsolutelyContinuous.mk fun A _ hν ↦ by
    rw [uniformMixture_apply, Finset.sum_eq_zero fun i hi ↦ hP i hi hν, mul_zero]

private lemma integrable_sum_measure_iff {s : Finset ι} {P : ι → Measure Y} {f : Y → ℝ} :
    Integrable f (∑ i ∈ s, P i) ↔ ∀ i ∈ s, Integrable f (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, integrable_add_measure, ih]; simp

private lemma integral_sum_measure {s : Finset ι} {P : ι → Measure Y} {f : Y → ℝ}
    (hf : ∀ i ∈ s, Integrable f (P i)) :
    ∫ x, f x ∂∑ i ∈ s, P i = ∑ i ∈ s, ∫ x, f x ∂P i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      integral_add_measure (hf i (Finset.mem_insert_self i t))
        (integrable_sum_measure_iff.mpr fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Integrability with respect to `uniformMixture s P` is equivalent to integrability with respect
to every component `P i` (`i ∈ s`). -/
theorem integrable_uniformMixture_iff {s : Finset ι} {P : ι → Measure Y} {f : Y → ℝ} :
    Integrable f (uniformMixture s P) ↔ ∀ i ∈ s, Integrable f (P i) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · rw [uniformMixture_def, integrable_smul_measure
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top s.card))
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hs.card_pos.ne')),
      integrable_sum_measure_iff]

/-- Integration against `uniformMixture s P` averages the component integrals over `s`. -/
theorem integral_uniformMixture {s : Finset ι} (hs : s.Nonempty) {P : ι → Measure Y} {f : Y → ℝ}
    (hf : ∀ i ∈ s, Integrable f (P i)) :
    ∫ x, f x ∂uniformMixture s P = (∑ i ∈ s, ∫ x, f x ∂P i) / s.card := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  rw [eq_div_iff hcard, uniformMixture_def, integral_smul_measure, integral_sum_measure hf,
    smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_comm, ← mul_assoc,
    mul_inv_cancel₀ hcard, one_mul]

end UniformMixture

/-! ### Reference-measure domination bound for relative entropy -/

section DominationBound

variable {Y : Type*} [MeasurableSpace Y]

private lemma neg_log_nonneg_of_smul_le {P R : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {c : ℝ≥0} (hc : 0 < c) (hle : (c : ℝ≥0∞) • P ≤ R) : 0 ≤ -Real.log (c : ℝ) :=
  neg_nonneg.mpr (Real.log_nonpos (NNReal.coe_pos.mpr hc).le
    (by exact_mod_cast ENNReal.coe_le_one_iff.mp (by simpa using hle Set.univ)))

private lemma klFun_mul_le_of_le_inv {r v c : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) (hvc : v ≤ c⁻¹) :
    klFun (r * v) ≤ v * klFun r + r * v * (-Real.log c) + 1 := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp only [zero_mul, klFun_zero]; linarith [mul_nonneg hv (klFun_nonneg le_rfl)]
  rcases hv.eq_or_lt with rfl | hv_pos
  · simp only [mul_zero, zero_mul, klFun_zero, zero_add, le_refl]
  · have hlog : Real.log v ≤ -Real.log c := by simpa [Real.log_inv] using Real.log_le_log hv_pos hvc
    have hmul : r * v * Real.log (r * v) ≤ r * v * Real.log r + r * v * (-Real.log c) := by
      rw [Real.log_mul hr_pos.ne' hv_pos.ne', mul_add]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hlog (mul_pos hr_pos hv_pos).le) _
    rw [klFun_apply, klFun_apply]; nlinarith

private lemma rnDeriv_le_inv_of_smul_le {P R : Measure Y} [SigmaFinite P] [SigmaFinite R]
    {c : ℝ≥0} (hc : 0 < c) (hle : (c : ℝ≥0∞) • P ≤ R) :
    ∀ᵐ x ∂R, P.rnDeriv R x ≤ (c : ℝ≥0∞)⁻¹ := by
  have hPR : P ≪ R := (Measure.absolutelyContinuous_smul (ENNReal.coe_ne_zero.mpr hc.ne')).trans
    (Measure.absolutelyContinuous_of_le hle)
  have hmul : ∀ᵐ x ∂R, (c : ℝ≥0∞) * P.rnDeriv R x ≤ 1 := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (by fun_prop) fun A _ _ ↦ ?_
    rw [lintegral_const_mul _ (by fun_prop), Measure.setLIntegral_rnDeriv hPR]
    simpa [smul_apply, smul_eq_mul] using hle A
  filter_upwards [hmul] with x hx
  exact ENNReal.le_inv_iff_mul_le.mpr (mul_comm (P.rnDeriv R x) c ▸ hx)

/-- **Reference-measure domination bound for relative entropy**: if probability measures `P` and `R`
satisfy `(c : ℝ≥0∞) • P ≤ R` with `0 < c`, then for every probability measure `Q`,
`klDiv Q R ≤ ENNReal.ofReal (-Real.log c) + klDiv Q P`. -/
theorem klDiv_le_of_smul_le_right {Q P R : Measure Y}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {c : ℝ≥0} (hc : 0 < c) (hle : (c : ℝ≥0∞) • P ≤ R) :
    klDiv Q R ≤ ENNReal.ofReal (-Real.log c) + klDiv Q P := by
  by_cases htop : klDiv Q P = ∞
  · simp [htop]
  obtain ⟨hQP, hintQP⟩ := klDiv_ne_top_iff.mp htop
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc.ne'
  have hlog_nonneg : 0 ≤ -Real.log (c : ℝ) := neg_log_nonneg_of_smul_le hc hle
  have hPR : P ≪ R := (Measure.absolutelyContinuous_smul hc0).trans
    (Measure.absolutelyContinuous_of_le hle)
  have hQR : Q ≪ R := hQP.trans hPR
  have hrn_le := rnDeriv_le_inv_of_smul_le hc hle
  have hfin_QR : klDiv Q R ≠ ∞ := by
    have hae : ∀ᵐ x ∂R, ENNReal.ofReal (klFun (Q.rnDeriv R x).toReal) ≤
        P.rnDeriv R x * ENNReal.ofReal (klFun (Q.rnDeriv P x).toReal) +
          Q.rnDeriv R x * ENNReal.ofReal (-Real.log c) + 1 := by
      filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := R) hQP, hrn_le,
        Measure.rnDeriv_lt_top P R, Measure.rnDeriv_lt_top Q R] with x hchain hle_x hlt2 hlt3
      have hprod : (Q.rnDeriv R x).toReal = (Q.rnDeriv P x).toReal * (P.rnDeriv R x).toReal := by
        rw [← hchain, Pi.mul_apply, ENNReal.toReal_mul]
      have hvc : (P.rnDeriv R x).toReal ≤ (c : ℝ)⁻¹ := by
        simpa [ENNReal.toReal_inv] using ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hc0) hle_x
      have hpt := hprod ▸ klFun_mul_le_of_le_inv (r := (Q.rnDeriv P x).toReal)
        ENNReal.toReal_nonneg ENNReal.toReal_nonneg hvc
      have hk1 : 0 ≤ klFun (Q.rnDeriv P x).toReal := klFun_nonneg ENNReal.toReal_nonneg
      refine (ENNReal.ofReal_le_ofReal hpt).trans_eq ?_
      rw [ENNReal.ofReal_add (by positivity) zero_le_one,
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_one, ENNReal.ofReal_toReal hlt2.ne, ENNReal.ofReal_toReal hlt3.ne]
    refine ne_top_of_le_ne_top (by simp [htop] :
        klDiv Q P + ENNReal.ofReal (-Real.log c) + 1 ≠ ∞) ?_
    rw [klDiv_eq_lintegral_klFun_of_ac hQR]
    refine (lintegral_mono_ae hae).trans_eq ?_
    rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
      lintegral_rnDeriv_mul hPR (by fun_prop), ← klDiv_eq_lintegral_klFun_of_ac hQP,
      lintegral_mul_const _ (by fun_prop), Measure.lintegral_rnDeriv hQR,
      measure_univ, one_mul, lintegral_one, measure_univ]
  obtain ⟨_, hintQR⟩ := klDiv_ne_top_iff.mp hfin_QR
  have hllr_le : ∀ᵐ x ∂Q, llr Q R x ≤ llr Q P x + (-Real.log c) := by
    filter_upwards [TauCeti.llr_add_llr hQP hQR, hQR.ae_le hrn_le, Measure.rnDeriv_pos hQR,
      hQR.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := R) hQP),
      hQR.ae_le (Measure.rnDeriv_lt_top P R)] with x hadd hle_x hpos hchain hlt
    rw [← hadd, Pi.add_apply]
    have hne0 : P.rnDeriv R x ≠ 0 := fun h0 ↦ by
      rw [← hchain, Pi.mul_apply, h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
    have hPle : (P.rnDeriv R x).toReal ≤ (c : ℝ)⁻¹ := by
      simpa [ENNReal.toReal_inv] using ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hc0) hle_x
    have hlog : llr P R x ≤ -Real.log c := by
      rw [llr_def]
      simpa [Real.log_inv] using Real.log_le_log (ENNReal.toReal_pos hne0 hlt.ne) hPle
    linarith
  have hint_le : (klDiv Q R).toReal ≤ -Real.log c + (klDiv Q P).toReal := by
    rw [toReal_klDiv_of_measure_eq hQR (by simp), toReal_klDiv_of_measure_eq hQP (by simp)]
    have hmono := integral_mono_ae hintQR (hintQP.add (integrable_const (-Real.log c))) hllr_le
    simp only [Pi.add_apply] at hmono
    rw [integral_add hintQP (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul] at hmono
    linarith
  rw [← ENNReal.ofReal_toReal hfin_QR, ← ENNReal.ofReal_toReal htop,
    ← ENNReal.ofReal_add hlog_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hint_le

/-- Finiteness transfer under reference-measure domination: if `(c : ℝ≥0∞) • P ≤ R` (`0 < c`)
for probability measures `P, R` and `klDiv Q P ≠ ∞`, then `klDiv Q R ≠ ∞`. -/
theorem klDiv_ne_top_of_smul_le_right {Q P R : Measure Y}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {c : ℝ≥0} (hc : 0 < c) (hle : (c : ℝ≥0∞) • P ≤ R) (hfin : klDiv Q P ≠ ∞) :
    klDiv Q R ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfin⟩)
    (klDiv_le_of_smul_le_right hc hle)

/-- Real-valued reference-measure domination bound: if `(c : ℝ≥0∞) • P ≤ R` (`0 < c`) for
probability measures `P, R` and `klDiv Q P ≠ ∞`, then
`(klDiv Q R).toReal ≤ -Real.log c + (klDiv Q P).toReal`. -/
theorem toReal_klDiv_le_of_smul_le_right {Q P R : Measure Y}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {c : ℝ≥0} (hc : 0 < c) (hle : (c : ℝ≥0∞) • P ≤ R) (hfin : klDiv Q P ≠ ∞) :
    (klDiv Q R).toReal ≤ -Real.log c + (klDiv Q P).toReal := by
  have hmono := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfin⟩)
    (klDiv_le_of_smul_le_right (Q := Q) hc hle)
  rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin,
    ENNReal.toReal_ofReal (neg_log_nonneg_of_smul_le hc hle)] at hmono

end DominationBound

/-! ### Yang–Barron mixture covering bounds and Golden Formula -/

section YangBarron

variable {Y ι κ : Type*} [MeasurableSpace Y]

/-- **Yang–Barron pointwise mixture covering bound**: for any probability measure `Q`, any family
of probability measures `P` on `s`, and any `l ∈ s`,
`klDiv Q (uniformMixture s P) ≤ ENNReal.ofReal (Real.log s.card) + klDiv Q (P l)`. -/
theorem klDiv_uniformMixture_le {s : Finset ι} {l : ι} (hl : l ∈ s)
    {Q : Measure Y} {P : ι → Measure Y} [IsProbabilityMeasure Q]
    (hP : ∀ j ∈ s, IsProbabilityMeasure (P j)) :
    klDiv Q (uniformMixture s P) ≤ ENNReal.ofReal (Real.log s.card) + klDiv Q (P l) := by
  have hs : s.Nonempty := ⟨l, hl⟩
  have : IsProbabilityMeasure (P l) := hP l hl
  have : IsProbabilityMeasure (uniformMixture s P) := isProbabilityMeasure_uniformMixture hs hP
  let c : ℝ≥0 := (s.card : ℝ≥0)⁻¹
  have hc : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr hs.card_pos)
  have hc_coe : (c : ℝ≥0∞) = (s.card : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr hs.card_pos.ne'), ENNReal.coe_natCast]
  simpa [c, Real.log_inv] using
    klDiv_le_of_smul_le_right (Q := Q) hc (hc_coe ▸ smul_le_uniformMixture hl P)

/-- Every component of a finite uniform mixture of probability measures lies at relative entropy at
most `log |s|` from the mixture. -/
theorem klDiv_uniformMixture_self_le {s : Finset ι} {l : ι} (hl : l ∈ s)
    {P : ι → Measure Y} (hP : ∀ j ∈ s, IsProbabilityMeasure (P j)) :
    klDiv (P l) (uniformMixture s P) ≤ ENNReal.ofReal (Real.log s.card) := by
  have : IsProbabilityMeasure (P l) := hP l hl
  simpa using klDiv_uniformMixture_le hl hP (Q := P l)

/-- If at least one component `P l` (`l ∈ s`) has finite `klDiv Q (P l)`, then
`klDiv Q (uniformMixture s P)` is finite. -/
theorem klDiv_uniformMixture_ne_top {s : Finset ι} {Q : Measure Y} {P : ι → Measure Y}
    [IsProbabilityMeasure Q] (hP : ∀ j ∈ s, IsProbabilityMeasure (P j))
    (hex : ∃ l ∈ s, klDiv Q (P l) ≠ ∞) : klDiv Q (uniformMixture s P) ≠ ∞ := by
  obtain ⟨l, hl, hfin⟩ := hex
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfin⟩)
    (klDiv_uniformMixture_le hl hP)

/-- Real-valued Yang–Barron pointwise covering bound: if `l ∈ s` and `klDiv Q (P l) ≠ ∞`, then
`(klDiv Q (uniformMixture s P)).toReal ≤ Real.log s.card + (klDiv Q (P l)).toReal`. -/
theorem toReal_klDiv_uniformMixture_le {s : Finset ι} {l : ι} (hl : l ∈ s)
    {Q : Measure Y} {P : ι → Measure Y} [IsProbabilityMeasure Q]
    (hP : ∀ j ∈ s, IsProbabilityMeasure (P j)) (hfin : klDiv Q (P l) ≠ ∞) :
    (klDiv Q (uniformMixture s P)).toReal ≤ Real.log s.card + (klDiv Q (P l)).toReal := by
  have hmono := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfin⟩)
    (klDiv_uniformMixture_le hl hP (Q := Q))
  rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin,
    ENNReal.toReal_ofReal (Real.log_natCast_nonneg s.card)] at hmono

/-- **Average Yang–Barron mixture covering bound**: if every `Q k` (`k ∈ I`) is covered within KL
divergence `ε` by some `P l` (`l ∈ J`), then the average KL divergence from `Q k` to the uniform
cover mixture `uniformMixture J P` is at most `log |J| + ε`. -/
theorem avg_klDiv_uniformMixture_le {I : Finset ι} (hI : I.Nonempty) {J : Finset κ}
    {Q : ι → Measure Y} {P : κ → Measure Y}
    (hQ : ∀ k ∈ I, IsProbabilityMeasure (Q k)) (hP : ∀ l ∈ J, IsProbabilityMeasure (P l))
    {ε : ℝ} (hcover : ∀ k ∈ I, ∃ l ∈ J, klDiv (Q k) (P l) ≠ ∞ ∧ (klDiv (Q k) (P l)).toReal ≤ ε) :
    (∑ k ∈ I, (klDiv (Q k) (uniformMixture J P)).toReal) / I.card ≤ Real.log J.card + ε := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hI.card_pos)]
  calc ∑ k ∈ I, (klDiv (Q k) (uniformMixture J P)).toReal
      ≤ ∑ _k ∈ I, (Real.log J.card + ε) := Finset.sum_le_sum fun k hk ↦ by
        have : IsProbabilityMeasure (Q k) := hQ k hk
        obtain ⟨l, hl, hfin, hle⟩ := hcover k hk
        exact (toReal_klDiv_uniformMixture_le hl hP hfin).trans (add_le_add_right hle _)
    _ = (Real.log J.card + ε) * I.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Exact finiteness characterization for the KL divergence from a finite uniform mixture
`uniformMixture I Q` to a probability measure `ν`: it is finite if and only if every component
`klDiv (Q k) ν` (`k ∈ I`) is finite. -/
theorem klDiv_uniformMixture_left_ne_top_iff {I : Finset ι} (hI : I.Nonempty)
    {Q : ι → Measure Y} (hQ : ∀ k ∈ I, IsProbabilityMeasure (Q k))
    {ν : Measure Y} [IsProbabilityMeasure ν] :
    klDiv (uniformMixture I Q) ν ≠ ∞ ↔ ∀ k ∈ I, klDiv (Q k) ν ≠ ∞ := by
  classical
  have : IsProbabilityMeasure (uniformMixture I Q) := isProbabilityMeasure_uniformMixture hI hQ
  refine ⟨fun htop k hk ↦ ?_, fun hall ↦ ?_⟩
  · have : IsProbabilityMeasure (Q k) := hQ k hk
    obtain ⟨hQbarν, hint_Qbar⟩ := klDiv_ne_top_iff.mp htop
    have hQQbar : Q k ≪ uniformMixture I Q := absolutelyContinuous_uniformMixture hk .rfl
    have hfin_k : klDiv (Q k) (uniformMixture I Q) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (klDiv_uniformMixture_self_le hk hQ)
    exact klDiv_ne_top (hQQbar.trans hQbarν)
      ((integrable_congr (TauCeti.llr_add_llr hQQbar (hQQbar.trans hQbarν))).mp
        ((klDiv_ne_top_iff.mp hfin_k).2.add ((integrable_uniformMixture_iff.mp hint_Qbar) k hk)))
  · let w : ι → ℝ≥0 := fun _ ↦ (I.card : ℝ≥0)⁻¹
    have hcard0 : (I.card : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hI.card_pos.ne'
    have hw : ∑ k ∈ I, w k = 1 := by simp [w, mul_inv_cancel₀ hcard0]
    let μ' : ι → Measure Y := fun k ↦ if k ∈ I then Q k else 0
    have : ∀ k : ι, IsFiniteMeasure (μ' k) := fun k ↦ by
      by_cases hk : k ∈ I
      · simp only [μ', hk, ↓reduceIte]; have := hQ k hk; infer_instance
      · simp only [μ', hk, ↓reduceIte]; infer_instance
    have hmix_eq : uniformMixture I Q = ∑ k ∈ I, w k • μ' k := by
      rw [uniformMixture_def, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k hk ↦ by
        simp [w, μ', hk, ← Measure.coe_nnreal_smul, ENNReal.coe_inv hcard0]
    have hν_eq : ν = ∑ k ∈ I, w k • ν := by rw [← Finset.sum_smul, hw, one_smul]
    have hle := klDiv_finset_sum_le (s := I) (w := w) hw (μ := μ') (ν := fun _ ↦ ν)
    rw [← hmix_eq, ← hν_eq] at hle
    refine ne_top_of_le_ne_top (ENNReal.sum_lt_top.mpr fun k hk ↦ ?_).ne hle
    exact (ENNReal.mul_ne_top ENNReal.coe_ne_top (by simpa [μ', hk] using hall k hk)).lt_top

/-- **KL centroid identity (Golden Formula, real form)**: for a nonempty finite family of
probability measures `(Q k)_{k ∈ I}` with uniform mixture `Q̄ := uniformMixture I Q` and any
probability measure `ν` satisfying `klDiv (Q k) ν ≠ ∞` for all `k ∈ I`,
`(∑ k ∈ I, (klDiv (Q k) Q̄).toReal) / |I| + (klDiv Q̄ ν).toReal =
  (∑ k ∈ I, (klDiv (Q k) ν).toReal) / |I|`. -/
theorem avg_klDiv_uniformMixture_add_eq {I : Finset ι} (hI : I.Nonempty)
    {Q : ι → Measure Y} (hQ : ∀ k ∈ I, IsProbabilityMeasure (Q k))
    {ν : Measure Y} [IsProbabilityMeasure ν] (hfin : ∀ k ∈ I, klDiv (Q k) ν ≠ ∞) :
    (∑ k ∈ I, (klDiv (Q k) (uniformMixture I Q)).toReal) / I.card +
        (klDiv (uniformMixture I Q) ν).toReal =
      (∑ k ∈ I, (klDiv (Q k) ν).toReal) / I.card := by
  have : IsProbabilityMeasure (uniformMixture I Q) := isProbabilityMeasure_uniformMixture hI hQ
  obtain ⟨hQbarν, hint_Qbar⟩ :=
    klDiv_ne_top_iff.mp ((klDiv_uniformMixture_left_ne_top_iff hI hQ).mpr hfin)
  have hterm : ∀ k ∈ I,
      (klDiv (Q k) (uniformMixture I Q)).toReal + ∫ x, llr (uniformMixture I Q) ν x ∂Q k =
        (klDiv (Q k) ν).toReal := fun k hk ↦ by
    have : IsProbabilityMeasure (Q k) := hQ k hk
    have hQQbar : Q k ≪ uniformMixture I Q := absolutelyContinuous_uniformMixture hk .rfl
    have hQν : Q k ≪ ν := (klDiv_ne_top_iff.mp (hfin k hk)).1
    have hfin_k : klDiv (Q k) (uniformMixture I Q) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (klDiv_uniformMixture_self_le hk hQ)
    rw [toReal_klDiv_of_measure_eq hQQbar (by simp), toReal_klDiv_of_measure_eq hQν (by simp),
      ← integral_add (klDiv_ne_top_iff.mp hfin_k).2
        ((integrable_uniformMixture_iff.mp hint_Qbar) k hk)]
    exact integral_congr_ae (TauCeti.llr_add_llr hQQbar hQν)
  rw [toReal_klDiv_of_measure_eq hQbarν (by simp),
    integral_uniformMixture hI (integrable_uniformMixture_iff.mp hint_Qbar),
    ← add_div, ← Finset.sum_add_distrib]
  exact congrArg (· / (I.card : ℝ)) (Finset.sum_congr rfl hterm)

/-- **KL centroid identity (Golden Formula, unconditional `ℝ≥0∞` form)**: without any finiteness
assumption, for a nonempty finite family of probability measures `(Q k)_{k ∈ I}` and any
probability measure `ν`,
`(|I| : ℝ≥0∞)⁻¹ * ∑ k ∈ I, klDiv (Q k) (uniformMixture I Q) + klDiv (uniformMixture I Q) ν =
  (|I| : ℝ≥0∞)⁻¹ * ∑ k ∈ I, klDiv (Q k) ν`. -/
theorem avg_klDiv_uniformMixture_ennreal_add_eq {I : Finset ι} (hI : I.Nonempty)
    {Q : ι → Measure Y} (hQ : ∀ k ∈ I, IsProbabilityMeasure (Q k))
    {ν : Measure Y} [IsProbabilityMeasure ν] :
    (I.card : ℝ≥0∞)⁻¹ * ∑ k ∈ I, klDiv (Q k) (uniformMixture I Q) +
        klDiv (uniformMixture I Q) ν =
      (I.card : ℝ≥0∞)⁻¹ * ∑ k ∈ I, klDiv (Q k) ν := by
  by_cases hfin : ∀ k ∈ I, klDiv (Q k) ν ≠ ∞
  · have hbar := (klDiv_uniformMixture_left_ne_top_iff hI hQ).mpr hfin
    have hself : ∀ k ∈ I, klDiv (Q k) (uniformMixture I Q) ≠ ∞ := fun k hk ↦
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (klDiv_uniformMixture_self_le hk hQ)
    have hinv_top : (I.card : ℝ≥0∞)⁻¹ ≠ ∞ :=
      ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hI.card_pos.ne')
    have hsum₁ : ∑ k ∈ I, klDiv (Q k) (uniformMixture I Q) ≠ ∞ :=
      (ENNReal.sum_lt_top.mpr fun k hk ↦ (hself k hk).lt_top).ne
    have hsum₂ : ∑ k ∈ I, klDiv (Q k) ν ≠ ∞ :=
      (ENNReal.sum_lt_top.mpr fun k hk ↦ (hfin k hk).lt_top).ne
    refine (ENNReal.toReal_eq_toReal_iff'
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hinv_top hsum₁, hbar⟩)
      (ENNReal.mul_ne_top hinv_top hsum₂)).mp ?_
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top hinv_top hsum₁) hbar,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum hself, ENNReal.toReal_sum hfin, inv_mul_eq_div, inv_mul_eq_div]
    exact avg_klDiv_uniformMixture_add_eq hI hQ hfin
  · have hbar_top : klDiv (uniformMixture I Q) ν = ∞ := by
      by_contra hne; exact hfin ((klDiv_uniformMixture_left_ne_top_iff hI hQ).mp hne)
    push Not at hfin
    obtain ⟨k, hk, htop⟩ := hfin
    have hsum_top : ∑ j ∈ I, klDiv (Q j) ν = ∞ :=
      top_unique (htop ▸ Finset.single_le_sum_of_canonicallyOrdered (f := fun j ↦ klDiv (Q j) ν) hk)
    rw [hbar_top, add_top, hsum_top,
      ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top I.card))]

/-- **KL centroid optimality inequality**: for any nonempty finite family of probability measures
`(Q k)_{k ∈ I}`, the uniform mixture `uniformMixture I Q` minimizes the average relative entropy
`(∑ k ∈ I, (klDiv (Q k) ν).toReal) / |I|` over all probability measures `ν` with finite component
divergences. -/
theorem avg_klDiv_uniformMixture_self_le {I : Finset ι} (hI : I.Nonempty)
    {Q : ι → Measure Y} (hQ : ∀ k ∈ I, IsProbabilityMeasure (Q k))
    {ν : Measure Y} [IsProbabilityMeasure ν] (hfin : ∀ k ∈ I, klDiv (Q k) ν ≠ ∞) :
    (∑ k ∈ I, (klDiv (Q k) (uniformMixture I Q)).toReal) / I.card ≤
      (∑ k ∈ I, (klDiv (Q k) ν).toReal) / I.card := by
  linarith [avg_klDiv_uniformMixture_add_eq hI hQ hfin,
    ENNReal.toReal_nonneg (a := klDiv (uniformMixture I Q) ν)]

/-- **KL centroid optimality inequality (unconditional `ℝ≥0∞` form)**: without any finiteness
assumption, the uniform mixture `uniformMixture I Q` minimizes the extended-nonnegative average
`(|I| : ℝ≥0∞)⁻¹ * ∑ k ∈ I, klDiv (Q k) ν` over all probability measures `ν`. -/
theorem avg_klDiv_uniformMixture_ennreal_self_le {I : Finset ι} (hI : I.Nonempty)
    {Q : ι → Measure Y} (hQ : ∀ k ∈ I, IsProbabilityMeasure (Q k))
    {ν : Measure Y} [IsProbabilityMeasure ν] :
    (I.card : ℝ≥0∞)⁻¹ * ∑ k ∈ I, klDiv (Q k) (uniformMixture I Q) ≤
      (I.card : ℝ≥0∞)⁻¹ * ∑ k ∈ I, klDiv (Q k) ν := by
  rw [← avg_klDiv_uniformMixture_ennreal_add_eq hI hQ (ν := ν)]
  exact le_self_add

/-- **Yang–Barron mutual-information covering theorem**: if every `Q k` (`k ∈ I`) lies within KL
divergence `ε` of some cover element `P l` (`l ∈ J`), then the mutual information (average KL
divergence of `Q k` to the true uniform mixture `uniformMixture I Q`) satisfies
`(∑ k ∈ I, (klDiv (Q k) (uniformMixture I Q)).toReal) / |I| ≤ log |J| + ε`. -/
theorem avg_klDiv_uniformMixture_self_le_log_add {I : Finset ι} (hI : I.Nonempty) {J : Finset κ}
    {Q : ι → Measure Y} {P : κ → Measure Y}
    (hQ : ∀ k ∈ I, IsProbabilityMeasure (Q k)) (hP : ∀ l ∈ J, IsProbabilityMeasure (P l))
    {ε : ℝ} (hcover : ∀ k ∈ I, ∃ l ∈ J, klDiv (Q k) (P l) ≠ ∞ ∧ (klDiv (Q k) (P l)).toReal ≤ ε) :
    (∑ k ∈ I, (klDiv (Q k) (uniformMixture I Q)).toReal) / I.card ≤ Real.log J.card + ε := by
  have ⟨k₀, hk₀⟩ := hI
  obtain ⟨l₀, hl₀, _, _⟩ := hcover k₀ hk₀
  have : IsProbabilityMeasure (uniformMixture J P) :=
    isProbabilityMeasure_uniformMixture ⟨l₀, hl₀⟩ hP
  have hfin : ∀ k ∈ I, klDiv (Q k) (uniformMixture J P) ≠ ∞ := fun k hk ↦ by
    have : IsProbabilityMeasure (Q k) := hQ k hk
    obtain ⟨l, hl, hfl, _⟩ := hcover k hk
    exact klDiv_uniformMixture_ne_top hP ⟨l, hl, hfl⟩
  exact (avg_klDiv_uniformMixture_self_le hI hQ hfin).trans
    (avg_klDiv_uniformMixture_le hI hQ hP hcover)

end YangBarron

/-! ### Gaussian product / regression corollary -/

section GaussianCovering

variable {α ι κ : Type*} [Fintype α]

/-- Real-valued equal-variance specialization of `toReal_klDiv_pi_gaussianReal`: for common
nonzero coordinate variance `v : ℝ≥0`, the relative entropy between two finite products of real
Gaussians equals `(∑ a, (m₁ a - m₂ a) ^ 2) / (2 * v)`. -/
theorem toReal_klDiv_pi_gaussianReal_same_var (m₁ m₂ : α → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (klDiv (Measure.pi fun a : α ↦ gaussianReal (m₁ a) v)
        (Measure.pi fun a : α ↦ gaussianReal (m₂ a) v)).toReal =
      (∑ a : α, (m₁ a - m₂ a) ^ 2) / (2 * (v : ℝ)) := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  rw [toReal_klDiv_pi_gaussianReal m₁ m₂ (fun _ ↦ hv) (fun _ ↦ hv)]
  have hterm : ∀ a : α,
      Real.log ((v : ℝ) / v) + ((v : ℝ) + (m₁ a - m₂ a) ^ 2) / v - 1 =
        (m₁ a - m₂ a) ^ 2 / v := fun a ↦ by
    rw [div_self hv', Real.log_one, zero_add]; field_simp [hv']; ring
  simp_rw [hterm, ← Finset.sum_div]; ring

/-- Any nondegenerate product Gaussian has finite relative entropy against any nonempty finite
uniform mixture of product Gaussians of the same variance `v ≠ 0`. -/
theorem klDiv_pi_gaussianReal_uniformMixture_ne_top {v : ℝ≥0} (hv : v ≠ 0) (m : α → ℝ)
    {J : Finset κ} (hJ : J.Nonempty) (ν : κ → α → ℝ) :
    klDiv (Measure.pi fun a : α ↦ gaussianReal (m a) v)
        (uniformMixture J fun l ↦ Measure.pi fun a : α ↦ gaussianReal (ν l a) v) ≠ ∞ := by
  obtain ⟨l, hl⟩ := hJ
  exact klDiv_uniformMixture_ne_top (fun _ _ ↦ inferInstance)
    ⟨l, hl, klDiv_pi_gaussianReal_ne_top m (ν l) (fun _ ↦ hv) (fun _ ↦ hv)⟩

private lemma gaussian_klCover_of_sq_cover {v : ℝ≥0} (hv : v ≠ 0) {I : Finset ι} {J : Finset κ}
    {μ : ι → α → ℝ} {ν : κ → α → ℝ} {ε : ℝ}
    (hcover : ∀ k ∈ I, ∃ l ∈ J, ∑ a : α, (μ k a - ν l a) ^ 2 ≤ ε) :
    ∀ k ∈ I, ∃ l ∈ J,
      klDiv (Measure.pi fun a : α ↦ gaussianReal (μ k a) v)
        (Measure.pi fun a : α ↦ gaussianReal (ν l a) v) ≠ ∞ ∧
      (klDiv (Measure.pi fun a : α ↦ gaussianReal (μ k a) v)
        (Measure.pi fun a : α ↦ gaussianReal (ν l a) v)).toReal ≤ ε / (2 * (v : ℝ)) := by
  intro k hk
  obtain ⟨l, hl, hsq⟩ := hcover k hk
  refine ⟨l, hl, klDiv_pi_gaussianReal_ne_top (μ k) (ν l) (fun _ ↦ hv) (fun _ ↦ hv), ?_⟩
  rw [toReal_klDiv_pi_gaussianReal_same_var (μ k) (ν l) hv]
  exact div_le_div_of_nonneg_right hsq (by positivity)

/-- **Gaussian product covering bound against the cover mixture**: if the mean vectors
`(μ k)_{k ∈ I}` are covered within squared Euclidean distance `ε` by `(ν l)_{l ∈ J}`, then the
average relative entropy of `Q k = ⨂_a N(μ k a, v)` against `uniformMixture J P` is at most
`log |J| + ε / (2 * v)`. -/
theorem avg_klDiv_pi_gaussianReal_uniformMixture_le {v : ℝ≥0} (hv : v ≠ 0)
    {I : Finset ι} (hI : I.Nonempty) {J : Finset κ} (μ : ι → α → ℝ) (ν : κ → α → ℝ) {ε : ℝ}
    (hcover : ∀ k ∈ I, ∃ l ∈ J, ∑ a : α, (μ k a - ν l a) ^ 2 ≤ ε) :
    (∑ k ∈ I, (klDiv (Measure.pi fun a : α ↦ gaussianReal (μ k a) v)
        (uniformMixture J fun l ↦ Measure.pi fun a : α ↦ gaussianReal (ν l a) v)).toReal) /
        I.card ≤
      Real.log J.card + ε / (2 * (v : ℝ)) :=
  avg_klDiv_uniformMixture_le hI (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance)
    (gaussian_klCover_of_sq_cover hv hcover)

/-- **Gaussian product mutual-information covering bound**: under the same squared Euclidean
`ε`-cover `(ν l)_{l ∈ J}` of the mean vectors `(μ k)_{k ∈ I}`, the average relative entropy of
`Q k = ⨂_a N(μ k a, v)` against the true uniform mixture `uniformMixture I Q` is at most
`log |J| + ε / (2 * v)`. -/
theorem avg_klDiv_pi_gaussianReal_uniformMixture_self_le {v : ℝ≥0} (hv : v ≠ 0)
    {I : Finset ι} (hI : I.Nonempty) {J : Finset κ} (μ : ι → α → ℝ) (ν : κ → α → ℝ) {ε : ℝ}
    (hcover : ∀ k ∈ I, ∃ l ∈ J, ∑ a : α, (μ k a - ν l a) ^ 2 ≤ ε) :
    (∑ k ∈ I, (klDiv (Measure.pi fun a : α ↦ gaussianReal (μ k a) v)
        (uniformMixture I fun j ↦ Measure.pi fun a : α ↦ gaussianReal (μ j a) v)).toReal) /
        I.card ≤
      Real.log J.card + ε / (2 * (v : ℝ)) :=
  avg_klDiv_uniformMixture_self_le_log_add hI (J := J)
    (P := fun l ↦ Measure.pi fun a : α ↦ gaussianReal (ν l a) v)
    (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance) (gaussian_klCover_of_sq_cover hv hcover)

end GaussianCovering

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma uniformMixture_bool_dirac_eq :
    uniformMixture (Finset.univ : Finset Bool) Measure.dirac =
      (2⁻¹ : ℝ≥0) • Measure.dirac false + (2⁻¹ : ℝ≥0) • Measure.dirac true := by
  ext A _
  rw [uniformMixture_apply, Finset.card_univ, Fintype.card_bool, Fintype.sum_bool,
    add_apply, smul_apply, smul_apply, ENNReal.smul_def, ENNReal.smul_def,
    smul_eq_mul, smul_eq_mul, Nat.cast_two, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat,
    add_comm (Measure.dirac true A), mul_add]

/-- Tightness witness on `Bool`: the KL divergence from `Measure.dirac false` to the uniform
mixture of `Measure.dirac false` and `Measure.dirac true` attains `ENNReal.ofReal (Real.log 2)`. -/
theorem klDiv_dirac_false_uniformMixture_bool :
    klDiv (Measure.dirac false) (uniformMixture (Finset.univ : Finset Bool) Measure.dirac) =
      ENNReal.ofReal (Real.log 2) :=
  uniformMixture_bool_dirac_eq ▸ klDiv_dirac_midpoint_of_ne Bool.false_ne_true

/-- Real-valued tightness witness on `Bool`: exact equality
`(klDiv (Measure.dirac false) (uniformMixture Finset.univ Measure.dirac)).toReal = Real.log 2`. -/
theorem toReal_klDiv_dirac_false_uniformMixture_bool :
    (klDiv (Measure.dirac false)
      (uniformMixture (Finset.univ : Finset Bool) Measure.dirac)).toReal = Real.log 2 := by
  rw [klDiv_dirac_false_uniformMixture_bool,
    ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]

/-- Average mutual-information tightness witness on `Bool`: the uniform mixture of the two
orthogonal Dirac masses achieves exact equality `log 2` in the Yang–Barron covering bound. -/
theorem avg_klDiv_dirac_uniformMixture_bool :
    (∑ b : Bool, (klDiv (Measure.dirac b)
        (uniformMixture (Finset.univ : Finset Bool) Measure.dirac)).toReal) /
        (Finset.univ : Finset Bool).card =
      Real.log 2 := by
  have htrue : klDiv (Measure.dirac true)
      (uniformMixture (Finset.univ : Finset Bool) Measure.dirac) =
        ENNReal.ofReal (Real.log 2) := by
    rw [uniformMixture_bool_dirac_eq, add_comm]
    exact klDiv_dirac_midpoint_of_ne Bool.false_ne_true.symm
  rw [Fintype.sum_bool, htrue, klDiv_dirac_false_uniformMixture_bool,
    ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num)),
    Finset.card_univ, Fintype.card_bool]
  norm_num

/-- Strict slack witness on `Bool`: an identical-component mixture `fun _ : Bool ↦ Q` equals `Q`,
so the KL divergence vanishes (`0`). -/
theorem toReal_klDiv_uniformMixture_const_bool (Q : Measure Bool) [IsProbabilityMeasure Q] :
    (klDiv Q (uniformMixture (Finset.univ : Finset Bool) (fun _ : Bool ↦ Q))).toReal = 0 := by
  rw [uniformMixture_const Finset.univ_nonempty, klDiv_self, ENNReal.toReal_zero]

/-- Strict inequality witnessing slack in the Yang–Barron bound: for an identical-component cover on
`Bool`, `(klDiv Q (uniformMixture Finset.univ (fun _ : Bool ↦ Q))).toReal = 0 < Real.log 2`. -/
theorem toReal_klDiv_uniformMixture_const_bool_lt (Q : Measure Bool) [IsProbabilityMeasure Q] :
    (klDiv Q (uniformMixture (Finset.univ : Finset Bool) (fun _ : Bool ↦ Q))).toReal <
      Real.log 2 := by
  rw [toReal_klDiv_uniformMixture_const_bool]; exact Real.log_pos (by norm_num)

/-- Gaussian covering witness on `ℝ`: for the two unit-variance Gaussians `gaussianReal 0 1` and
`gaussianReal 1 1`, every component has finite KL divergence to their uniform mixture, the average
KL divergence is strictly positive, the 1-point midpoint cover `{gaussianReal (1 / 2) 1}` certifies
the Yang–Barron bound `≤ 1 / 8`, and `1 / 8 < log 2` shows strict improvement over `log 2`. -/
theorem gaussianPair_uniformMixture_witness :
    let Q : Bool → Measure ℝ := fun b ↦ gaussianReal (if b then 1 else 0) 1
    (∀ b : Bool, klDiv (Q b) (uniformMixture Finset.univ Q) ≠ ∞) ∧
    0 < (∑ b : Bool, (klDiv (Q b) (uniformMixture Finset.univ Q)).toReal) / 2 ∧
    (∑ b : Bool, (klDiv (Q b) (uniformMixture Finset.univ Q)).toReal) / 2 ≤ 1 / 8 ∧
    (1 / 8 : ℝ) < Real.log 2 := by
  intro Q
  have hQ : ∀ b ∈ (Finset.univ : Finset Bool), IsProbabilityMeasure (Q b) := fun _ _ ↦ inferInstance
  have hfin : ∀ b : Bool, klDiv (Q b) (uniformMixture Finset.univ Q) ≠ ∞ := fun b ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (klDiv_uniformMixture_self_le (Finset.mem_univ b) hQ)
  have : IsProbabilityMeasure (uniformMixture Finset.univ Q) :=
    isProbabilityMeasure_uniformMixture Finset.univ_nonempty hQ
  have hmean_ne : Q false ≠ uniformMixture Finset.univ Q := fun heq ↦ by
    have hint : ∫ x, x ∂Q false = ∫ x, x ∂uniformMixture Finset.univ Q := by rw [heq]
    have hi : ∀ b ∈ (Finset.univ : Finset Bool), Integrable (fun x : ℝ ↦ x) (Q b) := fun _ _ ↦
      (memLp_id_gaussianReal 2).integrable one_le_two
    rw [integral_uniformMixture Finset.univ_nonempty hi, Fintype.sum_bool] at hint
    simp only [Q, ↓reduceIte, Bool.false_eq_true, integral_id_gaussianReal, Finset.card_univ,
      Fintype.card_bool] at hint
    norm_num at hint
  have hpos : 0 < (∑ b : Bool, (klDiv (Q b) (uniformMixture Finset.univ Q)).toReal) / 2 := by
    have hpos_f := ENNReal.toReal_pos (klDiv_eq_zero_iff.not.mpr hmean_ne) (hfin false)
    rw [Fintype.sum_bool]
    linarith [ENNReal.toReal_nonneg (a := klDiv (Q true) (uniformMixture Finset.univ Q))]
  have hle : (∑ b : Bool, (klDiv (Q b) (uniformMixture Finset.univ Q)).toReal) / 2 ≤ 1 / 8 := by
    have hcov := avg_klDiv_uniformMixture_self_le_log_add
      (I := (Finset.univ : Finset Bool)) Finset.univ_nonempty
      (J := ({()} : Finset Unit)) (Q := Q) (P := fun _ ↦ gaussianReal (1 / 2) 1) hQ
      (fun _ _ ↦ inferInstance) (ε := 1 / 8) fun b _ ↦ by
        refine ⟨(), Finset.mem_singleton_self (), klDiv_gaussianReal_ne_top one_ne_zero one_ne_zero,
          ?_⟩
        cases b <;>
          · simp only [Q, Bool.false_eq_true, ↓reduceIte]
            rw [toReal_klDiv_gaussianReal_same_var _ _ one_ne_zero]; norm_num
    simp only [Finset.card_univ, Fintype.card_bool, Finset.card_singleton, Nat.cast_one,
      Real.log_one, zero_add] at hcov
    simpa using hcov
  have hlog : (1 / 8 : ℝ) < Real.log 2 := by
    have hhalf := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at hhalf; linarith
  exact ⟨hfin, hpos, hle, hlog⟩

end Witnesses

end InformationTheory
