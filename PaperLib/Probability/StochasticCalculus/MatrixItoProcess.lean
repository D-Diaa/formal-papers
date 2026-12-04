module

public import PaperLib.Probability.StochasticCalculus.MultiItoExpectation
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import PaperLib.LinearAlgebra.TraceNorm.PartialTraceInequalities

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds

/-!
# Matrix-Valued Multi-Brownian Itô Processes and Trace Expectations

This module develops complex matrix-valued (`Matrix κ κ ℂ`) $L^2$ multi-Brownian Itô processes on
a general filtered probability space $(\Omega, \mathcal{F}, P)$ driven by a finite family of
filtered Brownian motions $(W^{(j)})_{j \in \iota}$:
$$dX_t = a_t\,dt + \sum_{j \in \iota} b^{(j)}_t\,dW^{(j)}_t, \qquad X_0 = X_0,$$
together with trace testing, expectation and Itô product expectation formulas, the space of adapted
continuous square-integrable trace-norm processes, and exponentially weighted trace norms.

## Main declarations

* `ProbabilityTheory.IsMatrixMultiItoProcess`, `ProbabilityTheory.isMatrixMultiItoProcess_def`,
  `ProbabilityTheory.isMatrixMultiItoProcess_iff`
* `ProbabilityTheory.IsMatrixMultiItoProcess.trace_re_isMultiItoProcess`,
  `ProbabilityTheory.IsMatrixMultiItoProcess.trace_im_isMultiItoProcess`,
  `ProbabilityTheory.IsMatrixMultiItoProcess.integral_trace_eq`,
  `ProbabilityTheory.IsMatrixMultiItoProcess.integral_trace_mul_sub_eq`
* `ProbabilityTheory.IsAdaptedContinuousTraceNormSq`,
  `ProbabilityTheory.isAdaptedContinuousTraceNormSq_def`,
  `ProbabilityTheory.isAdaptedContinuousTraceNormSq_iff`
* `ProbabilityTheory.expWeightedTraceNorm`, `ProbabilityTheory.expWeightedTraceNorm_def`,
  `ProbabilityTheory.expWeightedTraceNorm_nonneg`, `ProbabilityTheory.expWeightedTraceNorm_zero`,
  `ProbabilityTheory.expWeightedTraceNorm_smul`
* `ProbabilityTheory.exists_matrixMultiItoProcess_witnesses`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology ComplexOrder Matrix

namespace ProbabilityTheory

/-! ### 1. Private scalar, matrix-topology, and Bochner-integral helpers -/

section Helpers

private lemma isMultiItoProcess_zero {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) :
    IsMultiItoProcess ℱ W P hW 0 0 0 0 := by
  have hbi0 : BrownianIntegrable ℱ P 0 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
  have hpred0 : IsStronglyPredictable ℱ (0 : ℝ≥0 → Ω → ℝ) :=
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_zero)
      fun _ ↦ continuous_const
  rw [isMultiItoProcess_iff]
  refine ⟨stronglyMeasurable_zero, MemLp.zero, hpred0,
    .of_forall fun _ ↦ continuous_const, fun _ ↦ MemLp.zero, hbi0, fun _ ↦ hbi0, fun t ↦ ?_⟩
  have hito (j : ι) := ((hW j).itoIntegral_zero_indist (hW_cont j)).ae_eq_eval t
  filter_upwards [ae_all_iff.mpr hito] with ω hω
  simp [Finset.sum_eq_zero fun j _ ↦ hω j]

private lemma isMultiItoProcess_const {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (c : ℝ) :
    IsMultiItoProcess ℱ W P hW (fun _ _ ↦ c) (fun _ ↦ c) 0 0 := by
  have hbi0 : BrownianIntegrable ℱ P 0 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
  have hpred_c : IsStronglyPredictable ℱ (fun _ _ ↦ c) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const)
  rw [isMultiItoProcess_iff]
  refine ⟨stronglyMeasurable_const, memLp_const c, hpred_c,
    .of_forall fun _ ↦ continuous_const, fun _ ↦ memLp_const c, hbi0, fun _ ↦ hbi0, fun t ↦ ?_⟩
  have hito (j : ι) := ((hW j).itoIntegral_zero_indist (hW_cont j)).ae_eq_eval t
  filter_upwards [ae_all_iff.mpr hito] with ω hω
  simp [Finset.sum_eq_zero fun j _ ↦ hω j]

private lemma isMultiItoProcess_linearComb {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {Y Z : ℝ≥0 → Ω → ℝ} {Y₀ Z₀ : Ω → ℝ} {aY aZ : ℝ≥0 → Ω → ℝ} {dY dZ : ι → ℝ≥0 → Ω → ℝ}
    (hY : IsMultiItoProcess ℱ W P hW Y Y₀ aY dY)
    (hZ : IsMultiItoProcess ℱ W P hW Z Z₀ aZ dZ) (α β : ℝ) :
    IsMultiItoProcess ℱ W P hW
      (fun t ω ↦ α * Y t ω + β * Z t ω) (fun ω ↦ α * Y₀ ω + β * Z₀ ω)
      (fun s ω ↦ α * aY s ω + β * aZ s ω) (fun j s ω ↦ α * dY j s ω + β * dZ j s ω) := by
  rw [isMultiItoProcess_iff]
  refine ⟨(hY.stronglyMeasurable_init.const_mul α).add (hZ.stronglyMeasurable_init.const_mul β),
    (hY.memLp_init.const_mul α).add (hZ.memLp_init.const_mul β),
    (hY.isStronglyPredictable_X.const_mul α).add (hZ.isStronglyPredictable_X.const_mul β),
    ?_, fun t ↦ ((hY.memLp_X t).const_mul α).add ((hZ.memLp_X t).const_mul β),
    (hY.brownianIntegrable_drift.const_mul α).add (hZ.brownianIntegrable_drift.const_mul β),
    fun j ↦ ((hY.brownianIntegrable_diff j).const_mul α).add
      ((hZ.brownianIntegrable_diff j).const_mul β), fun t ↦ ?_⟩
  · filter_upwards [hY.ae_continuous_X, hZ.ae_continuous_X] with ω hcY hcZ
    exact (continuous_const.mul hcY).add (continuous_const.mul hcZ)
  · have haY_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ aY s ω) (Set.Ioc 0 t) nnvolume := by
      filter_upwards [((hY.brownianIntegrable_drift.memLp_timeMeasure t).integrable
        one_le_two).prod_left_ae] with ω hω
      simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict,
        Function.uncurry_apply_pair] using hω
    have haZ_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ aZ s ω) (Set.Ioc 0 t) nnvolume := by
      filter_upwards [((hZ.brownianIntegrable_drift.memLp_timeMeasure t).integrable
        one_le_two).prod_left_ae] with ω hω
      simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict,
        Function.uncurry_apply_pair] using hω
    have hito_lin (j : ι) :
        (hW j).itoIntegral (fun s ω ↦ α * dY j s ω + β * dZ j s ω) t =ᵐ[P]
          fun ω ↦ α * (hW j).itoIntegral (dY j) t ω + β * (hW j).itoIntegral (dZ j) t ω := by
      have hadd := ((hW j).itoIntegral_add_indist (hW_cont j)
        ((hY.brownianIntegrable_diff j).const_mul α)
        ((hZ.brownianIntegrable_diff j).const_mul β)).ae_eq_eval t
      have hmY := ((hW j).itoIntegral_const_mul_indist (hW_cont j)
        (hY.brownianIntegrable_diff j) α).ae_eq_eval t
      have hmZ := ((hW j).itoIntegral_const_mul_indist (hW_cont j)
        (hZ.brownianIntegrable_diff j) β).ae_eq_eval t
      filter_upwards [hadd, hmY, hmZ] with ω h1 h2 h3
      exact h1.trans (by simp only [Pi.add_apply, h2, h3])
    filter_upwards [hY.ae_eq t, hZ.ae_eq t, haY_int, haZ_int,
      ae_all_iff.mpr hito_lin] with ω hYt hZt hiY hiZ hito
    have hInt : ∫ s in Set.Ioc 0 t, (α * aY s ω + β * aZ s ω) ∂nnvolume =
        α * (∫ s in Set.Ioc 0 t, aY s ω ∂nnvolume) +
          β * (∫ s in Set.Ioc 0 t, aZ s ω ∂nnvolume) := by
      rw [integral_add (hiY.const_mul α) (hiZ.const_mul β), integral_const_mul, integral_const_mul]
    have hSum : (∑ j : ι, (hW j).itoIntegral (fun s ω' ↦ α * dY j s ω' + β * dZ j s ω') t ω) =
        α * (∑ j : ι, (hW j).itoIntegral (dY j) t ω) +
          β * (∑ j : ι, (hW j).itoIntegral (dZ j) t ω) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hito j
    rw [hYt, hZt, hInt, hSum]; ring

private lemma isMultiItoProcess_finsetSum {Ω ι α : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (s : Finset α) {X : α → ℝ≥0 → Ω → ℝ} {X₀ : α → Ω → ℝ} {a : α → ℝ≥0 → Ω → ℝ}
    {b : α → ι → ℝ≥0 → Ω → ℝ}
    (hX : ∀ i ∈ s, IsMultiItoProcess ℱ W P hW (X i) (X₀ i) (a i) (b i)) :
    IsMultiItoProcess ℱ W P hW (fun t ω ↦ ∑ i ∈ s, X i t ω) (fun ω ↦ ∑ i ∈ s, X₀ i ω)
      (fun u ω ↦ ∑ i ∈ s, a i u ω) (fun j u ω ↦ ∑ i ∈ s, b i j u ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hz := isMultiItoProcess_zero (hW := hW) hW_cont
      simp only [Finset.sum_empty]
      exact hz
  | @insert k s hk ih =>
    simpa only [Finset.sum_insert hk, one_mul] using isMultiItoProcess_linearComb hW_cont
      (hX k (Finset.mem_insert_self k s)) (ih fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)) 1 1

private lemma stronglyMeasurable_matrix_iff {α κ : Type*} [Finite κ]
    {mα : MeasurableSpace α} {f : α → Matrix κ κ ℂ} :
    StronglyMeasurable[mα] f ↔
      ∀ r c : κ, StronglyMeasurable[mα] (fun x ↦ (f x r c).re) ∧
        StronglyMeasurable[mα] (fun x ↦ (f x r c).im) := by
  constructor
  · intro hf r c
    have hrc : StronglyMeasurable[mα] (fun x ↦ f x r c) :=
      (continuous_apply c).comp_stronglyMeasurable ((continuous_apply r).comp_stronglyMeasurable hf)
    exact ⟨Complex.continuous_re.comp_stronglyMeasurable hrc,
      Complex.continuous_im.comp_stronglyMeasurable hrc⟩
  · intro h
    let _ : MeasurableSpace α := mα
    have hmeas : Measurable (fun x r c ↦ f x r c) :=
      Measurable.of_eval fun r ↦ Measurable.of_eval fun c ↦ by
        have heq : (fun x ↦ f x r c) = fun x ↦
            ((f x r c).re : ℂ) + ((f x r c).im : ℂ) * Complex.I := by
          ext x; exact (Complex.re_add_im (f x r c)).symm
        rw [heq]
        exact (Complex.continuous_ofReal.measurable.comp (h r c).1.measurable).add
          ((Complex.continuous_ofReal.measurable.comp (h r c).2.measurable).mul measurable_const)
    exact hmeas.stronglyMeasurable

private lemma continuous_matrix_iff {κ : Type*} {f : ℝ≥0 → Matrix κ κ ℂ} :
    Continuous f ↔
      ∀ r c : κ, Continuous (fun t ↦ (f t r c).re) ∧ Continuous (fun t ↦ (f t r c).im) := by
  constructor
  · intro hf r c
    have hrc : Continuous (fun t ↦ f t r c) :=
      (continuous_apply c).comp ((continuous_apply r).comp hf)
    exact ⟨Complex.continuous_re.comp hrc, Complex.continuous_im.comp hrc⟩
  · intro h
    refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
    have heq : (fun t ↦ f t r c) = fun t ↦
        ((f t r c).re : ℂ) + ((f t r c).im : ℂ) * Complex.I := by
      ext t; exact (Complex.re_add_im (f t r c)).symm
    rw [heq]
    exact (Complex.continuous_ofReal.comp (h r c).1).add
      ((Complex.continuous_ofReal.comp (h r c).2).mul continuous_const)

private lemma continuous_traceNorm {κ : Type*} [Fintype κ] :
    Continuous (fun A : Matrix κ κ ℂ ↦ A.traceNorm) := by
  refine continuous_iff_continuousAt.mpr fun A ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hhs_cont : Continuous (fun B : Matrix κ κ ℂ ↦
      √(Fintype.card κ : ℝ) * (B - A).hsNorm) := by
    have heq : (fun B : Matrix κ κ ℂ ↦ √(Fintype.card κ : ℝ) * (B - A).hsNorm) =
        fun B ↦ √(Fintype.card κ : ℝ) * √(∑ r : κ, ∑ c : κ, ‖B r c - A r c‖ ^ 2) := by
      ext B; simp only [Matrix.hsNorm_apply, Matrix.sub_apply]
    rw [heq]
    fun_prop
  have hev : ∀ᶠ B in 𝓝 A, √(Fintype.card κ : ℝ) * (B - A).hsNorm < ε := by
    have ht := (hhs_cont.continuousAt (x := A)).tendsto
    rw [show √(Fintype.card κ : ℝ) * (A - A).hsNorm = 0 by simp [Matrix.hsNorm_zero]] at ht
    exact ht (Iio_mem_nhds hε)
  refine hev.mono fun B hB ↦ ?_
  rw [Real.dist_eq]
  have htri1 : B.traceNorm ≤ (B - A).traceNorm + A.traceNorm := by
    simpa only [sub_add_cancel] using Matrix.traceNorm_add_le (B - A) A
  have htri2 : A.traceNorm ≤ (B - A).traceNorm + B.traceNorm := by
    have h := Matrix.traceNorm_add_le (A - B) B
    rwa [sub_add_cancel, show A - B = -(B - A) from (neg_sub B A).symm,
      Matrix.traceNorm_neg] at h
  exact (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩).trans_lt
    ((Matrix.traceNorm_le_sqrt_card_mul_hsNorm (B - A)).trans_lt hB)

private lemma complex_integral_eq {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {f : α → ℂ} (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ((∫ x, (f x).re ∂μ : ℝ) : ℂ) + ((∫ x, (f x).im ∂μ : ℝ) : ℂ) * Complex.I := by
  exact (integral_re_add_im hf).symm

private lemma integrable_complex_of_re_im {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {f : α → ℂ} (hre : Integrable (fun x ↦ (f x).re) μ)
    (him : Integrable (fun x ↦ (f x).im) μ) : Integrable f μ := by
  have heq : f = fun x ↦ ((f x).re : ℂ) + ((f x).im : ℂ) * Complex.I := by
    ext x; exact (Complex.re_add_im (f x)).symm
  rw [heq]
  exact (Complex.ofRealCLM.integrable_comp hre).add
    ((Complex.ofRealCLM.integrable_comp him).mul_const Complex.I)

private lemma iSup_const_mul_eq_of_pos {ι : Type*} [Nonempty ι] (a : ℝ) (ha : 0 < a)
    (f : ι → ℝ) :
    (⨆ i, a * f i) = a * ⨆ i, f i := by
  by_cases hbdd : BddAbove (Set.range f)
  · exact ((OrderIso.mulLeft₀ a ha).map_ciSup hbdd).symm
  · have hbdd' : ¬ BddAbove (Set.range (fun i ↦ a * f i)) := by
      rintro ⟨M, hM⟩
      refine hbdd ⟨M / a, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact (le_div_iff₀ ha).mpr (by rw [mul_comm]; exact hM ⟨i, rfl⟩)
    rw [Real.iSup_of_not_bddAbove hbdd, Real.iSup_of_not_bddAbove hbdd', mul_zero]

private lemma aestronglyMeasurable_iSup_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (T : ℝ≥0) {f : ℝ≥0 → Ω → ℝ}
    (hf_meas : ∀ s : ℝ≥0, Measurable (fun ω ↦ f s ω))
    (hf_cont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ f t ω))
    (hf_nn : ∀ (t : Set.Icc (0 : ℝ≥0) T) (ω : Ω), 0 ≤ f t.1 ω) :
    AEStronglyMeasurable (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, f t.1 ω) P := by
  let _ : Nonempty (Set.Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, zero_le⟩⟩
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ≥0) T)
  let _ : Countable D := hDc.to_subtype
  have hsup_meas : Measurable (fun ω ↦ ⨆ d : D, ENNReal.ofReal (f d.1.1 ω)) :=
    Measurable.iSup fun d : D ↦ (hf_meas d.1.1).ennreal_ofReal
  refine (hsup_meas.ennreal_toReal.aestronglyMeasurable).congr ?_
  filter_upwards [hf_cont] with ω hω
  have hcont : Continuous (fun t : Set.Icc (0 : ℝ≥0) T ↦ f t.1 ω) :=
    hω.comp continuous_subtype_val
  have hbdd : BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) T ↦ f t.1 ω) :=
    (isCompact_range hcont).bddAbove
  have hS_nn : 0 ≤ ⨆ t : Set.Icc (0 : ℝ≥0) T, f t.1 ω :=
    le_ciSup_of_le hbdd ⟨0, le_rfl, zero_le⟩ (hf_nn ⟨0, le_rfl, zero_le⟩ ω)
  have hfin : (⨆ d : D, ENNReal.ofReal (f d.1.1 ω)) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (iSup_le fun d ↦
      ENNReal.ofReal_le_ofReal (le_ciSup hbdd d.1)) ENNReal.ofReal_lt_top)
  have heq_enn : ENNReal.ofReal (⨆ t : Set.Icc (0 : ℝ≥0) T, f t.1 ω) =
      ⨆ d : D, ENNReal.ofReal (f d.1.1 ω) := by
    refine le_antisymm ((ENNReal.ofReal_le_iff_le_toReal hfin).mpr ?_)
      (iSup_le fun d ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd d.1))
    refine ciSup_le fun t ↦ le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := t)) ε hε
    obtain ⟨d, hdist, hdD⟩ := Metric.dense_iff.mp hDd t δ hδ
    have hlt := hclose (Metric.mem_ball.mp hdist)
    rw [Real.dist_eq] at hlt
    have hle_sup : f d.1 ω ≤ (⨆ x : D, ENNReal.ofReal (f x.1.1 ω)).toReal := by
      rw [← ENNReal.ofReal_le_iff_le_toReal hfin]
      exact le_iSup (fun x : D ↦ ENNReal.ofReal (f x.1.1 ω)) ⟨d, hdD⟩
    linarith [(abs_lt.mp hlt).1]
  rw [← heq_enn, ENNReal.toReal_ofReal hS_nn]

end Helpers

/-! ### 2. Matrix-Valued Multi-Brownian Itô Processes -/

section MatrixMultiIto

variable {Ω ι κ : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}

/-- A `Matrix κ κ ℂ`-valued process `X` on `(Ω, ℱ, P)` driven by `(W j)_{j ∈ ι}` is an $L^2$
matrix multi-Brownian Itô process with initial value `X₀`, drift `a`, and diffusions `b j` when
every entry `(X · · r c)` has real and imaginary parts that are scalar `IsMultiItoProcess`
processes. -/
@[expose] def IsMatrixMultiItoProcess (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P)
    (X : ℝ≥0 → Ω → Matrix κ κ ℂ) (X₀ : Ω → Matrix κ κ ℂ)
    (a : ℝ≥0 → Ω → Matrix κ κ ℂ) (b : ι → ℝ≥0 → Ω → Matrix κ κ ℂ) : Prop :=
  ∀ r c : κ,
    IsMultiItoProcess ℱ W P hW (fun t ω ↦ (X t ω r c).re) (fun ω ↦ (X₀ ω r c).re)
      (fun s ω ↦ (a s ω r c).re) (fun j s ω ↦ (b j s ω r c).re) ∧
    IsMultiItoProcess ℱ W P hW (fun t ω ↦ (X t ω r c).im) (fun ω ↦ (X₀ ω r c).im)
      (fun s ω ↦ (a s ω r c).im) (fun j s ω ↦ (b j s ω r c).im)

/-- Definitional unfolding of `ProbabilityTheory.IsMatrixMultiItoProcess`. -/
theorem isMatrixMultiItoProcess_def (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P)
    (X : ℝ≥0 → Ω → Matrix κ κ ℂ) (X₀ : Ω → Matrix κ κ ℂ)
    (a : ℝ≥0 → Ω → Matrix κ κ ℂ) (b : ι → ℝ≥0 → Ω → Matrix κ κ ℂ) :
    IsMatrixMultiItoProcess ℱ W P hW X X₀ a b =
      (∀ r c : κ,
        IsMultiItoProcess ℱ W P hW (fun t ω ↦ (X t ω r c).re) (fun ω ↦ (X₀ ω r c).re)
          (fun s ω ↦ (a s ω r c).re) (fun j s ω ↦ (b j s ω r c).re) ∧
        IsMultiItoProcess ℱ W P hW (fun t ω ↦ (X t ω r c).im) (fun ω ↦ (X₀ ω r c).im)
          (fun s ω ↦ (a s ω r c).im) (fun j s ω ↦ (b j s ω r c).im)) := by rfl

/-- Entrywise `IsMultiItoProcess` characterization of `IsMatrixMultiItoProcess`. -/
theorem isMatrixMultiItoProcess_iff {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    {X : ℝ≥0 → Ω → Matrix κ κ ℂ} {X₀ : Ω → Matrix κ κ ℂ}
    {a : ℝ≥0 → Ω → Matrix κ κ ℂ} {b : ι → ℝ≥0 → Ω → Matrix κ κ ℂ} :
    IsMatrixMultiItoProcess ℱ W P hW X X₀ a b ↔
      ∀ r c : κ,
        IsMultiItoProcess ℱ W P hW (fun t ω ↦ (X t ω r c).re) (fun ω ↦ (X₀ ω r c).re)
          (fun s ω ↦ (a s ω r c).re) (fun j s ω ↦ (b j s ω r c).re) ∧
        IsMultiItoProcess ℱ W P hW (fun t ω ↦ (X t ω r c).im) (fun ω ↦ (X₀ ω r c).im)
          (fun s ω ↦ (a s ω r c).im) (fun j s ω ↦ (b j s ω r c).im) := by rfl

section ProjectionsAndClosure

variable {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
  {X Y : ℝ≥0 → Ω → Matrix κ κ ℂ} {X₀ Y₀ : Ω → Matrix κ κ ℂ}
  {a c : ℝ≥0 → Ω → Matrix κ κ ℂ} {b d : ι → ℝ≥0 → Ω → Matrix κ κ ℂ}

/-- Real-part scalar `IsMultiItoProcess` projection at `(r, c)`. -/
theorem IsMatrixMultiItoProcess.re_isMultiItoProcess
    (hX : IsMatrixMultiItoProcess ℱ W P hW X X₀ a b) (r c : κ) :
    IsMultiItoProcess ℱ W P hW (fun t ω ↦ (X t ω r c).re) (fun ω ↦ (X₀ ω r c).re)
      (fun s ω ↦ (a s ω r c).re) (fun j s ω ↦ (b j s ω r c).re) := (hX r c).1

/-- Imaginary-part scalar `IsMultiItoProcess` projection at `(r, c)`. -/
theorem IsMatrixMultiItoProcess.im_isMultiItoProcess
    (hX : IsMatrixMultiItoProcess ℱ W P hW X X₀ a b) (r c : κ) :
    IsMultiItoProcess ℱ W P hW (fun t ω ↦ (X t ω r c).im) (fun ω ↦ (X₀ ω r c).im)
      (fun s ω ↦ (a s ω r c).im) (fun j s ω ↦ (b j s ω r c).im) := (hX r c).2

/-- A matrix multi-Brownian Itô process is strongly `ℱ`-adapted. -/
theorem IsMatrixMultiItoProcess.stronglyAdapted [Finite κ]
    (hX : IsMatrixMultiItoProcess ℱ W P hW X X₀ a b) : StronglyAdapted ℱ X := fun t ↦
  stronglyMeasurable_matrix_iff.mpr fun r c ↦
    ⟨(hX.re_isMultiItoProcess r c).isStronglyPredictable_X.stronglyAdapted t,
     (hX.im_isMultiItoProcess r c).isStronglyPredictable_X.stronglyAdapted t⟩

/-- Sample paths of a matrix multi-Brownian Itô process are `P`-almost surely continuous. -/
theorem IsMatrixMultiItoProcess.ae_continuous [Countable κ]
    (hX : IsMatrixMultiItoProcess ℱ W P hW X X₀ a b) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := by
  have hre : ∀ᵐ ω ∂P, ∀ r c : κ, Continuous (fun t ↦ (X t ω r c).re) :=
    ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun c ↦ (hX.re_isMultiItoProcess r c).ae_continuous_X
  have him : ∀ᵐ ω ∂P, ∀ r c : κ, Continuous (fun t ↦ (X t ω r c).im) :=
    ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun c ↦ (hX.im_isMultiItoProcess r c).ae_continuous_X
  filter_upwards [hre, him] with ω hωre hωim
  exact continuous_matrix_iff.mpr fun r c ↦ ⟨hωre r c, hωim r c⟩

/-- At time `0`, a matrix multi-Brownian Itô process agrees `P`-almost everywhere with `X₀`. -/
theorem IsMatrixMultiItoProcess.zero_ae_eq [Countable κ]
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hX : IsMatrixMultiItoProcess ℱ W P hW X X₀ a b) : X 0 =ᵐ[P] X₀ := by
  have hre : ∀ᵐ ω ∂P, ∀ r c : κ, (X 0 ω r c).re = (X₀ ω r c).re :=
    ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun c ↦
      (hX.re_isMultiItoProcess r c).zero_ae_eq hW_cont
  have him : ∀ᵐ ω ∂P, ∀ r c : κ, (X 0 ω r c).im = (X₀ ω r c).im :=
    ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun c ↦
      (hX.im_isMultiItoProcess r c).zero_ae_eq hW_cont
  filter_upwards [hre, him] with ω hωre hωim
  ext r c; exact Complex.ext (hωre r c) (hωim r c)

variable [IsProbabilityMeasure P]

/-- The zero matrix process is a matrix multi-Brownian Itô process. -/
theorem IsMatrixMultiItoProcess.zero (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) :
    IsMatrixMultiItoProcess ℱ W P hW (0 : ℝ≥0 → Ω → Matrix κ κ ℂ) 0 0 0 := fun _ _ ↦ by
  simpa only [Pi.zero_apply, Matrix.zero_apply, Complex.zero_re, Complex.zero_im] using
    ⟨isMultiItoProcess_zero hW_cont, isMultiItoProcess_zero hW_cont⟩

/-- Any deterministic constant matrix `C` defines a matrix multi-Brownian Itô process. -/
theorem IsMatrixMultiItoProcess.const (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (C : Matrix κ κ ℂ) :
    IsMatrixMultiItoProcess ℱ W P hW (fun _ _ ↦ C) (fun _ ↦ C) 0 0 := fun r c ↦ by
  simpa only [Pi.zero_apply, Matrix.zero_apply, Complex.zero_re, Complex.zero_im] using
    ⟨isMultiItoProcess_const hW_cont (C r c).re, isMultiItoProcess_const hW_cont (C r c).im⟩

/-- Closure of `IsMatrixMultiItoProcess` under addition. -/
theorem IsMatrixMultiItoProcess.add (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hX : IsMatrixMultiItoProcess ℱ W P hW X X₀ a b)
    (hY : IsMatrixMultiItoProcess ℱ W P hW Y Y₀ c d) :
    IsMatrixMultiItoProcess ℱ W P hW (X + Y) (X₀ + Y₀) (a + c) (b + d) := fun r c' ↦ by
  refine ⟨?_, ?_⟩
  · simpa only [Pi.add_apply, Matrix.add_apply, Complex.add_re, one_mul] using
      isMultiItoProcess_linearComb hW_cont (hX.re_isMultiItoProcess r c')
        (hY.re_isMultiItoProcess r c') 1 1
  · simpa only [Pi.add_apply, Matrix.add_apply, Complex.add_im, one_mul] using
      isMultiItoProcess_linearComb hW_cont (hX.im_isMultiItoProcess r c')
        (hY.im_isMultiItoProcess r c') 1 1

/-- Closure of `IsMatrixMultiItoProcess` under negation. -/
theorem IsMatrixMultiItoProcess.neg (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hX : IsMatrixMultiItoProcess ℱ W P hW X X₀ a b) :
    IsMatrixMultiItoProcess ℱ W P hW (-X) (-X₀) (-a) (-b) := fun r c' ↦ by
  refine ⟨?_, ?_⟩
  · simpa only [Pi.neg_apply, Matrix.neg_apply, Complex.neg_re, neg_one_mul, zero_mul, add_zero]
      using isMultiItoProcess_linearComb hW_cont (hX.re_isMultiItoProcess r c')
        (hX.re_isMultiItoProcess r c') (-1) 0
  · simpa only [Pi.neg_apply, Matrix.neg_apply, Complex.neg_im, neg_one_mul, zero_mul, add_zero]
      using isMultiItoProcess_linearComb hW_cont (hX.im_isMultiItoProcess r c')
        (hX.im_isMultiItoProcess r c') (-1) 0

/-- Closure of `IsMatrixMultiItoProcess` under subtraction. -/
theorem IsMatrixMultiItoProcess.sub (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hX : IsMatrixMultiItoProcess ℱ W P hW X X₀ a b)
    (hY : IsMatrixMultiItoProcess ℱ W P hW Y Y₀ c d) :
    IsMatrixMultiItoProcess ℱ W P hW (X - Y) (X₀ - Y₀) (a - c) (b - d) := by
  simpa only [sub_eq_add_neg] using hX.add hW_cont (hY.neg hW_cont)

/-- Closure of `IsMatrixMultiItoProcess` under complex scalar multiplication. -/
theorem IsMatrixMultiItoProcess.smul (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hX : IsMatrixMultiItoProcess ℱ W P hW X X₀ a b) (z : ℂ) :
    IsMatrixMultiItoProcess ℱ W P hW (z • X) (z • X₀) (z • a) (fun j ↦ z • b j) := fun r c' ↦ by
  refine ⟨?_, ?_⟩
  · simpa only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Complex.mul_re, neg_mul,
      ← sub_eq_add_neg] using
      isMultiItoProcess_linearComb hW_cont (hX.re_isMultiItoProcess r c')
        (hX.im_isMultiItoProcess r c') z.re (-z.im)
  · simpa only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Complex.mul_im] using
      isMultiItoProcess_linearComb hW_cont (hX.im_isMultiItoProcess r c')
        (hX.re_isMultiItoProcess r c') z.re z.im

/-- Closure of `IsMatrixMultiItoProcess` under conjugate transposition. -/
theorem IsMatrixMultiItoProcess.conjTranspose
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hX : IsMatrixMultiItoProcess ℱ W P hW X X₀ a b) :
    IsMatrixMultiItoProcess ℱ W P hW (fun t ω ↦ (X t ω)ᴴ) (fun ω ↦ (X₀ ω)ᴴ)
      (fun s ω ↦ (a s ω)ᴴ) (fun j s ω ↦ (b j s ω)ᴴ) := fun r c' ↦ by
  refine ⟨?_, ?_⟩
  · simpa only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_re] using
      hX.re_isMultiItoProcess c' r
  · simpa only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im, neg_one_mul,
      zero_mul, add_zero] using
      isMultiItoProcess_linearComb hW_cont (hX.im_isMultiItoProcess c' r)
        (hX.im_isMultiItoProcess c' r) (-1) 0

end ProjectionsAndClosure

end MatrixMultiIto

/-! ### 3. Trace Testing, Expectation Formula, and Trace Itô Product Formula -/

section TraceAndExpectation

variable {Ω ι κ : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
  {X Y : ℝ≥0 → Ω → Matrix κ κ ℂ} {X₀ Y₀ : Ω → Matrix κ κ ℂ}
  {a c : ℝ≥0 → Ω → Matrix κ κ ℂ} {b d : ι → ℝ≥0 → Ω → Matrix κ κ ℂ}

/-- Testing a matrix multi-Brownian Itô process against a deterministic matrix `A₀` and taking
the real part of the trace produces a scalar `IsMultiItoProcess`. -/
theorem IsMatrixMultiItoProcess.trace_re_isMultiItoProcess
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hX : IsMatrixMultiItoProcess ℱ W P hW X X₀ a b) (A₀ : Matrix κ κ ℂ) :
    IsMultiItoProcess ℱ W P hW
      (fun t ω ↦ (A₀ * X t ω).trace.re) (fun ω ↦ (A₀ * X₀ ω).trace.re)
      (fun s ω ↦ (A₀ * a s ω).trace.re) (fun j s ω ↦ (A₀ * b j s ω).trace.re) := by
  have hterm : ∀ p ∈ (Finset.univ : Finset (κ × κ)),
      IsMultiItoProcess ℱ W P hW
        (fun t ω ↦ (A₀ p.1 p.2 * X t ω p.2 p.1).re)
        (fun ω ↦ (A₀ p.1 p.2 * X₀ ω p.2 p.1).re)
        (fun s ω ↦ (A₀ p.1 p.2 * a s ω p.2 p.1).re)
        (fun j s ω ↦ (A₀ p.1 p.2 * b j s ω p.2 p.1).re) := fun p _ ↦ by
    simpa only [Complex.mul_re, neg_mul, ← sub_eq_add_neg] using
      isMultiItoProcess_linearComb hW_cont (hX.re_isMultiItoProcess p.2 p.1)
        (hX.im_isMultiItoProcess p.2 p.1) (A₀ p.1 p.2).re (-(A₀ p.1 p.2).im)
  have htr (M : Matrix κ κ ℂ) :
      (A₀ * M).trace.re = ∑ p : κ × κ, (A₀ p.1 p.2 * M p.2 p.1).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
      Fintype.sum_prod_type]
  simpa only [htr] using isMultiItoProcess_finsetSum hW_cont (Finset.univ : Finset (κ × κ)) hterm

/-- Testing a matrix multi-Brownian Itô process against a deterministic matrix `A₀` and taking
the imaginary part of the trace produces a scalar `IsMultiItoProcess`. -/
theorem IsMatrixMultiItoProcess.trace_im_isMultiItoProcess
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hX : IsMatrixMultiItoProcess ℱ W P hW X X₀ a b) (A₀ : Matrix κ κ ℂ) :
    IsMultiItoProcess ℱ W P hW
      (fun t ω ↦ (A₀ * X t ω).trace.im) (fun ω ↦ (A₀ * X₀ ω).trace.im)
      (fun s ω ↦ (A₀ * a s ω).trace.im) (fun j s ω ↦ (A₀ * b j s ω).trace.im) := by
  have hterm : ∀ p ∈ (Finset.univ : Finset (κ × κ)),
      IsMultiItoProcess ℱ W P hW
        (fun t ω ↦ (A₀ p.1 p.2 * X t ω p.2 p.1).im)
        (fun ω ↦ (A₀ p.1 p.2 * X₀ ω p.2 p.1).im)
        (fun s ω ↦ (A₀ p.1 p.2 * a s ω p.2 p.1).im)
        (fun j s ω ↦ (A₀ p.1 p.2 * b j s ω p.2 p.1).im) := fun p _ ↦ by
    simpa only [Complex.mul_im] using
      isMultiItoProcess_linearComb hW_cont (hX.im_isMultiItoProcess p.2 p.1)
        (hX.re_isMultiItoProcess p.2 p.1) (A₀ p.1 p.2).re (A₀ p.1 p.2).im
  have htr (M : Matrix κ κ ℂ) :
      (A₀ * M).trace.im = ∑ p : κ × κ, (A₀ p.1 p.2 * M p.2 p.1).im := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.im_sum,
      Fintype.sum_prod_type]
  simpa only [htr] using isMultiItoProcess_finsetSum hW_cont (Finset.univ : Finset (κ × κ)) hterm

/-- Expectation identity for the trace of a matrix multi-Brownian Itô process:
$\mathbb{E}[\mathrm{Tr}(X_t)] =
  \mathbb{E}[\mathrm{Tr}(X_0)] + \int_0^t \mathbb{E}[\mathrm{Tr}(a_s)]\,ds$. -/
theorem IsMatrixMultiItoProcess.integral_trace_eq
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hX : IsMatrixMultiItoProcess ℱ W P hW X X₀ a b) (t : ℝ≥0) :
    ∫ ω, (X t ω).trace ∂P =
      (∫ ω, (X₀ ω).trace ∂P) + ∫ s in Set.Ioc 0 t, (∫ ω, (a s ω).trace ∂P) ∂nnvolume := by
  classical
  have hre : IsMultiItoProcess ℱ W P hW
      (fun u ω ↦ (X u ω).trace.re) (fun ω ↦ (X₀ ω).trace.re)
      (fun s ω ↦ (a s ω).trace.re) (fun j s ω ↦ (b j s ω).trace.re) := by
    simpa only [Matrix.one_mul] using hX.trace_re_isMultiItoProcess hW_cont 1
  have him : IsMultiItoProcess ℱ W P hW
      (fun u ω ↦ (X u ω).trace.im) (fun ω ↦ (X₀ ω).trace.im)
      (fun s ω ↦ (a s ω).trace.im) (fun j s ω ↦ (b j s ω).trace.im) := by
    simpa only [Matrix.one_mul] using hX.trace_im_isMultiItoProcess hW_cont 1
  have hXt_int : Integrable (fun ω ↦ (X t ω).trace) P :=
    integrable_complex_of_re_im ((hre.memLp_X t).integrable one_le_two)
      ((him.memLp_X t).integrable one_le_two)
  have hX0_int : Integrable (fun ω ↦ (X₀ ω).trace) P :=
    integrable_complex_of_re_im (hre.memLp_init.integrable one_le_two)
      (him.memLp_init.integrable one_le_two)
  have ha_re_prod :
      Integrable (fun p : ℝ≥0 × Ω ↦ (a p.1 p.2).trace.re) ((timeMeasure t).prod P) :=
    (hre.brownianIntegrable_drift.memLp_timeMeasure t).integrable one_le_two
  have ha_im_prod :
      Integrable (fun p : ℝ≥0 × Ω ↦ (a p.1 p.2).trace.im) ((timeMeasure t).prod P) :=
    (him.brownianIntegrable_drift.memLp_timeMeasure t).integrable one_le_two
  have ha_sec : ∀ᵐ s ∂(timeMeasure t), Integrable (fun ω ↦ (a s ω).trace) P := by
    filter_upwards [ha_re_prod.prod_right_ae, ha_im_prod.prod_right_ae] with s hsre hsim
    exact integrable_complex_of_re_im hsre hsim
  have ha_int_time : Integrable (fun s ↦ ∫ ω, (a s ω).trace ∂P) (timeMeasure t) :=
    integrable_complex_of_re_im
      (ha_re_prod.integral_prod_left.congr
        (ha_sec.mono fun s hs ↦ by simpa [RCLike.re_eq_complex_re] using integral_re hs))
      (ha_im_prod.integral_prod_left.congr
        (ha_sec.mono fun s hs ↦ by simpa [RCLike.im_eq_complex_im] using integral_im hs))
  have ha_eq_re : ∫ s in Set.Ioc 0 t, (∫ ω, (a s ω).trace ∂P).re ∂nnvolume =
      ∫ s in Set.Ioc 0 t, (∫ ω, (a s ω).trace.re ∂P) ∂nnvolume := by
    rw [← timeMeasure_eq_nnvolume_restrict]
    exact integral_congr_ae (ha_sec.mono fun s hs ↦ by
      simpa [RCLike.re_eq_complex_re] using (integral_re hs).symm)
  have ha_eq_im : ∫ s in Set.Ioc 0 t, (∫ ω, (a s ω).trace ∂P).im ∂nnvolume =
      ∫ s in Set.Ioc 0 t, (∫ ω, (a s ω).trace.im ∂P) ∂nnvolume := by
    rw [← timeMeasure_eq_nnvolume_restrict]
    exact integral_congr_ae (ha_sec.mono fun s hs ↦ by
      simpa [RCLike.im_eq_complex_im] using (integral_im hs).symm)
  have ha_int_Ioc : IntegrableOn (fun s ↦ ∫ ω, (a s ω).trace ∂P) (Set.Ioc 0 t) nnvolume := by
    simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict] using ha_int_time
  rw [complex_integral_eq hXt_int, complex_integral_eq hX0_int,
    complex_integral_eq ha_int_Ioc, ha_eq_re, ha_eq_im]
  apply Complex.ext <;> simp [hre.integral_eq hW_cont t, him.integral_eq hW_cont t]

private lemma integrable_matrix_mul_trace_of_memLp {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} {U V : α → Matrix κ κ ℂ}
    (hU : ∀ r k, MemLp (fun x ↦ (U x r k).re) 2 μ ∧ MemLp (fun x ↦ (U x r k).im) 2 μ)
    (hV : ∀ r k, MemLp (fun x ↦ (V x r k).re) 2 μ ∧ MemLp (fun x ↦ (V x r k).im) 2 μ) :
    Integrable (fun x ↦ (U x * V x).trace) μ := by
  have heq : (fun x ↦ (U x * V x).trace) = fun x ↦ ∑ r : κ, ∑ k : κ, U x r k * V x k r := by
    ext x; simp [Matrix.trace, Matrix.mul_apply]
  rw [heq]
  refine integrable_finsetSum Finset.univ fun r _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
    integrable_complex_of_re_im ?_ ?_
  · have h1 := ((hU r k).1.integrable_mul (hV k r).1).sub ((hU r k).2.integrable_mul (hV k r).2)
    exact h1.congr (.of_forall fun x ↦ by simp [Complex.mul_re])
  · have h2 := ((hU r k).1.integrable_mul (hV k r).2).add ((hU r k).2.integrable_mul (hV k r).1)
    exact h2.congr (.of_forall fun x ↦ by simp [Complex.mul_im])

omit [Fintype κ] in
private lemma entry_trace_ibp_re
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    (hX : IsMatrixMultiItoProcess ℱ W P hW X X₀ a b)
    (hY : IsMatrixMultiItoProcess ℱ W P hW Y Y₀ c d) (t : ℝ≥0) (r k : κ) :
    (∫ ω, (X t ω r k * Y t ω k r).re ∂P) - (∫ ω, (X₀ ω r k * Y₀ ω k r).re ∂P) =
      ∫ p, (X p.1 p.2 r k * c p.1 p.2 k r + a p.1 p.2 r k * Y p.1 p.2 k r +
        ∑ j : ι, b j p.1 p.2 r k * d j p.1 p.2 k r).re ∂((timeMeasure t).prod P) := by
  let μ := (timeMeasure t).prod P
  have hrr := (hX.re_isMultiItoProcess r k).integral_mul_sub_eq hW_cont hW_orth
    (hY.re_isMultiItoProcess k r) t
  have hii := (hX.im_isMultiItoProcess r k).integral_mul_sub_eq hW_cont hW_orth
    (hY.im_isMultiItoProcess k r) t
  have h1 : Integrable (fun ω ↦ (X t ω r k).re * (Y t ω k r).re) P :=
    ((hX.re_isMultiItoProcess r k).memLp_X t).integrable_mul
      ((hY.re_isMultiItoProcess k r).memLp_X t)
  have h2 : Integrable (fun ω ↦ (X t ω r k).im * (Y t ω k r).im) P :=
    ((hX.im_isMultiItoProcess r k).memLp_X t).integrable_mul
      ((hY.im_isMultiItoProcess k r).memLp_X t)
  have h3 : Integrable (fun ω ↦ (X₀ ω r k).re * (Y₀ ω k r).re) P :=
    (hX.re_isMultiItoProcess r k).memLp_init.integrable_mul
      (hY.re_isMultiItoProcess k r).memLp_init
  have h4 : Integrable (fun ω ↦ (X₀ ω r k).im * (Y₀ ω k r).im) P :=
    (hX.im_isMultiItoProcess r k).memLp_init.integrable_mul
      (hY.im_isMultiItoProcess k r).memLp_init
  have h5 := (hX.re_isMultiItoProcess r k).integrable_ibp_integrand hW_cont
    (hY.re_isMultiItoProcess k r) t
  have h6 := (hX.im_isMultiItoProcess r k).integrable_ibp_integrand hW_cont
    (hY.im_isMultiItoProcess k r) t
  simp_rw [Complex.add_re, Complex.re_sum, Complex.mul_re]
  rw [integral_sub h1 h2, integral_sub h3 h4]
  have h56 := integral_sub h5 h6
  have hsub : (∫ p, ((X p.1 p.2 r k).re * (c p.1 p.2 k r).re +
      (Y p.1 p.2 k r).re * (a p.1 p.2 r k).re +
      ∑ j : ι, (b j p.1 p.2 r k).re * (d j p.1 p.2 k r).re) -
      ((X p.1 p.2 r k).im * (c p.1 p.2 k r).im +
      (Y p.1 p.2 k r).im * (a p.1 p.2 r k).im +
      ∑ j : ι, (b j p.1 p.2 r k).im * (d j p.1 p.2 k r).im) ∂μ) =
      ∫ p, ((X p.1 p.2 r k).re * (c p.1 p.2 k r).re -
        (X p.1 p.2 r k).im * (c p.1 p.2 k r).im +
        ((a p.1 p.2 r k).re * (Y p.1 p.2 k r).re -
        (a p.1 p.2 r k).im * (Y p.1 p.2 k r).im) +
        ∑ j : ι, ((b j p.1 p.2 r k).re * (d j p.1 p.2 k r).re -
        (b j p.1 p.2 r k).im * (d j p.1 p.2 k r).im)) ∂μ := by
    congr 1; ext p; simp only [Finset.sum_sub_distrib]; ring
  dsimp only [μ] at h56 hsub
  linarith

omit [Fintype κ] in
private lemma entry_trace_ibp_im
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    (hX : IsMatrixMultiItoProcess ℱ W P hW X X₀ a b)
    (hY : IsMatrixMultiItoProcess ℱ W P hW Y Y₀ c d) (t : ℝ≥0) (r k : κ) :
    (∫ ω, (X t ω r k * Y t ω k r).im ∂P) - (∫ ω, (X₀ ω r k * Y₀ ω k r).im ∂P) =
      ∫ p, (X p.1 p.2 r k * c p.1 p.2 k r + a p.1 p.2 r k * Y p.1 p.2 k r +
        ∑ j : ι, b j p.1 p.2 r k * d j p.1 p.2 k r).im ∂((timeMeasure t).prod P) := by
  let μ := (timeMeasure t).prod P
  have hri := (hX.re_isMultiItoProcess r k).integral_mul_sub_eq hW_cont hW_orth
    (hY.im_isMultiItoProcess k r) t
  have hir := (hX.im_isMultiItoProcess r k).integral_mul_sub_eq hW_cont hW_orth
    (hY.re_isMultiItoProcess k r) t
  have h1 : Integrable (fun ω ↦ (X t ω r k).re * (Y t ω k r).im) P :=
    ((hX.re_isMultiItoProcess r k).memLp_X t).integrable_mul
      ((hY.im_isMultiItoProcess k r).memLp_X t)
  have h2 : Integrable (fun ω ↦ (X t ω r k).im * (Y t ω k r).re) P :=
    ((hX.im_isMultiItoProcess r k).memLp_X t).integrable_mul
      ((hY.re_isMultiItoProcess k r).memLp_X t)
  have h3 : Integrable (fun ω ↦ (X₀ ω r k).re * (Y₀ ω k r).im) P :=
    (hX.re_isMultiItoProcess r k).memLp_init.integrable_mul
      (hY.im_isMultiItoProcess k r).memLp_init
  have h4 : Integrable (fun ω ↦ (X₀ ω r k).im * (Y₀ ω k r).re) P :=
    (hX.im_isMultiItoProcess r k).memLp_init.integrable_mul
      (hY.re_isMultiItoProcess k r).memLp_init
  have h5 := (hX.re_isMultiItoProcess r k).integrable_ibp_integrand hW_cont
    (hY.im_isMultiItoProcess k r) t
  have h6 := (hX.im_isMultiItoProcess r k).integrable_ibp_integrand hW_cont
    (hY.re_isMultiItoProcess k r) t
  simp_rw [Complex.add_im, Complex.im_sum, Complex.mul_im]
  rw [integral_add h1 h2, integral_add h3 h4]
  have h56 := integral_add h5 h6
  have hadd : (∫ p, ((X p.1 p.2 r k).re * (c p.1 p.2 k r).im +
      (Y p.1 p.2 k r).im * (a p.1 p.2 r k).re +
      ∑ j : ι, (b j p.1 p.2 r k).re * (d j p.1 p.2 k r).im) +
      ((X p.1 p.2 r k).im * (c p.1 p.2 k r).re +
      (Y p.1 p.2 k r).re * (a p.1 p.2 r k).im +
      ∑ j : ι, (b j p.1 p.2 r k).im * (d j p.1 p.2 k r).re) ∂μ) =
      ∫ p, ((X p.1 p.2 r k).re * (c p.1 p.2 k r).im +
        (X p.1 p.2 r k).im * (c p.1 p.2 k r).re +
        ((a p.1 p.2 r k).re * (Y p.1 p.2 k r).im +
        (a p.1 p.2 r k).im * (Y p.1 p.2 k r).re) +
        ∑ j : ι, ((b j p.1 p.2 r k).re * (d j p.1 p.2 k r).im +
        (b j p.1 p.2 r k).im * (d j p.1 p.2 k r).re)) ∂μ := by
    congr 1; ext p; simp only [Finset.sum_add_distrib]; ring
  dsimp only [μ] at h56 hadd
  linarith

/-- **Matrix Itô product expectation formula**: for two `Matrix κ κ ℂ`-valued $L^2$ multi-Brownian
Itô processes `X, Y` driven by a pairwise cross-orthogonal family `(W j)_{j ∈ ι}`,
$$\mathbb{E}[\mathrm{Tr}(X_t Y_t)] - \mathbb{E}[\mathrm{Tr}(X_0 Y_0)]
  = \int_{(0, t] \times \Omega} \mathrm{Tr}\!\left(X_s c_s + a_s Y_s +
    \sum_{j \in \iota} b^{(j)}_s d^{(j)}_s\right)
    \mathrm{d}(\mathrm{timeMeasure}\,t \otimes P).$$ -/
theorem IsMatrixMultiItoProcess.integral_trace_mul_sub_eq
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    (hX : IsMatrixMultiItoProcess ℱ W P hW X X₀ a b)
    (hY : IsMatrixMultiItoProcess ℱ W P hW Y Y₀ c d) (t : ℝ≥0) :
    (∫ ω, (X t ω * Y t ω).trace ∂P) - (∫ ω, (X₀ ω * Y₀ ω).trace ∂P) =
      ∫ p, (X p.1 p.2 * c p.1 p.2 + a p.1 p.2 * Y p.1 p.2 +
        ∑ j : ι, b j p.1 p.2 * d j p.1 p.2).trace ∂((timeMeasure t).prod P) := by
  let μ := (timeMeasure t).prod P
  have hXYt_int := integrable_matrix_mul_trace_of_memLp
    (fun r k ↦ ⟨(hX.re_isMultiItoProcess r k).memLp_X t, (hX.im_isMultiItoProcess r k).memLp_X t⟩)
    (fun r k ↦ ⟨(hY.re_isMultiItoProcess r k).memLp_X t, (hY.im_isMultiItoProcess r k).memLp_X t⟩)
  have hXY0_int := integrable_matrix_mul_trace_of_memLp
    (fun r k ↦ ⟨(hX.re_isMultiItoProcess r k).memLp_init, (hX.im_isMultiItoProcess r k).memLp_init⟩)
    (fun r k ↦ ⟨(hY.re_isMultiItoProcess r k).memLp_init, (hY.im_isMultiItoProcess r k).memLp_init⟩)
  have hX_μ : ∀ r k : κ, MemLp (fun p : ℝ≥0 × Ω ↦ (X p.1 p.2 r k).re) 2 μ ∧
      MemLp (fun p : ℝ≥0 × Ω ↦ (X p.1 p.2 r k).im) 2 μ := fun r k ↦
    ⟨(hX.re_isMultiItoProcess r k).memLp_timeMeasure hW_cont t,
     (hX.im_isMultiItoProcess r k).memLp_timeMeasure hW_cont t⟩
  have hY_μ : ∀ r k : κ, MemLp (fun p : ℝ≥0 × Ω ↦ (Y p.1 p.2 r k).re) 2 μ ∧
      MemLp (fun p : ℝ≥0 × Ω ↦ (Y p.1 p.2 r k).im) 2 μ := fun r k ↦
    ⟨(hY.re_isMultiItoProcess r k).memLp_timeMeasure hW_cont t,
     (hY.im_isMultiItoProcess r k).memLp_timeMeasure hW_cont t⟩
  have ha_μ : ∀ r k : κ, MemLp (fun p : ℝ≥0 × Ω ↦ (a p.1 p.2 r k).re) 2 μ ∧
      MemLp (fun p : ℝ≥0 × Ω ↦ (a p.1 p.2 r k).im) 2 μ := fun r k ↦
    ⟨(hX.re_isMultiItoProcess r k).brownianIntegrable_drift.memLp_timeMeasure t,
     (hX.im_isMultiItoProcess r k).brownianIntegrable_drift.memLp_timeMeasure t⟩
  have hc_μ : ∀ r k : κ, MemLp (fun p : ℝ≥0 × Ω ↦ (c p.1 p.2 r k).re) 2 μ ∧
      MemLp (fun p : ℝ≥0 × Ω ↦ (c p.1 p.2 r k).im) 2 μ := fun r k ↦
    ⟨(hY.re_isMultiItoProcess r k).brownianIntegrable_drift.memLp_timeMeasure t,
     (hY.im_isMultiItoProcess r k).brownianIntegrable_drift.memLp_timeMeasure t⟩
  have hb_μ : ∀ (j : ι) (r k : κ), MemLp (fun p : ℝ≥0 × Ω ↦ (b j p.1 p.2 r k).re) 2 μ ∧
      MemLp (fun p : ℝ≥0 × Ω ↦ (b j p.1 p.2 r k).im) 2 μ := fun j r k ↦
    ⟨((hX.re_isMultiItoProcess r k).brownianIntegrable_diff j).memLp_timeMeasure t,
     ((hX.im_isMultiItoProcess r k).brownianIntegrable_diff j).memLp_timeMeasure t⟩
  have hd_μ : ∀ (j : ι) (r k : κ), MemLp (fun p : ℝ≥0 × Ω ↦ (d j p.1 p.2 r k).re) 2 μ ∧
      MemLp (fun p : ℝ≥0 × Ω ↦ (d j p.1 p.2 r k).im) 2 μ := fun j r k ↦
    ⟨((hY.re_isMultiItoProcess r k).brownianIntegrable_diff j).memLp_timeMeasure t,
     ((hY.im_isMultiItoProcess r k).brownianIntegrable_diff j).memLp_timeMeasure t⟩
  have hrhs_int : Integrable (fun p : ℝ≥0 × Ω ↦
      (X p.1 p.2 * c p.1 p.2 + a p.1 p.2 * Y p.1 p.2 +
        ∑ j : ι, b j p.1 p.2 * d j p.1 p.2).trace) μ := by
    have hsum : (fun p : ℝ≥0 × Ω ↦
        (X p.1 p.2 * c p.1 p.2 + a p.1 p.2 * Y p.1 p.2 +
          ∑ j : ι, b j p.1 p.2 * d j p.1 p.2).trace) =
        fun p ↦ (X p.1 p.2 * c p.1 p.2).trace + (a p.1 p.2 * Y p.1 p.2).trace +
          ∑ j : ι, (b j p.1 p.2 * d j p.1 p.2).trace := by
      ext p; simp only [Matrix.trace_add, Matrix.trace_sum]
    rw [hsum]
    exact ((integrable_matrix_mul_trace_of_memLp hX_μ hc_μ).add
      (integrable_matrix_mul_trace_of_memLp ha_μ hY_μ)).add
      (integrable_finsetSum Finset.univ fun j _ ↦
        integrable_matrix_mul_trace_of_memLp (hb_μ j) (hd_μ j))
  have hent_int (r k : κ) :
      Integrable (fun ω ↦ X t ω r k * Y t ω k r) P ∧
      Integrable (fun ω ↦ X₀ ω r k * Y₀ ω k r) P := by
    refine ⟨integrable_complex_of_re_im ?_ ?_, integrable_complex_of_re_im ?_ ?_⟩
    · have h := ((hX.re_isMultiItoProcess r k).memLp_X t).integrable_mul
        ((hY.re_isMultiItoProcess k r).memLp_X t) |>.sub
        (((hX.im_isMultiItoProcess r k).memLp_X t).integrable_mul
          ((hY.im_isMultiItoProcess k r).memLp_X t))
      exact h.congr (.of_forall fun _ ↦ by simp [Complex.mul_re])
    · have h := ((hX.re_isMultiItoProcess r k).memLp_X t).integrable_mul
        ((hY.im_isMultiItoProcess k r).memLp_X t) |>.add
        (((hX.im_isMultiItoProcess r k).memLp_X t).integrable_mul
          ((hY.re_isMultiItoProcess k r).memLp_X t))
      exact h.congr (.of_forall fun _ ↦ by simp [Complex.mul_im])
    · have h := (hX.re_isMultiItoProcess r k).memLp_init.integrable_mul
        (hY.re_isMultiItoProcess k r).memLp_init |>.sub
        ((hX.im_isMultiItoProcess r k).memLp_init.integrable_mul
          (hY.im_isMultiItoProcess k r).memLp_init)
      exact h.congr (.of_forall fun _ ↦ by simp [Complex.mul_re])
    · have h := (hX.re_isMultiItoProcess r k).memLp_init.integrable_mul
        (hY.im_isMultiItoProcess k r).memLp_init |>.add
        ((hX.im_isMultiItoProcess r k).memLp_init.integrable_mul
          (hY.re_isMultiItoProcess k r).memLp_init)
      exact h.congr (.of_forall fun _ ↦ by simp [Complex.mul_im])
  have hrhs_rk_int (r k : κ) : Integrable (fun p : ℝ≥0 × Ω ↦
      X p.1 p.2 r k * c p.1 p.2 k r + a p.1 p.2 r k * Y p.1 p.2 k r +
        ∑ j : ι, b j p.1 p.2 r k * d j p.1 p.2 k r) μ := by
    refine integrable_complex_of_re_im ?_ ?_
    · have h := ((((hX_μ r k).1.integrable_mul (hc_μ k r).1).sub
          ((hX_μ r k).2.integrable_mul (hc_μ k r).2)).add
        (((ha_μ r k).1.integrable_mul (hY_μ k r).1).sub
          ((ha_μ r k).2.integrable_mul (hY_μ k r).2))).add
        (integrable_finsetSum Finset.univ fun j _ ↦
          ((hb_μ j r k).1.integrable_mul (hd_μ j k r).1).sub
            ((hb_μ j r k).2.integrable_mul (hd_μ j k r).2))
      exact h.congr (.of_forall fun _ ↦ by simp [Complex.add_re, Complex.mul_re, Complex.re_sum])
    · have h := ((((hX_μ r k).1.integrable_mul (hc_μ k r).2).add
          ((hX_μ r k).2.integrable_mul (hc_μ k r).1)).add
        (((ha_μ r k).1.integrable_mul (hY_μ k r).2).add
          ((ha_μ r k).2.integrable_mul (hY_μ k r).1))).add
        (integrable_finsetSum Finset.univ fun j _ ↦
          ((hb_μ j r k).1.integrable_mul (hd_μ j k r).2).add
            ((hb_μ j r k).2.integrable_mul (hd_μ j k r).1))
      exact h.congr (.of_forall fun _ ↦ by simp [Complex.add_im, Complex.mul_im, Complex.im_sum])
  have htr_eq : (∫ ω, (X t ω * Y t ω).trace ∂P) - (∫ ω, (X₀ ω * Y₀ ω).trace ∂P) =
      ∑ r : κ, ∑ k : κ,
        ((∫ ω, X t ω r k * Y t ω k r ∂P) - (∫ ω, X₀ ω r k * Y₀ ω k r ∂P)) := by
    have hlt : (fun ω ↦ (X t ω * Y t ω).trace) =
        fun ω ↦ ∑ r : κ, ∑ k : κ, X t ω r k * Y t ω k r := by
      ext ω; simp [Matrix.trace, Matrix.mul_apply]
    have hl0 : (fun ω ↦ (X₀ ω * Y₀ ω).trace) =
        fun ω ↦ ∑ r : κ, ∑ k : κ, X₀ ω r k * Y₀ ω k r := by
      ext ω; simp [Matrix.trace, Matrix.mul_apply]
    rw [hlt, hl0,
      integral_finsetSum Finset.univ (fun r _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
        (hent_int r k).1),
      integral_finsetSum Finset.univ (fun r _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
        (hent_int r k).2)]
    simp_rw [fun r ↦ integral_finsetSum Finset.univ fun k _ ↦ (hent_int r k).1,
      fun r ↦ integral_finsetSum Finset.univ fun k _ ↦ (hent_int r k).2,
      ← Finset.sum_sub_distrib]
  have hrhs_eq : ∫ p, (X p.1 p.2 * c p.1 p.2 + a p.1 p.2 * Y p.1 p.2 +
      ∑ j : ι, b j p.1 p.2 * d j p.1 p.2).trace ∂μ =
      ∑ r : κ, ∑ k : κ, ∫ p, (X p.1 p.2 r k * c p.1 p.2 k r + a p.1 p.2 r k * Y p.1 p.2 k r +
        ∑ j : ι, b j p.1 p.2 r k * d j p.1 p.2 k r) ∂μ := by
    have hrhs_fun : (fun p : ℝ≥0 × Ω ↦ (X p.1 p.2 * c p.1 p.2 + a p.1 p.2 * Y p.1 p.2 +
        ∑ j : ι, b j p.1 p.2 * d j p.1 p.2).trace) =
        fun p ↦ ∑ r : κ, ∑ k : κ, (X p.1 p.2 r k * c p.1 p.2 k r +
          a p.1 p.2 r k * Y p.1 p.2 k r + ∑ j : ι, b j p.1 p.2 r k * d j p.1 p.2 k r) := by
      ext p
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.sum_apply,
        Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
    rw [hrhs_fun, integral_finsetSum Finset.univ fun r _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hrhs_rk_int r k]
    exact Finset.sum_congr rfl fun r _ ↦
      integral_finsetSum Finset.univ fun k _ ↦ hrhs_rk_int r k
  rw [htr_eq, hrhs_eq]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  apply Complex.ext
  · rw [Complex.sub_re, ← RCLike.re_eq_complex_re, ← integral_re (hent_int r k).1,
      ← integral_re (hent_int r k).2, ← integral_re (hrhs_rk_int r k)]
    exact entry_trace_ibp_re hW_cont hW_orth hX hY t r k
  · rw [Complex.sub_im, ← RCLike.im_eq_complex_im, ← integral_im (hent_int r k).1,
      ← integral_im (hent_int r k).2, ← integral_im (hrhs_rk_int r k)]
    exact entry_trace_ibp_im hW_cont hW_orth hX hY t r k

end TraceAndExpectation

/-! ### 4. Adapted Continuous Trace-Norm Processes and Exponentially Weighted Trace Norm -/

section TraceNormSpace

variable {Ω κ : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω}

/-- Predicate stating that a `Matrix κ κ ℂ`-valued process `X` is `ℱ`-strongly adapted, has
almost surely continuous sample paths, and has integrable squared running supremum of its trace norm
on `[0, T]`. -/
@[expose] def IsAdaptedContinuousTraceNormSq (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (T : ℝ≥0) (X : ℝ≥0 → Ω → Matrix κ κ ℂ) : Prop :=
  StronglyAdapted ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
    Integrable (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, (X t.1 ω).traceNorm ^ 2) P

/-- Definitional unfolding of `ProbabilityTheory.IsAdaptedContinuousTraceNormSq`. -/
theorem isAdaptedContinuousTraceNormSq_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (T : ℝ≥0) (X : ℝ≥0 → Ω → Matrix κ κ ℂ) :
    IsAdaptedContinuousTraceNormSq ℱ P T X =
      (StronglyAdapted ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
        Integrable (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, (X t.1 ω).traceNorm ^ 2) P) := by rfl

/-- Characterization of `ProbabilityTheory.IsAdaptedContinuousTraceNormSq`. -/
theorem isAdaptedContinuousTraceNormSq_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {X : ℝ≥0 → Ω → Matrix κ κ ℂ} :
    IsAdaptedContinuousTraceNormSq ℱ P T X ↔
      StronglyAdapted ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
        Integrable (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, (X t.1 ω).traceNorm ^ 2) P := by rfl

/-- Exponentially weighted $L^2$-supremum trace norm on `[0, T]` with decay parameter `β : ℝ`:
$\|X\|_{\beta, T} \coloneqq \bigl(\mathbb{E}\bigl[\sup_{t \in [0,
  T]} e^{-\beta t} \|X_t\|_1^2\bigr]\bigr)^{1/2}$. -/
@[expose] def expWeightedTraceNorm (P : Measure Ω) (β : ℝ) (T : ℝ≥0)
    (X : ℝ≥0 → Ω → Matrix κ κ ℂ) : ℝ :=
  √(∫ ω, ⨆ t : Set.Icc (0 : ℝ≥0) T, Real.exp (-β * (t.1 : ℝ)) * (X t.1 ω).traceNorm ^ 2 ∂P)

/-- Definitional unfolding of `ProbabilityTheory.expWeightedTraceNorm`. -/
theorem expWeightedTraceNorm_def (P : Measure Ω) (β : ℝ) (T : ℝ≥0)
    (X : ℝ≥0 → Ω → Matrix κ κ ℂ) :
    expWeightedTraceNorm P β T X =
      √(∫ ω, ⨆ t : Set.Icc (0 : ℝ≥0) T,
        Real.exp (-β * (t.1 : ℝ)) * (X t.1 ω).traceNorm ^ 2 ∂P) := by rfl

/-- `expWeightedTraceNorm` is everywhere nonnegative. -/
theorem expWeightedTraceNorm_nonneg (P : Measure Ω) (β : ℝ) (T : ℝ≥0)
    (X : ℝ≥0 → Ω → Matrix κ κ ℂ) : 0 ≤ expWeightedTraceNorm P β T X :=
  Real.sqrt_nonneg _

/-- `expWeightedTraceNorm` of the zero process is `0`. -/
@[simp]
theorem expWeightedTraceNorm_zero (P : Measure Ω) (β : ℝ) (T : ℝ≥0) :
    expWeightedTraceNorm P β T (0 : ℝ≥0 → Ω → Matrix κ κ ℂ) = 0 := by
  let _ : Nonempty (Set.Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, zero_le⟩⟩
  simp [expWeightedTraceNorm_def, Matrix.traceNorm_zero]

/-- Complex homogeneity of `expWeightedTraceNorm`:
`expWeightedTraceNorm P β T (c • X) = ‖c‖ * expWeightedTraceNorm P β T X`. -/
@[simp]
theorem expWeightedTraceNorm_smul (P : Measure Ω) (β : ℝ) (T : ℝ≥0) (c : ℂ)
    (X : ℝ≥0 → Ω → Matrix κ κ ℂ) :
    expWeightedTraceNorm P β T (c • X) = ‖c‖ * expWeightedTraceNorm P β T X := by
  by_cases hc : c = 0
  · subst hc; simp only [zero_smul, expWeightedTraceNorm_zero, norm_zero, zero_mul]
  have hc2 : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
  let _ : Nonempty (Set.Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, zero_le⟩⟩
  have heq : (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T,
      Real.exp (-β * (t.1 : ℝ)) * ((c • X) t.1 ω).traceNorm ^ 2) =
      fun ω ↦ ‖c‖ ^ 2 * ⨆ t : Set.Icc (0 : ℝ≥0) T,
        Real.exp (-β * (t.1 : ℝ)) * (X t.1 ω).traceNorm ^ 2 := by
    ext ω
    have hpt (t : Set.Icc (0 : ℝ≥0) T) :
        Real.exp (-β * (t.1 : ℝ)) * ((c • X) t.1 ω).traceNorm ^ 2 =
          ‖c‖ ^ 2 * (Real.exp (-β * (t.1 : ℝ)) * (X t.1 ω).traceNorm ^ 2) := by
      simp only [Pi.smul_apply, Matrix.traceNorm_smul, mul_pow]; ring
    simp_rw [hpt]
    exact iSup_const_mul_eq_of_pos (‖c‖ ^ 2) hc2 _
  rw [expWeightedTraceNorm_def, heq, integral_const_mul,
    Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c), expWeightedTraceNorm_def]

/-- Every `IsMatrixMultiItoProcess` belongs to `IsAdaptedContinuousTraceNormSq` on every finite
horizon `T : ℝ≥0`. -/
theorem IsMatrixMultiItoProcess.isAdaptedContinuousTraceNormSq {ι : Type*} [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {X : ℝ≥0 → Ω → Matrix κ κ ℂ} {X₀ : Ω → Matrix κ κ ℂ}
    {a : ℝ≥0 → Ω → Matrix κ κ ℂ} {b : ι → ℝ≥0 → Ω → Matrix κ κ ℂ}
    (hX : IsMatrixMultiItoProcess ℱ W P hW X X₀ a b) (T : ℝ≥0) :
    IsAdaptedContinuousTraceNormSq ℱ P T X := by
  refine ⟨hX.stronglyAdapted, hX.ae_continuous, ?_⟩
  let S (ω : Ω) : ℝ := ⨆ t : Set.Icc (0 : ℝ≥0) T, (X t.1 ω).traceNorm ^ 2
  have hS_aem : AEStronglyMeasurable S P :=
    aestronglyMeasurable_iSup_Icc T
      (fun s ↦ (((continuous_traceNorm.pow 2).comp_stronglyMeasurable
        (hX.stronglyAdapted s)).mono (ℱ.le s)).measurable)
      (hX.ae_continuous.mono fun _ hω ↦ (continuous_traceNorm.pow 2).comp hω)
      (fun _ _ ↦ sq_nonneg _)
  let B (ω : Ω) : ℝ := (Fintype.card κ : ℝ) * ∑ r : κ, ∑ c : κ,
    ((sSup ((fun s ↦ |(X s ω r c).re|) '' Set.Icc 0 T)) ^ 2 +
     (sSup ((fun s ↦ |(X s ω r c).im|) '' Set.Icc 0 T)) ^ 2)
  have hB_int : Integrable B P :=
    (integrable_finsetSum Finset.univ fun r _ ↦ integrable_finsetSum Finset.univ fun c _ ↦
      ((hX.re_isMultiItoProcess r c).memLp_sSup_abs_Icc hW_cont T).integrable_sq.add
      ((hX.im_isMultiItoProcess r c).memLp_sSup_abs_Icc hW_cont T).integrable_sq).const_mul _
  refine hB_int.mono' hS_aem ?_
  have hre_cont : ∀ᵐ ω ∂P, ∀ r c : κ, Continuous (fun s ↦ (X s ω r c).re) :=
    ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun c ↦ (hX.re_isMultiItoProcess r c).ae_continuous_X
  have him_cont : ∀ᵐ ω ∂P, ∀ r c : κ, Continuous (fun s ↦ (X s ω r c).im) :=
    ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun c ↦ (hX.im_isMultiItoProcess r c).ae_continuous_X
  filter_upwards [hX.ae_continuous, hre_cont, him_cont] with ω hω hωre hωim
  let _ : Nonempty (Set.Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, zero_le⟩⟩
  have hbdd : BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) T ↦ (X t.1 ω).traceNorm ^ 2) :=
    (isCompact_range ((continuous_traceNorm.pow 2).comp (hω.comp continuous_subtype_val))).bddAbove
  rw [Real.norm_of_nonneg (le_ciSup_of_le hbdd ⟨0, ⟨le_rfl, zero_le⟩⟩ (sq_nonneg _))]
  refine ciSup_le fun t ↦ ?_
  have h1 : (X t.1 ω).traceNorm ^ 2 ≤ (Fintype.card κ : ℝ) * (X t.1 ω).hsNorm ^ 2 := by
    have h := pow_le_pow_left₀ (Matrix.traceNorm_nonneg _)
      (Matrix.traceNorm_le_sqrt_card_mul_hsNorm (X t.1 ω)) 2
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h
  have h2 : (X t.1 ω).hsNorm ^ 2 =
      ∑ r : κ, ∑ c : κ, ((X t.1 ω r c).re ^ 2 + (X t.1 ω r c).im ^ 2) := by
    rw [Matrix.hsNorm_apply, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _)]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h3 (r c : κ) : (X t.1 ω r c).re ^ 2 + (X t.1 ω r c).im ^ 2 ≤
      (sSup ((fun s ↦ |(X s ω r c).re|) '' Set.Icc 0 T)) ^ 2 +
      (sSup ((fun s ↦ |(X s ω r c).im|) '' Set.Icc 0 T)) ^ 2 := by
    rw [← sq_abs (X t.1 ω r c).re, ← sq_abs (X t.1 ω r c).im]
    exact add_le_add
      (pow_le_pow_left₀ (abs_nonneg _)
        (le_csSup (isCompact_Icc.image (hωre r c).abs).bddAbove ⟨t.1, t.2, rfl⟩) 2)
      (pow_le_pow_left₀ (abs_nonneg _)
        (le_csSup (isCompact_Icc.image (hωim r c).abs).bddAbove ⟨t.1, t.2, rfl⟩) 2)
  exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦ h3 r c) (Nat.cast_nonneg _))

end TraceNormSpace

/-! ### 5. Concrete Positive and Negative Witnesses on `MultiWienerSpace (Fin 2)` -/

section Witnesses

/-- **Concrete positive and negative witnesses** on `MultiWienerSpace (Fin 2)` with `Fin 2 × Fin 2`
complex matrices:
1. Two explicit `IsMatrixMultiItoProcess` instances `X, Y` satisfying `E[Tr(X_t Y_t)] = 3 t`,
   `IsAdaptedContinuousTraceNormSq`, and `0 < expWeightedTraceNorm`.
2. A strongly adapted discontinuous jump process `Z` failing both `IsMatrixMultiItoProcess` and
   `IsAdaptedContinuousTraceNormSq`. -/
theorem exists_matrixMultiItoProcess_witnesses :
    ∃ (X Y Z : ℝ≥0 → MultiWienerSpace (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
      (X₀ Y₀ : MultiWienerSpace (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
      (a c : ℝ≥0 → MultiWienerSpace (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
      (b d : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ),
      IsMatrixMultiItoProcess (multiWienerFiltration (Fin 2)) (multiWienerCoord (κ := Fin 2))
        (multiWienerMeasure (Fin 2)) (fun j ↦ isFilteredPreBrownianReal_multiWienerCoord j)
        X X₀ a b ∧
      IsMatrixMultiItoProcess (multiWienerFiltration (Fin 2)) (multiWienerCoord (κ := Fin 2))
        (multiWienerMeasure (Fin 2)) (fun j ↦ isFilteredPreBrownianReal_multiWienerCoord j)
        Y Y₀ c d ∧
      (∀ t : ℝ≥0,
        ∫ ω, (X t ω * Y t ω).trace ∂(multiWienerMeasure (Fin 2)) = 3 * (t : ℂ)) ∧
      IsAdaptedContinuousTraceNormSq (multiWienerFiltration (Fin 2))
        (multiWienerMeasure (Fin 2)) 1 X ∧
      0 < expWeightedTraceNorm (multiWienerMeasure (Fin 2)) 1 1 X ∧
      StronglyAdapted (multiWienerFiltration (Fin 2)) Z ∧
      ¬ IsMatrixMultiItoProcess (multiWienerFiltration (Fin 2)) (multiWienerCoord (κ := Fin 2))
        (multiWienerMeasure (Fin 2)) (fun j ↦ isFilteredPreBrownianReal_multiWienerCoord j)
        Z 0 0 0 ∧
      ¬ IsAdaptedContinuousTraceNormSq (multiWienerFiltration (Fin 2))
        (multiWienerMeasure (Fin 2)) 1 Z := by
  let Ω := MultiWienerSpace (Fin 2)
  let P := multiWienerMeasure (Fin 2)
  let ℱ := multiWienerFiltration (Fin 2)
  let W := multiWienerCoord (κ := Fin 2)
  let hW := fun j : Fin 2 ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2) j
  have hW_cont : ∀ j : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω) :=
    fun j ↦ .of_forall (continuous_multiWienerCoord j)
  have hbi_const (r : ℝ) : BrownianIntegrable ℱ P (fun _ _ ↦ r) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const r⟩
  have hW_lp (j : Fin 2) (t : ℝ≥0) : MemLp (W j t) 2 P := by
    simpa only [ENNReal.coe_ofNat, multiWienerCoord_zero, sub_zero] using
      memLp_sub_multiWienerCoord (κ := Fin 2) j (zero_le : (0 : ℝ≥0) ≤ t) 2
  have hW_pred (j : Fin 2) : IsStronglyPredictable ℱ (W j) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ (adapted_multiWienerCoord j t).stronglyMeasurable) (continuous_multiWienerCoord j)
  have hI0 : (hW 0).itoIntegral 1 ≡ᵐ[P] W 0 := (hW 0).itoIntegral_one_indist (hW_cont 0)
  have hI1 : (hW 1).itoIntegral 1 ≡ᵐ[P] W 1 := (hW 1).itoIntegral_one_indist (hW_cont 1)
  have hI_zero (j : Fin 2) : (hW j).itoIntegral 0 ≡ᵐ[P] 0 :=
    (hW j).itoIntegral_zero_indist (hW_cont j)
  have hW_ito (j : Fin 2) :
      IsMultiItoProcess ℱ W P hW (fun t ω ↦ W j t ω) (fun _ ↦ 0) (fun _ _ ↦ 0)
        (fun k _ _ ↦ if k = j then 1 else 0) := by
    rw [isMultiItoProcess_iff]
    refine ⟨stronglyMeasurable_const, MemLp.zero, hW_pred j, hW_cont j, hW_lp j,
      hbi_const 0, fun k ↦ ?_, fun t ↦ ?_⟩
    · by_cases hkj : k = j
      · simpa [hkj] using hbi_const 1
      · simpa [hkj] using hbi_const 0
    · fin_cases j
      · filter_upwards [hI0.ae_eq_eval t, (hI_zero 1).ae_eq_eval t] with ω h0 h1
        have h1' : (hW 0).itoIntegral (fun _ _ ↦ (1 : ℝ)) t ω = W 0 t ω := h0
        have h0' : (hW 1).itoIntegral (fun _ _ ↦ (0 : ℝ)) t ω = 0 := h1
        simp [Fin.sum_univ_two, h1', h0']
      · filter_upwards [(hI_zero 0).ae_eq_eval t, hI1.ae_eq_eval t] with ω h0 h1
        have h0' : (hW 0).itoIntegral (fun _ _ ↦ (0 : ℝ)) t ω = 0 := h0
        have h1' : (hW 1).itoIntegral (fun _ _ ↦ (1 : ℝ)) t ω = W 1 t ω := h1
        simp [Fin.sum_univ_two, h0', h1']
  have hnegW1_ito :
      IsMultiItoProcess ℱ W P hW (fun t ω ↦ -(W 1 t ω)) (fun _ ↦ 0) (fun _ _ ↦ 0)
        (fun k _ _ ↦ if k = 1 then -1 else 0) := by
    have hlin := isMultiItoProcess_linearComb hW_cont (hW_ito 1) (hW_ito 1) (-1) 0
    have hX_eq : (fun t ω ↦ (-1 : ℝ) * W 1 t ω + 0 * W 1 t ω) = fun t ω ↦ -(W 1 t ω) := by
      ext t ω; ring
    have h0_eq : (fun _ : Ω ↦ (-1 : ℝ) * (0 : ℝ) + 0 * 0) = fun _ ↦ 0 := by ext ω; ring
    have ha_eq : (fun (_ : ℝ≥0) (_ : Ω) ↦ (-1 : ℝ) * (0 : ℝ) + 0 * 0) = fun _ _ ↦ 0 := by
      ext s ω; ring
    have hb_eq : (fun (j : Fin 2) (_s : ℝ≥0) (_ω : Ω) ↦
        (-1 : ℝ) * (if j = 1 then (1 : ℝ) else 0) +
          0 * (if j = 1 then (1 : ℝ) else 0)) =
        fun (k : Fin 2) _ _ ↦ if k = 1 then -1 else 0 := by
      ext k s ω; split_ifs <;> simp
    rw [hX_eq, h0_eq] at hlin
    convert hlin using 1
    exact hb_eq.symm
  have ht_ito : IsMultiItoProcess ℱ W P hW (fun t _ ↦ (t : ℝ)) (fun _ ↦ 0)
      (fun _ _ ↦ 1) (fun _ _ _ ↦ 0) := by
    have hpred_t : IsStronglyPredictable ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) :=
      StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        fun _ ↦ NNReal.continuous_coe
    rw [isMultiItoProcess_iff]
    refine ⟨stronglyMeasurable_const, MemLp.zero, hpred_t, .of_forall fun _ ↦ NNReal.continuous_coe,
      fun t ↦ memLp_const (t : ℝ), hbi_const 1, fun _ ↦ hbi_const 0, fun t ↦ ?_⟩
    filter_upwards [(hI_zero 0).ae_eq_eval t, (hI_zero 1).ae_eq_eval t] with ω h0 h1
    have hvol : ∫ _s in Set.Ioc 0 t, (1 : ℝ) ∂nnvolume = (t : ℝ) := by
      rw [← timeMeasure_eq_nnvolume_restrict, integral_const, smul_eq_mul, mul_one,
        Measure.real, timeMeasure_univ, ENNReal.coe_toReal]
    have h0' : (hW 0).itoIntegral (fun _ _ ↦ (0 : ℝ)) t ω = 0 := h0
    have h1' : (hW 1).itoIntegral (fun _ _ ↦ (0 : ℝ)) t ω = 0 := h1
    simp [Fin.sum_univ_two, h0', h1', hvol]
  let X : ℝ≥0 → Ω → Matrix (Fin 2) (Fin 2) ℂ :=
    fun t ω ↦ !![(W 0 t ω : ℂ), Complex.I * (W 1 t ω : ℂ); 0, (t : ℂ)]
  let Y : ℝ≥0 → Ω → Matrix (Fin 2) (Fin 2) ℂ :=
    fun t ω ↦ !![(W 0 t ω : ℂ), 0; -Complex.I * (W 1 t ω : ℂ), 1]
  let Z : ℝ≥0 → Ω → Matrix (Fin 2) (Fin 2) ℂ :=
    fun t _ ↦ if t = 0 then 0 else (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let X₀ : Ω → Matrix (Fin 2) (Fin 2) ℂ := 0
  let Y₀ : Ω → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ !![0, 0; 0, 1]
  let a : ℝ≥0 → Ω → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ ↦ !![0, 0; 0, 1]
  let c : ℝ≥0 → Ω → Matrix (Fin 2) (Fin 2) ℂ := 0
  let b : Fin 2 → ℝ≥0 → Ω → Matrix (Fin 2) (Fin 2) ℂ
    | 0 => fun _ _ ↦ !![1, 0; 0, 0]
    | 1 => fun _ _ ↦ !![0, Complex.I; 0, 0]
  let d : Fin 2 → ℝ≥0 → Ω → Matrix (Fin 2) (Fin 2) ℂ
    | 0 => fun _ _ ↦ !![1, 0; 0, 0]
    | 1 => fun _ _ ↦ !![0, 0; -Complex.I, 0]
  have hzero_ito : IsMultiItoProcess ℱ W P hW (fun _ _ ↦ (0 : ℝ)) (fun _ ↦ 0)
      (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) :=
    isMultiItoProcess_zero hW_cont
  have hone_ito : IsMultiItoProcess ℱ W P hW (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ 1)
      (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) :=
    isMultiItoProcess_const hW_cont 1
  have hW_ito_lam := hW_ito
  have ht_ito_lam := ht_ito
  have coe_ito {X₁ X₂ : ℝ≥0 → Ω → ℝ} {I₁ I₂ : Ω → ℝ} {a₁ a₂ : ℝ≥0 → Ω → ℝ}
      {b₁ b₂ : Fin 2 → ℝ≥0 → Ω → ℝ}
      (h : IsMultiItoProcess ℱ W P hW X₁ I₁ a₁ b₁)
      (hXeq : ∀ t ω, X₁ t ω = X₂ t ω) (hIeq : ∀ ω, I₁ ω = I₂ ω)
      (haeq : ∀ s ω, a₁ s ω = a₂ s ω) (hbeq : ∀ k s ω, b₁ k s ω = b₂ k s ω) :
      IsMultiItoProcess ℱ W P hW X₂ I₂ a₂ b₂ := by
    have h1 : X₁ = X₂ := funext fun t ↦ funext fun ω ↦ hXeq t ω
    have h2 : I₁ = I₂ := funext fun ω ↦ hIeq ω
    have h3 : a₁ = a₂ := funext fun s ↦ funext fun ω ↦ haeq s ω
    have h4 : b₁ = b₂ := funext fun k ↦ funext fun s ↦ funext fun ω ↦ hbeq k s ω
    subst h1 h2 h3 h4
    exact h
  have hX : IsMatrixMultiItoProcess ℱ W P hW X X₀ a b := fun r c' ↦ by
    fin_cases r <;> fin_cases c'
    · refine ⟨coe_ito (hW_ito_lam 0) (fun t ω ↦ by simp [X]) (fun ω ↦ by simp [X₀])
        (fun s ω ↦ by simp [a]) (fun k s ω ↦ by fin_cases k <;> simp [b]),
        coe_ito hzero_ito (fun t ω ↦ by simp [X]) (fun ω ↦ by simp [X₀])
          (fun s ω ↦ by simp [a]) (fun k s ω ↦ by fin_cases k <;> simp [b])⟩
    · refine ⟨coe_ito hzero_ito (fun t ω ↦ by simp [X]) (fun ω ↦ by simp [X₀])
        (fun s ω ↦ by simp [a]) (fun k s ω ↦ by fin_cases k <;> simp [b]),
        coe_ito (hW_ito_lam 1) (fun t ω ↦ by simp [X]) (fun ω ↦ by simp [X₀])
          (fun s ω ↦ by simp [a]) (fun k s ω ↦ by fin_cases k <;> simp [b])⟩
    · refine ⟨coe_ito hzero_ito (fun t ω ↦ by simp [X]) (fun ω ↦ by simp [X₀])
        (fun s ω ↦ by simp [a]) (fun k s ω ↦ by fin_cases k <;> simp [b]),
        coe_ito hzero_ito (fun t ω ↦ by simp [X]) (fun ω ↦ by simp [X₀])
          (fun s ω ↦ by simp [a]) (fun k s ω ↦ by fin_cases k <;> simp [b])⟩
    · refine ⟨coe_ito ht_ito_lam (fun t ω ↦ by simp [X]) (fun ω ↦ by simp [X₀])
        (fun s ω ↦ by simp [a]) (fun k s ω ↦ by fin_cases k <;> simp [b]),
        coe_ito hzero_ito (fun t ω ↦ by simp [X]) (fun ω ↦ by simp [X₀])
          (fun s ω ↦ by simp [a]) (fun k s ω ↦ by fin_cases k <;> simp [b])⟩
  have hY : IsMatrixMultiItoProcess ℱ W P hW Y Y₀ c d := fun r c' ↦ by
    fin_cases r <;> fin_cases c'
    · refine ⟨coe_ito (hW_ito_lam 0) (fun t ω ↦ by simp [Y]) (fun ω ↦ by simp [Y₀])
        (fun s ω ↦ by simp [c]) (fun k s ω ↦ by fin_cases k <;> simp [d]),
        coe_ito hzero_ito (fun t ω ↦ by simp [Y]) (fun ω ↦ by simp [Y₀])
          (fun s ω ↦ by simp [c]) (fun k s ω ↦ by fin_cases k <;> simp [d])⟩
    · refine ⟨coe_ito hzero_ito (fun t ω ↦ by simp [Y]) (fun ω ↦ by simp [Y₀])
        (fun s ω ↦ by simp [c]) (fun k s ω ↦ by fin_cases k <;> simp [d]),
        coe_ito hzero_ito (fun t ω ↦ by simp [Y]) (fun ω ↦ by simp [Y₀])
          (fun s ω ↦ by simp [c]) (fun k s ω ↦ by fin_cases k <;> simp [d])⟩
    · refine ⟨coe_ito hzero_ito (fun t ω ↦ by simp [Y]) (fun ω ↦ by simp [Y₀])
        (fun s ω ↦ by simp [c]) (fun k s ω ↦ by fin_cases k <;> simp [d]),
        coe_ito hnegW1_ito (fun t ω ↦ by simp [Y]) (fun ω ↦ by simp [Y₀])
          (fun s ω ↦ by simp [c]) (fun k s ω ↦ by fin_cases k <;> simp [d])⟩
    · refine ⟨coe_ito hone_ito (fun t ω ↦ by simp [Y]) (fun ω ↦ by simp [Y₀])
        (fun s ω ↦ by simp [c]) (fun k s ω ↦ by fin_cases k <;> simp [d]),
        coe_ito hzero_ito (fun t ω ↦ by simp [Y]) (fun ω ↦ by simp [Y₀])
          (fun s ω ↦ by simp [c]) (fun k s ω ↦ by fin_cases k <;> simp [d])⟩
  have hibp (t : ℝ≥0) : ∫ ω, (X t ω * Y t ω).trace ∂P = 3 * (t : ℂ) := by
    have hformula :=
      hX.integral_trace_mul_sub_eq hW_cont isCrossOrthogonalBrownian_multiWienerCoord hY t
    have h0 : ∫ ω, (X₀ ω * Y₀ ω).trace ∂P = 0 := by simp [X₀]
    have hrhs : (fun p : ℝ≥0 × Ω ↦ (X p.1 p.2 * c p.1 p.2 + a p.1 p.2 * Y p.1 p.2 +
        ∑ j : Fin 2, b j p.1 p.2 * d j p.1 p.2).trace) = fun _ ↦ (3 : ℂ) := by
      ext p
      simp only [X, Y, a, c, b, d, Fin.sum_univ_two, Pi.zero_apply, mul_zero, zero_add]
      simp [Matrix.trace]; norm_num
    have huniv : ((timeMeasure t).prod P) Set.univ = t := by
      rw [← Set.univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ, mul_one]
    rw [h0, sub_zero, hrhs, integral_const, Measure.real, huniv, ENNReal.coe_toReal,
      Complex.real_smul] at hformula
    rw [hformula]; ring
  have hX_space : IsAdaptedContinuousTraceNormSq ℱ P 1 X :=
    hX.isAdaptedContinuousTraceNormSq hW_cont 1
  have hX_pos : 0 < expWeightedTraceNorm P 1 1 X := by
    refine lt_of_le_of_ne (expWeightedTraceNorm_nonneg P 1 1 X) fun heq0 ↦ ?_
    let g (ω : Ω) : ℝ := ⨆ t : Set.Icc (0 : ℝ≥0) 1,
      Real.exp (-1 * (t.1 : ℝ)) * (X t.1 ω).traceNorm ^ 2
    have hX_cont_all (ω : Ω) : Continuous (fun t : ℝ≥0 ↦ X t ω) := by
      refine continuous_matrix_iff.mpr fun r c' ↦ ?_
      fin_cases r <;> fin_cases c'
      · exact ⟨by simpa [X] using continuous_multiWienerCoord 0 ω,
          by simpa [X] using continuous_const⟩
      · exact ⟨by simpa [X] using continuous_const,
          by simpa [X] using continuous_multiWienerCoord 1 ω⟩
      · exact ⟨by simpa [X] using continuous_const, by simpa [X] using continuous_const⟩
      · exact ⟨by simpa [X] using NNReal.continuous_coe, by simpa [X] using continuous_const⟩
    have hg_bdd (ω : Ω) : BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) 1 ↦
        Real.exp (-1 * (t.1 : ℝ)) * (X t.1 ω).traceNorm ^ 2) :=
      (isCompact_range ((Real.continuous_exp.comp (continuous_const.mul
        (NNReal.continuous_coe.comp continuous_subtype_val))).mul
        ((continuous_traceNorm.pow 2).comp
          ((hX_cont_all ω).comp continuous_subtype_val)))).bddAbove
    have hg_nn (ω : Ω) : 0 ≤ g ω :=
      le_ciSup_of_le (hg_bdd ω) ⟨0, le_rfl, zero_le⟩
        (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    have hg_int : Integrable g P := by
      refine hX_space.2.2.mono' ?_ (.of_forall fun ω ↦ ?_)
      · exact aestronglyMeasurable_iSup_Icc 1
          (fun s ↦ measurable_const.mul (((continuous_traceNorm.pow 2).comp_stronglyMeasurable
            (hX.stronglyAdapted s)).mono (ℱ.le s)).measurable)
          (.of_forall fun ω ↦ (Real.continuous_exp.comp (continuous_const.mul
            NNReal.continuous_coe)).mul ((continuous_traceNorm.pow 2).comp (hX_cont_all ω)))
          (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      · rw [Real.norm_of_nonneg (hg_nn ω)]
        have hbdd : BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) 1 ↦
            (X t.1 ω).traceNorm ^ 2) :=
          (isCompact_range ((continuous_traceNorm.pow 2).comp
            ((hX_cont_all ω).comp continuous_subtype_val))).bddAbove
        refine ciSup_le fun t ↦ (mul_le_of_le_one_left (sq_nonneg _)
          (Real.exp_le_one_iff.mpr (by linarith [t.1.coe_nonneg]))).trans (le_ciSup hbdd t)
    have hint0 : ∫ ω, g ω ∂P = 0 := by
      have hsq := congrArg (· ^ 2) heq0.symm
      rw [zero_pow two_ne_zero, expWeightedTraceNorm_def,
        Real.sq_sqrt (integral_nonneg hg_nn)] at hsq
      exact hsq
    have hgae : g =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp hint0
    have hW0_ae : (fun ω ↦ W 0 1 ω) =ᵐ[P] 0 := by
      filter_upwards [hgae] with ω hω
      have hle1 : Real.exp (-1 * ((1 : ℝ≥0) : ℝ)) * (X 1 ω).traceNorm ^ 2 ≤ g ω :=
        le_ciSup (hg_bdd ω) ⟨1, zero_le, le_rfl⟩
      rw [hω, Pi.zero_apply] at hle1
      have htr0 : (X 1 ω).traceNorm = 0 := by
        have hsq0 : (X 1 ω).traceNorm ^ 2 ≤ 0 :=
          nonpos_of_mul_nonpos_right hle1 (Real.exp_pos _)
        have hsq_eq : (X 1 ω).traceNorm ^ 2 = 0 := le_antisymm hsq0 (sq_nonneg _)
        exact sq_eq_zero_iff.mp hsq_eq
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re)
        (Matrix.traceNorm_eq_zero_iff.mp htr0)
      simpa [X] using h00
    have hsq1 : ∫ ω, (W 0 1 ω) ^ 2 ∂P = 1 := by
      have heq := (hW 0).integral_sq_itoIntegral (hW_cont 0) (hbi_const 1) 1
      have hlhs : ∫ ω, ((hW 0).itoIntegral 1 1 ω) ^ 2 ∂P = ∫ ω, (W 0 1 ω) ^ 2 ∂P :=
        integral_congr_ae ((hI0.ae_eq_eval 1).mono fun ω hω ↦ by dsimp only; rw [hω])
      have huniv : ((timeMeasure 1).prod P) Set.univ = 1 := by
        rw [← Set.univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ, mul_one,
          ENNReal.coe_one]
      have hrhs : ∫ (_p : ℝ≥0 × Ω), (1 : ℝ) ^ 2 ∂((timeMeasure 1).prod P) = 1 := by
        simp only [one_pow]
        rw [integral_const, Measure.real, huniv]
        simp
      change ∫ ω, ((hW 0).itoIntegral 1 1 ω) ^ 2 ∂P =
        ∫ (_p : ℝ≥0 × Ω), (1 : ℝ) ^ 2 ∂((timeMeasure 1).prod P) at heq
      rwa [hlhs, hrhs] at heq
    have hsq0 : ∫ ω, (W 0 1 ω) ^ 2 ∂P = 0 := by
      rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ))
        (hW0_ae.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω]; norm_num)]
      simp
    linarith
  have hZ_sa : StronglyAdapted ℱ Z := fun t ↦ by
    by_cases ht : t = 0
    · rw [show Z t = 0 by ext _ _ _; simp [Z, ht]]; exact stronglyMeasurable_zero
    · rw [show Z t = fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) by ext _ _ _; simp [Z, ht]]
      exact stronglyMeasurable_const
  have hZ_not_cont : ¬ ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω) := by
    intro hc
    obtain ⟨ω, hcont⟩ := hc.exists
    have hcont00 : Continuous (fun t ↦ (Z t ω 0 0).re) :=
      Complex.continuous_re.comp ((continuous_apply 0).comp ((continuous_apply 0).comp hcont))
    have hlim : Tendsto (fun n : ℕ ↦ (Z (1 / ((n : ℝ≥0) + 1)) ω 0 0).re) atTop
        (𝓝 (Z 0 ω 0 0).re) :=
      (hcont00.tendsto 0).comp
        (NNReal.tendsto_coe.mp (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    rw [show (fun n : ℕ ↦ (Z (1 / ((n : ℝ≥0) + 1)) ω 0 0).re) = fun _ ↦ (1 : ℝ) from
        funext fun n ↦ by simp [Z],
      show (Z 0 ω 0 0).re = 0 by simp [Z]] at hlim
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)
  exact ⟨X, Y, Z, X₀, Y₀, a, c, b, d, hX, hY, hibp, hX_space, hX_pos, hZ_sa,
    fun hZ ↦ hZ_not_cont hZ.ae_continuous, fun hZs ↦ hZ_not_cont hZs.2.1⟩

end Witnesses

end ProbabilityTheory

end
end
