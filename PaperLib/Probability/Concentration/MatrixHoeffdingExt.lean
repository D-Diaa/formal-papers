module

public import PaperLib.Probability.Concentration.MatrixChernoff

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Matrix Hoeffding Inequalities With and Without Replacement

This module establishes sharp sub-Gaussian Matrix Hoeffding moment-generating function bounds and
exponential tail inequalities for sums and empirical averages of bounded real symmetric random
matrices `Matrix d d ℝ` under `Matrix.Norms.L2Operator` and `MatrixOrder`, covering both mutually
independent summands and finite-population sampling without replacement:

1. **Sharp scalar and symmetric-matrix Hoeffding cosh/sinh majorants**: convexity of
   `x ↦ exp (θ * x)` on `[-b, b]` (`Real.exp_mul_le_cosh_add_sinh_div`), spectral lifting via `cfc`
   (`Matrix.exp_smul_le_cosh_smul_one_add_sinh_div`), centered expectation and logarithmic MGF
   bounds via `Real.cosh_le_exp_half_sq` without Rademacher symmetrization loss, and the
   PSD-interval difference bound `‖A - C‖ ≤ B` for `0 ≤ A, C ≤ B • 1`.
2. **Independent Matrix Hoeffding inequalities**: master trace-exponential MGF bound via operator
   monotonicity of `cfc Real.log` and iterated Lieb concavity
   (`Matrix.integral_trace_exp_add_sum_le`), together with `lambdaMax`, `lambdaMin`, operator-norm,
   `Fintype` `univ`, and zero-variance tail bounds with sharp exponent
   `-t ^ 2 / (2 * ∑ i ∈ s, b i ^ 2)`.
3. **Without-replacement Matrix Hoeffding inequalities**: trace-exponential MGF and `lambdaMax`,
   `lambdaMin`, and operator-norm tail bounds for uniform permutations `π : Ω → Equiv.Perm (Fin n)`
   and embeddings `e : Fin m ↪ Fin n` via
   `ProbabilityTheory.hoeffding_withoutReplacement_le_withReplacement_integral` and
   `Matrix.convexOn_trace_exp_isSymm_real`.
4. **Empirical-average and PSD-interval corollaries**: uncentered independent and finite-population
   without-replacement empirical-average bounds around the mean, including `[0, B • 1]`
   specializations achieving exponent `-m * ε ^ 2 / (2 * B ^ 2)` without factor-`4` triangle loss.
5. **Non-vacuity and sharpness witnesses**: `Fin 2` witnesses for non-commuting Pauli-Rademacher
   summands (`0 < LHS ≤ RHS < 1`), equality `‖A - C‖ = B` on `[0, B • 1]`, and failure when either
   zero-mean centering or mutual independence is omitted.

## Main declarations

* `Real.exp_mul_le_cosh_add_sinh_div`, `Matrix.exp_smul_le_cosh_smul_one_add_sinh_div`,
  `Matrix.integrable_exp_smul`, `Matrix.integral_exp_smul_le_exp_sq_div_two_smul_one`,
  `Matrix.cfc_log_integral_exp_smul_le_sq_div_two_smul_one`,
  `Matrix.norm_sub_le_of_posSemidef_of_le_smul_one`
* `Matrix.integral_trace_exp_smul_sum_le`, `Matrix.integral_trace_exp_smul_univ_sum_le`,
  `Matrix.matrix_hoeffding_lambdaMax_ge`, `Matrix.matrix_hoeffding_univ_lambdaMax_ge`,
  `Matrix.matrix_hoeffding_lambdaMin_le`, `Matrix.matrix_hoeffding_univ_lambdaMin_le`,
  `Matrix.matrix_hoeffding_norm_ge`, `Matrix.matrix_hoeffding_univ_norm_ge`,
  `Matrix.matrix_hoeffding_norm_ge_eq_zero`
* `Matrix.integral_trace_exp_smul_sum_withoutReplacement_le`,
  `Matrix.matrix_hoeffding_withoutReplacement_lambdaMax_ge`,
  `Matrix.matrix_hoeffding_withoutReplacement_lambdaMin_le`,
  `Matrix.matrix_hoeffding_withoutReplacement_norm_ge`
* `Matrix.matrix_hoeffding_norm_avg_sub_mean_ge`,
  `Matrix.matrix_hoeffding_norm_avg_sub_mean_ge_of_Icc`,
  `Matrix.matrix_hoeffding_withoutReplacement_norm_avg_sub_mean_ge`,
  `Matrix.matrix_hoeffding_withoutReplacement_norm_avg_sub_mean_ge_of_Icc`
* `Matrix.matrix_hoeffding_witness_fin_two`, `Matrix.psd_interval_norm_sub_witness_fin_two`,
  `Matrix.not_matrix_hoeffding_without_zero_mean_fin_two`,
  `Matrix.not_matrix_hoeffding_without_indep_fin_two`
-/

public section

noncomputable section

open Finset MeasureTheory NormedSpace ProbabilityTheory Set
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace Real

/-- **Scalar Hoeffding cosh/sinh chord inequality**: for `0 < b`, `θ : ℝ`, and `x ∈ [-b, b]`,
`exp (θ * x) ≤ cosh (θ * b) + (sinh (θ * b) / b) * x`. -/
theorem exp_mul_le_cosh_add_sinh_div {b x : ℝ} (hb : 0 < b) (θ : ℝ) (hx : x ∈ Set.Icc (-b) b) :
    Real.exp (θ * x) ≤ Real.cosh (θ * b) + (Real.sinh (θ * b) / b) * x := by
  have ht : |x / b| ≤ 1 := abs_le.mpr
    ⟨(le_div_iff₀ hb).mpr (by linarith [hx.1]), (div_le_iff₀ hb).mpr (by linarith [hx.2])⟩
  have h := Real.exp_mul_le_cosh_add_mul_sinh ht (θ * b)
  have harg : x / b * (θ * b) = θ * x := by field_simp [hb.ne']
  have hrhs : x / b * Real.sinh (θ * b) = Real.sinh (θ * b) / b * x := by ring
  rwa [harg, hrhs] at h

end Real

namespace Matrix

/-! ### 1. Sharp Symmetric-Matrix Hoeffding Cosh/Sinh Majorant and PSD-Interval Norm Helper -/

section Majorant

private lemma isSymm_finsetSum_mh {d ι : Type*} {s : Finset ι} {f : ι → Matrix d d ℝ}
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  classical
  induction s using Finset.induction with
  | empty => exact isSymm_zero
  | @insert a s' ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self a s')).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma aemeasurable_of_aestronglyMeasurable_mh {d Ω : Type*} [Finite d] [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → Matrix d d ℝ} (hf : AEStronglyMeasurable f μ) :
    AEMeasurable f μ := by
  cases nonempty_fintype d
  let e : Matrix d d ℝ ≃L[ℝ] (d → d → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv (LinearEquiv.refl ℝ (Matrix d d ℝ))
  exact (e.continuous.comp_aestronglyMeasurable hf).aemeasurable

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma cfc_real_exp_eq_exp_mh {A : Matrix d d ℝ} (hA : A.IsHermitian) :
    cfc Real.exp A = exp A := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  exact CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint

private lemma continuous_exp_real_mh : Continuous (exp : Matrix d d ℝ → Matrix d d ℝ) := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  exact NormedSpace.exp_continuous

private lemma abs_mem_spectrum_le_norm_mh {A : Matrix d d ℝ} (hA : A.IsHermitian) {x : ℝ}
    (hx : x ∈ spectrum ℝ A) : |x| ≤ ‖A‖ := by
  rw [hA.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
  rw [hA.l2_opNorm_eq_norm_eigenvalues]
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm hA.eigenvalues i

private lemma norm_exp_le_of_symm_mh {A : Matrix d d ℝ} (hA : A.IsSymm) {r : ℝ} (hAr : ‖A‖ ≤ r) :
    ‖exp A‖ ≤ Real.exp r := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  have hH := isHermitian_iff_isSymm.mpr hA
  rw [← cfc_real_exp_eq_exp_mh hH]
  refine norm_cfc_le (Real.exp_nonneg r) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x)]
  exact Real.exp_le_exp.mpr ((le_abs_self x).trans ((abs_mem_spectrum_le_norm_mh hH hx).trans hAr))

private lemma isSymm_integral_mh {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Matrix d d ℝ} (hf_int : Integrable f μ) (hf_symm : ∀ᵐ ω ∂μ, (f ω).IsSymm) :
    (∫ ω, f ω ∂μ).IsSymm := by
  let T : Matrix d d ℝ →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
    { toFun := transpose, map_add' := transpose_add, map_smul' := transpose_smul }
  have hT := (T.integral_comp_comm hf_int).symm
  change T (∫ ω, f ω ∂μ) = ∫ ω, f ω ∂μ
  rw [hT]; exact integral_congr_ae hf_symm

private lemma integral_mono_loewner_ae_mh {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → Matrix d d ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : ∀ᵐ ω ∂μ, f ω ≤ g ω) : ∫ ω, f ω ∂μ ≤ ∫ ω, g ω ∂μ := by
  rw [Matrix.le_iff, ← integral_sub hg hf]
  have hpsd : ∀ᵐ ω ∂μ, (g ω - f ω).PosSemidef := by
    filter_upwards [hfg] with ω hω; exact Matrix.le_iff.mp hω
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr (isSymm_integral_mh
    (hg.sub hf) (by filter_upwards [hpsd] with ω hω; exact isHermitian_iff_isSymm.mp hω.1)))
    fun v ↦ ?_
  let L : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ star v ⬝ᵥ M *ᵥ v
      map_add' := fun M N ↦ by simp [add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [smul_mulVec, dotProduct_smul] }
  have hL : L (∫ ω, (g - f) ω ∂μ) = ∫ ω, L ((g - f) ω) ∂μ :=
    (L.integral_comp_comm (hg.sub hf)).symm
  change 0 ≤ L (∫ ω, (g - f) ω ∂μ)
  rw [hL]
  exact integral_nonneg_of_ae (by filter_upwards [hpsd] with ω hω; exact hω.re_dotProduct_nonneg v)

/-- **Symmetric-matrix Loewner cosh/sinh chord inequality**: for any real symmetric matrix `A` with
`‖A‖ ≤ b` (`0 < b`) and any `θ : ℝ`,
`exp (θ • A) ≤ cosh (θ * b) • 1 + (sinh (θ * b) / b) • A`. -/
theorem exp_smul_le_cosh_smul_one_add_sinh_div {A : Matrix d d ℝ} (hA : A.IsSymm) {b : ℝ}
    (hb : 0 < b) (hAb : ‖A‖ ≤ b) (θ : ℝ) :
    exp (θ • A) ≤ Real.cosh (θ * b) • (1 : Matrix d d ℝ) + (Real.sinh (θ * b) / b) • A := by
  set c₀ : ℝ := Real.cosh (θ * b)
  set c₁ : ℝ := Real.sinh (θ * b) / b
  have hH := isHermitian_iff_isSymm.mpr hA
  have hθH := isHermitian_iff_isSymm.mpr (hA.smul θ)
  have hfin := A.finite_real_spectrum
  rw [← cfc_real_exp_eq_exp_mh hθH,
    ← cfc_comp_smul θ Real.exp A Real.continuous_exp.continuousOn hH.isSelfAdjoint,
    show c₀ • (1 : Matrix d d ℝ) + c₁ • A = cfc (fun x : ℝ ↦ c₀ + c₁ * x) A by
      rw [cfc_add A (fun _ : ℝ ↦ c₀) (fun x : ℝ ↦ c₁ * x) (hfin.continuousOn _)
        (hfin.continuousOn _), cfc_const c₀ A hH.isSelfAdjoint, Algebra.algebraMap_eq_smul_one,
        cfc_const_mul c₁ _ A (hfin.continuousOn _), cfc_id' ℝ A hH.isSelfAdjoint]]
  refine cfc_mono (fun x hx ↦ ?_) (hfin.continuousOn _) (hfin.continuousOn _)
  exact Real.exp_mul_le_cosh_add_sinh_div hb θ
    (abs_le.mp ((abs_mem_spectrum_le_norm_mh hH hx).trans hAb))

/-- Bochner integrability of `ω ↦ exp (θ • X ω)` for an a.e. strongly measurable, a.e. symmetric,
bounded random matrix `X` on a finite measure space. -/
lemma integrable_exp_smul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → Matrix d d ℝ} (hXm : AEStronglyMeasurable X μ) (hXs : ∀ᵐ ω ∂μ, (X ω).IsSymm)
    {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) (θ : ℝ) :
    Integrable (fun ω ↦ exp (θ • X ω)) μ := by
  refine Integrable.of_bound
    ((continuous_exp_real_mh (d := d)).comp_aestronglyMeasurable (hXm.const_smul θ))
    (Real.exp (|θ| * max b 0)) ?_
  filter_upwards [hXs, hXb] with ω hs hbω
  refine norm_exp_le_of_symm_mh (hs.smul θ) ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hbω.trans (le_max_left b 0)) (abs_nonneg θ)

/-- **Centered symmetric-matrix Hoeffding MGF bound**: on a probability space, if `X` is a.e.
strongly measurable, a.e. symmetric, centered (`∫ ω, X ω ∂μ = 0`), and bounded (`‖X ω‖ ≤ b` a.e.
with `0 ≤ b`), then for every `θ : ℝ`,
`∫ ω, exp (θ • X ω) ∂μ ≤ exp (θ ^ 2 * b ^ 2 / 2) • 1`. -/
theorem integral_exp_smul_le_exp_sq_div_two_smul_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Matrix d d ℝ}
    (hXm : AEStronglyMeasurable X μ) (hXs : ∀ᵐ ω ∂μ, (X ω).IsSymm) {b : ℝ} (hb : 0 ≤ b)
    (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) (hX0 : ∫ ω, X ω ∂μ = 0) (θ : ℝ) :
    ∫ ω, exp (θ • X ω) ∂μ ≤ Real.exp (θ ^ 2 * b ^ 2 / 2) • (1 : Matrix d d ℝ) := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · have hX_ae0 : ∀ᵐ ω ∂μ, exp (θ • X ω) = (1 : Matrix d d ℝ) := by
      filter_upwards [hXb] with ω hω; rw [norm_le_zero_iff.mp hω, smul_zero, exp_zero]
    rw [integral_congr_ae hX_ae0, integral_const, probReal_univ, one_smul]; simp
  · set c₀ : ℝ := Real.cosh (θ * b)
    set c₁ : ℝ := Real.sinh (θ * b) / b
    have h1_int : Integrable (fun _ : Ω ↦ c₀ • (1 : Matrix d d ℝ)) μ := integrable_const _
    have hcX_int : Integrable (fun ω ↦ c₁ • X ω) μ := (Integrable.of_bound hXm b hXb).smul c₁
    have hrhs_int : Integrable (fun ω ↦ c₀ • (1 : Matrix d d ℝ) + c₁ • X ω) μ :=
      h1_int.add hcX_int
    have hint_le : ∫ ω, exp (θ • X ω) ∂μ ≤ c₀ • (1 : Matrix d d ℝ) := by
      refine (integral_mono_loewner_ae_mh (integrable_exp_smul hXm hXs hXb θ) hrhs_int
        ?_).trans_eq ?_
      · filter_upwards [hXs, hXb] with ω hs hbd
        exact exp_smul_le_cosh_smul_one_add_sinh_div hs hb_pos hbd θ
      · rw [integral_add h1_int hcX_int, integral_const, probReal_univ, one_smul, integral_smul,
          hX0, smul_zero, add_zero]
    have hcosh : c₀ ≤ Real.exp (θ ^ 2 * b ^ 2 / 2) := by
      simpa only [c₀, mul_pow] using Real.cosh_le_exp_half_sq (θ * b)
    exact hint_le.trans (Matrix.le_iff.mpr (by
      rw [← sub_smul]; exact PosDef.one.posSemidef.smul (sub_nonneg.mpr hcosh)))

/-- **Logarithmic expectation MGF bound for a centered bounded symmetric random matrix**: under the
hypotheses of `integral_exp_smul_le_exp_sq_div_two_smul_one`,
`cfc Real.log (∫ ω, exp (θ • X ω) ∂μ) ≤ (θ ^ 2 * b ^ 2 / 2) • 1`. -/
theorem cfc_log_integral_exp_smul_le_sq_div_two_smul_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Matrix d d ℝ}
    (hXm : AEStronglyMeasurable X μ) (hXs : ∀ᵐ ω ∂μ, (X ω).IsSymm) {b : ℝ} (hb : 0 ≤ b)
    (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) (hX0 : ∫ ω, X ω ∂μ = 0) (θ : ℝ) :
    cfc Real.log (∫ ω, exp (θ • X ω) ∂μ) ≤ (θ ^ 2 * b ^ 2 / 2) • (1 : Matrix d d ℝ) := by
  set r : ℝ := θ ^ 2 * b ^ 2 / 2
  have hθm : AEMeasurable (fun ω ↦ θ • X ω) μ :=
    (measurable_const_smul θ).comp_aemeasurable (aemeasurable_of_aestronglyMeasurable_mh hXm)
  have hθs : ∀ᵐ ω ∂μ, (θ • X ω).IsSymm := by filter_upwards [hXs] with ω hs; exact hs.smul θ
  have hθb : ∀ᵐ ω ∂μ, ‖θ • X ω‖ ≤ |θ| * b := by
    filter_upwards [hXb] with ω hbω
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hbω (abs_nonneg θ)
  have hrH : (r • (1 : Matrix d d ℝ)).IsHermitian :=
    isHermitian_iff_isSymm.mpr (isSymm_one.smul r)
  have hexp_r : Real.exp r • (1 : Matrix d d ℝ) = exp (r • (1 : Matrix d d ℝ)) := by
    rw [← cfc_real_exp_eq_exp_mh hrH,
      show r • (1 : Matrix d d ℝ) = algebraMap ℝ (Matrix d d ℝ) r from
        (Algebra.algebraMap_eq_smul_one r).symm,
      cfc_algebraMap, Algebra.algebraMap_eq_smul_one]
  have hle := integral_exp_smul_le_exp_sq_div_two_smul_one hXm hXs hb hXb hX0 θ
  rw [hexp_r] at hle
  exact (cfc_log_le_cfc_log_of_le (posDef_integral_exp_real hθm hθs hθb) hle).trans_eq
    hrH.cfc_log_exp

/-- **PSD-interval operator-norm difference bound**: if `0 ≤ B` and two matrices
`A, C : Matrix d d ℝ` lie in `[0, B • 1]`, then `‖A - C‖ ≤ B`. -/
theorem norm_sub_le_of_posSemidef_of_le_smul_one {A C : Matrix d d ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hA0 : 0 ≤ A) (hAB : A ≤ B • 1) (hC0 : 0 ≤ C) (hCB : C ≤ B • 1) :
    ‖A - C‖ ≤ B := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    have hAs : A.IsSymm := isHermitian_iff_isSymm.mp
      (by simpa only [sub_zero] using (Matrix.le_iff.mp hA0).isHermitian)
    have hCs : C.IsSymm := isHermitian_iff_isSymm.mp
      (by simpa only [sub_zero] using (Matrix.le_iff.mp hC0).isHermitian)
    rw [(hAs.sub hCs).norm_le_iff_lambdaMax_le, (hAs.sub hCs).lambdaMax_le_iff_le_smul_one,
      (hAs.sub hCs).neg.lambdaMax_le_iff_le_smul_one]
    exact ⟨(sub_le_sub_left hC0 A).trans ((sub_zero A).le.trans hAB),
      (neg_sub A C).le.trans ((sub_le_sub_left hA0 C).trans ((sub_zero C).le.trans hCB))⟩
  · have : IsEmpty d := not_nonempty_iff.mp hd
    rw [Subsingleton.elim (A - C) 0, norm_zero]; exact hB

end Majorant

/-! ### 2. Independent Matrix Hoeffding Inequalities -/

section IndependentHoeffding

private lemma aestronglyMeasurable_finsetSum_mh {d ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {s : Finset ι} {X : ι → Ω → Matrix d d ℝ}
    (hX_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) μ) :
    AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty => exact aestronglyMeasurable_const
  | @insert a s' ha ih =>
    simp_rw [sum_insert ha]
    exact (hX_meas a (mem_insert_self a s')).add (ih fun i hi ↦ hX_meas i (mem_insert_of_mem hi))

variable {d ι Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

private lemma trace_exp_smul_eq_sum_mh {A : Matrix d d ℝ} (hA : A.IsHermitian) (θ : ℝ) :
    (exp (θ • A)).trace = ∑ i : d, Real.exp (θ * hA.eigenvalues i) := by
  have hθA : (θ • A).IsHermitian := by rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]
  rw [← cfc_real_exp_eq_exp_mh hθA,
    ← cfc_comp_smul θ Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint, hA.trace_cfc]
  rfl

private lemma trace_exp_smul_one_eq_mh (c : ℝ) :
    (exp (c • (1 : Matrix d d ℝ))).trace = (Fintype.card d : ℝ) * Real.exp c := by
  have h1 : (1 : Matrix d d ℝ).IsHermitian := isHermitian_one
  rw [trace_exp_smul_eq_sum_mh h1 c]
  have heig (i : d) : h1.eigenvalues i = 1 := by
    have hmem : h1.eigenvalues i ∈ spectrum ℝ (1 : Matrix d d ℝ) := by
      rw [h1.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩
    have : Nonempty d := ⟨i⟩
    have : Nontrivial (Matrix d d ℝ) := inferInstance
    simpa [spectrum.one_eq] using hmem
  simp [heig]

private lemma exp_mul_le_trace_exp_of_lambdaMax_ge_mh [Nonempty d] {A : Matrix d d ℝ}
    (hA : A.IsHermitian) {θ t : ℝ} (hθ : 0 ≤ θ) (ht : t ≤ A.lambdaMax) :
    Real.exp (θ * t) ≤ (exp (θ • A)).trace := by
  obtain ⟨i₀, hi₀⟩ := hA.exists_eigenvalues_eq_lambdaMax
  rw [trace_exp_smul_eq_sum_mh hA θ]
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hi₀ ▸ ht) hθ)).trans
    (single_le_sum (f := fun i : d ↦ Real.exp (θ * hA.eigenvalues i))
      (fun i _ ↦ (Real.exp_pos _).le) (mem_univ i₀))

private lemma probReal_lambdaMax_ge_of_mgf [Nonempty d] {S : Ω → Matrix d d ℝ}
    (hSm : AEStronglyMeasurable S μ) (hSs : ∀ᵐ ω ∂μ, (S ω).IsSymm)
    {B : ℝ} (hSb : ∀ᵐ ω ∂μ, ‖S ω‖ ≤ B) {v : ℝ} (hv : 0 ≤ v)
    (hmgf : ∀ θ : ℝ, 0 ≤ θ →
      ∫ ω, (exp (θ • S ω)).trace ∂μ ≤ (Fintype.card d : ℝ) * Real.exp (θ ^ 2 * v / 2))
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ (S ω).lambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-t ^ 2 / (2 * v)) := by
  rcases hv.eq_or_lt with rfl | hv_pos
  · simp only [mul_zero, div_zero, Real.exp_zero, mul_one]
    exact (measureReal_le_one (μ := μ) (s := {ω | t ≤ (S ω).lambdaMax})).trans
      (by exact_mod_cast Fintype.card_pos (α := d))
  · set θ : ℝ := t / v
    have hθ : 0 ≤ θ := div_nonneg ht hv_pos.le
    set f : Ω → ℝ := fun ω ↦ (exp (θ • S ω)).trace
    have hf_int : Integrable f μ := by
      let trCLM : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
        { toFun := Matrix.trace, map_add' := trace_add, map_smul' := fun _ _ ↦ by simp }
      exact trCLM.integrable_comp (integrable_exp_smul hSm hSs hSb θ)
    have hsub : {ω | t ≤ (S ω).lambdaMax} ⊆
        {ω | Real.exp (θ * t) ≤ f ω} ∪ {ω | ¬ (S ω).IsSymm} := fun ω hω ↦
      if hsy : (S ω).IsSymm then
        Or.inl (exp_mul_le_trace_exp_of_lambdaMax_ge_mh (isHermitian_iff_isSymm.mpr hsy) hθ hω)
      else Or.inr hsy
    have hmeas_le :
        μ.real {ω | t ≤ (S ω).lambdaMax} ≤ μ.real {ω | Real.exp (θ * t) ≤ f ω} := by
      have hnull : μ.real {ω | ¬ (S ω).IsSymm} = 0 := by simp [Measure.real, ae_iff.mp hSs]
      exact (measureReal_mono hsub).trans
        ((measureReal_union_le _ _).trans_eq (by rw [hnull, add_zero]))
    have hmarkov : Real.exp (θ * t) * μ.real {ω | t ≤ (S ω).lambdaMax} ≤
        (Fintype.card d : ℝ) * Real.exp (θ ^ 2 * v / 2) :=
      ((mul_le_mul_of_nonneg_left hmeas_le (Real.exp_pos _).le).trans
        (mul_meas_ge_le_integral_of_nonneg (by
          filter_upwards [hSs] with ω hω
          change 0 ≤ (exp (θ • S ω)).trace
          rw [trace_exp_smul_eq_sum_mh (isHermitian_iff_isSymm.mpr hω) θ]
          exact sum_nonneg fun i _ ↦ (Real.exp_pos _).le) hf_int (Real.exp (θ * t)))).trans
        (hmgf θ hθ)
    refine ((le_div_iff₀' (Real.exp_pos (θ * t))).mpr hmarkov).trans_eq ?_
    rw [mul_div_assoc, ← Real.exp_sub]; congr 2; simp only [θ]; field_simp [hv_pos.ne']; ring

private lemma measureReal_norm_ge_le_add_tails_mh {Y : Ω → Matrix d d ℝ}
    (hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm) (t : ℝ) :
    μ.real {ω | t ≤ ‖Y ω‖} ≤
      μ.real {ω | t ≤ (Y ω).lambdaMax} + μ.real {ω | (Y ω).lambdaMin ≤ -t} := by
  have hsub : {ω | t ≤ ‖Y ω‖} ⊆
      ({ω | t ≤ (Y ω).lambdaMax} ∪ {ω | (Y ω).lambdaMin ≤ -t}) ∪ {ω | ¬ (Y ω).IsSymm} :=
    fun ω hω ↦ if hsy : (Y ω).IsSymm then Or.inl (by
      dsimp only [mem_ofPred_eq] at hω ⊢
      rw [hsy.l2_opNorm_eq_max_lambdaMax, le_max_iff, lambdaMax_neg_eq_neg_lambdaMin] at hω
      exact hω.imp id fun h ↦ by change (Y ω).lambdaMin ≤ -t; linarith) else Or.inr hsy
  have hnull : μ.real {ω | ¬ (Y ω).IsSymm} = 0 := by simp [Measure.real, ae_iff.mp hYs]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (by rw [hnull, add_zero]; exact measureReal_union_le _ _))

/-- **Master independent Matrix Hoeffding trace-exponential MGF bound**: for mutually independent
centered symmetric random matrices `X i` (`i ∈ s`) with heterogeneous operator-norm bounds
`‖X i ω‖ ≤ b i` a.e. (`0 ≤ b i`) and every `θ : ℝ`,
`∫ ω, (exp (θ • ∑ i ∈ s, X i ω)).trace ∂μ ≤ card d * exp (θ ^ 2 * (∑ i ∈ s, b i ^ 2) / 2)`. -/
theorem integral_trace_exp_smul_sum_le {s : Finset ι} {X : ι → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) μ)
    (hX_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsSymm) {b : ι → ℝ} (hb : ∀ i ∈ s, 0 ≤ b i)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b i)
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) (θ : ℝ) :
    ∫ ω, (exp (θ • ∑ i ∈ s, X i ω)).trace ∂μ ≤
      (Fintype.card d : ℝ) * Real.exp (θ ^ 2 * (∑ i ∈ s, b i ^ 2) / 2) := by
  classical
  let g : ι → Matrix d d ℝ → Matrix d d ℝ := fun i M ↦ if i ∈ s then θ • M else 0
  let Z : ι → Ω → Matrix d d ℝ := fun i ω ↦ g i (X i ω)
  have hg_meas (i : ι) : Measurable (g i) := by
    by_cases hi : i ∈ s
    · simpa only [g, hi, ↓reduceIte] using measurable_const_smul θ
    · simpa only [g, hi, ↓reduceIte] using measurable_const
  have hZ_meas (i : ι) : AEMeasurable (Z i) μ := by
    by_cases hi : i ∈ s
    · have hci : Z i = fun ω ↦ θ • X i ω := funext fun ω ↦ by simp [Z, g, hi]
      rw [hci]
      exact (aemeasurable_of_aestronglyMeasurable_mh (hX_meas i hi)).const_smul θ
    · simpa only [Z, g, hi, ↓reduceIte] using aemeasurable_const
  have hZ_symm (i : ι) (hi : i ∈ s) : ∀ᵐ ω ∂μ, (Z i ω).IsSymm := by
    filter_upwards [hX_symm i hi] with ω hω; simpa only [Z, g, hi, ↓reduceIte] using hω.smul θ
  have hZ_bdd (i : ι) (hi : i ∈ s) : ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ |θ| * ∑ j ∈ s, b j := by
    filter_upwards [hX_bdd i hi] with ω hω
    simp only [Z, g, hi, ↓reduceIte, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hω.trans (single_le_sum hb hi)) (abs_nonneg θ)
  have hmaster : ∫ ω, (exp (∑ i ∈ s, Z i ω)).trace ∂μ ≤
      (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp (Z i ω) ∂μ))).trace := by
    simpa only [zero_add, Function.comp_def] using
      integral_trace_exp_add_sum_le (hX_ind.comp g hg_meas) hZ_meas hZ_symm hZ_bdd isSymm_zero
  have hZ_eq_sum (ω : Ω) : ∑ i ∈ s, Z i ω = θ • ∑ i ∈ s, X i ω := by
    rw [smul_sum]; exact sum_congr rfl fun i hi ↦ by simp [Z, g, hi]
  simp_rw [hZ_eq_sum] at hmaster
  have hsum_log : ∑ i ∈ s, cfc Real.log (∫ ω, exp (Z i ω) ∂μ) ≤
      (θ ^ 2 * (∑ i ∈ s, b i ^ 2) / 2) • (1 : Matrix d d ℝ) := by
    rw [show (θ ^ 2 * (∑ i ∈ s, b i ^ 2) / 2) • (1 : Matrix d d ℝ) =
      ∑ i ∈ s, (θ ^ 2 * b i ^ 2 / 2) • (1 : Matrix d d ℝ) by rw [← sum_smul, mul_sum, sum_div]]
    refine sum_le_sum fun i hi ↦ ?_
    have hZi : (fun ω ↦ exp (Z i ω)) = fun ω ↦ exp (θ • X i ω) := by ext ω; simp [Z, g, hi]
    rw [hZi]
    exact cfc_log_integral_exp_smul_le_sq_div_two_smul_one (hX_meas i hi) (hX_symm i hi)
      (hb i hi) (hX_bdd i hi) (hX_mean i hi) θ
  have hsum_symm : (∑ i ∈ s, cfc Real.log (∫ ω, exp (Z i ω) ∂μ)).IsSymm :=
    isSymm_finsetSum_mh fun _ _ ↦
      isHermitian_iff_isSymm.mp (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))
  exact (hmaster.trans (trace_exp_le_of_le_real hsum_symm hsum_log)).trans_eq
    (trace_exp_smul_one_eq_mh _)

/-- `Fintype` `univ` specialization of `Matrix.integral_trace_exp_smul_sum_le`. -/
theorem integral_trace_exp_smul_univ_sum_le [Fintype ι] {X : ι → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEStronglyMeasurable (X i) μ)
    (hX_symm : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsSymm) {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b i) (hX_mean : ∀ i, ∫ ω, X i ω ∂μ = 0) (θ : ℝ) :
    ∫ ω, (exp (θ • ∑ i : ι, X i ω)).trace ∂μ ≤
      (Fintype.card d : ℝ) * Real.exp (θ ^ 2 * (∑ i : ι, b i ^ 2) / 2) :=
  integral_trace_exp_smul_sum_le hX_ind (fun i _ ↦ hX_meas i) (fun i _ ↦ hX_symm i)
    (fun i _ ↦ hb i) (fun i _ ↦ hX_bdd i) (fun i _ ↦ hX_mean i) θ

/-- **Matrix Hoeffding upper-tail inequality**: on nonempty `d`, for mutually independent centered
symmetric random matrices `X i` (`i ∈ s`) with `‖X i ω‖ ≤ b i` a.e. (`0 ≤ b i`) and every `t ≥ 0`,
`μ.real {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} ≤ card d * exp (-t ^ 2 / (2 * ∑ i ∈ s, b i ^ 2))`. -/
private theorem matrix_hoeffding_lambdaMax_ge [Nonempty d] {s : Finset ι} {X : ι → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) μ)
    (hX_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsSymm) {b : ι → ℝ} (hb : ∀ i ∈ s, 0 ≤ b i)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b i)
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-t ^ 2 / (2 * ∑ i ∈ s, b i ^ 2)) :=
  probReal_lambdaMax_ge_of_mgf (aestronglyMeasurable_finsetSum_mh hX_meas)
    (by filter_upwards [(ae_ball_iff s.countable_toSet).mpr hX_symm] with ω hω
        exact isSymm_finsetSum_mh hω)
    (B := ∑ i ∈ s, b i)
    (by filter_upwards [(ae_ball_iff s.countable_toSet).mpr hX_bdd] with ω hω
        exact (norm_sum_le s fun i ↦ X i ω).trans (sum_le_sum hω))
    (sum_nonneg fun i _ ↦ sq_nonneg (b i))
    (fun θ _ ↦ integral_trace_exp_smul_sum_le hX_ind hX_meas hX_symm hb hX_bdd hX_mean θ) ht

/-- `Fintype` `univ` specialization of `Matrix.matrix_hoeffding_lambdaMax_ge`. -/
theorem matrix_hoeffding_univ_lambdaMax_ge [Nonempty d] [Fintype ι] {X : ι → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEStronglyMeasurable (X i) μ)
    (hX_symm : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsSymm) {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b i) (hX_mean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ (∑ i : ι, X i ω).lambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-t ^ 2 / (2 * ∑ i : ι, b i ^ 2)) :=
  matrix_hoeffding_lambdaMax_ge hX_ind (fun i _ ↦ hX_meas i) (fun i _ ↦ hX_symm i)
    (fun i _ ↦ hb i) (fun i _ ↦ hX_bdd i) (fun i _ ↦ hX_mean i) ht

/-- **Matrix Hoeffding lower-tail inequality**: on nonempty `d`, for mutually independent centered
symmetric random matrices `X i` (`i ∈ s`) with `‖X i ω‖ ≤ b i` a.e. (`0 ≤ b i`) and every `t ≥ 0`,
`μ.real {ω | (∑ i ∈ s, X i ω).lambdaMin ≤ -t} ≤ card d * exp (-t ^ 2 / (2 * ∑ i ∈ s, b i ^ 2))`. -/
theorem matrix_hoeffding_lambdaMin_le [Nonempty d] {s : Finset ι} {X : ι → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) μ)
    (hX_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsSymm) {b : ι → ℝ} (hb : ∀ i ∈ s, 0 ≤ b i)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b i)
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | (∑ i ∈ s, X i ω).lambdaMin ≤ -t} ≤
      (Fintype.card d : ℝ) * Real.exp (-t ^ 2 / (2 * ∑ i ∈ s, b i ^ 2)) := by
  have hneg := matrix_hoeffding_lambdaMax_ge (X := fun i ω ↦ -X i ω)
    (hX_ind.comp (fun _ M ↦ -M) (fun _ ↦ measurable_neg)) (fun i hi ↦ (hX_meas i hi).neg)
    (fun i hi ↦ by filter_upwards [hX_symm i hi] with ω hω; exact hω.neg) hb
    (fun i hi ↦ by filter_upwards [hX_bdd i hi] with ω hω; simpa only [norm_neg] using hω)
    (fun i hi ↦ by rw [integral_neg, hX_mean i hi, neg_zero]) ht
  rwa [show {ω | (∑ i ∈ s, X i ω).lambdaMin ≤ -t} = {ω | t ≤ (∑ i ∈ s, -X i ω).lambdaMax} by
    ext ω; simp only [mem_ofPred_eq, sum_neg_distrib, lambdaMax_neg_eq_neg_lambdaMin]
    constructor <;> intro h <;> linarith]

/-- `Fintype` `univ` specialization of `Matrix.matrix_hoeffding_lambdaMin_le`. -/
theorem matrix_hoeffding_univ_lambdaMin_le [Nonempty d] [Fintype ι] {X : ι → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEStronglyMeasurable (X i) μ)
    (hX_symm : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsSymm) {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b i) (hX_mean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | (∑ i : ι, X i ω).lambdaMin ≤ -t} ≤
      (Fintype.card d : ℝ) * Real.exp (-t ^ 2 / (2 * ∑ i : ι, b i ^ 2)) :=
  matrix_hoeffding_lambdaMin_le hX_ind (fun i _ ↦ hX_meas i) (fun i _ ↦ hX_symm i)
    (fun i _ ↦ hb i) (fun i _ ↦ hX_bdd i) (fun i _ ↦ hX_mean i) ht

/-- **Two-sided operator-norm Matrix Hoeffding inequality**: on nonempty `d`, for mutually
independent centered symmetric random matrices `X i` (`i ∈ s`) with `‖X i ω‖ ≤ b i` a.e.
(`0 ≤ b i`) and every `t ≥ 0`,
`μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤ 2 * card d * exp (-t ^ 2 / (2 * ∑ i ∈ s, b i ^ 2))`. -/
private theorem matrix_hoeffding_norm_ge [Nonempty d] {s : Finset ι} {X : ι → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) μ)
    (hX_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsSymm) {b : ι → ℝ} (hb : ∀ i ∈ s, 0 ≤ b i)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b i)
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-t ^ 2 / (2 * ∑ i ∈ s, b i ^ 2)) := by
  have hSs : ∀ᵐ ω ∂μ, (∑ i ∈ s, X i ω).IsSymm := by
    filter_upwards [(ae_ball_iff s.countable_toSet).mpr hX_symm] with ω hω
    exact isSymm_finsetSum_mh hω
  linarith [measureReal_norm_ge_le_add_tails_mh hSs t,
    matrix_hoeffding_lambdaMax_ge hX_ind hX_meas hX_symm hb hX_bdd hX_mean ht,
    matrix_hoeffding_lambdaMin_le hX_ind hX_meas hX_symm hb hX_bdd hX_mean ht]

/-- `Fintype` `univ` specialization of `Matrix.matrix_hoeffding_norm_ge`. -/
theorem matrix_hoeffding_univ_norm_ge [Nonempty d] [Fintype ι] {X : ι → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEStronglyMeasurable (X i) μ)
    (hX_symm : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsSymm) {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b i) (hX_mean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i : ι, X i ω‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-t ^ 2 / (2 * ∑ i : ι, b i ^ 2)) :=
  matrix_hoeffding_norm_ge hX_ind (fun i _ ↦ hX_meas i) (fun i _ ↦ hX_symm i)
    (fun i _ ↦ hb i) (fun i _ ↦ hX_bdd i) (fun i _ ↦ hX_mean i) ht

/-- **Zero-variance exact vanishing for Matrix Hoeffding**: if `∑ i ∈ s, b i ^ 2 = 0` and
`∀ i ∈ s, ‖X i ω‖ ≤ b i` a.e., then for every `t > 0`, `μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} = 0`. -/
theorem matrix_hoeffding_norm_ge_eq_zero {s : Finset ι} {X : ι → Ω → Matrix d d ℝ}
    {b : ι → ℝ} (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b i)
    (hsum : ∑ i ∈ s, b i ^ 2 = 0) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} = 0 := by
  have hb0 (i : ι) (hi : i ∈ s) : b i = 0 :=
    sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (b j)).mp hsum i hi)
  have hS0 : ∀ᵐ ω ∂μ, ∑ i ∈ s, X i ω = 0 := by
    filter_upwards [(ae_ball_iff s.countable_toSet).mpr hX_bdd] with ω hω
    exact sum_eq_zero fun i hi ↦ norm_le_zero_iff.mp (hb0 i hi ▸ hω i hi)
  have hsub : {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ⊆ {ω | ∑ i ∈ s, X i ω ≠ 0} := fun ω hω h0 ↦ by
    dsimp only [mem_ofPred_eq] at hω; rw [h0, norm_zero] at hω; linarith
  exact le_antisymm ((measureReal_mono hsub).trans_eq (by simp [Measure.real, ae_iff.mp hS0]))
    measureReal_nonneg

end IndependentHoeffding

/-! ### 3. Without-Replacement Matrix Hoeffding Inequalities -/

section WithoutReplacementHoeffding

variable {d Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω] {μ : Measure Ω} {n m : ℕ}

/-- **Without-replacement Matrix Hoeffding trace-exponential MGF bound**: for `e : Fin m ↪ Fin n`,
uniform random permutation `π : Ω → Equiv.Perm (Fin n)`, and centered finite symmetric population
`X : Fin n → Matrix d d ℝ` (`∑ j, X j = 0`, `‖X j‖ ≤ b` with `0 ≤ b`), for every `θ : ℝ`,
`∫ ω, (exp (θ • ∑ i : Fin m, X (π ω (e i)))).trace ∂μ ≤
  card d * exp (θ ^ 2 * (m * b ^ 2) / 2)`. -/
theorem integral_trace_exp_smul_sum_withoutReplacement_le (e : Fin m ↪ Fin n)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ) (X : Fin n → Matrix d d ℝ)
    (hX_symm : ∀ j : Fin n, (X j).IsSymm) (hX_sum : ∑ j : Fin n, X j = 0)
    {b : ℝ} (hb : 0 ≤ b) (hX_bdd : ∀ j : Fin n, ‖X j‖ ≤ b) (θ : ℝ) :
    ∫ ω, (exp (θ • ∑ i : Fin m, X (π ω (e i)))).trace ∂μ ≤
      (Fintype.card d : ℝ) * Real.exp (θ ^ 2 * ((m : ℝ) * b ^ 2) / 2) := by
  have _ : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [exp_zero, probReal_univ]
  · have hn : 0 < n := lt_of_lt_of_le hm (by simpa using Fintype.card_le_of_injective e e.injective)
    have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    let ν : Measure (Fin n) := (n : ℝ≥0∞)⁻¹ • Measure.count
    have hν : IsUniformFintype (id : Fin n → Fin n) ν :=
      isUniformFintype_iff.mpr ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [ν]⟩
    have _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
    let μ' : Measure (Fin m → Fin n) := Measure.pi fun _ : Fin m ↦ ν
    have _ : IsProbabilityMeasure μ' := inferInstance
    let σ : Fin m → (Fin m → Fin n) → Fin n := fun i f ↦ f i
    have hσ_ind : iIndepFun σ μ' :=
      iIndepFun_pi (X := fun (_ : Fin m) ↦ (id : Fin n → Fin n)) (fun _ ↦ aemeasurable_id)
    have hσ_unif (i : Fin m) : IsUniformFintype (σ i) μ' := isUniformFintype_iff.mpr
      ⟨fun a ↦ (measurable_pi_apply i) (measurableSet_singleton a), fun a ↦ by
        rw [(measurePreserving_eval (fun _ ↦ ν) i).measure_preimage
          (measurableSet_singleton a).nullMeasurableSet]
        simpa [Fintype.card_fin] using hν.measure_preimage_singleton a⟩
    let Z : Fin m → (Fin m → Fin n) → Matrix d d ℝ := fun i f ↦ X (f i)
    have hcomp : ∫ ω, (exp (θ • ∑ i : Fin m, X (π ω (e i)))).trace ∂μ ≤
        ∫ f, (exp (θ • ∑ i : Fin m, Z i f)).trace ∂μ' := by
      simpa only [← smul_sum] using hoeffding_withoutReplacement_le_withReplacement_integral e
        (convexOn_trace_exp_isSymm_real (n := d)) (fun j ↦ θ • X j)
        (fun w _ ↦ isSymm_finsetSum_mh fun j _ ↦ ((hX_symm j).smul θ).smul (w j : ℝ))
        hπ hσ_ind hσ_unif
    have hind_mgf := integral_trace_exp_smul_univ_sum_le
      (hσ_ind.comp (fun _ ↦ X) (fun _ ↦ measurable_of_finite X))
      (fun i ↦ (measurable_of_finite (Z i)).aestronglyMeasurable)
      (fun i ↦ Filter.Eventually.of_forall fun f ↦ hX_symm (f i))
      (b := fun _ : Fin m ↦ b) (fun _ ↦ hb)
      (fun i ↦ Filter.Eventually.of_forall fun f ↦ hX_bdd (f i))
      (fun i ↦ by
        change ∫ f, X (σ i f) ∂μ' = 0
        rw [(hσ_unif i).integral_comp X, hX_sum, smul_zero]) θ
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using hcomp.trans hind_mgf

/-- **Without-replacement Matrix Hoeffding upper-tail inequality (`lambdaMax`)**: on nonempty `d`,
for `e : Fin m ↪ Fin n`, uniform random permutation `π : Ω → Equiv.Perm (Fin n)`, centered symmetric
population `X : Fin n → Matrix d d ℝ` (`∑ j, X j = 0`, `‖X j‖ ≤ b` with `0 ≤ b`), and `t ≥ 0`,
`μ.real {ω | t ≤ (∑ i : Fin m, X (π ω (e i))).lambdaMax} ≤
  card d * exp (-t ^ 2 / (2 * m * b ^ 2))`. -/
theorem matrix_hoeffding_withoutReplacement_lambdaMax_ge [Nonempty d] (e : Fin m ↪ Fin n)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ) (X : Fin n → Matrix d d ℝ)
    (hX_symm : ∀ j : Fin n, (X j).IsSymm) (hX_sum : ∑ j : Fin n, X j = 0)
    {b : ℝ} (hb : 0 ≤ b) (hX_bdd : ∀ j : Fin n, ‖X j‖ ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ (∑ i : Fin m, X (π ω (e i))).lambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-t ^ 2 / (2 * (m : ℝ) * b ^ 2)) := by
  have _ : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  have hSm : Measurable (fun ω ↦ ∑ i : Fin m, X (π ω (e i))) :=
    fun s _ ↦ hπ.measurable_preimage ((fun p ↦ ∑ i : Fin m, X (p (e i))) ⁻¹' s)
  simpa only [mul_assoc] using probReal_lambdaMax_ge_of_mgf hSm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ isSymm_finsetSum_mh fun i _ ↦ hX_symm (π ω (e i)))
    (B := (m : ℝ) * b)
    (Filter.Eventually.of_forall fun ω ↦
      (norm_sum_le _ _).trans ((sum_le_sum fun i _ ↦ hX_bdd _).trans_eq (by simp)))
    (v := (m : ℝ) * b ^ 2) (by positivity)
    (fun θ _ ↦ integral_trace_exp_smul_sum_withoutReplacement_le e hπ X hX_symm hX_sum hb hX_bdd θ)
    ht

/-- **Without-replacement Matrix Hoeffding lower-tail inequality (`lambdaMin`)**: on nonempty `d`,
for `e : Fin m ↪ Fin n`, uniform random permutation `π : Ω → Equiv.Perm (Fin n)`, centered symmetric
population `X : Fin n → Matrix d d ℝ` (`∑ j, X j = 0`, `‖X j‖ ≤ b` with `0 ≤ b`), and `t ≥ 0`,
`μ.real {ω | (∑ i : Fin m, X (π ω (e i))).lambdaMin ≤ -t} ≤
  card d * exp (-t ^ 2 / (2 * m * b ^ 2))`. -/
theorem matrix_hoeffding_withoutReplacement_lambdaMin_le [Nonempty d] (e : Fin m ↪ Fin n)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ) (X : Fin n → Matrix d d ℝ)
    (hX_symm : ∀ j : Fin n, (X j).IsSymm) (hX_sum : ∑ j : Fin n, X j = 0)
    {b : ℝ} (hb : 0 ≤ b) (hX_bdd : ∀ j : Fin n, ‖X j‖ ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | (∑ i : Fin m, X (π ω (e i))).lambdaMin ≤ -t} ≤
      (Fintype.card d : ℝ) * Real.exp (-t ^ 2 / (2 * (m : ℝ) * b ^ 2)) := by
  have hneg := matrix_hoeffding_withoutReplacement_lambdaMax_ge e hπ (fun j ↦ -X j)
    (fun j ↦ (hX_symm j).neg) (by rw [sum_neg_distrib, hX_sum, neg_zero]) hb
    (fun j ↦ by simpa only [norm_neg] using hX_bdd j) ht
  rwa [show {ω | (∑ i : Fin m, X (π ω (e i))).lambdaMin ≤ -t} =
      {ω | t ≤ (∑ i : Fin m, -X (π ω (e i))).lambdaMax} by
    ext ω; simp only [mem_ofPred_eq, sum_neg_distrib, lambdaMax_neg_eq_neg_lambdaMin]
    constructor <;> intro h <;> linarith]

/-- **Two-sided without-replacement operator-norm Matrix Hoeffding inequality**: on nonempty `d`,
for `e : Fin m ↪ Fin n`, uniform random permutation `π : Ω → Equiv.Perm (Fin n)`, centered symmetric
population `X : Fin n → Matrix d d ℝ` (`∑ j, X j = 0`, `‖X j‖ ≤ b` with `0 ≤ b`), and `t ≥ 0`,
`μ.real {ω | t ≤ ‖∑ i : Fin m, X (π ω (e i))‖} ≤
  2 * card d * exp (-t ^ 2 / (2 * m * b ^ 2))`. -/
theorem matrix_hoeffding_withoutReplacement_norm_ge [Nonempty d] (e : Fin m ↪ Fin n)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ) (X : Fin n → Matrix d d ℝ)
    (hX_symm : ∀ j : Fin n, (X j).IsSymm) (hX_sum : ∑ j : Fin n, X j = 0)
    {b : ℝ} (hb : 0 ≤ b) (hX_bdd : ∀ j : Fin n, ‖X j‖ ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i : Fin m, X (π ω (e i))‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-t ^ 2 / (2 * (m : ℝ) * b ^ 2)) := by
  have _ : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  linarith [measureReal_norm_ge_le_add_tails_mh (μ := μ)
      (Y := fun ω ↦ ∑ i : Fin m, X (π ω (e i)))
      (Filter.Eventually.of_forall fun ω ↦ isSymm_finsetSum_mh fun i _ ↦ hX_symm (π ω (e i))) t,
    matrix_hoeffding_withoutReplacement_lambdaMax_ge e hπ X hX_symm hX_sum hb hX_bdd ht,
    matrix_hoeffding_withoutReplacement_lambdaMin_le e hπ X hX_symm hX_sum hb hX_bdd ht]

end WithoutReplacementHoeffding

/-! ### 4. Empirical-Average and PSD-Interval Corollaries -/

section EmpiricalAverage

variable {d Ω : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [MeasurableSpace Ω]
  {μ : Measure Ω}

private lemma avg_exp_arg_eq {m : ℕ} (hm : 0 < m) (ε b : ℝ) :
    -((m : ℝ) * ε) ^ 2 / (2 * ((m : ℝ) * b ^ 2)) = -(m : ℝ) * ε ^ 2 / (2 * b ^ 2) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  by_cases hb0 : b = 0
  · simp [hb0]
  · field_simp [hm0, hb0]

/-- **Uncentered independent Matrix Hoeffding empirical-average inequality**: for `0 < m`, mutually
independent symmetric random matrices `Y : Fin m → Ω → Matrix d d ℝ` with centered deviations
`‖Y i ω - ∫ ω', Y i ω' ∂μ‖ ≤ b` a.e. (`0 ≤ b`), and every `ε ≥ 0`,
`μ.real {ω | ε ≤ ‖(m : ℝ)⁻¹ • ∑ i, Y i ω - (m : ℝ)⁻¹ • ∑ i, ∫ ω', Y i ω' ∂μ‖} ≤
  2 * card d * exp (-m * ε ^ 2 / (2 * b ^ 2))`. -/
theorem matrix_hoeffding_norm_avg_sub_mean_ge [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    {Y : Fin m → Ω → Matrix d d ℝ} (hY_ind : iIndepFun Y μ)
    (hY_meas : ∀ i, AEStronglyMeasurable (Y i) μ)
    (hY_symm : ∀ i, ∀ᵐ ω ∂μ, (Y i ω).IsSymm) {b : ℝ} (hb : 0 ≤ b)
    (hY_dev : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω - ∫ ω', Y i ω' ∂μ‖ ≤ b) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ‖(m : ℝ)⁻¹ • ∑ i : Fin m, Y i ω -
        (m : ℝ)⁻¹ • ∑ i : Fin m, ∫ ω', Y i ω' ∂μ‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / (2 * b ^ 2)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let M : Fin m → Matrix d d ℝ := fun i ↦ ∫ ω', Y i ω' ∂μ
  let X : Fin m → Ω → Matrix d d ℝ := fun i ω ↦ Y i ω - M i
  have hY_int (i : Fin m) : Integrable (Y i) μ := Integrable.of_bound (hY_meas i) (b + ‖M i‖) (by
    filter_upwards [hY_dev i] with ω hω
    exact (sub_add_cancel (Y i ω) (M i) ▸ norm_add_le (Y i ω - M i) (M i)).trans
      (add_le_add_left hω _))
  have hX_symm (i : Fin m) : ∀ᵐ ω ∂μ, (X i ω).IsSymm := by
    have hMs := isSymm_integral_mh (hY_int i) (hY_symm i)
    filter_upwards [hY_symm i] with ω hω; exact hω.sub hMs
  have hX_mean (i : Fin m) : ∫ ω, X i ω ∂μ = 0 := by
    rw [integral_sub (hY_int i) (integrable_const (M i)), integral_const, probReal_univ, one_smul]
    exact sub_self (M i)
  have hsum := matrix_hoeffding_univ_norm_ge
    (hY_ind.comp (fun i A ↦ A - M i) (fun i ↦ measurable_sub_const (M i)))
    (fun i ↦ (hY_meas i).sub aestronglyMeasurable_const) hX_symm (b := fun _ : Fin m ↦ b)
    (fun _ ↦ hb) hY_dev hX_mean (t := (m : ℝ) * ε) (mul_nonneg hm_pos.le hε)
  rw [show {ω | ε ≤ ‖(m : ℝ)⁻¹ • ∑ i : Fin m, Y i ω - (m : ℝ)⁻¹ • ∑ i : Fin m, M i‖} =
      {ω | (m : ℝ) * ε ≤ ‖∑ i : Fin m, X i ω‖} by
    ext ω; simp only [mem_ofPred_eq, X, sum_sub_distrib, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    rw [inv_mul_eq_div, le_div_iff₀ hm_pos, mul_comm]]
  exact hsum.trans_eq (by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, avg_exp_arg_eq hm ε b])

/-- **PSD-interval independent Matrix Hoeffding empirical-average inequality**: if `0 < m`, `0 ≤ B`,
and mutually independent random matrices `Y : Fin m → Ω → Matrix d d ℝ` satisfy
`0 ≤ Y i ω ≤ B • 1` a.e., then `‖Y i ω - ∫ Y i‖ ≤ B` holds automatically without a factor-of-`2`
centering penalty, yielding exponent `-(m : ℝ) * ε ^ 2 / (2 * B ^ 2)`. -/
theorem matrix_hoeffding_norm_avg_sub_mean_ge_of_Icc [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    {Y : Fin m → Ω → Matrix d d ℝ} (hY_ind : iIndepFun Y μ)
    (hY_meas : ∀ i, AEStronglyMeasurable (Y i) μ) {B : ℝ} (hB : 0 ≤ B)
    (hY_Icc : ∀ i, ∀ᵐ ω ∂μ, (0 : Matrix d d ℝ) ≤ Y i ω ∧ Y i ω ≤ B • 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ‖(m : ℝ)⁻¹ • ∑ i : Fin m, Y i ω -
        (m : ℝ)⁻¹ • ∑ i : Fin m, ∫ ω', Y i ω' ∂μ‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / (2 * B ^ 2)) := by
  have hB1 : (0 : Matrix d d ℝ) ≤ B • 1 :=
    Matrix.le_iff.mpr (by simpa only [sub_zero] using PosDef.one.posSemidef.smul hB)
  have hY_symm (i : Fin m) : ∀ᵐ ω ∂μ, (Y i ω).IsSymm := by
    filter_upwards [hY_Icc i] with ω hω
    exact isHermitian_iff_isSymm.mp
      (by simpa only [sub_zero] using (Matrix.le_iff.mp hω.1).isHermitian)
  have hY_int (i : Fin m) : Integrable (Y i) μ := Integrable.of_bound (hY_meas i) B (by
    filter_upwards [hY_Icc i] with ω hω
    simpa only [sub_zero] using norm_sub_le_of_posSemidef_of_le_smul_one hB hω.1 hω.2 le_rfl hB1)
  have hY_dev (i : Fin m) : ∀ᵐ ω ∂μ, ‖Y i ω - ∫ ω', Y i ω' ∂μ‖ ≤ B := by
    have hM0 : (0 : Matrix d d ℝ) ≤ ∫ ω', Y i ω' ∂μ := by
      simpa only [integral_zero] using integral_mono_loewner_ae_mh
        (integrable_const (0 : Matrix d d ℝ)) (hY_int i)
        (by filter_upwards [hY_Icc i] with ω hω; exact hω.1)
    have hMB : ∫ ω', Y i ω' ∂μ ≤ B • 1 := by
      simpa only [integral_const, probReal_univ, one_smul] using integral_mono_loewner_ae_mh
        (hY_int i) (integrable_const (B • (1 : Matrix d d ℝ)))
        (by filter_upwards [hY_Icc i] with ω hω; exact hω.2)
    filter_upwards [hY_Icc i] with ω hω
    exact norm_sub_le_of_posSemidef_of_le_smul_one hB hω.1 hω.2 hM0 hMB
  exact matrix_hoeffding_norm_avg_sub_mean_ge hm hY_ind hY_meas hY_symm hB hY_dev hε

/-- **Without-replacement Matrix Hoeffding empirical-average inequality around the population
mean**: for `0 < m`, `e : Fin m ↪ Fin n`, uniform random permutation `π : Ω → Equiv.Perm (Fin n)`,
and symmetric population `A : Fin n → Matrix d d ℝ` with `‖A j - (n : ℝ)⁻¹ • ∑ k, A k‖ ≤ b`
(`0 ≤ b`), for every `ε ≥ 0`,
`μ.real {ω | ε ≤ ‖(m : ℝ)⁻¹ • ∑ i, A (π ω (e i)) - (n : ℝ)⁻¹ • ∑ j, A j‖} ≤
  2 * card d * exp (-m * ε ^ 2 / (2 * b ^ 2))`. -/
theorem matrix_hoeffding_withoutReplacement_norm_avg_sub_mean_ge {n m : ℕ} (hm : 0 < m)
    (e : Fin m ↪ Fin n) {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ)
    (A : Fin n → Matrix d d ℝ) (hA_symm : ∀ j : Fin n, (A j).IsSymm)
    {b : ℝ} (hb : 0 ≤ b) (hA_dev : ∀ j : Fin n, ‖A j - (n : ℝ)⁻¹ • ∑ k : Fin n, A k‖ ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ‖(m : ℝ)⁻¹ • ∑ i : Fin m, A (π ω (e i)) -
        (n : ℝ)⁻¹ • ∑ j : Fin n, A j‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / (2 * b ^ 2)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr
    (lt_of_lt_of_le hm (by simpa using Fintype.card_le_of_injective e e.injective))
  let M : Matrix d d ℝ := (n : ℝ)⁻¹ • ∑ k : Fin n, A k
  have hMs : M.IsSymm := (isSymm_finsetSum_mh fun k _ ↦ hA_symm k).smul (n : ℝ)⁻¹
  let X : Fin n → Matrix d d ℝ := fun j ↦ A j - M
  have hX_sum : ∑ j : Fin n, X j = 0 := by
    simp only [X, M, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul, sub_self]
  have hwor := matrix_hoeffding_withoutReplacement_norm_ge e hπ X
    (fun j ↦ (hA_symm j).sub hMs) hX_sum hb hA_dev (t := (m : ℝ) * ε) (mul_nonneg hm_pos.le hε)
  rw [show {ω | ε ≤ ‖(m : ℝ)⁻¹ • ∑ i : Fin m, A (π ω (e i)) - M‖} =
      {ω | (m : ℝ) * ε ≤ ‖∑ i : Fin m, X (π ω (e i))‖} by
    ext ω
    have hdiff : (m : ℝ)⁻¹ • ∑ i : Fin m, A (π ω (e i)) - M =
        (m : ℝ)⁻¹ • ∑ i : Fin m, X (π ω (e i)) := by
      simp only [X, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]
    simp only [mem_ofPred_eq, hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    rw [inv_mul_eq_div, le_div_iff₀ hm_pos, mul_comm]]
  exact hwor.trans_eq (by
    rw [show 2 * (m : ℝ) * b ^ 2 = 2 * ((m : ℝ) * b ^ 2) by ring, avg_exp_arg_eq hm ε b])

/-- **PSD-interval without-replacement Matrix Hoeffding empirical-average inequality**: if `0 < m`,
`0 ≤ B`, and every population matrix satisfies `0 ≤ A j ≤ B • 1`, then the empirical average of `m`
draws without replacement concentrates around `(n : ℝ)⁻¹ • ∑ j, A j` with exponent
`-(m : ℝ) * ε ^ 2 / (2 * B ^ 2)`. -/
theorem matrix_hoeffding_withoutReplacement_norm_avg_sub_mean_ge_of_Icc {n m : ℕ} (hm : 0 < m)
    (e : Fin m ↪ Fin n) {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ)
    (A : Fin n → Matrix d d ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hA_Icc : ∀ j : Fin n, (0 : Matrix d d ℝ) ≤ A j ∧ A j ≤ B • 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ‖(m : ℝ)⁻¹ • ∑ i : Fin m, A (π ω (e i)) -
        (n : ℝ)⁻¹ • ∑ j : Fin n, A j‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / (2 * B ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr
    (lt_of_lt_of_le hm (by simpa using Fintype.card_le_of_injective e e.injective))
  have hA_symm (j : Fin n) : (A j).IsSymm := isHermitian_iff_isSymm.mp
    (by simpa only [sub_zero] using (Matrix.le_iff.mp (hA_Icc j).1).isHermitian)
  let M : Matrix d d ℝ := (n : ℝ)⁻¹ • ∑ k : Fin n, A k
  have hM0 : (0 : Matrix d d ℝ) ≤ M := by
    rw [Matrix.le_iff, sub_zero]
    have hsum_psd : (∑ k : Fin n, A k).PosSemidef := by
      rw [← sub_zero (∑ k : Fin n, A k), ← Matrix.le_iff]
      simpa using sum_le_sum (s := (univ : Finset (Fin n))) fun k _ ↦ (hA_Icc k).1
    exact hsum_psd.smul (inv_nonneg.mpr hn_pos.le)
  have hMB : M ≤ B • 1 := by
    have hsum_le : ∑ k : Fin n, A k ≤ (n : ℝ) • (B • 1) := by
      simpa only [sum_const, card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul] using
        sum_le_sum (s := (univ : Finset (Fin n))) fun k _ ↦ (hA_Icc k).2
    have hscaled : (n : ℝ)⁻¹ • ∑ k : Fin n, A k ≤ (n : ℝ)⁻¹ • ((n : ℝ) • (B • 1)) := by
      rw [Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp hsum_le).smul (inv_nonneg.mpr hn_pos.le)
    rwa [smul_smul (n : ℝ)⁻¹ (n : ℝ), inv_mul_cancel₀ hn_pos.ne', one_smul] at hscaled
  exact matrix_hoeffding_withoutReplacement_norm_avg_sub_mean_ge hm e hπ A hA_symm hB
    (fun j ↦ norm_sub_le_of_posSemidef_of_le_smul_one hB (hA_Icc j).1 (hA_Icc j).2 hM0 hMB) hε

end EmpiricalAverage

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def mat2_mh (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

private lemma mat2_isSymm_mh {a b d : ℝ} : (mat2_mh a b b d).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma prob_fin2_uniform_mh :
    IsProbabilityMeasure (((2 : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin 2))) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat, ENat.toENNReal_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma four_mul_exp_neg_two_lt_one : 4 * Real.exp (-2) < 1 := by
  have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 2),
    show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith

private lemma norm_nsmul_one_fin2_mh (k : ℕ) :
    ‖k • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = k := by
  have hpsd : ((k : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    PosDef.one.posSemidef.smul (Nat.cast_nonneg k)
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← hpsd.lambdaMax_eq_norm,
    isSymm_one.lambdaMax_smul (Nat.cast_nonneg k), lambdaMax_one, mul_one]

/-- **Positive non-commuting Matrix Hoeffding witness on `Fin 2`**: on `Fin 8 → Fin 2`,
non-commuting Pauli-type symmetric summands (`σ_z` on `i < 7` and `σ_x` on `i = 7`) satisfy every
hypothesis of `matrix_hoeffding_univ_norm_ge` with `b = 1`, attain strictly positive tail
probability `0 < μ.real {ω | 7 ≤ ‖∑ i, X i ω‖}`, and satisfy a strictly nontrivial bound `< 1`. -/
private theorem matrix_hoeffding_witness_fin_two :
    ∃ (μ : Measure (Fin 8 → Fin 2)) (X : Fin 8 → (Fin 8 → Fin 2) → Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure μ ∧ iIndepFun X μ ∧ (∀ i, AEStronglyMeasurable (X i) μ) ∧
        (∀ i, ∀ᵐ ω ∂μ, (X i ω).IsSymm) ∧ (∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (1 : ℝ)) ∧
        (∀ i, ∫ ω, X i ω ∂μ = 0) ∧
        X 0 (fun _ ↦ 0) * X 7 (fun _ ↦ 0) ≠ X 7 (fun _ ↦ 0) * X 0 (fun _ ↦ 0) ∧
        0 < μ.real {ω | (7 : ℝ) ≤ ‖∑ i : Fin 8, X i ω‖} ∧
        μ.real {ω | (7 : ℝ) ≤ ‖∑ i : Fin 8, X i ω‖} ≤
          2 * (Fintype.card (Fin 2) : ℝ) * Real.exp (-7 ^ 2 / (2 * ∑ _i : Fin 8, (1 : ℝ) ^ 2)) ∧
        2 * (Fintype.card (Fin 2) : ℝ) * Real.exp (-7 ^ 2 / (2 * ∑ _i : Fin 8, (1 : ℝ) ^ 2)) <
          1 := by
  let ν : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have _ : IsProbabilityMeasure ν := prob_fin2_uniform_mh
  have hν : IsUniformFintype (id : Fin 2 → Fin 2) ν :=
    isUniformFintype_iff.mpr ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [ν]⟩
  let μ : Measure (Fin 8 → Fin 2) := Measure.pi fun _ : Fin 8 ↦ ν
  have _ : IsProbabilityMeasure μ := inferInstance
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := mat2_mh 1 0 0 (-1)
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := mat2_mh 0 1 1 0
  let Bmat : Fin 8 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ if i.val < 7 then A₀ else A₁
  let sgn : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else -1
  let X : Fin 8 → (Fin 8 → Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun i ω ↦ sgn (ω i) • Bmat i
  have hA₀_norm : ‖A₀‖ ≤ 1 := by
    have hsq0 : A₀ᴴ * A₀ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A₀, mat2_mh, Matrix.mul_apply, Fin.sum_univ_two]
    have h := Matrix.l2_opNorm_conjTranspose_mul_self A₀; rw [hsq0] at h
    nlinarith [l2_opNorm_one_le (n := Fin 2) (𝕜 := ℝ), norm_nonneg A₀]
  have hA₁_norm : ‖A₁‖ ≤ 1 := by
    have hsq1 : A₁ᴴ * A₁ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A₁, mat2_mh, Matrix.mul_apply, Fin.sum_univ_two]
    have h := Matrix.l2_opNorm_conjTranspose_mul_self A₁; rw [hsq1] at h
    nlinarith [l2_opNorm_one_le (n := Fin 2) (𝕜 := ℝ), norm_nonneg A₁]
  have hB_symm (i : Fin 8) : (Bmat i).IsSymm := by
    dsimp only [Bmat]; split_ifs <;> exact mat2_isSymm_mh
  have hX_ind : iIndepFun X μ :=
    (iIndepFun_pi (X := fun (_ : Fin 8) ↦ (id : Fin 2 → Fin 2)) (fun _ ↦ aemeasurable_id)).comp
      (fun i k ↦ sgn k • Bmat i) (fun _ ↦ measurable_of_finite _)
  have hX_meas (i : Fin 8) : AEStronglyMeasurable (X i) μ :=
    ((measurable_of_finite (fun k : Fin 2 ↦ sgn k • Bmat i)).comp
      (measurable_pi_apply i)).aestronglyMeasurable
  have hX_symm (i : Fin 8) : ∀ᵐ ω ∂μ, (X i ω).IsSymm :=
    Filter.Eventually.of_forall fun ω ↦ (hB_symm i).smul (sgn (ω i))
  have hX_bdd (i : Fin 8) : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ 1 := Filter.Eventually.of_forall fun ω ↦ by
    have hsgn : |sgn (ω i)| = 1 := by
      by_cases h0 : ω i = 0 <;> simp [sgn, h0]
    rw [norm_smul, Real.norm_eq_abs, hsgn, one_mul]
    dsimp only [Bmat]; split_ifs; exacts [hA₀_norm, hA₁_norm]
  have hX_mean (i : Fin 8) : ∫ ω, X i ω ∂μ = 0 := by
    have hunif : IsUniformFintype (fun ω : Fin 8 → Fin 2 ↦ ω i) μ := isUniformFintype_iff.mpr
      ⟨fun a ↦ (measurable_pi_apply i) (measurableSet_singleton a), fun a ↦ by
        rw [(measurePreserving_eval (fun _ : Fin 8 ↦ ν) i).measure_preimage
          (measurableSet_singleton a).nullMeasurableSet]
        exact hν.measure_preimage_singleton a⟩
    change ∫ ω, (fun k : Fin 2 ↦ sgn k • Bmat i) (ω i) ∂μ = 0
    rw [hunif.integral_comp (fun k : Fin 2 ↦ sgn k • Bmat i), Fin.sum_univ_two]; simp [sgn]
  have hnoncomm : X 0 (fun _ ↦ 0) * X 7 (fun _ ↦ 0) ≠ X 7 (fun _ ↦ 0) * X 0 (fun _ ↦ 0) := by
    intro h; have h01 := congr_fun₂ h 0 1
    simp [X, sgn, Bmat, A₀, A₁, mat2_mh, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  let ω₀ : Fin 8 → Fin 2 := fun _ ↦ 0
  have hnorm_ω₀ : (7 : ℝ) ≤ ‖∑ i : Fin 8, X i ω₀‖ := by
    set S₀ : Matrix (Fin 2) (Fin 2) ℝ := ∑ i : Fin 8, X i ω₀
    have hS00 : S₀ 0 0 = 7 := by
      simp [S₀, X, ω₀, sgn, Bmat, A₀, A₁, mat2_mh, Fin.sum_univ_eight]; norm_num
    have hS_symm : S₀.IsSymm := isSymm_finsetSum_mh fun i _ ↦ (hB_symm i).smul (sgn (ω₀ i))
    have hle_lam : (7 : ℝ) ≤ S₀.lambdaMax := by
      by_contra hlt; push Not at hlt
      have hloew := (hS_symm.lambdaMax_le_iff_le_smul_one S₀.lambdaMax).mp le_rfl
      have hq := (Matrix.le_iff.mp hloew).re_dotProduct_nonneg (Pi.single 0 1)
      simp [dotProduct, mulVec, Pi.single_apply, hS00] at hq; linarith
    exact hle_lam.trans hS_symm.lambdaMax_le_norm
  have hpos_prob : 0 < μ.real {ω | (7 : ℝ) ≤ ‖∑ i : Fin 8, X i ω‖} := by
    have hsing : 0 < μ.real {ω₀} := by
      rw [Measure.real, Measure.pi_singleton]
      have hν0 : ν {0} = (2 : ℝ≥0∞)⁻¹ := by simp [ν]
      simp only [ω₀, hν0, prod_const, card_univ, Fintype.card_fin, ENNReal.toReal_pow,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat]; positivity
    exact hsing.trans_le (measureReal_mono fun ω hω ↦ mem_singleton_iff.mp hω ▸ hnorm_ω₀)
  have hlt_one :
      2 * (Fintype.card (Fin 2) : ℝ) * Real.exp (-7 ^ 2 / (2 * ∑ _i : Fin 8, (1 : ℝ) ^ 2)) <
        1 := by
    have hexp_le : Real.exp (-7 ^ 2 / (2 * ∑ _i : Fin 8, (1 : ℝ) ^ 2)) ≤ Real.exp (-2) :=
      Real.exp_le_exp.mpr (by norm_num)
    rw [show 2 * (Fintype.card (Fin 2) : ℝ) = 4 by norm_num]
    linarith [four_mul_exp_neg_two_lt_one]
  exact ⟨μ, X, inferInstance, hX_ind, hX_meas, hX_symm, hX_bdd, hX_mean, hnoncomm, hpos_prob,
    matrix_hoeffding_univ_norm_ge hX_ind hX_meas hX_symm (fun _ ↦ zero_le_one) hX_bdd hX_mean
      (t := 7) (by norm_num), hlt_one⟩

/-- **Sharpness witness for `norm_sub_le_of_posSemidef_of_le_smul_one` on `Fin 2`**: the orthogonal
projections `A = diagonal ![1, 0]` and `C = diagonal ![0, 1]` lie in `[0, 1 • 1]` and attain
`‖A - C‖ = 1` with equality. -/
theorem psd_interval_norm_sub_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    let C : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
    (0 : Matrix (Fin 2) (Fin 2) ℝ) ≤ A ∧ A ≤ (1 : ℝ) • 1 ∧
      (0 : Matrix (Fin 2) (Fin 2) ℝ) ≤ C ∧ C ≤ (1 : ℝ) • 1 ∧ ‖A - C‖ = 1 := by
  intro A C
  have hA0 : (0 : Matrix (Fin 2) (Fin 2) ℝ) ≤ A := by
    dsimp only [A]; rw [Matrix.le_iff, sub_zero, posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hAB : A ≤ (1 : ℝ) • 1 := by
    dsimp only [A]; rw [one_smul, Matrix.le_iff, show (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      diagonal ![1, 0] = diagonal ![0, 1] by ext i j; fin_cases i <;> fin_cases j <;> simp,
      posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hC0 : (0 : Matrix (Fin 2) (Fin 2) ℝ) ≤ C := by
    dsimp only [C]; rw [Matrix.le_iff, sub_zero, posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hCB : C ≤ (1 : ℝ) • 1 := by
    dsimp only [C]; rw [one_smul, Matrix.le_iff, show (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      diagonal ![0, 1] = diagonal ![1, 0] by ext i j; fin_cases i <;> fin_cases j <;> simp,
      posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hdiff : A - C = diagonal ![1, -1] := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, C]
  refine ⟨hA0, hAB, hC0, hCB, le_antisymm (by
    simpa only [one_smul] using
      norm_sub_le_of_posSemidef_of_le_smul_one zero_le_one hA0 hAB hC0 hCB) ?_⟩
  rw [hdiff, l2_opNorm_diagonal]
  simpa using norm_le_pi_norm (![1, -1] : Fin 2 → ℝ) 0

/-- **Negative witness refuting Matrix Hoeffding without zero-mean centering**: on `Fin 2`, four
constant copies `X i ω = 1` on `Matrix (Fin 2) (Fin 2) ℝ` are mutually independent, symmetric, and
bounded by `1`, yet violate the Matrix Hoeffding bound at `t = 4` because `∫ X i = 1 ≠ 0`. -/
theorem not_matrix_hoeffding_without_zero_mean_fin_two :
    ∃ (μ : Measure (Fin 2)) (X : Fin 4 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure μ ∧ iIndepFun X μ ∧ (∀ i, AEStronglyMeasurable (X i) μ) ∧
        (∀ i, ∀ᵐ ω ∂μ, (X i ω).IsSymm) ∧ (∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (1 : ℝ)) ∧
        ¬ (μ.real {ω : Fin 2 | (4 : ℝ) ≤ ‖∑ i : Fin 4, X i ω‖} ≤
          2 * (Fintype.card (Fin 2) : ℝ) *
            Real.exp (-4 ^ 2 / (2 * ∑ _i : Fin 4, (1 : ℝ) ^ 2))) := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hprob : IsProbabilityMeasure μ := prob_fin2_uniform_mh
  let X : Fin 4 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
  have hX_ind : iIndepFun X μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s sets _
    by_cases hall : ∀ i ∈ s, (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ sets i
    · have hinter : (⋂ i ∈ s, X i ⁻¹' sets i) = Set.univ := by
        ext ω; simp only [mem_iInter, Set.mem_preimage, X]
        exact ⟨fun _ ↦ trivial, fun _ i hi ↦ hall i hi⟩
      have hprod : ∏ i ∈ s, μ (X i ⁻¹' sets i) = 1 := prod_eq_one fun i hi ↦ by
        rw [show X i ⁻¹' sets i = Set.univ by ext ω; simp [X, hall i hi], measure_univ]
      rw [hinter, measure_univ, hprod]
    · push Not at hall; obtain ⟨i₀, hi₀, hnot⟩ := hall
      have hinter : (⋂ i ∈ s, X i ⁻¹' sets i) = ∅ := by
        ext ω; simp only [mem_iInter, Set.mem_preimage, mem_empty_iff_false, iff_false, not_forall]
        exact ⟨i₀, hi₀, by simp [X, hnot]⟩
      have h0 : μ (X i₀ ⁻¹' sets i₀) = 0 := by
        rw [show X i₀ ⁻¹' sets i₀ = ∅ by ext ω; simp [X, hnot], measure_empty]
      rw [hinter, measure_empty, prod_eq_zero hi₀ h0]
  have hlhs : μ.real {ω : Fin 2 | (4 : ℝ) ≤ ‖∑ i : Fin 4, X i ω‖} = 1 := by
    have huniv : {ω : Fin 2 | (4 : ℝ) ≤ ‖∑ i : Fin 4, X i ω‖} = Set.univ := by
      ext ω
      have hsum : ∑ i : Fin 4, X i ω = (4 : ℕ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        simp [X]
      rw [mem_ofPred_eq, hsum, norm_nsmul_one_fin2_mh 4]
      norm_num
    rw [huniv, probReal_univ]
  have hrhs : 2 * (Fintype.card (Fin 2) : ℝ) *
      Real.exp (-4 ^ 2 / (2 * ∑ _i : Fin 4, (1 : ℝ) ^ 2)) < 1 := by
    rw [show 2 * (Fintype.card (Fin 2) : ℝ) *
      Real.exp (-4 ^ 2 / (2 * ∑ _i : Fin 4, (1 : ℝ) ^ 2)) = 4 * Real.exp (-2) by norm_num]
    exact four_mul_exp_neg_two_lt_one
  exact ⟨μ, X, hprob, hX_ind, fun _ ↦ aestronglyMeasurable_const,
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ isSymm_one,
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ l2_opNorm_one_le, by rw [hlhs]; linarith⟩

/-- **Negative witness refuting Matrix Hoeffding without mutual independence**: on `Fin 2`, eight
identical centered symmetric Rademacher copies `X i ω = ± 1` satisfy all single-marginal hypotheses,
yet fail `iIndepFun` and violate the Matrix Hoeffding bound at `t = 8`. -/
theorem not_matrix_hoeffding_without_indep_fin_two :
    ∃ (μ : Measure (Fin 2)) (X : Fin 8 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure μ ∧ ¬ iIndepFun X μ ∧ (∀ i, AEStronglyMeasurable (X i) μ) ∧
        (∀ i, ∀ᵐ ω ∂μ, (X i ω).IsSymm) ∧ (∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (1 : ℝ)) ∧
        (∀ i, ∫ ω, X i ω ∂μ = 0) ∧
        ¬ (μ.real {ω : Fin 2 | (8 : ℝ) ≤ ‖∑ i : Fin 8, X i ω‖} ≤
          2 * (Fintype.card (Fin 2) : ℝ) *
            Real.exp (-8 ^ 2 / (2 * ∑ _i : Fin 8, (1 : ℝ) ^ 2))) := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hprob : IsProbabilityMeasure μ := prob_fin2_uniform_mh
  let R : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun ω ↦ if ω = 0 then 1 else -1
  let X : Fin 8 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ω ↦ R ω
  have hnot_ind : ¬ iIndepFun X μ := by
    intro hind
    have h10 : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ -1 := fun h ↦ by
      have h00 := congr_fun₂ h 0 0; simp at h00; norm_num at h00
    have hpre : R ⁻¹' ({1} : Set (Matrix (Fin 2) (Fin 2) ℝ)) = {0} := by
      ext ω; fin_cases ω <;> simp [R, h10.symm]
    have hm := (hind.indepFun (by decide : (0 : Fin 8) ≠ 1)).measure_inter_preimage_eq_mul
      ({1} : Set (Matrix (Fin 2) (Fin 2) ℝ)) {1} (measurableSet_singleton 1)
      (measurableSet_singleton 1)
    simp only [X, hpre, inter_self, show μ {0} = (2 : ℝ≥0∞)⁻¹ by simp [μ]] at hm
    have hreal := congrArg ENNReal.toReal hm; simp [ENNReal.toReal_mul] at hreal
  have hX_symm (i : Fin 8) : ∀ᵐ ω ∂μ, (X i ω).IsSymm := Filter.Eventually.of_forall fun ω ↦ by
    dsimp only [X, R]; split_ifs; exacts [isSymm_one, isSymm_one.neg]
  have hX_bdd (i : Fin 8) : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ 1 := Filter.Eventually.of_forall fun ω ↦ by
    dsimp only [X, R]; split_ifs
    · exact l2_opNorm_one_le
    · rw [norm_neg]; exact l2_opNorm_one_le
  have hX_mean (i : Fin 8) : ∫ ω, X i ω ∂μ = 0 := by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]; simp [μ, X, R, Measure.real]
  have hlhs : μ.real {ω : Fin 2 | (8 : ℝ) ≤ ‖∑ i : Fin 8, X i ω‖} = 1 := by
    have huniv : {ω : Fin 2 | (8 : ℝ) ≤ ‖∑ i : Fin 8, X i ω‖} = Set.univ := by
      ext ω; fin_cases ω
      · have hsum0 : ∑ i : Fin 8, X i (0 : Fin 2) = (8 : ℕ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          simp [X, R]
        change (8 : ℝ) ≤ ‖∑ i : Fin 8, X i (0 : Fin 2)‖ ↔ (0 : Fin 2) ∈ Set.univ
        rw [hsum0, norm_nsmul_one_fin2_mh 8]; norm_num
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        have hsum1 :
            ∑ i : Fin 8, X i (1 : Fin 2) = -((8 : ℕ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
          simp [X, R, h10]
        change (8 : ℝ) ≤ ‖∑ i : Fin 8, X i (1 : Fin 2)‖ ↔ (1 : Fin 2) ∈ Set.univ
        rw [hsum1, norm_neg, norm_nsmul_one_fin2_mh 8]; norm_num
    rw [huniv, probReal_univ]
  have hrhs : 2 * (Fintype.card (Fin 2) : ℝ) *
      Real.exp (-8 ^ 2 / (2 * ∑ _i : Fin 8, (1 : ℝ) ^ 2)) < 1 := by
    have hexp_le : Real.exp (-8 ^ 2 / (2 * ∑ _i : Fin 8, (1 : ℝ) ^ 2)) ≤ Real.exp (-2) :=
      Real.exp_le_exp.mpr (by norm_num)
    rw [show 2 * (Fintype.card (Fin 2) : ℝ) = 4 by norm_num]
    linarith [four_mul_exp_neg_two_lt_one]
  exact ⟨μ, X, hprob, hnot_ind, fun i ↦ (measurable_of_finite (X i)).aestronglyMeasurable,
    hX_symm, hX_bdd, hX_mean, by rw [hlhs]; linarith⟩

end Witnesses

end Matrix
