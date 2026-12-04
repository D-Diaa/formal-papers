module

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import PaperLib.Probability.Concentration.MatrixBernstein.Expectation
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

import PaperLib.Analysis.Matrix.LiebConcavity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrix Hoeffding, Matrix Khintchine, and Matrix Rosenthal Inequalities

For real square matrices `Matrix d d ℝ` with `Matrix.Norms.L2Operator` and Loewner order
`MatrixOrder`, this module proves under standard Lean axioms:

1. **Spectral norm & fourth-power domination**: `PosSemidef.norm_cfc_sqrt_eq_sqrt_norm`,
   `PosSemidef.norm_le_of_le`, `IsSymm.rpow_four_le_sq_smul_sq`.
2. **Matrix Hoeffding & Khintchine**: `integral_trace_exp_rademacher_sum_le`,
   `matrix_hoeffding_lambdaMax`, `matrix_hoeffding_norm`, `eLpNorm_rademacher_sum_le`,
   `rpow_integral_l2_opNorm_rademacher_sum_le`.
3. **Matrix Rosenthal**: `rpow_integral_l2_opNorm_sum_le_matrixRosenthal` and its `_cfc_sqrt`,
   `_of_finset`, `_fin_sum_...` variants.
4. **Witnesses**: `matrixRosenthal_witness_fin_two`,
   `not_matrixRosenthal_without_zero_mean_fin_two`.
-/

public section

noncomputable section

open Finset MeasureTheory NormedSpace ProbabilityTheory Set
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

private lemma cfc_real_exp_eq_exp_mr {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsHermitian) : cfc Real.exp A = exp A :=
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint

private lemma isSymm_finsetSum_mr {d ι : Type*} {s : Finset ι} {f : ι → Matrix d d ℝ}
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by classical
  exact Finset.sum_induction f Matrix.IsSymm (fun _ _ h₁ h₂ ↦ h₁.add h₂) isSymm_zero hf

private lemma posSemidef_sq_of_isSymm_mr {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsSymm) : (A ^ 2).PosSemidef := by
  rw [sq]; nth_rw 1 [← hA.eq]; rw [← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_conjTranspose_mul_self A

private lemma posSemidef_sum_sq_mr {d ι : Type*} [Fintype d] [DecidableEq d] {s : Finset ι}
    {A : ι → Matrix d d ℝ} (hA : ∀ i ∈ s, (A i).IsSymm) : (∑ i ∈ s, A i ^ 2).PosSemidef := by
  classical
  exact Finset.sum_induction (fun i ↦ A i ^ 2) Matrix.PosSemidef
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero fun i hi ↦ posSemidef_sq_of_isSymm_mr (hA i hi)

private lemma integrable_finsetSum_mr {ι Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {s : Finset ι} {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s' ha ih =>
    convert (hf a (mem_insert_self a s')).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi)) using 1
    ext ω; exact sum_insert ha

private lemma memLp_finsetSum_mr {ι Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {s : Finset ι} {f : ι → Ω → E} {p : ℝ≥0∞}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by classical
  induction s using Finset.induction with
  | empty => exact MemLp.zero
  | @insert a s' ha ih =>
    convert (hf a (mem_insert_self a s')).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi)) using 1
    ext ω; exact sum_insert ha

private lemma aemeasurable_sup'_mr {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ι → Ω → ℝ} {S : Finset ι} (hS : S.Nonempty) (hf : ∀ i ∈ S, AEMeasurable (f i) μ) :
    AEMeasurable (fun ω ↦ S.sup' hS fun i ↦ f i ω) μ := by classical
  induction S using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | @insert a s' _ ih =>
    by_cases hs' : s'.Nonempty
    · simp_rw [Finset.sup'_insert hs']
      exact (hf a (mem_insert_self a s')).sup (ih hs' fun i hi ↦ hf i (mem_insert_of_mem hi))
    · have := Finset.not_nonempty_iff_eq_empty.mp hs'; subst this
      simpa using hf a (mem_insert_self a ∅)

private lemma eq_zero_of_sum_sq_eq_zero_mr {d ι : Type*} [Fintype d] [DecidableEq d]
    {s : Finset ι} {A : ι → Matrix d d ℝ} (hA : ∀ i ∈ s, (A i).IsSymm)
    (hsum : ∑ i ∈ s, A i ^ 2 = 0) : ∀ i ∈ s, A i = 0 := by
  have htr : ∀ i ∈ s, ((A i) ^ 2).trace = ∑ j : d, ∑ k : d, A i j k ^ 2 := fun i hi ↦ by
    rw [sq, trace]; refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
    have hkj : A i k j = A i j k := (congrFun (congrFun (hA i hi).eq k) j).symm
    change A i j k * A i k j = _; rw [hkj, sq]
  have h0 := (sum_eq_zero_iff_of_nonneg (f := fun i ↦ ((A i) ^ 2).trace) fun i hi ↦ by
    rw [htr i hi]; exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _).mp
    (by rw [← trace_sum, hsum, trace_zero])
  intro i hi; ext j k
  have hr := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _).mp
    ((htr i hi).symm.trans (h0 i hi))
  simpa using sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    (hr j (mem_univ j)) k (mem_univ k))

private lemma integrable_norm_rpow_mr {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} {u : ℝ} (hu : 0 < u)
    (hf : MemLp f (ENNReal.ofReal u) μ) : Integrable (fun ω ↦ ‖f ω‖ ^ u) μ := by
  simpa only [ENNReal.toReal_ofReal hu.le] using hf.integrable_norm_rpow (by simp [hu]) (by simp)

private lemma memLp_of_integrable_norm_rpow_mr {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} {u : ℝ} (hu : 0 < u) (hm : AEStronglyMeasurable f μ)
    (hint : Integrable (fun ω ↦ ‖f ω‖ ^ u) μ) : MemLp f (ENNReal.ofReal u) μ := by
  rwa [← ENNReal.toReal_ofReal hu.le,
    integrable_norm_rpow_iff hm (by simp [hu]) (by simp)] at hint

private lemma eLpNorm_toReal_eq_rpow_integral {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} {u : ℝ} (hupos : 0 < u)
    (hf : MemLp f (ENNReal.ofReal u) μ) :
    (eLpNorm f (ENNReal.ofReal u) μ).toReal = (∫ ω, ‖f ω‖ ^ u ∂μ) ^ (1 / u) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hupos]) (by simp) hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hupos.le, show ∫⁻ ω, ‖f ω‖ₑ ^ u ∂μ = ENNReal.ofReal (∫ ω, ‖f ω‖ ^ u ∂μ)
      by rw [ofReal_integral_eq_lintegral_ofReal (integrable_norm_rpow_mr hupos hf)
          (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
         exact lintegral_congr fun ω ↦ by
           rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hupos.le],
    ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]

private def boolHalfMeasure : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count

private lemma isProbabilityMeasure_boolHalfMeasure :
    IsProbabilityMeasure boolHalfMeasure := ⟨by
  simp only [boolHalfMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private lemma integral_boolHalf_eval {ι₀ E : Type*} [Fintype ι₀] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (c₁ c₂ : E) (hsum : c₁ + c₂ = 0) (i : ι₀) :
    ∫ σ : ι₀ → Bool, (if σ i then c₁ else c₂)
      ∂(Measure.pi fun _ : ι₀ ↦ boolHalfMeasure) = 0 := by
  have _ := isProbabilityMeasure_boolHalfMeasure
  rw [integral_comp_eval (X := fun _ : ι₀ ↦ Bool) (μ := fun _ ↦ boolHalfMeasure) (i := i)
    (f := fun b : Bool ↦ if b then c₁ else c₂)
    continuous_of_discreteTopology.aestronglyMeasurable, integral_fintype Integrable.of_finite]
  simp [boolHalfMeasure, measureReal_def, ENNReal.toReal_inv, ← smul_add, hsum]

/-! ### 1. PSD Matrix Square-Root Norm Bridge and Fourth-Power Domination -/

section MatrixCfcHelpers
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- For any positive-semidefinite real matrix `V`, `‖cfc Real.sqrt V‖ = Real.sqrt ‖V‖`. -/
theorem PosSemidef.norm_cfc_sqrt_eq_sqrt_norm {V : Matrix d d ℝ} (hV : V.PosSemidef) :
    ‖cfc Real.sqrt V‖ = Real.sqrt ‖V‖ := by
  have hS_herm : (cfc Real.sqrt V).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.sqrt V)
  have hsq : cfc Real.sqrt V * cfc Real.sqrt V = V := by
    have hfin := V.finite_real_spectrum
    rw [← cfc_mul Real.sqrt Real.sqrt V (hfin.continuousOn _) (hfin.continuousOn _)]
    refine (cfc_congr (g := id) fun x hx ↦ ?_).trans (cfc_id' ℝ V hV.isHermitian.isSelfAdjoint)
    rw [hV.isHermitian.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
    exact Real.mul_self_sqrt (hV.eigenvalues_nonneg i)
  rw [← Real.sqrt_sq (norm_nonneg _), sq, ← l2_opNorm_conjTranspose_mul_self, hS_herm.eq, hsq]

/-- Loewner domination `A ≤ B` between PSD real matrices implies `‖A‖ ≤ ‖B‖`. -/
theorem PosSemidef.norm_le_of_le {A B : Matrix d d ℝ} (hA : A.PosSemidef) (hAB : A ≤ B) :
    ‖A‖ ≤ ‖B‖ := by
  rcases isEmpty_or_nonempty d with _ | _
  · rw [Subsingleton.elim A 0, Subsingleton.elim B 0]
  · have hB : B.PosSemidef := by simpa only [add_sub_cancel] using hA.add (Matrix.le_iff.mp hAB)
    rw [← hA.lambdaMax_eq_norm, hA.isHermitian.lambdaMax_le_iff_le_smul_one]
    exact hAB.trans ((hB.isHermitian.lambdaMax_le_iff_le_smul_one ‖B‖).mp hB.lambdaMax_eq_norm.le)

/-- For every real symmetric matrix `A`, `A ^ 4 ≤ ‖A‖ ^ 2 • A ^ 2` in the Loewner order. -/
theorem IsSymm.rpow_four_le_sq_smul_sq {A : Matrix d d ℝ} (hA : A.IsSymm) :
    A ^ 4 ≤ ‖A‖ ^ 2 • A ^ 2 := by
  have hH := isHermitian_iff_isSymm.mpr hA; have hfin := A.finite_real_spectrum
  rw [← cfc_pow_id (R := ℝ) A 4 hH.isSelfAdjoint,
    show ‖A‖ ^ 2 • A ^ 2 = cfc (fun x : ℝ ↦ ‖A‖ ^ 2 * x ^ 2) A by
      rw [cfc_const_mul (‖A‖ ^ 2) (fun x : ℝ ↦ x ^ 2) A (hfin.continuousOn _),
        cfc_pow_id (R := ℝ) A 2 hH.isSelfAdjoint]]
  refine cfc_mono (fun x hx ↦ ?_) (hfin.continuousOn _) (hfin.continuousOn _)
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
  have hle : (hH.eigenvalues i) ^ 2 ≤ ‖A‖ ^ 2 := by
    rw [← sq_abs, hH.l2_opNorm_eq_norm_eigenvalues]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i) 2
  rw [show (hH.eigenvalues i) ^ 4 = (hH.eigenvalues i) ^ 2 * (hH.eigenvalues i) ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

end MatrixCfcHelpers

/-! ### 2. Matrix Hoeffding and Matrix Khintchine Inequalities -/

section MatrixHoeffdingKhintchine

private lemma norm_exp_le_of_symm_mr {d : Type*} [Fintype d] [DecidableEq d] {M : Matrix d d ℝ}
    (hM : M.IsSymm) {r : ℝ} (hMr : ‖M‖ ≤ r) : ‖exp M‖ ≤ Real.exp r := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  have hH := isHermitian_iff_isSymm.mpr hM; rw [← cfc_real_exp_eq_exp_mr hH]
  refine norm_cfc_le (Real.exp_nonneg r) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨j, rfl⟩ := hx
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((by
    rw [hH.l2_opNorm_eq_norm_eigenvalues]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues j : _ ≤ ‖M‖).trans hMr))

private lemma rademacher_sum_aemeasurable {d ι Ω : Type*} [Finite d] [MeasurableSpace Ω]
    {μ : Measure Ω} {rad : ι → Ω → ℝ} {s : Finset ι}
    (hrad_meas : ∀ i ∈ s, AEMeasurable (rad i) μ) (A : ι → Matrix d d ℝ) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, rad i ω • A i) μ := by
  let _ : Fintype d := Fintype.ofFinite d; classical
  exact Finset.aemeasurable_fun_sum s fun i hi ↦
    (continuous_id.smul continuous_const).measurable.comp_aemeasurable (hrad_meas i hi)

private lemma rademacher_sum_norm_le_ae {d ι Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} {rad : ι → Ω → ℝ} {s : Finset ι}
    (hrad_pm : ∀ i ∈ s, ∀ᵐ ω ∂μ, rad i ω = 1 ∨ rad i ω = -1) (A : ι → Matrix d d ℝ) :
    ∀ᵐ ω ∂μ, ‖∑ i ∈ s, rad i ω • A i‖ ≤ ∑ i ∈ s, ‖A i‖ := by
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr hrad_pm] with ω hω
  exact (norm_sum_le s _).trans (sum_le_sum fun i hi ↦ by
    have habs : |rad i ω| = 1 := by rcases hω i hi with h | h <;> simp [h]
    rw [norm_smul, Real.norm_eq_abs, habs, one_mul])

private lemma memLp_rademacher_sum {d ι Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {rad : ι → Ω → ℝ} {s : Finset ι}
    (hrad_meas : ∀ i ∈ s, AEMeasurable (rad i) μ)
    (hrad_pm : ∀ i ∈ s, ∀ᵐ ω ∂μ, rad i ω = 1 ∨ rad i ω = -1) (A : ι → Matrix d d ℝ) (u : ℝ) :
    MemLp (fun ω ↦ ∑ i ∈ s, rad i ω • A i) (ENNReal.ofReal u) μ :=
  MemLp.of_bound (rademacher_sum_aemeasurable hrad_meas A).aestronglyMeasurable
    (∑ i ∈ s, ‖A i‖) (rademacher_sum_norm_le_ae hrad_pm A)

private lemma integrable_trace_exp_rademacher_sum {d ι Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {rad : ι → Ω → ℝ}
    {s : Finset ι} (hrad_meas : ∀ i ∈ s, AEMeasurable (rad i) μ)
    (hrad_pm : ∀ i ∈ s, ∀ᵐ ω ∂μ, rad i ω = 1 ∨ rad i ω = -1)
    {A : ι → Matrix d d ℝ} (hA_symm : ∀ i ∈ s, (A i).IsSymm) {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun ω ↦ (exp (θ • ∑ i ∈ s, rad i ω • A i)).trace) μ := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  have hc : Continuous fun M : Matrix d d ℝ ↦ (exp (θ • M)).trace :=
    (show Continuous (Matrix.trace : Matrix d d ℝ → ℝ) by
      change Continuous fun M : Matrix d d ℝ ↦ ∑ i : d, M i i; fun_prop).comp
      (NormedSpace.exp_continuous.comp (continuous_const_smul θ))
  refine Integrable.of_bound (hc.measurable.comp_aemeasurable
    (rademacher_sum_aemeasurable hrad_meas A)).aestronglyMeasurable
    ((Fintype.card d : ℝ) * Real.exp (θ * ∑ i ∈ s, ‖A i‖)) ?_
  filter_upwards [rademacher_sum_norm_le_ae hrad_pm A] with ω hM_norm
  refine (norm_trace_le_card_mul_l2_opNorm _).trans (mul_le_mul_of_nonneg_left
    (norm_exp_le_of_symm_mr ((isSymm_finsetSum_mr fun i hi ↦
      (hA_symm i hi).smul (rad i ω)).smul θ) (by
      rw [norm_smul, Real.norm_of_nonneg hθ]; exact mul_le_mul_of_nonneg_left hM_norm hθ))
    (Nat.cast_nonneg _))

private lemma cfc_cosh_le_exp_half_sq {d : Type*} [Fintype d] [DecidableEq d]
    {B : Matrix d d ℝ} (hB : B.IsSymm) :
    (1 / 2 : ℝ) • (exp B + exp (-B)) ≤ exp ((1 / 2 : ℝ) • B ^ 2) := by
  have hH := isHermitian_iff_isSymm.mpr hB; have hfin := B.finite_real_spectrum
  rw [show (1 / 2 : ℝ) • (exp B + exp (-B)) = cfc Real.cosh B by
      rw [← cfc_real_exp_eq_exp_mr hH, ← cfc_real_exp_eq_exp_mr hH.neg,
        show -B = (-1 : ℝ) • B by simp,
        ← cfc_comp_smul (-1 : ℝ) Real.exp B Real.continuous_exp.continuousOn hH.isSelfAdjoint]
      simp_rw [smul_eq_mul]
      rw [← cfc_add B Real.exp _ (hfin.continuousOn _) (hfin.continuousOn _),
        ← cfc_const_mul (1 / 2 : ℝ) _ B (hfin.continuousOn _)]
      exact cfc_congr fun x _ ↦ by rw [Real.cosh_eq, neg_one_mul]; ring,
    show exp ((1 / 2 : ℝ) • B ^ 2) = cfc (fun x : ℝ ↦ Real.exp (x ^ 2 / 2)) B by
      rw [← cfc_real_exp_eq_exp_mr (isHermitian_iff_isSymm.mpr ((hB.pow 2).smul (1 / 2 : ℝ))),
        show (1 / 2 : ℝ) • B ^ 2 = cfc (fun x : ℝ ↦ x ^ 2 / 2) B by
          rw [show (fun x : ℝ ↦ x ^ 2 / 2) = fun x ↦ (1 / 2 : ℝ) * x ^ 2 from
              funext fun _ ↦ by ring, cfc_const_mul (1 / 2 : ℝ) _ B (hfin.continuousOn _),
            cfc_pow_id (R := ℝ) B 2 hH.isSelfAdjoint],
        ← cfc_comp' Real.exp _ B Real.continuous_exp.continuousOn (hfin.continuousOn _)
          hH.isSelfAdjoint]]
  exact cfc_mono (fun x _ ↦ Real.cosh_le_exp_half_sq x)
    (hfin.continuousOn _) (hfin.continuousOn _)

private lemma integral_exp_rademacher_smul_eq {d Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → ℝ}
    (hξ_meas : AEMeasurable ξ μ) (hξ_pm : ∀ᵐ ω ∂μ, ξ ω = 1 ∨ ξ ω = -1)
    (hξ_mean : ∫ ω, ξ ω ∂μ = 0) (M : Matrix d d ℝ) :
    ∫ ω, exp (ξ ω • M) ∂μ = (1 / 2 : ℝ) • (exp M + exp (-M)) := by
  have hξ_int : Integrable ξ μ := Integrable.of_bound hξ_meas.aestronglyMeasurable 1 (by
    filter_upwards [hξ_pm] with ω hω; rcases hω with h | h <;> simp [h])
  have hae : (fun ω ↦ exp (ξ ω • M)) =ᵐ[μ]
      fun ω ↦ ((1 + ξ ω) / 2) • exp M + ((1 - ξ ω) / 2) • exp (-M) := by
    filter_upwards [hξ_pm] with ω hω; rcases hω with h | h <;> simp [h]
  have hi₁ : Integrable (fun ω ↦ ((1 + ξ ω) / 2) • exp M) μ :=
    (((integrable_const (1 : ℝ)).add hξ_int).div_const 2).smul_const (exp M)
  have hi₂ : Integrable (fun ω ↦ ((1 - ξ ω) / 2) • exp (-M)) μ :=
    (((integrable_const (1 : ℝ)).sub hξ_int).div_const 2).smul_const (exp (-M))
  rw [integral_congr_ae hae, integral_add hi₁ hi₂, integral_smul_const, integral_smul_const,
    integral_div, integral_div, integral_add (integrable_const 1) hξ_int,
    integral_sub (integrable_const 1) hξ_int, integral_const, probReal_univ, one_smul,
    hξ_mean, add_zero, sub_zero, smul_add]

private lemma rpow_le_rpow_exp_mul {x r θ : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (hθ : 0 < θ) :
    x ^ r ≤ (r / (Real.exp 1 * θ)) ^ r * Real.exp (θ * x) := by
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [Real.zero_rpow hr.ne']; positivity
  · have hx_le : x ≤ (r / (Real.exp 1 * θ)) * Real.exp (θ * x / r) := by
      have hlin : θ * x / r ≤ Real.exp (θ * x / r) / Real.exp 1 := by
        rw [← Real.exp_sub]; linarith [Real.add_one_le_exp (θ * x / r - 1)]
      have h2 := mul_le_mul_of_nonneg_left hlin (div_nonneg hr.le hθ.le)
      rwa [show (r / θ) * (θ * x / r) = x by field_simp [hr.ne', hθ.ne'],
        show (r / θ) * (Real.exp (θ * x / r) / Real.exp 1) =
          (r / (Real.exp 1 * θ)) * Real.exp (θ * x / r) by
          field_simp [hθ.ne', (Real.exp_pos 1).ne']] at h2
    have hpow := Real.rpow_le_rpow hxpos.le hx_le hr.le
    rwa [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
      show (θ * x / r) * r = θ * x by field_simp [hr.ne']] at hpow

private lemma two_mul_card_rpow_inv_le_exp_one {d : Type*} [Fintype d] [Nonempty d] {r : ℝ}
    (hr2 : 2 ≤ r) (hrd : 2 * Real.log (Fintype.card d) ≤ r) :
    ((2 * Fintype.card d : ℝ) ^ (1 / r)) ≤ Real.exp 1 := by
  have h2dpos : (0 : ℝ) < 2 * (Fintype.card d : ℝ) := by
    have : (1 : ℝ) ≤ Fintype.card d := Nat.one_le_cast.mpr Fintype.card_pos; linarith
  have hlog : Real.log (2 * (Fintype.card d : ℝ)) ≤ r := by
    rcases le_or_gt (Fintype.card d) 1 with hc1 | hc2
    · rw [le_antisymm hc1 Fintype.card_pos, Nat.cast_one, mul_one]
      linarith [(Real.log_lt_iff_lt_exp zero_lt_two).mpr Real.exp_one_gt_two]
    · have h2c : (2 : ℝ) ≤ Fintype.card d := Nat.ofNat_le_cast.mpr hc2
      calc Real.log (2 * (Fintype.card d : ℝ)) ≤ Real.log ((Fintype.card d : ℝ) ^ 2) :=
              Real.log_le_log h2dpos (by nlinarith)
        _ = 2 * Real.log (Fintype.card d : ℝ) := by rw [Real.log_pow]; norm_num
        _ ≤ r := hrd
  rw [← Real.exp_log h2dpos, ← Real.exp_mul]
  exact Real.exp_le_exp.mpr ((div_le_one (by linarith)).mpr hlog |>.trans_eq' (by ring))

/-- **Matrix Hoeffding MGF bound** for deterministic symmetric `A : ι → Matrix d d ℝ` (`i ∈ s`)
and independent mean-zero `±1` Rademacher variables `rad : ι → Ω → ℝ`. -/
theorem integral_trace_exp_rademacher_sum_le
    {d ι Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {rad : ι → Ω → ℝ} {s : Finset ι} (hrad_ind : iIndepFun rad μ)
    (hrad_meas : ∀ i ∈ s, AEMeasurable (rad i) μ)
    (hrad_pm : ∀ i ∈ s, ∀ᵐ ω ∂μ, rad i ω = 1 ∨ rad i ω = -1)
    (hrad_mean : ∀ i ∈ s, ∫ ω, rad i ω ∂μ = 0)
    {A : ι → Matrix d d ℝ} (hA_symm : ∀ i ∈ s, (A i).IsSymm) (θ : ℝ) :
    ∫ ω, (exp (θ • ∑ i ∈ s, rad i ω • A i)).trace ∂μ ≤
      (Fintype.card d : ℝ) * Real.exp (θ ^ 2 * ‖∑ i ∈ s, A i ^ 2‖ / 2) := by
  let Z : ↥s → Ω → Matrix d d ℝ := fun i ω ↦ (θ * rad i.1 ω) • A i.1
  have hc : Continuous fun x : ℝ ↦ θ * x := continuous_const.mul continuous_id
  have hZ_ind : iIndepFun Z μ := (hrad_ind.restrict s).comp
    (fun (i : ↥s) x ↦ (θ * x) • A i.1) fun _ ↦ (hc.smul continuous_const).measurable
  have hZ_meas (i : ↥s) : AEMeasurable (Z i) μ :=
    (hc.smul continuous_const).measurable.comp_aemeasurable (hrad_meas i.1 i.2)
  have hZ_symm (i : ↥s) (_ : i ∈ (univ : Finset ↥s)) : ∀ᵐ ω ∂μ, (Z i ω).IsSymm :=
    Filter.Eventually.of_forall fun ω ↦ (hA_symm i.1 i.2).smul (θ * rad i.1 ω)
  have hZ_bdd (i : ↥s) (_ : i ∈ (univ : Finset ↥s)) :
      ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ ∑ j ∈ s, |θ| * ‖A j‖ := by
    filter_upwards [hrad_pm i.1 i.2] with ω hω
    have habs : |rad i.1 ω| = 1 := by rcases hω with h | h <;> simp [h]
    rw [show ‖Z i ω‖ = |θ| * ‖A i.1‖ by simp [Z, norm_smul, habs]]
    exact single_le_sum (fun j _ ↦ mul_nonneg (abs_nonneg θ) (norm_nonneg (A j))) i.2
  have hmaster := integral_trace_exp_add_sum_le hZ_ind hZ_meas hZ_symm hZ_bdd isSymm_zero
  simp only [zero_add] at hmaster
  simp_rw [show ∀ ω : Ω, θ • ∑ i ∈ s, rad i ω • A i = ∑ i : ↥s, Z i ω from fun ω ↦ by
    rw [smul_sum, ← Finset.sum_coe_sort s fun i ↦ θ • (rad i ω • A i)]
    exact sum_congr rfl fun i _ ↦ by simp [Z, smul_smul]]
  have hterm (i : ↥s) : cfc Real.log (∫ ω, exp (Z i ω) ∂μ) ≤ (θ ^ 2 / 2) • A i.1 ^ 2 := by
    have hpos :=
      posDef_integral_exp_real (hZ_meas i) (hZ_symm i (mem_univ i)) (hZ_bdd i (mem_univ i))
    simp_rw [show ∀ ω, exp (Z i ω) = exp (rad i.1 ω • (θ • A i.1)) from fun ω ↦ by
        simp only [Z, smul_smul, mul_comm θ],
      integral_exp_rademacher_smul_eq (hrad_meas i.1 i.2) (hrad_pm i.1 i.2)
        (hrad_mean i.1 i.2)] at hpos ⊢
    have hcosh := cfc_cosh_le_exp_half_sq ((hA_symm i.1 i.2).smul θ)
    rw [show (1 / 2 : ℝ) • (θ • A i.1) ^ 2 = (θ ^ 2 / 2) • A i.1 ^ 2 by
      simp only [sq, smul_mul_smul_comm, smul_smul]; congr 1; ring] at hcosh
    exact (cfc_log_le_cfc_log_of_le hpos hcosh).trans_eq
      (isHermitian_iff_isSymm.mpr (((hA_symm i.1 i.2).pow 2).smul _)).cfc_log_exp
  set V := ∑ i ∈ s, A i ^ 2
  have hVH : ((θ ^ 2 / 2) • V).IsHermitian :=
    isHermitian_iff_isSymm.mpr ((isSymm_finsetSum_mr fun i hi ↦ (hA_symm i hi).pow 2).smul _)
  refine (hmaster.trans (trace_exp_le_of_le_real (isSymm_finsetSum_mr fun _ _ ↦
    isHermitian_iff_isSymm.mp (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)))
    ((sum_le_sum fun i _ ↦ hterm i).trans_eq
      (by rw [← smul_sum, Finset.sum_coe_sort s fun i ↦ A i ^ 2])))).trans ?_
  rw [← cfc_real_exp_eq_exp_mr hVH, hVH.trace_cfc]; simp only [RCLike.ofReal_real_eq_id, id_eq]
  refine (sum_le_sum fun j _ ↦ Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)).trans_eq
    (by rw [sum_const, card_univ, nsmul_eq_mul])
  calc |hVH.eigenvalues j| ≤ ‖(θ ^ 2 / 2) • V‖ := by
        rw [hVH.l2_opNorm_eq_norm_eigenvalues]
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm hVH.eigenvalues j
    _ = θ ^ 2 * ‖V‖ / 2 := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring

/-- **Matrix Hoeffding inequality (one-sided `lambdaMax` tail bound)** for `0 ≤ t` with
`0 < t ∨ Nonempty d`. -/
theorem matrix_hoeffding_lambdaMax
    {d ι Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {rad : ι → Ω → ℝ} {s : Finset ι} (hrad_ind : iIndepFun rad μ)
    (hrad_meas : ∀ i ∈ s, AEMeasurable (rad i) μ)
    (hrad_pm : ∀ i ∈ s, ∀ᵐ ω ∂μ, rad i ω = 1 ∨ rad i ω = -1)
    (hrad_mean : ∀ i ∈ s, ∫ ω, rad i ω ∂μ = 0)
    {A : ι → Matrix d d ℝ} (hA_symm : ∀ i ∈ s, (A i).IsSymm)
    {t : ℝ} (ht : 0 ≤ t) (hnd : 0 < t ∨ Nonempty d) :
    μ.real {ω | t ≤ (∑ i ∈ s, rad i ω • A i).lambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-(t ^ 2) / (2 * ‖∑ i ∈ s, A i ^ 2‖)) := by
  by_cases hd : IsEmpty d
  · have htpos := hnd.resolve_right (not_nonempty_iff.mpr hd)
    rw [show {ω | t ≤ (∑ i ∈ s, rad i ω • A i).lambdaMax} = ∅ by
      ext _; simp [lambdaMax_empty, not_le.mpr htpos], measureReal_empty]; positivity
  · have : Nonempty d := not_isEmpty_iff.mp hd; set V := ∑ i ∈ s, A i ^ 2
    by_cases hV0 : V = 0
    · have hA0 := eq_zero_of_sum_sq_eq_zero_mr hA_symm hV0
      have hsum0 (ω : Ω) : ∑ i ∈ s, rad i ω • A i = 0 := sum_eq_zero fun i hi ↦ by simp [hA0 i hi]
      simp_rw [hsum0, lambdaMax_zero, hV0, norm_zero, mul_zero, div_zero, Real.exp_zero, mul_one]
      rcases ht.eq_or_lt with rfl | htpos
      · exact (measureReal_le_one (μ := μ)).trans (Nat.one_le_cast.mpr Fintype.card_pos)
      · rw [show {ω : Ω | t ≤ 0} = ∅ by ext _; simp [not_le.mpr htpos], measureReal_empty]
        positivity
    · have hVn : 0 < ‖V‖ := norm_pos_iff.mpr hV0
      set θ : ℝ := t / ‖V‖; have hθ : 0 ≤ θ := div_nonneg ht hVn.le
      have hS_symm (ω : Ω) : (∑ i ∈ s, rad i ω • A i).IsSymm :=
        isSymm_finsetSum_mr fun i hi ↦ (hA_symm i hi).smul (rad i ω)
      have hf_nn : ∀ᵐ ω ∂μ, 0 ≤ (exp (θ • ∑ i ∈ s, rad i ω • A i)).trace :=
        Filter.Eventually.of_forall fun ω ↦ by
          have hH := isHermitian_iff_isSymm.mpr ((hS_symm ω).smul θ)
          rw [← cfc_real_exp_eq_exp_mr hH, hH.trace_cfc]; exact sum_nonneg fun _ _ ↦ by positivity
      have hsub : {ω | t ≤ (∑ i ∈ s, rad i ω • A i).lambdaMax} ⊆
          {ω | Real.exp (θ * t) ≤ (exp (θ • ∑ i ∈ s, rad i ω • A i)).trace} := fun ω hω ↦ by
        have hH := isHermitian_iff_isSymm.mpr (hS_symm ω)
        obtain ⟨j₀, hj₀⟩ := hH.exists_eigenvalues_eq_lambdaMax
        have htr : (exp (θ • ∑ i ∈ s, rad i ω • A i)).trace =
            ∑ j : d, Real.exp (θ * hH.eigenvalues j) := by
          rw [← cfc_real_exp_eq_exp_mr (isHermitian_iff_isSymm.mpr ((hS_symm ω).smul θ)),
            ← cfc_comp_smul θ Real.exp _ Real.continuous_exp.continuousOn hH.isSelfAdjoint,
            hH.trace_cfc]; simp only [RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul]
        refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hθ)).trans ?_
        change Real.exp (θ * (∑ i ∈ s, rad i ω • A i).lambdaMax) ≤ _
        rw [htr, ← hj₀]; exact single_le_sum (f := fun j ↦ Real.exp (θ * hH.eigenvalues j))
          (fun _ _ ↦ by positivity) (mem_univ j₀)
      have hmarkov : Real.exp (θ * t) * μ.real {ω | t ≤ (∑ i ∈ s, rad i ω • A i).lambdaMax} ≤
          (Fintype.card d : ℝ) * Real.exp (θ ^ 2 * ‖V‖ / 2) :=
        (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
          ((mul_meas_ge_le_integral_of_nonneg hf_nn
            (integrable_trace_exp_rademacher_sum hrad_meas hrad_pm hA_symm hθ) _).trans
            (integral_trace_exp_rademacher_sum_le hrad_ind hrad_meas hrad_pm hrad_mean hA_symm θ))
      refine ((le_div_iff₀' (Real.exp_pos (θ * t))).mpr hmarkov).trans_eq ?_
      rw [mul_div_assoc, ← Real.exp_sub]; congr 2; simp only [θ]; field_simp [hVn.ne']; ring

/-- **Matrix Hoeffding inequality (two-sided operator-norm tail bound)** under the hypotheses
of `Matrix.matrix_hoeffding_lambdaMax`. -/
theorem matrix_hoeffding_norm
    {d ι Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {rad : ι → Ω → ℝ} {s : Finset ι} (hrad_ind : iIndepFun rad μ)
    (hrad_meas : ∀ i ∈ s, AEMeasurable (rad i) μ)
    (hrad_pm : ∀ i ∈ s, ∀ᵐ ω ∂μ, rad i ω = 1 ∨ rad i ω = -1)
    (hrad_mean : ∀ i ∈ s, ∫ ω, rad i ω ∂μ = 0)
    {A : ι → Matrix d d ℝ} (hA_symm : ∀ i ∈ s, (A i).IsSymm)
    {t : ℝ} (ht : 0 ≤ t) (hnd : 0 < t ∨ Nonempty d) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, rad i ω • A i‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2) / (2 * ‖∑ i ∈ s, A i ^ 2‖)) := by
  have hpos := matrix_hoeffding_lambdaMax hrad_ind hrad_meas hrad_pm hrad_mean hA_symm ht hnd
  have hneg := matrix_hoeffding_lambdaMax (rad := fun i ω ↦ -rad i ω)
    (hrad_ind.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg) (fun i hi ↦ (hrad_meas i hi).neg)
    (fun i hi ↦ by filter_upwards [hrad_pm i hi] with ω hω; rcases hω with h | h <;> simp [h])
    (fun i hi ↦ by rw [integral_neg, hrad_mean i hi, neg_zero]) hA_symm ht hnd
  have hsub : {ω | t ≤ ‖∑ i ∈ s, rad i ω • A i‖} ⊆
      {ω | t ≤ (∑ i ∈ s, rad i ω • A i).lambdaMax} ∪
      {ω | t ≤ (∑ i ∈ s, (-rad i ω) • A i).lambdaMax} := fun ω hω ↦ by
    have hs := isSymm_finsetSum_mr fun i hi ↦ (hA_symm i hi).smul (rad i ω)
    change t ≤ ‖∑ i ∈ s, rad i ω • A i‖ at hω
    rw [hs.l2_opNorm_eq_max_lambdaMax, le_max_iff] at hω
    exact hω.elim Or.inl fun h ↦ Or.inr (by
      simpa only [mem_ofPred_eq, neg_smul, sum_neg_distrib] using h)
  linarith [(measureReal_mono hsub).trans (measureReal_union_le (μ := μ) _ _)]

private lemma rpow_integral_l2_opNorm_rademacher_sum_le_endpoint
    {d ι Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {rad : ι → Ω → ℝ} {s : Finset ι} (hrad_ind : iIndepFun rad μ)
    (hrad_meas : ∀ i ∈ s, AEMeasurable (rad i) μ)
    (hrad_pm : ∀ i ∈ s, ∀ᵐ ω ∂μ, rad i ω = 1 ∨ rad i ω = -1)
    (hrad_mean : ∀ i ∈ s, ∫ ω, rad i ω ∂μ = 0)
    {A : ι → Matrix d d ℝ} (hA_symm : ∀ i ∈ s, (A i).IsSymm)
    {r : ℝ} (hr2 : 2 ≤ r) (hrd : 2 * Real.log (Fintype.card d) ≤ r) :
    (∫ ω, ‖∑ i ∈ s, rad i ω • A i‖ ^ r ∂μ) ^ (1 / r) ≤
      Real.sqrt (Real.exp 1 * r) * Real.sqrt ‖∑ i ∈ s, A i ^ 2‖ := by
  have hrpos : 0 < r := by linarith
  by_cases hd : IsEmpty d
  · have h0 (ω : Ω) : ∑ i ∈ s, rad i ω • A i = 0 := Subsingleton.elim _ _
    simp only [h0, norm_zero, Real.zero_rpow hrpos.ne', integral_zero, one_div,
      Real.zero_rpow (inv_ne_zero hrpos.ne')]; positivity
  · have : Nonempty d := not_isEmpty_iff.mp hd; set V := ∑ i ∈ s, A i ^ 2
    by_cases hV0 : V = 0
    · have hA0 := eq_zero_of_sum_sq_eq_zero_mr hA_symm hV0
      have h0 (ω : Ω) : ∑ i ∈ s, rad i ω • A i = 0 := sum_eq_zero fun i hi ↦ by simp [hA0 i hi]
      simp [h0, hV0, Real.zero_rpow hrpos.ne', Real.zero_rpow (inv_ne_zero hrpos.ne')]
    · have hVn : 0 < ‖V‖ := norm_pos_iff.mpr hV0
      set θ : ℝ := Real.sqrt r / Real.sqrt ‖V‖; have hθ : 0 < θ := by positivity
      have hn_pm : ∀ i ∈ s, ∀ᵐ ω ∂μ, -rad i ω = 1 ∨ -rad i ω = -1 := fun i hi ↦ by
        filter_upwards [hrad_pm i hi] with ω hω; rcases hω with h | h <;> simp [h]
      have hint_pos := integrable_trace_exp_rademacher_sum hrad_meas hrad_pm hA_symm hθ.le
      have hint_neg := integrable_trace_exp_rademacher_sum (rad := fun i ω ↦ -rad i ω)
        (fun i hi ↦ (hrad_meas i hi).neg) hn_pm hA_symm hθ.le
      have hpt (ω : Ω) : ‖∑ i ∈ s, rad i ω • A i‖ ^ r ≤ (r / (Real.exp 1 * θ)) ^ r *
          ((exp (θ • ∑ i ∈ s, rad i ω • A i)).trace +
            (exp (θ • ∑ i ∈ s, (-rad i ω) • A i)).trace) := by
        have h2 := (isSymm_finsetSum_mr fun i hi ↦
          (hA_symm i hi).smul (rad i ω)).exp_mul_l2_opNorm_le_trace_exp_add θ
        rw [show -(∑ i ∈ s, rad i ω • A i) = ∑ i ∈ s, (-rad i ω) • A i by
          simp only [neg_smul, sum_neg_distrib]] at h2
        exact (rpow_le_rpow_exp_mul (norm_nonneg _) hrpos hθ).trans
          (mul_le_mul_of_nonneg_left h2 (by positivity))
      have hint_le : ∫ ω, ‖∑ i ∈ s, rad i ω • A i‖ ^ r ∂μ ≤ (r / (Real.exp 1 * θ)) ^ r *
          (2 * (Fintype.card d : ℝ) * Real.exp (θ ^ 2 * ‖V‖ / 2)) := by
        have hmgf_pos :=
          integral_trace_exp_rademacher_sum_le hrad_ind hrad_meas hrad_pm hrad_mean hA_symm θ
        have hmgf_neg := integral_trace_exp_rademacher_sum_le (rad := fun i ω ↦ -rad i ω)
          (hrad_ind.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg) (fun i hi ↦ (hrad_meas i hi).neg)
          hn_pm (fun i hi ↦ by rw [integral_neg, hrad_mean i hi, neg_zero]) hA_symm θ
        refine (integral_mono (integrable_norm_rpow_mr hrpos (memLp_rademacher_sum hrad_meas
          hrad_pm A r)) ((hint_pos.add hint_neg).const_mul _) hpt).trans ?_
        dsimp only [Pi.add_apply]; rw [integral_const_mul, integral_add hint_pos hint_neg]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hrpow_le := Real.rpow_le_rpow
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hint_le
        (by positivity : 0 ≤ 1 / r)
      rw [show θ ^ 2 * ‖V‖ / 2 = r / 2 by
            simp only [θ, div_pow, Real.sq_sqrt hrpos.le, Real.sq_sqrt hVn.le]
            field_simp [hVn.ne'],
        show r / (Real.exp 1 * θ) = Real.sqrt r * Real.sqrt ‖V‖ / Real.exp 1 by
          simp only [θ]; field_simp [(Real.sqrt_pos.mpr hVn).ne', (Real.exp_pos 1).ne']
          rw [Real.sq_sqrt hrpos.le],
        Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
          (Real.exp_pos _).le, ← Real.rpow_mul (by positivity), ← Real.exp_mul,
        mul_one_div_cancel hrpos.ne', Real.rpow_one,
        show (r / 2) * (1 / r) = 1 / 2 by field_simp [hrpos.ne']] at hrpow_le
      refine hrpow_le.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (two_mul_card_rpow_inv_le_exp_one hr2 hrd) (Real.exp_pos _).le)
        (by positivity)).trans_eq ?_)
      rw [show Real.exp (1 / 2 : ℝ) = Real.sqrt (Real.exp 1) by
          rw [Real.sqrt_eq_rpow, Real.exp_one_rpow], Real.sqrt_mul (Real.exp_pos 1).le]
      field_simp [(Real.exp_pos 1).ne']

/-- **Matrix Khintchine inequality (`eLpNorm` form)** for `2 ≤ r`,
`2 * Real.log (Fintype.card d) ≤ r`, and `1 ≤ u ≤ r`. -/
theorem eLpNorm_rademacher_sum_le
    {d ι Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {rad : ι → Ω → ℝ} {s : Finset ι} (hrad_ind : iIndepFun rad μ)
    (hrad_meas : ∀ i ∈ s, AEMeasurable (rad i) μ)
    (hrad_pm : ∀ i ∈ s, ∀ᵐ ω ∂μ, rad i ω = 1 ∨ rad i ω = -1)
    (hrad_mean : ∀ i ∈ s, ∫ ω, rad i ω ∂μ = 0)
    {A : ι → Matrix d d ℝ} (hA_symm : ∀ i ∈ s, (A i).IsSymm)
    {r u : ℝ} (hr2 : 2 ≤ r) (hrd : 2 * Real.log (Fintype.card d) ≤ r)
    (_hu1 : 1 ≤ u) (hur : u ≤ r) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, rad i ω • A i) (ENNReal.ofReal u) μ ≤
      ENNReal.ofReal (Real.sqrt (Real.exp 1 * r) * Real.sqrt ‖∑ i ∈ s, A i ^ 2‖) := by
  have hmem := memLp_rademacher_sum hrad_meas hrad_pm A r
  have hcomp := eLpNorm_le_eLpNorm_of_exponent_le (μ := μ)
    (f := fun ω ↦ ∑ i ∈ s, rad i ω • A i) (ENNReal.ofReal_le_ofReal hur)
  rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top,
    eLpNorm_toReal_eq_rpow_integral (by linarith) hmem] at hcomp
  exact hcomp.trans (ENNReal.ofReal_le_ofReal
    (rpow_integral_l2_opNorm_rademacher_sum_le_endpoint hrad_ind hrad_meas hrad_pm hrad_mean
      hA_symm hr2 hrd))

/-- **Matrix Khintchine inequality (`L^u` expectation form)** for `2 ≤ r`,
`2 * Real.log (Fintype.card d) ≤ r`, and `1 ≤ u ≤ r`. -/
theorem rpow_integral_l2_opNorm_rademacher_sum_le
    {d ι Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {rad : ι → Ω → ℝ} {s : Finset ι} (hrad_ind : iIndepFun rad μ)
    (hrad_meas : ∀ i ∈ s, AEMeasurable (rad i) μ)
    (hrad_pm : ∀ i ∈ s, ∀ᵐ ω ∂μ, rad i ω = 1 ∨ rad i ω = -1)
    (hrad_mean : ∀ i ∈ s, ∫ ω, rad i ω ∂μ = 0)
    {A : ι → Matrix d d ℝ} (hA_symm : ∀ i ∈ s, (A i).IsSymm)
    {r u : ℝ} (hr2 : 2 ≤ r) (hrd : 2 * Real.log (Fintype.card d) ≤ r)
    (hu1 : 1 ≤ u) (hur : u ≤ r) :
    (∫ ω, ‖∑ i ∈ s, rad i ω • A i‖ ^ u ∂μ) ^ (1 / u) ≤
      Real.sqrt (Real.exp 1 * r) * Real.sqrt ‖∑ i ∈ s, A i ^ 2‖ := by
  rw [← eLpNorm_toReal_eq_rpow_integral (by linarith)
    (memLp_rademacher_sum hrad_meas hrad_pm A u)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNorm_rademacher_sum_le hrad_ind hrad_meas
    hrad_pm hrad_mean hA_symm hr2 hrd hu1 hur)).trans_eq (ENNReal.toReal_ofReal (by positivity))

end MatrixHoeffdingKhintchine

/-! ### 3. Matrix Rosenthal Inequality -/

section MatrixRosenthal

private lemma integrable_sum_sq_rpow_half {d ι Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} {s : Finset ι} {W : ι → Ω → Matrix d d ℝ} {u : ℝ}
    (hu1 : 1 ≤ u) (hW_mem : ∀ i ∈ s, MemLp (W i) (ENNReal.ofReal u) μ) :
    Integrable (fun ω ↦ ‖∑ i ∈ s, (W i ω) ^ 2‖ ^ (u / 2)) μ := by
  have ⟨hupos, huhalf⟩ : 0 < u ∧ 0 < u / 2 := ⟨by linarith, by linarith⟩
  by_cases hs : s.Nonempty
  · refine ((integrable_finsetSum_mr fun i hi ↦ integrable_norm_rpow_mr hupos
      (hW_mem i hi)).const_mul ((s.card : ℝ) ^ (u / 2))).mono'
      (((continuous_norm.rpow_const fun _ ↦ Or.inr huhalf.le).measurable.comp_aemeasurable
        (Finset.aemeasurable_fun_sum s fun i hi ↦
          (continuous_id.pow 2).measurable.comp_aemeasurable
            (hW_mem i hi).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    obtain ⟨i₀, hi₀, hi₀_eq⟩ := exists_mem_eq_sup' hs (fun i ↦ ‖W i ω‖ ^ 2)
    have hsup : ‖∑ i ∈ s, (W i ω) ^ 2‖ ≤ (s.card : ℝ) * ‖W i₀ ω‖ ^ 2 :=
      ((norm_sum_le s _).trans (sum_le_sum fun i _ ↦ norm_pow_le' (W i ω) (by decide))).trans
        ((sum_le_sum (g := fun _ ↦ ‖W i₀ ω‖ ^ 2) fun i hi ↦
          (le_sup' (fun j ↦ ‖W j ω‖ ^ 2) hi).trans_eq hi₀_eq).trans_eq
          (by rw [sum_const, nsmul_eq_mul]))
    have h1 := Real.rpow_le_rpow (norm_nonneg _) hsup huhalf.le
    rw [Real.mul_rpow (Nat.cast_nonneg _) (sq_nonneg _), ← Real.rpow_natCast ‖W i₀ ω‖ 2,
      ← Real.rpow_mul (norm_nonneg _), show (2 : ℕ) * (u / 2) = u by norm_num; ring] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (single_le_sum (f := fun i ↦ ‖W i ω‖ ^ u)
      (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) u) hi₀) (by positivity))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp [Real.zero_rpow huhalf.ne']

private lemma memLp_radProd_sum {ι₀ Ω E : Type*} [Fintype ι₀] [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (radMeas : Measure (ι₀ → Bool)) [IsProbabilityMeasure radMeas]
    (W₀ : ι₀ → Ω → E) {u : ℝ} (hW₀ : ∀ i, MemLp (W₀ i) (ENNReal.ofReal u) μ) :
    MemLp (fun p : (ι₀ → Bool) × Ω ↦ ∑ i : ι₀, (if p.1 i then (1 : ℝ) else -1) • W₀ i p.2)
      (ENNReal.ofReal u) (radMeas.prod μ) := by
  refine memLp_finsetSum_mr fun i _ ↦ ?_
  have hb := (hW₀ i).comp_measurePreserving (measurePreserving_snd (μ := radMeas) (ν := μ))
  have hm : Measurable (fun σ : ι₀ → Bool ↦ if σ i then (1 : ℝ) else -1) :=
    (measurable_of_finite fun b : Bool ↦ if b then (1 : ℝ) else -1).comp (measurable_pi_apply i)
  exact hb.mono ((hm.comp measurable_fst).aestronglyMeasurable.smul hb.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p ↦ by cases p.1 i <;> simp)

private lemma eLpNorm_rad_prod_diff_le {ι₀ E : Type*} [Fintype ι₀]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (radMeas : Measure (ι₀ → Bool)) [IsProbabilityMeasure radMeas]
    (π : Measure (ι₀ → E)) [IsProbabilityMeasure π] {u : ℝ} (hu1 : 1 ≤ u) (hupos : 0 < u)
    (hpi_mem : ∀ i : ι₀, MemLp (fun x : ι₀ → E ↦ x i) (ENNReal.ofReal u) π) :
    Integrable (fun q : (ι₀ → Bool) × ((ι₀ → E) × (ι₀ → E)) ↦
        ‖∑ i : ι₀, (if q.1 i then (1 : ℝ) else -1) • (q.2.1 i - q.2.2 i)‖ ^ u)
        (radMeas.prod (π.prod π)) ∧
      (∫ q : (ι₀ → Bool) × ((ι₀ → E) × (ι₀ → E)),
          ‖∑ i : ι₀, (if q.1 i then (1 : ℝ) else -1) • (q.2.1 i - q.2.2 i)‖ ^ u
          ∂(radMeas.prod (π.prod π))) ^ (1 / u) ≤
        2 * (∫ p : (ι₀ → Bool) × (ι₀ → E),
            ‖∑ i : ι₀, (if p.1 i then (1 : ℝ) else -1) • p.2 i‖ ^ u
            ∂(radMeas.prod π)) ^ (1 / u) := by
  let G₀ : (ι₀ → Bool) × (ι₀ → E) → E :=
    fun p ↦ ∑ i : ι₀, (if p.1 i then (1 : ℝ) else -1) • p.2 i
  have hG₀ := memLp_radProd_sum π radMeas (fun i x ↦ x i) hpi_mem
  let mp₁ := (MeasurePreserving.id radMeas).prod (measurePreserving_fst (μ := π) (ν := π))
  let mp₂ := (MeasurePreserving.id radMeas).prod (measurePreserving_snd (μ := π) (ν := π))
  have hF₁ := hG₀.comp_measurePreserving mp₁; have hF₂ := hG₀.comp_measurePreserving mp₂
  have hae : (G₀ ∘ Prod.map id Prod.fst - G₀ ∘ Prod.map id Prod.snd) =ᵐ[radMeas.prod (π.prod π)]
      fun q : (ι₀ → Bool) × ((ι₀ → E) × (ι₀ → E)) ↦
        ∑ i : ι₀, (if q.1 i then (1 : ℝ) else -1) • (q.2.1 i - q.2.2 i) :=
    Filter.Eventually.of_forall fun ⟨_, _, _⟩ ↦ by
      simp only [Pi.sub_apply, Function.comp_apply, Prod.map_apply, id_eq, G₀,
        ← sum_sub_distrib, ← smul_sub]
  have hsub := (hF₁.sub hF₂).ae_eq hae
  refine ⟨integrable_norm_rpow_mr hupos hsub, ?_⟩
  have hto := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hF₁.eLpNorm_ne_top, hF₂.eLpNorm_ne_top⟩)
    (eLpNorm_sub_le (f := G₀ ∘ Prod.map id Prod.fst) (g := G₀ ∘ Prod.map id Prod.snd)
      (μ := radMeas.prod (π.prod π)) (ENNReal.one_le_ofReal.mpr hu1))
  rwa [ENNReal.toReal_add hF₁.eLpNorm_ne_top hF₂.eLpNorm_ne_top, eLpNorm_congr_ae hae,
    eLpNorm_toReal_eq_rpow_integral hupos hsub,
    eLpNorm_comp_measurePreserving hG₀.aestronglyMeasurable mp₁,
    eLpNorm_comp_measurePreserving hG₀.aestronglyMeasurable mp₂,
    ← two_mul, eLpNorm_toReal_eq_rpow_integral hupos hG₀] at hto

private lemma rpow_integral_sub_mean_le_two_mul_rademacher
    {d ι Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Finset ι} {W : ι → Ω → Matrix d d ℝ} {u : ℝ} (hu1 : 1 ≤ u)
    (hW_ind : iIndepFun W μ) (hW_mem : ∀ i ∈ s, MemLp (W i) (ENNReal.ofReal u) μ)
    (hW_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (W i ω).IsSymm)
    {r : ℝ} (hr2 : 2 ≤ r) (hrd : 2 * Real.log (Fintype.card d) ≤ r) (hur : u ≤ r) :
    (∫ ω, ‖∑ i ∈ s, (W i ω - ∫ ω', W i ω' ∂μ)‖ ^ u ∂μ) ^ (1 / u) ≤
      2 * Real.sqrt (Real.exp 1 * r) *
        (∫ ω, ‖∑ i ∈ s, (W i ω) ^ 2‖ ^ (u / 2) ∂μ) ^ (1 / u) := by
  have hupos : 0 < u := by linarith
  by_cases hs : s = ∅
  · subst hs; simp [Real.zero_rpow hupos.ne', Real.zero_rpow (inv_ne_zero hupos.ne'),
      Real.zero_rpow (by positivity : u / 2 ≠ 0)]
  · let E := Matrix d d ℝ; let ι₀ := ↥s; let W₀ : ι₀ → Ω → E := fun i ω ↦ W i.1 ω
    have hW₀_m (i : ι₀) := (hW_mem i.1 i.2).aestronglyMeasurable.aemeasurable
    let ν : ι₀ → Measure E := fun i ↦ μ.map (W₀ i); let π := Measure.pi ν
    have hνp (i : ι₀) : IsProbabilityMeasure (ν i) :=
      (Measure.isProbabilityMeasure_map_iff (hW₀_m i)).mpr inferInstance
    have hmap : μ.map (fun ω (i : ι₀) ↦ W₀ i ω) = π :=
      (hW_ind.restrict s).map_fun_eq_pi_map hW₀_m
    have hΦ_m := AEMeasurable.of_eval hW₀_m
    have _ := isProbabilityMeasure_boolHalfMeasure
    let radMeas : Measure (ι₀ → Bool) := Measure.pi fun _ ↦ boolHalfMeasure
    let rad : ι₀ → (ι₀ → Bool) → ℝ := fun i σ ↦ if σ i then 1 else -1
    have hrad_ind : iIndepFun rad radMeas := iIndepFun_pi
      (X := fun (_ : ι₀) (b : Bool) ↦ if b then (1 : ℝ) else -1)
      fun _ ↦ (measurable_of_finite _).aemeasurable
    have hrad_m (i : ι₀) : Measurable (rad i) :=
      (measurable_of_finite fun b : Bool ↦ if b then (1 : ℝ) else -1).comp (measurable_pi_apply i)
    have hrad_pm (i : ι₀) : ∀ᵐ σ ∂radMeas, rad i σ = 1 ∨ rad i σ = -1 :=
      Filter.Eventually.of_forall fun σ ↦ by cases h : σ i <;> simp [rad, h]
    have hrad_mean (i : ι₀) : ∫ σ, rad i σ ∂radMeas = 0 :=
      integral_boolHalf_eval 1 (-1) (by norm_num) i
    have hmean_eq (i : ι₀) : ∫ y, y i ∂π = ∫ ω, W₀ i ω ∂μ :=
      (integral_eval (μ := ν) (i := i)).trans (integral_map (hW₀_m i) aestronglyMeasurable_id)
    have hpi_mem (i : ι₀) : MemLp (fun x : ι₀ → E ↦ x i) (ENNReal.ofReal u) π :=
      ((memLp_map_measure_iff aestronglyMeasurable_id (hW₀_m i)).mpr
        (hW_mem i.1 i.2)).comp_measurePreserving (measurePreserving_eval ν i)
    let g : (ι₀ → E) → E := fun x ↦ ∑ i : ι₀, (x i - ∫ y, y i ∂π)
    have hg_m : Measurable (fun x : ι₀ → E ↦ ‖g x‖ ^ u) :=
      (continuous_norm.rpow_const fun _ ↦ Or.inr hupos.le).measurable.comp
        (Finset.measurable_fun_sum univ fun i _ ↦ (measurable_pi_apply i).sub measurable_const)
    have hLHS_eq : ∫ ω, ‖∑ i ∈ s, (W i ω - ∫ ω', W i ω' ∂μ)‖ ^ u ∂μ = ∫ x, ‖g x‖ ^ u ∂π := by
      rw [← hmap, integral_map hΦ_m hg_m.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_); simp only [g, hmean_eq]
      congr 2; exact (Finset.sum_coe_sort s fun i ↦ W i ω - ∫ ω', W i ω' ∂μ).symm
    let H : (ι₀ → E) × (ι₀ → E) → ℝ := fun p ↦ ‖∑ i : ι₀, (p.1 i - p.2 i)‖ ^ u
    have hH_int : Integrable H (π.prod π) := integrable_norm_rpow_mr hupos
      (memLp_finsetSum_mr fun i _ ↦ ((hpi_mem i).comp_measurePreserving measurePreserving_fst).sub
        ((hpi_mem i).comp_measurePreserving measurePreserving_snd))
    have hLHS_le_prod : ∫ x, ‖g x‖ ^ u ∂π ≤ ∫ p, H p ∂(π.prod π) := by
      have hpt (x : ι₀ → E) : ‖g x‖ ^ u ≤ ∫ y, H (x, y) ∂π := by
        have hpi_i (i : ι₀) := (hpi_mem i).integrable (ENNReal.one_le_ofReal.mpr hu1)
        have hgx : g x = ∫ y, ∑ i : ι₀, (x i - y i) ∂π :=
          (sum_congr rfl fun i _ ↦ (by rw [integral_sub (integrable_const (x i)) (hpi_i i),
            integral_const, probReal_univ, one_smul] : ∫ y : ι₀ → E, (x i - y i) ∂π = _).symm
          ).trans (integral_finsetSum univ fun i _ ↦ (integrable_const _).sub (hpi_i i)).symm
        have hmy : MemLp (fun y : ι₀ → E ↦ ∑ i : ι₀, (x i - y i)) (ENNReal.ofReal u) π :=
          memLp_finsetSum_mr fun i _ ↦ (memLp_const _).sub (hpi_mem i)
        have hle := ENNReal.toReal_mono hmy.eLpNorm_ne_top (by
          simpa only [ENNReal.ofReal_one] using eLpNorm_le_eLpNorm_of_exponent_le (μ := π)
            (f := fun y : ι₀ → E ↦ ∑ i : ι₀, (x i - y i)) (ENNReal.ofReal_le_ofReal hu1))
        rw [show (eLpNorm (fun y : ι₀ → E ↦ ∑ i : ι₀, (x i - y i)) 1 π).toReal =
            ∫ y, ‖∑ i : ι₀, (x i - y i)‖ ∂π by
            simpa only [ENNReal.ofReal_one, one_div, inv_one, Real.rpow_one] using
              eLpNorm_toReal_eq_rpow_integral (u := 1) zero_lt_one
                (hmy.mono_exponent (ENNReal.ofReal_le_ofReal hu1)),
          eLpNorm_toReal_eq_rpow_integral hupos hmy] at hle
        exact (Real.rpow_le_rpow (norm_nonneg _)
            (by rw [hgx]; exact norm_integral_le_integral_norm _) hupos.le).trans
          ((Real.rpow_le_rpow (integral_nonneg fun _ ↦ norm_nonneg _) hle hupos.le).trans_eq
            (by rw [← Real.rpow_mul (integral_nonneg fun _ ↦
              Real.rpow_nonneg (norm_nonneg _) _), one_div_mul_cancel hupos.ne', Real.rpow_one]))
      exact (integral_mono_ae (integrable_norm_rpow_mr hupos (memLp_finsetSum_mr fun i _ ↦
        (hpi_mem i).sub (memLp_const _))) hH_int.integral_prod_left
        (Filter.Eventually.of_forall hpt)).trans (integral_prod H hH_int).symm.le
    let swapMap (σ : ι₀ → Bool) : (ι₀ → E) × (ι₀ → E) → (ι₀ → E) × (ι₀ → E) :=
      fun p ↦ (fun i ↦ if σ i then p.1 i else p.2 i, fun i ↦ if σ i then p.2 i else p.1 i)
    have hswap_mp (σ : ι₀ → Bool) : MeasurePreserving (swapMap σ) (π.prod π) (π.prod π) := by
      have hT := measurePreserving_pi (fun i ↦ (ν i).prod (ν i)) (fun i ↦ (ν i).prod (ν i))
        (f := fun i p ↦ if σ i then p else Prod.swap p) fun i ↦ by
          by_cases hσ : σ i <;> simp only [hσ, ↓reduceIte]
          exacts [MeasurePreserving.id _, Measure.measurePreserving_swap]
      convert (measurePreserving_arrowProdEquivProdArrow E E ι₀ ν ν).comp
        (hT.comp (measurePreserving_arrowProdEquivProdArrow E E ι₀ ν ν).symm) using 1
      refine funext fun ⟨x, y⟩ ↦ Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
        (by_cases hσ : σ i <;> simp [swapMap, MeasurableEquiv.arrowProdEquivProdArrow, hσ])
    have hswap_eq (σ : ι₀ → Bool) :
        ∫ p, H p ∂(π.prod π) = ∫ p, ‖∑ i : ι₀, rad i σ • (p.1 i - p.2 i)‖ ^ u ∂(π.prod π) := by
      rw [← (by rw [← integral_map (hswap_mp σ).measurable.aemeasurable (by
          rw [(hswap_mp σ).map_eq]; exact hH_int.aestronglyMeasurable), (hswap_mp σ).map_eq] :
        ∫ p, H (swapMap σ p) ∂(π.prod π) = ∫ p, H p ∂(π.prod π))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_); simp only [H, swapMap]
      congr 2; exact sum_congr rfl fun i _ ↦ by cases hσ : σ i <;> simp [rad, hσ]
    let Q : (ι₀ → Bool) × ((ι₀ → E) × (ι₀ → E)) → ℝ :=
      fun q ↦ ‖∑ i : ι₀, rad i q.1 • (q.2.1 i - q.2.2 i)‖ ^ u
    obtain ⟨hQ_int, htri_lp⟩ := eLpNorm_rad_prod_diff_le radMeas π hu1 hupos hpi_mem
    have hprod_avg : ∫ p, H p ∂(π.prod π) = ∫ q, Q q ∂(radMeas.prod (π.prod π)) := by
      rw [integral_prod Q hQ_int]; nth_rw 1 [← one_smul ℝ (∫ p, H p ∂(π.prod π)),
        ← probReal_univ (μ := radMeas), ← integral_const]
      exact integral_congr_ae (Filter.Eventually.of_forall hswap_eq)
    have hG_int :=
      integrable_norm_rpow_mr hupos (memLp_radProd_sum μ radMeas W₀ fun i ↦ hW_mem i.1 i.2)
    have hradπ_eq_radμ :
        ∫ p : (ι₀ → Bool) × (ι₀ → E), ‖∑ i : ι₀, rad i p.1 • p.2 i‖ ^ u ∂(radMeas.prod π) =
        ∫ ω, ∫ σ, ‖∑ i : ι₀, rad i σ • W i.1 ω‖ ^ u ∂radMeas ∂μ := by
      rw [show radMeas.prod π = (radMeas.prod μ).map (Prod.map id (fun ω (i : ι₀) ↦ W₀ i ω)) by
          rw [← Measure.map_prod_map_of_aemeasurable radMeas μ aemeasurable_id hΦ_m,
            Measure.map_id, hmap],
        integral_map (measurable_id.aemeasurable.prodMap hΦ_m)
          (show Measurable (fun p : (ι₀ → Bool) × (ι₀ → E) ↦ ‖∑ i : ι₀, rad i p.1 • p.2 i‖ ^ u)
            from (continuous_norm.rpow_const fun _ ↦ Or.inr hupos.le).measurable.comp
              (Finset.measurable_fun_sum univ fun i _ ↦ ((hrad_m i).comp measurable_fst).smul
                ((measurable_pi_apply i).comp measurable_snd))).aestronglyMeasurable]
      exact integral_prod_symm _ hG_int
    have hkhin_ae : ∀ᵐ ω ∂μ, ∫ σ, ‖∑ i : ι₀, rad i σ • W i.1 ω‖ ^ u ∂radMeas ≤
        Real.sqrt (Real.exp 1 * r) ^ u * ‖∑ i ∈ s, (W i ω) ^ 2‖ ^ (u / 2) := by
      filter_upwards [(ae_ball_iff s.countable_toSet).mpr hW_symm] with ω hω
      have hp := Real.rpow_le_rpow
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
        (rpow_integral_l2_opNorm_rademacher_sum_le (s := univ) hrad_ind
          (fun i _ ↦ (hrad_m i).aemeasurable) (fun i _ ↦ hrad_pm i) (fun i _ ↦ hrad_mean i)
          (A := fun i : ι₀ ↦ W i.1 ω) (fun i _ ↦ hω i.1 i.2) hr2 hrd hu1 hur) hupos.le
      rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        one_div_mul_cancel hupos.ne', Real.rpow_one,
        Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)] at hp
      refine hp.trans_eq ?_; congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (norm_nonneg _),
        show (1 / 2 : ℝ) * u = u / 2 by ring, ← Finset.sum_coe_sort s fun i ↦ (W i ω) ^ 2]
    calc (∫ ω, ‖∑ i ∈ s, (W i ω - ∫ ω', W i ω' ∂μ)‖ ^ u ∂μ) ^ (1 / u)
        ≤ (∫ q, Q q ∂(radMeas.prod (π.prod π))) ^ (1 / u) := by
            rw [hLHS_eq, ← hprod_avg]
            exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              hLHS_le_prod (by positivity)
      _ ≤ 2 * (∫ ω, ∫ σ, ‖∑ i : ι₀, rad i σ • W i.1 ω‖ ^ u ∂radMeas ∂μ) ^ (1 / u) := by
            simpa only [← hradπ_eq_radμ] using htri_lp
      _ ≤ 2 * Real.sqrt (Real.exp 1 * r) *
            (∫ ω, ‖∑ i ∈ s, (W i ω) ^ 2‖ ^ (u / 2) ∂μ) ^ (1 / u) := by
          rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ zero_le_two
          have hki := (integral_mono_ae hG_int.integral_prod_right
            ((integrable_sum_sq_rpow_half hu1 hW_mem).const_mul _) hkhin_ae).trans_eq
            (integral_const_mul _ _)
          refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
            Real.rpow_nonneg (norm_nonneg _) _) hki (by positivity)).trans_eq ?_
          rw [Real.mul_rpow (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
              (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_mul (Real.sqrt_nonneg _), mul_one_div_cancel hupos.ne', Real.rpow_one]

/-- **Matrix Rosenthal inequality** (`Finset` form on nonempty `s : Finset ι`) for independent
centered a.e.-symmetric `L^q` matrices (`2 ≤ q ≤ r`, `2 * Real.log (Fintype.card d) ≤ r`). -/
theorem rpow_integral_l2_opNorm_sum_le_matrixRosenthal
    {d ι Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ι → Ω → Matrix d d ℝ} {s : Finset ι} (hs : s.Nonempty)
    (hY_ind : iIndepFun Y μ) (hY_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Y i ω).IsSymm)
    (hY_mean : ∀ i ∈ s, ∫ ω, Y i ω ∂μ = 0)
    {q r : ℝ} (hq : 2 ≤ q) (hqr : q ≤ r) (hrd : 2 * Real.log (Fintype.card d) ≤ r)
    (hY_mem : ∀ i ∈ s, MemLp (Y i) (ENNReal.ofReal q) μ) :
    (∫ ω, ‖∑ i ∈ s, Y i ω‖ ^ q ∂μ) ^ (1 / q) ≤
      2 * Real.sqrt (Real.exp 1 * r) * Real.sqrt ‖∑ i ∈ s, ∫ ω, (Y i ω) ^ 2 ∂μ‖ +
      4 * Real.exp 1 * r * (∫ ω, (s.sup' hs (fun i ↦ ‖Y i ω‖)) ^ q ∂μ) ^ (1 / q) := by
  have ⟨hqpos, hq1, hqhalf_1, hqhalf_pos⟩ : 0 < q ∧ 1 ≤ q ∧ 1 ≤ q / 2 ∧ 0 < q / 2 :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  let X : ℝ := (∫ ω, ‖∑ i ∈ s, (Y i ω) ^ 2‖ ^ (q / 2) ∂μ) ^ (1 / q)
  let A : ℝ := Real.sqrt ‖∑ i ∈ s, ∫ ω, (Y i ω) ^ 2 ∂μ‖
  let M : Ω → ℝ := fun ω ↦ s.sup' hs (fun i ↦ ‖Y i ω‖)
  let B : ℝ := (∫ ω, (M ω) ^ q ∂μ) ^ (1 / q); let c : ℝ := Real.sqrt (Real.exp 1 * r)
  have hM_nn (ω : Ω) : 0 ≤ M ω :=
    (norm_nonneg (Y hs.choose ω)).trans (le_sup' (fun i ↦ ‖Y i ω‖) hs.choose_spec)
  have hstep1 : (∫ ω, ‖∑ i ∈ s, Y i ω‖ ^ q ∂μ) ^ (1 / q) ≤ 2 * c * X := by
    simpa only [show ∀ ω, ∑ i ∈ s, (Y i ω - ∫ ω', Y i ω' ∂μ) = ∑ i ∈ s, Y i ω from fun ω ↦
      sum_congr rfl fun i hi ↦ by rw [hY_mean i hi, sub_zero]] using
      rpow_integral_sub_mean_le_two_mul_rademacher hq1 hY_ind hY_mem hY_symm (hq.trans hqr) hrd hqr
  have hYsq_mem (i : ι) (hi : i ∈ s) :
      MemLp (fun ω ↦ (Y i ω) ^ 2) (ENNReal.ofReal (q / 2)) μ := by
    have hm : AEStronglyMeasurable (fun ω ↦ (Y i ω) ^ 2) μ :=
      ((continuous_id.pow 2).measurable.comp_aemeasurable
        (hY_mem i hi).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    refine memLp_of_integrable_norm_rpow_mr hqhalf_pos hm ((integrable_norm_rpow_mr hqpos
      (hY_mem i hi)).mono' ((continuous_norm.rpow_const fun _ ↦
        Or.inr hqhalf_pos.le).measurable.comp_aemeasurable hm.aemeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have h2 := Real.rpow_le_rpow (norm_nonneg _) (norm_pow_le' (Y i ω) (n := 2) zero_lt_two)
      hqhalf_pos.le
    rwa [← Real.rpow_natCast ‖Y i ω‖ 2, ← Real.rpow_mul (norm_nonneg _),
      show (2 : ℕ) * (q / 2) = q by norm_num; ring] at h2
  have hXsq_eq : X ^ 2 = (∫ ω, ‖∑ i ∈ s, (Y i ω) ^ 2‖ ^ (q / 2) ∂μ) ^ (1 / (q / 2)) := by
    simp only [X]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) _), Nat.cast_ofNat]; congr 1; field_simp [hqpos.ne']
  have htri_Xsq : X ^ 2 ≤ A ^ 2 +
      (∫ ω, ‖∑ i ∈ s, ((Y i ω) ^ 2 - ∫ ω', (Y i ω') ^ 2 ∂μ)‖ ^ (q / 2) ∂μ) ^ (1 / (q / 2)) := by
    let S_mat : Matrix d d ℝ := ∑ i ∈ s, ∫ ω, (Y i ω) ^ 2 ∂μ
    let F_cent : Ω → Matrix d d ℝ := fun ω ↦ ∑ i ∈ s, ((Y i ω) ^ 2 - ∫ ω', (Y i ω') ^ 2 ∂μ)
    have hFc : MemLp F_cent (ENNReal.ofReal (q / 2)) μ :=
      memLp_finsetSum_mr fun i hi ↦ (hYsq_mem i hi).sub (memLp_const _)
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨(memLp_const S_mat).eLpNorm_ne_top, hFc.eLpNorm_ne_top⟩)
      ((funext fun ω ↦ by simp [F_cent, S_mat] :
          (fun ω ↦ ∑ i ∈ s, (Y i ω) ^ 2) = (fun _ ↦ S_mat) + F_cent) ▸
        eLpNorm_add_le (f := fun _ : Ω ↦ S_mat) (g := F_cent) (μ := μ)
          (ENNReal.one_le_ofReal.mpr hqhalf_1))
    rw [ENNReal.toReal_add (memLp_const S_mat).eLpNorm_ne_top hFc.eLpNorm_ne_top,
      eLpNorm_toReal_eq_rpow_integral hqhalf_pos (memLp_finsetSum_mr hYsq_mem),
      eLpNorm_toReal_eq_rpow_integral hqhalf_pos hFc, eLpNorm_const S_mat (by simp [hqhalf_pos])
        (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow, mul_one, toReal_eNorm,
      ← Real.sq_sqrt (norm_nonneg S_mat)] at hto
    simpa only [← hXsq_eq, A, S_mat, F_cent] using hto
  have hstep2 : (∫ ω, ‖∑ i ∈ s, ((Y i ω) ^ 2 - ∫ ω', (Y i ω') ^ 2 ∂μ)‖ ^ (q / 2) ∂μ) ^
      (1 / (q / 2)) ≤ 2 * c *
      (∫ ω, ‖∑ i ∈ s, ((Y i ω) ^ 2) ^ 2‖ ^ ((q / 2) / 2) ∂μ) ^ (1 / (q / 2)) :=
    rpow_integral_sub_mean_le_two_mul_rademacher hqhalf_1
      (hY_ind.comp (fun _ M ↦ M ^ 2) fun _ ↦ (continuous_id.pow 2).measurable) hYsq_mem
      (fun i hi ↦ by filter_upwards [hY_symm i hi] with ω hω; exact hω.pow 2)
      (hq.trans hqr) hrd (by linarith)
  have hpow4_le :
      (∫ ω, ‖∑ i ∈ s, ((Y i ω) ^ 2) ^ 2‖ ^ ((q / 2) / 2) ∂μ) ^ (1 / (q / 2)) ≤ B * X := by
    have hM_meas := aemeasurable_sup'_mr hs fun i hi ↦
      continuous_norm.measurable.comp_aemeasurable (hY_mem i hi).aestronglyMeasurable.aemeasurable
    have hMq_int : Integrable (fun ω ↦ (M ω) ^ q) μ :=
      (integrable_finsetSum_mr fun i hi ↦ integrable_norm_rpow_mr hqpos (hY_mem i hi)).mono'
        ((continuous_id.rpow_const fun _ ↦ Or.inr hqpos.le).measurable.comp_aemeasurable
          hM_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
        obtain ⟨i₀, hi₀, hi₀_eq⟩ := exists_mem_eq_sup' hs fun i ↦ ‖Y i ω‖
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hM_nn ω) _)]; dsimp only [M]; rw [hi₀_eq]
        exact single_le_sum (f := fun i ↦ ‖Y i ω‖ ^ q)
          (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) q) hi₀)
    let f : Ω → ℝ := fun ω ↦ (M ω) ^ (q / 2)
    let g : Ω → ℝ := fun ω ↦ ‖∑ i ∈ s, (Y i ω) ^ 2‖ ^ (q / 4)
    have hf2 : MemLp f (ENNReal.ofReal 2) μ := memLp_of_integrable_norm_rpow_mr zero_lt_two
      ((continuous_id.rpow_const fun _ ↦ Or.inr hqhalf_pos.le).measurable.comp_aemeasurable
        hM_meas).aestronglyMeasurable (hMq_int.congr (Filter.Eventually.of_forall fun ω ↦ by
        simp only [f, Real.norm_of_nonneg (Real.rpow_nonneg (hM_nn ω) _),
          ← Real.rpow_mul (hM_nn ω), show q / 2 * (2 : ℝ) = q by ring]))
    have hg2 : MemLp g (ENNReal.ofReal 2) μ := memLp_of_integrable_norm_rpow_mr zero_lt_two
      ((continuous_norm.rpow_const fun _ ↦ Or.inr (by positivity : 0 ≤ q / 4)).measurable
        |>.comp_aemeasurable (Finset.aemeasurable_fun_sum s fun i hi ↦
          (continuous_id.pow 2).measurable.comp_aemeasurable
            (hY_mem i hi).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
      ((integrable_sum_sq_rpow_half hq1 hY_mem).congr (Filter.Eventually.of_forall fun ω ↦ by
        simp only [g, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (norm_nonneg _), show q / 4 * (2 : ℝ) = q / 2 by ring]))
    have hpt4 : ∀ᵐ ω ∂μ, ‖∑ i ∈ s, ((Y i ω) ^ 2) ^ 2‖ ^ ((q / 2) / 2) ≤ f ω * g ω := by
      filter_upwards [(ae_ball_iff s.countable_toSet).mpr hY_symm] with ω hω
      have hdom : ∑ i ∈ s, ((Y i ω) ^ 2) ^ 2 ≤ (M ω) ^ 2 • ∑ i ∈ s, (Y i ω) ^ 2 := by
        rw [smul_sum]; refine sum_le_sum fun i hi ↦ ?_
        rw [show ((Y i ω) ^ 2) ^ 2 = (Y i ω) ^ 4 by rw [← pow_mul]]
        exact (hω i hi).rpow_four_le_sq_smul_sq.trans (smul_le_smul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (le_sup' (fun j ↦ ‖Y j ω‖) hi) 2)
          (posSemidef_sq_of_isSymm_mr (hω i hi)).nonneg)
      have hrp := Real.rpow_le_rpow (norm_nonneg _)
        (((posSemidef_sum_sq_mr fun i hi ↦ (hω i hi).pow 2).norm_le_of_le hdom).trans_eq
          (by rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]))
        (by positivity : 0 ≤ (q / 2) / 2)
      rw [Real.mul_rpow (sq_nonneg _) (norm_nonneg _), ← Real.rpow_natCast (M ω) 2,
        ← Real.rpow_mul (hM_nn ω)] at hrp
      refine hrp.trans_eq ?_; simp only [f, g]; congr 2 <;> ring
    have hfg : Integrable (fun ω ↦ f ω * g ω) μ :=
      (by simpa using hf2 : MemLp f 2 μ).integrable_mul (by simpa using hg2 : MemLp g 2 μ)
    have h4i : Integrable (fun ω ↦ ‖∑ i ∈ s, ((Y i ω) ^ 2) ^ 2‖ ^ ((q / 2) / 2)) μ :=
      hfg.mono' (((continuous_norm.rpow_const fun _ ↦ Or.inr (by positivity : 0 ≤ (q / 2) / 2)
        ).measurable.comp_aemeasurable (Finset.aemeasurable_fun_sum s fun i hi ↦
          (((continuous_id.pow 2).pow 2).measurable.comp_aemeasurable
            (hY_mem i hi).aestronglyMeasurable.aemeasurable))).aestronglyMeasurable)
        (by filter_upwards [hpt4] with ω hω
            rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
    have hle := (integral_mono_ae h4i hfg hpt4).trans (integral_mul_le_Lp_mul_Lq_of_nonneg
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
      (Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hM_nn ω) _)
      (Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _) hf2 hg2)
    rw [show ∫ ω, (f ω) ^ (2 : ℝ) ∂μ = ∫ ω, (M ω) ^ q ∂μ from integral_congr_ae
        (Filter.Eventually.of_forall fun ω ↦ by
          simp only [f, ← Real.rpow_mul (hM_nn ω), show q / 2 * (2 : ℝ) = q by ring]),
      show ∫ ω, (g ω) ^ (2 : ℝ) ∂μ = ∫ ω, ‖∑ i ∈ s, (Y i ω) ^ 2‖ ^ (q / 2) ∂μ from
        integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
          simp only [g, ← Real.rpow_mul (norm_nonneg _),
            show q / 4 * (2 : ℝ) = q / 2 by ring])] at hle
    have hIM : 0 ≤ ∫ ω, (M ω) ^ q ∂μ := integral_nonneg fun _ ↦ Real.rpow_nonneg (hM_nn _) _
    have hIX : 0 ≤ ∫ ω, ‖∑ i ∈ s, (Y i ω) ^ 2‖ ^ (q / 2) ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hle
      (by positivity : 0 ≤ 1 / (q / 2))).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hIM _) (Real.rpow_nonneg hIX _),
      ← Real.rpow_mul hIM, ← Real.rpow_mul hIX]
    simp only [B, X, M]; congr 2 <;> field_simp [hqpos.ne']
  have hX_le : X ≤ A + 2 * c * B := by
    have : 0 ≤ A := Real.sqrt_nonneg _
    have : 0 ≤ 2 * c * B := mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (hM_nn _) _) _)
    have := mul_le_mul_of_nonneg_left hpow4_le (by positivity : 0 ≤ 2 * c)
    by_contra hlt; push Not at hlt; nlinarith
  calc (∫ ω, ‖∑ i ∈ s, Y i ω‖ ^ q ∂μ) ^ (1 / q) ≤ 2 * c * X := hstep1
    _ ≤ 2 * c * (A + 2 * c * B) :=
        mul_le_mul_of_nonneg_left hX_le (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
    _ = 2 * Real.sqrt (Real.exp 1 * r) * Real.sqrt ‖∑ i ∈ s, ∫ ω, (Y i ω) ^ 2 ∂μ‖ +
        4 * Real.exp 1 * r * (∫ ω, (s.sup' hs (fun i ↦ ‖Y i ω‖)) ^ q ∂μ) ^ (1 / q) := by
      have hcsq : c ^ 2 = Real.exp 1 * r :=
        Real.sq_sqrt (mul_pos (Real.exp_pos 1) (by linarith)).le
      simp only [A, B]; linear_combination 4 * B * hcsq

private lemma posSemidef_integral_sq_of_memLp {d Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → Matrix d d ℝ}
    (hZ_mem : MemLp Z (ENNReal.ofReal 2) μ) (hZ_symm : ∀ᵐ ω ∂μ, (Z ω).IsSymm) :
    (∫ ω, (Z ω) ^ 2 ∂μ).PosSemidef := by
  have hZi : Integrable (fun ω ↦ (Z ω) ^ 2) μ :=
    (integrable_norm_rpow_mr zero_lt_two hZ_mem).mono'
      ((continuous_id.pow 2).measurable.comp_aemeasurable
        hZ_mem.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ (norm_pow_le' _ (by omega)).trans_eq (by simp))
  let T : Matrix d d ℝ →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
    { toFun := transpose, map_add' := transpose_add, map_smul' := transpose_smul }
  have hsymm : (∫ ω, (Z ω) ^ 2 ∂μ).IsSymm := by
    change T (∫ ω, (Z ω) ^ 2 ∂μ) = _; rw [← T.integral_comp_comm hZi]
    exact integral_congr_ae (by filter_upwards [hZ_symm] with ω hω; exact hω.pow 2)
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hsymm) fun v ↦ ?_
  let L : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ star v ⬝ᵥ M *ᵥ v
      map_add' := fun _ _ ↦ by simp [add_mulVec, dotProduct_add]
      map_smul' := fun _ _ ↦ by simp [smul_mulVec, dotProduct_smul] }
  change 0 ≤ L (∫ ω, (Z ω) ^ 2 ∂μ); rw [← L.integral_comp_comm hZi]
  exact integral_nonneg_of_ae (by filter_upwards [hZ_symm] with ω hω; exact
    (posSemidef_sq_of_isSymm_mr hω).re_dotProduct_nonneg v)

/-- **Matrix Rosenthal inequality (Lyapunov square-root form)** replacing
`Real.sqrt ‖∑ i ∈ s, ∫ ω, (Y i ω) ^ 2 ∂μ‖` by `‖cfc Real.sqrt (∑ i ∈ s, ∫ ω, (Y i ω) ^ 2 ∂μ)‖`. -/
theorem rpow_integral_l2_opNorm_sum_le_matrixRosenthal_cfc_sqrt
    {d ι Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ι → Ω → Matrix d d ℝ} {s : Finset ι} (hs : s.Nonempty)
    (hY_ind : iIndepFun Y μ) (hY_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Y i ω).IsSymm)
    (hY_mean : ∀ i ∈ s, ∫ ω, Y i ω ∂μ = 0)
    {q r : ℝ} (hq : 2 ≤ q) (hqr : q ≤ r) (hrd : 2 * Real.log (Fintype.card d) ≤ r)
    (hY_mem : ∀ i ∈ s, MemLp (Y i) (ENNReal.ofReal q) μ) :
    (∫ ω, ‖∑ i ∈ s, Y i ω‖ ^ q ∂μ) ^ (1 / q) ≤
      2 * Real.sqrt (Real.exp 1 * r) * ‖cfc Real.sqrt (∑ i ∈ s, ∫ ω, (Y i ω) ^ 2 ∂μ)‖ +
      4 * Real.exp 1 * r * (∫ ω, (s.sup' hs (fun i ↦ ‖Y i ω‖)) ^ q ∂μ) ^ (1 / q) := by
  have hV_psd : (∑ i ∈ s, ∫ ω, (Y i ω) ^ 2 ∂μ).PosSemidef :=
    Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
      fun i hi ↦ posSemidef_integral_sq_of_memLp
        ((hY_mem i hi).mono_exponent (ENNReal.ofReal_le_ofReal hq)) (hY_symm i hi)
  rw [hV_psd.norm_cfc_sqrt_eq_sqrt_norm]
  exact rpow_integral_l2_opNorm_sum_le_matrixRosenthal
    hs hY_ind hY_symm hY_mean hq hqr hrd hY_mem

/-- **Matrix Rosenthal inequality (`Finset` form including `s = ∅`)**. -/
theorem rpow_integral_l2_opNorm_sum_le_matrixRosenthal_of_finset
    {d ι Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ι → Ω → Matrix d d ℝ} {s : Finset ι}
    (hY_ind : iIndepFun Y μ) (hY_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Y i ω).IsSymm)
    (hY_mean : ∀ i ∈ s, ∫ ω, Y i ω ∂μ = 0)
    {q r : ℝ} (hq : 2 ≤ q) (hqr : q ≤ r) (hrd : 2 * Real.log (Fintype.card d) ≤ r)
    (hY_mem : ∀ i ∈ s, MemLp (Y i) (ENNReal.ofReal q) μ) :
    (∫ ω, ‖∑ i ∈ s, Y i ω‖ ^ q ∂μ) ^ (1 / q) ≤
      2 * Real.sqrt (Real.exp 1 * r) * Real.sqrt ‖∑ i ∈ s, ∫ ω, (Y i ω) ^ 2 ∂μ‖ +
      4 * Real.exp 1 * r * (if hs : s.Nonempty then
        (∫ ω, (s.sup' hs (fun i ↦ ‖Y i ω‖)) ^ q ∂μ) ^ (1 / q) else 0) := by
  by_cases hs : s.Nonempty
  · rw [dite_eq_left hs]
    exact rpow_integral_l2_opNorm_sum_le_matrixRosenthal
      hs hY_ind hY_symm hY_mean hq hqr hrd hY_mem
  · rw [dite_eq_right hs, Finset.not_nonempty_iff_eq_empty.mp hs]
    have hqpos : 0 < q := by linarith
    simp [Real.zero_rpow hqpos.ne', Real.zero_rpow (inv_ne_zero hqpos.ne')]

/-- **Matrix Rosenthal inequality (`Fin N` specialization)** for `0 < N`. -/
theorem rpow_integral_l2_opNorm_fin_sum_le_matrixRosenthal
    {d Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N)
    {Y : Fin N → Ω → Matrix d d ℝ}
    (hY_ind : iIndepFun Y μ) (hY_symm : ∀ i, ∀ᵐ ω ∂μ, (Y i ω).IsSymm)
    (hY_mean : ∀ i, ∫ ω, Y i ω ∂μ = 0)
    {q r : ℝ} (hq : 2 ≤ q) (hqr : q ≤ r) (hrd : 2 * Real.log (Fintype.card d) ≤ r)
    (hY_mem : ∀ i, MemLp (Y i) (ENNReal.ofReal q) μ) :
    (∫ ω, ‖∑ i : Fin N, Y i ω‖ ^ q ∂μ) ^ (1 / q) ≤
      2 * Real.sqrt (Real.exp 1 * r) * Real.sqrt ‖∑ i : Fin N, ∫ ω, (Y i ω) ^ 2 ∂μ‖ +
      4 * Real.exp 1 * r *
        (∫ ω, (univ.sup' (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
          (fun i ↦ ‖Y i ω‖)) ^ q ∂μ) ^ (1 / q) :=
  rpow_integral_l2_opNorm_sum_le_matrixRosenthal
    (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) hY_ind (fun i _ ↦ hY_symm i)
    (fun i _ ↦ hY_mean i) hq hqr hrd (fun i _ ↦ hY_mem i)

/-- **Matrix Rosenthal inequality (`Fin N` Lyapunov square-root form)** matching `lyapMatr` for
`0 < N`. -/
theorem rpow_integral_l2_opNorm_fin_sum_le_matrixRosenthal_cfc_sqrt
    {d Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N)
    {Y : Fin N → Ω → Matrix d d ℝ}
    (hY_ind : iIndepFun Y μ) (hY_symm : ∀ i, ∀ᵐ ω ∂μ, (Y i ω).IsSymm)
    (hY_mean : ∀ i, ∫ ω, Y i ω ∂μ = 0)
    {q r : ℝ} (hq : 2 ≤ q) (hqr : q ≤ r) (hrd : 2 * Real.log (Fintype.card d) ≤ r)
    (hY_mem : ∀ i, MemLp (Y i) (ENNReal.ofReal q) μ) :
    (∫ ω, ‖∑ i : Fin N, Y i ω‖ ^ q ∂μ) ^ (1 / q) ≤
      2 * Real.sqrt (Real.exp 1 * r) *
        ‖cfc Real.sqrt (∑ i : Fin N, ∫ ω, (Y i ω) ^ 2 ∂μ)‖ +
      4 * Real.exp 1 * r *
        (∫ ω, (univ.sup' (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
          (fun i ↦ ‖Y i ω‖)) ^ q ∂μ) ^ (1 / q) :=
  rpow_integral_l2_opNorm_sum_le_matrixRosenthal_cfc_sqrt
    (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) hY_ind (fun i _ ↦ hY_symm i)
    (fun i _ ↦ hY_mean i) hq hqr hrd (fun i _ ↦ hY_mem i)

end MatrixRosenthal

/-! ### 4. Concrete Positive and Centering-Sharpness Witnesses -/

section Witnesses

private lemma norm_one_fin_two_mr : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
  rw [← PosDef.one.posSemidef.lambdaMax_eq_norm, lambdaMax_one]

private lemma two_mul_log_card_fin_two_le_two :
    2 * Real.log (Fintype.card (Fin 2)) ≤ (2 : ℝ) := by
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  linarith [(Real.log_lt_iff_lt_exp zero_lt_two).mpr Real.exp_one_gt_two]

/-- Positive `Fin 2` Rademacher witness (`Y i ω = ±I₂`, `q = r = 2`): verifies all Matrix
Rosenthal hypotheses and confirms `L²` norm `√2` and variance norm `√2`. -/
theorem matrixRosenthal_witness_fin_two :
    ∃ (μ : Measure (Fin 2 → Bool)),
      let Y : Fin 2 → (Fin 2 → Bool) → Matrix (Fin 2) (Fin 2) ℝ :=
        fun i ω ↦ if ω i then 1 else -1
      IsProbabilityMeasure μ ∧ iIndepFun Y μ ∧
        (∀ i : Fin 2, ∀ᵐ ω ∂μ, (Y i ω).IsSymm) ∧
        (∀ i : Fin 2, ∫ ω, Y i ω ∂μ = 0) ∧
        (∀ i : Fin 2, MemLp (Y i) (ENNReal.ofReal 2) μ) ∧
        2 * Real.log (Fintype.card (Fin 2)) ≤ (2 : ℝ) ∧
        (∫ ω, ‖∑ i : Fin 2, Y i ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = Real.sqrt 2 ∧
        ‖cfc Real.sqrt (∑ i : Fin 2, ∫ ω, (Y i ω) ^ 2 ∂μ)‖ = Real.sqrt 2 ∧
        (∫ ω, ‖∑ i : Fin 2, Y i ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
          2 * Real.sqrt (Real.exp 1 * 2) *
            ‖cfc Real.sqrt (∑ i : Fin 2, ∫ ω, (Y i ω) ^ 2 ∂μ)‖ +
          4 * Real.exp 1 * 2 *
            (∫ ω, (univ.sup' univ_nonempty (fun i ↦ ‖Y i ω‖)) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  have _ := isProbabilityMeasure_boolHalfMeasure
  let μ : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ boolHalfMeasure
  let Y : Fin 2 → (Fin 2 → Bool) → Matrix (Fin 2) (Fin 2) ℝ := fun i ω ↦ if ω i then 1 else -1
  have hY_ind : iIndepFun Y μ := iIndepFun_pi
    (X := fun (_ : Fin 2) (b : Bool) ↦ if b then (1 : Matrix (Fin 2) (Fin 2) ℝ) else -1)
    fun _ ↦ (measurable_of_finite _).aemeasurable
  have hY_symm (i : Fin 2) : ∀ᵐ ω ∂μ, (Y i ω).IsSymm :=
    Filter.Eventually.of_forall fun ω ↦ by cases h : ω i <;> simp [Y, h, isSymm_one]
  have hY_mean (i : Fin 2) : ∫ ω, Y i ω ∂μ = 0 :=
    integral_boolHalf_eval (1 : Matrix (Fin 2) (Fin 2) ℝ) (-1) (add_neg_cancel _) i
  have hY_mem (i : Fin 2) : MemLp (Y i) (ENNReal.ofReal 2) μ :=
    MemLp.of_bound (measurable_of_finite (Y i)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by cases h : ω i <;> simp [Y, h])
  have hV_eq : ∑ i : Fin 2, ∫ ω, (Y i ω) ^ 2 ∂μ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp_rw [show ∀ i : Fin 2, ∫ ω, (Y i ω) ^ 2 ∂μ = 1 from fun i ↦ by
      simp_rw [show ∀ ω, (Y i ω) ^ 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ) from fun ω ↦ by
        cases h : ω i <;> simp [Y, h], integral_const, probReal_univ, one_smul],
      Fin.sum_univ_two, two_smul]
  have hV_sqrt : ‖cfc Real.sqrt (∑ i : Fin 2, ∫ ω, (Y i ω) ^ 2 ∂μ)‖ = Real.sqrt 2 := by
    rw [(by rw [hV_eq]; exact PosDef.one.posSemidef.smul (by norm_num) :
        (∑ i : Fin 2, ∫ ω, (Y i ω) ^ 2 ∂μ).PosSemidef).norm_cfc_sqrt_eq_sqrt_norm,
      hV_eq, norm_smul, Real.norm_of_nonneg (by norm_num), norm_one_fin_two_mr, mul_one]
  have hlhs_eq : (∫ ω, ‖∑ i : Fin 2, Y i ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = Real.sqrt 2 := by
    have hnorm (c : ℝ) : ‖c • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = |c| := by
      rw [norm_smul, Real.norm_eq_abs, norm_one_fin_two_mr, mul_one]
    have hp (a b : Bool) : ‖∑ i : Fin 2, Y i ((piFinTwoEquiv fun _ ↦ Bool).symm (a, b))‖ =
        if a = b then 2 else 0 := by
      rw [Fin.sum_univ_two]
      simp only [Y, Fin.isValue, piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one]
      cases a <;> cases b <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        add_neg_cancel, neg_add_cancel, norm_zero]
      · rw [show (-1 : Matrix (Fin 2) (Fin 2) ℝ) + -1 = (-2 : ℝ) • 1 by
          rw [neg_smul, two_smul]; abel, hnorm]; norm_num
      · rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) + 1 = (2 : ℝ) • 1 from (two_smul ℝ 1).symm,
          hnorm]; norm_num
    have hint : ∫ ω, ‖∑ i : Fin 2, Y i ω‖ ^ (2 : ℝ) ∂μ = 2 := by
      rw [integral_fintype Integrable.of_finite]
      simp_rw [show ∀ ω : Fin 2 → Bool, μ.real {ω} = (1 / 4 : ℝ) from fun ω ↦ by
          rw [measureReal_def, Measure.pi_singleton]; simp [boolHalfMeasure, ENNReal.toReal_inv]
          norm_num, smul_eq_mul, ← mul_sum,
        ← Equiv.sum_comp (piFinTwoEquiv (fun _ : Fin 2 ↦ Bool)).symm,
        Fintype.sum_prod_type, Fintype.sum_bool, hp]; norm_num
    rw [hint, Real.sqrt_eq_rpow]
  exact ⟨μ, inferInstance, hY_ind, hY_symm, hY_mean, hY_mem, two_mul_log_card_fin_two_le_two,
    hlhs_eq, hV_sqrt, rpow_integral_l2_opNorm_fin_sum_le_matrixRosenthal_cfc_sqrt (by decide)
      hY_ind hY_symm hY_mean le_rfl le_rfl two_mul_log_card_fin_two_le_two hY_mem⟩

/-- Centering-sharpness witness on `Fin 100` (`d = Fin 2`, `q = r = 2`): deterministic constant
matrices `1` satisfy all Matrix Rosenthal hypotheses except `∫ Y i = 0`, yet `84 < 100`. -/
theorem not_matrixRosenthal_without_zero_mean_fin_two :
    let μ : Measure Unit := Measure.dirac ()
    let Y : Fin 100 → Unit → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
    IsProbabilityMeasure μ ∧ iIndepFun Y μ ∧
      (∀ i : Fin 100, ∀ᵐ ω ∂μ, (Y i ω).IsSymm) ∧
      (∀ i : Fin 100, MemLp (Y i) (ENNReal.ofReal 2) μ) ∧
      2 * Real.log (Fintype.card (Fin 2)) ≤ (2 : ℝ) ∧
      ¬ ((∫ ω, ‖∑ i : Fin 100, Y i ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
        2 * Real.sqrt (Real.exp 1 * 2) *
          ‖cfc Real.sqrt (∑ i : Fin 100, ∫ ω, (Y i ω) ^ 2 ∂μ)‖ +
        4 * Real.exp 1 * 2 *
          (∫ ω, (univ.sup' univ_nonempty (fun i ↦ ‖Y i ω‖)) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) := by
  intro μ Y
  have hY_ind : iIndepFun Y μ := by
    rw [iIndepFun_iff]; intro s f _
    by_cases h : ∀ i ∈ s, () ∈ f i
    · have hi : () ∈ ⋂ i ∈ s, f i := mem_iInter₂.mpr h
      simp only [μ, Measure.dirac_apply, Set.indicator_of_mem hi, Pi.one_apply]
      exact (Finset.prod_eq_one fun i hi' ↦ Set.indicator_of_mem (h i hi') _).symm
    · push Not at h; obtain ⟨i₀, hi₀, hi₀'⟩ := h
      have hni : () ∉ ⋂ i ∈ s, f i := fun hm ↦ hi₀' (mem_iInter₂.mp hm i₀ hi₀)
      simp only [μ, Measure.dirac_apply, Set.indicator_of_notMem hni]
      exact (Finset.prod_eq_zero hi₀ (Set.indicator_of_notMem hi₀' (1 : Unit → ℝ≥0∞))).symm
  have h100 : ∑ _ : Fin 100, (1 : Matrix (Fin 2) (Fin 2) ℝ) = (100 : ℝ) • 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]; norm_num
  have hlhs : (∫ ω, ‖∑ i : Fin 100, Y i ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = 100 := by
    simp_rw [Y, h100, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 100),
      norm_one_fin_two_mr, mul_one, integral_const, probReal_univ, one_smul,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 100)]; norm_num
  have hV : ‖cfc Real.sqrt (∑ i : Fin 100, ∫ ω, (Y i ω) ^ 2 ∂μ)‖ = 10 := by
    have hsum : ∑ i : Fin 100, ∫ ω, (Y i ω) ^ 2 ∂μ = (100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      by simpa only [show ∀ i : Fin 100, ∫ ω, (Y i ω) ^ 2 ∂μ = 1 from
        fun _ ↦ by simp [Y, probReal_univ]] using h100
    rw [(by rw [hsum]; exact PosDef.one.posSemidef.smul (by norm_num) :
        (∑ i : Fin 100, ∫ ω, (Y i ω) ^ 2 ∂μ).PosSemidef).norm_cfc_sqrt_eq_sqrt_norm,
      hsum, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 100), norm_one_fin_two_mr,
      mul_one, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hB :
      (∫ ω, (univ.sup' univ_nonempty (fun i ↦ ‖Y i ω‖)) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = 1 := by
    simp_rw [show ∀ ω : Unit, univ.sup' univ_nonempty (fun i : Fin 100 ↦ ‖Y i ω‖) = 1 from
      fun _ ↦ by simp [Y]]; norm_num [probReal_univ]
  have hrhs_lt : 2 * Real.sqrt (Real.exp 1 * 2) *
      ‖cfc Real.sqrt (∑ i : Fin 100, ∫ ω, (Y i ω) ^ 2 ∂μ)‖ + 4 * Real.exp 1 * 2 *
        (∫ ω, (univ.sup' univ_nonempty (fun i ↦ ‖Y i ω‖)) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) < 100 := by
    rw [hV, hB]; have hexp3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hsqrt_le : Real.sqrt (Real.exp 1 * 2) ≤ 3 :=
      (Real.sqrt_le_sqrt (show Real.exp 1 * 2 ≤ 9 by linarith)).trans_eq
        (by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    nlinarith
  exact ⟨inferInstance, hY_ind, fun _ ↦ Filter.Eventually.of_forall fun _ ↦ isSymm_one,
    fun _ ↦ memLp_const _, two_mul_log_card_fin_two_le_two, by linarith⟩

end Witnesses

end Matrix
