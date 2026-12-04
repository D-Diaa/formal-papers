module

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Classical Self-Adjoint Matrix Bernstein Inequalities

For real square matrices `Matrix d d ℝ` equipped with the Euclidean operator norm
`Matrix.Norms.L2Operator` and the Loewner partial order `MatrixOrder`, this module derives Tropp's
(2012) classical self-adjoint Matrix Bernstein inequalities with sharp ambient-dimension prefactors
`Fintype.card d` (one-sided `lambdaMax`) and `2 * Fintype.card d` (two-sided operator norm `‖·‖`),
building directly on `PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic`:

1. **Abstract MGF-to-tail lemma (`Matrix.probReal_lambdaMax_ge_le_of_trace_exp_mgf_card`)**:
   Converts the centered trace-exponential MGF bound
   `∫ ω, (exp (θ • Y ω) - 1).trace ∂μ ≤ (exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) • V) - 1).trace`
   (`0 ≤ θ`, `θ * b < 3`, `V.PosSemidef`) on a nonempty index type `d` directly into the
   ambient-dimension tail bound `μ.real {ω | s ≤ (Y ω).lambdaMax} ≤`
   `(Fintype.card d : ℝ) * exp (-(s ^ 2 / 2) / (‖V‖ + b * s / 3))` for every `0 ≤ s` (without
   requiring `0 < s ∨ V ≠ 0`).
2. **Independent classical Matrix Bernstein inequalities (matrix variance `V`)**:
   - `Matrix.classical_matrix_bernstein_lambdaMax`: one-sided `lambdaMax` bound with prefactor
     `Fintype.card d` via `Matrix.integral_trace_exp_sum_sub_one_le`.
   - `Matrix.classical_matrix_bernstein_norm`: two-sided spectral norm bound with prefactor
     `2 * Fintype.card d`.
   - `Matrix.classical_matrix_bernstein_norm_gt`: strict-threshold `s < ‖∑ i ∈ s_idx, Z i ω‖`
     version (holding for all finite `d`, including empty `d`).
3. **Scalar variance-bound corollaries (`‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ v`)**:
   - `Matrix.classical_matrix_bernstein_lambdaMax_of_norm_sum_sq_le`: one-sided `lambdaMax` bound
     under scalar variance proxy `v`.
   - `Matrix.classical_matrix_bernstein_norm_of_norm_sum_sq_le`: two-sided spectral norm bound
     under scalar variance proxy `v` (`S ≤ ‖S‖ • 1 ≤ v • 1`).
   - `Matrix.classical_matrix_bernstein_norm_gt_of_norm_sum_sq_le`: strict-threshold scalar
     variance version (for all finite `d`).
4. **Non-vacuity and sharpness witnesses**:
   - `Matrix.classical_matrix_bernstein_witness_fin_two`: positive `Fin 2` Rademacher witness
     (`1 / 2` one-sided tail, `1` two-sided tail, `V.intrinsicDim = 2`, and strict ambient vs
     intrinsic prefactor separation `2 * Fintype.card (Fin 2) < 4 * V.intrinsicDim`).
   - `Matrix.not_classical_matrix_bernstein_without_centering_fin_two`: necessity of centering
     `∫ ω, Z i ω ∂μ = 0` on `Fin 2`.
   - `Matrix.not_classical_matrix_bernstein_without_variance_bound_fin_two`: necessity of the
     variance bound `‖∑ i, ∫ (Z i) ^ 2‖ ≤ v` on `Fin 2` (for `v = 1 / 100 > 0`).
   - `Matrix.not_classical_matrix_bernstein_empty`: necessity of `[Nonempty d]` at `s = 0`.

## Main declarations

* `Matrix.probReal_lambdaMax_ge_le_of_trace_exp_mgf_card`
* `Matrix.classical_matrix_bernstein_lambdaMax`, `Matrix.classical_matrix_bernstein_norm`,
  `Matrix.classical_matrix_bernstein_norm_gt`
* `Matrix.classical_matrix_bernstein_lambdaMax_of_norm_sum_sq_le`,
  `Matrix.classical_matrix_bernstein_norm_of_norm_sum_sq_le`,
  `Matrix.classical_matrix_bernstein_norm_gt_of_norm_sum_sq_le`
* `Matrix.classical_matrix_bernstein_witness_fin_two`,
  `Matrix.not_classical_matrix_bernstein_without_centering_fin_two`,
  `Matrix.not_classical_matrix_bernstein_without_variance_bound_fin_two`,
  `Matrix.not_classical_matrix_bernstein_empty`
-/

public section

noncomputable section

open Finset MeasureTheory NormedSpace ProbabilityTheory Set
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Internal Helpers -/

section Helpers

private lemma isSymm_finsetSum_cl {d ι : Type*} {s : Finset ι} {f : ι → Matrix d d ℝ}
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  classical
  induction s using Finset.induction with
  | empty => simp [IsSymm]
  | @insert a s' ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self a s')).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma isSymm_sum_ae_cl {d ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : ι → Ω → Matrix d d ℝ} (s : Finset ι) (hZs : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) :
    ∀ᵐ ω ∂μ, (∑ i ∈ s, Z i ω).IsSymm := by
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZs] with ω hω; exact isSymm_finsetSum_cl hω

private lemma aemeasurable_finsetSum_cl {d ι Ω : Type*} [Finite d] [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ι → Ω → Matrix d d ℝ} (hZm : ∀ i, AEMeasurable (Z i) μ) (s : Finset ι) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, Z i ω) μ := by
  classical
  let _ : Fintype d := Fintype.ofFinite d
  induction s using Finset.induction with
  | empty => exact aemeasurable_const
  | @insert a s' ha ih => simp_rw [sum_insert ha]; exact (hZm a).add ih

private lemma norm_sum_le_ae_cl {d ι Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ι → Ω → Matrix d d ℝ} {b : ℝ} (s : Finset ι)
    (hZb : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) : ∀ᵐ ω ∂μ, ‖∑ i ∈ s, Z i ω‖ ≤ (s.card : ℝ) * b := by
  classical
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZb] with ω hω
  exact (norm_sum_le s fun i ↦ Z i ω).trans ((sum_le_sum fun i hi ↦ hω i hi).trans (by simp))

private lemma isSymm_integral_cl {d Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → Matrix d d ℝ} (hf_int : Integrable f μ)
    (hf_symm : ∀ᵐ ω ∂μ, (f ω).IsSymm) : (∫ ω, f ω ∂μ).IsSymm := by
  let T : Matrix d d ℝ →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
    { toFun := transpose, map_add' := transpose_add, map_smul' := transpose_smul }
  have hT : (∫ ω, f ω ∂μ)ᵀ = ∫ ω, (f ω)ᵀ ∂μ := (T.integral_comp_comm hf_int).symm
  change (∫ ω, f ω ∂μ)ᵀ = ∫ ω, f ω ∂μ; rw [hT]; exact integral_congr_ae hf_symm

private lemma isSymm_sum_integral_sq_cl {d ι Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ι → Ω → Matrix d d ℝ}
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι} {b : ℝ}
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) :
    (∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ).IsSymm := by
  refine isSymm_finsetSum_cl fun i hi ↦ isSymm_integral_cl ?_ ?_
  · refine Integrable.of_bound ((hZ_meas i).pow_const 2).aestronglyMeasurable (b ^ 2) ?_
    filter_upwards [hZ_bdd i hi] with ω hω
    exact (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2)
  · filter_upwards [hZ_symm i hi] with ω hω; rw [sq, IsSymm, transpose_mul, hω.eq]

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma trace_exp_smul_eq_sum_cl {A : Matrix d d ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (exp (c • A)).trace = ∑ i : d, Real.exp (c * hA.eigenvalues i) := by
  have hcA : (c • A).IsHermitian := by rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  rw [← CFC.real_exp_eq_normedSpace_exp hcA.isSelfAdjoint,
    ← cfc_comp_smul c Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint,
    hA.trace_cfc]
  simp

private lemma trace_exp_smul_sub_one_sub_eq_sum_cl {A : Matrix d d ℝ} (hA : A.IsHermitian)
    (θ : ℝ) :
    (exp (θ • A) - 1 - θ • A).trace =
      ∑ i : d, (Real.exp (θ * hA.eigenvalues i) - 1 - θ * hA.eigenvalues i) := by
  rw [trace_sub, trace_sub, trace_exp_smul_eq_sum_cl hA θ, trace_one, trace_smul, smul_eq_mul,
    hA.trace_eq_sum_eigenvalues, show (Fintype.card d : ℝ) = ∑ _i : d, (1 : ℝ) by simp]
  simp only [RCLike.ofReal_real_eq_id, id_eq, mul_sum, ← sum_sub_distrib]

private lemma norm_exp_le_of_symm_cl {A : Matrix d d ℝ} (hA : A.IsSymm) {r : ℝ} (hAr : ‖A‖ ≤ r) :
    ‖exp A‖ ≤ Real.exp r := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  have hH := isHermitian_iff_isSymm.mpr hA
  rw [← CFC.real_exp_eq_normedSpace_exp hH.isSelfAdjoint]
  refine norm_cfc_le (Real.exp_nonneg r) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x)]
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((by
    rw [hH.l2_opNorm_eq_norm_eigenvalues]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i : _ ≤ ‖A‖).trans hAr))

private lemma integrable_trace_exp_smul_cl {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → Matrix d d ℝ} (hYm : AEMeasurable Y μ)
    (hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm) {B : ℝ} (hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ B) {θ : ℝ}
    (hθ : 0 ≤ θ) : Integrable (fun ω ↦ (exp (θ • Y ω)).trace) μ := by
  have hc_tr : Continuous (Matrix.trace : Matrix d d ℝ → ℝ) := by
    change Continuous fun M : Matrix d d ℝ ↦ ∑ i : d, M i i; fun_prop
  have hc_exp : Continuous (exp : Matrix d d ℝ → Matrix d d ℝ) := by
    let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
    let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
    exact NormedSpace.exp_continuous
  have hc : Continuous fun M : Matrix d d ℝ ↦ (exp (θ • M)).trace :=
    hc_tr.comp (hc_exp.comp (continuous_const_smul θ))
  refine Integrable.of_bound (hc.measurable.comp_aemeasurable hYm).aestronglyMeasurable
    ((Fintype.card d : ℝ) * Real.exp (θ * B)) ?_
  filter_upwards [hYs, hYb] with ω hs hb
  refine (norm_trace_le_card_mul_l2_opNorm _).trans (mul_le_mul_of_nonneg_left
    (norm_exp_le_of_symm_cl (hs.smul θ) ?_) (Nat.cast_nonneg _))
  simpa only [norm_smul, Real.norm_of_nonneg hθ] using mul_le_mul_of_nonneg_left hb hθ

private lemma exp_mul_le_trace_exp_of_lambdaMax_ge_cl [Nonempty d] {A : Matrix d d ℝ}
    (hA : A.IsHermitian) {θ s : ℝ} (hθ : 0 ≤ θ) (hs : s ≤ A.lambdaMax) :
    Real.exp (θ * s) ≤ (exp (θ • A)).trace := by
  obtain ⟨i₀, hi₀⟩ := hA.exists_eigenvalues_eq_lambdaMax
  rw [trace_exp_smul_eq_sum_cl hA θ]
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hi₀ ▸ hs) hθ)).trans
    (single_le_sum (f := fun i : d ↦ Real.exp (θ * hA.eigenvalues i))
      (fun i _ ↦ (Real.exp_pos _).le) (mem_univ i₀))

private lemma exp_sub_one_sub_le_trace_of_lambdaMax_ge_cl [Nonempty d] {A : Matrix d d ℝ}
    (hA : A.IsHermitian) {θ s : ℝ} (hθ : 0 ≤ θ) (hs : 0 < s) (hlam : s ≤ A.lambdaMax) :
    Real.exp (θ * s) - 1 - θ * s ≤ (exp (θ • A) - 1 - θ • A).trace := by
  obtain ⟨i₀, hi₀⟩ := hA.exists_eigenvalues_eq_lambdaMax
  rw [trace_exp_smul_sub_one_sub_eq_sum_cl hA θ]
  have h1 : Real.exp (θ * hA.eigenvalues i₀) =
      Real.exp (θ * s) * Real.exp (θ * hA.eigenvalues i₀ - θ * s) := by
    rw [← Real.exp_add, add_sub_cancel]
  exact (by nlinarith [Real.add_one_le_exp (θ * hA.eigenvalues i₀ - θ * s),
      Real.one_le_exp (mul_nonneg hθ hs.le),
      sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hi₀ ▸ hlam) hθ)] :
      Real.exp (θ * s) - 1 - θ * s ≤
        Real.exp (θ * hA.eigenvalues i₀) - 1 - θ * hA.eigenvalues i₀).trans
    (single_le_sum (f := fun i ↦ Real.exp (θ * hA.eigenvalues i) - 1 - θ * hA.eigenvalues i)
      (fun i _ ↦ by linarith [Real.add_one_le_exp (θ * hA.eigenvalues i)]) (mem_univ i₀))

private lemma measureReal_norm_ge_le_add_lambdaMax_cl {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → Matrix d d ℝ}
    (hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm) (s : ℝ) :
    μ.real {ω | s ≤ ‖Y ω‖} ≤
      μ.real {ω | s ≤ (Y ω).lambdaMax} + μ.real {ω | s ≤ (-Y ω).lambdaMax} := by
  have hsub : {ω | s ≤ ‖Y ω‖} ⊆
      ({ω | s ≤ (Y ω).lambdaMax} ∪ {ω | s ≤ (-Y ω).lambdaMax}) ∪ {ω | ¬ (Y ω).IsSymm} := fun ω hω ↦
    if hsy : (Y ω).IsSymm then Or.inl (by
      dsimp only [Set.mem_ofPred_eq] at hω
      rwa [hsy.l2_opNorm_eq_max_lambdaMax, le_max_iff] at hω)
    else Or.inr hsy
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((by simp [Measure.real, ae_iff.mp hYs] : _ = _).trans_le (measureReal_union_le _ _)))

end Helpers

/-! ### 2. Abstract Centered-MGF to Ambient-Dimension Tail Lemma -/

section AbstractTail

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

/-- **Abstract centered-MGF to ambient-dimension one-sided tail lemma**: if `d` is nonempty and
centered bounded symmetric `Y` satisfies the matrix trace-exponential MGF bound
`∫ (exp (θ • Y) - 1).trace ≤ (exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) • V) - 1).trace` for all
`θ ≥ 0` with `θ * b < 3`, then for every `s ≥ 0` (including `(V = 0, s = 0)`),
`μ.real {ω | s ≤ (Y ω).lambdaMax} ≤ (Fintype.card d : ℝ) * exp (-(s ^ 2 / 2) / (‖V‖ + b * s / 3))`.
-/
theorem probReal_lambdaMax_ge_le_of_trace_exp_mgf_card {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → Matrix d d ℝ}
    (hYm : AEMeasurable Y μ) (hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm)
    {B : ℝ} (hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ B) (hYmean : ∫ ω, Y ω ∂μ = 0)
    {b : ℝ} (hb : 0 ≤ b) {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hmgf : ∀ θ : ℝ, 0 ≤ θ → θ * b < 3 →
      ∫ ω, (exp (θ • Y ω) - 1).trace ∂μ ≤
        (exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) • V) - 1).trace)
    {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | s ≤ (Y ω).lambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-(s ^ 2 / 2) / (‖V‖ + b * s / 3)) := by
  have hY_int : Integrable Y μ := Integrable.of_bound hYm.aestronglyMeasurable B hYb
  have hnull : μ.real {ω | ¬ (Y ω).IsSymm} = 0 := by simp [Measure.real, ae_iff.mp hYs]
  by_cases hV0 : V = 0
  · subst hV0
    rcases hs.eq_or_lt with rfl | hspos
    · have hcard : (1 : ℝ) ≤ (Fintype.card d : ℝ) := by exact_mod_cast Fintype.card_pos (α := d)
      simpa only [zero_pow (by decide : 2 ≠ 0), zero_div, neg_zero, norm_zero, mul_zero, add_zero,
        Real.exp_zero, mul_one] using (measureReal_le_one (μ := μ)).trans hcard
    · set θ : ℝ := 1 / (b + 1)
      have hθ_pos : 0 < θ := by positivity
      have hθb : θ * b < 3 := by
        have hlt : b / (b + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        rw [show θ * b = b / (b + 1) by simp [θ, div_eq_mul_inv, mul_comm]]
        linarith
      have hexp_int := integrable_trace_exp_smul_cl hYm hYs hYb hθ_pos.le
      let trCLM : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
        { toFun := Matrix.trace, map_add' := trace_add, map_smul' := fun _ _ ↦ by simp }
      have htrY : Integrable (fun ω ↦ (θ • Y ω).trace) μ := trCLM.integrable_comp (hY_int.smul θ)
      have h1_int : Integrable (fun ω ↦ (exp (θ • Y ω) - 1).trace) μ :=
        (hexp_int.sub (integrable_const (1 : Matrix d d ℝ).trace)).congr
          (Filter.Eventually.of_forall fun _ ↦ (trace_sub _ _).symm)
      let f : Ω → ℝ := fun ω ↦ (exp (θ • Y ω) - 1 - θ • Y ω).trace
      set ε : ℝ := Real.exp (θ * s) - 1 - θ * s
      have hsub : {ω | s ≤ (Y ω).lambdaMax} ⊆ {ω | ε ≤ f ω} ∪ {ω | ¬ (Y ω).IsSymm} := fun ω hω ↦
        if hsy : (Y ω).IsSymm then Or.inl (exp_sub_one_sub_le_trace_of_lambdaMax_ge_cl
          (isHermitian_iff_isSymm.mpr hsy) hθ_pos.le hspos hω)
        else Or.inr hsy
      have hmarkov : ε * μ.real {ω | s ≤ (Y ω).lambdaMax} ≤ 0 := by
        calc ε * μ.real {ω | s ≤ (Y ω).lambdaMax}
            ≤ ε * μ.real {ω | ε ≤ f ω} := mul_le_mul_of_nonneg_left
                ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq
                  (by rw [hnull, add_zero]))) (by linarith [Real.add_one_le_exp (θ * s)])
          _ ≤ ∫ ω, f ω ∂μ := mul_meas_ge_le_integral_of_nonneg (by
                filter_upwards [hYs] with ω hω
                change 0 ≤ (exp (θ • Y ω) - 1 - θ • Y ω).trace
                rw [trace_exp_smul_sub_one_sub_eq_sum_cl (isHermitian_iff_isSymm.mpr hω) θ]
                exact sum_nonneg fun i _ ↦ by
                  linarith [Real.add_one_le_exp
                    (θ * (isHermitian_iff_isSymm.mpr hω).eigenvalues i)])
                ((h1_int.sub htrY).congr (Filter.Eventually.of_forall fun _ ↦ (trace_sub _ _).symm))
                ε
          _ = ∫ ω, (exp (θ • Y ω) - 1).trace ∂μ := by
                have htr0 := trCLM.integral_comp_comm (hY_int.smul θ)
                change ∫ ω, (θ • Y ω).trace ∂μ = (∫ ω, θ • Y ω ∂μ).trace at htr0
                rw [show f = fun ω ↦ (exp (θ • Y ω) - 1).trace - (θ • Y ω).trace from
                  funext fun _ ↦ trace_sub _ _, integral_sub h1_int htrY, htr0, integral_smul,
                  hYmean, smul_zero, trace_zero, sub_zero]
          _ ≤ (exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) • (0 : Matrix d d ℝ)) - 1).trace :=
                hmgf θ hθ_pos.le hθb
          _ = 0 := by simp [exp_zero]
      have hε_pos : 0 < ε := by linarith [Real.add_one_lt_exp (ne_of_gt (mul_pos hθ_pos hspos))]
      have hzero : μ.real {ω | s ≤ (Y ω).lambdaMax} = 0 := le_antisymm
        (nonpos_of_mul_nonpos_right hmarkov hε_pos) measureReal_nonneg
      rw [hzero]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)
  · have hVn : 0 < ‖V‖ := norm_pos_iff.mpr hV0
    set denom : ℝ := ‖V‖ + b * s / 3
    have hdp : 0 < denom := by positivity
    set θ : ℝ := s / denom
    have hθ : 0 ≤ θ := div_nonneg hs hdp.le
    have hθb : θ * b < 3 := by
      rw [show θ * b = s * b / denom by simp [θ, div_mul_eq_mul_div], div_lt_iff₀ hdp]
      simp only [denom]; linarith
    set g : ℝ := θ ^ 2 / (2 * (1 - θ * b / 3))
    have hg : 0 ≤ g := div_nonneg (sq_nonneg θ) (by linarith)
    have hexp_int := integrable_trace_exp_smul_cl hYm hYs hYb hθ
    have hsub : {ω | s ≤ (Y ω).lambdaMax} ⊆
        {ω | Real.exp (θ * s) ≤ (exp (θ • Y ω)).trace} ∪ {ω | ¬ (Y ω).IsSymm} := fun ω hω ↦
      if hsy : (Y ω).IsSymm then Or.inl (exp_mul_le_trace_exp_of_lambdaMax_ge_cl
        (isHermitian_iff_isSymm.mpr hsy) hθ hω)
      else Or.inr hsy
    have hmarkov : Real.exp (θ * s) * μ.real {ω | s ≤ (Y ω).lambdaMax} ≤
        ∫ ω, (exp (θ • Y ω)).trace ∂μ := by
      refine (mul_le_mul_of_nonneg_left ((measureReal_mono hsub).trans
        ((measureReal_union_le _ _).trans_eq (by rw [hnull, add_zero])))
        (Real.exp_pos _).le).trans ?_
      refine mul_meas_ge_le_integral_of_nonneg (by
        filter_upwards [hYs] with ω hω
        change 0 ≤ (exp (θ • Y ω)).trace
        rw [trace_exp_smul_eq_sum_cl (isHermitian_iff_isSymm.mpr hω) θ]
        exact sum_nonneg fun i _ ↦ (Real.exp_pos _).le) hexp_int (Real.exp (θ * s))
    have hlhs_eq : ∫ ω, (exp (θ • Y ω) - 1).trace ∂μ =
        (∫ ω, (exp (θ • Y ω)).trace ∂μ) - (1 : Matrix d d ℝ).trace := by
      simp_rw [trace_sub]
      rw [integral_sub hexp_int (integrable_const _), integral_const, probReal_univ, one_smul]
    have hrhs_le : (exp (g • V) - 1).trace ≤
        (Fintype.card d : ℝ) * (Real.exp (g * ‖V‖) - 1) :=
      (hV.trace_exp_smul_sub_one_le g).trans (mul_le_mul_of_nonneg_right hV.intrinsicDim_le_card
        (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hg (norm_nonneg V)))))
    have htr_one : (1 : Matrix d d ℝ).trace = (Fintype.card d : ℝ) := by
      simp [Matrix.trace]
    have hmgf_add : ∫ ω, (exp (θ • Y ω)).trace ∂μ ≤
        (Fintype.card d : ℝ) * Real.exp (g * ‖V‖) := by
      have h := hmgf θ hθ hθb
      rw [hlhs_eq] at h
      have h2 := h.trans hrhs_le
      linarith [htr_one]
    have hdiv := (le_div_iff₀' (Real.exp_pos (θ * s))).mpr (hmarkov.trans hmgf_add)
    refine hdiv.trans_eq ?_
    rw [mul_div_assoc, ← Real.exp_sub]
    congr 2
    have h1sub : 1 - θ * b / 3 = ‖V‖ / denom := by
      simp only [θ, denom]; field_simp [hdp.ne']; ring
    have hgV : g * ‖V‖ = (s ^ 2 / 2) / denom := by
      simp only [g, h1sub, θ]; field_simp [hdp.ne', hVn.ne']
    have hθs : θ * s = s ^ 2 / denom := by simp only [θ]; ring
    rw [hgV, hθs, neg_div]
    ring

end AbstractTail

/-! ### 3. Classical Independent Matrix Bernstein Inequalities -/

section IndependentTail

variable {d ι Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {Z : ι → Ω → Matrix d d ℝ}

/-- **Classical self-adjoint Matrix Bernstein inequality (one-sided `lambdaMax`)** on nonempty
`d`, for independent centered bounded symmetric random matrices `Z i` (`i ∈ s_idx`) with
`∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V` and `V.PosSemidef`, with sharp ambient prefactor
`Fintype.card d`. -/
theorem classical_matrix_bernstein_lambdaMax [Nonempty d] (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | s ≤ (∑ i ∈ s_idx, Z i ω).lambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-(s ^ 2 / 2) / (‖V‖ + b * s / 3)) :=
  probReal_lambdaMax_ge_le_of_trace_exp_mgf_card (aemeasurable_finsetSum_cl hZ_meas s_idx)
    (isSymm_sum_ae_cl s_idx hZ_symm) (norm_sum_le_ae_cl s_idx hZ_bdd) (by
      rw [integral_finsetSum s_idx fun i hi ↦
        Integrable.of_bound (hZ_meas i).aestronglyMeasurable b (hZ_bdd i hi)]
      exact sum_eq_zero hZ_mean) hb hV
    (fun _ hθ hθb ↦ integral_trace_exp_sum_sub_one_le hZ_ind hZ_meas
      hZ_symm hZ_mean hZ_bdd hV_le hθ hθb) hs

/-- **Classical self-adjoint Matrix Bernstein inequality (two-sided operator norm)** on nonempty
`d`, for independent centered bounded symmetric random matrices `Z i` (`i ∈ s_idx`), with sharp
ambient prefactor `2 * Fintype.card d`. -/
theorem classical_matrix_bernstein_norm [Nonempty d] (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(s ^ 2 / 2) / (‖V‖ + b * s / 3)) := by
  have hpos := classical_matrix_bernstein_lambdaMax hZ_ind hZ_meas hb hZ_symm hZ_mean hZ_bdd
    hV hV_le hs
  have hneg := classical_matrix_bernstein_lambdaMax (Z := fun i ω ↦ -Z i ω)
    (hZ_ind.comp (fun _ M ↦ -M) (fun _ ↦ measurable_neg)) (fun i ↦ (hZ_meas i).neg) hb
    (fun i hi ↦ by filter_upwards [hZ_symm i hi] with ω hω; exact hω.neg)
    (fun i hi ↦ by rw [integral_neg, hZ_mean i hi, neg_zero])
    (fun i hi ↦ by filter_upwards [hZ_bdd i hi] with ω hω; simpa only [norm_neg] using hω)
    hV (by simpa only [neg_sq] using hV_le) hs
  have hunion := measureReal_norm_ge_le_add_lambdaMax_cl (μ := μ) (isSymm_sum_ae_cl s_idx hZ_symm) s
  rw [show {ω | s ≤ (-(∑ i ∈ s_idx, Z i ω)).lambdaMax} =
      {ω | s ≤ (∑ i ∈ s_idx, -Z i ω).lambdaMax} by ext ω; simp [sum_neg_distrib]] at hunion
  linarith

/-- **Classical self-adjoint Matrix Bernstein inequality (strict two-sided operator norm)** for all
finite `d` (including empty `d`), obtained by monotonicity from
`Matrix.classical_matrix_bernstein_norm`. -/
theorem classical_matrix_bernstein_norm_gt (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | s < ‖∑ i ∈ s_idx, Z i ω‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(s ^ 2 / 2) / (‖V‖ + b * s / 3)) := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    exact (measureReal_mono fun _ hω ↦ mem_ofPred_eq.mpr (le_of_lt (mem_ofPred_eq.mp hω))).trans
      (classical_matrix_bernstein_norm hZ_ind hZ_meas hb hZ_symm hZ_mean hZ_bdd hV hV_le hs)
  · have : IsEmpty d := not_nonempty_iff.mp hd
    have hempty : {ω : Ω | s < ‖∑ i ∈ s_idx, Z i ω‖} = ∅ := by
      ext ω
      have h0 : ∑ i ∈ s_idx, Z i ω = 0 := Subsingleton.elim _ _
      simp [h0, not_lt.mpr hs]
    rw [hempty, measureReal_empty, Fintype.card_eq_zero]
    simp

private lemma sum_integral_sq_le_smul_one_cl [Nonempty d] (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s_idx : Finset ι} {b : ℝ} (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {v : ℝ}
    (hV_norm : ‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ v) :
    ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ v • (1 : Matrix d d ℝ) := by
  have hS := isSymm_sum_integral_sq_cl hZ_meas hZ_symm hZ_bdd
  exact (hS.lambdaMax_le_iff_le_smul_one v).mp (hS.lambdaMax_le_norm.trans hV_norm)

private lemma norm_smul_one_eq_cl [Nonempty d] {v : ℝ} (hv : 0 ≤ v) :
    ‖v • (1 : Matrix d d ℝ)‖ = v := by
  rw [norm_smul, Real.norm_of_nonneg hv, ← PosDef.one.posSemidef.lambdaMax_eq_norm, lambdaMax_one,
    mul_one]

/-- **Scalar-variance classical Matrix Bernstein inequality (one-sided `lambdaMax`)** on nonempty
`d`: if `0 ≤ v` and `‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ v`, then
`μ.real {ω | s ≤ (∑ i ∈ s_idx, Z i ω).lambdaMax}` is at most
`(Fintype.card d : ℝ) * exp (-(s ^ 2 / 2) / (v + b * s / 3))`. -/
theorem classical_matrix_bernstein_lambdaMax_of_norm_sum_sq_le [Nonempty d] (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {v : ℝ} (hv : 0 ≤ v)
    (hV_norm : ‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ v) {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | s ≤ (∑ i ∈ s_idx, Z i ω).lambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-(s ^ 2 / 2) / (v + b * s / 3)) := by
  have hle := sum_integral_sq_le_smul_one_cl hZ_meas hZ_symm hZ_bdd hV_norm
  have h := classical_matrix_bernstein_lambdaMax hZ_ind hZ_meas hb hZ_symm hZ_mean hZ_bdd
    (PosDef.one.posSemidef.smul hv) hle hs
  rwa [norm_smul_one_eq_cl hv] at h

/-- **Scalar-variance classical Matrix Bernstein inequality (two-sided operator norm)** on nonempty
`d`: if `0 ≤ v` and `‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ v`, then
`μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖}` is at most
`2 * (Fintype.card d : ℝ) * exp (-(s ^ 2 / 2) / (v + b * s / 3))`. -/
theorem classical_matrix_bernstein_norm_of_norm_sum_sq_le [Nonempty d] (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {v : ℝ} (hv : 0 ≤ v)
    (hV_norm : ‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ v) {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(s ^ 2 / 2) / (v + b * s / 3)) := by
  have hle := sum_integral_sq_le_smul_one_cl hZ_meas hZ_symm hZ_bdd hV_norm
  have h := classical_matrix_bernstein_norm hZ_ind hZ_meas hb hZ_symm hZ_mean hZ_bdd
    (PosDef.one.posSemidef.smul hv) hle hs
  rwa [norm_smul_one_eq_cl hv] at h

/-- **Scalar-variance classical Matrix Bernstein inequality (strict two-sided operator norm)** for
all finite `d` (including empty `d`). -/
theorem classical_matrix_bernstein_norm_gt_of_norm_sum_sq_le (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {v : ℝ} (hv : 0 ≤ v)
    (hV_norm : ‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ v) {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | s < ‖∑ i ∈ s_idx, Z i ω‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(s ^ 2 / 2) / (v + b * s / 3)) := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    exact (measureReal_mono fun _ hω ↦ mem_ofPred_eq.mpr (le_of_lt (mem_ofPred_eq.mp hω))).trans
      (classical_matrix_bernstein_norm_of_norm_sum_sq_le hZ_ind hZ_meas hb hZ_symm hZ_mean hZ_bdd
        hv hV_norm hs)
  · have : IsEmpty d := not_nonempty_iff.mp hd
    have hempty : {ω : Ω | s < ‖∑ i ∈ s_idx, Z i ω‖} = ∅ := by
      ext ω
      have h0 : ∑ i ∈ s_idx, Z i ω = 0 := Subsingleton.elim _ _
      simp [h0, not_lt.mpr hs]
    rw [hempty, measureReal_empty, Fintype.card_eq_zero]
    simp

end IndependentTail

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma prob_fin2_uniform_cl :
    IsProbabilityMeasure (((2 : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin 2))) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat, ENat.toENNReal_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma iIndepFun_fin1_cl {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Fin 1 → Ω → β) : iIndepFun X μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _
  rcases Finset.eq_empty_or_nonempty s with rfl | ⟨i, hi⟩
  · simp
  · have hs : s = {i} := by
      ext j; simp only [Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim j i, fun h ↦ h ▸ hi⟩
    subst hs; simp

private lemma iIndepFun_const_cl {ι Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (c : ι → β) :
    iIndepFun (fun i (_ : Ω) ↦ c i) μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _
  by_cases hmem : ∀ i ∈ s, c i ∈ t i
  · have hlhs : (⋂ i ∈ s, (fun _ : Ω ↦ c i) ⁻¹' t i) = Set.univ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
      exact hmem
    have hrhs : ∀ i ∈ s, μ ((fun _ : Ω ↦ c i) ⁻¹' t i) = 1 := fun i hi ↦ by
      rw [show (fun _ : Ω ↦ c i) ⁻¹' t i = Set.univ by
        ext ω; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; exact hmem i hi, measure_univ]
    rw [hlhs, measure_univ, Finset.prod_eq_one hrhs]
  · push Not at hmem
    obtain ⟨i₀, hi₀, hnot⟩ := hmem
    have hlhs : (⋂ i ∈ s, (fun _ : Ω ↦ c i) ⁻¹' t i) = ∅ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro h; exact hnot (h i₀ hi₀)
    have hi₀_empty : (fun _ : Ω ↦ c i₀) ⁻¹' t i₀ = ∅ := by ext ω; simp [hnot]
    rw [hlhs, measure_empty, eq_comm]
    exact Finset.prod_eq_zero hi₀ (by rw [hi₀_empty, measure_empty])

private lemma rademacher_fin2_props :
    let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
    let Z : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ω ↦ if ω = 0 then 1 else -1
    IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧ (∀ i, AEMeasurable (Z i) μ) ∧
      (∀ i, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) ∧ (∀ i, ∫ ω, Z i ω ∂μ = 0) ∧
      (∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (1 : ℝ)) ∧
      (∑ i : Fin 1, ∫ ω, (Z i ω) ^ 2 ∂μ = (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      μ.real {ω : Fin 2 | 1 ≤ (∑ i : Fin 1, Z i ω).lambdaMax} = 1 / 2 ∧
      μ.real {ω : Fin 2 | 1 ≤ ‖∑ i : Fin 1, Z i ω‖} = 1 := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  let Z : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ω ↦ if ω = 0 then 1 else -1
  have hμ_prob : IsProbabilityMeasure μ := prob_fin2_uniform_cl
  have hZ_ind : iIndepFun Z μ := iIndepFun_fin1_cl Z
  have hZ_meas : ∀ i, AEMeasurable (Z i) μ := fun i ↦ (measurable_of_finite (Z i)).aemeasurable
  have hZ_symm : ∀ i, ∀ᵐ ω ∂μ, (Z i ω).IsSymm := fun _ ↦
    Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [Z]; split_ifs
      · exact isSymm_one
      · exact isSymm_one.neg
  have hZ_mean : ∀ i, ∫ ω, Z i ω ∂μ = 0 := fun _ ↦ by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
    simp [μ, Z, Measure.real]
  have hZ_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (1 : ℝ) := fun _ ↦
    Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [Z]; split_ifs
      · exact l2_opNorm_one_le
      · rw [norm_neg]; exact l2_opNorm_one_le
  have hZ_sq : ∑ i : Fin 1, ∫ ω, (Z i ω) ^ 2 ∂μ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Finset.univ_unique, Fin.default_eq_zero, sum_singleton,
      integral_fintype Integrable.of_finite, Fin.sum_univ_two]
    have h1 : ∀ ω : Fin 2, (Z 0 ω) ^ 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun ω ↦ by
      dsimp only [Z]; split_ifs <;> simp
    simp only [h1, Measure.real]
    rw [← add_smul]
    simp [μ]
    norm_num
  have hlam_neg : (-1 : Matrix (Fin 2) (Fin 2) ℝ).lambdaMax ≤ -1 :=
    (isSymm_one.neg.lambdaMax_le_iff_le_smul_one (-1)).mpr (by simp)
  have hprob_lam : μ.real {ω : Fin 2 | 1 ≤ (∑ i : Fin 1, Z i ω).lambdaMax} = 1 / 2 := by
    have hset : {ω : Fin 2 | 1 ≤ (∑ i : Fin 1, Z i ω).lambdaMax} = {0} := by
      ext ω; rw [mem_ofPred_eq, mem_singleton_iff]
      fin_cases ω
      · simp [Z]
      · change 1 ≤ (∑ i : Fin 1, Z i 1).lambdaMax ↔ (1 : Fin 2) = 0
        have hsum1 : ∑ i : Fin 1, Z i 1 = -1 := by simp [Z]
        rw [hsum1]
        exact ⟨fun h ↦ absurd h (by linarith), fun h ↦ absurd h (by decide)⟩
    rw [hset, Measure.real]; simp [μ]
  have hnorm_one : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    rw [← PosDef.one.posSemidef.lambdaMax_eq_norm, lambdaMax_one]
  have hprob_norm : μ.real {ω : Fin 2 | 1 ≤ ‖∑ i : Fin 1, Z i ω‖} = 1 := by
    have hset : {ω : Fin 2 | 1 ≤ ‖∑ i : Fin 1, Z i ω‖} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Finset.univ_unique,
        Fin.default_eq_zero, sum_singleton, Z]
      split_ifs <;> simp [hnorm_one]
    rw [hset, probReal_univ]
  exact ⟨hμ_prob, hZ_ind, hZ_meas, hZ_symm, hZ_mean, hZ_bdd, hZ_sq, hprob_lam, hprob_norm⟩

/-- **Positive `Fin 2` Rademacher witness**: under uniform `μ` on `Fin 2` with `Z 0 = ![1, -1]`
and `V = 1`, verifies non-vacuity of `classical_matrix_bernstein_lambdaMax` (tail `1 / 2`) and
`classical_matrix_bernstein_norm` (tail `1`), `V.intrinsicDim = 2`, and the strict prefactor gap
`2 * Fintype.card (Fin 2) < 4 * V.intrinsicDim` (`4 < 8`) relative to the intrinsic-dimension
Matrix Bernstein bound. -/
theorem classical_matrix_bernstein_witness_fin_two :
    ∃ (μ : Measure (Fin 2)) (Z : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      let V : Matrix (Fin 2) (Fin 2) ℝ := 1
      IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧ (∀ i, AEMeasurable (Z i) μ) ∧
        (∀ i, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) ∧ (∀ i, ∫ ω, Z i ω ∂μ = 0) ∧
        (∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (1 : ℝ)) ∧ V.PosSemidef ∧
        ∑ i : Fin 1, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V ∧ V.intrinsicDim = 2 ∧
        μ.real {ω : Fin 2 | 1 ≤ (∑ i : Fin 1, Z i ω).lambdaMax} = 1 / 2 ∧
        μ.real {ω : Fin 2 | 1 ≤ ‖∑ i : Fin 1, Z i ω‖} = 1 ∧
        μ.real {ω : Fin 2 | 1 ≤ (∑ i : Fin 1, Z i ω).lambdaMax} ≤
          (Fintype.card (Fin 2) : ℝ) * Real.exp (-(1 ^ 2 / 2) / (‖V‖ + 1 * 1 / 3)) ∧
        μ.real {ω : Fin 2 | 1 ≤ ‖∑ i : Fin 1, Z i ω‖} ≤
          2 * (Fintype.card (Fin 2) : ℝ) * Real.exp (-(1 ^ 2 / 2) / (‖V‖ + 1 * 1 / 3)) ∧
        2 * (Fintype.card (Fin 2) : ℝ) < 4 * V.intrinsicDim := by
  obtain ⟨hμ_prob, hZ_ind, hZ_meas, hZ_symm, hZ_mean, hZ_bdd, hZ_sq, hprob_lam, hprob_norm⟩ :=
    rademacher_fin2_props
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  let Z : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ω ↦ if ω = 0 then 1 else -1
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hdim : V.intrinsicDim = 2 := by simp [V]
  have hlam_bound := classical_matrix_bernstein_lambdaMax hZ_ind hZ_meas zero_le_one
    (fun i _ ↦ hZ_symm i) (fun i _ ↦ hZ_mean i) (fun i _ ↦ hZ_bdd i) PosDef.one.posSemidef
    hZ_sq.le zero_le_one
  have hnorm_bound := classical_matrix_bernstein_norm hZ_ind hZ_meas zero_le_one
    (fun i _ ↦ hZ_symm i) (fun i _ ↦ hZ_mean i) (fun i _ ↦ hZ_bdd i) PosDef.one.posSemidef
    hZ_sq.le zero_le_one
  have hgap : 2 * (Fintype.card (Fin 2) : ℝ) < 4 * V.intrinsicDim := by
    rw [hdim, Fintype.card_fin]; norm_num
  exact ⟨μ, Z, hμ_prob, hZ_ind, hZ_meas, hZ_symm, hZ_mean, hZ_bdd, PosDef.one.posSemidef,
    hZ_sq.le, hdim, hprob_lam, hprob_norm, hlam_bound, hnorm_bound, hgap⟩

/-- **Sharpness witness for centering (`∫ Z = 0`)**: on `Fin 2` with `8` deterministic identity
summands `Z _ _ = 1` (`b = 1`, `V = (8 : ℝ) • 1`), every hypothesis of
`classical_matrix_bernstein_lambdaMax` and `classical_matrix_bernstein_norm` holds except
zero mean, and at `s = 8` both bounds fail (`1 > 4 * exp (-3) > 2 * exp (-3)`). -/
theorem not_classical_matrix_bernstein_without_centering_fin_two :
    ∃ (μ : Measure (Fin 2)) (Z : Fin 8 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      let V : Matrix (Fin 2) (Fin 2) ℝ := (8 : ℝ) • 1
      IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧ (∀ i, AEMeasurable (Z i) μ) ∧
        (∀ i, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) ∧ (∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (1 : ℝ)) ∧
        V.PosSemidef ∧ ∑ i : Fin 8, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V ∧
        (∃ i : Fin 8, ∫ ω, Z i ω ∂μ ≠ 0) ∧
        μ.real {ω : Fin 2 | 8 ≤ (∑ i : Fin 8, Z i ω).lambdaMax} = 1 ∧
        μ.real {ω : Fin 2 | 8 ≤ ‖∑ i : Fin 8, Z i ω‖} = 1 ∧
        ¬ (μ.real {ω : Fin 2 | 8 ≤ (∑ i : Fin 8, Z i ω).lambdaMax} ≤
          (Fintype.card (Fin 2) : ℝ) * Real.exp (-(8 ^ 2 / 2) / (‖V‖ + 1 * 8 / 3))) ∧
        ¬ (μ.real {ω : Fin 2 | 8 ≤ ‖∑ i : Fin 8, Z i ω‖} ≤
          2 * (Fintype.card (Fin 2) : ℝ) * Real.exp (-(8 ^ 2 / 2) / (‖V‖ + 1 * 8 / 3))) := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  let Z : Fin 8 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
  let V : Matrix (Fin 2) (Fin 2) ℝ := (8 : ℝ) • 1
  have hμ_prob : IsProbabilityMeasure μ := prob_fin2_uniform_cl
  have hZ_ind : iIndepFun Z μ := iIndepFun_const_cl (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hZ_meas : ∀ i, AEMeasurable (Z i) μ := fun _ ↦ aemeasurable_const
  have hZ_symm : ∀ i, ∀ᵐ ω ∂μ, (Z i ω).IsSymm := fun _ ↦
    Filter.Eventually.of_forall fun _ ↦ isSymm_one
  have hZ_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (1 : ℝ) := fun _ ↦
    Filter.Eventually.of_forall fun _ ↦ l2_opNorm_one_le
  have hV_psd : V.PosSemidef := PosDef.one.posSemidef.smul (by norm_num : (0 : ℝ) ≤ 8)
  have hV_le : ∑ i : Fin 8, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V := by
    simp only [Z, one_pow, integral_const, probReal_univ, one_smul, sum_const, card_univ,
      Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    norm_num [V]
  have hnot_zero : ∃ i : Fin 8, ∫ ω, Z i ω ∂μ ≠ 0 := ⟨0, by
    rw [integral_const, probReal_univ, one_smul]
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    simp at h00⟩
  have hsum_eq : ∀ ω : Fin 2, ∑ i : Fin 8, Z i ω = V := fun ω ↦ by
    simp only [Z, sum_const, card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    norm_num [V]
  have hV_norm : ‖V‖ = 8 := norm_smul_one_eq_cl (d := Fin 2) (by norm_num : (0 : ℝ) ≤ 8)
  have hV_lam : V.lambdaMax = 8 := by rw [hV_psd.lambdaMax_eq_norm, hV_norm]
  have hprob_lam : μ.real {ω : Fin 2 | 8 ≤ (∑ i : Fin 8, Z i ω).lambdaMax} = 1 := by
    rw [show {ω : Fin 2 | 8 ≤ (∑ i : Fin 8, Z i ω).lambdaMax} = Set.univ by
      ext ω; simp [hsum_eq ω, hV_lam], probReal_univ]
  have hprob_norm : μ.real {ω : Fin 2 | 8 ≤ ‖∑ i : Fin 8, Z i ω‖} = 1 := by
    rw [show {ω : Fin 2 | 8 ≤ ‖∑ i : Fin 8, Z i ω‖} = Set.univ by
      ext ω; simp [hsum_eq ω, hV_norm], probReal_univ]
  have hexp_lt : Real.exp (-(8 ^ 2 / 2) / (‖V‖ + 1 * 8 / 3)) < 1 / 4 := by
    rw [hV_norm, show -(8 ^ 2 / 2) / ((8 : ℝ) + 1 * 8 / 3) = -3 by norm_num, Real.exp_neg]
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 3
    simp [sum_range_succ, Nat.factorial] at hsum
    rw [one_div]
    exact inv_strictAnti₀ (by norm_num) (by linarith)
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  refine ⟨μ, Z, hμ_prob, hZ_ind, hZ_meas, hZ_symm, hZ_bdd, hV_psd, hV_le, hnot_zero,
    hprob_lam, hprob_norm, ?_, ?_⟩
  · rw [hprob_lam, hcard]; linarith
  · rw [hprob_norm, hcard]; linarith

/-- **Sharpness witness for the variance bound (`‖∑ ∫ (Z i)^2‖ ≤ v`)**: on `Fin 2` with the
centered Rademacher witness (`‖∑ ∫ (Z i)^2‖ = 1`), taking the smaller scalar proxy `v = 1 / 100`
strictly breaks both `classical_matrix_bernstein_lambdaMax_of_norm_sum_sq_le` and
`classical_matrix_bernstein_norm_of_norm_sum_sq_le` at `s = 1`. -/
theorem not_classical_matrix_bernstein_without_variance_bound_fin_two :
    ∃ (μ : Measure (Fin 2)) (Z : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      let v : ℝ := 1 / 100
      IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧ (∀ i, AEMeasurable (Z i) μ) ∧
        (∀ i, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) ∧ (∀ i, ∫ ω, Z i ω ∂μ = 0) ∧
        (∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (1 : ℝ)) ∧ (0 : ℝ) ≤ v ∧
        ¬ (‖∑ i : Fin 1, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ v) ∧
        μ.real {ω : Fin 2 | 1 ≤ (∑ i : Fin 1, Z i ω).lambdaMax} = 1 / 2 ∧
        μ.real {ω : Fin 2 | 1 ≤ ‖∑ i : Fin 1, Z i ω‖} = 1 ∧
        ¬ (μ.real {ω : Fin 2 | 1 ≤ (∑ i : Fin 1, Z i ω).lambdaMax} ≤
          (Fintype.card (Fin 2) : ℝ) * Real.exp (-(1 ^ 2 / 2) / (v + 1 * 1 / 3))) ∧
        ¬ (μ.real {ω : Fin 2 | 1 ≤ ‖∑ i : Fin 1, Z i ω‖} ≤
          2 * (Fintype.card (Fin 2) : ℝ) * Real.exp (-(1 ^ 2 / 2) / (v + 1 * 1 / 3))) := by
  obtain ⟨hμ_prob, hZ_ind, hZ_meas, hZ_symm, hZ_mean, hZ_bdd, hZ_sq, hprob_lam, hprob_norm⟩ :=
    rademacher_fin2_props
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  let Z : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ω ↦ if ω = 0 then 1 else -1
  have hnorm_one : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    rw [← PosDef.one.posSemidef.lambdaMax_eq_norm, lambdaMax_one]
  have hnot_var : ¬ (‖∑ i : Fin 1, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ (1 / 100 : ℝ)) := by
    rw [hZ_sq, hnorm_one]; norm_num
  have hexp_lt : Real.exp (-(1 ^ 2 / 2) / ((1 / 100 : ℝ) + 1 * 1 / 3)) < 1 / 4 := by
    rw [show -(1 ^ 2 / 2) / ((1 / 100 : ℝ) + 1 * 1 / 3) = -(150 / 103 : ℝ) by norm_num,
      Real.exp_neg]
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 150 / 103) 5
    simp [sum_range_succ, Nat.factorial] at hsum
    rw [one_div]
    exact inv_strictAnti₀ (by norm_num) (by linarith)
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  refine ⟨μ, Z, hμ_prob, hZ_ind, hZ_meas, hZ_symm, hZ_mean, hZ_bdd, by norm_num, hnot_var,
    hprob_lam, hprob_norm, ?_, ?_⟩
  · rw [hprob_lam, hcard]; linarith
  · rw [hprob_norm, hcard]; linarith

/-- **Sharpness witness for `[Nonempty d]` at `s = 0`**: on `d = Empty` with `Z = 0`, `V = 0`,
`b = 0`, and `s = 0`, every hypothesis except `[Nonempty d]` holds, yet both the one-sided and
two-sided ambient-dimension bounds fail (`1 > 0`). -/
theorem not_classical_matrix_bernstein_empty :
    ∃ (μ : Measure (Fin 2)) (Z : Fin 1 → Fin 2 → Matrix Empty Empty ℝ),
      let V : Matrix Empty Empty ℝ := 0
      IsEmpty Empty ∧ IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧
        (∀ i, AEMeasurable (Z i) μ) ∧ (∀ i, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) ∧
        (∀ i, ∫ ω, Z i ω ∂μ = 0) ∧ (∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (0 : ℝ)) ∧
        V.PosSemidef ∧ ∑ i : Fin 1, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V ∧
        μ.real {ω : Fin 2 | (0 : ℝ) ≤ (∑ i : Fin 1, Z i ω).lambdaMax} = 1 ∧
        μ.real {ω : Fin 2 | (0 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} = 1 ∧
        ¬ (μ.real {ω : Fin 2 | (0 : ℝ) ≤ (∑ i : Fin 1, Z i ω).lambdaMax} ≤
          (Fintype.card Empty : ℝ) * Real.exp (-((0 : ℝ) ^ 2 / 2) / (‖V‖ + 0 * 0 / 3))) ∧
        ¬ (μ.real {ω : Fin 2 | (0 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} ≤
          2 * (Fintype.card Empty : ℝ) * Real.exp (-((0 : ℝ) ^ 2 / 2) / (‖V‖ + 0 * 0 / 3))) := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  let Z : Fin 1 → Fin 2 → Matrix Empty Empty ℝ := 0
  have hμ_prob : IsProbabilityMeasure μ := prob_fin2_uniform_cl
  have hZ_ind : iIndepFun Z μ := iIndepFun_fin1_cl Z
  have hlam : μ.real {ω : Fin 2 | (0 : ℝ) ≤ (∑ i : Fin 1, Z i ω).lambdaMax} = 1 := by
    simp [Z, probReal_univ]
  have hnorm : μ.real {ω : Fin 2 | (0 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} = 1 := by
    simp [Z, probReal_univ]
  refine ⟨μ, Z, inferInstance, hμ_prob, hZ_ind, fun _ ↦ aemeasurable_const,
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ isSymm_zero, fun _ ↦ by simp [Z],
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [Z], PosSemidef.zero,
    by simp [Z], hlam, hnorm, ?_, ?_⟩
  · rw [hlam, Fintype.card_empty]; norm_num
  · rw [hnorm, Fintype.card_empty]; norm_num

end Witnesses

end Matrix

end
