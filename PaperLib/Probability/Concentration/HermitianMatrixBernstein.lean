module

public import PaperLib.Probability.Concentration.LeverageScoreSampling

import TauCeti.Topology.Instances.Matrix

/-!
# Hermitian Matrix Bernstein Inequalities over `RCLike`

For centered independent Hermitian random matrices over `RCLike 𝕜` ($\mathbb{R}$ or $\mathbb{C}$),
this module develops the operator Bernstein cumulant and MGF theory and proves the two-sided
operator-norm Hermitian Matrix Bernstein tail inequalities:

1. **Pointwise secant-quadratic operator exponential bound**: re-exported from
   `PaperLib.Analysis.Matrix.LiebConcavity` via
   `Matrix.exp_smul_le_one_add_add_sq_of_isHermitian`
   (`exp (θ • X) ≤ 1 + θ • X + (θ ^ 2 / (2 * (1 - θ * b / 3))) • X ^ 2` for Hermitian `X` with
   `‖X‖ ≤ b`, `0 ≤ θ`, `θ * b < 3`).
2. **Single-summand centered matrix cumulant bound**
   (`Matrix.cfc_log_integral_exp_smul_le_of_isHermitian`): for centered Hermitian `Z` with
   `‖Z‖ ≤ b` a.e.,
   `cfc Real.log (∫ ω, exp (θ • Z ω) ∂μ) ≤ (θ ^ 2 / (2 * (1 - θ * b / 3))) • ∫ ω, (Z ω) ^ 2 ∂μ`.
3. **Master MGF bound for independent centered Hermitian sums**
   (`Matrix.integral_re_trace_exp_smul_sum_le_of_isHermitian`): combining iterated Lieb concavity
   (`Matrix.integral_re_trace_exp_add_sum_le`) with the single-summand cumulant bound under
   `∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ σSq • 1`.
4. **Two-sided operator-norm Hermitian Matrix Bernstein tail bounds**
   (`Matrix.hermitian_matrix_bernstein_norm`, `Matrix.hermitian_matrix_bernstein_norm_of_nonempty`,
   `Matrix.hermitian_matrix_bernstein_norm_of_le`): valid for all `σSq ≥ 0` and `t ≥ 0` with
   `0 < t ∨ Nonempty d` (including the `σSq = 0` boundary via right-hand limit approximation).
5. **Witnesses**:
   - `Matrix.hermitian_matrix_bernstein_witness_fin_two`: non-commuting complex Hermitian Pauli
     Rademacher witness on `Matrix (Fin 2) (Fin 2) ℂ` over `Fin 2 → Bool` with exact tail
     probability `1` at `t = 1` and strictly nontrivial tail bound `< 1` at `t = 4`.
   - `Matrix.not_hermitian_matrix_bernstein_norm_of_isEmpty_zero`: sharpness counterexample on
     `IsEmpty (Fin 0)` at `t = 0` showing `0 < t ∨ Nonempty d` cannot be omitted.

## Main declarations

- `Matrix.cfc_log_integral_exp_smul_le_of_isHermitian`
- `Matrix.integral_re_trace_exp_smul_sum_le_of_isHermitian`
- `Matrix.hermitian_matrix_bernstein_norm`
- `Matrix.hermitian_matrix_bernstein_norm_of_nonempty`
- `Matrix.hermitian_matrix_bernstein_norm_of_le`
- `Matrix.hermitian_matrix_bernstein_witness_fin_two`
- `Matrix.not_hermitian_matrix_bernstein_norm_of_isEmpty_zero`
-/

public section

noncomputable section

open Filter MeasureTheory NormedSpace ProbabilityTheory Set Topology
open scoped ComplexOrder ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal

namespace Matrix

/-! ### 1. Centered Cumulant and Master MGF Bounds over `RCLike` -/

section CumulantAndMGF

private lemma isHermitian_finsetSum_hmb {𝕜 d ι : Type*} [RCLike 𝕜] {s : Finset ι}
    {f : ι → Matrix d d 𝕜} (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian :=
  Finset.sum_induction f IsHermitian (fun _ _ h₁ h₂ ↦ h₁.add h₂) isHermitian_zero hf

private lemma isHermitian_smul_real_hmb {𝕜 d : Type*} [RCLike 𝕜] {A : Matrix d d 𝕜}
    (hA : A.IsHermitian) (c : ℝ) : (c • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]

private lemma isHermitian_sq_hmb {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {A : Matrix d d 𝕜} (hA : A.IsHermitian) : (A ^ 2).IsHermitian := by
  rw [sq, IsHermitian, conjTranspose_mul, hA.eq]

private lemma continuous_re_trace_hmb {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] :
    Continuous (fun M : Matrix d d 𝕜 ↦ RCLike.re M.trace) :=
  RCLike.continuous_re.comp (show Continuous fun M : Matrix d d 𝕜 ↦ ∑ i : d, M i i by fun_prop)

private lemma continuous_exp_hmb {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d] :
    Continuous (exp : Matrix d d 𝕜 → Matrix d d 𝕜) := by
  let +nondep : NormedAlgebra ℚ (Matrix d d 𝕜) := .restrictScalars ℚ ℝ (Matrix d d 𝕜)
  exact NormedSpace.exp_continuous

private lemma abs_mem_spectrum_le_norm_hmb {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {X : Matrix d d 𝕜} (hX : X.IsHermitian) {x : ℝ} (hx : x ∈ spectrum ℝ X) : |x| ≤ ‖X‖ := by
  rw [hX.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
  rw [hX.l2_opNorm_eq_norm_eigenvalues]; exact norm_le_pi_norm hX.eigenvalues i

private lemma norm_exp_le_of_isHermitian_hmb {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {A : Matrix d d 𝕜} (hA : A.IsHermitian) {r : ℝ} (hAr : ‖A‖ ≤ r) :
    ‖exp A‖ ≤ Real.exp r := by
  rw [← CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint]
  refine norm_cfc_le (Real.exp_nonneg r) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x)]
  exact Real.exp_le_exp.mpr ((le_abs_self x).trans ((abs_mem_spectrum_le_norm_hmb hA hx).trans hAr))

private lemma aemeasurable_finsetSum_hmb {𝕜 d ι Ω : Type*} [RCLike 𝕜] [Finite d]
    [MeasurableSpace Ω] {μ : Measure Ω} {Z : ι → Ω → Matrix d d 𝕜}
    (hZm : ∀ i, AEMeasurable (Z i) μ) (s : Finset ι) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, Z i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty => exact aemeasurable_const
  | @insert a s' ha ih => simp_rw [Finset.sum_insert ha]; exact (hZm a).add ih

private lemma isHermitian_integral_hmb {𝕜 d Ω : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → Matrix d d 𝕜} (hf_int : Integrable f μ)
    (hf_h : ∀ᵐ ω ∂μ, (f ω).IsHermitian) : (∫ ω, f ω ∂μ).IsHermitian := by
  let T : Matrix d d 𝕜 →L[ℝ] Matrix d d 𝕜 :=
    { toFun := conjTranspose, map_add' := conjTranspose_add
      map_smul' := fun c M ↦ by simp [conjTranspose_smul]
      cont := continuous_matrix fun i j ↦ continuous_star.comp (continuous_id.matrix_elem j i) }
  change T (∫ ω, f ω ∂μ) = ∫ ω, f ω ∂μ
  exact (T.integral_comp_comm hf_int).symm.trans (integral_congr_ae hf_h)

private lemma integral_mono_loewner_ae_hmb {𝕜 d Ω : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → Matrix d d 𝕜} (hf : Integrable f μ)
    (hg : Integrable g μ) (hfg : ∀ᵐ ω ∂μ, f ω ≤ g ω) : ∫ ω, f ω ∂μ ≤ ∫ ω, g ω ∂μ := by
  rw [Matrix.le_iff, ← integral_sub hg hf]
  have hpsd : ∀ᵐ ω ∂μ, (g ω - f ω).PosSemidef := hfg.mono fun _ ↦ Matrix.le_iff.mp
  have hH : (∫ ω, (g ω - f ω) ∂μ).IsHermitian :=
    isHermitian_integral_hmb (hg.sub hf) (hpsd.mono fun _ h ↦ h.1)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦
    RCLike.nonneg_iff.mpr ⟨?_, hH.im_star_dotProduct_mulVec_self v⟩
  let L : Matrix d d 𝕜 →L[ℝ] ℝ :=
    { toFun := fun M ↦ RCLike.re (star v ⬝ᵥ M *ᵥ v)
      map_add' := fun _ _ ↦ by simp [add_mulVec, dotProduct_add]
      map_smul' := fun _ _ ↦ by simp [smul_mulVec, dotProduct_smul, RCLike.smul_re]
      cont := by fun_prop }
  change 0 ≤ L (∫ ω, (g - f) ω ∂μ); rw [(L.integral_comp_comm (hg.sub hf)).symm]
  exact integral_nonneg_of_ae (hpsd.mono fun _ h ↦ h.re_dotProduct_nonneg v)

private lemma integrable_exp_hmb {𝕜 d Ω : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → Matrix d d 𝕜}
    (hZm : AEMeasurable Z μ) (hZh : ∀ᵐ ω ∂μ, (Z ω).IsHermitian) {b : ℝ}
    (hZb : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ b) : Integrable (fun ω ↦ exp (Z ω)) μ :=
  Integrable.of_bound
    ((continuous_exp_hmb (𝕜 := 𝕜) (d := d)).measurable.comp_aemeasurable hZm).aestronglyMeasurable
    (Real.exp b) (hZh.and hZb |>.mono fun _ ⟨hh, hb⟩ ↦ norm_exp_le_of_isHermitian_hmb hh hb)

private lemma integrable_sq_hmb {𝕜 d Ω : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → Matrix d d 𝕜}
    (hZm : AEMeasurable Z μ) {b : ℝ} (hZb : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ b) :
    Integrable (fun ω ↦ (Z ω) ^ 2) μ :=
  Integrable.of_bound
    (((continuous_pow 2 : Continuous fun M : Matrix d d 𝕜 ↦ M ^ 2).measurable.comp_aemeasurable
      hZm).aestronglyMeasurable)
    (b * b) (hZb.mono fun ω hb ↦ by
      rw [sq]; exact (norm_mul_le (Z ω) (Z ω)).trans (mul_self_le_mul_self (norm_nonneg _) hb))

private lemma integrable_re_trace_exp_hmb {𝕜 d Ω : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → Matrix d d 𝕜}
    (hYm : AEMeasurable Y μ) (hYh : ∀ᵐ ω ∂μ, (Y ω).IsHermitian) {r : ℝ}
    (hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ r) : Integrable (fun ω ↦ RCLike.re (exp (Y ω)).trace) μ := by
  have hc : Continuous fun M : Matrix d d 𝕜 ↦ RCLike.re (exp M).trace :=
    (continuous_re_trace_hmb (𝕜 := 𝕜) (d := d)).comp (continuous_exp_hmb (𝕜 := 𝕜) (d := d))
  refine Integrable.of_bound (hc.measurable.comp_aemeasurable hYm).aestronglyMeasurable
    ((Fintype.card d : ℝ) * Real.exp r) (hYh.and hYb |>.mono fun ω ⟨hh, hb⟩ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (RCLike.abs_re_le_norm _).trans ((norm_trace_le_card_mul_l2_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_exp_le_of_isHermitian_hmb hh hb) (Nat.cast_nonneg _)))

private lemma re_trace_exp_smul_eq_sum_hmb {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {A : Matrix d d 𝕜} (hA : A.IsHermitian) (θ : ℝ) :
    RCLike.re (exp (θ • A)).trace = ∑ i : d, Real.exp (θ * hA.eigenvalues i) := by
  rw [← CFC.real_exp_eq_normedSpace_exp (isHermitian_smul_real_hmb hA θ).isSelfAdjoint,
    ← cfc_comp_smul θ Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint, hA.trace_cfc,
    map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ RCLike.ofReal_re _

private lemma re_trace_exp_smul_one_hmb {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    (a : ℝ) :
    RCLike.re (exp (a • (1 : Matrix d d 𝕜))).trace = (Fintype.card d : ℝ) * Real.exp a := by
  rcases isEmpty_or_nonempty d with hd | hd
  · simp [Matrix.trace]
  · rw [re_trace_exp_smul_eq_sum_hmb isHermitian_one a]
    have heig (i : d) : (isHermitian_one : (1 : Matrix d d 𝕜).IsHermitian).eigenvalues i = 1 :=
      le_antisymm
        ((isHermitian_one.eigenvalues_le_maxEigenvalue i).trans_eq IsHermitian.maxEigenvalue_one)
        (IsHermitian.minEigenvalue_one.symm.le.trans
          (isHermitian_one.minEigenvalue_le_eigenvalues i))
    simp only [heig, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {𝕜 d Ω : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Single-summand centered matrix cumulant bound**: if `Z` is a.e. Hermitian with `𝔼[Z] = 0` and
`‖Z‖ ≤ b` a.e., then for all `0 ≤ θ` with `θ * b < 3`,
`cfc Real.log (∫ ω, exp (θ • Z ω) ∂μ) ≤ (θ ^ 2 / (2 * (1 - θ * b / 3))) • ∫ ω, (Z ω) ^ 2 ∂μ`. -/
theorem cfc_log_integral_exp_smul_le_of_isHermitian {Z : Ω → Matrix d d 𝕜}
    (hZm : AEMeasurable Z μ) (hZh : ∀ᵐ ω ∂μ, (Z ω).IsHermitian)
    (hZmean : ∫ ω, Z ω ∂μ = 0) {b : ℝ} (hZb : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ b)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθb : θ * b < 3) :
    cfc Real.log (∫ ω, exp (θ • Z ω) ∂μ) ≤
      (θ ^ 2 / (2 * (1 - θ * b / 3))) • ∫ ω, (Z ω) ^ 2 ∂μ := by
  set c : ℝ := θ ^ 2 / (2 * (1 - θ * b / 3))
  have hWm : AEMeasurable (fun ω ↦ θ • Z ω) μ := hZm.const_smul θ
  have hWh : ∀ᵐ ω ∂μ, (θ • Z ω).IsHermitian := hZh.mono fun _ h ↦ isHermitian_smul_real_hmb h θ
  have hWb : ∀ᵐ ω ∂μ, ‖θ • Z ω‖ ≤ |θ| * b := hZb.mono fun ω hb ↦ (norm_smul_le θ (Z ω)).trans
    (by rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg θ))
  have hZi : Integrable Z μ := Integrable.of_bound hZm.aestronglyMeasurable b hZb
  have hZ2i : Integrable (fun ω ↦ (Z ω) ^ 2) μ := integrable_sq_hmb hZm hZb
  have h1_int : Integrable (fun _ : Ω ↦ (1 : Matrix d d 𝕜)) μ := integrable_const 1
  have hθZ_int : Integrable (fun ω ↦ θ • Z ω) μ := hZi.smul θ
  have h1Z_int : Integrable (fun ω ↦ (1 : Matrix d d 𝕜) + θ • Z ω) μ := h1_int.add hθZ_int
  have hcZ2i : Integrable (fun ω ↦ c • (Z ω) ^ 2) μ := hZ2i.smul c
  have hsum_int : Integrable (fun ω ↦ (1 : Matrix d d 𝕜) + θ • Z ω + c • (Z ω) ^ 2) μ :=
    h1Z_int.add hcZ2i
  have hint : ∫ ω, exp (θ • Z ω) ∂μ ≤ 1 + c • ∫ ω, (Z ω) ^ 2 ∂μ := by
    refine (integral_mono_loewner_ae_hmb (integrable_exp_hmb hWm hWh hWb) hsum_int
      (hZh.and hZb |>.mono fun ω ⟨hh, hb⟩ ↦
        exp_smul_le_one_add_add_sq_of_isHermitian hh hb hθ hθb)).trans_eq ?_
    calc ∫ ω, (1 : Matrix d d 𝕜) + θ • Z ω + c • (Z ω) ^ 2 ∂μ
        = (∫ ω, (1 : Matrix d d 𝕜) + θ • Z ω ∂μ) + ∫ ω, c • (Z ω) ^ 2 ∂μ :=
            integral_add h1Z_int hcZ2i
      _ = ((∫ _ : Ω, (1 : Matrix d d 𝕜) ∂μ) + ∫ ω, θ • Z ω ∂μ) + ∫ ω, c • (Z ω) ^ 2 ∂μ := by
            rw [integral_add h1_int hθZ_int]
      _ = 1 + c • ∫ ω, (Z ω) ^ 2 ∂μ := by
            rw [integral_const, probReal_univ, one_smul, integral_smul, hZmean, smul_zero,
              add_zero, integral_smul]
  have hZ2h : (∫ ω, (Z ω) ^ 2 ∂μ).IsHermitian :=
    isHermitian_integral_hmb hZ2i (hZh.mono fun _ ↦ isHermitian_sq_hmb)
  have hcZ2h : (c • ∫ ω, (Z ω) ^ 2 ∂μ).IsHermitian := isHermitian_smul_real_hmb hZ2h c
  exact (cfc_log_le_cfc_log_of_le (posDef_integral_exp_of_norm_le hWm hWh hWb)
    (hint.trans (one_add_le_exp_of_isHermitian hcZ2h))).trans_eq hcZ2h.cfc_log_exp

/-- **Master MGF bound for independent centered Hermitian random matrix sums**: if `(Z i)_{i ∈ s}`
are mutually independent, a.e. Hermitian, centered, satisfy `‖Z i ω‖ ≤ b` a.e., and
`∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ σSq • 1`, then for all `0 ≤ θ` with `θ * b < 3`,
`∫ ω, RCLike.re (exp (θ • ∑ i ∈ s, Z i ω)).trace ∂μ ≤`
`(Fintype.card d : ℝ) * Real.exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) * σSq)`. -/
theorem integral_re_trace_exp_smul_sum_le_of_isHermitian {ι : Type*} {Z : ι → Ω → Matrix d d 𝕜}
    (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {b : ℝ}
    (hZ_herm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    {σSq : ℝ} (hV : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ σSq • (1 : Matrix d d 𝕜))
    {θ : ℝ} (hθ : 0 ≤ θ) (hθb : θ * b < 3) :
    ∫ ω, RCLike.re (exp (θ • ∑ i ∈ s, Z i ω)).trace ∂μ ≤
      (Fintype.card d : ℝ) * Real.exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) * σSq) := by
  set c : ℝ := θ ^ 2 / (2 * (1 - θ * b / 3))
  set W : ι → Ω → Matrix d d 𝕜 := fun i ω ↦ θ • Z i ω
  have hWh i (hi : i ∈ s) : ∀ᵐ ω ∂μ, (W i ω).IsHermitian :=
    (hZ_herm i hi).mono fun _ h ↦ isHermitian_smul_real_hmb h θ
  have hWb i (hi : i ∈ s) : ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ |θ| * b :=
    (hZ_bdd i hi).mono fun ω hb ↦ (norm_smul_le θ (Z i ω)).trans
      (by rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg θ))
  have hm := integral_re_trace_exp_add_sum_le (Z := W)
    (show iIndepFun W μ from hZ_ind.comp (fun _ M ↦ θ • M) (fun _ ↦ measurable_const_smul θ))
    (fun i ↦ (hZ_meas i).const_smul θ) hWh hWb isHermitian_zero
  simp only [zero_add] at hm
  have hc_nn : 0 ≤ c := by
    have hden : 0 < 1 - θ * b / 3 := by linarith
    positivity
  have hsum_le : ∑ i ∈ s, cfc Real.log (∫ ω, exp (W i ω) ∂μ) ≤
      (c * σSq) • (1 : Matrix d d 𝕜) := by
    refine (Finset.sum_le_sum fun i hi ↦ cfc_log_integral_exp_smul_le_of_isHermitian (hZ_meas i)
      (hZ_herm i hi) (hZ_mean i hi) (hZ_bdd i hi) hθ hθb).trans ?_
    rw [← Finset.smul_sum, mul_smul, Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp hV).smul hc_nn
  have hsum_h : (∑ i ∈ s, cfc Real.log (∫ ω, exp (W i ω) ∂μ)).IsHermitian :=
    isHermitian_finsetSum_hmb fun _ _ ↦ isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)
  have htr : RCLike.re (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp (W i ω) ∂μ))).trace ≤
      (Fintype.card d : ℝ) * Real.exp (c * σSq) :=
    re_trace_exp_smul_one_hmb (𝕜 := 𝕜) (d := d) (c * σSq) ▸ re_trace_exp_le_of_le hsum_h hsum_le
  simpa only [W, ← Finset.smul_sum] using hm.trans htr

end CumulantAndMGF

/-! ### 2. Two-Sided Operator-Norm Hermitian Matrix Bernstein Inequalities -/

section TailInequalities

private lemma exp_mul_norm_le_re_trace_add {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    [Nonempty d] {A : Matrix d d 𝕜} (hA : A.IsHermitian) (θ : ℝ) :
    Real.exp (θ * ‖A‖) ≤ RCLike.re (exp (θ • A)).trace + RCLike.re (exp ((-θ) • A)).trace := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : d ↦ |hA.eigenvalues i|)
  have hnorm_eq : ‖A‖ = |hA.eigenvalues i₀| := by
    rw [hA.l2_opNorm_eq_norm_eigenvalues]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ ?_) ?_
    · rw [Real.norm_eq_abs]
      exact hi₀ ▸ Finset.le_sup' (fun j : d ↦ |hA.eigenvalues j|) (Finset.mem_univ i)
    · simpa only [Real.norm_eq_abs] using norm_le_pi_norm hA.eigenvalues i₀
  rw [re_trace_exp_smul_eq_sum_hmb hA θ, re_trace_exp_smul_eq_sum_hmb hA (-θ), hnorm_eq]
  have hpos1 : 0 ≤ ∑ i : d, Real.exp (θ * hA.eigenvalues i) :=
    Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hpos2 : 0 ≤ ∑ i : d, Real.exp ((-θ) * hA.eigenvalues i) :=
    Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  rcases le_total 0 (hA.eigenvalues i₀) with hge | hle
  · rw [abs_of_nonneg hge]
    linarith [Finset.single_le_sum (f := fun i : d ↦ Real.exp (θ * hA.eigenvalues i))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)]
  · rw [abs_of_nonpos hle, mul_neg, ← neg_mul]
    linarith [Finset.single_le_sum (f := fun i : d ↦ Real.exp ((-θ) * hA.eigenvalues i))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)]

private lemma hermitian_matrix_bernstein_norm_of_pos {𝕜 d ι Ω : Type*} [RCLike 𝕜] [Fintype d]
    [DecidableEq d] [Nonempty d] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → Matrix d d 𝕜} (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_herm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    {σSq : ℝ} (hσ : 0 < σSq)
    (hV : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ σSq • (1 : Matrix d d 𝕜))
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (σSq + b * t / 3)) := by
  set den : ℝ := σSq + b * t / 3
  have hden : 0 < den := by positivity
  set θ : ℝ := t / den
  have hθ : 0 ≤ θ := div_nonneg ht hden.le
  have hθb : θ * b < 3 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; simp only [den]; linarith
  set M : Ω → Matrix d d 𝕜 := fun ω ↦ ∑ i ∈ s, Z i ω
  have hMm : AEMeasurable M μ := aemeasurable_finsetSum_hmb hZ_meas s
  have hMh : ∀ᵐ ω ∂μ, (M ω).IsHermitian :=
    ((ae_ball_iff s.countable_toSet).mpr hZ_herm).mono fun _ ↦ isHermitian_finsetSum_hmb
  have hMb : ∀ᵐ ω ∂μ, ‖M ω‖ ≤ (s.card : ℝ) * b :=
    ((ae_ball_iff s.countable_toSet).mpr hZ_bdd).mono fun ω hω ↦
      (norm_sum_le s fun i ↦ Z i ω).trans ((Finset.sum_le_sum fun i hi ↦ hω i hi).trans (by simp))
  have hWp_int : Integrable (fun ω ↦ RCLike.re (exp (θ • M ω)).trace) μ :=
    integrable_re_trace_exp_hmb (hMm.const_smul θ)
      (hMh.mono fun _ h ↦ isHermitian_smul_real_hmb h θ)
      (hMb.mono fun ω hω ↦ (norm_smul_le θ (M ω)).trans
        (by rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg θ)))
  have hWn_int : Integrable (fun ω ↦ RCLike.re (exp ((-θ) • M ω)).trace) μ :=
    integrable_re_trace_exp_hmb (hMm.const_smul (-θ))
      (hMh.mono fun _ h ↦ isHermitian_smul_real_hmb h (-θ))
      (hMb.mono fun ω hω ↦ (norm_smul_le (-θ) (M ω)).trans
        (by rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg (-θ))))
  set g : Ω → ℝ := fun ω ↦ RCLike.re (exp (θ • M ω)).trace + RCLike.re (exp ((-θ) • M ω)).trace
  have hg_nn : 0 ≤ᵐ[μ] g := hMh.mono fun ω hω ↦ by
    dsimp only [g]
    rw [re_trace_exp_smul_eq_sum_hmb hω θ, re_trace_exp_smul_eq_sum_hmb hω (-θ)]
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have hsub_ae : ({ω | t ≤ ‖M ω‖} : Set Ω) ≤ᵐ[μ] {ω | Real.exp (θ * t) ≤ g ω} :=
    hMh.mono fun ω hω htM ↦
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htM hθ)).trans
        (exp_mul_norm_le_re_trace_add hω θ)
  have hmk : Real.exp (θ * t) * μ.real {ω | t ≤ ‖M ω‖} ≤ ∫ ω, g ω ∂μ :=
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub_ae))
      (Real.exp_pos _).le).trans (mul_meas_ge_le_integral_of_nonneg hg_nn (hWp_int.add hWn_int) _)
  have hmgf_pos : ∫ ω, RCLike.re (exp (θ • M ω)).trace ∂μ ≤
      (Fintype.card d : ℝ) * Real.exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) * σSq) :=
    integral_re_trace_exp_smul_sum_le_of_isHermitian hZ_ind hZ_meas hZ_herm hZ_mean hZ_bdd hV hθ hθb
  have hmgf_neg : ∫ ω, RCLike.re (exp ((-θ) • M ω)).trace ∂μ ≤
      (Fintype.card d : ℝ) * Real.exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) * σSq) := by
    have hneg_eq : (fun ω ↦ RCLike.re (exp ((-θ) • M ω)).trace) =
        fun ω ↦ RCLike.re (exp (θ • ∑ i ∈ s, (-Z i ω))).trace := by
      ext ω; simp only [M, Finset.sum_neg_distrib, smul_neg, neg_smul]
    rw [hneg_eq]
    refine integral_re_trace_exp_smul_sum_le_of_isHermitian
      (hZ_ind.comp (fun _ A ↦ -A) (fun _ ↦ measurable_neg)) (fun i ↦ (hZ_meas i).neg)
      (fun i hi ↦ (hZ_herm i hi).mono fun _ h ↦ h.neg)
      (fun i hi ↦ by dsimp only [Function.comp_apply]; rw [integral_neg, hZ_mean i hi, neg_zero])
      (fun i hi ↦ (hZ_bdd i hi).mono fun _ h ↦ by
        dsimp only [Function.comp_apply]; simpa only [norm_neg] using h) ?_ hθ hθb
    simpa only [Function.comp_apply, neg_sq] using hV
  have hg_le : ∫ ω, g ω ∂μ ≤
      2 * (Fintype.card d : ℝ) * Real.exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) * σSq) := by
    dsimp only [g]; rw [integral_add hWp_int hWn_int]; linarith
  have h1 : 1 - θ * b / 3 = σSq / den := by
    simp only [θ, den]; field_simp [hden.ne']; ring
  have hexp_eq : -θ * t + (θ ^ 2 / (2 * (1 - θ * b / 3))) * σSq = -(t ^ 2 / 2) / den := by
    rw [h1]; simp only [θ]; field_simp [hden.ne', hσ.ne']; ring
  refine ((le_inv_mul_iff₀ (Real.exp_pos _)).mpr (hmk.trans hg_le)).trans_eq ?_
  rw [← Real.exp_neg, show -(θ * t) = -θ * t from (neg_mul θ t).symm]
  calc Real.exp (-θ * t) *
        (2 * (Fintype.card d : ℝ) * Real.exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) * σSq))
      = 2 * (Fintype.card d : ℝ) *
          (Real.exp (-θ * t) * Real.exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) * σSq)) := by ring
    _ = 2 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / den) := by
          rw [← Real.exp_add, hexp_eq]

/-- **Hermitian Matrix Bernstein inequality (two-sided operator-norm tail bound)**:
for mutually independent, a.e. Hermitian, centered random matrices `Z i` over `RCLike 𝕜` with
`‖Z i ω‖ ≤ b` a.e. (`0 ≤ b`) and total second-moment matrix `∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ σSq • 1`
(`0 ≤ σSq`), every `t ≥ 0` with `0 < t ∨ Nonempty d` satisfies
`μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤`
`2 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (σSq + b * t / 3))`. -/
theorem hermitian_matrix_bernstein_norm {𝕜 d ι Ω : Type*} [RCLike 𝕜] [Fintype d]
    [DecidableEq d] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → Matrix d d 𝕜} (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_herm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    {σSq : ℝ} (hσ : 0 ≤ σSq)
    (hV : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ σSq • (1 : Matrix d d 𝕜))
    {t : ℝ} (ht : 0 ≤ t) (hnd : 0 < t ∨ Nonempty d) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (σSq + b * t / 3)) := by
  rcases isEmpty_or_nonempty d with hd | hd
  · have ht_pos : 0 < t := hnd.resolve_right (not_nonempty_iff.mpr hd)
    have hempty : {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [Subsingleton.elim (∑ i ∈ s, Z i ω) 0, norm_zero]
      exact ht_pos
    rw [hempty, measureReal_empty]
    positivity
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hcard : (1 : ℝ) ≤ Fintype.card d := Nat.one_le_cast.mpr Fintype.card_pos
    have hexp : Real.exp (-(0 ^ 2 / 2 : ℝ) / (σSq + b * 0 / 3)) = 1 := by simp
    rw [hexp, mul_one]
    exact measureReal_le_one.trans (by linarith)
  rcases eq_or_lt_of_le (by positivity : 0 ≤ σSq + b * t / 3) with hden0 | hden_pos
  · have hb0 : b = 0 := by nlinarith
    have hzero : ∀ᵐ ω ∂μ, ∑ i ∈ s, Z i ω = 0 := by
      filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZ_bdd] with ω hω
      exact Finset.sum_eq_zero fun i hi ↦ norm_le_zero_iff.mp ((hω i hi).trans hb0.le)
    have hnull : μ {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hzero)
      change ∑ i ∈ s, Z i ω ≠ 0
      intro heq
      rw [Set.mem_ofPred_eq, heq, norm_zero] at hω
      linarith
    rw [Measure.real, hnull, ENNReal.toReal_zero]
    positivity
  · let f : ℝ → ℝ := fun ε ↦
      2 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (σSq + ε + b * t / 3))
    have hf_cont : ContinuousAt f 0 := by
      dsimp only [f]
      refine ContinuousAt.mul continuousAt_const (ContinuousAt.rexp (ContinuousAt.div
        continuousAt_const ((continuousAt_const.add continuousAt_id).add continuousAt_const) ?_))
      linarith
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤ f ε := by
      refine eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_
      have hV' : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ (σSq + ε) • (1 : Matrix d d 𝕜) := by
        refine hV.trans ?_
        rw [add_smul]
        exact le_add_of_nonneg_right
          (Matrix.nonneg_iff_posSemidef.mpr (PosDef.one.posSemidef.smul hε.le))
      exact hermitian_matrix_bernstein_norm_of_pos hZ_ind hZ_meas hb hZ_herm hZ_mean hZ_bdd
        (by linarith) hV' ht
    simpa only [f, add_zero] using ge_of_tendsto (hf_cont.tendsto.mono_left nhdsWithin_le_nhds) hev

/-- **Hermitian Matrix Bernstein inequality (`[Nonempty d]` convenience form)**: omits the
`0 < t ∨ Nonempty d` side condition when `d` is known to be nonempty. -/
theorem hermitian_matrix_bernstein_norm_of_nonempty {𝕜 d ι Ω : Type*} [RCLike 𝕜] [Fintype d]
    [DecidableEq d] [Nonempty d] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → Matrix d d 𝕜} (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_herm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    {σSq : ℝ} (hσ : 0 ≤ σSq)
    (hV : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ σSq • (1 : Matrix d d 𝕜))
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (σSq + b * t / 3)) :=
  hermitian_matrix_bernstein_norm hZ_ind hZ_meas hb hZ_herm hZ_mean hZ_bdd hσ hV ht
    (Or.inr ‹Nonempty d›)

private lemma le_norm_smul_one_of_isHermitian {𝕜 d : Type*} [RCLike 𝕜] [Fintype d]
    [DecidableEq d] {V : Matrix d d 𝕜} (hV : V.IsHermitian) :
    V ≤ ‖V‖ • (1 : Matrix d d 𝕜) := by
  have hfin := V.finite_real_spectrum
  conv_lhs => rw [← cfc_id' ℝ V hV.isSelfAdjoint]
  rw [show ‖V‖ • (1 : Matrix d d 𝕜) = cfc (fun _ : ℝ ↦ ‖V‖) V by
      rw [cfc_const ‖V‖ V hV.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]]
  exact cfc_mono (fun x hx ↦ (le_abs_self x).trans (abs_mem_spectrum_le_norm_hmb hV hx))
    (hfin.continuousOn _) (hfin.continuousOn _)

/-- **Hermitian Matrix Bernstein inequality (Loewner matrix variance bound form)**: if
`∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V` in the Loewner order, then the two-sided operator-norm tail
bound holds with scalar variance proxy `‖V‖`. -/
theorem hermitian_matrix_bernstein_norm_of_le {𝕜 d ι Ω : Type*} [RCLike 𝕜] [Fintype d]
    [DecidableEq d] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → Matrix d d 𝕜} (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_herm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    {V : Matrix d d 𝕜} (hV : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V)
    {t : ℝ} (ht : 0 ≤ t) (hnd : 0 < t ∨ Nonempty d) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (‖V‖ + b * t / 3)) := by
  have hMh : (∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ).IsHermitian :=
    isHermitian_finsetSum_hmb fun i hi ↦ isHermitian_integral_hmb
      (integrable_sq_hmb (hZ_meas i) (hZ_bdd i hi)) ((hZ_herm i hi).mono fun _ ↦ isHermitian_sq_hmb)
  have hVh : V.IsHermitian :=
    (add_sub_cancel (∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ) V) ▸
      hMh.add (Matrix.le_iff.mp hV).isHermitian
  exact hermitian_matrix_bernstein_norm hZ_ind hZ_meas hb hZ_herm hZ_mean hZ_bdd (norm_nonneg V)
    (hV.trans (le_norm_smul_one_of_isHermitian hVh)) ht hnd

end TailInequalities

/-! ### 3. Concrete Complex `Fin 2` Witness and `Fin 0` Sharpness Counterexample -/

section Witnesses

/-- **Positive complex non-commuting witness on `Matrix (Fin 2) (Fin 2) ℂ`**: for Rademacher-signed
Pauli matrices `Z 0 ω = ε₀(ω) • σ_y` and `Z 1 ω = ε₁(ω) • σ_z` over `Fin 2 → Bool`, the summands
are non-commuting, genuinely complex Hermitian, centered, unit-norm with total variance `2 • 1`,
attain exact tail probability `1` at `t = 1` (satisfying the Matrix Bernstein bound), and satisfy
a strictly nontrivial tail bound `< 1` at `t = 4`. -/
theorem hermitian_matrix_bernstein_witness_fin_two :
    ∃ (μ : Measure (Fin 2 → Bool)) (Z : Fin 2 → (Fin 2 → Bool) → Matrix (Fin 2) (Fin 2) ℂ),
      IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧ (∀ i, AEMeasurable (Z i) μ) ∧
        (∀ i ω, (Z i ω).IsHermitian) ∧ (∀ ω, Z 0 ω * Z 1 ω ≠ Z 1 ω * Z 0 ω) ∧
        (∀ i, ∫ ω, Z i ω ∂μ = 0) ∧ (∀ i ω, ‖Z i ω‖ ≤ (1 : ℝ)) ∧
        ∑ i : Fin 2, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
        μ.real {ω | (1 : ℝ) ≤ ‖∑ i : Fin 2, Z i ω‖} = 1 ∧
        μ.real {ω | (1 : ℝ) ≤ ‖∑ i : Fin 2, Z i ω‖} ≤
          2 * (Fintype.card (Fin 2) : ℝ) *
            Real.exp (-((1 : ℝ) ^ 2 / 2) / (2 + 1 * 1 / 3)) ∧
        μ.real {ω | (4 : ℝ) ≤ ‖∑ i : Fin 2, Z i ω‖} ≤
          2 * (Fintype.card (Fin 2) : ℝ) *
            Real.exp (-((4 : ℝ) ^ 2 / 2) / (2 + 1 * 4 / 3)) ∧
        2 * (Fintype.card (Fin 2) : ℝ) *
          Real.exp (-((4 : ℝ) ^ 2 / 2) / (2 + 1 * 4 / 3)) < 1 := by
  let μBool : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hμBool_prob : IsProbabilityMeasure μBool := ⟨by
    rw [smul_apply, Measure.count_univ]
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat,
      ENat.toENNReal_ofNat, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let μ : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ μBool)
  let rad : Bool → ℝ := fun b ↦ if b then 1 else -1
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun i ↦
    if i = 0 then Matrix.of ![![0, -Complex.I], ![Complex.I, 0]]
    else Matrix.of ![![1, 0], ![0, -1]]
  let Z : Fin 2 → (Fin 2 → Bool) → Matrix (Fin 2) (Fin 2) ℂ := fun i ω ↦ (rad (ω i)) • A i
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hZ_ind : iIndepFun Z μ :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ μBool) (X := fun i b ↦ (rad b) • A i)
      (fun i ↦ (measurable_of_finite _).aemeasurable)
  have hZ_meas : ∀ i, AEMeasurable (Z i) μ := fun i ↦ (measurable_of_finite (Z i)).aemeasurable
  have hZ_herm : ∀ i ω, (Z i ω).IsHermitian := fun i ω ↦ by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · cases hω : ω 0 <;> ext r c <;> fin_cases r <;> fin_cases c <;>
        simp [Z, rad, A, hω, Complex.conj_I]
    · cases hω : ω 1 <;> ext r c <;> fin_cases r <;> fin_cases c <;> simp [Z, rad, A, hω]
  have hZ_noncomm : ∀ ω, Z 0 ω * Z 1 ω ≠ Z 1 ω * Z 0 ω := fun ω h ↦ by
    have h01 := congrArg Complex.im (congr_fun₂ h 0 1)
    cases h0 : ω 0 <;> cases h1 : ω 1 <;>
      simp [Z, rad, A, h0, h1, Matrix.mul_apply, Fin.sum_univ_two] at h01 <;> norm_num at h01
  have hZ_mean : ∀ i, ∫ ω, Z i ω ∂μ = 0 := fun i ↦ by
    have hev : MeasurePreserving (fun ω : Fin 2 → Bool ↦ ω i) μ μBool :=
      measurePreserving_eval (fun _ : Fin 2 ↦ μBool) i
    have hint : ∫ ω, (rad (ω i)) • A i ∂μ = ∫ b, (rad b) • A i ∂μBool := by
      rw [← hev.map_eq,
        integral_map hev.measurable.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
    change ∫ ω, (rad (ω i)) • A i ∂μ = 0
    rw [hint, integral_fintype Integrable.of_finite]
    simp only [Fintype.sum_bool, rad, ↓reduceIte, Bool.false_eq_true, one_smul, neg_smul,
      Measure.real, μBool, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
    module
  have hZ_bdd : ∀ i ω, ‖Z i ω‖ ≤ (1 : ℝ) := fun i ω ↦ by
    have hgram : (Z i ω)ᴴ * Z i ω = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · cases hω : ω 0 <;> ext r c <;> fin_cases r <;> fin_cases c <;>
          simp [Z, rad, A, hω, Matrix.mul_apply, Fin.sum_univ_two]
      · cases hω : ω 1 <;> ext r c <;> fin_cases r <;> fin_cases c <;>
          simp [Z, rad, A, hω, Matrix.mul_apply, Fin.sum_univ_two]
    have hsq := l2_opNorm_conjTranspose_mul_self (Z i ω)
    rw [hgram, norm_one] at hsq
    nlinarith [norm_nonneg (Z i ω)]
  have hV : ∑ i : Fin 2, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hsq_one : ∀ i ω, (Z i ω) ^ 2 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := fun i ω ↦ by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · cases hω : ω 0 <;> ext r c <;> fin_cases r <;> fin_cases c <;>
          simp [sq, Z, rad, A, hω, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]
      · cases hω : ω 1 <;> ext r c <;> fin_cases r <;> fin_cases c <;>
          simp [sq, Z, rad, A, hω, Matrix.mul_apply, Fin.sum_univ_two]
    have heq : ∑ i : Fin 2, ∫ ω, (Z i ω) ^ 2 ∂μ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp_rw [hsq_one, integral_const, probReal_univ, one_smul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
    exact heq.le
  have hsum_norm : ∀ ω, ‖∑ i : Fin 2, Z i ω‖ * ‖∑ i : Fin 2, Z i ω‖ = 2 := fun ω ↦ by
    have hgram : (∑ i : Fin 2, Z i ω)ᴴ * (∑ i : Fin 2, Z i ω) =
        (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      cases h0 : ω 0 <;> cases h1 : ω 1 <;> ext r c <;> fin_cases r <;> fin_cases c <;>
        simp [Fin.sum_univ_two, Z, rad, A, h0, h1, Matrix.mul_apply, Complex.I_mul_I] <;>
        norm_num
    have hsq := l2_opNorm_conjTranspose_mul_self (∑ i : Fin 2, Z i ω)
    rw [hgram, norm_smul, norm_one, mul_one,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    exact hsq.symm
  have huniv : {ω | (1 : ℝ) ≤ ‖∑ i : Fin 2, Z i ω‖} = Set.univ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    nlinarith [hsum_norm ω, norm_nonneg (∑ i : Fin 2, Z i ω)]
  have hprob1 : μ.real {ω | (1 : ℝ) ≤ ‖∑ i : Fin 2, Z i ω‖} = 1 := by
    rw [huniv, probReal_univ]
  have htail1 := hermitian_matrix_bernstein_norm hZ_ind hZ_meas (by norm_num : (0 : ℝ) ≤ 1)
    (fun i _ ↦ Filter.Eventually.of_forall (hZ_herm i)) (fun i _ ↦ hZ_mean i)
    (fun i _ ↦ Filter.Eventually.of_forall (hZ_bdd i)) (by norm_num : (0 : ℝ) ≤ 2) hV
    (by norm_num : (0 : ℝ) ≤ 1) (Or.inl (by norm_num))
  have htail4 := hermitian_matrix_bernstein_norm hZ_ind hZ_meas (by norm_num : (0 : ℝ) ≤ 1)
    (fun i _ ↦ Filter.Eventually.of_forall (hZ_herm i)) (fun i _ ↦ hZ_mean i)
    (fun i _ ↦ Filter.Eventually.of_forall (hZ_bdd i)) (by norm_num : (0 : ℝ) ≤ 2) hV
    (by norm_num : (0 : ℝ) ≤ 4) (Or.inl (by norm_num))
  have hlt1 : 2 * (Fintype.card (Fin 2) : ℝ) *
      Real.exp (-((4 : ℝ) ^ 2 / 2) / (2 + 1 * 4 / 3)) < 1 := by
    rw [show -((4 : ℝ) ^ 2 / 2) / (2 + 1 * 4 / 3) = -12 / 5 by norm_num,
      Fintype.card_fin, Nat.cast_ofNat]
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have he2 : (4 : ℝ) < Real.exp 2 := by
      rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]; nlinarith
    have hexp_lt : Real.exp (-12 / 5) < 1 / 4 := by
      rw [show (-12 : ℝ) / 5 = -(12 / 5) by ring, Real.exp_neg, one_div]
      exact inv_strictAnti₀ (by norm_num) (he2.trans (Real.exp_lt_exp.mpr (by norm_num)))
    linarith
  exact ⟨μ, Z, hμ_prob, hZ_ind, hZ_meas, hZ_herm, hZ_noncomm, hZ_mean, hZ_bdd, hV,
    hprob1, htail1, htail4, hlt1⟩

/-- **Sharpness counterexample on `IsEmpty (Fin 0)` at `t = 0`**: when `d = Fin 0` and `t = 0`,
all matrix hypotheses of `hermitian_matrix_bernstein_norm` hold with `b = 0` and `σSq = 0`, yet the
tail bound fails (`1 > 0`), showing `0 < t ∨ Nonempty d` is necessary. -/
theorem not_hermitian_matrix_bernstein_norm_of_isEmpty_zero {𝕜 : Type*} [RCLike 𝕜] :
    let μ : Measure (Fin 1 → Unit) := Measure.pi (fun _ : Fin 1 ↦ Measure.dirac ())
    let Z : Fin 1 → (Fin 1 → Unit) → Matrix (Fin 0) (Fin 0) 𝕜 := fun _ _ ↦ 0
    let s : Finset (Fin 1) := ∅
    IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧ (∀ i, AEMeasurable (Z i) μ) ∧
      (∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian) ∧ (∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0) ∧
      (∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (0 : ℝ)) ∧
      ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ (0 : ℝ) • (1 : Matrix (Fin 0) (Fin 0) 𝕜) ∧
      ¬ (μ.real {ω | (0 : ℝ) ≤ ‖∑ i ∈ s, Z i ω‖} ≤
        2 * (Fintype.card (Fin 0) : ℝ) * Real.exp (-((0 : ℝ) ^ 2 / 2) / (0 + 0 * 0 / 3))) := by
  intro μ Z s
  have hμ : IsProbabilityMeasure μ := inferInstance
  have hind : iIndepFun Z μ :=
    iIndepFun_pi (μ := fun _ : Fin 1 ↦ Measure.dirac ())
      (X := fun _ (_ : Unit) ↦ (0 : Matrix (Fin 0) (Fin 0) 𝕜)) (fun _ ↦ aemeasurable_const)
  refine ⟨hμ, hind, fun _ ↦ aemeasurable_const,
    fun _ h ↦ False.elim (Finset.notMem_empty _ h),
    fun _ h ↦ False.elim (Finset.notMem_empty _ h),
    fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp [s], fun hle ↦ ?_⟩
  have huniv : {ω | (0 : ℝ) ≤ ‖∑ i ∈ s, Z i ω‖} = Set.univ := by ext ω; simp
  rw [huniv, probReal_univ, Fintype.card_fin] at hle
  norm_num at hle

end Witnesses

end Matrix
