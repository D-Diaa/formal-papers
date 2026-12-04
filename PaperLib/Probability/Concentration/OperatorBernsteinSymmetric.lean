module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Independence.Basic
public import PaperLib.Analysis.OperatorIdeal.OperatorPowers
public import PaperLib.Probability.Concentration.OperatorBernsteinCompression

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Normed.Algebra.Exponential
import PaperLib.Analysis.Matrix.LiebConcavity
import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass

/-!
# Symmetric and Rectangular Operator Bernstein Inequalities

Intrinsic-dimension Bernstein concentration inequalities for independent centered random bounded
operators on arbitrary real Hilbert spaces using only standard Lean axioms:

1. `ProbabilityTheory.mgf_compressed_clamped_le`: finite-dimensional compressed master MGF bound
   via Lieb concavity and Tropp's intrinsic-dimension trace-exponential inequality.
2. `ProbabilityTheory.scalar_bernstein_opt` and `ProbabilityTheory.markov_norm_of_psi_both`:
   scalar Bernstein parameter optimization and two-sided matrix Markov inequality.
3. `ProbabilityTheory.operator_bernstein_selfAdjoint` and
   `ProbabilityTheory.operator_bernstein_selfAdjoint_le`: symmetric centered Operator Bernstein
   inequalities on arbitrary real Hilbert spaces.
4. `ProbabilityTheory.blockDiagCLM`, `ProbabilityTheory.hermitianDilationCLM`,
   `ProbabilityTheory.operator_bernstein_rectangular`, and
   `ProbabilityTheory.operator_bernstein_rectangular_le`: rectangular centered Operator Bernstein
   inequalities via Hermitian dilation on `WithLp 2 (V × W)`.
-/

public section

noncomputable section

open Finset MeasureTheory NormedSpace ProbabilityTheory Set Filter
open scoped ENNReal InnerProductSpace MatrixOrder Matrix.Norms.L2Operator Topology

namespace ProbabilityTheory

/-! ### Section 1: Master MGF bound, scalar optimization, and symmetric Operator Bernstein -/

section SelfAdjointBernstein

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private lemma integrable_sum_local {Ω E κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {s : Finset κ} {f : κ → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical induction s using Finset.induction with
  | empty => simp
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_local {Ω E κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset κ} {f : κ → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical induction s using Finset.induction with
  | empty => simp
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s'))
      (integrable_sum_local fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma norm_exp_le_real {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (h1 : ‖(1 : 𝔸)‖ ≤ 1) (x : 𝔸) : ‖exp x‖ ≤ Real.exp ‖x‖ := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  exact TauCeti.norm_exp_le_exp_norm h1 x

private lemma continuous_exp_real {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] : Continuous (exp : 𝔸 → 𝔸) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  exact NormedSpace.exp_continuous

private lemma norm_one_matrix_le {d : Type*} [Fintype d] [DecidableEq d] :
    ‖(1 : Matrix d d ℝ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]; change ‖Matrix.toLpLin 2 2 (1 : Matrix d d ℝ) v‖ ≤ ‖v‖
  rw [Matrix.toLpLin_apply, Matrix.one_mulVec, WithLp.toLp_ofLp]

private lemma posSemidef_finsetSum {d κ : Type*} {s : Finset κ}
    {f : κ → Matrix d d ℝ} (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical induction s using Finset.induction with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isSymm_integral_matrix {d Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Matrix d d ℝ} (hA : Integrable A μ)
    (hsym : ∀ᵐ ω ∂μ, (A ω).IsSymm) : (∫ ω, A ω ∂μ).IsSymm := by
  let trT : Matrix d d ℝ →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose, map_add' := Matrix.transpose_add, map_smul' := fun _ _ ↦ by simp }
  change trT (∫ ω, A ω ∂μ) = ∫ ω, A ω ∂μ; rw [← trT.integral_comp_comm hA]
  exact integral_congr_ae hsym

private lemma exp_sub_one_div_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (Real.exp x - 1) / x ≤ (Real.exp y - 1) / y := by
  have hsum (z : ℝ) (hz : 0 < z) :
      HasSum (fun n : ℕ ↦ z ^ n / ((n + 1).factorial : ℝ)) ((Real.exp z - 1) / z) := by
    have h0 : HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℝ)) (Real.exp z) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp z
    rw [← hasSum_nat_add_iff' 1] at h0
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h0
    exact (h0.div_const z).congr_fun fun n ↦ by rw [pow_succ, div_div, mul_div_mul_right _ _ hz.ne']
  rw [← (hsum x hx).tsum_eq, ← (hsum y (lt_of_lt_of_le hx hxy)).tsum_eq]
  exact Summable.tsum_le_tsum (fun n ↦ div_le_div_of_nonneg_right
    (pow_le_pow_left₀ hx.le hxy n) (by positivity)) (hsum x hx).summable
    (hsum y (lt_of_lt_of_le hx hxy)).summable

private lemma trace_exp_sub_one_le_of_posSemidef_bounds {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℝ} (hH : H.PosSemidef) {T U : ℝ} (hT : H.trace ≤ T) (hU : ‖H‖ ≤ U)
    (hUpos : 0 < U) : (exp H - 1).trace ≤ T * ((Real.exp U - 1) / U) := by
  have htr_nn : 0 ≤ H.trace := by
    rw [hH.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.sum_nonneg fun i _ ↦ hH.eigenvalues_nonneg i
  by_cases hH0 : H = 0
  · subst hH0; simp only [NormedSpace.exp_zero, sub_self, Matrix.trace_zero]
    exact mul_nonneg (htr_nn.trans hT)
      (div_nonneg (sub_nonneg.mpr (Real.one_le_exp hUpos.le)) hUpos.le)
  · have hHn : 0 < ‖H‖ := norm_pos_iff.mpr hH0
    have htr := hH.trace_exp_smul_sub_one_le 1
    rw [one_smul, one_mul, Matrix.intrinsicDim_def] at htr
    calc (exp H - 1).trace ≤ H.trace / ‖H‖ * (Real.exp ‖H‖ - 1) := htr
      _ = H.trace * ((Real.exp ‖H‖ - 1) / ‖H‖) := by ring
      _ ≤ T * ((Real.exp U - 1) / U) := mul_le_mul hT (exp_sub_one_div_mono hHn hU)
          (div_nonneg (sub_nonneg.mpr (Real.one_le_exp hHn.le)) hHn.le) (htr_nn.trans hT)

private lemma norm_le_trace_of_posSemidef {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℝ} (hH : H.PosSemidef) : ‖H‖ ≤ H.trace := by
  by_cases hH0 : H = 0
  · simp [hH0]
  · have h1 := hH.one_le_intrinsicDim_of_ne_zero hH0
    rw [Matrix.intrinsicDim_def, one_le_div (norm_pos_iff.mpr hH0)] at h1; exact h1

/-- Master finite-dimensional compressed MGF bound for sums of independent bounded self-adjoint
random operators satisfying even-moment domination. -/
theorem mgf_compressed_clamped_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)]
    [DecidableEq ι] (b : HilbertBasis ι ℝ V) (F : Finset ι) {N : ℕ} (hN : 0 < N)
    {Y : Fin N → Ω → (V →L[ℝ] V)} (hIndep : iIndepFun Y μ)
    (hY_asm : ∀ i, AEStronglyMeasurable (Y i) μ) (hYs : ∀ i, ∀ᵐ ω ∂μ, IsSelfAdjoint (Y i ω))
    {M : ℝ} (hM : 0 < M) (hYb : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ M)
    {V_op : V →L[ℝ] V} (hV_pos : V_op.IsPositive) (hV_tr : V_op.nuclearENorm < ⊤)
    (hV_norm : 0 < ‖V_op‖) {a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    (hmean : ∀ i, ∫ ω, Y i ω ∂μ ≤ a • V_op)
    (hmom : ∀ i (m : ℕ), 1 ≤ m →
      ∫ ω, (Y i ω) ^ (2 * m) ∂μ ≤ (((Nat.factorial (2 * m) : ℝ) * R ^ (2 * m - 2)) / 2) • V_op)
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (hθR : θ₀ * R < 1) :
    let g := θ₀ * a + (3 / 2 : ℝ) * θ₀ ^ 2 / (2 * (1 - θ₀ * R))
    let err := (N : ℝ) * θ₀ ^ 2 * Real.exp (θ₀ * M) *
      ∑' l : {l : ι // l ∉ F}, ⟪b l.1, V_op (b l.1)⟫_ℝ
    ∫ ω, (exp (∑ i : Fin N, θ₀ • compF b F (Y i ω)) - 1).trace ∂μ ≤
      ((N : ℝ) * g * V_op.operatorTrace + err) *
        ((Real.exp ((N : ℝ) * g * ‖V_op‖ + err) - 1) / ((N : ℝ) * g * ‖V_op‖ + err)) := by
  intro g err
  have hg_pos : 0 < g := by
    have : 0 < (3 / 2 : ℝ) * θ₀ ^ 2 / (2 * (1 - θ₀ * R)) := by positivity
    linarith [mul_nonneg hθ₀.le ha]
  let Z : Fin N → Ω → Matrix F F ℝ := fun i ω ↦ θ₀ • compF b F (Y i ω)
  have hZ_ind : iIndepFun Z μ := hIndep.comp (fun _ A ↦ θ₀ • compF b F A)
    (fun _ ↦ ((compF b F).continuous.const_smul θ₀).measurable)
  have hZ_meas (i : Fin N) : AEMeasurable (Z i) μ :=
    ((compF b F).continuous.const_smul θ₀).measurable.comp_aemeasurable (hY_asm i).aemeasurable
  have hZ_symm (i : Fin N) : ∀ᵐ ω ∂μ, (Z i ω).IsSymm := by
    filter_upwards [hYs i] with ω hω; exact (isSymm_compF b F hω).smul θ₀
  have hZ_bdd (i : Fin N) : ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ θ₀ * M := by
    filter_upwards [hYb i] with ω hω
    rw [show Z i ω = θ₀ • compF b F (Y i ω) from rfl, norm_smul, Real.norm_of_nonneg hθ₀.le]
    exact mul_le_mul_of_nonneg_left ((norm_compF_le b F _).trans hω) hθ₀.le
  have hmaster := Matrix.integral_trace_exp_add_sum_le hZ_ind hZ_meas
    (s := Finset.univ) (fun i _ ↦ hZ_symm i) (fun i _ ↦ hZ_bdd i) Matrix.isSymm_zero
  simp only [zero_add] at hmaster
  have hstep (i : Fin N) : ∃ E : Matrix F F ℝ, E.PosSemidef ∧
      cfc Real.log (∫ ω, exp (Z i ω) ∂μ) ≤ g • compF b F V_op + E ∧
      E.trace ≤ θ₀ ^ 2 * Real.exp (θ₀ * M) * ∑' l : {l : ι // l ∉ F}, ⟪b l.1, V_op (b l.1)⟫_ℝ := by
    have hExpY_int : Integrable (fun ω ↦ exp (θ₀ • Y i ω)) μ :=
      Integrable.of_bound (continuous_exp_real.comp_aestronglyMeasurable
        ((hY_asm i).const_smul θ₀)) (Real.exp (θ₀ * M)) (by
          filter_upwards [hYb i] with ω hω
          refine (norm_exp_le_real ContinuousLinearMap.norm_id_le _).trans
            (Real.exp_le_exp.mpr ?_)
          rw [norm_smul, Real.norm_of_nonneg hθ₀.le]
          exact mul_le_mul_of_nonneg_left hω hθ₀.le)
    have hExpZ_int : Integrable (fun ω ↦ exp (Z i ω)) μ :=
      Integrable.of_bound (continuous_exp_real.measurable.comp_aemeasurable
        (hZ_meas i)).aestronglyMeasurable (Real.exp (θ₀ * M)) (by
          filter_upwards [hZ_bdd i] with ω hω
          exact (norm_exp_le_real norm_one_matrix_le _).trans (Real.exp_le_exp.mpr hω))
    let D : Matrix F F ℝ := (∫ ω, exp (Z i ω) ∂μ) - compF b F (∫ ω, exp (θ₀ • Y i ω) ∂μ)
    have hD_symm : D.IsSymm := by
      have h1 : (∫ ω, exp (Z i ω) ∂μ).IsSymm := isSymm_integral_matrix hExpZ_int (by
        filter_upwards [hZ_symm i] with ω hω
        let _ : NormedAlgebra ℝ (Matrix F F ℝ) := Matrix.l2OpNormedAlgebraReal
        exact Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_iff_isSelfAdjoint.mpr (by
          rw [← CFC.real_exp_eq_normedSpace_exp
            (Matrix.isHermitian_iff_isSelfAdjoint.mp (Matrix.isHermitian_iff_isSymm.mpr hω))]
          exact cfc_predicate Real.exp (Z i ω))))
      have h2 : (compF b F (∫ ω, exp (θ₀ • Y i ω) ∂μ)).IsSymm := by
        rw [← (compF b F).integral_comp_comm hExpY_int]
        exact isSymm_integral_matrix ((compF b F).integrable_comp hExpY_int) (by
          filter_upwards [hYs i] with ω hω
          have hsa : IsSelfAdjoint (exp (θ₀ • Y i ω)) := by
            rw [← CFC.real_exp_eq_normedSpace_exp (IsSelfAdjoint.smul (star_trivial θ₀) hω)]
            exact cfc_predicate Real.exp (θ₀ • Y i ω)
          exact isSymm_compF b F hsa)
      exact h1.sub h2
    have hD : D.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hD_symm
    let E : Matrix F F ℝ := cfc (abs : ℝ → ℝ) D
    have hE_psd : E.PosSemidef := by
      rw [← Matrix.nonneg_iff_posSemidef]; exact cfc_nonneg fun x _ ↦ abs_nonneg x
    have hD_le_E : D ≤ E := by
      rw [← cfc_id ℝ D]; exact cfc_mono (fun x _ ↦ le_abs_self x) continuousOn_id
        continuous_abs.continuousOn
    have hle1 : ∫ ω, exp (Z i ω) ∂μ ≤ compF b F (∫ ω, exp (θ₀ • Y i ω) ∂μ) + E :=
      sub_le_iff_le_add'.mp hD_le_E
    have hle2 : compF b F (∫ ω, exp (θ₀ • Y i ω) ∂μ) ≤ 1 + g • compF b F V_op := by
      simpa only [map_add, compF_one, map_smul] using compF_mono b F
        (integral_exp_smul_le_of_even_moments (hY_asm i) (hYs i) (hYb i)
          hV_pos hR (hmean i) (hmom i) hθ₀.le hθR)
    have hRHS_herm : (g • compF b F V_op + E).IsHermitian :=
      (((posSemidef_compF b F hV_pos).smul hg_pos.le).add hE_psd).isHermitian
    have hlog : cfc Real.log (∫ ω, exp (Z i ω) ∂μ) ≤ g • compF b F V_op + E :=
      (Matrix.cfc_log_le_cfc_log_of_le
        (Matrix.posDef_integral_exp_real (hZ_meas i) (hZ_symm i) (hZ_bdd i))
        ((hle1.trans ((add_le_add hle2 le_rfl).trans_eq (add_assoc _ _ _))).trans
          (Matrix.one_add_le_exp_of_isHermitian hRHS_herm))).trans_eq hRHS_herm.cfc_log_exp
    refine ⟨E, hE_psd, hlog, ?_⟩
    let v : F → EuclideanSpace ℝ F := fun k ↦ hD.eigenvectorBasis k
    let s : F → ℝ := fun k ↦ if 0 ≤ hD.eigenvalues k then 1 else -1
    let linL : Matrix F F ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun M₀ ↦ ∑ k : F, s k * dotProduct (star (v k).ofLp) (M₀.mulVec (v k).ofLp)
        map_add' := fun _ _ ↦ by
          simp only [Matrix.add_mulVec, dotProduct_add, mul_add, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by
          simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, RingHom.id_apply,
            Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    have hE_tr_eq : E.trace = linL D := by
      rw [hD.trace_cfc abs]
      change ∑ k : F, |hD.eigenvalues k| =
        ∑ k : F, s k * dotProduct (star (v k).ofLp) (D.mulVec (v k).ofLp)
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have heig : dotProduct (star (v k).ofLp) (D.mulVec (v k).ofLp) = hD.eigenvalues k := by
        have hmul := hD.mulVec_eigenvectorBasis k
        change dotProduct (star (hD.eigenvectorBasis k).ofLp)
          (D.mulVec (hD.eigenvectorBasis k).ofLp) = _
        rw [hmul, dotProduct_smul, smul_eq_mul,
          show dotProduct (star (hD.eigenvectorBasis k).ofLp) (hD.eigenvectorBasis k).ofLp =
            ⟪hD.eigenvectorBasis k, hD.eigenvectorBasis k⟫_ℝ by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm],
          real_inner_self_eq_norm_sq, hD.eigenvectorBasis.orthonormal.1 k, one_pow, mul_one]
      rw [heig]; dsimp only [s]; split_ifs with h0
      · rw [abs_of_nonneg h0, one_mul]
      · push Not at h0; rw [abs_of_neg h0, neg_one_mul]
    have hD_int : D = ∫ ω, (exp (Z i ω) - compF b F (exp (θ₀ • Y i ω))) ∂μ := by
      rw [integral_sub hExpZ_int ((compF b F).integrable_comp hExpY_int),
        (compF b F).integral_comp_comm hExpY_int]
    have hYsq_int : Integrable (fun ω ↦ (Y i ω) ^ 2) μ :=
      Integrable.of_bound ((continuous_pow 2).comp_aestronglyMeasurable (hY_asm i)) (M ^ 2)
        (by filter_upwards [hYb i] with ω hω; exact norm_pow_clm_le_exact hω 2)
    have ⟨_, hsum_ae, htail_all⟩ := ae_support_and_tail_bound b hV_pos hV_tr (hY_asm i) (hYs i)
      hYsq_int zero_le_one (by simpa using hmom i 1 le_rfl)
    have ⟨hint_tail, htail_bd⟩ := htail_all F; rw [one_mul] at htail_bd
    have hsub_int : Integrable (fun ω ↦ exp (Z i ω) - compF b F (exp (θ₀ • Y i ω))) μ :=
      hExpZ_int.sub ((compF b F).integrable_comp hExpY_int)
    rw [hE_tr_eq, hD_int, ← linL.integral_comp_comm hsub_int]
    calc ∫ ω, linL (exp (Z i ω) - compF b F (exp (θ₀ • Y i ω))) ∂μ
        ≤ ∫ ω, θ₀ ^ 2 * Real.exp (θ₀ * M) *
            ∑' l : {l : ι // l ∉ F}, ⟪b l.1, ((Y i ω) ^ 2) (b l.1)⟫_ℝ ∂μ :=
          integral_mono_ae (linL.integrable_comp hsub_int) (hint_tail.const_mul _) (by
              filter_upwards [hYs i, hYb i, hsum_ae] with ω hωs hωb hωsum
              exact sum_sgn_quad_exp_compF_sub_le b F hM hθ₀.le hD.eigenvectorBasis.orthonormal
                (fun k ↦ by dsimp only [s]; split_ifs <;> norm_num) hωs hωb hωsum)
      _ = θ₀ ^ 2 * Real.exp (θ₀ * M) *
            ∫ ω, ∑' l : {l : ι // l ∉ F}, ⟪b l.1, ((Y i ω) ^ 2) (b l.1)⟫_ℝ ∂μ :=
          integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left htail_bd (by positivity)
  choose E hE_psd hterm hE_tr using hstep
  set H : Matrix F F ℝ := ∑ i : Fin N, (g • compF b F V_op + E i)
  have hH_psd : H.PosSemidef := posSemidef_finsetSum fun i _ ↦
    ((posSemidef_compF b F hV_pos).smul hg_pos.le).add (hE_psd i)
  have hsum_symm : (∑ i : Fin N, cfc Real.log (∫ ω, exp (Z i ω) ∂μ)).IsSymm := by
    have h1 (i : Fin N) : (cfc Real.log (∫ ω, exp (Z i ω) ∂μ)).IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp
        (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))
    induction (Finset.univ : Finset (Fin N)) using Finset.induction with
    | empty => simp [Matrix.IsSymm]
    | @insert a s ha ih => rw [Finset.sum_insert ha]; exact (h1 a).add ih
  have hE_sum : ∑ i : Fin N, (E i).trace ≤ err :=
    (Finset.sum_le_sum fun i _ ↦ hE_tr i).trans_eq (by
      simp [err, Finset.sum_const, nsmul_eq_mul, mul_assoc])
  have hH_tr : H.trace ≤ (N : ℝ) * g * V_op.operatorTrace + err := by
    have hH_eq : H.trace = (N : ℝ) * g * (compF b F V_op).trace + ∑ i : Fin N, (E i).trace := by
      have h1 : H.trace = ∑ i : Fin N, (g * (compF b F V_op).trace + (E i).trace) := by
        simp [H, Matrix.trace_sum, Matrix.trace_add]
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_assoc]
    rw [hH_eq]
    linarith [mul_le_mul_of_nonneg_left (compF_trace_le_operatorTrace b F hV_pos hV_tr)
      (mul_nonneg (Nat.cast_nonneg N) hg_pos.le)]
  have hH_norm : ‖H‖ ≤ (N : ℝ) * g * ‖V_op‖ + err := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin N, ‖g • compF b F V_op + E i‖
        ≤ ∑ i : Fin N, (g * ‖V_op‖ + (E i).trace) := Finset.sum_le_sum fun i _ ↦
          (norm_add_le _ _).trans (add_le_add (by
            rw [norm_smul, Real.norm_of_nonneg hg_pos.le]
            exact mul_le_mul_of_nonneg_left (norm_compF_le b F V_op) hg_pos.le)
            (norm_le_trace_of_posSemidef (hE_psd i)))
      _ ≤ (N : ℝ) * g * ‖V_op‖ + err := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← mul_assoc]; linarith
  have hU_pos : 0 < (N : ℝ) * g * ‖V_op‖ + err := by
    have herr_nn : 0 ≤ err := mul_nonneg (by positivity) (tsum_nonneg fun l ↦ by
      simpa [real_inner_comm] using hV_pos.inner_nonneg_left (b l.1))
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hterm_pos : 0 < (N : ℝ) * g * ‖V_op‖ := by positivity
    linarith
  let trCLM : Matrix F F ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := Matrix.trace, map_add' := Matrix.trace_add, map_smul' := fun _ _ ↦ by simp }
  have hint_exp : Integrable (fun ω ↦ (exp (∑ i : Fin N, Z i ω)).trace) μ := by
    have hsum_m : AEMeasurable (fun ω ↦ ∑ i : Fin N, Z i ω) μ := by
      have : ∀ s : Finset (Fin N), AEMeasurable (fun ω ↦ ∑ i ∈ s, Z i ω) μ := fun s ↦ by
        induction s using Finset.induction with
        | empty => exact aemeasurable_const
        | @insert a s' ha ih => simp_rw [Finset.sum_insert ha]; exact (hZ_meas a).add ih
      exact this Finset.univ
    have hsum_b : ∀ᵐ ω ∂μ, ‖∑ i : Fin N, Z i ω‖ ≤ (N : ℝ) * (θ₀ * M) := by
      filter_upwards [(ae_ball_iff (Finset.univ : Finset (Fin N)).countable_toSet).mpr
        fun i _ ↦ hZ_bdd i] with ω hω
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi ↦ hω i hi).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]))
    exact trCLM.integrable_comp (Integrable.of_bound
      (continuous_exp_real.measurable.comp_aemeasurable hsum_m).aestronglyMeasurable
      (Real.exp ((N : ℝ) * (θ₀ * M))) (by
        filter_upwards [hsum_b] with ω hω
        exact (norm_exp_le_real norm_one_matrix_le _).trans (Real.exp_le_exp.mpr hω)))
  have hlhs : ∫ ω, (exp (∑ i : Fin N, Z i ω) - 1).trace ∂μ =
      (∫ ω, (exp (∑ i : Fin N, Z i ω)).trace ∂μ) - (1 : Matrix F F ℝ).trace := by
    simp_rw [Matrix.trace_sub]
    rw [integral_sub hint_exp (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [hlhs]
  exact (sub_le_sub_right (hmaster.trans (Matrix.trace_exp_le_of_le_real hsum_symm
    (Finset.sum_le_sum fun i _ ↦ hterm i))) _).trans (by
      rw [← Matrix.trace_sub]
      exact trace_exp_sub_one_le_of_posSemidef_bounds hH_psd hH_tr hH_norm hU_pos)

/-- Scalar Laplace-parameter optimization yielding the intrinsic-dimension Bernstein threshold. -/
theorem scalar_bernstein_opt {N : ℕ} (hN : 0 < N) {R σ δ d : ℝ}
    (hR : 0 < R) (hσ : 0 < σ) (hδ : 0 < δ) (hδ1 : δ < 1) (hd : 1 ≤ d) :
    let β := Real.log (4 * d / δ)
    let t := 4 * R * β / (N : ℝ) + 2 * σ * Real.sqrt (2 * β / (N : ℝ))
    ∃ θ : ℝ, 0 < θ ∧ (θ / (N : ℝ)) * R < 1 ∧ 0 < Real.exp (θ * t) - 1 - θ * t ∧
      2 * d * (Real.exp ((N : ℝ) * ((3 / 2 : ℝ) * (θ / (N : ℝ)) ^ 2 /
        (2 * (1 - (θ / (N : ℝ)) * R))) * σ ^ 2) - 1) / (Real.exp (θ * t) - 1 - θ * t) ≤ δ := by
  intro β t
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h4lt : (4 : ℝ) < 4 * d / δ := by rw [lt_div_iff₀ hδ]; nlinarith
  have hlog4 : (1 : ℝ) < Real.log 4 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4)]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  have hβ_gt1 : 1 < β := hlog4.trans (Real.log_lt_log (by norm_num) h4lt)
  have hβ_pos : 0 < β := by linarith
  have ht_pos : 0 < t := by positivity
  let denom : ℝ := (3 / 2 : ℝ) * σ ^ 2 + R * t; have hdenom_pos : 0 < denom := by positivity
  let θ : ℝ := (N : ℝ) * t / denom; have hθ_pos : 0 < θ := by positivity
  have hθR : (θ / (N : ℝ)) * R < 1 := by
    rw [show θ / (N : ℝ) * R = R * t / denom by
        simp only [θ]; field_simp [hNpos.ne', hdenom_pos.ne'],
      div_lt_one hdenom_pos]
    dsimp only [denom]; nlinarith [sq_pos_of_pos hσ]
  let u : ℝ := (N : ℝ) * t ^ 2 / (2 * denom)
  have hθt : θ * t = 2 * u := by simp only [θ, u]; field_simp [hdenom_pos.ne']
  have hmgf_eq : (N : ℝ) * ((3 / 2 : ℝ) * (θ / (N : ℝ)) ^ 2 /
      (2 * (1 - (θ / (N : ℝ)) * R))) * σ ^ 2 = u := by
    have h1sub : 1 - (θ / (N : ℝ)) * R = (3 / 2 : ℝ) * σ ^ 2 / denom := by
      simp only [θ, denom]; field_simp [hNpos.ne', hdenom_pos.ne']; ring
    rw [h1sub]; simp only [θ, u]; field_simp [hNpos.ne', hdenom_pos.ne', hσ.ne']
  have hu_ge_β : β ≤ u := by
    have h2d_pos : (0 : ℝ) < 2 * denom := by positivity
    rw [show β ≤ u ↔ β * (2 * denom) ≤ (N : ℝ) * t ^ 2 from le_div_iff₀ h2d_pos]
    let A : ℝ := 4 * R * β / (N : ℝ); let B : ℝ := 2 * σ * Real.sqrt (2 * β / (N : ℝ))
    have hNB2 : (N : ℝ) * B ^ 2 = 8 * β * σ ^ 2 := by
      simp only [B]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hNpos.ne']; ring
    have hNA : (N : ℝ) * A = 4 * R * β := by simp only [A]; field_simp [hNpos.ne']
    have hNt2 : (N : ℝ) * t ^ 2 = 8 * β * σ ^ 2 + 4 * β * R * A + 8 * β * R * B := by
      calc (N : ℝ) * (A + B) ^ 2
          = (N : ℝ) * B ^ 2 + ((N : ℝ) * A) * A + 2 * ((N : ℝ) * A) * B := by ring
        _ = 8 * β * σ ^ 2 + 4 * β * R * A + 8 * β * R * B := by rw [hNB2, hNA]; ring
    have h2βd : β * (2 * denom) = 3 * β * σ ^ 2 + 2 * β * R * A + 2 * β * R * B := by
      simp only [denom, t, A, B]; ring
    rw [h2βd, hNt2]; nlinarith [mul_nonneg hβ_pos.le (sq_nonneg σ),
      mul_nonneg (mul_nonneg hβ_pos.le hR.le) (by positivity : 0 ≤ A),
      mul_nonneg (mul_nonneg hβ_pos.le hR.le) (by positivity : 0 ≤ B)]
  have hden_pos : 0 < Real.exp (θ * t) - 1 - θ * t := by
    linarith [Real.add_one_lt_exp (ne_of_gt (mul_pos hθ_pos ht_pos))]
  refine ⟨θ, hθ_pos, hθR, hden_pos, ?_⟩; rw [hmgf_eq, hθt]
  have hratio := Matrix.exp_mul_exp_sub_one_le_two_mul_exp_two_mul (by linarith : 2 / 5 ≤ u)
  have hstep1 : (Real.exp u - 1) / (Real.exp (2 * u) - 1 - 2 * u) ≤ 2 * Real.exp (-u) := by
    rw [div_le_iff₀ (by rwa [← hθt]), Real.exp_neg,
      show 2 * (Real.exp u)⁻¹ * (Real.exp (2 * u) - 1 - 2 * u) =
        (2 * (Real.exp (2 * u) - 1 - 2 * u)) / Real.exp u by ring]
    exact (le_div_iff₀ (Real.exp_pos u)).mpr (by linarith)
  have hexp_β : Real.exp (-u) ≤ δ / (4 * d) := by
    calc Real.exp (-u) ≤ Real.exp (-β) := Real.exp_le_exp.mpr (neg_le_neg hu_ge_β)
      _ = (Real.exp β)⁻¹ := Real.exp_neg β
      _ = δ / (4 * d) := by rw [Real.exp_log (by positivity), inv_div]
  calc 2 * d * (Real.exp u - 1) / (Real.exp (2 * u) - 1 - 2 * u)
      = 2 * d * ((Real.exp u - 1) / (Real.exp (2 * u) - 1 - 2 * u)) := by ring
    _ ≤ 2 * d * (2 * Real.exp (-u)) := mul_le_mul_of_nonneg_left hstep1 (by positivity)
    _ ≤ 2 * d * (2 * (δ / (4 * d))) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hexp_β zero_le_two) (by positivity)
    _ = δ := by field_simp [(show (0 : ℝ) < d by linarith).ne']; ring

private lemma trace_exp_sub_one_sub_eq_sum_local {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsHermitian) (θ : ℝ) :
    (exp (θ • A) - 1 - θ • A).trace =
      ∑ i : d, (Real.exp (θ * hA.eigenvalues i) - 1 - θ * hA.eigenvalues i) := by
  have hcA : (θ • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]
  have h1 : (exp (θ • A)).trace = ∑ i : d, Real.exp (θ * hA.eigenvalues i) := by
    let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
    rw [← CFC.real_exp_eq_normedSpace_exp hcA.isSelfAdjoint,
      ← cfc_comp_smul θ Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint, hA.trace_cfc]
    rfl
  rw [Matrix.trace_sub, Matrix.trace_sub, h1, Matrix.trace_one, Matrix.trace_smul, smul_eq_mul,
    hA.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq, Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Two-sided matrix Markov inequality using the convex test function
`H ↦ (exp H - 1 - H).trace`. -/
theorem markov_norm_of_psi_both {d Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → Matrix d d ℝ} (hW_int : Integrable W μ) (hWs : ∀ᵐ ω ∂μ, (W ω).IsSymm)
    {B : ℝ} (hWb : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ B) {θ t C : ℝ} (hθ : 0 < θ) (ht : 0 < t)
    (hpsi : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ∫ ω, (exp (θ • (sgn • W ω)) - 1 - θ • (sgn • W ω)).trace ∂μ ≤ C) :
    μ.real {ω | t < ‖W ω‖} ≤ 2 * C / (Real.exp (θ * t) - 1 - θ * t) := by
  let trCLM : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := Matrix.trace, map_add' := Matrix.trace_add, map_smul' := fun _ _ ↦ by simp }
  set ε : ℝ := Real.exp (θ * t) - 1 - θ * t
  have hden : 0 < ε := by linarith [Real.add_one_lt_exp (ne_of_gt (mul_pos hθ ht))]
  have hunion : μ.real {ω | t < ‖W ω‖} ≤
      μ.real {ω | t ≤ ((1 : ℝ) • W ω).lambdaMax} + μ.real {ω | t ≤ ((-1 : ℝ) • W ω).lambdaMax} := by
    have hsub : {ω | t < ‖W ω‖} ⊆
        ({ω | t ≤ ((1 : ℝ) • W ω).lambdaMax} ∪ {ω | t ≤ ((-1 : ℝ) • W ω).lambdaMax}) ∪
          {ω | ¬ (W ω).IsSymm} := fun ω hω ↦ by
      by_cases hsy : (W ω).IsSymm
      · left; have hle : t ≤ ‖W ω‖ := le_of_lt hω
        rw [hsy.l2_opNorm_eq_max_lambdaMax, le_max_iff] at hle
        simpa [one_smul, neg_one_smul] using hle
      · exact Or.inr hsy
    refine (measureReal_mono hsub (measure_ne_top μ _)).trans ((measureReal_union_le _ _).trans ?_)
    have hnull : μ.real {ω | ¬ (W ω).IsSymm} = 0 := by simp [Measure.real, ae_iff.mp hWs]
    rw [hnull, add_zero]; exact measureReal_union_le _ _
  have hside (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
      ε * μ.real {ω | t ≤ (sgn • W ω).lambdaMax} ≤ C := by
    have habs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    let W' : Ω → Matrix d d ℝ := fun ω ↦ sgn • W ω
    have hW'_int : Integrable W' μ := hW_int.smul sgn
    have hW's : ∀ᵐ ω ∂μ, (W' ω).IsSymm := by
      filter_upwards [hWs] with ω hω; exact hω.smul sgn
    have hexp_int : Integrable (fun ω ↦ (exp (θ • W' ω) - 1 - θ • W' ω).trace) μ :=
      trCLM.integrable_comp (((Integrable.of_bound
        (continuous_exp_real.measurable.comp_aemeasurable
          (hW'_int.aemeasurable.const_smul θ)).aestronglyMeasurable (Real.exp (θ * B)) (by
            filter_upwards [hWb] with ω hω
            refine (norm_exp_le_real norm_one_matrix_le _).trans (Real.exp_le_exp.mpr ?_)
            simp only [W', Pi.smul_apply, norm_smul, Real.norm_of_nonneg hθ.le, Real.norm_eq_abs,
              habs, one_mul]
            exact mul_le_mul_of_nonneg_left hω hθ.le)).sub
        (integrable_const 1)).sub (hW'_int.smul θ))
    have hsub : {ω | t ≤ (W' ω).lambdaMax} ⊆
        {ω | ε ≤ (exp (θ • W' ω) - 1 - θ • W' ω).trace} ∪ {ω | ¬ (W' ω).IsSymm} := fun ω hω ↦ by
      by_cases hsy : (W' ω).IsSymm
      · left; have hH := Matrix.isHermitian_iff_isSymm.mpr hsy
        have hne : Nonempty d := by
          by_contra h; have : IsEmpty d := not_nonempty_iff.mp h
          have hω' : t ≤ (W' ω).lambdaMax := hω
          rw [Matrix.lambdaMax_empty] at hω'; linarith
        obtain ⟨i₀, hi₀⟩ := hH.exists_eigenvalues_eq_lambdaMax
        rw [Set.mem_ofPred_eq, trace_exp_sub_one_sub_eq_sum_local hH θ]
        have ht_le_eig : t ≤ hH.eigenvalues i₀ := by rw [hi₀]; exact hω
        have hmono : ε ≤ Real.exp (θ * hH.eigenvalues i₀) - 1 - θ * hH.eigenvalues i₀ := by
          have h1 : Real.exp (θ * hH.eigenvalues i₀) =
              Real.exp (θ * t) * Real.exp (θ * hH.eigenvalues i₀ - θ * t) := by
            rw [← Real.exp_add, add_sub_cancel]
          nlinarith [Real.add_one_le_exp (θ * hH.eigenvalues i₀ - θ * t),
            Real.one_le_exp (mul_nonneg hθ.le ht.le),
            sub_nonneg.mpr (mul_le_mul_of_nonneg_left ht_le_eig hθ.le)]
        exact hmono.trans (Finset.single_le_sum
          (f := fun i ↦ Real.exp (θ * hH.eigenvalues i) - 1 - θ * hH.eigenvalues i)
          (fun i _ ↦ by linarith [Real.add_one_le_exp (θ * hH.eigenvalues i)]) (Finset.mem_univ i₀))
      · exact Or.inr hsy
    have hf_nn : 0 ≤ᵐ[μ] fun ω ↦ (exp (θ • W' ω) - 1 - θ • W' ω).trace := by
      filter_upwards [hW's] with ω hω
      change 0 ≤ (exp (θ • W' ω) - 1 - θ • W' ω).trace
      have hH := Matrix.isHermitian_iff_isSymm.mpr hω
      rw [trace_exp_sub_one_sub_eq_sum_local hH θ]
      exact Finset.sum_nonneg fun i _ ↦ by linarith [Real.add_one_le_exp (θ * hH.eigenvalues i)]
    have hnull' : μ.real {ω | ¬ (W' ω).IsSymm} = 0 := by simp [Measure.real, ae_iff.mp hW's]
    have hmeas_le : μ.real {ω | t ≤ (W' ω).lambdaMax} ≤
        μ.real {ω | ε ≤ (exp (θ • W' ω) - 1 - θ • W' ω).trace} := by
      refine (measureReal_mono hsub (measure_ne_top μ _)).trans
        ((measureReal_union_le _ _).trans ?_)
      rw [hnull', add_zero]
    exact ((mul_le_mul_of_nonneg_left hmeas_le hden.le).trans
      (mul_meas_ge_le_integral_of_nonneg hf_nn hexp_int ε)).trans (hpsi sgn hsgn)
  rw [le_div_iff₀ hden, mul_comm]
  exact (mul_le_mul_of_nonneg_left hunion hden.le).trans (by
    linarith [hside 1 (Or.inl rfl), hside (-1) (Or.inr rfl)])

/-- **Symmetric Operator Bernstein Inequality**: for `N > 0` independent centered self-adjoint
random operators `X : Fin N → Ω → (V →L[ℝ] V)` on a real Hilbert space `V` whose even moments are
dominated by `(((2 * m)! * R ^ (2 * m - 2)) / 2) • V_op` against a positive trace-class variance
operator `V_op` with `‖V_op‖ = σ ^ 2`, the empirical average satisfies the intrinsic-dimension
Bernstein tail bound with `β = Real.log (4 * V_op.operatorTrace / (δ * σ ^ 2))`. -/
theorem operator_bernstein_selfAdjoint {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)]
    {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → (V →L[ℝ] V)} (hIndep : iIndepFun X μ)
    (hSymm : ∀ i, ∀ᵐ ω ∂μ, IsSelfAdjoint (X i ω))
    (hInt1 : ∀ i, Integrable (X i) μ) (hMean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {V_op : V →L[ℝ] V} (hV_pos : V_op.IsPositive) (hV_tr : V_op.nuclearENorm < ⊤)
    {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) (hV_norm : ‖V_op‖ = σ ^ 2)
    (hMomInt : ∀ i (m : ℕ), 1 ≤ m → Integrable (fun ω ↦ (X i ω) ^ (2 * m)) μ)
    (hMom : ∀ i (m : ℕ), 1 ≤ m →
      (∫ ω, (X i ω) ^ (2 * m) ∂μ) ≤
        (((Nat.factorial (2 * m) : ℝ) * R ^ (2 * m - 2)) / 2) • V_op)
    {δ : ℝ} (hδ : 0 < δ) :
    let β := Real.log (4 * V_op.operatorTrace / (δ * σ ^ 2))
    let bound := 4 * R * β / (N : ℝ) + 2 * σ * Real.sqrt (2 * β / (N : ℝ))
    μ.real {ω | bound < ‖(N : ℝ)⁻¹ • ∑ i : Fin N, X i ω‖} ≤ δ := by
  intro β bound
  by_cases hδ1 : 1 ≤ δ
  · exact measureReal_le_one.trans hδ1
  push Not at hδ1
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hd_ge1 : 1 ≤ V_op.operatorTrace / σ ^ 2 := by
    rw [one_le_div hσ2_pos, ← hV_norm]
    exact ContinuousLinearMap.opNorm_le_operatorTrace_of_isPositive hV_pos hV_tr
  have hβ_eq : β = Real.log (4 * (V_op.operatorTrace / σ ^ 2) / δ) := by
    simp only [β]; congr 1; field_simp [hδ.ne', hσ2_pos.ne']
  obtain ⟨θ, hθ_pos, hθR, _, hopt⟩ := scalar_bernstein_opt hN hR hσ hδ hδ1 hd_ge1
  rw [← hβ_eq] at hopt
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hβ_pos : 0 < β := by rw [hβ_eq]; exact Real.log_pos (by rw [one_lt_div hδ]; nlinarith)
  have hbound_pos : 0 < bound := by positivity
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ V
  have hV_mem := TauCeti.mem_nuclearOperators_iff_mem_traceClass.mp
    (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mpr hV_tr)
  have hV_sum := (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hV_mem b).of_norm
  have hV_nn (j : w) : 0 ≤ ⟪b j, V_op (b j)⟫_ℝ := by
    simpa [real_inner_comm] using hV_pos.inner_nonneg_left (b j)
  obtain ⟨F, hF_mono, hF_union⟩ := exists_exhausting_finset_of_countable hV_sum.countable_support
  have htail_lim := tendsto_tail_tsum_zero hV_sum hV_nn subset_rfl hF_mono hF_union
  let θ₀ : ℝ := θ / (N : ℝ); have hθ₀_pos : 0 < θ₀ := div_pos hθ_pos hNpos
  let barY (M : ℕ) (ω : Ω) : V →L[ℝ] V :=
    (N : ℝ)⁻¹ • ∑ i : Fin N, clampOp ((M + 1 : ℕ) : ℝ) (X i ω)
  let cM (M : ℕ) : ℝ :=
    let a : ℝ := (((M + 1 : ℕ) : ℝ))⁻¹
    let g : ℝ := θ₀ * a + (3 / 2 : ℝ) * θ₀ ^ 2 / (2 * (1 - θ₀ * R))
    2 * ((V_op.operatorTrace / σ ^ 2) * (Real.exp ((N : ℝ) * g * σ ^ 2) - 1) +
      θ * a * V_op.operatorTrace) / (Real.exp (θ * bound) - 1 - θ * bound)
  have hM_bound (M : ℕ) : μ.real {ω | bound < ‖barY M ω‖} ≤ cM M := by
    let M' : ℝ := ((M + 1 : ℕ) : ℝ); have hM' : 0 < M' := by positivity
    let Y : Fin N → Ω → (V →L[ℝ] V) := fun i ω ↦ clampOp M' (X i ω)
    have hY_ind : iIndepFun Y μ := hIndep.comp (fun _ ↦ clampOp M') (fun _ ↦ measurable_clampOp M')
    have hY_asm (i : Fin N) :=
      aestronglyMeasurable_clampOp (hInt1 i).aestronglyMeasurable (hSymm i) M'
    have hYs (i : Fin N) : ∀ᵐ ω ∂μ, IsSelfAdjoint (Y i ω) :=
      Filter.Eventually.of_forall fun ω ↦ isSelfAdjoint_clampOp M' (X i ω)
    have hYb (i : Fin N) : ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ M' :=
      Filter.Eventually.of_forall fun ω ↦ norm_clampOp_le hM'.le (X i ω)
    have hY_int (i : Fin N) : Integrable (Y i) μ := Integrable.of_bound (hY_asm i) M' (hYb i)
    have hY_mean_upper (i : Fin N) : ∫ ω, Y i ω ∂μ ≤ M'⁻¹ • V_op := by
      have h1 := ContinuousLinearMap.integral_le_integral_of_ae_le ((hY_int i).sub (hInt1 i))
        ((hMomInt i 1 le_rfl).smul M'⁻¹) (by
          filter_upwards [hSymm i] with ω hω; simpa using (clampOp_sub_bounds hM' hω).2)
      simp only [Pi.sub_apply, Pi.smul_apply] at h1
      rw [integral_sub (hY_int i) (hInt1 i), hMean i, sub_zero, integral_smul] at h1
      exact h1.trans (smul_le_smul_of_nonneg_left (by simpa using hMom i 1 le_rfl) (by positivity))
    have hY_mean_lower (i : Fin N) : ∫ ω, -Y i ω ∂μ ≤ M'⁻¹ • V_op := by
      have h1 := ContinuousLinearMap.integral_le_integral_of_ae_le
        (((hMomInt i 1 le_rfl).smul M'⁻¹).neg) ((hY_int i).sub (hInt1 i)) (by
          filter_upwards [hSymm i] with ω hω; simpa using (clampOp_sub_bounds hM' hω).1)
      simp only [Pi.neg_apply, Pi.smul_apply, Pi.sub_apply] at h1
      rw [integral_neg, integral_smul, integral_sub (hY_int i) (hInt1 i), hMean i, sub_zero] at h1
      rw [integral_neg]
      exact (neg_le_neg h1).trans (by
        rw [neg_neg]
        exact smul_le_smul_of_nonneg_left (by simpa using hMom i 1 le_rfl) (by positivity))
    have hY_mom (i : Fin N) (m : ℕ) (hm : 1 ≤ m) :
        ∫ ω, (Y i ω) ^ (2 * m) ∂μ ≤ (((Nat.factorial (2 * m) : ℝ) * R ^ (2 * m - 2)) / 2) • V_op :=
      (ContinuousLinearMap.integral_le_integral_of_ae_le
        (Integrable.of_bound ((continuous_pow (2 * m)).comp_aestronglyMeasurable (hY_asm i))
          (M' ^ (2 * m)) (by filter_upwards [hYb i] with ω hω; exact norm_pow_clm_le_exact hω _))
        (hMomInt i m hm) (by
          filter_upwards [hSymm i] with ω hω; exact clampOp_pow_two_mul_le hM'.le m hω)).trans
        (hMom i m hm)
    let gM : ℝ := θ₀ * M'⁻¹ + (3 / 2 : ℝ) * θ₀ ^ 2 / (2 * (1 - θ₀ * R))
    have hgM_pos : 0 < gM := by
      have : 0 < (3 / 2 : ℝ) * θ₀ ^ 2 / (2 * (1 - θ₀ * R)) := by positivity
      linarith [show (0 : ℝ) ≤ θ₀ * M'⁻¹ by positivity]
    let cMk (k : ℕ) : ℝ :=
      let err := (N : ℝ) * θ₀ ^ 2 * Real.exp (θ₀ * M') *
        ∑' l : {l : w // l ∉ F k}, ⟪b l.1, V_op (b l.1)⟫_ℝ
      2 * (((N : ℝ) * gM * V_op.operatorTrace + err) *
          ((Real.exp ((N : ℝ) * gM * σ ^ 2 + err) - 1) / ((N : ℝ) * gM * σ ^ 2 + err)) +
        θ * M'⁻¹ * V_op.operatorTrace) / (Real.exp (θ * bound) - 1 - θ * bound)
    have hlim_k : Tendsto cMk atTop (𝓝 (cM M)) := by
      let errF : ℕ → ℝ := fun k ↦ (N : ℝ) * θ₀ ^ 2 * Real.exp (θ₀ * M') *
        ∑' l : {l : w // l ∉ F k}, ⟪b l.1, V_op (b l.1)⟫_ℝ
      have herr_lim : Tendsto errF atTop (𝓝 0) := by
        simpa [errF] using htail_lim.const_mul ((N : ℝ) * θ₀ ^ 2 * Real.exp (θ₀ * M'))
      have hU_lim : Tendsto (fun k ↦ (N : ℝ) * gM * σ ^ 2 + errF k) atTop
          (𝓝 ((N : ℝ) * gM * σ ^ 2)) := by
        simpa only [add_zero] using tendsto_const_nhds.add herr_lim
      have hT_lim : Tendsto (fun k ↦ (N : ℝ) * gM * V_op.operatorTrace + errF k) atTop
          (𝓝 ((N : ℝ) * gM * V_op.operatorTrace)) := by
        simpa only [add_zero] using tendsto_const_nhds.add herr_lim
      have hexpU : Tendsto (fun k ↦ Real.exp ((N : ℝ) * gM * σ ^ 2 + errF k) - 1) atTop
          (𝓝 (Real.exp ((N : ℝ) * gM * σ ^ 2) - 1)) :=
        ((Real.continuous_exp.tendsto _).comp hU_lim).sub tendsto_const_nhds
      have hprod := hT_lim.mul (hexpU.div hU_lim (by positivity : (N : ℝ) * gM * σ ^ 2 ≠ 0))
      have hcancel : (N : ℝ) * gM * V_op.operatorTrace *
          ((Real.exp ((N : ℝ) * gM * σ ^ 2) - 1) / ((N : ℝ) * gM * σ ^ 2)) =
          V_op.operatorTrace / σ ^ 2 * (Real.exp ((N : ℝ) * gM * σ ^ 2) - 1) := by
        field_simp [hNpos.ne', hgM_pos.ne', hσ2_pos.ne']
      have hlim_eq : 2 * (((N : ℝ) * gM * V_op.operatorTrace *
          ((Real.exp ((N : ℝ) * gM * σ ^ 2) - 1) / ((N : ℝ) * gM * σ ^ 2))) +
          θ * M'⁻¹ * V_op.operatorTrace) / (Real.exp (θ * bound) - 1 - θ * bound) = cM M := by
        rw [hcancel]
      rw [← hlim_eq]
      exact (((hprod.add tendsto_const_nhds).const_mul 2).div_const
        (Real.exp (θ * bound) - 1 - θ * bound))
    have hnorm_lim :
        ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ‖compF b (F k) (barY M ω)‖) atTop (𝓝 ‖barY M ω‖) := by
      have ht := tendsto_norm_compF_of_sum_ae b hV_pos hV_tr hF_mono hF_union
        hY_asm hYs (fun i ↦ Integrable.of_bound ((continuous_pow 2).comp_aestronglyMeasurable
          (hY_asm i)) (M' ^ 2)
            (by filter_upwards [hYb i] with ω hω; exact norm_pow_clm_le_exact hω 2))
        zero_le_one (fun i ↦ by simpa using hY_mom i 1 le_rfl) (D := fun _ ↦ 0)
        (fun _ ↦ IsSelfAdjoint.zero _) (fun _ _ _ ↦ rfl) (fun _ ↦ by simp [summable_zero])
      simpa only [sub_zero] using ht
    refine measureReal_gt_le_of_tendsto_ae hnorm_lim (fun k ↦ ?_) hlim_k
    let W : Ω → Matrix (F k) (F k) ℝ := fun ω ↦ compF b (F k) (barY M ω)
    have hWs : ∀ᵐ ω ∂μ, (W ω).IsSymm := Filter.Eventually.of_forall fun ω ↦ by
      refine isSymm_compF b (F k) (IsSelfAdjoint.smul (star_trivial _) ?_)
      induction (Finset.univ : Finset (Fin N)) using Finset.induction with
      | empty => simp
      | @insert a s ha ih => rw [Finset.sum_insert ha]; exact (isSelfAdjoint_clampOp M' _).add ih
    have hWb : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ M' := Filter.Eventually.of_forall fun ω ↦ by
      refine (norm_compF_le b (F k) _).trans ?_
      change ‖(N : ℝ)⁻¹ • ∑ i : Fin N, Y i ω‖ ≤ M'
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, Y i ω‖
          ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, M' := mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_clampOp_le hM'.le _))
            (by positivity)
        _ = M' := by simp [Finset.sum_const, nsmul_eq_mul, hNpos.ne']
    have hbar_int : Integrable (barY M) μ :=
      Integrable.smul (N : ℝ)⁻¹ (integrable_sum_local fun i _ ↦ hY_int i)
    have hW_int : Integrable W μ := (compF b (F k)).integrable_comp hbar_int
    refine markov_norm_of_psi_both hW_int hWs hWb hθ_pos hbound_pos fun sgn hsgn ↦ ?_
    have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    let sY : Fin N → Ω → (V →L[ℝ] V) := fun i ω ↦ sgn • Y i ω
    have hsY_ind : iIndepFun sY μ :=
      hY_ind.comp (fun _ A ↦ sgn • A) (fun _ ↦ measurable_const_smul _)
    have hsY_mean (i : Fin N) : ∫ ω, sY i ω ∂μ ≤ M'⁻¹ • V_op := by
      rcases hsgn with rfl | rfl
      · simpa [sY] using hY_mean_upper i
      · simpa [sY] using hY_mean_lower i
    have hmgf := mgf_compressed_clamped_le b (F k) hN hsY_ind
      (fun i ↦ (hY_asm i).const_smul sgn)
      (fun i ↦ by filter_upwards [hYs i] with ω hω; exact IsSelfAdjoint.smul (star_trivial sgn) hω)
      hM' (fun i ↦ by
        filter_upwards [hYb i] with ω hω
        rw [show sY i ω = sgn • Y i ω from rfl, norm_smul, Real.norm_eq_abs, hsgn_abs, one_mul]
        exact hω)
      hV_pos hV_tr (hV_norm.symm ▸ hσ2_pos) (by positivity) hR hsY_mean
      (fun i m hm ↦ by
        have hpow : ∀ ω, (sY i ω) ^ (2 * m) = (Y i ω) ^ (2 * m) := fun ω ↦ by
          simp only [sY, smul_pow, pow_mul, hsgn2, one_smul]
        simp_rw [hpow]; exact hY_mom i m hm) hθ₀_pos hθR
    rw [hV_norm] at hmgf
    have hsum_eq : ∀ ω, θ • (sgn • W ω) = ∑ i : Fin N, θ₀ • compF b (F k) (sY i ω) := fun ω ↦ by
      simp only [W, barY, Y, sY, map_smul, map_sum, Finset.smul_sum, smul_smul, θ₀]
      exact Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring
    let trCLM : Matrix (F k) (F k) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := Matrix.trace, map_add' := Matrix.trace_add, map_smul' := fun _ _ ↦ by simp }
    have hExp1_int : Integrable (fun ω ↦ (exp (θ • (sgn • W ω)) - 1).trace) μ :=
      trCLM.integrable_comp ((Integrable.of_bound
        (continuous_exp_real.measurable.comp_aemeasurable
          ((hW_int.aemeasurable.const_smul sgn).const_smul θ)).aestronglyMeasurable
        (Real.exp (θ * M')) (by
          filter_upwards [hWb] with ω hω
          refine (norm_exp_le_real norm_one_matrix_le _).trans (Real.exp_le_exp.mpr ?_)
          simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hθ_pos.le, Real.norm_eq_abs,
            hsgn_abs, one_mul]
          exact mul_le_mul_of_nonneg_left hω hθ_pos.le)).sub (integrable_const 1))
    have hW_tr_int : Integrable (fun ω ↦ (θ • (sgn • W ω)).trace) μ :=
      trCLM.integrable_comp ((hW_int.smul sgn).smul θ)
    have hsplit_int : ∫ ω, (exp (θ • (sgn • W ω)) - 1 - θ • (sgn • W ω)).trace ∂μ =
        (∫ ω, (exp (∑ i : Fin N, θ₀ • compF b (F k) (sY i ω)) - 1).trace ∂μ) -
          θ * (∫ ω, sgn • W ω ∂μ).trace := by
      have hsub_tr : ∀ ω, (exp (θ • (sgn • W ω)) - 1 - θ • (sgn • W ω)).trace =
          (exp (θ • (sgn • W ω)) - 1).trace - (θ • (sgn • W ω)).trace :=
        fun _ ↦ Matrix.trace_sub _ _
      simp_rw [hsub_tr]
      rw [integral_sub hExp1_int hW_tr_int]
      have htr_c := trCLM.integral_comp_comm ((hW_int.smul sgn).smul θ)
      change ∫ ω, (θ • (sgn • W ω)).trace ∂μ = (∫ ω, θ • (sgn • W ω) ∂μ).trace at htr_c
      rw [htr_c, integral_smul, Matrix.trace_smul, smul_eq_mul]
      simp_rw [hsum_eq]
    have htr_low : -(M'⁻¹ * V_op.operatorTrace) ≤ (∫ ω, sgn • W ω ∂μ).trace := by
      have hW_eq : ∫ ω, sgn • W ω ∂μ =
          compF b (F k) ((N : ℝ)⁻¹ • ∑ i : Fin N, ∫ ω, sY i ω ∂μ) := by
        have hEq : ∀ ω, sgn • W ω = compF b (F k) ((N : ℝ)⁻¹ • ∑ i : Fin N, sY i ω) := fun ω ↦ by
          simp only [W, barY, Y, sY, map_smul, map_sum, Finset.smul_sum, smul_smul]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          congr 1; ring
        simp_rw [hEq]
        have hsY_int (i : Fin N) : Integrable (sY i) μ := (hY_int i).smul sgn
        have hsum_int : Integrable (fun ω ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, sY i ω) μ :=
          Integrable.smul (N : ℝ)⁻¹ (integrable_sum_local fun i _ ↦ hsY_int i)
        rw [(compF b (F k)).integral_comp_comm hsum_int, integral_smul,
          integral_sum_local fun i _ ↦ hsY_int i]
      have hle_neg : -(M'⁻¹ • V_op) ≤ (N : ℝ)⁻¹ • ∑ i : Fin N, ∫ ω, sY i ω ∂μ := by
        have hlow (i : Fin N) : -(M'⁻¹ • V_op) ≤ ∫ ω, sY i ω ∂μ := by
          rcases hsgn with rfl | rfl
          · have h := hY_mean_lower i; rw [integral_neg] at h
            exact neg_le.mp (by simpa [sY] using h)
          · exact neg_le.mp (by simpa [sY, integral_neg] using hY_mean_upper i)
        have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hlow i
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ N] at hsum
        have := smul_le_smul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)
        rwa [smul_smul, inv_mul_cancel₀ hNpos.ne', one_smul] at this
      rw [hW_eq]
      have hpsd : (compF b (F k) ((N : ℝ)⁻¹ • ∑ i : Fin N, ∫ ω, sY i ω ∂μ) -
          compF b (F k) (-(M'⁻¹ • V_op))).PosSemidef :=
            Matrix.le_iff.mp (compF_mono b (F k) hle_neg)
      have htr_nn : 0 ≤ (compF b (F k) ((N : ℝ)⁻¹ • ∑ i : Fin N, ∫ ω, sY i ω ∂μ) -
          compF b (F k) (-(M'⁻¹ • V_op))).trace := by
        rw [hpsd.isHermitian.trace_eq_sum_eigenvalues]
        exact Finset.sum_nonneg fun i _ ↦ hpsd.eigenvalues_nonneg i
      rw [Matrix.trace_sub, map_neg, Matrix.trace_neg, sub_neg_eq_add,
        map_smul (compF b (F k)) M'⁻¹, Matrix.trace_smul, smul_eq_mul] at htr_nn
      linarith [mul_le_mul_of_nonneg_left (compF_trace_le_operatorTrace b (F k) hV_pos hV_tr)
        (by positivity : 0 ≤ M'⁻¹)]
    rw [hsplit_int]; nlinarith
  have hM_tend : ∀ᵐ ω ∂μ, Tendsto (fun M ↦ ‖barY M ω‖) atTop
      (𝓝 ‖(N : ℝ)⁻¹ • ∑ i : Fin N, X i ω‖) := by
    filter_upwards [(ae_ball_iff (Finset.univ : Finset (Fin N)).countable_toSet).mpr
      fun i _ ↦ hSymm i] with ω hωs
    let R₀ : ℕ := ⌈Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i : Fin N ↦ ‖X i ω‖)⌉₊
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨R₀, fun M hM ↦ ?_⟩)
    congr 1; simp only [barY]; congr 1
    refine Finset.sum_congr rfl fun i hi ↦ (clampOp_eq_self_of_norm_le (hωs i hi) ?_).symm
    exact ((Finset.le_sup' (fun j : Fin N ↦ ‖X j ω‖) hi).trans (Nat.le_ceil _)).trans
      (by exact_mod_cast hM.trans (Nat.le_succ M))
  have hcM_lim : Tendsto cM atTop (𝓝 (2 * (V_op.operatorTrace / σ ^ 2) *
      (Real.exp ((N : ℝ) * ((3 / 2 : ℝ) * θ₀ ^ 2 / (2 * (1 - θ₀ * R))) * σ ^ 2) - 1) /
        (Real.exp (θ * bound) - 1 - θ * bound))) := by
    have hinv : Tendsto (fun M : ℕ ↦ (((M + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
    have hg : Tendsto (fun M : ℕ ↦ θ₀ * (((M + 1 : ℕ) : ℝ))⁻¹ +
        (3 / 2 : ℝ) * θ₀ ^ 2 / (2 * (1 - θ₀ * R))) atTop
        (𝓝 ((3 / 2 : ℝ) * θ₀ ^ 2 / (2 * (1 - θ₀ * R)))) := by
      simpa using (hinv.const_mul θ₀).add tendsto_const_nhds
    have hexp := ((Real.continuous_exp.tendsto _).comp
      ((hg.const_mul (N : ℝ)).mul_const (σ ^ 2))).sub (tendsto_const_nhds (x := (1 : ℝ)))
    have hnum := ((hexp.const_mul (V_op.operatorTrace / σ ^ 2)).add
      ((hinv.const_mul θ).mul_const V_op.operatorTrace)).const_mul 2
    simpa only [cM, Function.comp_apply, mul_zero, zero_mul, add_zero, mul_assoc] using
      (hnum.div_const (Real.exp (θ * bound) - 1 - θ * bound))
  exact (measureReal_gt_le_of_tendsto_ae hM_tend hM_bound hcM_lim).trans hopt

/-- Lower-probability form of the symmetric Operator Bernstein inequality. -/
theorem operator_bernstein_selfAdjoint_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)]
    {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → (V →L[ℝ] V)} (hIndep : iIndepFun X μ)
    (hSymm : ∀ i, ∀ᵐ ω ∂μ, IsSelfAdjoint (X i ω))
    (hInt1 : ∀ i, Integrable (X i) μ) (hMean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {V_op : V →L[ℝ] V} (hV_pos : V_op.IsPositive) (hV_tr : V_op.nuclearENorm < ⊤)
    {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) (hV_norm : ‖V_op‖ = σ ^ 2)
    (hMomInt : ∀ i (m : ℕ), 1 ≤ m → Integrable (fun ω ↦ (X i ω) ^ (2 * m)) μ)
    (hMom : ∀ i (m : ℕ), 1 ≤ m →
      (∫ ω, (X i ω) ^ (2 * m) ∂μ) ≤
        (((Nat.factorial (2 * m) : ℝ) * R ^ (2 * m - 2)) / 2) • V_op)
    {δ : ℝ} (hδ : 0 < δ) :
    let β := Real.log (4 * V_op.operatorTrace / (δ * σ ^ 2))
    let bound := 4 * R * β / (N : ℝ) + 2 * σ * Real.sqrt (2 * β / (N : ℝ))
    1 - δ ≤ μ.real {ω | ‖(N : ℝ)⁻¹ • ∑ i : Fin N, X i ω‖ ≤ bound} := by
  intro β bound
  have htail := operator_bernstein_selfAdjoint hN hIndep hSymm hInt1 hMean hV_pos hV_tr
    hR hσ hV_norm hMomInt hMom hδ
  have hcov : Set.univ ⊆ {ω | ‖(N : ℝ)⁻¹ • ∑ i : Fin N, X i ω‖ ≤ bound} ∪
      {ω | bound < ‖(N : ℝ)⁻¹ • ∑ i : Fin N, X i ω‖} :=
    fun ω _ ↦ le_or_gt ‖(N : ℝ)⁻¹ • ∑ i : Fin N, X i ω‖ bound
  have huniv : (1 : ℝ) ≤ μ.real {ω | ‖(N : ℝ)⁻¹ • ∑ i : Fin N, X i ω‖ ≤ bound} +
      μ.real {ω | bound < ‖(N : ℝ)⁻¹ • ∑ i : Fin N, X i ω‖} := by
    rw [← probReal_univ (μ := μ)]
    exact (measureReal_mono hcov (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  linarith

end SelfAdjointBernstein

/-! ### Section 2: Rectangular Operator Bernstein inequality via Hermitian dilation -/

section RectangularBernstein

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

private def inl2CLM : V →L[ℝ] WithLp 2 (V × W) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ V W)

private def inr2CLM : W →L[ℝ] WithLp 2 (V × W) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ V W)

private def fst2CLM : WithLp 2 (V × W) →L[ℝ] V :=
  (ContinuousLinearMap.fst ℝ V W).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ V W).toContinuousLinearMap

private def snd2CLM : WithLp 2 (V × W) →L[ℝ] W :=
  (ContinuousLinearMap.snd ℝ V W).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ V W).toContinuousLinearMap

/-- Block-diagonal continuous linear operator on `WithLp 2 (V × W)` formed from operators on `V`
and `W`. -/
def blockDiagCLM (V_op : V →L[ℝ] V) (W_op : W →L[ℝ] W) :
    WithLp 2 (V × W) →L[ℝ] WithLp 2 (V × W) :=
  (inl2CLM (V := V) (W := W)).comp (V_op.comp fst2CLM) +
    (inr2CLM (V := V) (W := W)).comp (W_op.comp snd2CLM)

omit [CompleteSpace V] [CompleteSpace W] in
/-- Pointwise action of `blockDiagCLM` on `WithLp 2 (V × W)`. -/
@[simp]
theorem blockDiagCLM_apply (V_op : V →L[ℝ] V) (W_op : W →L[ℝ] W) (x : WithLp 2 (V × W)) :
    blockDiagCLM V_op W_op x = WithLp.toLp 2 (V_op (WithLp.ofLp x).1, W_op (WithLp.ofLp x).2) := by
  apply WithLp.ofLp_injective 2
  ext <;> simp [blockDiagCLM, inl2CLM, inr2CLM, fst2CLM, snd2CLM]

omit [CompleteSpace V] [CompleteSpace W] in
/-- Scalar multiplication distributes into the diagonal blocks of `blockDiagCLM`. -/
theorem blockDiagCLM_smul (c : ℝ) (V_op : V →L[ℝ] V) (W_op : W →L[ℝ] W) :
    c • blockDiagCLM V_op W_op = blockDiagCLM (c • V_op) (c • W_op) := by
  ext x; apply WithLp.ofLp_injective 2; simp [blockDiagCLM_apply]

/-- Hermitian dilation packaged as a continuous linear map from `V →L[ℝ] W` to bounded operators on
`WithLp 2 (V × W)`. -/
def hermitianDilationCLM :
    (V →L[ℝ] W) →L[ℝ] (WithLp 2 (V × W) →L[ℝ] WithLp 2 (V × W)) :=
  LinearMap.mkContinuous
    { toFun := ContinuousLinearMap.hermitianDilation
      map_add' := ContinuousLinearMap.hermitianDilation_add
      map_smul' := fun c A ↦ by simp [ContinuousLinearMap.hermitianDilation_smul] } 1
    fun A ↦ by rw [one_mul]; exact (ContinuousLinearMap.norm_hermitianDilation A).le

/-- Pointwise evaluation of `hermitianDilationCLM`. -/
@[simp]
theorem hermitianDilationCLM_apply (A : V →L[ℝ] W) :
    hermitianDilationCLM A = A.hermitianDilation := by rfl

omit [CompleteSpace V] [CompleteSpace W] in
/-- `blockDiagCLM V_op W_op` is positive whenever both `V_op` and `W_op` are positive. -/
theorem blockDiagCLM_isPositive {V_op : V →L[ℝ] V} {W_op : W →L[ℝ] W}
    (hV : V_op.IsPositive) (hW : W_op.IsPositive) : (blockDiagCLM V_op W_op).IsPositive := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [ContinuousLinearMap.coe_coe, blockDiagCLM_apply, WithLp.prod_inner_apply]
    have hVs : ⟪V_op (WithLp.ofLp x).1, (WithLp.ofLp y).1⟫_ℝ =
        ⟪(WithLp.ofLp x).1, V_op (WithLp.ofLp y).1⟫_ℝ := by
      simpa using hV.1 (WithLp.ofLp x).1 (WithLp.ofLp y).1
    have hWs : ⟪W_op (WithLp.ofLp x).2, (WithLp.ofLp y).2⟫_ℝ =
        ⟪(WithLp.ofLp x).2, W_op (WithLp.ofLp y).2⟫_ℝ := by
      simpa using hW.1 (WithLp.ofLp x).2 (WithLp.ofLp y).2
    rw [hVs, hWs]
  · simp only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real,
      blockDiagCLM_apply, WithLp.prod_inner_apply]
    exact add_nonneg (by simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using hV.2 _)
      (by simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using hW.2 _)

omit [CompleteSpace V] [CompleteSpace W] in
/-- `blockDiagCLM` is monotone in both arguments for the Loewner order. -/
theorem blockDiagCLM_le_blockDiagCLM {V₁ V₂ : V →L[ℝ] V} {W₁ W₂ : W →L[ℝ] W}
    (hV : V₁ ≤ V₂) (hW : W₁ ≤ W₂) : blockDiagCLM V₁ W₁ ≤ blockDiagCLM V₂ W₂ := by
  rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive]
  have hsub : blockDiagCLM V₂ W₂ - blockDiagCLM V₁ W₁ = blockDiagCLM (V₂ - V₁) (W₂ - W₁) := by
    ext x; apply WithLp.ofLp_injective 2; simp [blockDiagCLM_apply]
  rw [hsub]
  exact blockDiagCLM_isPositive (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hV))
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hW))

omit [CompleteSpace V] [CompleteSpace W] in
/-- Operator norm of a block-diagonal operator on `WithLp 2 (V × W)`. -/
theorem norm_blockDiagCLM (V_op : V →L[ℝ] V) (W_op : W →L[ℝ] W) :
    ‖blockDiagCLM V_op W_op‖ = max ‖V_op‖ ‖W_op‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg _)) fun x ↦ ?_
    have hsq : ‖blockDiagCLM V_op W_op x‖ ^ 2 ≤ (max ‖V_op‖ ‖W_op‖ * ‖x‖) ^ 2 := by
      rw [blockDiagCLM_apply, WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
      change ‖V_op (WithLp.ofLp x).1‖ ^ 2 + ‖W_op (WithLp.ofLp x).2‖ ^ 2 ≤
        max ‖V_op‖ ‖W_op‖ ^ 2 * (‖(WithLp.ofLp x).1‖ ^ 2 + ‖(WithLp.ofLp x).2‖ ^ 2)
      have h1 : ‖V_op (WithLp.ofLp x).1‖ ^ 2 ≤
          (max ‖V_op‖ ‖W_op‖) ^ 2 * ‖(WithLp.ofLp x).1‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) 2
      have h2 : ‖W_op (WithLp.ofLp x).2‖ ^ 2 ≤
          (max ‖V_op‖ ‖W_op‖) ^ 2 * ‖(WithLp.ofLp x).2‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) 2
      nlinarith
    have hmax_nn : 0 ≤ max ‖V_op‖ ‖W_op‖ := le_max_of_le_left (norm_nonneg _)
    nlinarith [norm_nonneg (blockDiagCLM V_op W_op x), mul_nonneg hmax_nn (norm_nonneg x)]
  · refine max_le (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_)
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_)
    · have hv : ‖blockDiagCLM V_op W_op (WithLp.toLp 2 (v, (0 : W)))‖ = ‖V_op v‖ := by
        rw [blockDiagCLM_apply]; simp
      have hn : ‖WithLp.toLp 2 (v, (0 : W))‖ = ‖v‖ := by simp
      rw [← hv, ← hn]; exact ContinuousLinearMap.le_opNorm _ _
    · have hw : ‖blockDiagCLM V_op W_op (WithLp.toLp 2 ((0 : V), w))‖ = ‖W_op w‖ := by
        rw [blockDiagCLM_apply]; simp
      have hn : ‖WithLp.toLp 2 ((0 : V), w)‖ = ‖w‖ := by simp
      rw [← hw, ← hn]; exact ContinuousLinearMap.le_opNorm _ _

/-- Nuclearity and trace additivity for `blockDiagCLM`. -/
theorem blockDiagCLM_nuclear_and_trace {V_op : V →L[ℝ] V} {W_op : W →L[ℝ] W}
    (hV_tr : V_op.nuclearENorm < ⊤) (hW_tr : W_op.nuclearENorm < ⊤) :
    (blockDiagCLM V_op W_op).nuclearENorm < ⊤ ∧
      (blockDiagCLM V_op W_op).operatorTrace = V_op.operatorTrace + W_op.operatorTrace := by
  let A₁ : WithLp 2 (V × W) →L[ℝ] WithLp 2 (V × W) :=
    (inl2CLM (V := V) (W := W)).comp (V_op.comp fst2CLM)
  let A₂ : WithLp 2 (V × W) →L[ℝ] WithLp 2 (V × W) :=
    (inr2CLM (V := V) (W := W)).comp (W_op.comp snd2CLM)
  have hV1 : (V_op.comp (fst2CLM (V := V) (W := W))).nuclearENorm < ⊤ := by
    have h := ContinuousLinearMap.nuclearENorm_comp_comp_le (ContinuousLinearMap.id ℝ V) V_op
      (fst2CLM (V := V) (W := W))
    rw [ContinuousLinearMap.id_comp] at h
    exact h.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hV_tr) eNorm_lt_top)
  have hW1 : (W_op.comp (snd2CLM (V := V) (W := W))).nuclearENorm < ⊤ := by
    have h := ContinuousLinearMap.nuclearENorm_comp_comp_le (ContinuousLinearMap.id ℝ W) W_op
      (snd2CLM (V := V) (W := W))
    rw [ContinuousLinearMap.id_comp] at h
    exact h.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hW_tr) eNorm_lt_top)
  have hA₁ : A₁.nuclearENorm < ⊤ :=
    (ContinuousLinearMap.nuclearENorm_comp_comp_le (inl2CLM (V := V) (W := W)) V_op
      (fst2CLM (V := V) (W := W))).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hV_tr) eNorm_lt_top)
  have hA₂ : A₂.nuclearENorm < ⊤ :=
    (ContinuousLinearMap.nuclearENorm_comp_comp_le (inr2CLM (V := V) (W := W)) W_op
      (snd2CLM (V := V) (W := W))).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hW_tr) eNorm_lt_top)
  refine ⟨(ContinuousLinearMap.nuclearENorm_add_le A₁ A₂).trans_lt (ENNReal.add_lt_top.mpr ⟨hA₁,
    hA₂⟩),
    ?_⟩
  have hm₁ := TauCeti.mem_nuclearOperators_iff_mem_traceClass.mp
    (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mpr hA₁)
  have hm₂ := TauCeti.mem_nuclearOperators_iff_mem_traceClass.mp
    (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mpr hA₂)
  rw [blockDiagCLM, ContinuousLinearMap.operatorTrace_add_of_mem_traceClass hm₁ hm₂,
    ContinuousLinearMap.operatorTrace_comp_comm hV1 inl2CLM,
    ContinuousLinearMap.operatorTrace_comp_comm hW1 inr2CLM]
  have h1 : (V_op.comp (fst2CLM (W := W))).comp inl2CLM = V_op := by
    ext v; simp [fst2CLM, inl2CLM]
  have h2 : (W_op.comp (snd2CLM (V := V))).comp inr2CLM = W_op := by
    ext w; simp [snd2CLM, inr2CLM]
  rw [h1, h2]

omit [CompleteSpace V] [CompleteSpace W] in
private def blkLeftCLM :
    (V →L[ℝ] V) →L[ℝ] (WithLp 2 (V × W) →L[ℝ] WithLp 2 (V × W)) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ blockDiagCLM A 0
      map_add' := fun A B ↦ by ext x; apply WithLp.ofLp_injective 2; simp [blockDiagCLM_apply]
      map_smul' := fun c A ↦ by ext x; apply WithLp.ofLp_injective 2; simp [blockDiagCLM_apply] }
    1 fun A ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, norm_blockDiagCLM, norm_zero, max_eq_left (norm_nonneg _)]

omit [CompleteSpace V] [CompleteSpace W] in
private def blkRightCLM :
    (W →L[ℝ] W) →L[ℝ] (WithLp 2 (V × W) →L[ℝ] WithLp 2 (V × W)) :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ blockDiagCLM 0 B
      map_add' := fun A B ↦ by ext x; apply WithLp.ofLp_injective 2; simp [blockDiagCLM_apply]
      map_smul' := fun c B ↦ by ext x; apply WithLp.ofLp_injective 2; simp [blockDiagCLM_apply] }
    1 fun B ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, norm_blockDiagCLM, norm_zero, max_eq_right (norm_nonneg _)]

omit [CompleteSpace V] [CompleteSpace W] in
private lemma blockDiagCLM_eq_add_blk (A : V →L[ℝ] V) (B : W →L[ℝ] W) :
    blockDiagCLM A B = blkLeftCLM A + blkRightCLM B := by
  ext x; apply WithLp.ofLp_injective 2; simp [blkLeftCLM, blkRightCLM, blockDiagCLM_apply]

omit [CompleteSpace V] [CompleteSpace W] in
/-- Bochner integrability of a block-diagonal operator family. -/
theorem integrable_blockDiagCLM {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Ω → (V →L[ℝ] V)} {B : Ω → (W →L[ℝ] W)}
    (hA : Integrable A μ) (hB : Integrable B μ) :
    Integrable (fun ω ↦ blockDiagCLM (A ω) (B ω)) μ := by
  have h1 : (fun ω ↦ blockDiagCLM (A ω) (B ω)) =
      fun ω ↦ blkLeftCLM (V := V) (W := W) (A ω) + blkRightCLM (V := V) (W := W) (B ω) :=
    funext fun ω ↦ blockDiagCLM_eq_add_blk (A ω) (B ω)
  have hA' : Integrable (fun ω ↦ blkLeftCLM (V := V) (W := W) (A ω)) μ :=
    (blkLeftCLM (V := V) (W := W)).integrable_comp hA
  have hB' : Integrable (fun ω ↦ blkRightCLM (V := V) (W := W) (B ω)) μ :=
    (blkRightCLM (V := V) (W := W)).integrable_comp hB
  rw [h1]
  exact hA'.add hB'

/-- Bochner integration commutes with `blockDiagCLM`. -/
theorem integral_blockDiagCLM {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Ω → (V →L[ℝ] V)} {B : Ω → (W →L[ℝ] W)}
    (hA : Integrable A μ) (hB : Integrable B μ) :
    ∫ ω, blockDiagCLM (A ω) (B ω) ∂μ = blockDiagCLM (∫ ω, A ω ∂μ) (∫ ω, B ω ∂μ) := by
  have h1 : (fun ω ↦ blockDiagCLM (A ω) (B ω)) =
      fun ω ↦ blkLeftCLM (V := V) (W := W) (A ω) + blkRightCLM (V := V) (W := W) (B ω) :=
    funext fun ω ↦ blockDiagCLM_eq_add_blk (A ω) (B ω)
  have hA' : Integrable (fun ω ↦ blkLeftCLM (V := V) (W := W) (A ω)) μ :=
    (blkLeftCLM (V := V) (W := W)).integrable_comp hA
  have hB' : Integrable (fun ω ↦ blkRightCLM (V := V) (W := W) (B ω)) μ :=
    (blkRightCLM (V := V) (W := W)).integrable_comp hB
  rw [h1, blockDiagCLM_eq_add_blk, integral_add hA' hB',
    (blkLeftCLM (V := V) (W := W)).integral_comp_comm hA,
    (blkRightCLM (V := V) (W := W)).integral_comp_comm hB]

/-- Even powers of the Hermitian dilation are block-diagonal with blocks `(A^* ∘L A)^m` and
`(A ∘L A^*)^m`. -/
theorem hermitianDilation_pow_two_mul_eq (A : V →L[ℝ] W) (m : ℕ) :
    A.hermitianDilation ^ (2 * m) = blockDiagCLM ((A.adjoint ∘L A) ^ m) ((A ∘L A.adjoint) ^ m) := by
  ext x; apply WithLp.ofLp_injective 2
  simp [ContinuousLinearMap.hermitianDilation_pow_two_mul_apply, blockDiagCLM_apply]

/-- **Rectangular Operator Bernstein Inequality**: for `N > 0` independent centered random bounded
operators `X : Fin N → Ω → (V →L[ℝ] W)` between real Hilbert spaces whose symmetric moments
`(X_i^* ∘L X_i)^m` and `(X_i ∘L X_i^*)^m` are dominated by `(((2 * m)! * R ^ (2 * m - 2)) / 2)`
times positive trace-class operators `V_op` and `W_op` with `max ‖V_op‖ ‖W_op‖ = σ ^ 2`, the
empirical average satisfies the intrinsic-dimension Bernstein tail bound with
`β = Real.log (4 * (V_op.operatorTrace + W_op.operatorTrace) / (δ * σ ^ 2))`. -/
theorem operator_bernstein_rectangular {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace (V →L[ℝ] W)] [BorelSpace (V →L[ℝ] W)]
    {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → (V →L[ℝ] W)} (hIndep : iIndepFun X μ)
    (hInt1 : ∀ i, Integrable (X i) μ)
    (hMean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {V_op : V →L[ℝ] V} {W_op : W →L[ℝ] W}
    (hV_pos : V_op.IsPositive) (hV_tr : V_op.nuclearENorm < ⊤)
    (hW_pos : W_op.IsPositive) (hW_tr : W_op.nuclearENorm < ⊤)
    {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) (hVW_norm : max ‖V_op‖ ‖W_op‖ = σ ^ 2)
    (hMomVInt : ∀ i (m : ℕ), 1 ≤ m → Integrable (fun ω ↦ ((X i ω).adjoint ∘L X i ω) ^ m) μ)
    (hMomWInt : ∀ i (m : ℕ), 1 ≤ m → Integrable (fun ω ↦ (X i ω ∘L (X i ω).adjoint) ^ m) μ)
    (hMomV : ∀ i (m : ℕ), 1 ≤ m →
      (∫ ω, ((X i ω).adjoint ∘L X i ω) ^ m ∂μ) ≤
        (((Nat.factorial (2 * m) : ℝ) * R ^ (2 * m - 2)) / 2) • V_op)
    (hMomW : ∀ i (m : ℕ), 1 ≤ m →
      (∫ ω, (X i ω ∘L (X i ω).adjoint) ^ m ∂μ) ≤
        (((Nat.factorial (2 * m) : ℝ) * R ^ (2 * m - 2)) / 2) • W_op)
    {δ : ℝ} (hδ : 0 < δ) :
    let β := Real.log (4 * (V_op.operatorTrace + W_op.operatorTrace) / (δ * σ ^ 2))
    let bound := 4 * R * β / (N : ℝ) + 2 * σ * Real.sqrt (2 * β / (N : ℝ))
    μ.real {ω | bound < ‖(N : ℝ)⁻¹ • ∑ i : Fin N, X i ω‖} ≤ δ := by
  intro β bound
  let _ : MeasurableSpace (WithLp 2 (V × W) →L[ℝ] WithLp 2 (V × W)) := borel _
  have : BorelSpace (WithLp 2 (V × W) →L[ℝ] WithLp 2 (V × W)) := ⟨rfl⟩
  let T : Fin N → Ω → (WithLp 2 (V × W) →L[ℝ] WithLp 2 (V × W)) :=
    fun i ω ↦ (X i ω).hermitianDilation
  have hT_ind : iIndepFun T μ :=
    hIndep.comp (fun _ ↦ hermitianDilationCLM) fun _ ↦ hermitianDilationCLM.continuous.measurable
  let U := blockDiagCLM V_op W_op
  have ⟨hU_tr, hU_trace⟩ := blockDiagCLM_nuclear_and_trace hV_tr hW_tr
  have hmain := operator_bernstein_selfAdjoint (X := T) (V_op := U) hN hT_ind
    (fun i ↦ Filter.Eventually.of_forall fun ω ↦
      ContinuousLinearMap.isSelfAdjoint_hermitianDilation _)
    (fun i ↦ hermitianDilationCLM.integrable_comp (hInt1 i))
    (fun i ↦ by
      change ∫ ω, hermitianDilationCLM (X i ω) ∂μ = 0
      rw [hermitianDilationCLM.integral_comp_comm (hInt1 i), hMean i, map_zero])
    (blockDiagCLM_isPositive hV_pos hW_pos) hU_tr hR hσ
    ((norm_blockDiagCLM V_op W_op).trans hVW_norm)
    (fun i m hm ↦ by
      simp_rw [T, hermitianDilation_pow_two_mul_eq]
      exact integrable_blockDiagCLM (hMomVInt i m hm) (hMomWInt i m hm))
    (fun i m hm ↦ by
      simp_rw [T, hermitianDilation_pow_two_mul_eq]
      rw [integral_blockDiagCLM (hMomVInt i m hm) (hMomWInt i m hm), blockDiagCLM_smul]
      exact blockDiagCLM_le_blockDiagCLM (hMomV i m hm) (hMomW i m hm)) hδ
  rw [hU_trace] at hmain
  refine le_trans (le_of_eq ?_) hmain
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  have hnorm_eq : ‖(N : ℝ)⁻¹ • ∑ i : Fin N, T i ω‖ = ‖(N : ℝ)⁻¹ • ∑ i : Fin N, X i ω‖ := by
    have : (N : ℝ)⁻¹ • ∑ i : Fin N, T i ω = ((N : ℝ)⁻¹ • ∑ i : Fin N, X i ω).hermitianDilation := by
      change (N : ℝ)⁻¹ • ∑ i : Fin N, hermitianDilationCLM (X i ω) =
        hermitianDilationCLM ((N : ℝ)⁻¹ • ∑ i : Fin N, X i ω)
      rw [map_smul, map_sum]
    rw [this, ContinuousLinearMap.norm_hermitianDilation]
  rw [hnorm_eq]

/-- Lower-probability form of the rectangular Operator Bernstein inequality. -/
theorem operator_bernstein_rectangular_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace (V →L[ℝ] W)] [BorelSpace (V →L[ℝ] W)]
    {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → (V →L[ℝ] W)} (hIndep : iIndepFun X μ)
    (hInt1 : ∀ i, Integrable (X i) μ)
    (hMean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {V_op : V →L[ℝ] V} {W_op : W →L[ℝ] W}
    (hV_pos : V_op.IsPositive) (hV_tr : V_op.nuclearENorm < ⊤)
    (hW_pos : W_op.IsPositive) (hW_tr : W_op.nuclearENorm < ⊤)
    {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) (hVW_norm : max ‖V_op‖ ‖W_op‖ = σ ^ 2)
    (hMomVInt : ∀ i (m : ℕ), 1 ≤ m → Integrable (fun ω ↦ ((X i ω).adjoint ∘L X i ω) ^ m) μ)
    (hMomWInt : ∀ i (m : ℕ), 1 ≤ m → Integrable (fun ω ↦ (X i ω ∘L (X i ω).adjoint) ^ m) μ)
    (hMomV : ∀ i (m : ℕ), 1 ≤ m →
      (∫ ω, ((X i ω).adjoint ∘L X i ω) ^ m ∂μ) ≤
        (((Nat.factorial (2 * m) : ℝ) * R ^ (2 * m - 2)) / 2) • V_op)
    (hMomW : ∀ i (m : ℕ), 1 ≤ m →
      (∫ ω, (X i ω ∘L (X i ω).adjoint) ^ m ∂μ) ≤
        (((Nat.factorial (2 * m) : ℝ) * R ^ (2 * m - 2)) / 2) • W_op)
    {δ : ℝ} (hδ : 0 < δ) :
    let β := Real.log (4 * (V_op.operatorTrace + W_op.operatorTrace) / (δ * σ ^ 2))
    let bound := 4 * R * β / (N : ℝ) + 2 * σ * Real.sqrt (2 * β / (N : ℝ))
    1 - δ ≤ μ.real {ω | ‖(N : ℝ)⁻¹ • ∑ i : Fin N, X i ω‖ ≤ bound} := by
  intro β bound
  have htail := operator_bernstein_rectangular hN hIndep hInt1 hMean hV_pos hV_tr
    hW_pos hW_tr hR hσ hVW_norm hMomVInt hMomWInt hMomV hMomW hδ
  have hcov : Set.univ ⊆ {ω | ‖(N : ℝ)⁻¹ • ∑ i : Fin N, X i ω‖ ≤ bound} ∪
      {ω | bound < ‖(N : ℝ)⁻¹ • ∑ i : Fin N, X i ω‖} :=
    fun ω _ ↦ le_or_gt ‖(N : ℝ)⁻¹ • ∑ i : Fin N, X i ω‖ bound
  have huniv : (1 : ℝ) ≤ μ.real {ω | ‖(N : ℝ)⁻¹ • ∑ i : Fin N, X i ω‖ ≤ bound} +
      μ.real {ω | bound < ‖(N : ℝ)⁻¹ • ∑ i : Fin N, X i ω‖} := by
    rw [← probReal_univ (μ := μ)]
    exact (measureReal_mono hcov (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  linarith

end RectangularBernstein

end ProbabilityTheory
