module

public import PaperLib.Probability.Concentration.OperatorBernsteinSymmetric

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Algebra.Exponential
import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass

/-!
# Operator Bernstein Inequalities on Real Hilbert Spaces

Intrinsic-dimension Bernstein concentration inequalities for sums of independent random bounded
operators on arbitrary real Hilbert spaces using only standard Lean axioms:

1. `ProbabilityTheory.operator_bernstein_selfAdjoint` and `operator_bernstein_selfAdjoint_le`
   (re-exported from `OperatorBernsteinSymmetric`): symmetric centered operators via spectral
   clamping, finite-dimensional compression, Lieb concavity, and Tropp's intrinsic-dimension
   trace-exponential bound.
2. `ProbabilityTheory.operator_bernstein_rectangular` and `operator_bernstein_rectangular_le`
   (re-exported from `OperatorBernsteinSymmetric`): rectangular centered operators via Hermitian
   dilation on `WithLp 2 (V × W)`.
3. `ProbabilityTheory.operator_bernstein_uncentered_sum`, `operator_bernstein_uncentered`, and
   `operator_bernstein_uncentered_le`: general uncentered operators via Rademacher symmetrization
   and convexity of `H ↦ (exp H - 1 - H).trace`.
4. `ProbabilityTheory.exists_operator_bernstein_witness`: nontrivial witness on
   `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open Finset MeasureTheory NormedSpace ProbabilityTheory Set Filter
open scoped ENNReal InnerProductSpace MatrixOrder Matrix.Norms.L2Operator Topology

namespace ProbabilityTheory

/-! ### Section 1: Rademacher symmetrization and uncentered self-adjoint helpers -/

section UncenteredHelpers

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

private def coinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_coinMeasure : IsProbabilityMeasure coinMeasure := by
  constructor; simp only [coinMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one]
  rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

private lemma measurePreserving_not_coinMeasure :
    MeasurePreserving Bool.not coinMeasure coinMeasure := by
  refine ⟨measurable_of_countable _, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_of_countable _) hs]
  simp only [coinMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hs.preimage (measurable_of_countable _))]
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp [ht, hf, add_comm]

private def radSign (b : Bool) : ℝ := if b then 1 else -1

private def radMeasure (N : ℕ) : Measure (Fin N → Bool) :=
  Measure.pi (fun _ : Fin N ↦ coinMeasure)

private lemma isProbabilityMeasure_radMeasure (N : ℕ) : IsProbabilityMeasure (radMeasure N) := by
  have := isProbabilityMeasure_coinMeasure; unfold radMeasure; infer_instance

private lemma integral_radSign_coinMeasure : ∫ b, radSign b ∂coinMeasure = 0 := by
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  rw [coinMeasure, integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [radSign]

private lemma integral_radSign_eval {N : ℕ} (i : Fin N) :
    ∫ ε : Fin N → Bool, radSign (ε i) ∂(radMeasure N) = 0 := by
  have := isProbabilityMeasure_coinMeasure
  have hmp := measurePreserving_eval (fun _ : Fin N ↦ coinMeasure) i
  have h1 : ∫ ε : Fin N → Bool, radSign (ε i) ∂(radMeasure N) =
      ∫ b : Bool, radSign b ∂((radMeasure N).map (Function.eval i)) :=
    (integral_map (measurable_pi_apply i).aemeasurable
      (measurable_of_countable radSign).aestronglyMeasurable).symm
  rw [h1, show radMeasure N = Measure.pi (fun _ : Fin N ↦ coinMeasure) from rfl, hmp.map_eq,
    integral_radSign_coinMeasure]

private lemma map_prod_map_aemeasurable {Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace α] [MeasurableSpace β] {ν : Measure Ω₁} {μ : Measure Ω₂}
    [SFinite μ] {f : Ω₁ → α} {g : Ω₂ → β}
    (hf : AEMeasurable f ν) (hg : AEMeasurable g μ) :
    (ν.prod μ).map (Prod.map f g) = (ν.map f).prod (μ.map g) := by
  have h1 : Prod.map f g =ᵐ[ν.prod μ] Prod.map (hf.mk f) (hg.mk g) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf.ae_eq_mk,
      Measure.quasiMeasurePreserving_snd.ae hg.ae_eq_mk] with p h1 h2
    exact Prod.ext h1 h2
  rw [Measure.map_congr h1, ← Measure.map_prod_map _ _ hf.measurable_mk hg.measurable_mk,
    Measure.map_congr hf.ae_eq_mk.symm, Measure.map_congr hg.ae_eq_mk.symm]

private lemma iIndepFun_prod_pair {Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] [MeasurableSpace β] {ν : Measure Ω₁} {μ : Measure Ω₂}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {N : ℕ}
    {f : Fin N → Ω₁ → α} {g : Fin N → Ω₂ → β}
    (hf_ind : iIndepFun f ν) (hg_ind : iIndepFun g μ)
    (hf_m : ∀ i, AEMeasurable (f i) ν) (hg_m : ∀ i, AEMeasurable (g i) μ) :
    iIndepFun (fun i (p : Ω₁ × Ω₂) ↦ (f i p.1, g i p.2)) (ν.prod μ) := by
  have h1 : ν.map (fun ω₁ i ↦ f i ω₁) = Measure.pi fun i ↦ ν.map (f i) :=
    (iIndepFun_iff_map_fun_eq_pi_map hf_m).mp hf_ind
  have h2 : μ.map (fun ω₂ i ↦ g i ω₂) = Measure.pi fun i ↦ μ.map (g i) :=
    (iIndepFun_iff_map_fun_eq_pi_map hg_m).mp hg_ind
  have hpair_m (i : Fin N) : AEMeasurable (fun p : Ω₁ × Ω₂ ↦ (f i p.1, g i p.2)) (ν.prod μ) :=
    ((hf_m i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      ((hg_m i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  rw [iIndepFun_iff_map_fun_eq_pi_map hpair_m]
  have (i : Fin N) : IsProbabilityMeasure (ν.map (f i)) :=
    (Measure.isProbabilityMeasure_map_iff (hf_m i)).mpr inferInstance
  have (i : Fin N) : IsProbabilityMeasure (μ.map (g i)) :=
    (Measure.isProbabilityMeasure_map_iff (hg_m i)).mpr inferInstance
  have hf_pi : AEMeasurable (fun ω₁ (i : Fin N) ↦ f i ω₁) ν := AEMeasurable.of_eval hf_m
  have hg_pi : AEMeasurable (fun ω₂ (i : Fin N) ↦ g i ω₂) μ := AEMeasurable.of_eval hg_m
  let e := MeasurableEquiv.arrowProdEquivProdArrow α β (Fin N)
  have he := measurePreserving_arrowProdEquivProdArrow α β (Fin N) (fun i ↦ ν.map (f i))
    (fun i ↦ μ.map (g i))
  have hmap_pair : (ν.prod μ).map (fun p : Ω₁ × Ω₂ ↦ fun i : Fin N ↦ (f i p.1, g i p.2)) =
      ((ν.prod μ).map (Prod.map (fun ω₁ i ↦ f i ω₁) (fun ω₂ i ↦ g i ω₂))).map e.symm := by
    rw [AEMeasurable.map_map_of_aemeasurable e.symm.measurable.aemeasurable
      (hf_pi.prodMap hg_pi)]; rfl
  rw [hmap_pair, map_prod_map_aemeasurable hf_pi hg_pi, h1, h2, ← he.map_eq,
    Measure.map_map e.symm.measurable e.measurable]
  have hpi : ∀ i, (ν.prod μ).map (fun p : Ω₁ × Ω₂ ↦ (f i p.1, g i p.2)) =
      (ν.map (f i)).prod (μ.map (g i)) := fun i ↦ map_prod_map_aemeasurable (hf_m i) (hg_m i)
  simp [hpi]

private lemma rademacher_symmetrization_matrix {d Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    {Z : Fin N → Ω → Matrix d d ℝ} (hIndep : iIndepFun Z μ) (hInt : ∀ i, Integrable (Z i) μ)
    (hSymm : ∀ i, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) {B : ℝ} (hBdd : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ B) :
    let ψ : Matrix d d ℝ → ℝ := fun H ↦ (exp H - 1 - H).trace
    ∫ ω, ψ (∑ i : Fin N, (Z i ω - ∫ ω', Z i ω' ∂μ)) ∂μ ≤
      ∫ p : (Fin N → Bool) × Ω, ψ ((2 : ℝ) • ∑ i : Fin N, radSign (p.1 i) • Z i p.2)
        ∂((radMeasure N).prod μ) := by
  intro ψ
  have := isProbabilityMeasure_coinMeasure; have := isProbabilityMeasure_radMeasure N
  have hS_closed : IsClosed {H : Matrix d d ℝ | H.IsSymm} :=
    isClosed_eq (by fun_prop : Continuous (Matrix.transpose : Matrix d d ℝ → Matrix d d ℝ))
      continuous_id
  let trCLM : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := Matrix.trace, map_add' := Matrix.trace_add, map_smul' := fun _ _ ↦ by simp }
  have hψ_cont : Continuous ψ :=
    trCLM.continuous.comp ((continuous_exp_real.sub continuous_const).sub continuous_id)
  have hψ_conv : ConvexOn ℝ {H : Matrix d d ℝ | H.IsSymm} ψ := by
    have h1 := Matrix.convexOn_trace_exp_sub_one_real (n := d)
    have h2 : ConvexOn ℝ {H : Matrix d d ℝ | H.IsSymm} (fun H ↦ -H.trace) :=
      ⟨h1.1, fun x _ y _ a b _ _ _ ↦ by
        simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; linarith⟩
    have h3 := h1.add h2
    have hEq : ((fun H : Matrix d d ℝ ↦ (exp H - 1).trace) + fun H ↦ -H.trace) = ψ :=
      funext fun H ↦ by simp [ψ, sub_eq_add_neg]
    rwa [hEq] at h3
  have hψ_le (M : Matrix d d ℝ) {K : ℝ} (hMK : ‖M‖ ≤ K) :
      ‖ψ M‖ ≤ ‖trCLM‖ * (Real.exp K + 1 + K) := by
    refine (ContinuousLinearMap.le_opNorm trCLM _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    calc ‖exp M - 1 - M‖ ≤ ‖exp M - 1‖ + ‖M‖ := norm_sub_le _ _
      _ ≤ (‖exp M‖ + ‖(1 : Matrix d d ℝ)‖) + ‖M‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ Real.exp K + 1 + K := by
          linarith [(norm_exp_le_real norm_one_matrix_le M).trans (Real.exp_le_exp.mpr hMK),
            norm_one_matrix_le (d := d)]
  have hZ_all_symm : ∀ᵐ ω ∂μ, ∀ i : Fin N, (Z i ω).IsSymm := ae_all_iff.mpr hSymm
  have hZ_all_bdd : ∀ᵐ ω ∂μ, ∀ i : Fin N, ‖Z i ω‖ ≤ B := ae_all_iff.mpr hBdd
  have hsum_symm {f : Fin N → Matrix d d ℝ} (hf : ∀ i, (f i).IsSymm) :
      (∑ i : Fin N, f i).IsSymm := by
    induction (Finset.univ : Finset (Fin N)) using Finset.induction with
    | empty => simp [Matrix.IsSymm]
    | @insert a s ha ih => rw [Finset.sum_insert ha]; exact (hf a).add ih
  let B' : ℝ := max 0 B
  have hB'_bdd : ∀ᵐ ω ∂μ, ∀ i : Fin N, ‖Z i ω‖ ≤ B' := by
    filter_upwards [hZ_all_bdd] with ω hω i; exact (hω i).trans (le_max_right 0 B)
  have hdiff_int (ε : Fin N → Bool) :
      Integrable (fun p : Ω × Ω ↦ ψ (∑ i : Fin N, radSign (ε i) • (Z i p.1 - Z i p.2)))
        (μ.prod μ) := by
    have hm : AEMeasurable (fun p : Ω × Ω ↦ ∑ i : Fin N, radSign (ε i) • (Z i p.1 - Z i p.2))
        (μ.prod μ) := by
      have : ∀ s : Finset (Fin N), AEMeasurable
          (fun p : Ω × Ω ↦ ∑ i ∈ s, radSign (ε i) • (Z i p.1 - Z i p.2)) (μ.prod μ) := fun s ↦ by
        induction s using Finset.induction with
        | empty => exact aemeasurable_const
        | @insert a s' ha ih =>
          simp_rw [Finset.sum_insert ha]
          have hsub_m : AEMeasurable (fun p : Ω × Ω ↦ Z a p.1 - Z a p.2) (μ.prod μ) :=
            ((hInt a).aemeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_fst).sub
              ((hInt a).aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
          exact (hsub_m.const_smul (radSign (ε a))).add ih
      exact this Finset.univ
    refine Integrable.of_bound (hψ_cont.measurable.comp_aemeasurable hm).aestronglyMeasurable
      (‖trCLM‖ * (Real.exp ((N : ℝ) * (2 * B')) + 1 + (N : ℝ) * (2 * B'))) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hB'_bdd,
      Measure.quasiMeasurePreserving_snd.ae hB'_bdd] with p h₁ h₂
    refine hψ_le _ ((norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin N ↦ 2 * B')
      fun i _ ↦ ?_).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])))
    rw [norm_smul, Real.norm_eq_abs, show |radSign (ε i)| = 1 by cases ε i <;> simp [radSign],
      one_mul]
    exact (norm_sub_le _ _).trans (show ‖Z i p.1‖ + ‖Z i p.2‖ ≤ 2 * B' by linarith [h₁ i, h₂ i])
  -- Step 1: Jensen in the independent copy ω'
  have hstep1 : ∫ ω, ψ (∑ i : Fin N, (Z i ω - ∫ ω', Z i ω' ∂μ)) ∂μ ≤
      ∫ p : Ω × Ω, ψ (∑ i : Fin N, (Z i p.1 - Z i p.2)) ∂(μ.prod μ) := by
    have h1 : ∀ᵐ ω ∂μ, ψ (∑ i : Fin N, (Z i ω - ∫ ω', Z i ω' ∂μ)) ≤
        ∫ ω', ψ (∑ i : Fin N, (Z i ω - Z i ω')) ∂μ := by
      filter_upwards [hZ_all_symm, hB'_bdd] with ω hωs hωb
      have hterm_int (i : Fin N) : Integrable (fun ω' ↦ Z i ω - Z i ω') μ :=
        (integrable_const _).sub (hInt i)
      have harg_int : Integrable (fun ω' ↦ ∑ i : Fin N, (Z i ω - Z i ω')) μ :=
        integrable_sum_local fun i _ ↦ hterm_int i
      have harg_eq : ∫ ω', (∑ i : Fin N, (Z i ω - Z i ω')) ∂μ =
          ∑ i : Fin N, (Z i ω - ∫ ω', Z i ω' ∂μ) := by
        rw [integral_sum_local fun i _ ↦ hterm_int i]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [integral_sub (integrable_const _) (hInt i), integral_const, probReal_univ, one_smul]
      rw [← harg_eq]
      exact hψ_conv.map_integral_le hψ_cont.continuousOn hS_closed
        (by
          filter_upwards [hZ_all_symm] with ω' hω's
          exact hsum_symm fun i ↦ (hωs i).sub (hω's i))
        harg_int (Integrable.of_bound (hψ_cont.measurable.comp_aemeasurable
          harg_int.aemeasurable).aestronglyMeasurable
          (‖trCLM‖ * (Real.exp ((N : ℝ) * (2 * B')) + 1 + (N : ℝ) * (2 * B'))) (by
            filter_upwards [hB'_bdd] with ω' hω'b
            refine hψ_le _ ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
              (norm_sub_le _ _).trans (show ‖Z i ω‖ + ‖Z i ω'‖ ≤ 2 * B' by
                linarith [hωb i, hω'b i])).trans_eq (by
                  simp [Finset.sum_const, nsmul_eq_mul])))))
    have hL_int : Integrable (fun ω ↦ ψ (∑ i : Fin N, (Z i ω - ∫ ω', Z i ω' ∂μ))) μ := by
      have hsum_int : Integrable (fun ω ↦ ∑ i : Fin N, (Z i ω - ∫ ω', Z i ω' ∂μ)) μ :=
        integrable_sum_local fun i _ ↦ (hInt i).sub (integrable_const _)
      refine Integrable.of_bound (hψ_cont.measurable.comp_aemeasurable
        hsum_int.aemeasurable).aestronglyMeasurable
        (‖trCLM‖ * (Real.exp ((N : ℝ) * (2 * B')) + 1 + (N : ℝ) * (2 * B'))) ?_
      filter_upwards [hB'_bdd] with ω hωb
      refine hψ_le _ ((norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin N ↦ 2 * B')
        fun i _ ↦ ?_).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])))
      have hm_le : ‖∫ ω', Z i ω' ∂μ‖ ≤ B' := (norm_integral_le_integral_norm _).trans <|
        (integral_mono_ae (hInt i).norm (integrable_const B') (by
          filter_upwards [hB'_bdd] with ω' hω'b; exact hω'b i)).trans_eq (by simp)
      exact (norm_sub_le _ _).trans (show ‖Z i ω‖ + ‖∫ ω', Z i ω' ∂μ‖ ≤ 2 * B' by linarith [hωb i])
    have hI := hdiff_int (fun _ ↦ true)
    simp only [radSign, ite_true, one_smul] at hI
    exact (integral_mono_ae hL_int hI.integral_prod_left h1).trans_eq (integral_prod _ hI).symm
  -- Step 2: Sign-flip invariance for every fixed ε : Fin N → Bool
  have hstep2 (ε : Fin N → Bool) :
      ∫ p : Ω × Ω, ψ (∑ i : Fin N, (Z i p.1 - Z i p.2)) ∂(μ.prod μ) =
        ∫ p : Ω × Ω, ψ (∑ i : Fin N, radSign (ε i) • (Z i p.1 - Z i p.2)) ∂(μ.prod μ) := by
    let Φ : Ω → (Fin N → Matrix d d ℝ) := fun ω i ↦ Z i ω
    have hΦ_m : AEMeasurable Φ μ := AEMeasurable.of_eval fun i ↦ (hInt i).aemeasurable
    have hΦ_pi : μ.map Φ = Measure.pi fun i ↦ μ.map (Z i) :=
      (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hInt i).aemeasurable).mp hIndep
    have (i : Fin N) : IsProbabilityMeasure (μ.map (Z i)) :=
      (Measure.isProbabilityMeasure_map_iff (hInt i).aemeasurable).mpr inferInstance
    let e := MeasurableEquiv.arrowProdEquivProdArrow (Matrix d d ℝ) (Matrix d d ℝ) (Fin N)
    let P_pi : Measure (Fin N → Matrix d d ℝ × Matrix d d ℝ) :=
      Measure.pi fun i ↦ (μ.map (Z i)).prod (μ.map (Z i))
    have he := measurePreserving_arrowProdEquivProdArrow (Matrix d d ℝ) (Matrix d d ℝ) (Fin N)
      (fun i ↦ μ.map (Z i)) (fun i ↦ μ.map (Z i))
    let swapCoord (i : Fin N) : Matrix d d ℝ × Matrix d d ℝ → Matrix d d ℝ × Matrix d d ℝ :=
      fun x ↦ if ε i then x else Prod.swap x
    let swapε : (Fin N → Matrix d d ℝ × Matrix d d ℝ) → (Fin N → Matrix d d ℝ × Matrix d d ℝ) :=
      fun x i ↦ swapCoord i (x i)
    have hswap_mp : MeasurePreserving swapε P_pi P_pi := by
      refine measurePreserving_pi _ _ fun i ↦ ?_
      by_cases hi : ε i
      · have hf : swapCoord i = id := funext fun _ ↦ by simp [swapCoord, hi]
        rw [hf]; exact MeasurePreserving.id _
      · have hf : swapCoord i = Prod.swap := funext fun _ ↦ by simp [swapCoord, hi]
        rw [hf]; exact Measure.measurePreserving_swap
    have hΨ_map : (μ.prod μ).map (e.symm ∘ Prod.map Φ Φ) = P_pi := by
      rw [← AEMeasurable.map_map_of_aemeasurable e.symm.measurable.aemeasurable (hΦ_m.prodMap hΦ_m),
        map_prod_map_aemeasurable hΦ_m hΦ_m, hΦ_pi, ← he.map_eq,
        Measure.map_map e.symm.measurable e.measurable]; simp [P_pi]
    let F_diff : (Fin N → Matrix d d ℝ × Matrix d d ℝ) → ℝ :=
      fun x ↦ ψ (∑ i : Fin N, ((x i).1 - (x i).2))
    have hF_cont : Continuous F_diff := hψ_cont.comp (by fun_prop)
    have hF_meas : AEStronglyMeasurable F_diff P_pi := hF_cont.aestronglyMeasurable
    have hL : ∫ p : Ω × Ω, ψ (∑ i : Fin N, (Z i p.1 - Z i p.2)) ∂(μ.prod μ) =
        ∫ x, F_diff x ∂P_pi := by
      rw [← hΨ_map, integral_map (e.symm.measurable.comp_aemeasurable (hΦ_m.prodMap hΦ_m))
        (hΨ_map.symm ▸ hF_meas)]; rfl
    have hR : ∫ p : Ω × Ω, ψ (∑ i : Fin N, radSign (ε i) • (Z i p.1 - Z i p.2)) ∂(μ.prod μ) =
        ∫ x, F_diff (swapε x) ∂P_pi := by
      rw [← hΨ_map, integral_map (e.symm.measurable.comp_aemeasurable (hΦ_m.prodMap hΦ_m))
        (hΨ_map.symm ▸ hF_meas.comp_quasiMeasurePreserving hswap_mp.quasiMeasurePreserving)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      simp only [F_diff, swapε, swapCoord, e, MeasurableEquiv.arrowProdEquivProdArrow, Φ,
        Function.comp_apply]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases ε i <;> simp [radSign, neg_sub]
    have hswap_int : ∫ x, F_diff (swapε x) ∂P_pi = ∫ x, F_diff x ∂P_pi := by
      rw [← integral_map hswap_mp.measurable.aemeasurable (hswap_mp.map_eq.symm ▸ hF_meas),
        hswap_mp.map_eq]
    rw [hL, hR, hswap_int]
  -- Step 3: Average over ε, split by convexity of ψ, use symmetry ε ↦ !ε
  have hstep3 (ε : Fin N → Bool) :
      ∫ p : Ω × Ω, ψ (∑ i : Fin N, radSign (ε i) • (Z i p.1 - Z i p.2)) ∂(μ.prod μ) ≤
        (1 / 2 : ℝ) * ∫ ω, ψ ((2 : ℝ) • ∑ i : Fin N, radSign (ε i) • Z i ω) ∂μ +
        (1 / 2 : ℝ) * ∫ ω, ψ ((2 : ℝ) • ∑ i : Fin N, radSign (!(ε i)) • Z i ω) ∂μ := by
    have hA_int (ε' : Fin N → Bool) :
        Integrable (fun ω ↦ ψ ((2 : ℝ) • ∑ i : Fin N, radSign (ε' i) • Z i ω)) μ := by
      have hsum_int : Integrable (fun ω ↦ ∑ i : Fin N, radSign (ε' i) • Z i ω) μ :=
        integrable_sum_local fun i _ ↦ (hInt i).smul (radSign (ε' i))
      have hm : AEMeasurable (fun ω ↦ (2 : ℝ) • ∑ i : Fin N, radSign (ε' i) • Z i ω) μ :=
        hsum_int.aemeasurable.const_smul (2 : ℝ)
      refine Integrable.of_bound (hψ_cont.measurable.comp_aemeasurable hm).aestronglyMeasurable
        (‖trCLM‖ * (Real.exp ((N : ℝ) * (2 * B')) + 1 + (N : ℝ) * (2 * B'))) ?_
      filter_upwards [hB'_bdd] with ω hωb
      refine hψ_le _ ?_
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc 2 * ‖∑ i : Fin N, radSign (ε' i) • Z i ω‖
          ≤ 2 * ∑ i : Fin N, B' := mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun i _ ↦ by
              rw [norm_smul, Real.norm_eq_abs, show |radSign (ε' i)| = 1 by
                cases ε' i <;> simp [radSign], one_mul]; exact hωb i)) zero_le_two
        _ = (N : ℝ) * (2 * B') := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hpw : ∀ᵐ p : Ω × Ω ∂(μ.prod μ),
        ψ (∑ i : Fin N, radSign (ε i) • (Z i p.1 - Z i p.2)) ≤
          (1 / 2 : ℝ) * ψ ((2 : ℝ) • ∑ i : Fin N, radSign (ε i) • Z i p.1) +
          (1 / 2 : ℝ) * ψ ((2 : ℝ) • ∑ i : Fin N, radSign (!(ε i)) • Z i p.2) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hZ_all_symm,
        Measure.quasiMeasurePreserving_snd.ae hZ_all_symm] with p h₁ h₂
      let A := (2 : ℝ) • ∑ i : Fin N, radSign (ε i) • Z i p.1
      let B₀ := (2 : ℝ) • ∑ i : Fin N, radSign (!(ε i)) • Z i p.2
      have hA_sym : A.IsSymm := (hsum_symm fun i ↦ (h₁ i).smul _).smul _
      have hB_sym : B₀.IsSymm := (hsum_symm fun i ↦ (h₂ i).smul _).smul _
      have hcomb : ∑ i : Fin N, radSign (ε i) • (Z i p.1 - Z i p.2) =
          (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B₀ := by
        simp only [A, B₀, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases ε i <;> simp [radSign, sub_eq_add_neg]
      rw [hcomb]
      exact hψ_conv.2 hA_sym hB_sym (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hRHS_int : Integrable (fun p : Ω × Ω ↦
        (1 / 2 : ℝ) * ψ ((2 : ℝ) • ∑ i : Fin N, radSign (ε i) • Z i p.1) +
        (1 / 2 : ℝ) * ψ ((2 : ℝ) • ∑ i : Fin N, radSign (!(ε i)) • Z i p.2)) (μ.prod μ) :=
      (((hA_int ε).comp_fst μ).const_mul _).add (((hA_int fun i ↦ !(ε i)).comp_snd μ).const_mul _)
    refine (integral_mono_ae (hdiff_int ε) hRHS_int hpw).trans_eq ?_
    have hfst : ∫ p : Ω × Ω, ψ ((2 : ℝ) • ∑ i : Fin N, radSign (ε i) • Z i p.1) ∂(μ.prod μ) =
        ∫ ω, ψ ((2 : ℝ) • ∑ i : Fin N, radSign (ε i) • Z i ω) ∂μ := by
      rw [integral_prod _ ((hA_int ε).comp_fst μ)]
      simp [integral_const]
    have hsnd : ∫ p : Ω × Ω, ψ ((2 : ℝ) • ∑ i : Fin N, radSign (!(ε i)) • Z i p.2) ∂(μ.prod μ) =
        ∫ ω, ψ ((2 : ℝ) • ∑ i : Fin N, radSign (!(ε i)) • Z i ω) ∂μ := by
      rw [integral_prod_symm _ ((hA_int fun i ↦ !(ε i)).comp_snd μ)]
      simp [integral_const]
    rw [integral_add (((hA_int ε).comp_fst μ).const_mul _)
      (((hA_int fun i ↦ !(ε i)).comp_snd μ).const_mul _),
      integral_const_mul, integral_const_mul, hfst, hsnd]
  have hnot_mp : MeasurePreserving (fun ε : Fin N → Bool ↦ fun i ↦ !(ε i))
      (radMeasure N) (radMeasure N) :=
    measurePreserving_pi _ _ fun _ ↦ measurePreserving_not_coinMeasure
  have hprod_int : Integrable (fun p : (Fin N → Bool) × Ω ↦
      ψ ((2 : ℝ) • ∑ i : Fin N, radSign (p.1 i) • Z i p.2)) ((radMeasure N).prod μ) := by
    have hm : AEMeasurable (fun p : (Fin N → Bool) × Ω ↦
        (2 : ℝ) • ∑ i : Fin N, radSign (p.1 i) • Z i p.2) ((radMeasure N).prod μ) := by
      have : ∀ s : Finset (Fin N), AEMeasurable
          (fun p : (Fin N → Bool) × Ω ↦ ∑ i ∈ s, radSign (p.1 i) • Z i p.2)
          ((radMeasure N).prod μ) := fun s ↦ by
        induction s using Finset.induction with
        | empty => exact aemeasurable_const
        | @insert a s' ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (((measurable_of_countable (fun ε : Fin N → Bool ↦ radSign (ε a))).comp
            measurable_fst).aemeasurable.smul ((hInt a).aemeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd)).add ih
      exact (this Finset.univ).const_smul (2 : ℝ)
    refine Integrable.of_bound (hψ_cont.measurable.comp_aemeasurable hm).aestronglyMeasurable
      (‖trCLM‖ * (Real.exp ((N : ℝ) * (2 * B')) + 1 + (N : ℝ) * (2 * B'))) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hB'_bdd] with p hp
    refine hψ_le _ ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc 2 * ‖∑ i : Fin N, radSign (p.1 i) • Z i p.2‖
        ≤ 2 * ∑ i : Fin N, B' := mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, show |radSign (p.1 i)| = 1 by
              cases p.1 i <;> simp [radSign], one_mul]; exact hp i)) zero_le_two
      _ = (N : ℝ) * (2 * B') := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  let g_rad : (Fin N → Bool) → ℝ :=
    fun ε ↦ ∫ ω, ψ ((2 : ℝ) • ∑ i : Fin N, radSign (ε i) • Z i ω) ∂μ
  have havg : ∫ p : Ω × Ω, ψ (∑ i : Fin N, (Z i p.1 - Z i p.2)) ∂(μ.prod μ) ≤
      ∫ ε, g_rad ε ∂(radMeasure N) := by
    have hconst : ∫ _ε : Fin N → Bool, (∫ p : Ω × Ω, ψ (∑ i : Fin N, (Z i p.1 - Z i p.2))
        ∂(μ.prod μ)) ∂(radMeasure N) = ∫ p : Ω × Ω, ψ (∑ i : Fin N, (Z i p.1 - Z i p.2))
        ∂(μ.prod μ) := by rw [integral_const, probReal_univ, one_smul]
    rw [← hconst]
    have hg_int1 : Integrable (fun ε ↦ (1 / 2 : ℝ) * g_rad ε) (radMeasure N) :=
      (Integrable.of_finite (μ := radMeasure N) (f := g_rad)).const_mul _
    have hg_int2 : Integrable (fun ε ↦ (1 / 2 : ℝ) * g_rad (fun i ↦ !(ε i))) (radMeasure N) :=
      (Integrable.of_finite (μ := radMeasure N) (f := fun ε ↦ g_rad (fun i ↦ !(ε i)))).const_mul _
    have hle_rad := integral_mono (integrable_const _) (hg_int1.add hg_int2)
      fun ε ↦ (hstep2 ε).trans_le (hstep3 ε)
    have hnot_int : ∫ ε, g_rad (fun i ↦ !(ε i)) ∂(radMeasure N) =
        ∫ ε, g_rad ε ∂(radMeasure N) := by
      rw [← integral_map hnot_mp.measurable.aemeasurable
        (measurable_of_countable g_rad).aestronglyMeasurable, hnot_mp.map_eq]
    refine hle_rad.trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add hg_int1 hg_int2, integral_const_mul, integral_const_mul, hnot_int]
    ring
  exact hstep1.trans (havg.trans_eq (integral_prod _ hprod_int).symm)

private lemma clamped_mean_props {V Ω ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (b : HilbertBasis ι ℝ V) {V_op : V →L[ℝ] V}
    (hV_pos : V_op.IsPositive) (hV_tr : V_op.nuclearENorm < ⊤)
    {Y : Ω → (V →L[ℝ] V)} (hY_asm : AEStronglyMeasurable Y μ)
    (hYs : ∀ᵐ ω ∂μ, IsSelfAdjoint (Y ω)) (hY_int : Integrable Y μ)
    (hYsq_int : Integrable (fun ω ↦ (Y ω) ^ 2) μ)
    (hYsq_le : ∫ ω, (Y ω) ^ 2 ∂μ ≤ V_op) :
    let D := ∫ ω, Y ω ∂μ
    IsSelfAdjoint D ∧
    (∀ j ∉ Function.support (fun l : ι ↦ ⟪b l, V_op (b l)⟫_ℝ), D (b j) = 0) ∧
    Summable (fun j : ι ↦ ⟪b j, (D ^ 2) (b j)⟫_ℝ) := by
  intro D
  have hV_mem := TauCeti.mem_nuclearOperators_iff_mem_traceClass.mp
    (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mpr hV_tr)
  have hV_sum := (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hV_mem b).of_norm
  have hD_sa : IsSelfAdjoint D := by
    let adjCLM : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) :=
      ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
    change adjCLM (∫ ω, Y ω ∂μ) = ∫ ω, Y ω ∂μ
    rw [← adjCLM.integral_comp_comm hY_int]
    exact integral_congr_ae (by filter_upwards [hYs] with ω hω; exact hω)
  have hD_zero : ∀ j ∉ Function.support (fun l : ι ↦ ⟪b l, V_op (b l)⟫_ℝ), D (b j) = 0 := by
    intro j hj
    have ⟨hsupp, _, _⟩ := ae_support_and_tail_bound b hV_pos hV_tr hY_asm hYs
      hYsq_int zero_le_one (by simpa using hYsq_le)
    change (ContinuousLinearMap.apply ℝ V (b j)) (∫ ω, Y ω ∂μ) = 0
    rw [← (ContinuousLinearMap.apply ℝ V (b j)).integral_comp_comm hY_int]
    exact integral_eq_zero_of_ae (by filter_upwards [hsupp] with ω hω; exact hω j hj)
  have hD_sum : Summable (fun j : ι ↦ ⟪b j, (D ^ 2) (b j)⟫_ℝ) := by
    refine Summable.of_nonneg_of_le
      (fun j ↦ by rw [← norm_sq_eq_inner_sq hD_sa (b j)]; positivity) (fun j ↦ ?_) hV_sum
    rw [← norm_sq_eq_inner_sq hD_sa (b j)]
    have hDj : D (b j) = ∫ ω, Y ω (b j) ∂μ :=
      ((ContinuousLinearMap.apply ℝ V (b j)).integral_comp_comm hY_int).symm
    rw [hDj]
    have hint_j : Integrable (fun ω ↦ ‖Y ω (b j)‖) μ :=
      ((ContinuousLinearMap.apply ℝ V (b j)).integrable_comp hY_int).norm
    let ev : (V →L[ℝ] V) →L[ℝ] ℝ :=
      (innerSL ℝ (b j)).comp (ContinuousLinearMap.apply ℝ V (b j))
    have hsq_j : Integrable (fun ω ↦ ‖Y ω (b j)‖ ^ 2) μ := by
      have h1 : (fun ω ↦ ‖Y ω (b j)‖ ^ 2) =ᵐ[μ] fun ω ↦ ev ((Y ω) ^ 2) := by
        filter_upwards [hYs] with ω hω; exact norm_sq_eq_inner_sq hω (b j)
      exact (ev.integrable_comp hYsq_int).congr h1.symm
    have hjens : (∫ ω, ‖Y ω (b j)‖ ∂μ) ^ 2 ≤ ∫ ω, ‖Y ω (b j)‖ ^ 2 ∂μ := by
      have h0 : 0 ≤ ∫ ω, (‖Y ω (b j)‖ - ∫ ω', ‖Y ω' (b j)‖ ∂μ) ^ 2 ∂μ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      set c := ∫ ω', ‖Y ω' (b j)‖ ∂μ
      have hexp : ∀ ω, (‖Y ω (b j)‖ - c) ^ 2 =
          (‖Y ω (b j)‖ ^ 2 - 2 * c * ‖Y ω (b j)‖) + c ^ 2 := fun _ ↦ by ring
      simp_rw [hexp] at h0
      have hlin : Integrable (fun ω ↦ 2 * c * ‖Y ω (b j)‖) μ := hint_j.const_mul (2 * c)
      have hsub : Integrable (fun ω ↦ ‖Y ω (b j)‖ ^ 2 - 2 * c * ‖Y ω (b j)‖) μ :=
        hsq_j.sub hlin
      rw [integral_add hsub (integrable_const _), integral_sub hsq_j hlin, integral_const_mul,
        integral_const, probReal_univ, one_smul] at h0
      nlinarith
    have hVle : ∫ ω, ‖Y ω (b j)‖ ^ 2 ∂μ ≤ ⟪b j, V_op (b j)⟫_ℝ := by
      have h1 : (fun ω ↦ ‖Y ω (b j)‖ ^ 2) =ᵐ[μ] fun ω ↦ ev ((Y ω) ^ 2) := by
        filter_upwards [hYs] with ω hω; exact norm_sq_eq_inner_sq hω (b j)
      rw [integral_congr_ae h1, ev.integral_comp_comm hYsq_int]
      have hsub := ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hYsq_le)
      have hnn : 0 ≤ ⟪(V_op - ∫ ω, (Y ω) ^ 2 ∂μ) (b j), b j⟫_ℝ := by
        simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using hsub.2 (b j)
      rw [sub_apply, inner_sub_left, real_inner_comm (b j) (V_op (b j)),
        real_inner_comm (b j) ((∫ ω, (Y ω) ^ 2 ∂μ) (b j))] at hnn
      change ⟪b j, (∫ ω, (Y ω) ^ 2 ∂μ) (b j)⟫_ℝ ≤ _; linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans
      (hjens.trans hVle)
  exact ⟨hD_sa, hD_zero, hD_sum⟩

private lemma clamped_mean_tendsto {V Ω : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)]
    {X : Ω → (V →L[ℝ] V)} (hSymm : ∀ᵐ ω ∂μ, IsSelfAdjoint (X ω)) (hInt1 : Integrable X μ)
    (hSqInt : Integrable (fun ω ↦ (X ω) ^ 2) μ) {V_op : V →L[ℝ] V}
    (hV_pos : V_op.IsPositive) {σ : ℝ} (hV_norm : ‖V_op‖ = σ ^ 2)
    (hSqLe : ∫ ω, (X ω) ^ 2 ∂μ ≤ V_op) :
    Tendsto (fun M : ℕ ↦ ∫ ω', clampOp ((M + 1 : ℕ) : ℝ) (X ω') ∂μ) atTop (𝓝 (∫ ω', X ω' ∂μ)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (σ ^ 2 / ε)
  refine ⟨K, fun M hM ↦ ?_⟩
  let M' : ℝ := ((M + 1 : ℕ) : ℝ); have hM' : 0 < M' := by positivity
  have hY_int : Integrable (fun ω' ↦ clampOp M' (X ω')) μ :=
    Integrable.of_bound (aestronglyMeasurable_clampOp hInt1.aestronglyMeasurable hSymm M')
      M' (Filter.Eventually.of_forall fun ω' ↦ norm_clampOp_le hM'.le _)
  have hhi : (∫ ω', clampOp M' (X ω') ∂μ) - (∫ ω', X ω' ∂μ) ≤ M'⁻¹ • V_op := by
    have h1 := ContinuousLinearMap.integral_le_integral_of_ae_le (hY_int.sub hInt1)
      (hSqInt.smul M'⁻¹) (by
        filter_upwards [hSymm] with ω' hω'; simpa using (clampOp_sub_bounds hM' hω').2)
    simp only [Pi.sub_apply, Pi.smul_apply] at h1
    rw [integral_sub hY_int hInt1, integral_smul] at h1
    exact h1.trans (smul_le_smul_of_nonneg_left hSqLe (by positivity))
  have hlo : -(M'⁻¹ • V_op) ≤ (∫ ω', clampOp M' (X ω') ∂μ) - (∫ ω', X ω' ∂μ) := by
    have h1 := ContinuousLinearMap.integral_le_integral_of_ae_le
      ((hSqInt.smul M'⁻¹).neg) (hY_int.sub hInt1) (by
        filter_upwards [hSymm] with ω' hω'; simpa using (clampOp_sub_bounds hM' hω').1)
    simp only [Pi.neg_apply, Pi.smul_apply, Pi.sub_apply] at h1
    rw [integral_neg, integral_smul, integral_sub hY_int hInt1] at h1
    exact (neg_le_neg (smul_le_smul_of_nonneg_left hSqLe (by positivity))).trans h1
  set Δ := (∫ ω', clampOp M' (X ω') ∂μ) - (∫ ω', X ω' ∂μ)
  have hΔ_sa : IsSelfAdjoint Δ := by
    have h1 := ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hhi)
    have h2 : IsSelfAdjoint (M'⁻¹ • V_op) :=
      IsSelfAdjoint.smul (star_trivial _)
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hV_pos.1)
    simpa using h2.sub (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr h1.1)
  have hV_le_norm : V_op ≤ ‖V_op‖ • (1 : V →L[ℝ] V) := by
    have hV_sa : IsSelfAdjoint V_op :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hV_pos.1
    exact ((hV_sa.opNorm_le_iff_smul_one_bounds (norm_nonneg V_op)).mp le_rfl).2
  have hΔ_norm : ‖Δ‖ ≤ M'⁻¹ * σ ^ 2 := by
    rw [← hV_norm]
    refine (hΔ_sa.opNorm_le_iff_smul_one_bounds (by positivity)).mpr ⟨?_, ?_⟩
    · have h1 := neg_le_neg (smul_le_smul_of_nonneg_left hV_le_norm (by positivity : 0 ≤ M'⁻¹))
      rw [smul_smul, ← neg_smul] at h1
      exact h1.trans hlo
    · have h2 := smul_le_smul_of_nonneg_left hV_le_norm (by positivity : 0 ≤ M'⁻¹)
      rw [smul_smul] at h2
      exact hhi.trans h2
  rw [dist_eq_norm]
  refine hΔ_norm.trans_lt ?_
  rw [inv_mul_eq_div, div_lt_iff₀ hM']
  have hKM : (K : ℝ) < M' := by
    have : (K : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    dsimp only [M']; push_cast; linarith
  have := (div_lt_iff₀ hε).mp hK; nlinarith

private lemma clamped_uncentered_tail_bound {V Ω ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)]
    (b : HilbertBasis ι ℝ V)
    {V_op : V →L[ℝ] V} (hV_pos : V_op.IsPositive) (hV_tr : V_op.nuclearENorm < ⊤)
    {F : ℕ → Finset ι} (hF_mono : Monotone F)
    (hF_union : (⋃ k, (F k : Set ι)) = Function.support (fun j : ι ↦ ⟪b j, V_op (b j)⟫_ℝ))
    (htail_lim : Tendsto (fun k ↦ ∑' l : {l : ι // l ∉ F k}, ⟪b l.1, V_op (b l.1)⟫_ℝ) atTop (𝓝 0))
    {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → (V →L[ℝ] V)} (hIndep : iIndepFun X μ)
    (hSymm : ∀ i, ∀ᵐ ω ∂μ, IsSelfAdjoint (X i ω)) (hInt1 : ∀ i, Integrable (X i) μ)
    {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) (hV_norm : ‖V_op‖ = σ ^ 2)
    (hMomInt : ∀ i (m : ℕ), 1 ≤ m → Integrable (fun ω ↦ (X i ω) ^ (2 * m)) μ)
    (hMom : ∀ i (m : ℕ), 1 ≤ m →
      (∫ ω, (X i ω) ^ (2 * m) ∂μ) ≤
        (((Nat.factorial (2 * m) : ℝ) * R ^ (2 * m - 2)) / 2) • V_op)
    {θ bound : ℝ} (hθ_pos : 0 < θ) (hbound_pos : 0 < bound)
    (hθR : (θ / (N : ℝ)) * (2 * R) < 1) (M : ℕ) :
    let θ₀ := θ / (N : ℝ)
    let M' : ℝ := ((M + 1 : ℕ) : ℝ)
    μ.real {ω | bound < ‖(N : ℝ)⁻¹ • ∑ i : Fin N,
        (clampOp M' (X i ω) - ∫ ω', clampOp M' (X i ω') ∂μ)‖} ≤
      2 * (V_op.operatorTrace / σ ^ 2) *
        (Real.exp ((N : ℝ) * ((3 / 2 : ℝ) * θ₀ ^ 2 / (2 * (1 - θ₀ * (2 * R)))) * (2 * σ) ^ 2) - 1) /
        (Real.exp (θ * bound) - 1 - θ * bound) := by
  classical
  intro θ₀ M'
  have := isProbabilityMeasure_coinMeasure; have := isProbabilityMeasure_radMeasure N
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hθ₀_pos : 0 < θ₀ := div_pos hθ_pos hNpos
  have hM' : 0 < M' := by positivity
  let Y : Fin N → Ω → (V →L[ℝ] V) := fun i ω ↦ clampOp M' (X i ω)
  have hY_ind : iIndepFun Y μ := hIndep.comp (fun _ ↦ clampOp M') (fun _ ↦ measurable_clampOp M')
  have hY_asm (i : Fin N) :=
    aestronglyMeasurable_clampOp (hInt1 i).aestronglyMeasurable (hSymm i) M'
  have hYs (i : Fin N) : ∀ᵐ ω ∂μ, IsSelfAdjoint (Y i ω) :=
    Filter.Eventually.of_forall fun ω ↦ isSelfAdjoint_clampOp M' (X i ω)
  have hYb (i : Fin N) : ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ M' :=
    Filter.Eventually.of_forall fun ω ↦ norm_clampOp_le hM'.le (X i ω)
  have hY_int (i : Fin N) : Integrable (Y i) μ := Integrable.of_bound (hY_asm i) M' (hYb i)
  have hY_mom (i : Fin N) (m : ℕ) (hm : 1 ≤ m) :
      ∫ ω, (Y i ω) ^ (2 * m) ∂μ ≤ (((Nat.factorial (2 * m) : ℝ) * R ^ (2 * m - 2)) / 2) • V_op :=
    (ContinuousLinearMap.integral_le_integral_of_ae_le
      (Integrable.of_bound ((continuous_pow (2 * m)).comp_aestronglyMeasurable (hY_asm i))
        (M' ^ (2 * m)) (by filter_upwards [hYb i] with ω hω; exact norm_pow_clm_le_exact hω _))
      (hMomInt i m hm) (by
        filter_upwards [hSymm i] with ω hω; exact clampOp_pow_two_mul_le hM'.le m hω)).trans
      (hMom i m hm)
  let D : Fin N → (V →L[ℝ] V) := fun i ↦ ∫ ω, Y i ω ∂μ
  have hYsq_int (i : Fin N) : Integrable (fun ω ↦ (Y i ω) ^ 2) μ :=
    Integrable.of_bound ((continuous_pow 2).comp_aestronglyMeasurable (hY_asm i)) (M' ^ 2)
      (by filter_upwards [hYb i] with ω hω; exact norm_pow_clm_le_exact hω 2)
  have hD_all (i : Fin N) := clamped_mean_props b hV_pos hV_tr (hY_asm i) (hYs i) (hY_int i)
    (hYsq_int i) (by simpa using hY_mom i 1 le_rfl)
  let g0 : ℝ := (3 / 2 : ℝ) * θ₀ ^ 2 / (2 * (1 - θ₀ * (2 * R)))
  have hg0_pos : 0 < g0 := by positivity
  let cMk (k : ℕ) : ℝ :=
    let err := (N : ℝ) * θ₀ ^ 2 * Real.exp (θ₀ * (2 * M')) *
      ∑' l : {l : ι // l ∉ F k}, ⟪b l.1, ((4 : ℝ) • V_op) (b l.1)⟫_ℝ
    2 * (((N : ℝ) * g0 * ((4 : ℝ) • V_op).operatorTrace + err) *
        ((Real.exp ((N : ℝ) * g0 * (2 * σ) ^ 2 + err) - 1) /
          ((N : ℝ) * g0 * (2 * σ) ^ 2 + err))) / (Real.exp (θ * bound) - 1 - θ * bound)
  have hV4_tr : ((4 : ℝ) • V_op).operatorTrace = 4 * V_op.operatorTrace := by
    have hmem := TauCeti.mem_nuclearOperators_iff_mem_traceClass.mp
      (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mpr hV_tr)
    have h4tr : ((4 : ℝ) • V_op).nuclearENorm < ⊤ := by
      rw [ContinuousLinearMap.nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hV_tr
    have h4mem : ((4 : ℝ) • V_op) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge V V).finiteSubmodule :=
      TauCeti.mem_nuclearOperators_iff_mem_traceClass.mp
        (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mpr h4tr)
    rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass h4mem b,
      ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem b]
    simp only [smul_apply, inner_smul_right, tsum_mul_left]
  have hlim_k : Tendsto cMk atTop (𝓝 (2 * (V_op.operatorTrace / σ ^ 2) *
      (Real.exp ((N : ℝ) * g0 * (2 * σ) ^ 2) - 1) / (Real.exp (θ * bound) - 1 - θ * bound))) := by
    have herr_lim : Tendsto (fun k ↦ (N : ℝ) * θ₀ ^ 2 * Real.exp (θ₀ * (2 * M')) *
        ∑' l : {l : ι // l ∉ F k}, ⟪b l.1, ((4 : ℝ) • V_op) (b l.1)⟫_ℝ) atTop (𝓝 0) := by
      have h4 : ∀ k, (∑' l : {l : ι // l ∉ F k}, ⟪b l.1, ((4 : ℝ) • V_op) (b l.1)⟫_ℝ) =
          4 * ∑' l : {l : ι // l ∉ F k}, ⟪b l.1, V_op (b l.1)⟫_ℝ := fun k ↦ by
        simp only [smul_apply, inner_smul_right, tsum_mul_left]
      simp_rw [h4]
      simpa using (htail_lim.const_mul 4).const_mul ((N : ℝ) * θ₀ ^ 2 * Real.exp (θ₀ * (2 * M')))
    have hU_lim : Tendsto (fun k ↦ (N : ℝ) * g0 * (2 * σ) ^ 2 +
        (N : ℝ) * θ₀ ^ 2 * Real.exp (θ₀ * (2 * M')) *
          ∑' l : {l : ι // l ∉ F k}, ⟪b l.1, ((4 : ℝ) • V_op) (b l.1)⟫_ℝ) atTop
        (𝓝 ((N : ℝ) * g0 * (2 * σ) ^ 2)) := by
      simpa only [add_zero] using tendsto_const_nhds.add herr_lim
    have hT_lim : Tendsto (fun k ↦ (N : ℝ) * g0 * ((4 : ℝ) • V_op).operatorTrace +
        (N : ℝ) * θ₀ ^ 2 * Real.exp (θ₀ * (2 * M')) *
          ∑' l : {l : ι // l ∉ F k}, ⟪b l.1, ((4 : ℝ) • V_op) (b l.1)⟫_ℝ) atTop
        (𝓝 ((N : ℝ) * g0 * ((4 : ℝ) • V_op).operatorTrace)) := by
      simpa only [add_zero] using tendsto_const_nhds.add herr_lim
    have hexpU : Tendsto (fun k ↦ Real.exp ((N : ℝ) * g0 * (2 * σ) ^ 2 +
        (N : ℝ) * θ₀ ^ 2 * Real.exp (θ₀ * (2 * M')) *
          ∑' l : {l : ι // l ∉ F k}, ⟪b l.1, ((4 : ℝ) • V_op) (b l.1)⟫_ℝ) - 1) atTop
        (𝓝 (Real.exp ((N : ℝ) * g0 * (2 * σ) ^ 2) - 1)) :=
      ((Real.continuous_exp.tendsto _).comp hU_lim).sub (tendsto_const_nhds (x := (1 : ℝ)))
    have hprod := hT_lim.mul (hexpU.div hU_lim (by positivity : (N : ℝ) * g0 * (2 * σ) ^ 2 ≠ 0))
    have hlim_eq : 2 * ((N : ℝ) * g0 * ((4 : ℝ) • V_op).operatorTrace *
        ((Real.exp ((N : ℝ) * g0 * (2 * σ) ^ 2) - 1) / ((N : ℝ) * g0 * (2 * σ) ^ 2))) /
        (Real.exp (θ * bound) - 1 - θ * bound) =
        2 * (V_op.operatorTrace / σ ^ 2) * (Real.exp ((N : ℝ) * g0 * (2 * σ) ^ 2) - 1) /
        (Real.exp (θ * bound) - 1 - θ * bound) := by
      rw [hV4_tr]; field_simp [hNpos.ne', hg0_pos.ne', hσ2_pos.ne']; ring
    rw [← hlim_eq]
    exact (hprod.const_mul 2).div_const (Real.exp (θ * bound) - 1 - θ * bound)
  have hnorm_lim := tendsto_norm_compF_of_sum_ae b hV_pos hV_tr hF_mono hF_union hY_asm hYs
    hYsq_int zero_le_one (fun i ↦ by simpa using hY_mom i 1 le_rfl)
    (fun i ↦ (hD_all i).1) (fun i ↦ (hD_all i).2.1) (fun i ↦ (hD_all i).2.2)
  refine measureReal_gt_le_of_tendsto_ae hnorm_lim (fun k ↦ ?_) hlim_k
  let W : Ω → Matrix (F k) (F k) ℝ := fun ω ↦ compF b (F k) ((N : ℝ)⁻¹ • ∑ i : Fin N, (Y i ω - D i))
  have hWs : ∀ᵐ ω ∂μ, (W ω).IsSymm := Filter.Eventually.of_forall fun ω ↦ by
    refine isSymm_compF b (F k) (IsSelfAdjoint.smul (star_trivial _) ?_)
    induction (Finset.univ : Finset (Fin N)) using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]; exact ((isSelfAdjoint_clampOp M' _).sub (hD_all a).1).add ih
  have hWb : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ 2 * M' := Filter.Eventually.of_forall fun ω ↦ by
    refine (norm_compF_le b (F k) _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hD_le (i : Fin N) : ‖D i‖ ≤ M' := (norm_integral_le_integral_norm _).trans <|
      (integral_mono_ae (hY_int i).norm (integrable_const M') (hYb i)).trans_eq (by simp)
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, (Y i ω - D i)‖
        ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (2 * M') := mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
            (norm_sub_le _ _).trans (by linarith [norm_clampOp_le hM'.le (X i ω), hD_le i])))
          (by positivity)
      _ = 2 * M' := by simp [Finset.sum_const, nsmul_eq_mul, hNpos.ne']
  have hbarYc_int : Integrable (fun ω ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, (Y i ω - D i)) μ :=
    Integrable.smul (N : ℝ)⁻¹ (integrable_sum_local fun i _ ↦ (hY_int i).sub (integrable_const _))
  have hW_int : Integrable W μ := (compF b (F k)).integrable_comp hbarYc_int
  refine markov_norm_of_psi_both hW_int hWs hWb hθ_pos hbound_pos fun sgn hsgn ↦ ?_
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  let Z : Fin N → Ω → Matrix (F k) (F k) ℝ := fun i ω ↦ (θ₀ * sgn) • compF b (F k) (Y i ω)
  have hZ_ind : iIndepFun Z μ :=
    hY_ind.comp (fun _ A ↦ (θ₀ * sgn) • compF b (F k) A)
      fun _ ↦ ((continuous_const_smul (θ₀ * sgn)).comp (compF b (F k)).continuous).measurable
  have hZ_eq : ∀ ω, θ • (sgn • W ω) = ∑ i : Fin N, (Z i ω - ∫ ω', Z i ω' ∂μ) := fun ω ↦ by
    simp only [W, Y, D, Z, map_smul, map_sum, map_sub, Finset.smul_sum, smul_sub, smul_smul, θ₀]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul, (compF b (F k)).integral_comp_comm (hY_int i)]
    congr 1 <;> [congr 1; congr 1] <;> ring
  simp_rw [hZ_eq]
  have hsym := rademacher_symmetrization_matrix (Z := Z) hZ_ind
    (fun i ↦ ((compF b (F k)).integrable_comp (hY_int i)).smul (θ₀ * sgn))
    (fun i ↦ by filter_upwards [hYs i] with ω hω; exact (isSymm_compF b (F k) hω).smul _)
    (B := θ₀ * M') (fun i ↦ by
      filter_upwards [hYb i] with ω hω
      rw [show Z i ω = (θ₀ * sgn) • compF b (F k) (Y i ω) from rfl, norm_smul, Real.norm_eq_abs,
        abs_mul, abs_of_pos hθ₀_pos, hsgn_abs, mul_one]
      exact mul_le_mul_of_nonneg_left ((norm_compF_le b (F k) _).trans hω) hθ₀_pos.le)
  let S_op : Fin N → ((Fin N → Bool) × Ω) → (V →L[ℝ] V) :=
    fun i p ↦ (2 * radSign (p.1 i) * sgn) • Y i p.2
  have hS_ind : iIndepFun S_op ((radMeasure N).prod μ) := by
    have hpair := iIndepFun_prod_pair (iIndepFun_pi (μ := fun _ : Fin N ↦ coinMeasure)
      (X := fun _ b ↦ b) fun _ ↦ measurable_id.aemeasurable) hY_ind
      (fun i ↦ (measurable_pi_apply i).aemeasurable) (fun i ↦ (hY_asm i).aemeasurable)
    exact hpair.comp (fun _ (q : Bool × (V →L[ℝ] V)) ↦ (2 * radSign q.1 * sgn) • q.2)
      (fun _ ↦ ((measurable_of_countable (fun b : Bool ↦ 2 * radSign b * sgn)).comp
        measurable_fst).smul measurable_snd)
  have hS_asm (i : Fin N) : AEStronglyMeasurable (S_op i) ((radMeasure N).prod μ) :=
    (((measurable_of_countable (fun ε : Fin N → Bool ↦ 2 * radSign (ε i) * sgn)).comp
      measurable_fst).aestronglyMeasurable).smul (hY_asm i).comp_snd
  have hS_bdd (i : Fin N) (p : (Fin N → Bool) × Ω) : ‖S_op i p‖ ≤ 2 * M' := by
    rw [show S_op i p = (2 * radSign (p.1 i) * sgn) • Y i p.2 from rfl, norm_smul,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      show |radSign (p.1 i)| = 1 by cases p.1 i <;> simp [radSign], hsgn_abs, mul_one, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_clampOp_le hM'.le _) zero_le_two
  have hS_int (i : Fin N) : Integrable (S_op i) ((radMeasure N).prod μ) :=
    Integrable.of_bound (hS_asm i) (2 * M') (Filter.Eventually.of_forall (hS_bdd i))
  have hS_mean (i : Fin N) : ∫ p, S_op i p ∂((radMeasure N).prod μ) = 0 := by
    rw [integral_prod _ (hS_int i)]
    have hinner : ∀ ε : Fin N → Bool,
        ∫ ω, S_op i (ε, ω) ∂μ = (2 * radSign (ε i) * sgn) • ∫ ω, Y i ω ∂μ :=
      fun ε ↦ integral_smul (2 * radSign (ε i) * sgn) (Y i)
    simp_rw [hinner, integral_smul_const]
    have hrad0 : ∫ ε : Fin N → Bool, (2 * radSign (ε i) * sgn) ∂(radMeasure N) = 0 := by
      have h1 : ∀ ε : Fin N → Bool, 2 * radSign (ε i) * sgn = (2 * sgn) * radSign (ε i) :=
        fun _ ↦ by ring
      simp_rw [h1, integral_const_mul, integral_radSign_eval i, mul_zero]
    rw [hrad0, zero_smul]
  have hS_pow (i : Fin N) (m : ℕ) (p : (Fin N → Bool) × Ω) :
      (S_op i p) ^ (2 * m) = (4 : ℝ) ^ m • (Y i p.2) ^ (2 * m) := by
    have hsq : (2 * radSign (p.1 i) * sgn) ^ 2 = 4 := by
      cases p.1 i <;> rcases hsgn with rfl | rfl <;> norm_num [radSign]
    simp only [S_op, smul_pow, pow_mul, hsq]
  have hV4_pos : ((4 : ℝ) • V_op).IsPositive := by
    refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (IsSelfAdjoint.smul (star_trivial (4 : ℝ))
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hV_pos.1)),
      fun x ↦ ?_⟩
    simp only [ContinuousLinearMap.reApplyInnerSelf_apply, smul_apply, inner_smul_left,
      RCLike.conj_to_real, RCLike.re_to_real]
    exact mul_nonneg (by norm_num)
      (by simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using hV_pos.2 x)
  have hmgf := mgf_compressed_clamped_le b (F k) hN hS_ind hS_asm
    (fun i ↦ Filter.Eventually.of_forall fun p ↦ IsSelfAdjoint.smul (star_trivial _)
      (isSelfAdjoint_clampOp M' _)) (by positivity : 0 < 2 * M')
    (fun i ↦ Filter.Eventually.of_forall (hS_bdd i)) hV4_pos
    (by rw [ContinuousLinearMap.nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hV_tr)
    (by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), hV_norm]; positivity)
    le_rfl (by positivity : 0 < 2 * R)
    (fun i ↦ by rw [hS_mean i, zero_smul])
    (fun i m hm ↦ by
      simp_rw [hS_pow i m]
      have hYpow_int : Integrable (fun ω ↦ (Y i ω) ^ (2 * m)) μ :=
        Integrable.of_bound ((continuous_pow (2 * m)).comp_aestronglyMeasurable (hY_asm i))
          (M' ^ (2 * m)) (by filter_upwards [hYb i] with ω hω; exact norm_pow_clm_le_exact hω _)
      have hsnd_eq : ∫ p : (Fin N → Bool) × Ω, (Y i p.2) ^ (2 * m) ∂((radMeasure N).prod μ) =
          ∫ ω, (Y i ω) ^ (2 * m) ∂μ := by
        rw [integral_prod_symm _ (hYpow_int.comp_snd (radMeasure N))]
        simp_rw [integral_const, probReal_univ, one_smul]
      rw [integral_smul, hsnd_eq]
      refine (smul_le_smul_of_nonneg_left (hY_mom i m hm) (by positivity)).trans_eq ?_
      rw [smul_smul, smul_smul]; congr 1
      have h4 : (4 : ℝ) ^ m * R ^ (2 * m - 2) = 4 * (2 * R) ^ (2 * m - 2) := by
        rw [mul_pow, show (2 : ℝ) ^ (2 * m - 2) = (4 : ℝ) ^ (m - 1) by
          rw [show 2 * m - 2 = 2 * (m - 1) by omega, pow_mul]; norm_num]
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]
      calc (4 : ℝ) ^ m * (((2 * m).factorial : ℝ) * R ^ (2 * m - 2) / 2)
          = ((2 * m).factorial : ℝ) * ((4 : ℝ) ^ m * R ^ (2 * m - 2)) / 2 := by ring
        _ = ((2 * m).factorial : ℝ) * (4 * (2 * R) ^ (2 * m - 2)) / 2 := by rw [h4]
        _ = ((2 * m).factorial : ℝ) * (2 * R) ^ (2 * m - 2) / 2 * 4 := by ring)
    hθ₀_pos hθR
  have hV4_norm : ‖(4 : ℝ) • V_op‖ = (2 * σ) ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), hV_norm]; ring
  rw [hV4_norm, mul_zero, zero_add] at hmgf
  refine hsym.trans ?_
  have hEq_arg : ∀ p : (Fin N → Bool) × Ω,
      (2 : ℝ) • ∑ i : Fin N, radSign (p.1 i) • Z i p.2 =
        ∑ i : Fin N, θ₀ • compF b (F k) (S_op i p) :=
    fun p ↦ by
      simp only [Z, S_op, map_smul, Finset.smul_sum, smul_smul]
      exact Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring
  simp_rw [hEq_arg]
  let trCLM : Matrix (F k) (F k) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := Matrix.trace, map_add' := Matrix.trace_add, map_smul' := fun _ _ ↦ by simp }
  have hS_int_m (i : Fin N) : Integrable (fun p ↦ θ₀ • compF b (F k) (S_op i p))
      ((radMeasure N).prod μ) :=
    ((compF b (F k)).integrable_comp (hS_int i)).smul θ₀
  have hExp1_int :
      Integrable (fun p ↦ (exp (∑ i : Fin N, θ₀ • compF b (F k) (S_op i p)) - 1).trace)
        ((radMeasure N).prod μ) := by
    refine trCLM.integrable_comp ((Integrable.of_bound
      (continuous_exp_real.measurable.comp_aemeasurable
        (integrable_sum_local fun i _ ↦ hS_int_m i).aemeasurable).aestronglyMeasurable
      (Real.exp ((N : ℝ) * (θ₀ * (2 * M')))) (Filter.Eventually.of_forall fun p ↦ ?_)).sub
      (integrable_const 1))
    refine (norm_exp_le_real norm_one_matrix_le _).trans (Real.exp_le_exp.mpr ?_)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin N ↦ θ₀ * (2 * M'))
      fun i _ ↦ ?_).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))
    rw [norm_smul, Real.norm_of_nonneg hθ₀_pos.le]
    exact mul_le_mul_of_nonneg_left ((norm_compF_le b (F k) _).trans (hS_bdd i p)) hθ₀_pos.le
  have hsub_tr : ∀ p, (exp (∑ i : Fin N, θ₀ • compF b (F k) (S_op i p)) - 1 -
      ∑ i : Fin N, θ₀ • compF b (F k) (S_op i p)).trace =
      (exp (∑ i : Fin N, θ₀ • compF b (F k) (S_op i p)) - 1).trace -
      (∑ i : Fin N, θ₀ • compF b (F k) (S_op i p)).trace :=
    fun _ ↦ Matrix.trace_sub _ _
  simp_rw [hsub_tr]
  have hsum_tr_int : Integrable (fun p ↦ (∑ i : Fin N, θ₀ • compF b (F k) (S_op i p)).trace)
      ((radMeasure N).prod μ) := trCLM.integrable_comp (integrable_sum_local fun i _ ↦ hS_int_m i)
  rw [integral_sub hExp1_int hsum_tr_int]
  have htr0 :
      ∫ p, (∑ i : Fin N, θ₀ • compF b (F k) (S_op i p)).trace ∂((radMeasure N).prod μ) = 0 := by
    change ∫ p, trCLM (∑ i : Fin N, θ₀ • compF b (F k) (S_op i p)) ∂((radMeasure N).prod μ) = 0
    rw [trCLM.integral_comp_comm (integrable_sum_local fun i _ ↦ hS_int_m i),
      integral_sum_local fun i _ ↦ hS_int_m i]
    have hz (i : Fin N) : ∫ p, θ₀ • compF b (F k) (S_op i p) ∂((radMeasure N).prod μ) = 0 := by
      rw [integral_smul, (compF b (F k)).integral_comp_comm (hS_int i), hS_mean i, map_zero,
        smul_zero]
    simp [hz]
  rw [htr0, sub_zero]; exact hmgf

private lemma operator_bernstein_uncentered_selfAdjoint {V Ω : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)]
    {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → (V →L[ℝ] V)} (hIndep : iIndepFun X μ)
    (hSymm : ∀ i, ∀ᵐ ω ∂μ, IsSelfAdjoint (X i ω)) (hInt1 : ∀ i, Integrable (X i) μ)
    {V_op : V →L[ℝ] V} (hV_pos : V_op.IsPositive) (hV_tr : V_op.nuclearENorm < ⊤)
    {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) (hV_norm : ‖V_op‖ = σ ^ 2)
    (hMomInt : ∀ i (m : ℕ), 1 ≤ m → Integrable (fun ω ↦ (X i ω) ^ (2 * m)) μ)
    (hMom : ∀ i (m : ℕ), 1 ≤ m →
      (∫ ω, (X i ω) ^ (2 * m) ∂μ) ≤
        (((Nat.factorial (2 * m) : ℝ) * R ^ (2 * m - 2)) / 2) • V_op)
    {δ : ℝ} (hδ : 0 < δ) :
    let β := Real.log (4 * V_op.operatorTrace / (δ * σ ^ 2))
    let bound := 8 * R * β / (N : ℝ) + 4 * σ * Real.sqrt (2 * β / (N : ℝ))
    μ.real {ω | bound < ‖(N : ℝ)⁻¹ • ∑ i : Fin N, (X i ω - ∫ ω', X i ω' ∂μ)‖} ≤ δ := by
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
  obtain ⟨θ, hθ_pos, hθR, _, hopt⟩ := scalar_bernstein_opt hN (by positivity : 0 < 2 * R)
    (by positivity : 0 < 2 * σ) hδ hδ1 hd_ge1
  have hbound_eq : 4 * (2 * R) * Real.log (4 * (V_op.operatorTrace / σ ^ 2) / δ) / (N : ℝ) +
      2 * (2 * σ) * Real.sqrt (2 * Real.log (4 * (V_op.operatorTrace / σ ^ 2) / δ) / (N : ℝ)) =
      bound := by rw [← hβ_eq]; simp only [bound]; ring
  rw [hbound_eq] at hopt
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
  have hM_bound (M : ℕ) := clamped_uncentered_tail_bound b hV_pos hV_tr hF_mono hF_union
    htail_lim hN hIndep hSymm hInt1 hR hσ hV_norm hMomInt hMom hθ_pos hbound_pos hθR M
  have hmean_tend (i : Fin N) := clamped_mean_tendsto (hSymm i) (hInt1 i)
    (hMomInt i 1 le_rfl) hV_pos hV_norm (by simpa using hMom i 1 le_rfl)
  have hM_tend : ∀ᵐ ω ∂μ, Tendsto (fun M ↦ ‖(N : ℝ)⁻¹ • ∑ i : Fin N,
      (clampOp ((M + 1 : ℕ) : ℝ) (X i ω) - ∫ ω', clampOp ((M + 1 : ℕ) : ℝ) (X i ω') ∂μ)‖) atTop
      (𝓝 ‖(N : ℝ)⁻¹ • ∑ i : Fin N, (X i ω - ∫ ω', X i ω' ∂μ)‖) := by
    filter_upwards [(ae_ball_iff (Finset.univ : Finset (Fin N)).countable_toSet).mpr
      fun i _ ↦ hSymm i] with ω hωs
    have h_each (i : Fin N) (hi : i ∈ Finset.univ) :
        Tendsto (fun M : ℕ ↦ clampOp ((M + 1 : ℕ) : ℝ) (X i ω) -
          ∫ ω', clampOp ((M + 1 : ℕ) : ℝ) (X i ω') ∂μ) atTop (𝓝 (X i ω - ∫ ω', X i ω' ∂μ)) := by
      have hX_ev : Tendsto (fun M : ℕ ↦ clampOp ((M + 1 : ℕ) : ℝ) (X i ω)) atTop (𝓝 (X i ω)) := by
        refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨⌈‖X i ω‖⌉₊, fun M hM ↦ ?_⟩)
        exact (clampOp_eq_self_of_norm_le (hωs i hi) ((Nat.le_ceil _).trans
          (by exact_mod_cast hM.trans (Nat.le_succ M)))).symm
      exact hX_ev.sub (hmean_tend i)
    have hsum_t : ∀ s : Finset (Fin N), Tendsto
        (fun M : ℕ ↦ ∑ i ∈ s, (clampOp ((M + 1 : ℕ) : ℝ) (X i ω) -
          ∫ ω', clampOp ((M + 1 : ℕ) : ℝ) (X i ω') ∂μ)) atTop
        (𝓝 (∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ))) := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp
      | @insert a s' ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (h_each a (Finset.mem_univ a)).add ih
    exact continuous_norm.continuousAt.tendsto.comp ((hsum_t Finset.univ).const_smul (N : ℝ)⁻¹)
  exact (measureReal_gt_le_of_tendsto_ae hM_tend hM_bound tendsto_const_nhds).trans hopt

end UncenteredHelpers

/-! ### Section 2: General uncentered Operator Bernstein inequalities -/

section UncenteredBernstein

/-- **General Uncentered Operator Bernstein Inequality (Heterogeneous Means)**: for `N > 0`
independent random bounded operators `X : Fin N → Ω → (V →L[ℝ] W)` (not assumed centered) whose
symmetric moments are dominated by `V_op` and `W_op` with `max ‖V_op‖ ‖W_op‖ = σ ^ 2`, the centered
empirical average satisfies the intrinsic-dimension Bernstein tail bound with
`β = Real.log (4 * (V_op.operatorTrace + W_op.operatorTrace) / (δ * σ ^ 2))`. -/
theorem operator_bernstein_uncentered_sum {V W Ω : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace (V →L[ℝ] W)] [BorelSpace (V →L[ℝ] W)]
    {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → (V →L[ℝ] W)} (hIndep : iIndepFun X μ)
    (hInt1 : ∀ i, Integrable (X i) μ)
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
    let bound := 8 * R * β / (N : ℝ) + 4 * σ * Real.sqrt (2 * β / (N : ℝ))
    μ.real {ω | bound < ‖(N : ℝ)⁻¹ • ∑ i : Fin N, (X i ω - ∫ ω', X i ω' ∂μ)‖} ≤ δ := by
  intro β bound
  let _ : MeasurableSpace (WithLp 2 (V × W) →L[ℝ] WithLp 2 (V × W)) := borel _
  have : BorelSpace (WithLp 2 (V × W) →L[ℝ] WithLp 2 (V × W)) := ⟨rfl⟩
  let T : Fin N → Ω → (WithLp 2 (V × W) →L[ℝ] WithLp 2 (V × W)) :=
    fun i ω ↦ hermitianDilationCLM (X i ω)
  have hT_ind : iIndepFun T μ :=
    hIndep.comp (fun _ ↦ hermitianDilationCLM) fun _ ↦ hermitianDilationCLM.continuous.measurable
  let U := blockDiagCLM V_op W_op
  have ⟨hU_tr, hU_trace⟩ := blockDiagCLM_nuclear_and_trace hV_tr hW_tr
  have hmain := operator_bernstein_uncentered_selfAdjoint (X := T) (V_op := U) hN hT_ind
    (fun i ↦ Filter.Eventually.of_forall fun ω ↦ by
      rw [show T i ω = (X i ω).hermitianDilation from hermitianDilationCLM_apply _]
      exact ContinuousLinearMap.isSelfAdjoint_hermitianDilation _)
    (fun i ↦ hermitianDilationCLM.integrable_comp (hInt1 i))
    (blockDiagCLM_isPositive hV_pos hW_pos) hU_tr hR hσ
    ((norm_blockDiagCLM V_op W_op).trans hVW_norm)
    (fun i m hm ↦ by
      simp_rw [T, hermitianDilationCLM_apply, hermitianDilation_pow_two_mul_eq]
      exact integrable_blockDiagCLM (hMomVInt i m hm) (hMomWInt i m hm))
    (fun i m hm ↦ by
      simp_rw [T, hermitianDilationCLM_apply, hermitianDilation_pow_two_mul_eq]
      rw [integral_blockDiagCLM (hMomVInt i m hm) (hMomWInt i m hm), blockDiagCLM_smul]
      exact blockDiagCLM_le_blockDiagCLM (hMomV i m hm) (hMomW i m hm)) hδ
  rw [hU_trace] at hmain
  refine le_trans (le_of_eq ?_) hmain
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  have hnorm_eq : ‖(N : ℝ)⁻¹ • ∑ i : Fin N, (T i ω - ∫ ω', T i ω' ∂μ)‖ =
      ‖(N : ℝ)⁻¹ • ∑ i : Fin N, (X i ω - ∫ ω', X i ω' ∂μ)‖ := by
    have : (N : ℝ)⁻¹ • ∑ i : Fin N, (T i ω - ∫ ω', T i ω' ∂μ) =
        ((N : ℝ)⁻¹ • ∑ i : Fin N, (X i ω - ∫ ω', X i ω' ∂μ)).hermitianDilation := by
      rw [← hermitianDilationCLM_apply, map_smul, map_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [T]
      rw [hermitianDilationCLM.integral_comp_comm (hInt1 i), map_sub]
    rw [this, ContinuousLinearMap.norm_hermitianDilation]
  rw [hnorm_eq]

/-- **General Uncentered Operator Bernstein Inequality**: common-mean form for independent random
bounded operators `X : Fin N → Ω → (V →L[ℝ] W)` with common expectation `∫ ω', X ⟨0, hN⟩ ω' ∂μ`. -/
theorem operator_bernstein_uncentered {V W Ω : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace (V →L[ℝ] W)] [BorelSpace (V →L[ℝ] W)]
    {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → (V →L[ℝ] W)} (hIndep : iIndepFun X μ)
    (hInt1 : ∀ i, Integrable (X i) μ)
    (hSameMean : ∀ i, ∫ ω, X i ω ∂μ = ∫ ω, X ⟨0, hN⟩ ω ∂μ)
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
    let bound := 8 * R * β / (N : ℝ) + 4 * σ * Real.sqrt (2 * β / (N : ℝ))
    μ.real {ω | bound < ‖(N : ℝ)⁻¹ • ∑ i : Fin N, X i ω - ∫ ω', X ⟨0, hN⟩ ω' ∂μ‖} ≤ δ := by
  intro β bound
  have hmain := operator_bernstein_uncentered_sum hN hIndep hInt1 hV_pos hV_tr hW_pos hW_tr
    hR hσ hVW_norm hMomVInt hMomWInt hMomV hMomW hδ
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine le_trans (le_of_eq ?_) hmain
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  have hEq : (N : ℝ)⁻¹ • ∑ i : Fin N, (X i ω - ∫ ω', X i ω' ∂μ) =
      (N : ℝ)⁻¹ • ∑ i : Fin N, X i ω - ∫ ω', X ⟨0, hN⟩ ω' ∂μ := by
    simp_rw [hSameMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ N, smul_sub, smul_smul, inv_mul_cancel₀ hNne,
      one_smul]
  rw [hEq]

/-- Lower-probability form of the general uncentered Operator Bernstein inequality. -/
theorem operator_bernstein_uncentered_le {V W Ω : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace (V →L[ℝ] W)] [BorelSpace (V →L[ℝ] W)]
    {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → (V →L[ℝ] W)} (hIndep : iIndepFun X μ)
    (hInt1 : ∀ i, Integrable (X i) μ)
    (hSameMean : ∀ i, ∫ ω, X i ω ∂μ = ∫ ω, X ⟨0, hN⟩ ω ∂μ)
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
    let bound := 8 * R * β / (N : ℝ) + 4 * σ * Real.sqrt (2 * β / (N : ℝ))
    1 - δ ≤ μ.real {ω | ‖(N : ℝ)⁻¹ • ∑ i : Fin N, X i ω - ∫ ω', X ⟨0, hN⟩ ω' ∂μ‖ ≤ bound} := by
  intro β bound
  have htail := operator_bernstein_uncentered hN hIndep hInt1 hSameMean hV_pos hV_tr hW_pos hW_tr
    hR hσ hVW_norm hMomVInt hMomWInt hMomV hMomW hδ
  have hcov : Set.univ ⊆
      {ω | ‖(N : ℝ)⁻¹ • ∑ i : Fin N, X i ω - ∫ ω', X ⟨0, hN⟩ ω' ∂μ‖ ≤ bound} ∪
      {ω | bound < ‖(N : ℝ)⁻¹ • ∑ i : Fin N, X i ω - ∫ ω', X ⟨0, hN⟩ ω' ∂μ‖} :=
    fun ω _ ↦ le_or_gt ‖(N : ℝ)⁻¹ • ∑ i : Fin N, X i ω - ∫ ω', X ⟨0, hN⟩ ω' ∂μ‖ bound
  have huniv : (1 : ℝ) ≤
      μ.real {ω | ‖(N : ℝ)⁻¹ • ∑ i : Fin N, X i ω - ∫ ω', X ⟨0, hN⟩ ω' ∂μ‖ ≤ bound} +
      μ.real {ω | bound < ‖(N : ℝ)⁻¹ • ∑ i : Fin N, X i ω - ∫ ω', X ⟨0, hN⟩ ω' ∂μ‖} := by
    rw [← probReal_univ (μ := μ)]
    exact (measureReal_mono hcov (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  linarith

end UncenteredBernstein

/-! ### Section 3: Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuity

/-- Non-vacuity witness: nontrivial independent centered rank-one Rademacher operators on
`EuclideanSpace ℝ (Fin 2)` satisfy every hypothesis of `operator_bernstein_selfAdjoint` with
`V_op ≠ 0`, `R = 1`, `σ = 1`, and `δ = 1 / 2`. -/
theorem exists_operator_bernstein_witness :
    let V := EuclideanSpace ℝ (Fin 2)
    let _ : MeasurableSpace (V →L[ℝ] V) := borel _
    ∃ (μ : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure μ)
      (X : Fin 2 → (Fin 2 → Bool) → (V →L[ℝ] V)) (V_op : V →L[ℝ] V),
      V_op ≠ 0 ∧ iIndepFun X μ ∧ (∀ i, ∀ᵐ ω ∂μ, IsSelfAdjoint (X i ω)) ∧
      (∀ i, ∫ ω, X i ω ∂μ = 0) ∧ V_op.IsPositive ∧ V_op.nuclearENorm < ⊤ ∧ ‖V_op‖ = 1 ^ 2 ∧
      (∀ i (m : ℕ), 1 ≤ m →
        (∫ ω, (X i ω) ^ (2 * m) ∂μ) ≤
          (((Nat.factorial (2 * m) : ℝ) * (1 : ℝ) ^ (2 * m - 2)) / 2) • V_op) ∧
      μ.real {ω | 4 * 1 * Real.log (4 * V_op.operatorTrace / ((1 / 2 : ℝ) * 1 ^ 2)) / (2 : ℝ) +
        2 * 1 * Real.sqrt
          (2 * Real.log (4 * V_op.operatorTrace / ((1 / 2 : ℝ) * 1 ^ 2)) / (2 : ℝ)) <
        ‖(2 : ℝ)⁻¹ • ∑ i : Fin 2, X i ω‖} ≤ (1 / 2 : ℝ) := by
  let V := EuclideanSpace ℝ (Fin 2)
  let _ : MeasurableSpace (V →L[ℝ] V) := borel _
  have : BorelSpace (V →L[ℝ] V) := ⟨rfl⟩
  have := isProbabilityMeasure_coinMeasure; have := isProbabilityMeasure_radMeasure 2
  let e₀ : V := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
  let P₀ : V →L[ℝ] V := InnerProductSpace.rankOne ℝ e₀ e₀
  let X : Fin 2 → (Fin 2 → Bool) → (V →L[ℝ] V) := fun i ε ↦ radSign (ε i) • P₀
  have hP₀_pos : P₀.IsPositive := by
    refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (by
      simp [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, P₀]), fun x ↦ ?_⟩
    simp only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, P₀,
      InnerProductSpace.rankOne_apply, inner_smul_left, RCLike.conj_to_real]
    rw [real_inner_comm x e₀]; exact mul_self_nonneg _
  have hP₀_norm : ‖P₀‖ = 1 := by
    rw [show P₀ = InnerProductSpace.rankOne ℝ e₀ e₀ from rfl,
      InnerProductSpace.norm_rankOne, he₀, mul_one]
  have hP₀_tr : P₀.nuclearENorm < ⊤ := by
    rw [show P₀ = InnerProductSpace.rankOne ℝ e₀ e₀ from rfl,
      ContinuousLinearMap.nuclearENorm_rankOne]; exact ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top
  have hIndep : iIndepFun X (radMeasure 2) :=
    (iIndepFun_pi (μ := fun _ : Fin 2 ↦ coinMeasure) (X := fun _ b ↦ b)
      fun _ ↦ measurable_id.aemeasurable).comp (fun _ b ↦ radSign b • P₀)
      fun _ ↦ measurable_of_countable _
  have hSymm (i : Fin 2) : ∀ᵐ ε ∂(radMeasure 2), IsSelfAdjoint (X i ε) :=
    Filter.Eventually.of_forall fun ε ↦ IsSelfAdjoint.smul (star_trivial _)
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hP₀_pos.1)
  have hMean (i : Fin 2) : ∫ ε, X i ε ∂(radMeasure 2) = 0 := by
    change ∫ ε, radSign (ε i) • P₀ ∂(radMeasure 2) = 0
    rw [integral_smul_const, integral_radSign_eval i, zero_smul]
  have hMom (i : Fin 2) (m : ℕ) (hm : 1 ≤ m) :
      (∫ ε, (X i ε) ^ (2 * m) ∂(radMeasure 2)) ≤
        (((Nat.factorial (2 * m) : ℝ) * (1 : ℝ) ^ (2 * m - 2)) / 2) • P₀ := by
    have hpow : ∀ ε, (X i ε) ^ (2 * m) = P₀ := fun ε ↦ by
      have hsq : radSign (ε i) ^ 2 = 1 := by cases ε i <;> norm_num [radSign]
      rw [show X i ε = radSign (ε i) • P₀ from rfl, smul_pow, pow_mul, hsq, one_pow, one_smul]
      have h2m : 2 * m = (2 * m - 1) + 1 := by omega
      rw [h2m, ContinuousLinearMap.rankOne_self_pow_succ, he₀, one_pow, one_smul]
    simp_rw [hpow, integral_const, probReal_univ, one_smul]
    rw [← sub_nonneg,
      show (((Nat.factorial (2 * m) : ℝ) * (1 : ℝ) ^ (2 * m - 2)) / 2) • P₀ - P₀ =
        (((Nat.factorial (2 * m) : ℝ) * (1 : ℝ) ^ (2 * m - 2)) / 2 - 1) • P₀ by
        rw [sub_smul, one_smul]]
    have hfac : (2 : ℝ) ≤ (Nat.factorial (2 * m) : ℝ) := by
      exact_mod_cast (show 2 ≤ Nat.factorial (2 * m) from by
        have := Nat.factorial_le (show 2 ≤ 2 * m by omega); simpa using this)
    exact smul_nonneg (by rw [one_pow, mul_one]; linarith)
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr hP₀_pos)
  refine ⟨radMeasure 2, inferInstance, X, P₀, fun h0 ↦ by simp [h0] at hP₀_norm, hIndep, hSymm,
    hMean, hP₀_pos, hP₀_tr, by simpa using hP₀_norm, hMom, ?_⟩
  exact operator_bernstein_selfAdjoint (by norm_num : 0 < 2) hIndep
    hSymm (fun _ ↦ Integrable.of_finite)
    hMean hP₀_pos hP₀_tr zero_lt_one zero_lt_one (by simpa using hP₀_norm)
    (fun _ _ _ ↦ Integrable.of_finite) hMom (by norm_num : (0 : ℝ) < 1 / 2)

end NonVacuity

end ProbabilityTheory
