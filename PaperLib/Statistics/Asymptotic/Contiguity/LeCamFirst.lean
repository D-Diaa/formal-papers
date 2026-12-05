module

public import PaperLib.Statistics.Asymptotic.Contiguity.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Le Cam's First Lemma and Gaussian Shift Separation Witnesses

Le Cam's first lemma characterizing asymptotic contiguity via the distributional limit of the
Radon–Nikodym derivative `((Q i).rnDeriv (P i) ·).toReal` under `P i`, together with its Gaussian
log-likelihood mutual contiguity corollary and active positive/negative Gaussian shift witnesses on
`ℝ`.

## Main declarations

- `MeasureTheory.integral_le_one_of_tendstoInDistribution_rnDeriv`: any nonnegative integrable
  distributional limit `L` of `((Q i).rnDeriv (P i) ·).toReal` along a nontrivial filter satisfies
  `∫ ω', L ω' ∂P' ≤ 1`.
- `MeasureTheory.tendsto_singularPart_univ_of_tendstoInDistribution_rnDeriv_integral_eq_one`,
  `MeasureTheory.isContiguous_of_tendstoInDistribution_rnDeriv_integral_eq_one`: unit expectation
  `∫ ω', L ω' ∂P' = 1` forces vanishing singular mass and contiguity `IsContiguous l Q P`.
- `MeasureTheory.integral_eq_one_of_isContiguous_of_tendstoInDistribution_rnDeriv`,
  `MeasureTheory.isContiguous_atTop_iff_integral_eq_one_of_tendstoInDistribution_rnDeriv`:
  sequential converse and unit-expectation equivalence along `atTop`.
- `ProbabilityTheory.integral_exp_gaussianReal_neg_half_var`,
  `MeasureTheory.isMutuallyContiguous_of_tendstoInDistribution_gaussianReal`,
  `MeasureTheory.isMutuallyContiguous_of_eventually_ac_tendstoInDistribution_gaussianReal`:
  Gaussian log-likelihood criterion for mutual contiguity `IsMutuallyContiguous l P Q`.
- `ProbabilityTheory.isMutuallyContiguous_gaussianReal_inv_nat_add_one`,
  `ProbabilityTheory.not_isContiguous_gaussianReal_nat`,
  `ProbabilityTheory.not_isMutuallyContiguous_gaussianReal_nat`: positive and negative Gaussian
  shift separation witnesses on `ℝ`.
-/

@[expose] public section

open Filter Set BoundedContinuousFunction ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory


section LeCamFirstLemma

private noncomputable def truncBCF (M : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ max 0 (min x M))
    (continuous_const.max (continuous_id.min continuous_const)) |M| fun x ↦ by
      rw [Real.norm_of_nonneg (le_max_left 0 _)]
      exact (max_le_max_left 0 (min_le_right x M)).trans (max_le (abs_nonneg M) (le_abs_self M))

@[simp] private lemma truncBCF_apply (M x : ℝ) : truncBCF M x = max 0 (min x M) := rfl

private lemma truncBCF_nonneg (M x : ℝ) : 0 ≤ truncBCF M x := le_max_left 0 _

private lemma truncBCF_le_of_nonneg {M x : ℝ} (hx : 0 ≤ x) : truncBCF M x ≤ x :=
  max_le hx (min_le_left x M)

private lemma truncBCF_le_const {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : truncBCF M x ≤ M :=
  max_le hM (min_le_right x M)

private noncomputable def lowBumpBCF (η : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ max 0 (min 1 (2 - 2 * x / η)))
    (continuous_const.max (continuous_const.min
      (continuous_const.sub ((continuous_const.mul continuous_id).div_const η)))) 1 fun _ ↦ by
      rw [Real.norm_of_nonneg (le_max_left 0 _)]; exact max_le zero_le_one (min_le_left _ _)

@[simp] private lemma lowBumpBCF_apply (η x : ℝ) :
    lowBumpBCF η x = max 0 (min 1 (2 - 2 * x / η)) := rfl

private lemma integrable_comp_bcf {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure Ω} [IsFiniteMeasure μ]
    (f : E →ᵇ ℝ) {X : Ω → E} (hX : AEMeasurable X μ) : Integrable (fun ω ↦ f (X ω)) μ :=
  Integrable.of_bound (f.continuous.measurable.comp_aemeasurable hX).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun ω ↦ f.norm_coe_le_norm (X ω))

private lemma tendsto_integral_truncBCF {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {L : Ω' → ℝ} (hL0 : 0 ≤ᵐ[P'] L) (hL_int : Integrable L P') :
    Tendsto (fun n : ℕ ↦ ∫ ω', truncBCF (n : ℝ) (L ω') ∂P') atTop (𝓝 (∫ ω', L ω' ∂P')) := by
  refine tendsto_integral_of_dominated_convergence (fun ω' ↦ ‖L ω'‖)
    (fun n ↦ (truncBCF (n : ℝ)).continuous.comp_aestronglyMeasurable hL_int.aestronglyMeasurable)
    hL_int.norm (fun n ↦ ?_) ?_
  · filter_upwards [hL0] with ω' hω'
    rw [Real.norm_of_nonneg (truncBCF_nonneg _ _), Real.norm_of_nonneg hω']
    exact truncBCF_le_of_nonneg hω'
  · filter_upwards [hL0] with ω' hω'
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (L ω')) fun n hn ↦ ?_
    have hLn : L ω' ≤ (n : ℝ) := (Nat.le_ceil (L ω')).trans (Nat.cast_le.mpr hn)
    simp only [truncBCF_apply, min_eq_left hLn, max_eq_right (show 0 ≤ L ω' from hω')]

private lemma lebesgue_decomp_setIntegral_approx {Ω : Type*} [MeasurableSpace Ω]
    (Q P : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : Set Ω} (hA : MeasurableSet A) :
    Q.real A = (Q.singularPart P).real A + ∫ ω in A, (Q.rnDeriv P ω).toReal ∂P := by
  have hQ : Q.real A = (Q.singularPart P).real A + (P.withDensity (Q.rnDeriv P)).real A := by
    conv_lhs => rw [Measure.haveLebesgueDecomposition_add Q P]
    exact measureReal_add_apply
  rw [hQ, ← Measure.setIntegral_toReal_rnDeriv_eq_withDensity' hA]

section ProbFamilies
variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P Q : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  [∀ i, IsProbabilityMeasure (Q i)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P']

/-- **Le Cam's First Lemma, Part (1)**: if `((Q i).rnDeriv (P i) ·).toReal` converges in
distribution under `P i` along `l ≠ ⊥` to a nonnegative integrable `L`, then `∫ L ∂P' ≤ 1`. -/
theorem integral_le_one_of_tendstoInDistribution_rnDeriv [NeBot l] {L : Ω' → ℝ}
    (hL_dist : TendstoInDistribution (fun i ω ↦ ((Q i).rnDeriv (P i) ω).toReal) l L P P')
    (hL0 : 0 ≤ᵐ[P'] L) (hL_int : Integrable L P') : ∫ ω', L ω' ∂P' ≤ 1 := by
  refine le_of_tendsto (tendsto_integral_truncBCF hL0 hL_int) (Eventually.of_forall fun n ↦ ?_)
  refine le_of_tendsto ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hL_dist.forall_aemeasurable hL_dist.aemeasurable_limit).mp hL_dist (truncBCF (n : ℝ)))
    (Eventually.of_forall fun i ↦ ?_)
  refine (integral_mono (integrable_comp_bcf (truncBCF (n : ℝ)) (hL_dist.forall_aemeasurable i))
    Measure.integrable_toReal_rnDeriv fun _ ↦ truncBCF_le_of_nonneg ENNReal.toReal_nonneg).trans ?_
  rw [Measure.integral_toReal_rnDeriv', probReal_univ]
  linarith [measureReal_nonneg (μ := (Q i).singularPart (P i)) (s := univ)]

/-- Under the hypotheses of Le Cam's first lemma with `∫ ω', L ω' ∂P' = 1`, the singular mass
`((Q i).singularPart (P i)).real univ` converges to `0` along `l`. -/
theorem tendsto_singularPart_univ_of_tendstoInDistribution_rnDeriv_integral_eq_one {L : Ω' → ℝ}
    (hL_dist : TendstoInDistribution (fun i ω ↦ ((Q i).rnDeriv (P i) ω).toReal) l L P P')
    (hL0 : 0 ≤ᵐ[P'] L) (hL_int : Integrable L P') (hL1 : ∫ ω', L ω' ∂P' = 1) :
    Tendsto (fun i ↦ ((Q i).singularPart (P i)).real univ) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have h_dct := tendsto_integral_truncBCF hL0 hL_int; rw [hL1, Metric.tendsto_atTop] at h_dct
  obtain ⟨M, hM⟩ := h_dct (ε / 2) (half_pos hε)
  have hM_lt := hM M le_rfl; rw [Real.dist_eq, abs_lt] at hM_lt
  have hconv := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hL_dist.forall_aemeasurable hL_dist.aemeasurable_limit).mp hL_dist (truncBCF (M : ℝ))
  filter_upwards [hconv.eventually (lt_mem_nhds (by linarith [hM_lt.1] :
    1 - ε / 2 < ∫ ω', truncBCF (M : ℝ) (L ω') ∂P'))] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hle := (integral_mono (integrable_comp_bcf (truncBCF (M : ℝ))
    (hL_dist.forall_aemeasurable i)) Measure.integrable_toReal_rnDeriv
    fun _ ↦ truncBCF_le_of_nonneg ENNReal.toReal_nonneg).trans_eq
    (by simpa [probReal_univ] using (Measure.integral_toReal_rnDeriv' (μ := Q i) (ν := P i)))
  linarith

private lemma isContiguous_of_approx_density_integral_eq_one
    {L_seq : (i : ι) → Ω i → ℝ} {L : Ω' → ℝ} {b : ι → ℝ}
    (hL_dist : TendstoInDistribution L_seq l L P P') (hL_seq0 : ∀ i ω, 0 ≤ L_seq i ω)
    (hL_seq_int : ∀ i, Integrable (L_seq i) (P i))
    (hL0 : 0 ≤ᵐ[P'] L) (hL_int : Integrable L P') (hL1 : ∫ ω', L ω' ∂P' = 1)
    (hb : Tendsto b l (𝓝 0))
    (happrox : ∀ᶠ i in l, ∀ A : Set (Ω i), MeasurableSet A →
      (Q i).real A ≤ ∫ ω in A, L_seq i ω ∂(P i) + b i ∧
        ∫ ω in A, L_seq i ω ∂(P i) ≤ (Q i).real A + b i) : IsContiguous l Q P := by
  rw [isContiguous_iff_tendsto_measureReal]; intro A hA hPA
  rw [Metric.tendsto_nhds]; intro ε hε
  have h_dct := tendsto_integral_truncBCF hL0 hL_int; rw [hL1, Metric.tendsto_atTop] at h_dct
  obtain ⟨M, hM⟩ := h_dct (ε / 5) (by positivity)
  have hM_lt := hM M le_rfl; rw [Real.dist_eq, abs_lt] at hM_lt
  have hconv := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hL_dist.forall_aemeasurable hL_dist.aemeasurable_limit).mp hL_dist (truncBCF (M : ℝ))
  have hev_P : ∀ᶠ i in l, ((M : ℝ) + 1) * (P i).real (A i) < ε / 5 :=
    (by simpa using hPA.const_mul ((M : ℝ) + 1) :
      Tendsto (fun i ↦ ((M : ℝ) + 1) * (P i).real (A i)) l (𝓝 0)).eventually
      (gt_mem_nhds (by positivity))
  filter_upwards [hconv.eventually (lt_mem_nhds (by linarith [hM_lt.1] :
    1 - ε / 5 < ∫ ω', truncBCF (M : ℝ) (L ω') ∂P')),
    hb.eventually (gt_mem_nhds (by positivity : 0 < ε / 5)), hev_P, happrox]
    with i hi_trunc hi_b hi_P hi_approx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have htrunc_int := integrable_comp_bcf (truncBCF (M : ℝ)) (hL_dist.forall_aemeasurable i)
  have hdiff_int := (hL_seq_int i).sub htrunc_int
  have hQA_le := (hi_approx (A i) (hA i)).1
  have huniv_le : ∫ ω, L_seq i ω ∂(P i) ≤ 1 + b i := by
    simpa [setIntegral_univ, probReal_univ] using (hi_approx univ MeasurableSet.univ).2
  have h_split : ∫ ω in A i, L_seq i ω ∂(P i) = ∫ ω in A i, truncBCF (M : ℝ) (L_seq i ω) ∂(P i) +
      ∫ ω in A i, (L_seq i ω - truncBCF (M : ℝ) (L_seq i ω)) ∂(P i) := by
    conv_lhs => rw [show L_seq i = (fun ω ↦ truncBCF (M : ℝ) (L_seq i ω)) +
      (fun ω ↦ L_seq i ω - truncBCF (M : ℝ) (L_seq i ω)) by ext; simp]
    exact integral_add htrunc_int.integrableOn hdiff_int.integrableOn
  have h_head : ∫ ω in A i, truncBCF (M : ℝ) (L_seq i ω) ∂(P i) ≤ (M : ℝ) * (P i).real (A i) :=
    (setIntegral_mono htrunc_int.integrableOn integrableOn_const
      fun ω ↦ truncBCF_le_const (Nat.cast_nonneg M) (L_seq i ω)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, mul_comm])
  have h_tail : ∫ ω in A i, (L_seq i ω - truncBCF (M : ℝ) (L_seq i ω)) ∂(P i) ≤
      ∫ ω, L_seq i ω ∂(P i) - ∫ ω, truncBCF (M : ℝ) (L_seq i ω) ∂(P i) :=
    (setIntegral_le_integral hdiff_int
      (ae_of_all _ fun ω ↦ sub_nonneg.mpr (truncBCF_le_of_nonneg (hL_seq0 i ω)))).trans_eq
      (integral_sub (hL_seq_int i) htrunc_int)
  linarith [show (M : ℝ) * (P i).real (A i) ≤ ((M : ℝ) + 1) * (P i).real (A i) by
    nlinarith [measureReal_nonneg (μ := P i) (s := A i)]]

/-- **Le Cam's First Lemma, Part (2)**: if `((Q i).rnDeriv (P i) ·).toReal` converges in
distribution under `P i` along `l` to `L ≥ 0` with `∫ L ∂P' = 1`, then `IsContiguous l Q P`. -/
theorem isContiguous_of_tendstoInDistribution_rnDeriv_integral_eq_one {L : Ω' → ℝ}
    (hL_dist : TendstoInDistribution (fun i ω ↦ ((Q i).rnDeriv (P i) ω).toReal) l L P P')
    (hL0 : 0 ≤ᵐ[P'] L) (hL_int : Integrable L P') (hL1 : ∫ ω', L ω' ∂P' = 1) :
    IsContiguous l Q P := by
  refine isContiguous_of_approx_density_integral_eq_one hL_dist (fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun _ ↦ Measure.integrable_toReal_rnDeriv) hL0 hL_int hL1
    (tendsto_singularPart_univ_of_tendstoInDistribution_rnDeriv_integral_eq_one hL_dist hL0 hL_int
      hL1) (Eventually.of_forall fun i A hA ↦ ?_)
  rw [lebesgue_decomp_setIntegral_approx (Q i) (P i) hA]
  have h0 : 0 ≤ ((Q i).singularPart (P i)).real A := measureReal_nonneg
  have hle := measureReal_mono (μ := (Q i).singularPart (P i)) (subset_univ A)
  exact ⟨by linarith, by linarith⟩
end ProbFamilies

section SeqFirstLemma
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P Q : (n : ℕ) → Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {L : Ω' → ℝ}

/-- **Le Cam's First Lemma, Part (3)**: along `atTop`, contiguity `IsContiguous atTop Q P` and
distributional convergence of `((Q n).rnDeriv (P n) ·).toReal` to `L ≥ 0` force `∫ L ∂P' = 1`. -/
theorem integral_eq_one_of_isContiguous_of_tendstoInDistribution_rnDeriv
    (hL_dist : TendstoInDistribution (fun n ω ↦ ((Q n).rnDeriv (P n) ω).toReal) atTop L P P')
    (hL0 : 0 ≤ᵐ[P'] L) (hL_int : Integrable L P') (hQP : IsContiguous atTop Q P) :
    ∫ ω', L ω' ∂P' = 1 := by
  refine le_antisymm (integral_le_one_of_tendstoInDistribution_rnDeriv hL_dist hL0 hL_int)
    (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  obtain ⟨δ, hδ, N₁, hN₁⟩ :=
    isContiguous_atTop_iff_forall_pos_exists_lt.mp hQP (ε / 2) (half_pos hε)
  let K : ℝ := δ⁻¹ + 1
  have hK_pos : 0 < K := by positivity
  have hK_inv_lt : K⁻¹ < δ := (inv_lt_comm₀ hK_pos hδ).mpr (by linarith [inv_pos.mpr hδ])
  let M : ℕ := Nat.ceil K
  have hbound (n : ℕ) (hn : n ≥ N₁) :
      1 - ε / 2 ≤ ∫ ω, truncBCF (M : ℝ) (((Q n).rnDeriv (P n) ω).toReal) ∂(P n) := by
    set Lₙ : Ω n → ℝ := fun ω ↦ ((Q n).rnDeriv (P n) ω).toReal
    have hLn_meas : Measurable Lₙ := (Measure.measurable_rnDeriv _ _).ennreal_toReal
    have hLn_int : Integrable Lₙ (P n) := Measure.integrable_toReal_rnDeriv
    obtain ⟨S, hS_meas, hPS_zero, hQsing_compl⟩ :=
      (Measure.mutuallySingular_singularPart (Q n) (P n)).symm
    let E : Set (Ω n) := S ∪ {ω | K < Lₙ ω}
    have hT_meas : MeasurableSet {ω | K < Lₙ ω} := measurableSet_lt measurable_const hLn_meas
    have hMarkov : K * (P n).real {ω | K < Lₙ ω} ≤ 1 := by
      calc K * (P n).real {ω | K < Lₙ ω}
        _ = ∫ _ in {ω | K < Lₙ ω}, K ∂(P n) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in {ω | K < Lₙ ω}, Lₙ ω ∂(P n) :=
          setIntegral_mono_on integrableOn_const hLn_int.integrableOn hT_meas fun _ hω ↦ le_of_lt hω
        _ ≤ ∫ ω, Lₙ ω ∂(P n) :=
          setIntegral_le_integral hLn_int (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
        _ ≤ 1 := by
          rw [Measure.integral_toReal_rnDeriv', probReal_univ]
          linarith [measureReal_nonneg (μ := (Q n).singularPart (P n)) (s := univ)]
    have hPE_lt : (P n).real E < δ := by
      have hPT_lt : (P n).real {ω | K < Lₙ ω} < δ :=
        ((le_div_iff₀' hK_pos).mpr (by simpa using hMarkov) |>.trans_eq (one_div K)).trans_lt
          hK_inv_lt
      have hPS_real : (P n).real S = 0 := by simp [measureReal_def, hPS_zero]
      linarith [measureReal_union_le (μ := P n) S {ω | K < Lₙ ω}]
    have hQE_lt := hN₁ n hn E (hS_meas.union hT_meas) hPE_lt
    have hQsing_S : ((Q n).singularPart (P n)).real univ = ((Q n).singularPart (P n)).real S := by
      rw [(union_compl_self S).symm, measureReal_union disjoint_compl_right hS_meas.compl]
      simp [measureReal_def, hQsing_compl]
    have h_sing_le : ((Q n).singularPart (P n)).real S ≤ ((Q n).singularPart (P n)).real E :=
      measureReal_mono subset_union_left
        (((Measure.singularPart_le (Q n) (P n) E).trans_lt (measure_lt_top (Q n) E)).ne)
    have h_dens_le : ∫ ω in {ω | K < Lₙ ω}, Lₙ ω ∂(P n) ≤ ∫ ω in E, Lₙ ω ∂(P n) :=
      setIntegral_mono_set hLn_int.integrableOn (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
        subset_union_right.eventuallySubset
    have hQE_eq := lebesgue_decomp_setIntegral_approx (Q n) (P n) (hS_meas.union hT_meas)
    have h_int_split : ∫ ω in {ω | Lₙ ω ≤ K}, Lₙ ω ∂(P n) + ∫ ω in {ω | K < Lₙ ω}, Lₙ ω ∂(P n)
        = 1 - ((Q n).singularPart (P n)).real univ := by
      rw [show {ω | K < Lₙ ω} = {ω | Lₙ ω ≤ K}ᶜ by ext; simp [not_le],
        integral_add_compl (measurableSet_le hLn_meas measurable_const) hLn_int]
      simpa [probReal_univ] using (Measure.integral_toReal_rnDeriv' (μ := Q n) (ν := P n))
    have htrunc_int := integrable_comp_bcf (truncBCF (M : ℝ)) (hL_dist.forall_aemeasurable n)
    have h_trunc_ge : ∫ ω in {ω | Lₙ ω ≤ K}, Lₙ ω ∂(P n) ≤ ∫ ω, truncBCF (M : ℝ) (Lₙ ω) ∂(P n) := by
      refine (setIntegral_mono_on hLn_int.integrableOn htrunc_int.integrableOn
        (measurableSet_le hLn_meas measurable_const) fun ω hω ↦ ?_).trans
        (setIntegral_le_integral htrunc_int (ae_of_all _ fun _ ↦ truncBCF_nonneg _ _))
      rw [truncBCF_apply, min_eq_left ((Set.mem_ofPred_eq.mp hω).trans (Nat.le_ceil K)),
        max_eq_right ENNReal.toReal_nonneg]
    linarith
  have hconv := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hL_dist.forall_aemeasurable hL_dist.aemeasurable_limit).mp hL_dist (truncBCF (M : ℝ))
  have h_lim_ge := ge_of_tendsto hconv (eventually_atTop.mpr ⟨N₁, hbound⟩)
  linarith [integral_mono_ae (integrable_comp_bcf (truncBCF (M : ℝ)) hL_dist.aemeasurable_limit)
    hL_int (by filter_upwards [hL0] with ω' hω' using truncBCF_le_of_nonneg hω')]

/-- Unit-expectation characterization of sequential contiguity in Le Cam's first lemma. -/
theorem isContiguous_atTop_iff_integral_eq_one_of_tendstoInDistribution_rnDeriv
    (hL_dist : TendstoInDistribution (fun n ω ↦ ((Q n).rnDeriv (P n) ω).toReal) atTop L P P')
    (hL0 : 0 ≤ᵐ[P'] L) (hL_int : Integrable L P') :
    IsContiguous atTop Q P ↔ ∫ ω', L ω' ∂P' = 1 :=
  ⟨integral_eq_one_of_isContiguous_of_tendstoInDistribution_rnDeriv hL_dist hL0 hL_int,
    isContiguous_of_tendstoInDistribution_rnDeriv_integral_eq_one hL_dist hL0 hL_int⟩
end SeqFirstLemma

private lemma isContiguous_reverse_of_approx_density_pos
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P Q : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsFiniteMeasure (Q i)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {L_seq : (i : ι) → Ω i → ℝ} {L : Ω' → ℝ} {b : ι → ℝ}
    (hL_dist : TendstoInDistribution L_seq l L P P') (hL_seq0 : ∀ i ω, 0 ≤ L_seq i ω)
    (hL_seq_int : ∀ i, Integrable (L_seq i) (P i)) (hL_pos : ∀ᵐ ω' ∂P', 0 < L ω')
    (hb : Tendsto b l (𝓝 0))
    (hlower : ∀ᶠ i in l, ∀ A : Set (Ω i), MeasurableSet A →
      ∫ ω in A, L_seq i ω ∂(P i) ≤ (Q i).real A + b i) : IsContiguous l P Q := by
  rw [isContiguous_iff_tendsto_measureReal]; intro A hA hQA
  rw [Metric.tendsto_nhds]; intro ε hε
  have h_dct : Tendsto (fun k : ℕ ↦ ∫ ω', lowBumpBCF ((k : ℝ) + 1)⁻¹ (L ω') ∂P') atTop (𝓝 0) := by
    have h0 := tendsto_integral_of_dominated_convergence
      (F := fun k ω' ↦ lowBumpBCF ((k : ℝ) + 1)⁻¹ (L ω'))
      (f := fun _ ↦ (0 : ℝ)) (bound := fun _ ↦ (1 : ℝ))
      (fun k ↦ (lowBumpBCF ((k : ℝ) + 1)⁻¹).continuous.comp_aestronglyMeasurable
        hL_dist.aemeasurable_limit.aestronglyMeasurable) (integrable_const 1)
      (fun k ↦ ae_of_all _ fun ω' ↦ by
        rw [lowBumpBCF_apply, Real.norm_of_nonneg (le_max_left 0 _)]
        exact max_le zero_le_one (min_le_left _ _))
      (by
        filter_upwards [hL_pos] with ω' hω'
        refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (L ω')⁻¹) fun k hk ↦ ?_
        have h1 : 1 ≤ L ω' * ((k : ℝ) + 1) := (inv_le_iff_one_le_mul₀' hω').mp
          (((Nat.le_ceil (L ω')⁻¹).trans (Nat.cast_le.mpr hk)).trans (by linarith))
        have hneg : 2 - 2 * L ω' / ((k : ℝ) + 1)⁻¹ ≤ 0 := by rw [div_inv_eq_mul]; linarith
        simp only [lowBumpBCF_apply, min_eq_right (hneg.trans zero_le_one), max_eq_left hneg])
    simpa using h0
  obtain ⟨k, h_bump_lt⟩ :=
    (h_dct.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).exists
  let η : ℝ := ((k : ℝ) + 1)⁻¹
  have hη_pos : 0 < η := by positivity
  let η₁ : ℝ := η / 2
  have hη₁_pos : 0 < η₁ := half_pos hη_pos
  have hconv := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hL_dist.forall_aemeasurable hL_dist.aemeasurable_limit).mp hL_dist (lowBumpBCF η)
  have hev_Qb : ∀ᶠ i in l, η₁⁻¹ * ((Q i).real (A i) + b i) < ε / 3 :=
    (by simpa using (hQA.add hb).const_mul η₁⁻¹ :
      Tendsto (fun i ↦ η₁⁻¹ * ((Q i).real (A i) + b i)) l (𝓝 0)).eventually
      (gt_mem_nhds (by positivity))
  filter_upwards [hconv.eventually (gt_mem_nhds h_bump_lt), hev_Qb, hlower]
    with i hi_bump hi_Qb hi_low
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let S_low : Set (Ω i) := toMeasurable (P i) {ω | L_seq i ω ≤ η₁}
  have h_low_mass : (P i).real S_low ≤ ∫ ω, lowBumpBCF η (L_seq i ω) ∂(P i) := by
    rw [measureReal_def, measure_toMeasurable, ← measureReal_def]
    have hb_int := integrable_comp_bcf (lowBumpBCF η) (hL_dist.forall_aemeasurable i)
    calc (P i).real {ω | L_seq i ω ≤ η₁}
      _ = ∫ _ in {ω | L_seq i ω ≤ η₁}, (1 : ℝ) ∂(P i) := by
        rw [setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ∫ ω in {ω | L_seq i ω ≤ η₁}, lowBumpBCF η (L_seq i ω) ∂(P i) := by
        refine setIntegral_mono_on₀ integrableOn_const hb_int.integrableOn
          (nullMeasurableSet_le (hL_dist.forall_aemeasurable i) aemeasurable_const) fun ω hω ↦ ?_
        have hle : 2 * L_seq i ω / η ≤ 1 :=
          (div_le_one hη_pos).mpr (by linarith [show L_seq i ω ≤ η / 2 from hω])
        have hge : 1 ≤ 2 - 2 * L_seq i ω / η := by linarith
        simp only [lowBumpBCF_apply, min_eq_left hge, max_eq_right zero_le_one, le_refl]
      _ ≤ ∫ ω, lowBumpBCF η (L_seq i ω) ∂(P i) :=
        setIntegral_le_integral hb_int (ae_of_all _ fun _ ↦ le_max_left 0 _)
  let A_hi : Set (Ω i) := A i \ S_low
  have h_hi_mass : η₁ * (P i).real A_hi ≤ (Q i).real (A i) + b i := by
    calc η₁ * (P i).real A_hi
      _ = ∫ _ in A_hi, η₁ ∂(P i) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in A_hi, L_seq i ω ∂(P i) :=
        setIntegral_mono_on integrableOn_const (hL_seq_int i).integrableOn
          ((hA i).diff (measurableSet_toMeasurable _ _)) fun ω hω ↦
            le_of_lt (not_le.mp fun hle ↦ hω.2 (subset_toMeasurable _ _ hle))
      _ ≤ ∫ ω in A i, L_seq i ω ∂(P i) :=
        setIntegral_mono_set (hL_seq_int i).integrableOn (ae_of_all _ (hL_seq0 i))
          Set.sdiff_subset.eventuallySubset
      _ ≤ (Q i).real (A i) + b i := hi_low (A i) (hA i)
  have h_hi_bound : (P i).real A_hi ≤ η₁⁻¹ * ((Q i).real (A i) + b i) := by
    simpa [div_eq_inv_mul] using (le_div_iff₀' hη₁_pos).mpr h_hi_mass
  have hA_sub : A i ⊆ S_low ∪ A_hi := fun ω hω ↦
    (em (ω ∈ S_low)).elim Or.inl fun h ↦ Or.inr ⟨hω, h⟩
  linarith [(measureReal_mono hA_sub).trans (measureReal_union_le (μ := P i) S_low A_hi)]

/-- Unit exponential expectation `∫ x, Real.exp x ∂gaussianReal (-v / 2) v = 1`. -/
theorem _root_.ProbabilityTheory.integral_exp_gaussianReal_neg_half_var (v : ℝ≥0) :
    ∫ x, Real.exp x ∂gaussianReal (-(v : ℝ) / 2) v = 1 := by
  have hm := mgf_gaussianReal (HasLaw.id (μ := gaussianReal (-(v : ℝ) / 2) v)) 1
  simp only [mgf, id_eq, one_mul, one_pow, mul_one] at hm
  rw [hm, show -(v : ℝ) / 2 + (v : ℝ) / 2 = 0 by ring, Real.exp_zero]

private lemma integrable_and_integral_exp_of_hasLaw_gaussianReal
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {Z : Ω' → ℝ} {v : ℝ≥0}
    (hZ : HasLaw Z (gaussianReal (-(v : ℝ) / 2) v) P') :
    Integrable (fun ω' ↦ Real.exp (Z ω')) P' ∧ ∫ ω', Real.exp (Z ω') ∂P' = 1 := by
  refine ⟨?_, ?_⟩
  · simpa [one_mul] using
      hZ.integrable_fun_comp (integrable_exp_mul_gaussianReal (μ := -(v : ℝ) / 2) (v := v) 1)
  · rw [← Function.comp_def, hZ.integral_comp Real.continuous_exp.measurable.aestronglyMeasurable]
    exact integral_exp_gaussianReal_neg_half_var v

section ProbFamilies
variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P Q : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  [∀ i, IsProbabilityMeasure (Q i)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P']

/-- **Le Cam's First Lemma, Part (4)**: convergence of `Λ i` to `gaussianReal (-(v : ℝ) / 2) v`
and uniform `Real.exp ∘ Λ i` approximation of `Q i` yields `IsMutuallyContiguous l P Q`. -/
theorem isMutuallyContiguous_of_tendstoInDistribution_gaussianReal
    {Λ : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {v : ℝ≥0} {b : ι → ℝ}
    (hΛ_dist : TendstoInDistribution Λ l Z P P')
    (hZ_law : HasLaw Z (gaussianReal (-(v : ℝ) / 2) v) P')
    (hexp_int : ∀ i, Integrable (fun ω ↦ Real.exp (Λ i ω)) (P i)) (hb : Tendsto b l (𝓝 0))
    (happrox : ∀ᶠ i in l, ∀ A : Set (Ω i), MeasurableSet A →
      |(Q i).real A - ∫ ω in A, Real.exp (Λ i ω) ∂(P i)| ≤ b i) :
    IsMutuallyContiguous l P Q := by
  have hexp_dist : TendstoInDistribution (fun i ω ↦ Real.exp (Λ i ω)) l
      (fun ω' ↦ Real.exp (Z ω')) P P' := hΛ_dist.continuous_comp (g := Real.exp) Real.continuous_exp
  obtain ⟨hexpZ_int, hexpZ_eq1⟩ := integrable_and_integral_exp_of_hasLaw_gaussianReal hZ_law
  have hb_abs : Tendsto (fun i ↦ |b i|) l (𝓝 0) := by simpa using hb.abs
  refine ⟨isContiguous_of_approx_density_integral_eq_one hexp_dist (fun _ _ ↦ Real.exp_nonneg _)
      hexp_int (ae_of_all _ fun _ ↦ Real.exp_nonneg _) hexpZ_int hexpZ_eq1 hb_abs ?_,
    isContiguous_reverse_of_approx_density_pos hexp_dist (fun _ _ ↦ Real.exp_nonneg _)
      hexp_int (ae_of_all _ fun _ ↦ Real.exp_pos _) hb_abs ?_⟩
  · filter_upwards [happrox] with i hi A hA
    have habs := (hi A hA).trans (le_abs_self _)
    exact ⟨by linarith [le_abs_self ((Q i).real A - ∫ ω in A, Real.exp (Λ i ω) ∂(P i))],
      by linarith [neg_le_abs ((Q i).real A - ∫ ω in A, Real.exp (Λ i ω) ∂(P i))]⟩
  · filter_upwards [happrox] with i hi A hA
    linarith [neg_le_abs ((Q i).real A - ∫ ω in A, Real.exp (Λ i ω) ∂(P i)),
      (hi A hA).trans (le_abs_self _)]

/-- Eventual absolute-continuity corollary of Le Cam's first lemma (Part 4). -/
theorem isMutuallyContiguous_of_eventually_ac_tendstoInDistribution_gaussianReal
    {Λ : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {v : ℝ≥0}
    (hΛ_dist : TendstoInDistribution Λ l Z P P')
    (hZ_law : HasLaw Z (gaussianReal (-(v : ℝ) / 2) v) P') (hac : ∀ᶠ i in l, Q i ≪ P i)
    (hrn : ∀ᶠ i in l,
      (fun ω ↦ ((Q i).rnDeriv (P i) ω).toReal) =ᵐ[P i] fun ω ↦ Real.exp (Λ i ω)) :
    IsMutuallyContiguous l P Q := by
  classical
  let Λ' : (i : ι) → Ω i → ℝ := fun i ↦
    if (Q i ≪ P i) ∧ ((fun ω ↦ ((Q i).rnDeriv (P i) ω).toReal) =ᵐ[P i] fun ω ↦ Real.exp (Λ i ω))
    then Λ i else fun _ ↦ 0
  have hΛ'_meas (i : ι) : AEMeasurable (Λ' i) (P i) := by
    dsimp only [Λ']; split_ifs <;> [exact hΛ_dist.forall_aemeasurable i; exact aemeasurable_const]
  refine isMutuallyContiguous_of_tendstoInDistribution_gaussianReal
    { forall_aemeasurable := hΛ'_meas
      aemeasurable_limit := hΛ_dist.aemeasurable_limit
      tendsto := hΛ_dist.tendsto.congr' (by
        filter_upwards [hac, hrn] with i h1 h2
        exact Subtype.ext (congrArg (Measure.map · (P i)) (by simp [Λ', h1, h2] : Λ i = Λ' i))) }
    hZ_law (fun i ↦ by
      dsimp only [Λ']; split_ifs with h
      · exact Measure.integrable_toReal_rnDeriv.congr h.2
      · simp only [Real.exp_zero]; exact integrable_const 1)
    (b := fun _ ↦ 0) tendsto_const_nhds ?_
  filter_upwards [hac, hrn] with i h1 h2 A hA
  have hΛ' : Λ' i = Λ i := by simp [Λ', h1, h2]
  have hint : ∫ ω in A, Real.exp (Λ i ω) ∂(P i) = (Q i).real A := by
    rw [← Measure.setIntegral_toReal_rnDeriv h1 A]
    exact setIntegral_congr_ae hA (by filter_upwards [h2] with ω hω _ using hω.symm)
  simp [hΛ', hint]
end ProbFamilies
end LeCamFirstLemma
end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory

section Witnesses

private lemma gaussianReal_eq_withDensity_gaussianReal_zero_one (c : ℝ) :
    gaussianReal c 1 =
      (gaussianReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (c * x - c ^ 2 / 2))) := by
  have h1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [gaussianReal_of_var_ne_zero c h1, gaussianReal_of_var_ne_zero 0 h1,
    ← withDensity_mul volume (measurable_gaussianPDF 0 1) (by fun_prop)]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
  congr 1; simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma rnDeriv_gaussianReal_unit (c : ℝ) :
    (fun x ↦ ((gaussianReal c 1).rnDeriv (gaussianReal 0 1) x).toReal) =ᵐ[gaussianReal 0 1]
      fun x ↦ Real.exp (c * x - c ^ 2 / 2) := by
  conv_lhs => simp only [gaussianReal_eq_withDensity_gaussianReal_zero_one c]
  filter_upwards [Measure.rnDeriv_withDensity (gaussianReal 0 1)
    (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (c * x - c ^ 2 / 2)))] with x hx
  rw [hx, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

private lemma gaussianReal_Ici_self_ge_half (μ : ℝ) :
    (1 / 2 : ℝ) ≤ (gaussianReal μ 1).real (Set.Ici μ) := by
  have hneg : MeasurePreserving (fun x : ℝ ↦ 2 * μ - x) (gaussianReal μ 1) (gaussianReal μ 1) :=
    ⟨by fun_prop, by simpa [two_mul] using gaussianReal_map_const_sub (μ := μ) (v := 1) (2 * μ)⟩
  have hle : 1 ≤ (gaussianReal μ 1).real (Set.Ici μ) + (gaussianReal μ 1).real (Set.Iic μ) :=
    (probReal_univ.symm.trans_le (measureReal_mono fun x _ ↦ (le_total μ x).imp id id)).trans
      (measureReal_union_le _ _)
  have heq : (gaussianReal μ 1).real (Set.Iic μ) = (gaussianReal μ 1).real (Set.Ici μ) := by
    conv_lhs => rw [← hneg.map_eq]
    rw [map_measureReal_apply (by fun_prop) measurableSet_Iic,
      show (fun x : ℝ ↦ 2 * μ - x) ⁻¹' Set.Iic μ = Set.Ici μ by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]; constructor <;> intro <;>
          linarith]
  linarith

/-- Positive witness on `ℝ`: `gaussianReal ((n + 1 : ℝ)⁻¹) 1` and `gaussianReal 0 1` are mutually
contiguous along `atTop`. -/
theorem isMutuallyContiguous_gaussianReal_inv_nat_add_one :
    IsMutuallyContiguous atTop
      (fun _ : ℕ ↦ gaussianReal 0 1) (fun n : ℕ ↦ gaussianReal ((n : ℝ) + 1)⁻¹ 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine isMutuallyContiguous_of_eventually_ac_tendstoInDistribution_gaussianReal (v := 0)
    (tendstoInDistribution_of_ae_tendsto (fun _ ↦ by fun_prop) aemeasurable_const
      (ae_of_all _ fun x ↦ by simpa using (hinv.mul_const x).sub ((hinv.pow 2).div_const 2)))
    (by simpa [gaussianReal_zero_var] using
      hasLaw_dirac_of_ae_eq (P := gaussianReal 0 1) (x := (0 : ℝ)) Filter.EventuallyEq.rfl)
    (Eventually.of_forall fun _ ↦ by
      rw [gaussianReal_eq_withDensity_gaussianReal_zero_one]
      exact withDensity_absolutelyContinuous _ _)
    (Eventually.of_forall fun n ↦ rnDeriv_gaussianReal_unit ((n : ℝ) + 1)⁻¹)

/-- Negative witness on `ℝ`: `gaussianReal (n : ℝ) 1` fails to be contiguous with respect to
`gaussianReal 0 1` along `atTop`. -/
theorem not_isContiguous_gaussianReal_nat :
    ¬ IsContiguous atTop
      (fun n : ℕ ↦ gaussianReal (n : ℝ) 1) (fun _ : ℕ ↦ gaussianReal 0 1) := by
  intro hcont
  let A : ℕ → Set ℝ := fun n ↦ Set.Ici ((n : ℝ) / 2)
  have hPA : Tendsto (fun n : ℕ ↦ (gaussianReal 0 1) (A n)) atTop (𝓝 0) := by
    have hinter : (⋂ n : ℕ, A n) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      obtain ⟨n, hn⟩ := exists_nat_gt (2 * x)
      linarith [show (n : ℝ) / 2 ≤ x from Set.mem_iInter.mp hx n]
    have h0 := tendsto_measure_iInter_atTop (μ := gaussianReal 0 1) (s := A)
      (fun _ ↦ measurableSet_Ici.nullMeasurableSet) (fun m n hmn ↦
        Set.Ici_subset_Ici.mpr (by linarith [show (m : ℝ) ≤ n from Nat.cast_le.mpr hmn]))
      ⟨0, measure_ne_top _ _⟩
    rwa [hinter, measure_empty] at h0
  have hQA_real : Tendsto (fun n : ℕ ↦ (gaussianReal (n : ℝ) 1).real (A n)) atTop (𝓝 0) := by
    simpa [Function.comp_def, measureReal_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hcont A (fun _ ↦ measurableSet_Ici) hPA)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hQA_real (1 / 4 : ℝ) (by norm_num)
  have hlt := hN N le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hlt
  have hsub : Set.Ici (N : ℝ) ⊆ A N :=
    Set.Ici_subset_Ici.mpr (by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N])
  linarith [(gaussianReal_Ici_self_ge_half (N : ℝ)).trans (measureReal_mono hsub)]

/-- Negative witness on `ℝ`: `gaussianReal 0 1` and `gaussianReal (n : ℝ) 1` fail to be mutually
contiguous along `atTop`. -/
theorem not_isMutuallyContiguous_gaussianReal_nat :
    ¬ IsMutuallyContiguous atTop
      (fun _ : ℕ ↦ gaussianReal 0 1) (fun n : ℕ ↦ gaussianReal (n : ℝ) 1) :=
  fun h ↦ not_isContiguous_gaussianReal_nat h.1

end Witnesses
end ProbabilityTheory

end
