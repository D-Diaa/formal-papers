module

public import PaperLib.Probability.EmpiricalProcess.RelativeVC
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.MeasureTheory.PiSystem
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# Conditional Product Factorization and Self-Normalized Sub-Gaussian VC Bounds

Reusable conditional independence and self-normalized empirical process deviation bounds for
independent covariate-noise pairs $(X_i, \varepsilon_i)_{i=1}^n$ under conditional sub-Gaussian
moment-generating assumptions:

- `ProbabilityTheory.condExp_prod_ae_eq_prod_condExp_of_iIndepFun_pair`,
  `ProbabilityTheory.condExp_prod_comp_ae_eq_prod_condExp_of_iIndepFun_pair`,
  `ProbabilityTheory.condExp_single_ae_eq_condExp_of_iIndepFun_pair`, and
  `ProbabilityTheory.iCondIndepFun_of_iIndepFun_pair`: conditional product factorization given
  the full covariate $\sigma$-algebra $\sigma(X_1, \dots, X_n)$ when $(X_i, Y_i)$ are independent
  across $i$, together with `iCondIndepFun` specialization.
- `ProbabilityTheory.exists_condSubgaussian_selfNormalized_le_of_growth_of_approx`,
  `ProbabilityTheory.exists_condSubgaussian_abs_selfNormalized_le_of_growth_of_approx`,
  `ProbabilityTheory.HasVCDimLe.exists_condSubgaussian_selfNormalized_le_of_approx`,
  `ProbabilityTheory.HasVCDimLe.exists_condSubgaussian_abs_selfNormalized_le_of_approx`,
  `ProbabilityTheory.HasVCDimLe`
  `.exists_condSubgaussian_abs_selfNormalized_le_of_hasCondSubgaussianMGF`,
  and `ProbabilityTheory.HasVCDimLe.exists_localMap_condSubgaussian_abs_le_of_approx`: uniform
  self-normalized conditional sub-Gaussian variance tail bounds over growth-bounded or VC classes
  (supporting uncountable measurable classes via `HasCountableSetApprox` and arbitrary
  data-dependent local maps).

## Main declarations

- `ProbabilityTheory.condExp_prod_ae_eq_prod_condExp_of_iIndepFun_pair`,
  `ProbabilityTheory.condExp_prod_comp_ae_eq_prod_condExp_of_iIndepFun_pair`,
  `ProbabilityTheory.condExp_single_ae_eq_condExp_of_iIndepFun_pair`,
  `ProbabilityTheory.iCondIndepFun_of_iIndepFun_pair`.
- `ProbabilityTheory.exists_condSubgaussian_selfNormalized_le_of_growth_of_approx`,
  `ProbabilityTheory.exists_condSubgaussian_abs_selfNormalized_le_of_growth_of_approx`,
  `ProbabilityTheory.HasVCDimLe.exists_condSubgaussian_selfNormalized_le_of_approx`,
  `ProbabilityTheory.HasVCDimLe.exists_condSubgaussian_abs_selfNormalized_le_of_approx`,
  `ProbabilityTheory.HasVCDimLe`
  `.exists_condSubgaussian_abs_selfNormalized_le_of_hasCondSubgaussianMGF`,
  `ProbabilityTheory.HasVCDimLe.exists_localMap_condSubgaussian_abs_le_of_approx`.
- `ProbabilityTheory.exists_nontrivial_condSubgaussianVC_witness`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Conditional Product Factorization for Independent Pairs -/

section CondProduct

@[instance_reducible]
private def covSigma {ι α Ω : Type*} [mα : MeasurableSpace α] (X : ι → Ω → α) :
    MeasurableSpace Ω :=
  ⨆ i : ι, mα.comap (X i)

private lemma covSigma_le {ι α Ω : Type*} [mΩ : MeasurableSpace Ω]
    [mα : MeasurableSpace α] {X : ι → Ω → α} (hX : ∀ i, Measurable (X i)) :
    covSigma X ≤ mΩ :=
  iSup_le fun i ↦ (hX i).comap_le

private lemma iIndep_pair_sup {ι α β Ω : Type*} [mΩ : MeasurableSpace Ω]
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β] {μ : Measure Ω}
    {X : ι → Ω → α} {Y : ι → Ω → β}
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ) :
    iIndep (fun i ↦ mα.comap (X i) ⊔ mβ.comap (Y i)) μ := by
  have hi : iIndep (fun i ↦ (mα.prod mβ).comap (fun ω ↦ (X i ω, Y i ω))) μ := hindep
  refine iIndep_of_iIndep_of_le hi fun i ↦ ?_
  rw [← MeasurableSpace.comap_prodMk (X i) (Y i)]

private lemma iIndepFun_of_iIndep_pair {ι α β Ω : Type*} [mΩ : MeasurableSpace Ω]
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β] {μ : Measure Ω}
    {X : ι → Ω → α} {Y : ι → Ω → β}
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    {h : ι → Ω → ℝ}
    (hh : ∀ i, Measurable[mα.comap (X i) ⊔ mβ.comap (Y i)] (h i)) :
    iIndepFun h μ := by
  rw [iIndepFun_iff_iIndep]
  exact iIndep_of_iIndep_of_le (iIndep_pair_sup hindep) fun i ↦ (hh i).comap_le

private lemma enorm_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ‖∏ i ∈ s, f i‖ₑ = ∏ i ∈ s, ‖f i‖ₑ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, eNorm_mul, ih]

private lemma integrable_finset_prod_of_iIndepFun {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} {h : ι → Ω → ℝ}
    (hindep : iIndepFun h μ) (hm : ∀ i, Measurable (h i))
    (hint : ∀ i, Integrable (h i) μ) :
    Integrable (fun ω ↦ ∏ i : ι, h i ω) μ := by
  refine ⟨(Finset.measurable_fun_prod Finset.univ fun i _ ↦ hm i).aestronglyMeasurable, ?_⟩
  have hnorm_ind : iIndepFun (fun i ω ↦ ‖h i ω‖ₑ) μ :=
    hindep.comp (fun _ r ↦ ‖r‖ₑ) fun _ ↦ measurable_eNorm
  have hlint : ∫⁻ ω, ‖∏ i : ι, h i ω‖ₑ ∂μ = ∏ i : ι, ∫⁻ ω, ‖h i ω‖ₑ ∂μ := by
    simp_rw [enorm_finset_prod]
    exact lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hnorm_ind
      fun i ↦ (hm i).eNorm
  rw [hasFiniteIntegral_def, hlint]
  exact ENNReal.prod_lt_top fun i _ ↦ (hint i).2

/-- **Conditional product factorization** for independent pairs $(X_i, Y_i)_{i \in \iota}$:
any family $(f_i)_{i \in \iota}$ of integrable observables where each $f_i$ is measurable with
respect to $\sigma(X_i, Y_i)$ satisfies
`μ[∏ i, f i | ⨆ i, σ(X i)] =ᵐ[μ] ∏ i, μ[f i | σ(X i)]`. -/
theorem condExp_prod_ae_eq_prod_condExp_of_iIndepFun_pair
    {ι α β Ω : Type*} [Fintype ι] [mΩ : MeasurableSpace Ω]
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → α} {Y : ι → Ω → β}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    {f : ι → Ω → ℝ}
    (hf_meas : ∀ i, StronglyMeasurable[mα.comap (X i) ⊔ mβ.comap (Y i)] (f i))
    (hf_int : ∀ i, Integrable (f i) μ) :
    μ[fun ω ↦ ∏ i : ι, f i ω | ⨆ i : ι, mα.comap (X i)] =ᵐ[μ]
      fun ω ↦ ∏ i : ι, μ[f i | mα.comap (X i)] ω := by
  classical
  have hmX : covSigma X ≤ mΩ := covSigma_le hX
  let g : ι → Ω → ℝ := fun i ↦ μ[f i | mα.comap (X i)]
  change μ[fun ω ↦ ∏ i : ι, f i ω | covSigma X] =ᵐ[μ] fun ω ↦ ∏ i : ι, g i ω
  rcases isEmpty_or_nonempty ι with h_empty | h_ne
  · simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact EventuallyEq.of_eq (condExp_const hmX (1 : ℝ))
  · have hm_pair_le : ∀ i, mα.comap (X i) ⊔ mβ.comap (Y i) ≤ mΩ := fun i ↦
      sup_le (hX i).comap_le (hY i).comap_le
    have hf_measΩ : ∀ i, Measurable (f i) := fun i ↦
      (hf_meas i).measurable.mono (hm_pair_le i) le_rfl
    have hg_measX : ∀ i, StronglyMeasurable[mα.comap (X i)] (g i) := fun _ ↦
      stronglyMeasurable_condExp
    have hg_meas_pair : ∀ i, Measurable[mα.comap (X i) ⊔ mβ.comap (Y i)] (g i) := fun i ↦
      (hg_measX i).measurable.mono le_sup_left le_rfl
    have hg_measΩ : ∀ i, Measurable (g i) := fun i ↦
      (hg_meas_pair i).mono (hm_pair_le i) le_rfl
    have hf_ind : iIndepFun f μ :=
      iIndepFun_of_iIndep_pair hindep fun i ↦ (hf_meas i).measurable
    have hg_ind : iIndepFun g μ := iIndepFun_of_iIndep_pair hindep hg_meas_pair
    have hf_prod_int : Integrable (fun ω ↦ ∏ i : ι, f i ω) μ :=
      integrable_finset_prod_of_iIndepFun hf_ind hf_measΩ hf_int
    have hg_prod_int : Integrable (fun ω ↦ ∏ i : ι, g i ω) μ :=
      integrable_finset_prod_of_iIndepFun hg_ind hg_measΩ fun _ ↦ integrable_condExp
    have hg_smX : StronglyMeasurable[covSigma X] (fun ω ↦ ∏ i : ι, g i ω) :=
      Finset.stronglyMeasurable_fun_prod Finset.univ fun i _ ↦
        (hg_measX i).mono (le_iSup (fun j ↦ mα.comap (X j)) i)
    refine (ae_eq_condExp_of_forall_setIntegral_eq hmX hf_prod_int
      (fun _ _ _ ↦ hg_prod_int.integrableOn) ?_ hg_smX.aestronglyMeasurable).symm
    let 𝒞 : Set (Set Ω) :=
      { S | ∃ A : ι → Set α, (∀ i, MeasurableSet (A i)) ∧ S = ⋂ i : ι, X i ⁻¹' A i }
    have h_inter : IsPiSystem 𝒞 := by
      rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ _
      refine ⟨fun i ↦ A i ∩ B i, fun i ↦ (hA i).inter (hB i), ?_⟩
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
      exact forall_and.symm
    have h_eq : covSigma X = MeasurableSpace.generateFrom 𝒞 := by
      refine le_antisymm ?_ ?_
      · refine iSup_le fun i S hS ↦ ?_
        obtain ⟨A, hA, rfl⟩ := hS
        have h_mem : (fun j ↦ if j = i then A else Set.univ) ∈
            { B : ι → Set α | ∀ j, MeasurableSet (B j) } := fun j ↦ by
          by_cases hj : j = i <;> simp [hj, hA]
        refine MeasurableSpace.measurableSet_generateFrom
          ⟨fun j ↦ if j = i then A else Set.univ, h_mem, ?_⟩
        ext ω
        simp only [Set.mem_iInter, Set.mem_preimage]
        exact ⟨fun h j ↦ by split_ifs with hj <;> [exact hj ▸ h; trivial],
          fun h ↦ by simpa using h i⟩
      · refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨A, hA, rfl⟩
        exact MeasurableSet.iInter fun i ↦
          le_iSup (fun j ↦ mα.comap (X j)) i _ ⟨A i, hA i, rfl⟩
    intro s hs _
    refine MeasurableSpace.induction_on_inter h_eq h_inter
      (C := fun t _ ↦ ∫ ω in t, ∏ i : ι, g i ω ∂μ = ∫ ω in t, ∏ i : ι, f i ω ∂μ)
      (by simp) ?_ ?_ ?_ s hs
    · rintro _ ⟨A, hA, rfl⟩
      have hS_meas : MeasurableSet (⋂ i : ι, X i ⁻¹' A i) :=
        MeasurableSet.iInter fun i ↦ hX i (hA i)
      let φ : ι → Ω → ℝ := fun i ω ↦ (A i).indicator (1 : α → ℝ) (X i ω)
      have hφ_meas_pair : ∀ i, Measurable[mα.comap (X i) ⊔ mβ.comap (Y i)] (φ i) := fun i ↦
        ((measurable_const.indicator (hA i)).comp (comap_measurable (X i))).mono le_sup_left le_rfl
      have hφ_ind : (⋂ j : ι, X j ⁻¹' A j).indicator (1 : Ω → ℝ) =
          fun ω ↦ ∏ j : ι, φ j ω := by
        ext ω
        by_cases hω : ω ∈ ⋂ j : ι, X j ⁻¹' A j
        · rw [Set.indicator_of_mem hω, Pi.one_apply]
          refine (Finset.prod_eq_one fun j _ ↦ ?_).symm
          dsimp [φ]
          rw [Set.indicator_of_mem (Set.mem_preimage.mp (Set.mem_iInter.mp hω j)), Pi.one_apply]
        · rw [Set.indicator_of_notMem hω]
          obtain ⟨j₀, hj₀⟩ := by simpa [Set.mem_iInter] using hω
          exact (Finset.prod_eq_zero (Finset.mem_univ j₀)
            (Set.indicator_of_notMem hj₀ _)).symm
      have hgφ_ind : iIndepFun (fun i ω ↦ g i ω * φ i ω) μ :=
        iIndepFun_of_iIndep_pair hindep fun i ↦ (hg_meas_pair i).mul (hφ_meas_pair i)
      have hfφ_ind : iIndepFun (fun i ω ↦ f i ω * φ i ω) μ :=
        iIndepFun_of_iIndep_pair hindep fun i ↦ (hf_meas i).measurable.mul (hφ_meas_pair i)
      have hgφ_measΩ : ∀ i, AEStronglyMeasurable (fun ω ↦ g i ω * φ i ω) μ := fun i ↦
        ((hg_measΩ i).mul ((hφ_meas_pair i).mono (hm_pair_le i) le_rfl)).aestronglyMeasurable
      have hfφ_measΩ : ∀ i, AEStronglyMeasurable (fun ω ↦ f i ω * φ i ω) μ := fun i ↦
        ((hf_measΩ i).mul ((hφ_meas_pair i).mono (hm_pair_le i) le_rfl)).aestronglyMeasurable
      have h_mul_ind : ∀ (u : ι → Ω → ℝ), (⋂ j : ι, X j ⁻¹' A j).indicator
          (fun ω ↦ ∏ j : ι, u j ω) = fun ω ↦ ∏ j : ι, u j ω * φ j ω := fun u ↦ by
        ext ω
        have h1 : (⋂ j : ι, X j ⁻¹' A j).indicator (fun ω ↦ ∏ j : ι, u j ω) ω =
            (∏ j : ι, u j ω) * (⋂ j : ι, X j ⁻¹' A j).indicator (1 : Ω → ℝ) ω := by
          by_cases hmem : ω ∈ ⋂ j : ι, X j ⁻¹' A j <;> simp [hmem]
        rw [h1, hφ_ind, Finset.prod_mul_distrib]
      rw [← integral_indicator hS_meas, h_mul_ind g,
        hgφ_ind.integral_fun_prod_eq_prod_integral hgφ_measΩ,
        ← integral_indicator hS_meas, h_mul_ind f,
        hfφ_ind.integral_fun_prod_eq_prod_integral hfφ_measΩ]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi_ind : ∀ (u : Ω → ℝ) ω, u ω * φ i ω = (X i ⁻¹' A i).indicator u ω := fun u ω ↦ by
        by_cases hmem : X i ω ∈ A i <;> simp [φ, hmem]
      simp_rw [hi_ind]
      rw [integral_indicator (hX i (hA i)), integral_indicator (hX i (hA i))]
      exact setIntegral_condExp (hX i).comap_le (hf_int i) ⟨A i, hA i, rfl⟩
    · intro t htm ht_eq
      have huniv : ∫ ω, ∏ i : ι, g i ω ∂μ = ∫ ω, ∏ i : ι, f i ω ∂μ := by
        rw [hg_ind.integral_fun_prod_eq_prod_integral fun i ↦ (hg_measΩ i).aestronglyMeasurable,
          hf_ind.integral_fun_prod_eq_prod_integral fun i ↦ (hf_measΩ i).aestronglyMeasurable]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        exact integral_condExp (hX i).comap_le
      have h1 := integral_add_compl (hmX _ htm) hg_prod_int
      have h2 := integral_add_compl (hmX _ htm) hf_prod_int
      linarith
    · intro u hdisj hum hu_eq
      rw [integral_iUnion (fun i ↦ hmX _ (hum i)) hdisj hg_prod_int.integrableOn,
        integral_iUnion (fun i ↦ hmX _ (hum i)) hdisj hf_prod_int.integrableOn]
      exact tsum_congr fun i ↦ hu_eq i

/-- **Conditional product factorization on composed response observables**: under independent pairs
$(X_i, Y_i)_{i \in \iota}$ and measurable integrable compositions $\psi_i \circ Y_i$,
`μ[∏ i, ψ i (Y i ·) | ⨆ i, σ(X i)] =ᵐ[μ] ∏ i, μ[ψ i (Y i ·) | σ(X i)]`. -/
theorem condExp_prod_comp_ae_eq_prod_condExp_of_iIndepFun_pair
    {ι α β Ω : Type*} [Fintype ι] [mΩ : MeasurableSpace Ω]
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → α} {Y : ι → Ω → β}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    {ψ : ι → β → ℝ} (hψ : ∀ i, Measurable (ψ i))
    (hψ_int : ∀ i, Integrable (fun ω ↦ ψ i (Y i ω)) μ) :
    μ[fun ω ↦ ∏ i : ι, ψ i (Y i ω) | ⨆ i : ι, mα.comap (X i)] =ᵐ[μ]
      fun ω ↦ ∏ i : ι, μ[fun ω' ↦ ψ i (Y i ω') | mα.comap (X i)] ω :=
  condExp_prod_ae_eq_prod_condExp_of_iIndepFun_pair hX hY hindep
    (fun i ↦ (((hψ i).comp (comap_measurable (Y i))).stronglyMeasurable).mono le_sup_right)
    hψ_int

/-- **Coordinate conditional expectation reduction**: for independent pairs $(X_i, Y_i)$ and a
single $\sigma(X_{i_0}, Y_{i_0})$-measurable integrable observable $f$, conditioning on all
covariates $\bigsqcup_i \sigma(X_i)$ reduces almost surely to conditioning on $\sigma(X_{i_0})$. -/
theorem condExp_single_ae_eq_condExp_of_iIndepFun_pair
    {ι α β Ω : Type*} [Finite ι] [mΩ : MeasurableSpace Ω]
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → α} {Y : ι → Ω → β}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ) (i₀ : ι)
    {f : Ω → ℝ} (hf_meas : StronglyMeasurable[mα.comap (X i₀) ⊔ mβ.comap (Y i₀)] f)
    (hf_int : Integrable f μ) :
    μ[f | ⨆ i : ι, mα.comap (X i)] =ᵐ[μ] μ[f | mα.comap (X i₀)] := by
  classical
  let _ := Fintype.ofFinite ι
  let g : ι → Ω → ℝ := fun i ω ↦ if i = i₀ then f ω else 1
  have hg_meas : ∀ i, StronglyMeasurable[mα.comap (X i) ⊔ mβ.comap (Y i)] (g i) := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simpa [g] using hf_meas
    · simp only [g, hi, ↓reduceIte]; exact stronglyMeasurable_const
  have hg_int : ∀ i, Integrable (g i) μ := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simpa [g] using hf_int
    · simp only [g, hi, ↓reduceIte]; exact integrable_const 1
  have hprod := condExp_prod_ae_eq_prod_condExp_of_iIndepFun_pair hX hY hindep hg_meas hg_int
  have h_lhs : (fun ω ↦ ∏ i : ι, g i ω) = f := by
    ext ω
    simp [g]
  have h_one : ∀ i : ι, i ≠ i₀ → μ[g i | mα.comap (X i)] =ᵐ[μ] fun _ ↦ (1 : ℝ) := fun i hi ↦ by
    have hgi : g i = fun _ ↦ (1 : ℝ) := by ext ω; simp [g, hi]
    rw [hgi]
    exact EventuallyEq.of_eq (condExp_const (hX i).comap_le (1 : ℝ))
  have h_all : ∀ᵐ ω ∂μ, ∀ i : ι, i ≠ i₀ → μ[g i | mα.comap (X i)] ω = 1 :=
    ae_all_iff.mpr fun i ↦ by
      by_cases hi : i = i₀
      · exact Eventually.of_forall fun _ hne ↦ absurd hi hne
      · exact (h_one i hi).mono fun ω hω _ ↦ hω
  rw [h_lhs] at hprod
  filter_upwards [hprod, h_all] with ω hω hall
  rw [hω, Finset.prod_eq_single i₀ (fun i _ hi ↦ hall i hi)
    (fun hmem ↦ absurd (Finset.mem_univ i₀) hmem)]
  have hgi₀ : g i₀ = f := by ext ω'; simp [g]
  rw [hgi₀]

/-- **Conditional independence of responses given covariates** (Mathlib `iCondIndepFun` bridge):
under independent pairs $(X_i, Y_i)_{i \in \iota}$ into standard Borel sample spaces, the
variables $(Y_i)_{i \in \iota}$ are conditionally independent given $\bigsqcup_i \sigma(X_i)$. -/
theorem iCondIndepFun_of_iIndepFun_pair
    {ι α β Ω : Type*} [Finite ι] [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → α} {Y : ι → Ω → β}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ) :
    iCondIndepFun (⨆ i : ι, mα.comap (X i)) (iSup_le fun i ↦ (hX i).comap_le) Y μ := by
  classical
  let _ := Fintype.ofFinite ι
  have hmX : covSigma X ≤ mΩ := covSigma_le hX
  change iCondIndepFun (covSigma X) hmX Y μ
  rw [iCondIndepFun_iff (covSigma X) hmX (fun _ ↦ mβ) Y hY μ]
  intro s g hg
  let f : ι → Ω → ℝ := fun i ↦ if i ∈ s then (g i).indicator (fun _ ↦ 1) else 1
  have hf_meas : ∀ i, StronglyMeasurable[mα.comap (X i) ⊔ mβ.comap (Y i)] (f i) := fun i ↦ by
    by_cases hi : i ∈ s
    · simp only [f, hi, ↓reduceIte]
      exact (stronglyMeasurable_const.indicator (hg i hi)).mono le_sup_right
    · simp only [f, hi, ↓reduceIte]
      exact stronglyMeasurable_const
  have hf_int : ∀ i, Integrable (f i) μ := fun i ↦ by
    by_cases hi : i ∈ s
    · simp only [f, hi, ↓reduceIte]
      exact (integrable_const 1).indicator ((hY i).comap_le _ (hg i hi))
    · simp only [f, hi, ↓reduceIte]
      exact integrable_const 1
  have hprod := condExp_prod_ae_eq_prod_condExp_of_iIndepFun_pair hX hY hindep hf_meas hf_int
  have h_lhs : (fun ω ↦ ∏ i : ι, f i ω) = (⋂ i ∈ s, g i).indicator (fun _ ↦ 1) := by
    ext ω
    by_cases hω : ω ∈ ⋂ i ∈ s, g i
    · rw [Set.indicator_of_mem hω]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      by_cases hi : i ∈ s
      · simp [f, hi, Set.mem_iInter.mp (Set.mem_iInter.mp hω i) hi]
      · simp [f, hi]
    · rw [Set.indicator_of_notMem hω]
      obtain ⟨i₀, hi₀, hnot⟩ := by simpa [Set.mem_iInter] using hω
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [f, hi₀, hnot]
  have h_single : ∀ i ∈ s, μ[f i | mα.comap (X i)] =ᵐ[μ] μ⟦g i | covSigma X⟧ := fun i hi ↦ by
    have hfi : f i = (g i).indicator (fun _ ↦ 1) := by ext ω; simp [f, hi]
    rw [hfi]
    exact (condExp_single_ae_eq_condExp_of_iIndepFun_pair hX hY hindep i
      ((stronglyMeasurable_const.indicator (hg i hi)).mono le_sup_right)
      ((integrable_const 1).indicator ((hY i).comap_le _ (hg i hi)))).symm
  have h_one : ∀ i : ι, i ∉ s → μ[f i | mα.comap (X i)] =ᵐ[μ] fun _ ↦ (1 : ℝ) := fun i hi ↦ by
    have hfi : f i = fun _ ↦ (1 : ℝ) := by ext ω; simp [f, hi]
    rw [hfi]
    exact EventuallyEq.of_eq (condExp_const (hX i).comap_le (1 : ℝ))
  have h_all : ∀ᵐ ω ∂μ, ∀ i : ι,
      μ[f i | mα.comap (X i)] ω = if i ∈ s then (μ⟦g i | covSigma X⟧) ω else 1 :=
    ae_all_iff.mpr fun i ↦ by
      by_cases hi : i ∈ s
      · exact (h_single i hi).mono fun ω hω ↦ by simp [hi, hω]
      · exact (h_one i hi).mono fun ω hω ↦ by simp [hi, hω]
  rw [h_lhs] at hprod
  filter_upwards [hprod, h_all] with ω hω hall
  dsimp [covSigma] at hω ⊢
  rw [hω]
  simp_rw [hall, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_apply]
  rfl

end CondProduct

/-! ### 2. Self-Normalized Conditional Sub-Gaussian VC Variance Bounds -/

section SelfNormalizedVC

private lemma cond_chernoff_trace_set {α Ω : Type*} [mΩ : MeasurableSpace Ω]
    [mα : MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → α} {eps : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (heps : ∀ i, Measurable (eps i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, eps i ω)) μ)
    {σ : ℝ}
    (h_int : ∀ i : Fin n, ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * eps i ω)) μ)
    (h_condmgf : ∀ i : Fin n, ∀ lam : ℝ,
      μ[fun ω ↦ Real.exp (lam * eps i ω) | mα.comap (X i)] ≤ᵐ[μ]
        fun _ ↦ Real.exp (lam ^ 2 * σ ^ 2 / 2))
    {s : Finset (Fin n)} (hs : s.Nonempty)
    {B : Set Ω} (hmB : MeasurableSet[covSigma X] B)
    {lam a : ℝ} (hlam : 0 ≤ lam) :
    μ.real (B ∩ { ω | a ≤ (∑ i ∈ s, eps i ω) / √(s.card : ℝ) }) ≤
      Real.exp (-lam * a + lam ^ 2 * σ ^ 2 / 2) * μ.real B := by
  have hmX : covSigma X ≤ mΩ := covSigma_le hX
  have hmB_Ω : MeasurableSet B := hmX _ hmB
  have hs_pos : (0 : ℝ) < √(s.card : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs.card_pos)
  let u : ℝ := lam / √(s.card : ℝ)
  have hu : 0 ≤ u := div_nonneg hlam hs_pos.le
  let f : Fin n → Ω → ℝ := fun i ω ↦ if i ∈ s then Real.exp (u * eps i ω) else 1
  have hf_meas : ∀ i,
      StronglyMeasurable[mα.comap (X i) ⊔ MeasurableSpace.comap (eps i) inferInstance] (f i) :=
    fun i ↦ by
      by_cases hi : i ∈ s
      · simp only [f, hi, ↓reduceIte]
        exact ((Real.continuous_exp.measurable.comp
          (measurable_const.mul (comap_measurable (eps i)))).stronglyMeasurable).mono
            le_sup_right
      · simp only [f, hi, ↓reduceIte]
        exact stronglyMeasurable_const
  have hf_int : ∀ i, Integrable (f i) μ := fun i ↦ by
    by_cases hi : i ∈ s
    · simp only [f, hi, ↓reduceIte]; exact h_int i u
    · simp only [f, hi, ↓reduceIte]; exact integrable_const 1
  have hf_measΩ : ∀ i, Measurable (f i) := fun i ↦ by
    by_cases hi : i ∈ s
    · simp only [f, hi, ↓reduceIte]
      exact Real.continuous_exp.measurable.comp (measurable_const.mul (heps i))
    · simp only [f, hi, ↓reduceIte]; exact measurable_const
  have hf_ind : iIndepFun f μ :=
    iIndepFun_of_iIndep_pair hindep fun i ↦ (hf_meas i).measurable
  have hf_prod_int : Integrable (fun ω ↦ ∏ i : Fin n, f i ω) μ :=
    integrable_finset_prod_of_iIndepFun hf_ind hf_measΩ hf_int
  have hprod_eq : ∀ ω, ∏ i : Fin n, f i ω = Real.exp (u * ∑ i ∈ s, eps i ω) := fun ω ↦ by
    simp only [f, Finset.prod_ite_mem, Finset.univ_inter, ← Real.exp_sum, ← Finset.mul_sum]
  let E_ev : Set Ω := { ω | a ≤ (∑ i ∈ s, eps i ω) / √(s.card : ℝ) }
  have hE_meas : MeasurableSet E_ev :=
    measurableSet_le measurable_const
      ((Finset.measurable_sum s fun i _ ↦ heps i).div_const _)
  have hpt : ∀ ω, (B ∩ E_ev).indicator (fun _ : Ω ↦ (1 : ℝ)) ω ≤
      Real.exp (-lam * a) * B.indicator (fun ω ↦ ∏ i : Fin n, f i ω) ω := fun ω ↦ by
    by_cases hBω : ω ∈ B
    · by_cases hEω : ω ∈ E_ev
      · rw [Set.indicator_of_mem (show ω ∈ B ∩ E_ev from ⟨hBω, hEω⟩),
          Set.indicator_of_mem hBω, hprod_eq]
        have hmul : a * √(s.card : ℝ) ≤ ∑ i ∈ s, eps i ω := (le_div_iff₀ hs_pos).mp hEω
        have hlam_a : lam * a ≤ u * ∑ i ∈ s, eps i ω := by
          calc lam * a = u * (a * √(s.card : ℝ)) := by
                dsimp [u]
                field_simp [hs_pos.ne']
            _ ≤ u * ∑ i ∈ s, eps i ω := mul_le_mul_of_nonneg_left hmul hu
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      · rw [Set.indicator_of_notMem (show ω ∉ B ∩ E_ev from fun h ↦ hEω h.2),
          Set.indicator_of_mem hBω, hprod_eq]
        positivity
    · rw [Set.indicator_of_notMem (show ω ∉ B ∩ E_ev from fun h ↦ hBω h.1),
        Set.indicator_of_notMem hBω, mul_zero]
  have hint_mono : μ.real (B ∩ E_ev) ≤
      Real.exp (-lam * a) * ∫ ω in B, ∏ i : Fin n, f i ω ∂μ := by
    have h1 := integral_mono ((integrable_const (1 : ℝ)).indicator (hmB_Ω.inter hE_meas))
      ((hf_prod_int.indicator hmB_Ω).const_mul (Real.exp (-lam * a))) hpt
    rwa [integral_indicator_const (1 : ℝ) (hmB_Ω.inter hE_meas), smul_eq_mul, mul_one,
      integral_const_mul, integral_indicator hmB_Ω] at h1
  have hcond_eq : ∫ ω in B, ∏ i : Fin n, f i ω ∂μ =
      ∫ ω in B, μ[fun ω ↦ ∏ i : Fin n, f i ω | covSigma X] ω ∂μ :=
    (setIntegral_condExp hmX hf_prod_int hmB).symm
  have hfact := condExp_prod_ae_eq_prod_condExp_of_iIndepFun_pair hX heps hindep hf_meas hf_int
  have h_ae_prod : ∀ᵐ ω ∂μ, μ[fun ω ↦ ∏ i : Fin n, f i ω | covSigma X] ω ≤
      Real.exp (lam ^ 2 * σ ^ 2 / 2) := by
    have h_each : ∀ i : Fin n, ∀ᵐ ω ∂μ,
        0 ≤ μ[f i | mα.comap (X i)] ω ∧
          μ[f i | mα.comap (X i)] ω ≤
            if i ∈ s then Real.exp (u ^ 2 * σ ^ 2 / 2) else 1 := fun i ↦ by
      have hnn : 0 ≤ᵐ[μ] μ[f i | mα.comap (X i)] :=
        condExp_nonneg (ae_of_all _ fun ω ↦ by dsimp [f]; split_ifs <;> positivity)
      have hub : μ[f i | mα.comap (X i)] ≤ᵐ[μ]
          fun _ ↦ if i ∈ s then Real.exp (u ^ 2 * σ ^ 2 / 2) else 1 := by
        by_cases hi : i ∈ s
        · have hfi : f i = fun ω ↦ Real.exp (u * eps i ω) := by ext ω; simp [f, hi]
          simpa [hi, hfi] using h_condmgf i u
        · have hfi : f i = fun _ ↦ (1 : ℝ) := by ext ω; simp [f, hi]
          simpa [hi, hfi] using (EventuallyEq.of_eq (condExp_const (hX i).comap_le (1 : ℝ))).le
      exact hnn.and hub
    have hall : ∀ᵐ ω ∂μ, ∀ i : Fin n,
        0 ≤ μ[f i | mα.comap (X i)] ω ∧
          μ[f i | mα.comap (X i)] ω ≤
            if i ∈ s then Real.exp (u ^ 2 * σ ^ 2 / 2) else 1 := ae_all_iff.mpr h_each
    filter_upwards [hfact, hall] with ω hω hbounds
    dsimp [covSigma]
    rw [hω]
    calc ∏ i : Fin n, μ[f i | mα.comap (X i)] ω
        ≤ ∏ i : Fin n, (if i ∈ s then Real.exp (u ^ 2 * σ ^ 2 / 2) else 1) :=
          Finset.prod_le_prod₀ (fun i _ ↦ (hbounds i).1) fun i _ ↦ (hbounds i).2
      _ = Real.exp ((s.card : ℝ) * (u ^ 2 * σ ^ 2 / 2)) := by
          rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, ← Real.exp_nat_mul]
      _ = Real.exp (lam ^ 2 * σ ^ 2 / 2) := by
          congr 1
          have hsc : (s.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs.card_pos).ne'
          dsimp [u]
          rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          field_simp [hsc]
  have h_set_le : ∫ ω in B, μ[fun ω ↦ ∏ i : Fin n, f i ω | covSigma X] ω ∂μ ≤
      Real.exp (lam ^ 2 * σ ^ 2 / 2) * μ.real B := by
    have h1 := setIntegral_mono_ae_restrict integrable_condExp.integrableOn
      (integrableOn_const (measure_ne_top μ B))
      (ae_restrict_of_ae h_ae_prod)
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h1
  calc μ.real (B ∩ E_ev)
      ≤ Real.exp (-lam * a) * ∫ ω in B, ∏ i : Fin n, f i ω ∂μ := hint_mono
    _ = Real.exp (-lam * a) * ∫ ω in B, μ[fun ω ↦ ∏ i : Fin n, f i ω | covSigma X] ω ∂μ := by
        rw [hcond_eq]
    _ ≤ Real.exp (-lam * a) * (Real.exp (lam ^ 2 * σ ^ 2 / 2) * μ.real B) :=
        mul_le_mul_of_nonneg_left h_set_le (Real.exp_pos _).le
    _ = Real.exp (-lam * a + lam ^ 2 * σ ^ 2 / 2) * μ.real B := by
        rw [← mul_assoc, ← Real.exp_add]

private lemma measureReal_trace_selfNormalized_gt_le {α Ω : Type*} [mΩ : MeasurableSpace Ω]
    [mα : MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → α} {eps : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (heps : ∀ i, Measurable (eps i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, eps i ω)) μ)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (h_int : ∀ i : Fin n, ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * eps i ω)) μ)
    (h_condmgf : ∀ i : Fin n, ∀ lam : ℝ,
      μ[fun ω ↦ Real.exp (lam * eps i ω) | mα.comap (X i)] ≤ᵐ[μ]
        fun _ ↦ Real.exp (lam ^ 2 * σ ^ 2 / 2))
    {s : Finset (Fin n)} (hs : s.Nonempty)
    {B : Set Ω} (hmB : MeasurableSet[covSigma X] B)
    {S : ℕ} (hS_pos : 1 ≤ S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let t : ℝ := √(2 * σ ^ 2 * Real.log ((S : ℝ) / δ))
    μ.real (B ∩ { ω | t < (∑ i ∈ s, eps i ω) / √(s.card : ℝ) }) ≤
      (δ / (S : ℝ)) * μ.real B := by
  intro t
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS_pos
  have h_ratio_ge : (1 : ℝ) ≤ (S : ℝ) / δ := (one_le_div hδ0).mpr (hδ1.trans hS1)
  have hlog_nn : 0 ≤ Real.log ((S : ℝ) / δ) := Real.log_nonneg h_ratio_ge
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have ht0 : t = 0 := by simp [t]
    rw [ht0]
    have h_union : B ∩ { ω | 0 < (∑ i ∈ s, eps i ω) / √(s.card : ℝ) } =
        ⋃ k : ℕ, B ∩ { ω | (1 / ((k : ℝ) + 1)) ≤ (∑ i ∈ s, eps i ω) / √(s.card : ℝ) } := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨hB, hpos⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
        exact ⟨k, hB, hk.le⟩
      · rintro ⟨k, hB, hle⟩
        exact ⟨hB, lt_of_lt_of_le (by positivity) hle⟩
    have h_null_k : ∀ k : ℕ,
        μ (B ∩ { ω | (1 / ((k : ℝ) + 1)) ≤ (∑ i ∈ s, eps i ω) / √(s.card : ℝ) }) = 0 := by
      intro k
      let a : ℝ := 1 / ((k : ℝ) + 1)
      have ha_pos : 0 < a := by positivity
      have h_le_m : ∀ m : ℕ,
          μ.real (B ∩ { ω | a ≤ (∑ i ∈ s, eps i ω) / √(s.card : ℝ) }) ≤
            Real.exp (-((m : ℝ) * a)) := fun m ↦ by
        have hch := cond_chernoff_trace_set hX heps hindep h_int h_condmgf hs hmB
          (lam := m) (a := a) (Nat.cast_nonneg m)
        simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, add_zero] at hch
        rw [neg_mul] at hch
        exact hch.trans (mul_le_of_le_one_right (Real.exp_pos _).le measureReal_le_one)
      have h_tend : Tendsto (fun m : ℕ ↦ Real.exp (-((m : ℝ) * a))) atTop (𝓝 0) :=
        tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr
          (tendsto_natCast_atTop_atTop.atTop_mul_const ha_pos))
      have h_real_le : μ.real (B ∩ { ω | a ≤ (∑ i ∈ s, eps i ω) / √(s.card : ℝ) }) ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds h_tend (Eventually.of_forall h_le_m)
      have h_real_eq : μ.real (B ∩ { ω | a ≤ (∑ i ∈ s, eps i ω) / √(s.card : ℝ) }) = 0 :=
        le_antisymm h_real_le measureReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _).mp h_real_eq |>.resolve_right (measure_ne_top _ _)
    have h_null : μ (B ∩ { ω | 0 < (∑ i ∈ s, eps i ω) / √(s.card : ℝ) }) = 0 := by
      rw [h_union]
      exact measure_iUnion_null h_null_k
    rw [measureReal_def, h_null, ENNReal.toReal_zero]
    positivity
  · have hsub : B ∩ { ω | t < (∑ i ∈ s, eps i ω) / √(s.card : ℝ) } ⊆
        B ∩ { ω | t ≤ (∑ i ∈ s, eps i ω) / √(s.card : ℝ) } :=
      fun _ ⟨h1, h2⟩ ↦ ⟨h1, le_of_lt (show t < _ from h2)⟩
    let lam : ℝ := t / σ ^ 2
    have hlam : 0 ≤ lam := div_nonneg ht_nn (sq_nonneg σ)
    have hch := cond_chernoff_trace_set hX heps hindep h_int h_condmgf hs hmB (a := t) hlam
    have hexp : -lam * t + lam ^ 2 * σ ^ 2 / 2 = -Real.log ((S : ℝ) / δ) := by
      have ht_sq : t ^ 2 = 2 * σ ^ 2 * Real.log ((S : ℝ) / δ) := Real.sq_sqrt (by positivity)
      dsimp [lam]
      field_simp [hσ_pos.ne']
      linarith [ht_sq]
    rw [hexp, Real.exp_neg, Real.exp_log (by positivity), inv_div] at hch
    exact (measureReal_mono hsub).trans hch

/-- **Self-normalized conditional sub-Gaussian VC variance inequality** (one-sided, with
growth-function bound and `HasCountableSetApprox` lift for uncountable VC classes): for
independent covariate-noise pairs $(X_i, \varepsilon_i)_{i=1}^n$ satisfying conditional
sub-Gaussian MGF bounds given $X_i$ with parameter $\sigma^2$, and any deterministic class
$\mathcal{A}$ approximated by a countable measurable family $\mathcal{A}_0 \subseteq \mathcal{D}$
with $\Pi_{\mathcal{D}}(n) \le S$, there exists a measurable event $E$ with
$\mathbb{P}(E) \ge 1 - \delta$ on which every $A \in \mathcal{A}$ satisfies
$\frac{\sum_{i=1}^n \varepsilon_i \mathbf{1}_A(X_i)}{\sqrt{\sum_{j=1}^n \mathbf{1}_A(X_j)}} \le
\sqrt{2 \sigma^2 \log(S / \delta)}$ (with $0 / 0 = 0$). -/
theorem exists_condSubgaussian_selfNormalized_le_of_growth_of_approx
    {α Ω : Type*} [mΩ : MeasurableSpace Ω] [mα : MeasurableSpace α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (_hn : 1 ≤ n)
    (X : Fin n → Ω → α) (eps : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (heps : ∀ i, Measurable (eps i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, eps i ω)) μ)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (h_int : ∀ i : Fin n, ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * eps i ω)) μ)
    (h_condmgf : ∀ i : Fin n, ∀ lam : ℝ,
      μ[fun ω ↦ Real.exp (lam * eps i ω) | mα.comap (X i)] ≤ᵐ[μ]
        fun _ ↦ Real.exp (lam ^ 2 * σ ^ 2 / 2))
    {𝒜₀ 𝒜 𝒟 : Set (Set α)} (happrox : HasCountableSetApprox 𝒜₀ 𝒜) (hsub : 𝒜₀ ⊆ 𝒟)
    {S : ℕ} (hS_pos : 1 ≤ S) (hS : growthFunction 𝒟 n ≤ S) {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ A ∈ 𝒜,
        (∑ i : Fin n, eps i ω * A.indicator (1 : α → ℝ) (X i ω)) /
          √(∑ j : Fin n, A.indicator (1 : α → ℝ) (X j ω)) ≤
          √(2 * σ ^ 2 * Real.log ((S : ℝ) / δ)) := by
  classical
  by_cases hδ1 : 1 < δ
  · refine ⟨∅, MeasurableSet.empty, ?_, fun _ hmem ↦ False.elim hmem⟩
    rw [measureReal_empty]; linarith
  · push Not at hδ1
    let t : ℝ := √(2 * σ ^ 2 * Real.log ((S : ℝ) / δ))
    have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
    rcases 𝒜₀.eq_empty_or_nonempty with h𝒜₀_empty | h𝒜₀_ne
    · refine ⟨Set.univ, MeasurableSet.univ, by rw [probReal_univ]; linarith, ?_⟩
      intro ω _ A hA
      obtain ⟨u, hu₀, _⟩ := happrox.2.2 A hA
      have hmem := hu₀ 0
      rw [h𝒜₀_empty] at hmem
      exact False.elim hmem
    · obtain ⟨g, hg⟩ := happrox.1.exists_eq_range h𝒜₀_ne
      have hmX : covSigma X ≤ mΩ := covSigma_le hX
      let B : Finset (Fin n) → Set Ω := fun s ↦
        { ω | s ∈ tupleTrace 𝒜₀ (fun i ↦ X i ω) }
      have hmB : ∀ s : Finset (Fin n), MeasurableSet[covSigma X] (B s) := fun s ↦ by
        have h_eq : B s = ⋃ m : ℕ,
            (⋂ i ∈ s, X i ⁻¹' g m) ∩ (⋂ i ∈ sᶜ, (X i ⁻¹' g m)ᶜ) := by
          ext ω
          simp only [B, Set.mem_ofPred_eq, mem_tupleTrace_iff,
            Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
            Set.mem_compl_iff, Finset.mem_compl]
          constructor
          · rintro ⟨C, hC, hEq⟩
            rw [hg] at hC
            obtain ⟨m, rfl⟩ := hC
            exact ⟨m, fun i hi ↦ (hEq i).mp hi, fun i hi hmem ↦ hi ((hEq i).mpr hmem)⟩
          · rintro ⟨m, hm1, hm2⟩
            refine ⟨g m, hg ▸ Set.mem_range_self m, fun i ↦ ⟨fun hi ↦ hm1 i hi, fun hmem ↦ ?_⟩⟩
            by_contra hnot
            exact hm2 i hnot hmem
        rw [h_eq]
        refine MeasurableSet.iUnion fun m ↦ MeasurableSet.inter ?_ ?_
        · refine MeasurableSet.biInter s.countable_toSet fun i _ ↦ ?_
          exact le_iSup (fun j ↦ mα.comap (X j)) i _
            ⟨g m, happrox.2.1 _ (hg ▸ Set.mem_range_self m), rfl⟩
        · refine MeasurableSet.biInter sᶜ.countable_toSet fun i _ ↦ ?_
          exact (le_iSup (fun j ↦ mα.comap (X j)) i _
            ⟨g m, happrox.2.1 _ (hg ▸ Set.mem_range_self m), rfl⟩).compl
      let E_bad : Set Ω :=
        ⋃ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
          (B s ∩ { ω | t < (∑ i ∈ s, eps i ω) / √(s.card : ℝ) })
      have hE_bad_meas : MeasurableSet E_bad := by
        refine Finset.measurableSet_biUnion _ fun s _ ↦ (hmX _ (hmB s)).inter ?_
        exact measurableSet_lt measurable_const
          ((Finset.measurable_sum s fun i _ ↦ heps i).div_const _)
      refine ⟨E_badᶜ, hE_bad_meas.compl, ?_, ?_⟩
      · have h_union : μ.real E_bad ≤
            ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
              μ.real (B s ∩ { ω | t < (∑ i ∈ s, eps i ω) / √(s.card : ℝ) }) :=
          measureReal_biUnion_finset_le _ _
        have h_each : ∀ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
            μ.real (B s ∩ { ω | t < (∑ i ∈ s, eps i ω) / √(s.card : ℝ) }) ≤
              (δ / (S : ℝ)) * μ.real (B s) := fun s hs ↦
          measureReal_trace_selfNormalized_gt_le hX heps hindep hσ h_int h_condmgf
            (Finset.mem_filter.mp hs).2 (hmB s) hS_pos hδ0 hδ1
        have h_sum_B : ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
            μ.real (B s) ≤ (S : ℝ) := by
          calc ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty, μ.real (B s)
              ≤ ∑ s : Finset (Fin n), μ.real (B s) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ ↦ measureReal_nonneg
            _ = ∑ s : Finset (Fin n), ∫ ω, (B s).indicator (1 : Ω → ℝ) ω ∂μ := by
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                exact (integral_indicator_one (hmX _ (hmB s))).symm
            _ = ∫ ω, (∑ s : Finset (Fin n), (B s).indicator (1 : Ω → ℝ) ω) ∂μ := by
                exact (integral_finsetSum (μ := μ) Finset.univ
                  (f := fun s ω ↦ (B s).indicator (1 : Ω → ℝ) ω) fun s _ ↦
                    (integrable_const (1 : ℝ)).indicator (hmX _ (hmB s))).symm
            _ ≤ ∫ _ : Ω, (S : ℝ) ∂μ := by
                refine integral_mono
                  (integrable_finsetSum (μ := μ) Finset.univ
                    (f := fun s ω ↦ (B s).indicator (1 : Ω → ℝ) ω) fun s _ ↦
                      (integrable_const (1 : ℝ)).indicator (hmX _ (hmB s)))
                  (integrable_const (S : ℝ)) fun ω ↦ ?_
                have h_ite : (∑ s : Finset (Fin n), (B s).indicator (1 : Ω → ℝ) ω) =
                    ∑ s : Finset (Fin n), if ω ∈ B s then (1 : ℝ) else 0 :=
                  Finset.sum_congr rfl fun s _ ↦ by by_cases hs : ω ∈ B s <;> simp [hs]
                have h_eq_f : Finset.univ.filter (fun s ↦ ω ∈ B s) =
                    tupleTrace 𝒜₀ (fun i ↦ X i ω) := by
                  ext s; simp [B]
                have h_card : (∑ s : Finset (Fin n), (B s).indicator (1 : Ω → ℝ) ω) =
                    ((tupleTrace 𝒜₀ (fun i ↦ X i ω)).card : ℝ) := by
                  rw [h_ite, ← Finset.sum_filter, h_eq_f, Finset.sum_const, nsmul_eq_mul, mul_one]
                rw [h_card]
                exact_mod_cast ((Finset.card_le_card (tupleTrace_mono hsub _)).trans
                  (card_tupleTrace_le_growthFunction 𝒟 (fun i ↦ X i ω))).trans hS
            _ = (S : ℝ) := by rw [integral_const, probReal_univ, one_smul]
        have h_bad_le : μ.real E_bad ≤ δ := by
          calc μ.real E_bad
              ≤ ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
                  (δ / (S : ℝ)) * μ.real (B s) :=
                h_union.trans (Finset.sum_le_sum h_each)
            _ = (δ / (S : ℝ)) *
                  ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
                    μ.real (B s) := by
                rw [← Finset.mul_sum]
            _ ≤ (δ / (S : ℝ)) * (S : ℝ) :=
                mul_le_mul_of_nonneg_left h_sum_B (by positivity)
            _ = δ := by
                have hSne : (S : ℝ) ≠ 0 := (Nat.cast_pos.mpr hS_pos).ne'
                field_simp [hSne]
        rw [probReal_compl_eq_one_sub hE_bad_meas]
        linarith
      · intro ω hω A hA
        let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ X i ω ∈ A
        have h_num : (∑ i : Fin n, eps i ω * A.indicator (1 : α → ℝ) (X i ω)) =
            ∑ i ∈ s, eps i ω := by
          have h_ite : ∀ i : Fin n,
              eps i ω * A.indicator (1 : α → ℝ) (X i ω) =
                if X i ω ∈ A then eps i ω else 0 := fun i ↦ by
            by_cases hi : X i ω ∈ A <;> simp [hi]
          simp_rw [h_ite]
          exact (Finset.sum_filter (fun i ↦ X i ω ∈ A) (fun i ↦ eps i ω)).symm
        have h_den : (∑ j : Fin n, A.indicator (1 : α → ℝ) (X j ω)) = (s.card : ℝ) := by
          have hs_card : (s.card : ℝ) = ∑ j : Fin n, if X j ω ∈ A then (1 : ℝ) else 0 := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj : X j ω ∈ A <;> simp [hj]
          rw [hs_card]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : X j ω ∈ A <;> simp [hj]
        rw [h_num, h_den]
        rcases s.eq_empty_or_nonempty with hs_empty | hs_ne
        · simp [hs_empty]
        · have hs_mem : s ∈ tupleTrace 𝒜₀ (fun i ↦ X i ω) :=
            happrox.subset_tupleTrace (fun i ↦ X i ω) (filter_mem_tupleTrace hA _)
          by_contra hlt
          push Not at hlt
          apply hω
          exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_ne⟩) ⟨hs_mem, hlt⟩

/-- **Two-sided self-normalized conditional sub-Gaussian VC variance inequality** (with
growth-function bound and `HasCountableSetApprox` lift): with probability at least `1 - 2 * δ`,
every `A ∈ 𝒜` satisfies
`|∑ eps_i 1_A(X_i) / √(∑ 1_A(X_j))| ≤ √(2 * σ^2 * log(S / δ))`. -/
theorem exists_condSubgaussian_abs_selfNormalized_le_of_growth_of_approx
    {α Ω : Type*} [mΩ : MeasurableSpace Ω] [mα : MeasurableSpace α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    (X : Fin n → Ω → α) (eps : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (heps : ∀ i, Measurable (eps i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, eps i ω)) μ)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (h_int : ∀ i : Fin n, ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * eps i ω)) μ)
    (h_condmgf : ∀ i : Fin n, ∀ lam : ℝ,
      μ[fun ω ↦ Real.exp (lam * eps i ω) | mα.comap (X i)] ≤ᵐ[μ]
        fun _ ↦ Real.exp (lam ^ 2 * σ ^ 2 / 2))
    {𝒜₀ 𝒜 𝒟 : Set (Set α)} (happrox : HasCountableSetApprox 𝒜₀ 𝒜) (hsub : 𝒜₀ ⊆ 𝒟)
    {S : ℕ} (hS_pos : 1 ≤ S) (hS : growthFunction 𝒟 n ≤ S) {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 2 * δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ A ∈ 𝒜,
        |(∑ i : Fin n, eps i ω * A.indicator (1 : α → ℝ) (X i ω)) /
          √(∑ j : Fin n, A.indicator (1 : α → ℝ) (X j ω))| ≤
          √(2 * σ ^ 2 * Real.log ((S : ℝ) / δ)) := by
  obtain ⟨E₁, hE₁_m, hE₁_p, hE₁_b⟩ :=
    exists_condSubgaussian_selfNormalized_le_of_growth_of_approx μ hn X eps hX heps hindep hσ
      h_int h_condmgf happrox hsub hS_pos hS hδ0
  have hindep_neg : iIndepFun (fun i ω ↦ (X i ω, -eps i ω)) μ :=
    hindep.comp (fun _ p ↦ (p.1, -p.2)) fun _ ↦ measurable_fst.prodMk measurable_snd.neg
  have h_int_neg : ∀ i : Fin n, ∀ lam : ℝ,
      Integrable (fun ω ↦ Real.exp (lam * (-eps i ω))) μ := fun i lam ↦ by
    simpa [mul_neg, neg_mul] using h_int i (-lam)
  have h_condmgf_neg : ∀ i : Fin n, ∀ lam : ℝ,
      μ[fun ω ↦ Real.exp (lam * (-eps i ω)) | mα.comap (X i)] ≤ᵐ[μ]
        fun _ ↦ Real.exp (lam ^ 2 * σ ^ 2 / 2) := fun i lam ↦ by
    simpa [mul_neg, neg_mul, neg_sq] using h_condmgf i (-lam)
  obtain ⟨E₂, hE₂_m, hE₂_p, hE₂_b⟩ :=
    exists_condSubgaussian_selfNormalized_le_of_growth_of_approx μ hn X (fun i ω ↦ -eps i ω) hX
      (fun i ↦ (heps i).neg) hindep_neg hσ h_int_neg h_condmgf_neg happrox hsub hS_pos hS hδ0
  refine ⟨E₁ ∩ E₂, hE₁_m.inter hE₂_m, ?_, fun ω ⟨h₁, h₂⟩ A hA ↦ ?_⟩
  · have h_compl : μ.real (E₁ ∩ E₂)ᶜ ≤ 2 * δ := by
      rw [Set.compl_inter]
      refine (measureReal_union_le _ _).trans ?_
      rw [probReal_compl_eq_one_sub hE₁_m, probReal_compl_eq_one_sub hE₂_m]
      linarith
    rw [probReal_compl_eq_one_sub (hE₁_m.inter hE₂_m)] at h_compl
    linarith
  · have h_pos := hE₁_b ω h₁ A hA
    have h_neg : -((∑ i : Fin n, eps i ω * A.indicator (1 : α → ℝ) (X i ω)) /
        √(∑ j : Fin n, A.indicator (1 : α → ℝ) (X j ω))) ≤
        √(2 * σ ^ 2 * Real.log ((S : ℝ) / δ)) := by
      have h2 := hE₂_b ω h₂ A hA
      simpa [neg_div, neg_mul, Finset.sum_neg_distrib] using h2
    exact abs_le.mpr ⟨by linarith, h_pos⟩

/-- **One-sided self-normalized conditional sub-Gaussian VC inequality** under `HasVCDimLe 𝒟 v`
with Sauer–Shelah–Perles polynomial bound `(n + 1) ^ v`. -/
theorem HasVCDimLe.exists_condSubgaussian_selfNormalized_le_of_approx
    {α Ω : Type*} [mΩ : MeasurableSpace Ω] [mα : MeasurableSpace α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n v : ℕ} (hn : 1 ≤ n)
    (X : Fin n → Ω → α) (eps : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (heps : ∀ i, Measurable (eps i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, eps i ω)) μ)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (h_int : ∀ i : Fin n, ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * eps i ω)) μ)
    (h_condmgf : ∀ i : Fin n, ∀ lam : ℝ,
      μ[fun ω ↦ Real.exp (lam * eps i ω) | mα.comap (X i)] ≤ᵐ[μ]
        fun _ ↦ Real.exp (lam ^ 2 * σ ^ 2 / 2))
    {𝒜₀ 𝒜 𝒟 : Set (Set α)} (happrox : HasCountableSetApprox 𝒜₀ 𝒜) (hsub : 𝒜₀ ⊆ 𝒟)
    (hvc : HasVCDimLe 𝒟 v) {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ A ∈ 𝒜,
        (∑ i : Fin n, eps i ω * A.indicator (1 : α → ℝ) (X i ω)) /
          √(∑ j : Fin n, A.indicator (1 : α → ℝ) (X j ω)) ≤
          √(2 * σ ^ 2 * Real.log (((n + 1 : ℕ) : ℝ) ^ v / δ)) := by
  simpa using exists_condSubgaussian_selfNormalized_le_of_growth_of_approx μ hn X eps hX heps
    hindep hσ h_int h_condmgf happrox hsub (one_le_pow₀ (by omega : 1 ≤ n + 1))
    (hvc.growthFunction_le_add_one_pow n) hδ0

/-- **Two-sided self-normalized conditional sub-Gaussian VC inequality** under `HasVCDimLe 𝒟 v`
with Sauer–Shelah–Perles polynomial bound `(n + 1) ^ v`. -/
theorem HasVCDimLe.exists_condSubgaussian_abs_selfNormalized_le_of_approx
    {α Ω : Type*} [mΩ : MeasurableSpace Ω] [mα : MeasurableSpace α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n v : ℕ} (hn : 1 ≤ n)
    (X : Fin n → Ω → α) (eps : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (heps : ∀ i, Measurable (eps i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, eps i ω)) μ)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (h_int : ∀ i : Fin n, ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * eps i ω)) μ)
    (h_condmgf : ∀ i : Fin n, ∀ lam : ℝ,
      μ[fun ω ↦ Real.exp (lam * eps i ω) | mα.comap (X i)] ≤ᵐ[μ]
        fun _ ↦ Real.exp (lam ^ 2 * σ ^ 2 / 2))
    {𝒜₀ 𝒜 𝒟 : Set (Set α)} (happrox : HasCountableSetApprox 𝒜₀ 𝒜) (hsub : 𝒜₀ ⊆ 𝒟)
    (hvc : HasVCDimLe 𝒟 v) {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 2 * δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ A ∈ 𝒜,
        |(∑ i : Fin n, eps i ω * A.indicator (1 : α → ℝ) (X i ω)) /
          √(∑ j : Fin n, A.indicator (1 : α → ℝ) (X j ω))| ≤
          √(2 * σ ^ 2 * Real.log (((n + 1 : ℕ) : ℝ) ^ v / δ)) := by
  simpa using exists_condSubgaussian_abs_selfNormalized_le_of_growth_of_approx μ hn X eps hX heps
    hindep hσ h_int h_condmgf happrox hsub (one_le_pow₀ (by omega : 1 ≤ n + 1))
    (hvc.growthFunction_le_add_one_pow n) hδ0

/-- Specialization of `HasVCDimLe.exists_condSubgaussian_abs_selfNormalized_le_of_approx` taking
Mathlib's `HasCondSubgaussianMGF` hypothesis directly on standard Borel sample spaces. -/
theorem HasVCDimLe.exists_condSubgaussian_abs_selfNormalized_le_of_hasCondSubgaussianMGF
    {α Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [mα : MeasurableSpace α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n v : ℕ} (hn : 1 ≤ n)
    (X : Fin n → Ω → α) (eps : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (heps : ∀ i, Measurable (eps i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, eps i ω)) μ)
    {v_sg : ℝ≥0}
    (hsg : ∀ i : Fin n, HasCondSubgaussianMGF (mα.comap (X i)) (hX i).comap_le (eps i) v_sg μ)
    {𝒜₀ 𝒜 𝒟 : Set (Set α)} (happrox : HasCountableSetApprox 𝒜₀ 𝒜) (hsub : 𝒜₀ ⊆ 𝒟)
    (hvc : HasVCDimLe 𝒟 v) {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 2 * δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ A ∈ 𝒜,
        |(∑ i : Fin n, eps i ω * A.indicator (1 : α → ℝ) (X i ω)) /
          √(∑ j : Fin n, A.indicator (1 : α → ℝ) (X j ω))| ≤
          √(2 * (v_sg : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) ^ v / δ)) := by
  have h_int : ∀ i : Fin n, ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * eps i ω)) μ :=
    fun i lam ↦ (hsg i).integrable_exp_mul lam
  have h_condmgf : ∀ i : Fin n, ∀ lam : ℝ,
      μ[fun ω ↦ Real.exp (lam * eps i ω) | mα.comap (X i)] ≤ᵐ[μ]
        fun _ ↦ Real.exp (lam ^ 2 * (√(v_sg : ℝ)) ^ 2 / 2) := fun i lam ↦ by
    filter_upwards [(hsg i).ae_condExp_le lam] with ω hω
    rw [Real.sq_sqrt (NNReal.coe_nonneg v_sg)]
    exact hω.trans_eq (by congr 1; ring)
  obtain ⟨E, hEm, hEp, hEb⟩ := hvc.exists_condSubgaussian_abs_selfNormalized_le_of_approx μ hn X eps
    hX heps hindep (Real.sqrt_nonneg _) h_int h_condmgf happrox hsub hδ0
  rw [Real.sq_sqrt (NNReal.coe_nonneg v_sg)] at hEb
  exact ⟨E, hEm, hEp, hEb⟩

/-- **Data-dependent local-map specialization** of the two-sided self-normalized conditional
sub-Gaussian VC variance bound: for any sample-dependent map `V : Ω → β → Set α` valued in a
VC class `𝒜` with `HasCountableSetApprox 𝒜₀ 𝒜`, `𝒜₀ ⊆ 𝒟`, and `HasVCDimLe 𝒟 v`, there is a
measurable event `E` of probability at least `1 - 2 * δ` on which the bound holds simultaneously
for all `x : β`. -/
theorem HasVCDimLe.exists_localMap_condSubgaussian_abs_le_of_approx
    {α β Ω : Type*} [mΩ : MeasurableSpace Ω] [mα : MeasurableSpace α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n v : ℕ} (hn : 1 ≤ n)
    (X : Fin n → Ω → α) (eps : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (heps : ∀ i, Measurable (eps i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, eps i ω)) μ)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (h_int : ∀ i : Fin n, ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * eps i ω)) μ)
    (h_condmgf : ∀ i : Fin n, ∀ lam : ℝ,
      μ[fun ω ↦ Real.exp (lam * eps i ω) | mα.comap (X i)] ≤ᵐ[μ]
        fun _ ↦ Real.exp (lam ^ 2 * σ ^ 2 / 2))
    {𝒜₀ 𝒜 𝒟 : Set (Set α)} (happrox : HasCountableSetApprox 𝒜₀ 𝒜) (hsub : 𝒜₀ ⊆ 𝒟)
    (hvc : HasVCDimLe 𝒟 v) (V : Ω → β → Set α) (hV : ∀ ω x, V ω x ∈ 𝒜)
    {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 2 * δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ x : β,
        |(∑ i : Fin n, eps i ω * (V ω x).indicator (1 : α → ℝ) (X i ω)) /
          √(∑ j : Fin n, (V ω x).indicator (1 : α → ℝ) (X j ω))| ≤
          √(2 * σ ^ 2 * Real.log (((n + 1 : ℕ) : ℝ) ^ v / δ)) := by
  obtain ⟨E, hEm, hEp, hEb⟩ := hvc.exists_condSubgaussian_abs_selfNormalized_le_of_approx μ hn X eps
    hX heps hindep hσ h_int h_condmgf happrox hsub hδ0
  exact ⟨E, hEm, hEp, fun ω hω x ↦ hEb ω hω (V ω x) (hV ω x)⟩

end SelfNormalizedVC

/-! ### 3. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness on `ℝ`: under `2` i.i.d. Rademacher `(X_i, ε_i)` pairs,
`closedLeftHalfRays` (`HasVCDimLe _ 1`) satisfies all hypotheses of
`iCondIndepFun_of_iIndepFun_pair` and
`HasVCDimLe.exists_condSubgaussian_abs_selfNormalized_le_of_approx`
non-vacuously with `σ = 1`, `δ = 1 / 4`, and positive-probability good event `E`. -/
theorem exists_nontrivial_condSubgaussianVC_witness :
    Nontrivial ℝ ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (X : Fin 2 → Ω → ℝ) (eps : Fin 2 → Ω → ℝ) (𝒜₀ : Set (Set ℝ)),
        (∀ i, Measurable (X i)) ∧ (∀ i, Measurable (eps i)) ∧
        iIndepFun (fun i ω ↦ (X i ω, eps i ω)) μ ∧
        (∀ i : Fin 2, ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * eps i ω)) μ) ∧
        (∀ i : Fin 2, ∀ lam : ℝ,
          μ[fun ω ↦ Real.exp (lam * eps i ω) | MeasurableSpace.comap (X i) inferInstance] ≤ᵐ[μ]
            fun _ ↦ Real.exp (lam ^ 2 * (1 : ℝ) ^ 2 / 2)) ∧
        HasCountableSetApprox 𝒜₀ closedLeftHalfRays ∧
        𝒜₀ ⊆ closedLeftHalfRays ∧
        HasVCDimLe closedLeftHalfRays 1 ∧
        (∃ E : Set Ω, MeasurableSet E ∧ 1 - 2 * (1 / 4 : ℝ) ≤ μ.real E ∧
          ∀ ω ∈ E, ∀ A ∈ closedLeftHalfRays,
            |(∑ i : Fin 2, eps i ω * A.indicator (1 : ℝ → ℝ) (X i ω)) /
              √(∑ j : Fin 2, A.indicator (1 : ℝ → ℝ) (X j ω))| ≤
              √(2 * (1 : ℝ) ^ 2 * Real.log (((2 + 1 : ℕ) : ℝ) ^ 1 / (1 / 4)))) := by
  let P0 := TauCeti.Probability.rademacherMeasure
  let μ : Measure (Fin 2 → ℝ × ℝ) := Measure.pi fun _ ↦ P0.prod P0
  let X : Fin 2 → (Fin 2 → ℝ × ℝ) → ℝ := fun i ω ↦ (ω i).1
  let eps : Fin 2 → (Fin 2 → ℝ × ℝ) → ℝ := fun i ω ↦ (ω i).2
  have hX : ∀ i, Measurable (X i) := fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have heps : ∀ i, Measurable (eps i) := fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  have hindep : iIndepFun (fun i ω ↦ (X i ω, eps i ω)) μ := by
    simpa [X, eps] using iIndepFun_pi (μ := fun _ : Fin 2 ↦ P0.prod P0) (fun _ ↦ aemeasurable_id)
  have h_ae_rad : ∀ i : Fin 2, ∀ᵐ ω ∂μ, eps i ω ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
    have hmap : μ.map (eps i) = P0 := by
      have h_eval := (measurePreserving_eval (fun _ : Fin 2 ↦ P0.prod P0) i).map_eq
      change (μ.map fun ω ↦ (ω i).2) = P0
      rw [show (fun ω : Fin 2 → ℝ × ℝ ↦ (ω i).2) = Prod.snd ∘ (fun ω ↦ ω i) from rfl,
        ← Measure.map_map measurable_snd (measurable_pi_apply i), h_eval, Measure.map_snd_prod,
        measure_univ, one_smul]
    have h_eq1 := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmap
    filter_upwards [h_eq1] with ω hω
    rcases hω with h | h <;> simp [h]
  have h_int : ∀ i : Fin 2, ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * eps i ω)) μ :=
    fun i lam ↦ integrable_exp_mul_of_mem_Icc (heps i).aemeasurable (h_ae_rad i)
  have h_condmgf : ∀ i : Fin 2, ∀ lam : ℝ,
      μ[fun ω ↦ Real.exp (lam * eps i ω) | MeasurableSpace.comap (X i) inferInstance] ≤ᵐ[μ]
        fun _ ↦ Real.exp (lam ^ 2 * (1 : ℝ) ^ 2 / 2) := fun i lam ↦ by
    have h_ind_pair : IndepFun (X i) (eps i) μ := by
      have h_eval := (measurePreserving_eval (fun _ : Fin 2 ↦ P0.prod P0) i).map_eq
      rw [indepFun_iff_map_prod_eq_prod_map_map (hX i).aemeasurable (heps i).aemeasurable]
      have hmapX : μ.map (X i) = P0 := by
        change (μ.map (Prod.fst ∘ fun ω ↦ ω i)) = P0
        rw [← Measure.map_map measurable_fst (measurable_pi_apply i), h_eval, Measure.map_fst_prod,
          measure_univ, one_smul]
      have hmapeps : μ.map (eps i) = P0 := by
        change (μ.map (Prod.snd ∘ fun ω ↦ ω i)) = P0
        rw [← Measure.map_map measurable_snd (measurable_pi_apply i), h_eval, Measure.map_snd_prod,
          measure_univ, one_smul]
      rw [hmapX, hmapeps]
      exact h_eval
    have h_ind_exp : Indep (MeasurableSpace.comap (fun ω ↦ Real.exp (lam * eps i ω)) inferInstance)
        (MeasurableSpace.comap (X i) inferInstance) μ :=
      h_ind_pair.symm.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)) measurable_id
    have h_ce_eq :
        μ[fun ω ↦ Real.exp (lam * eps i ω) | MeasurableSpace.comap (X i) inferInstance] =ᵐ[μ]
          fun _ ↦ ∫ ω, Real.exp (lam * eps i ω) ∂μ :=
      condExp_indep_eq
        (Real.continuous_exp.measurable.comp (measurable_const.mul (heps i))).comap_le
        (hX i).comap_le
        (comap_measurable (fun ω ↦ Real.exp (lam * eps i ω))).stronglyMeasurable
        h_ind_exp
    have h_mgf_le : ∫ ω, Real.exp (lam * eps i ω) ∂μ ≤ Real.exp (lam ^ 2 * (1 : ℝ) ^ 2 / 2) := by
      have hmean : μ[eps i] = 0 := by
        have hmap : μ.map (eps i) = P0 := by
          change (μ.map (Prod.snd ∘ fun ω ↦ ω i)) = P0
          rw [← Measure.map_map measurable_snd (measurable_pi_apply i),
            (measurePreserving_eval (fun _ : Fin 2 ↦ P0.prod P0) i).map_eq,
            Measure.map_snd_prod, measure_univ, one_smul]
        have hir := (integral_map (G := ℝ) (heps i).aemeasurable
          (aestronglyMeasurable_id (μ := μ.map (eps i)))).symm
        rw [hmap, TauCeti.Probability.integral_rademacherMeasure] at hir
        dsimp [id] at hir
        linarith
      have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (heps i).aemeasurable
        (h_ae_rad i) hmean
      have hmgf := hsg.mgf_le lam
      have hc : (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by
        ext; norm_num
      simp only [mgf, hc, NNReal.coe_one, one_mul] at hmgf
      simpa [mul_comm (lam ^ 2) (1 : ℝ), sq_abs] using hmgf
    exact h_ce_eq.trans_le (Eventually.of_forall fun _ ↦ h_mgf_le)
  let 𝒜₀ : Set (Set ℝ) := Set.Iic '' Set.range (Rat.cast : ℚ → ℝ)
  have happrox : HasCountableSetApprox 𝒜₀ closedLeftHalfRays := by
    refine ⟨(Set.countable_range _).image _, ?_, ?_⟩
    · rintro _ ⟨q, ⟨q₀, rfl⟩, rfl⟩; exact measurableSet_Iic
    · rintro _ ⟨t, rfl⟩
      have hq : ∀ k : ℕ, ∃ q : ℚ, t < (q : ℝ) ∧ (q : ℝ) < t + 1 / ((k : ℝ) + 1) :=
        fun k ↦ exists_rat_btwn (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
      let qk : ℕ → ℚ := fun k ↦ (hq k).choose
      refine ⟨fun k ↦ Set.Iic (qk k : ℝ), fun k ↦ ⟨_, ⟨qk k, rfl⟩, rfl⟩, fun r ↦ ?_⟩
      by_cases hr : r ≤ t
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
        have hmem : r ∈ Set.Iic (qk k : ℝ) := hr.trans (hq k).choose_spec.1.le
        simp [Set.mem_Iic.mpr hr, Set.indicator_of_mem hmem]
      · have hlt : t < r := not_le.mp hr
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (r - t))
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
        have hinv : 1 / ((k : ℝ) + 1) < r - t := by
          have hk1 : 1 / (r - t) < (k : ℝ) + 1 :=
            hN.trans_le (le_trans (Nat.cast_le.mpr hk) (by linarith))
          exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr
            (by have := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hk1; linarith)
        have hnot : r ∉ Set.Iic (qk k : ℝ) := not_le.mpr (by linarith [(hq k).choose_spec.2])
        simp [Set.indicator_of_notMem (show r ∉ Set.Iic t from hr), Set.indicator_of_notMem hnot]
  have hsub : 𝒜₀ ⊆ closedLeftHalfRays := by
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩; exact ⟨q, rfl⟩
  obtain ⟨E, hEm, hEp, hEb⟩ :=
    hasVCDimLe_closedLeftHalfRays_one.exists_condSubgaussian_abs_selfNormalized_le_of_approx
      μ (n := 2) (by decide) X eps hX heps hindep (σ := 1) zero_le_one h_int h_condmgf
      happrox hsub (δ := 1 / 4) (by norm_num)
  exact ⟨inferInstance, Fin 2 → ℝ × ℝ, inferInstance, μ, inferInstance, X, eps, 𝒜₀,
    hX, heps, hindep, h_int, h_condmgf, happrox, hsub, hasVCDimLe_closedLeftHalfRays_one,
    E, hEm, hEp, hEb⟩

end Witnesses

end ProbabilityTheory
