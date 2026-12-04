module

public import PaperLib.Probability.MonteCarlo.MetropolisHastings

/-!
# Involution Metropolis Kernels and Auxiliary Marginalization

Deterministic-proposal involution Metropolis kernels `ProbabilityTheory.involutionMetropolisKernel`,
auxiliary marginalized kernels `ProbabilityTheory.marginalAuxKernel`, product density factorization
for `ProbabilityTheory.normalizedDensityMeasure` via `MeasureTheory.prod_withDensity`, and detailed
balance (`ProbabilityTheory.Kernel.IsReversible`) and stationarity
(`ProbabilityTheory.Kernel.Invariant`) on general measurable spaces.

## Main declarations

* `ProbabilityTheory.involutionMetropolisKernel`, `ProbabilityTheory.marginalAuxKernel`,
  `ProbabilityTheory.isMarkovKernel_involutionMetropolisKernel`,
  `ProbabilityTheory.isReversible_involutionMetropolisKernel`,
  `ProbabilityTheory.invariant_involutionMetropolisKernel`,
  `ProbabilityTheory.normalizedDensityMeasure_prod`,
  `ProbabilityTheory.isMarkovKernel_marginalAuxKernel`,
  `ProbabilityTheory.isReversible_marginalAuxKernel`,
  `ProbabilityTheory.invariant_marginalAuxKernel`,
  `ProbabilityTheory.isReversible_marginalAuxKernel_withDensity`,
  `ProbabilityTheory.invariant_marginalAuxKernel_withDensity`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

section InvolutionMetropolis

variable {Z : Type*} [MeasurableSpace Z]

/-- Given $T : Z \to Z$ and unnormalized density $\pi : Z \to [0, \infty]$, the *involution
Metropolis kernel* $K_{\mathrm{inv}}(T, \pi)$ proposes $T(z)$ deterministically and accepts with
`ProbabilityTheory.targetRatioAcceptProb` when $T$ is measurable (and equals $0$ otherwise). -/
noncomputable def involutionMetropolisKernel (T : Z → Z) (π : Z → ℝ≥0∞) : Kernel Z Z :=
  @dite _ (Measurable T) (Classical.propDecidable _)
    (fun hT ↦ acceptRejectKernel (Kernel.deterministic T hT) (targetRatioAcceptProb π)) (fun _ ↦ 0)

/-- Definitional unfolding of `ProbabilityTheory.involutionMetropolisKernel`. -/
theorem involutionMetropolisKernel_def (T : Z → Z) (π : Z → ℝ≥0∞) :
    involutionMetropolisKernel T π =
      @dite _ (Measurable T) (Classical.propDecidable _)
        (fun hT ↦ acceptRejectKernel (Kernel.deterministic T hT) (targetRatioAcceptProb π))
        (fun _ ↦ 0) := rfl

/-- When $T$ is measurable, `ProbabilityTheory.involutionMetropolisKernel` equals the
accept–reject kernel with deterministic proposal `Kernel.deterministic T hT` and symmetric target
ratio acceptance probability. -/
@[grind =]
theorem involutionMetropolisKernel_eq {T : Z → Z} (hT : Measurable T) (π : Z → ℝ≥0∞) :
    involutionMetropolisKernel T π =
      acceptRejectKernel (Kernel.deterministic T hT) (targetRatioAcceptProb π) := by
  rw [involutionMetropolisKernel_def]; exact dite_eq_left hT

/-- When $T$ is not measurable, `ProbabilityTheory.involutionMetropolisKernel` defaults to the
zero kernel. -/
@[simp]
theorem involutionMetropolisKernel_of_not_measurable {T : Z → Z} (hT : ¬ Measurable T)
    (π : Z → ℝ≥0∞) : involutionMetropolisKernel T π = 0 := by
  rw [involutionMetropolisKernel_def]; exact dite_eq_right hT

/-- For measurable $T$ and $\pi$, `ProbabilityTheory.involutionMetropolisKernel` is Markov. -/
theorem isMarkovKernel_involutionMetropolisKernel {T : Z → Z} (hT : Measurable T)
    {π : Z → ℝ≥0∞} (hπ : Measurable π) :
    IsMarkovKernel (involutionMetropolisKernel T π) := by
  rw [involutionMetropolisKernel_eq hT π]
  exact isMarkovKernel_acceptRejectKernel (Kernel.deterministic T hT)
    (measurable_uncurry_targetRatioAcceptProb hπ) (targetRatioAcceptProb_le_one π)

/-- Every `ProbabilityTheory.involutionMetropolisKernel` is an s-finite kernel. -/
instance isSFiniteKernel_involutionMetropolisKernel (T : Z → Z) (π : Z → ℝ≥0∞) :
    IsSFiniteKernel (involutionMetropolisKernel T π) := by
  by_cases hT : Measurable T
  · by_cases hα : Measurable (Function.uncurry (targetRatioAcceptProb π))
    · rw [involutionMetropolisKernel_eq hT π]
      have : IsMarkovKernel
          (acceptRejectKernel (Kernel.deterministic T hT) (targetRatioAcceptProb π)) :=
        isMarkovKernel_acceptRejectKernel (Kernel.deterministic T hT) hα
          (targetRatioAcceptProb_le_one π)
      infer_instance
    · rw [involutionMetropolisKernel_eq hT π, acceptRejectKernel_of_not_measurable _ hα]
      infer_instance
  · rw [involutionMetropolisKernel_of_not_measurable hT π]; infer_instance

/-- Measure-level evaluation of `ProbabilityTheory.involutionMetropolisKernel` at state $z \in Z$.
-/
@[simp, grind =]
theorem involutionMetropolisKernel_apply {T : Z → Z} (hT : Measurable T)
    {π : Z → ℝ≥0∞} (hπ : Measurable π) (z : Z) :
    involutionMetropolisKernel T π z =
      targetRatioAcceptProb π z (T z) • Measure.dirac (T z) +
        (1 - targetRatioAcceptProb π z (T z)) • Measure.dirac z := by
  have hα := measurable_uncurry_targetRatioAcceptProb hπ
  rw [involutionMetropolisKernel_eq hT π, acceptRejectKernel_apply _ hα z,
    acceptRejectRejectionProb_apply, Kernel.deterministic_apply hT z,
    dirac_withDensity' hα.of_uncurry_left (T z),
    lintegral_dirac' (T z) (f := fun θ' ↦ 1 - targetRatioAcceptProb π z θ')
      (measurable_const.sub hα.of_uncurry_left)]

/-- Setwise evaluation of `ProbabilityTheory.involutionMetropolisKernel` on any measurable set $s$.
-/
theorem involutionMetropolisKernel_apply' {T : Z → Z} (hT : Measurable T)
    {π : Z → ℝ≥0∞} (hπ : Measurable π) (z : Z) {s : Set Z} (hs : MeasurableSet s) :
    involutionMetropolisKernel T π z s =
      s.indicator 1 (T z) * targetRatioAcceptProb π z (T z) +
        s.indicator 1 z * (1 - targetRatioAcceptProb π z (T z)) := by
  rw [involutionMetropolisKernel_apply hT hπ z, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' (T z) hs, Measure.dirac_apply' z hs, smul_eq_mul, smul_eq_mul,
    mul_comm (targetRatioAcceptProb π z (T z)), mul_comm (1 - targetRatioAcceptProb π z (T z))]

/-- Lower Lebesgue integral of a measurable nonnegative function against
`ProbabilityTheory.involutionMetropolisKernel` at state $z \in Z$. -/
theorem lintegral_involutionMetropolisKernel {T : Z → Z} (hT : Measurable T)
    {π : Z → ℝ≥0∞} (hπ : Measurable π) {f : Z → ℝ≥0∞} (hf : Measurable f) (z : Z) :
    ∫⁻ z', f z' ∂(involutionMetropolisKernel T π z) =
      targetRatioAcceptProb π z (T z) * f (T z) +
        (1 - targetRatioAcceptProb π z (T z)) * f z := by
  rw [involutionMetropolisKernel_apply hT hπ z, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac' _ hf, lintegral_dirac' _ hf, smul_eq_mul, smul_eq_mul]

/-- Detailed balance (`ProbabilityTheory.Kernel.IsReversible`) of
`ProbabilityTheory.involutionMetropolisKernel` with respect to $\nu.\mathrm{withDensity}(\pi)$
whenever $T$ is a $\nu$-preserving involution and $\pi$ is measurable and finite everywhere. -/
theorem isReversible_involutionMetropolisKernel {ν : Measure Z} {T : Z → Z} {π : Z → ℝ≥0∞}
    (hT_pres : MeasurePreserving T ν ν) (hT_inv : Function.Involutive T)
    (hπ : Measurable π) (hπ_top : ∀ z, π z ≠ ⊤) :
    (involutionMetropolisKernel T π).IsReversible (ν.withDensity π) := by
  have hT : Measurable T := hT_pres.measurable
  have hα := measurable_uncurry_targetRatioAcceptProb hπ
  rw [involutionMetropolisKernel_eq hT π]
  refine isReversible_acceptRejectKernel_of_accepted hα fun A B hA hB ↦ ?_
  have h_inner : ∀ {S : Set Z}, MeasurableSet S → ∀ z : Z,
      (∫⁻ z' in S, targetRatioAcceptProb π z z' ∂(Kernel.deterministic T hT z)) =
        S.indicator (targetRatioAcceptProb π z) (T z) := fun hS z ↦ by
    rw [Kernel.deterministic_apply hT z, ← lintegral_indicator hS,
      lintegral_dirac' (T z) (hα.of_uncurry_left.indicator hS)]
  simp_rw [h_inner hB, h_inner hA]
  have hm_ind : ∀ {S : Set Z}, MeasurableSet S →
      Measurable (fun z ↦ S.indicator (targetRatioAcceptProb π z) (T z)) := fun {S} hS ↦ by
    have heq : (fun z ↦ S.indicator (targetRatioAcceptProb π z) (T z)) =
        (T ⁻¹' S).indicator (fun z ↦ targetRatioAcceptProb π z (T z)) := by
      ext z; by_cases hz : T z ∈ S <;> simp [hz]
    rw [heq]
    exact (hα.comp (measurable_id.prodMk hT)).indicator (hT hS)
  rw [setLIntegral_withDensity_eq_setLIntegral_mul ν hπ (hm_ind hB) hA,
    setLIntegral_withDensity_eq_setLIntegral_mul ν hπ (hm_ind hA) hB,
    ← lintegral_indicator hA, ← lintegral_indicator hB,
    ← hT_pres.lintegral_comp ((hπ.mul (hm_ind hA)).indicator hB)]
  refine lintegral_congr fun z ↦ ?_
  have hflux : π z * targetRatioAcceptProb π z (T z) =
      π (T z) * targetRatioAcceptProb π (T z) z := by
    rw [mul_targetRatioAcceptProb_eq_min (hπ_top z),
      mul_targetRatioAcceptProb_eq_min (hπ_top (T z)), min_comm]
  by_cases hzA : z ∈ A <;> by_cases hzB : T z ∈ B
  · simp only [Pi.mul_apply, indicator_of_mem hzA, indicator_of_mem hzB, hT_inv z, hflux]
  · simp [hzB]
  · simp [hzA, hzB, hT_inv z]
  · simp [hzB]

/-- Stationarity (`ProbabilityTheory.Kernel.Invariant`) of $\nu.\mathrm{withDensity}(\pi)$ under
`ProbabilityTheory.involutionMetropolisKernel`. -/
theorem invariant_involutionMetropolisKernel {ν : Measure Z} {T : Z → Z} {π : Z → ℝ≥0∞}
    (hT_pres : MeasurePreserving T ν ν) (hT_inv : Function.Involutive T)
    (hπ : Measurable π) (hπ_top : ∀ z, π z ≠ ⊤) :
    (involutionMetropolisKernel T π).Invariant (ν.withDensity π) := by
  have : IsMarkovKernel (involutionMetropolisKernel T π) :=
    isMarkovKernel_involutionMetropolisKernel hT_pres.measurable hπ
  exact (isReversible_involutionMetropolisKernel hT_pres hT_inv hπ hπ_top).invariant

end InvolutionMetropolis

section MarginalAuxKernel

variable {Θ P : Type*} [MeasurableSpace Θ] [MeasurableSpace P]

/-- Product factorization of `ProbabilityTheory.normalizedDensityMeasure` across s-finite reference
factors via `MeasureTheory.prod_withDensity`. -/
theorem normalizedDensityMeasure_prod (νΘ : Measure Θ) (νP : Measure P) [SFinite νP]
    {πΘ : Θ → ℝ≥0∞} {πP : P → ℝ≥0∞} (hπΘ : Measurable πΘ) (hπP : Measurable πP)
    (hZΘ : ∫⁻ x, πΘ x ∂νΘ ≠ ⊤) :
    (normalizedDensityMeasure νΘ πΘ).prod (normalizedDensityMeasure νP πP) =
      normalizedDensityMeasure (νΘ.prod νP) (fun z ↦ πΘ z.1 * πP z.2) := by
  by_cases h0Θ : ∫⁻ x, πΘ x ∂νΘ = 0
  · have hwdΘ : νΘ.withDensity πΘ = 0 := by
      rw [withDensity_congr_ae ((lintegral_eq_zero_iff hπΘ).mp h0Θ), withDensity_zero]
    have hwdprod : (νΘ.prod νP).withDensity (fun z ↦ πΘ z.1 * πP z.2) = 0 := by
      rw [← prod_withDensity hπΘ hπP, hwdΘ, Measure.zero_prod]
    rw [normalizedDensityMeasure_def, hwdΘ, smul_zero, Measure.zero_prod,
      normalizedDensityMeasure_def, hwdprod, smul_zero]
  · rw [normalizedDensityMeasure_def, normalizedDensityMeasure_def, normalizedDensityMeasure_def,
      Measure.prod_smul_left, Measure.prod_smul_right, prod_withDensity hπΘ hπP, smul_smul,
      lintegral_prod_mul hπΘ.aemeasurable hπP.aemeasurable,
      ENNReal.mul_inv (Or.inl h0Θ) (Or.inl hZΘ)]

/-- Given an auxiliary measure $\mu_P$ on $P$ and a joint kernel $K$ on $\Theta \times P$, the
*marginal auxiliary kernel* draws $p \sim \mu_P$, applies $K$ from $(\theta, p)$, and projects
onto $\Theta$ via `Prod.fst`. -/
noncomputable def marginalAuxKernel (μP : Measure P)
    (K : Kernel (Θ × P) (Θ × P)) : Kernel Θ Θ :=
  (K ∘ₖ (Kernel.id ×ₖ Kernel.const Θ μP)).map Prod.fst

/-- Definitional unfolding of `ProbabilityTheory.marginalAuxKernel`. -/
theorem marginalAuxKernel_def (μP : Measure P) (K : Kernel (Θ × P) (Θ × P)) :
    marginalAuxKernel μP K = (K ∘ₖ (Kernel.id ×ₖ Kernel.const Θ μP)).map Prod.fst := rfl

/-- Marginalizing an s-finite joint kernel yields an s-finite kernel. -/
instance isSFiniteKernel_marginalAuxKernel (μP : Measure P)
    (K : Kernel (Θ × P) (Θ × P)) [IsSFiniteKernel K] :
    IsSFiniteKernel (marginalAuxKernel μP K) := by rw [marginalAuxKernel_def]; infer_instance

/-- When $\mu_P$ is a probability measure and $K$ is Markov, `ProbabilityTheory.marginalAuxKernel`
is a Markov kernel on $\Theta$. -/
theorem isMarkovKernel_marginalAuxKernel (μP : Measure P) [IsProbabilityMeasure μP]
    (K : Kernel (Θ × P) (Θ × P)) [IsMarkovKernel K] :
    IsMarkovKernel (marginalAuxKernel μP K) := by
  rw [marginalAuxKernel_def]; exact Kernel.IsMarkovKernel.map _ measurable_fst

/-- Setwise evaluation $K_{\mathrm{marg}}(\mu_P, K)(\theta, B) = \int_P K((\theta, p), B \times P)\,
\mu_P(\mathrm{d}p)$. -/
@[simp, grind =]
theorem marginalAuxKernel_apply' (μP : Measure P) [SFinite μP]
    (K : Kernel (Θ × P) (Θ × P)) (θ : Θ) {B : Set Θ} (hB : MeasurableSet B) :
    marginalAuxKernel μP K θ B = ∫⁻ p, K (θ, p) (B ×ˢ univ) ∂μP := by
  have hpre : Prod.fst ⁻¹' B = B ×ˢ (univ : Set P) := by ext ⟨_, _⟩; simp
  rw [marginalAuxKernel_def, Kernel.map_apply' _ measurable_fst θ hB, hpre,
    Kernel.comp_apply' _ _ θ (hB.prod MeasurableSet.univ),
    Kernel.lintegral_id_prod (Kernel.measurable_coe K (hB.prod MeasurableSet.univ))
      (Kernel.const Θ μP) θ, Kernel.const_apply]

/-- Lower Lebesgue integral of a measurable nonnegative function against
`ProbabilityTheory.marginalAuxKernel` at state $\theta \in \Theta$. -/
theorem lintegral_marginalAuxKernel (μP : Measure P) [SFinite μP]
    (K : Kernel (Θ × P) (Θ × P)) {f : Θ → ℝ≥0∞}
    (hf : Measurable f) (θ : Θ) :
    ∫⁻ θ', f θ' ∂(marginalAuxKernel μP K θ) = ∫⁻ p, ∫⁻ z, f z.1 ∂(K (θ, p)) ∂μP := by
  have hcomp : ∫⁻ a, f a.1 ∂((K ∘ₖ (Kernel.id ×ₖ Kernel.const Θ μP)) θ) =
      ∫⁻ b, ∫⁻ z, f z.1 ∂(K b) ∂((Kernel.id ×ₖ Kernel.const Θ μP) θ) :=
    Kernel.lintegral_comp K (Kernel.id ×ₖ Kernel.const Θ μP) θ (g := fun z : Θ × P ↦ f z.1)
      (hf.comp measurable_fst)
  rw [marginalAuxKernel_def, Kernel.lintegral_map _ measurable_fst θ hf, hcomp,
    Kernel.lintegral_id_prod (f := fun b ↦ ∫⁻ z, f z.1 ∂(K b))
      ((hf.comp measurable_fst).lintegral_kernel) (Kernel.const Θ μP) θ, Kernel.const_apply]

/-- Marginalization preserves detailed balance: if $K$ is $(\mu_\Theta \otimes \mu_P)$-reversible,
then `ProbabilityTheory.marginalAuxKernel` is $\mu_\Theta$-reversible. -/
theorem isReversible_marginalAuxKernel {μΘ : Measure Θ} {μP : Measure P} [SFinite μP]
    {K : Kernel (Θ × P) (Θ × P)} (hrev : K.IsReversible (μΘ.prod μP)) :
    (marginalAuxKernel μP K).IsReversible μΘ := by
  intro A B hA hB
  simp_rw [marginalAuxKernel_apply' μP K _ hB, marginalAuxKernel_apply' μP K _ hA]
  have hside : ∀ (S T : Set Θ), MeasurableSet S → MeasurableSet T →
      (∫⁻ θ in S, ∫⁻ p, K (θ, p) (T ×ˢ univ) ∂μP ∂μΘ) =
        ∫⁻ z in S ×ˢ univ, K z (T ×ˢ univ) ∂(μΘ.prod μP) := by
    intro S T hS hT
    have hmK : Measurable (fun z : Θ × P ↦ K z (T ×ˢ univ)) :=
      Kernel.measurable_coe K (hT.prod MeasurableSet.univ)
    rw [← lintegral_indicator hS, ← lintegral_indicator (hS.prod MeasurableSet.univ),
      lintegral_prod _ (hmK.indicator (hS.prod MeasurableSet.univ)).aemeasurable]
    refine lintegral_congr fun θ ↦ ?_
    by_cases hθ : θ ∈ S
    · rw [indicator_of_mem hθ]; refine lintegral_congr fun p ↦ ?_
      rw [indicator_of_mem (⟨hθ, mem_univ p⟩ : (θ, p) ∈ S ×ˢ (univ : Set P))]
    · rw [indicator_of_notMem hθ]
      have h0 : ∀ p : P, (S ×ˢ (univ : Set P)).indicator
          (fun z ↦ K z (T ×ˢ univ)) (θ, p) = 0 := fun p ↦
        indicator_of_notMem (fun (h : (θ, p) ∈ S ×ˢ (univ : Set P)) ↦ hθ h.1) _
      simp_rw [h0, lintegral_const, zero_mul]
  rw [hside A B hA hB, hside B A hB hA]
  exact hrev (hA.prod MeasurableSet.univ) (hB.prod MeasurableSet.univ)

/-- When $\mu_P$ is a probability measure and $K$ is Markov and $(\mu_\Theta \otimes
\mu_P)$-reversible, `ProbabilityTheory.marginalAuxKernel` leaves $\mu_\Theta$ invariant. -/
theorem invariant_marginalAuxKernel {μΘ : Measure Θ} {μP : Measure P} [IsProbabilityMeasure μP]
    {K : Kernel (Θ × P) (Θ × P)} [IsMarkovKernel K] (hrev : K.IsReversible (μΘ.prod μP)) :
    (marginalAuxKernel μP K).Invariant μΘ := by
  have : IsMarkovKernel (marginalAuxKernel μP K) := isMarkovKernel_marginalAuxKernel μP K
  exact (isReversible_marginalAuxKernel hrev).invariant

/-- Detailed balance of `ProbabilityTheory.marginalAuxKernel` with respect to
$\nu_\Theta.\mathrm{withDensity}(\pi_\Theta)$ under joint product-density reversibility. -/
theorem isReversible_marginalAuxKernel_withDensity {νΘ : Measure Θ} {νP : Measure P} [SFinite νP]
    {πΘ : Θ → ℝ≥0∞} {πP : P → ℝ≥0∞} (hπΘ : Measurable πΘ) (hπP : Measurable πP)
    {K : Kernel (Θ × P) (Θ × P)}
    (hrev : K.IsReversible ((νΘ.prod νP).withDensity (fun z ↦ πΘ z.1 * πP z.2))) :
    (marginalAuxKernel (νP.withDensity πP) K).IsReversible (νΘ.withDensity πΘ) := by
  rw [← prod_withDensity hπΘ hπP] at hrev
  exact isReversible_marginalAuxKernel hrev

/-- Stationarity of $\nu_\Theta.\mathrm{withDensity}(\pi_\Theta)$ under
`ProbabilityTheory.marginalAuxKernel` when $\nu_P.\mathrm{withDensity}(\pi_P)$ is a probability
measure and $K$ is Markov and reversible with respect to the joint product-density measure. -/
theorem invariant_marginalAuxKernel_withDensity {νΘ : Measure Θ} {νP : Measure P} [SFinite νP]
    {πΘ : Θ → ℝ≥0∞} {πP : P → ℝ≥0∞} (hπΘ : Measurable πΘ) (hπP : Measurable πP)
    [IsProbabilityMeasure (νP.withDensity πP)] {K : Kernel (Θ × P) (Θ × P)} [IsMarkovKernel K]
    (hrev : K.IsReversible ((νΘ.prod νP).withDensity (fun z ↦ πΘ z.1 * πP z.2))) :
    (marginalAuxKernel (νP.withDensity πP) K).Invariant (νΘ.withDensity πΘ) := by
  have : IsMarkovKernel (marginalAuxKernel (νP.withDensity πP) K) :=
    isMarkovKernel_marginalAuxKernel (νP.withDensity πP) K
  exact (isReversible_marginalAuxKernel_withDensity hπΘ hπP hrev).invariant

end MarginalAuxKernel

end ProbabilityTheory
