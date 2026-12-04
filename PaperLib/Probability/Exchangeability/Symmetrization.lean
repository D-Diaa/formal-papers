module

public import PaperLib.Probability.Exchangeability.Randomization

/-!
# Common-Shock Closure, Leave-One-Out Marginals, and Convex Permutation Symmetrization

This module develops joint distributional symmetries, common-shock closure, and deterministic and
expected convex permutation-symmetrization inequalities for exchangeable random coordinate families
$\xi : \Omega \to \iota \to \alpha$.

## Main declarations

- `ProbabilityTheory.IsExchangeable.identDistrib_comp_perm`,
  `ProbabilityTheory.IsExchangeable.map_comp_perm_prod_eq`,
  `ProbabilityTheory.IsExchangeable.identDistrib_comp_perm_prod`,
  `ProbabilityTheory.IsExchangeable.integral_comp_perm_prod_eq`: permutation invariance of laws and
  Bochner integrals alone and jointly with an independent factor.
- `ProbabilityTheory.IsExchangeable.identDistrib_coord`,
  `ProbabilityTheory.IsExchangeable.identDistrib_leaveOneOut_sum`,
  `ProbabilityTheory.IsExchangeable.identDistrib_leaveOneOut_sum_prod`: identical single-coordinate
  and finite leave-one-out sum marginals.
- `ProbabilityTheory.IsExchangeable.commonShock`,
  `ProbabilityTheory.IsExchangeable.add_commonShock`,
  `ProbabilityTheory.IsExchangeable.affine_commonShock`,
  `ProbabilityTheory.indepFun_of_iIndepFun_option_elim`,
  `ProbabilityTheory.indepFun_of_iIndepFun_option_elim₀`,
  `ProbabilityTheory.isExchangeable_of_iIndepFun_commonShock`: common-shock closure of
  exchangeability for measurable couplings and countable i.i.d. coordinate families.
- `ProbabilityTheory.permAvgWeight`, `ProbabilityTheory.permAvg_sum_smul_eq`,
  `ConvexOn.le_permAvg_map_sum_smul`, `ConcaveOn.permAvg_map_sum_smul_le`,
  `StrictConvexOn.lt_permAvg_map_sum_smul_iff`: arithmetic mean weight, deterministic permutation
  averaging, and finite convex, concave, and strict Jensen inequalities.
- `ProbabilityTheory.IsExchangeable.integral_convexOn_permAvgWeight_smul_sum_le`,
  `ProbabilityTheory.IsExchangeable.integral_concaveOn_le_permAvgWeight_smul_sum`,
  `ProbabilityTheory.IsExchangeable.integral_param_convexOn_permAvgWeight_smul_sum_le`,
  `ProbabilityTheory.IsExchangeable.integral_param_concaveOn_le_permAvgWeight_smul_sum`,
  `ProbabilityTheory.IsExchangeable.integral_strictConvexOn_permAvgWeight_smul_sum_lt_iff`:
  expected convex, concave, and strict permutation-symmetrization inequalities.
- `ProbabilityTheory.shortfallMidpointExcess_nonneg`,
  `ProbabilityTheory.shortfallMidpointExcess_eq_half_min_abs`,
  `ProbabilityTheory.shortfallMidpointExcess_pos`,
  `ProbabilityTheory.exists_isExchangeable_commonShock`,
  `ProbabilityTheory.exists_strict_symmetrization_shortfall`: residual shortfall midpoint excess
  bounds and nontrivial positive witnesses.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

section JointPermutationInvariance

private lemma integral_eq_of_identDistrib {Ω α E : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {X Y : Ω → α}
    (h_id : IdentDistrib X Y μ μ) {G : α → E}
    (hG : AEStronglyMeasurable G (Measure.map Y μ)) :
    ∫ ω, G (X ω) ∂μ = ∫ ω, G (Y ω) ∂μ := by
  have hG_X : AEStronglyMeasurable G (Measure.map X μ) := by rwa [h_id.map_eq]
  exact (integral_map h_id.aemeasurable_fst hG_X).symm.trans
    ((congr_arg (fun m ↦ ∫ z, G z ∂m) h_id.map_eq).trans (integral_map h_id.aemeasurable_snd hG))

private lemma integrable_iff_of_identDistrib {Ω α E : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure Ω} {X Y : Ω → α}
    (h_id : IdentDistrib X Y μ μ) {G : α → E}
    (hG : AEStronglyMeasurable G (Measure.map Y μ)) :
    Integrable (fun ω ↦ G (X ω)) μ ↔ Integrable (fun ω ↦ G (Y ω)) μ := by
  have hG_X : AEStronglyMeasurable G (Measure.map X μ) := by rwa [h_id.map_eq]
  exact (integrable_map_measure hG_X h_id.aemeasurable_fst).symm.trans
    ((iff_of_eq (congr_arg (fun m ↦ Integrable G m) h_id.map_eq)).trans
      (integrable_map_measure hG h_id.aemeasurable_snd))

variable {Ω ι α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- Permuting the coordinates of an exchangeable, $\mu$-almost everywhere measurable family
$\xi : \Omega \to \iota \to \alpha$ yields an identically distributed family under $\mu$. -/
theorem IsExchangeable.identDistrib_comp_perm {ξ : Ω → ι → α} {μ : Measure Ω}
    (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ) (σ : Equiv.Perm ι) :
    IdentDistrib (fun ω i ↦ ξ ω (σ i)) ξ μ μ :=
  ⟨aemeasurable_comp_perm hξ_meas σ, hξ_meas, hξ.map_comp_perm σ⟩

/-- Integrability of a $(\mu \circ \xi^{-1})$-almost everywhere strongly measurable map
$F : (\iota \to \alpha) \to E$ composed with an exchangeable, $\mu$-almost everywhere measurable
family $\xi$ is invariant under coordinate permutations $\sigma \in \mathrm{Perm}(\iota)$. -/
theorem IsExchangeable.integrable_comp_perm_iff {E : Type*} [NormedAddCommGroup E]
    {ξ : Ω → ι → α} {μ : Measure Ω} (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ)
    {F : (ι → α) → E} (hF : AEStronglyMeasurable F (Measure.map ξ μ)) (σ : Equiv.Perm ι) :
    Integrable (fun ω ↦ F (fun i ↦ ξ ω (σ i))) μ ↔ Integrable (fun ω ↦ F (ξ ω)) μ :=
  integrable_iff_of_identDistrib (hξ.identDistrib_comp_perm hξ_meas σ) hF

/-- Bochner integral invariance under coordinate permutations $\sigma \in \mathrm{Perm}(\iota)$ for
a $(\mu \circ \xi^{-1})$-almost everywhere strongly measurable map $F : (\iota \to \alpha) \to E$
composed with an exchangeable, $\mu$-almost everywhere measurable family $\xi$. -/
theorem IsExchangeable.integral_comp_perm_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ξ : Ω → ι → α} {μ : Measure Ω} (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ)
    {F : (ι → α) → E} (hF : AEStronglyMeasurable F (Measure.map ξ μ)) (σ : Equiv.Perm ι) :
    ∫ ω, F (fun i ↦ ξ ω (σ i)) ∂μ = ∫ ω, F (ξ ω) ∂μ :=
  integral_eq_of_identDistrib (hξ.identDistrib_comp_perm hξ_meas σ) hF

variable {β : Type*} [MeasurableSpace β]

/-- On a finite measure space $(\Omega, \mu)$, if $\xi : \Omega \to \iota \to \alpha$ is
exchangeable and $\mu$-almost everywhere measurable and $\eta : \Omega \to \beta$ is $\mu$-almost
everywhere measurable and independent of $\xi$, then $(\xi \circ \sigma, \eta)$ and $(\xi, \eta)$
have equal joint pushforward laws for every $\sigma \in \mathrm{Perm}(\iota)$. -/
theorem IsExchangeable.map_comp_perm_prod_eq {ξ : Ω → ι → α} {η : Ω → β} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ)
    (hη_meas : AEMeasurable η μ) (h_indep : IndepFun ξ η μ) (σ : Equiv.Perm ι) :
    Measure.map (fun ω ↦ (fun i ↦ ξ ω (σ i), η ω)) μ = Measure.map (fun ω ↦ (ξ ω, η ω)) μ := by
  have h_indep_σ : IndepFun (fun ω i ↦ ξ ω (σ i)) η μ :=
    h_indep.comp (measurable_comp_perm measurable_id σ) measurable_id
  rw [h_indep_σ.map_prod_eq_prod_map_map (aemeasurable_comp_perm hξ_meas σ) hη_meas,
    hξ.map_comp_perm σ, ← h_indep.map_prod_eq_prod_map_map hξ_meas hη_meas]

/-- `ProbabilityTheory.IdentDistrib` form of joint permutation invariance of an exchangeable family
$\xi$ paired with an independent random variable $\eta$ on a finite measure space. -/
theorem IsExchangeable.identDistrib_comp_perm_prod {ξ : Ω → ι → α} {η : Ω → β} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ)
    (hη_meas : AEMeasurable η μ) (h_indep : IndepFun ξ η μ) (σ : Equiv.Perm ι) :
    IdentDistrib (fun ω ↦ (fun i ↦ ξ ω (σ i), η ω)) (fun ω ↦ (ξ ω, η ω)) μ μ :=
  ⟨(aemeasurable_comp_perm hξ_meas σ).prodMk hη_meas, hξ_meas.prodMk hη_meas,
    hξ.map_comp_perm_prod_eq hξ_meas hη_meas h_indep σ⟩

/-- Integrability of a $(\mu \circ (\xi, \eta)^{-1})$-almost everywhere strongly measurable joint
functional $F : (\iota \to \alpha) \to \beta \to E$ of an exchangeable family $\xi$ and an
independent random variable $\eta$ is invariant under $\sigma \in \mathrm{Perm}(\iota)$ on a finite
measure space. -/
theorem IsExchangeable.integrable_comp_perm_prod_iff {E : Type*} [NormedAddCommGroup E]
    {ξ : Ω → ι → α} {η : Ω → β} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ) (hη_meas : AEMeasurable η μ)
    (h_indep : IndepFun ξ η μ) {F : (ι → α) → β → E}
    (hF : AEStronglyMeasurable (fun z : (ι → α) × β ↦ F z.1 z.2)
      (Measure.map (fun ω ↦ (ξ ω, η ω)) μ)) (σ : Equiv.Perm ι) :
    Integrable (fun ω ↦ F (fun i ↦ ξ ω (σ i)) (η ω)) μ ↔ Integrable (fun ω ↦ F (ξ ω) (η ω)) μ :=
  integrable_iff_of_identDistrib (hξ.identDistrib_comp_perm_prod hξ_meas hη_meas h_indep σ) hF

/-- Joint Bochner integral invariance under $\sigma \in \mathrm{Perm}(\iota)$ for an exchangeable,
$\mu$-almost everywhere measurable family $\xi$ paired with an independent $\mu$-almost everywhere
measurable factor $\eta$ on a finite measure space. -/
theorem IsExchangeable.integral_comp_perm_prod_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ξ : Ω → ι → α} {η : Ω → β} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ) (hη_meas : AEMeasurable η μ)
    (h_indep : IndepFun ξ η μ) {F : (ι → α) → β → E}
    (hF : AEStronglyMeasurable (fun z : (ι → α) × β ↦ F z.1 z.2)
      (Measure.map (fun ω ↦ (ξ ω, η ω)) μ)) (σ : Equiv.Perm ι) :
    ∫ ω, F (fun i ↦ ξ ω (σ i)) (η ω) ∂μ = ∫ ω, F (ξ ω) (η ω) ∂μ :=
  integral_eq_of_identDistrib (hξ.identDistrib_comp_perm_prod hξ_meas hη_meas h_indep σ) hF

/-- Any two coordinates $\xi_i$ and $\xi_j$ of an exchangeable, $\mu$-almost everywhere measurable
family $\xi : \Omega \to \iota \to \alpha$ are identically distributed under $\mu$. -/
theorem IsExchangeable.identDistrib_coord {ξ : Ω → ι → α} {μ : Measure Ω}
    (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ) (i j : ι) :
    IdentDistrib (fun ω ↦ ξ ω i) (fun ω ↦ ξ ω j) μ μ := by
  classical
  simpa only [Function.comp_def, Equiv.swap_apply_right] using
    (hξ.identDistrib_comp_perm hξ_meas (Equiv.swap i j)).comp (measurable_pi_apply j)

/-- On a finite measure space $(\Omega, \mu)$, if $\xi$ is exchangeable and $\mu$-almost everywhere
measurable and $\eta$ is $\mu$-almost everywhere measurable and independent of $\xi$, then
$(\xi_i, \eta)$ and $(\xi_j, \eta)$ are identically distributed under $\mu$. -/
theorem IsExchangeable.identDistrib_coord_prod {ξ : Ω → ι → α} {η : Ω → β} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ)
    (hη_meas : AEMeasurable η μ) (h_indep : IndepFun ξ η μ) (i j : ι) :
    IdentDistrib (fun ω ↦ (ξ ω i, η ω)) (fun ω ↦ (ξ ω j, η ω)) μ μ := by
  classical
  have h_proj : Measurable (fun p : (ι → α) × β ↦ (p.1 j, p.2)) :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
  simpa only [Function.comp_def, Equiv.swap_apply_right] using
    (hξ.identDistrib_comp_perm_prod hξ_meas hη_meas h_indep (Equiv.swap i j)).comp h_proj

/-- Single-coordinate Bochner integrals of any $(\mu \circ \xi_i^{-1})$-almost everywhere strongly
measurable map $g : \alpha \to E$ coincide across all $i, j \in \iota$ when $\xi$ is exchangeable
and $\mu$-almost everywhere measurable. -/
theorem IsExchangeable.integral_coord_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ξ : Ω → ι → α} {μ : Measure Ω} (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ)
    (i j : ι) {g : α → E} (hg : AEStronglyMeasurable g (Measure.map (fun ω ↦ ξ ω i) μ)) :
    ∫ ω, g (ξ ω i) ∂μ = ∫ ω, g (ξ ω j) ∂μ :=
  (integral_eq_of_identDistrib (hξ.identDistrib_coord hξ_meas j i) hg).symm

end JointPermutationInvariance

section LeaveOneOutSumSymmetry

private lemma sum_erase_comp_swap_eq {ι α M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] (x : ι → α) (f : α → M) (i j : ι) :
    ∑ k ∈ Finset.univ.erase j, f (x (Equiv.swap i j k)) = ∑ k ∈ Finset.univ.erase i, f (x k) := by
  refine Finset.sum_equiv (Equiv.swap i j) (fun k ↦ ?_) (fun _ _ ↦ rfl)
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  exact not_congr ⟨fun h ↦ by simpa using congr_arg (Equiv.swap i j) h,
    fun h ↦ by simpa using congr_arg (Equiv.swap i j) h⟩

variable {Ω ι α M : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace M]
  [Fintype ι] [DecidableEq ι] [AddCommMonoid M] [MeasurableAdd₂ M]

/-- Over a finite index set $\iota$, for a commutative additive monoid $M$ with measurable addition,
a measurable map $f : \alpha \to M$, and an exchangeable, $\mu$-almost everywhere measurable family
$\xi : \Omega \to \iota \to \alpha$, the leave-one-out pairs $(\xi_i, \sum_{k \ne i} f(\xi_k))$ and
$(\xi_j, \sum_{k \ne j} f(\xi_k))$ are identically distributed under $\mu$. -/
theorem IsExchangeable.identDistrib_leaveOneOut_sum {ξ : Ω → ι → α} {μ : Measure Ω}
    (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ) {f : α → M} (hf : Measurable f)
    (i j : ι) :
    IdentDistrib (fun ω ↦ (ξ ω i, ∑ k ∈ Finset.univ.erase i, f (ξ ω k)))
      (fun ω ↦ (ξ ω j, ∑ k ∈ Finset.univ.erase j, f (ξ ω k))) μ μ := by
  have h_proj : Measurable (fun x : ι → α ↦ (x j, ∑ k ∈ Finset.univ.erase j, f (x k))) :=
    (measurable_pi_apply j).prodMk
      (Finset.measurable_sum _ fun k _ ↦ hf.comp (measurable_pi_apply k))
  have h_id := (hξ.identDistrib_comp_perm hξ_meas (Equiv.swap i j)).comp h_proj
  have h_eq : ((fun x : ι → α ↦ (x j, ∑ k ∈ Finset.univ.erase j, f (x k))) ∘
      fun ω k ↦ ξ ω (Equiv.swap i j k)) =
      fun ω ↦ (ξ ω i, ∑ k ∈ Finset.univ.erase i, f (ξ ω k)) :=
    funext fun ω ↦ Prod.ext (congr_arg (ξ ω) (Equiv.swap_apply_right i j))
      (sum_erase_comp_swap_eq (ξ ω) f i j)
  rwa [h_eq] at h_id

variable {β : Type*} [MeasurableSpace β]

/-- On a finite measure space $(\Omega, \mu)$ over a finite index set $\iota$, if $\xi$ is
exchangeable and $\mu$-almost everywhere measurable, $\eta$ is $\mu$-almost everywhere measurable
and independent of $\xi$, and $f : \alpha \to M$ is measurable, then the triples
$(\xi_i, \sum_{k \ne i} f(\xi_k), \eta)$ and $(\xi_j, \sum_{k \ne j} f(\xi_k), \eta)$ are
identically distributed under $\mu$. -/
theorem IsExchangeable.identDistrib_leaveOneOut_sum_prod {ξ : Ω → ι → α} {η : Ω → β}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ)
    (hη_meas : AEMeasurable η μ) (h_indep : IndepFun ξ η μ) {f : α → M} (hf : Measurable f)
    (i j : ι) :
    IdentDistrib (fun ω ↦ (ξ ω i, ∑ k ∈ Finset.univ.erase i, f (ξ ω k), η ω))
      (fun ω ↦ (ξ ω j, ∑ k ∈ Finset.univ.erase j, f (ξ ω k), η ω)) μ μ := by
  have h_proj : Measurable (fun p : (ι → α) × β ↦
      (p.1 j, ∑ k ∈ Finset.univ.erase j, f (p.1 k), p.2)) :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk <|
      (Finset.measurable_sum _ fun k _ ↦
        hf.comp ((measurable_pi_apply k).comp measurable_fst)).prodMk measurable_snd
  have h_id :=
    (hξ.identDistrib_comp_perm_prod hξ_meas hη_meas h_indep (Equiv.swap i j)).comp h_proj
  have h_eq : ((fun p : (ι → α) × β ↦ (p.1 j, ∑ k ∈ Finset.univ.erase j, f (p.1 k), p.2)) ∘
      fun ω ↦ (fun k ↦ ξ ω (Equiv.swap i j k), η ω)) =
      fun ω ↦ (ξ ω i, ∑ k ∈ Finset.univ.erase i, f (ξ ω k), η ω) :=
    funext fun ω ↦ Prod.ext (congr_arg (ξ ω) (Equiv.swap_apply_right i j))
      (Prod.ext (sum_erase_comp_swap_eq (ξ ω) f i j) rfl)
  rwa [h_eq] at h_id

/-- Joint leave-one-out Bochner integral symmetry for an exchangeable, $\mu$-almost everywhere
measurable family $\xi$ over finite $\iota$ paired with an independent factor $\eta$ on a finite
measure space. -/
theorem IsExchangeable.integral_leaveOneOut_sum_prod_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ξ : Ω → ι → α} {η : Ω → β} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ) (hη_meas : AEMeasurable η μ)
    (h_indep : IndepFun ξ η μ) {f : α → M} (hf : Measurable f) (i j : ι)
    {H : α × M × β → E}
    (hH : AEStronglyMeasurable H
      (Measure.map (fun ω ↦ (ξ ω i, ∑ k ∈ Finset.univ.erase i, f (ξ ω k), η ω)) μ)) :
    ∫ ω, H (ξ ω i, ∑ k ∈ Finset.univ.erase i, f (ξ ω k), η ω) ∂μ =
      ∫ ω, H (ξ ω j, ∑ k ∈ Finset.univ.erase j, f (ξ ω k), η ω) ∂μ :=
  (integral_eq_of_identDistrib
    (hξ.identDistrib_leaveOneOut_sum_prod hξ_meas hη_meas h_indep hf j i) hH).symm

end LeaveOneOutSumSymmetry

section CommonShockExchangeability

/-- Common-shock closure of exchangeability: on a finite measure space $(\Omega, \mu)$, if
$\xi : \Omega \to \iota \to \alpha$ is exchangeable and $\mu$-almost everywhere measurable,
$\eta : \Omega \to \beta$ is $\mu$-almost everywhere measurable and independent of $\xi$, and
$g : \alpha \times \beta \to \gamma$ is measurable, then
$\omega \mapsto (i \mapsto g(\xi_i(\omega), \eta(\omega)))$ is exchangeable under $\mu$. -/
theorem IsExchangeable.commonShock {Ω ι α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {ξ : Ω → ι → α} {η : Ω → β} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ)
    (hη_meas : AEMeasurable η μ) (h_indep : IndepFun ξ η μ) {g : α → β → γ}
    (hg : Measurable (Function.uncurry g)) :
    IsExchangeable (fun ω i ↦ g (ξ ω i) (η ω)) μ := by
  rw [isExchangeable_iff]
  intro σ
  have hG : Measurable (fun p : (ι → α) × β ↦ fun i ↦ g (p.1 i) p.2) :=
    Measurable.of_eval fun i ↦
      hg.comp (Measurable.prodMk ((measurable_pi_apply i).comp measurable_fst) measurable_snd)
  exact ((hξ.identDistrib_comp_perm_prod hξ_meas hη_meas h_indep σ).comp hG).map_eq

/-- Additive common-shock exchangeability on a finite measure space $(\Omega, \mu)$ for an
exchangeable, $\mu$-almost everywhere measurable family $\xi : \Omega \to \iota \to M$ and an
independent $\mu$-almost everywhere measurable shock $\eta : \Omega \to M$. -/
theorem IsExchangeable.add_commonShock {Ω ι M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    [Add M] [MeasurableAdd₂ M] {ξ : Ω → ι → M} {η : Ω → M} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ) (hη_meas : AEMeasurable η μ)
    (h_indep : IndepFun ξ η μ) :
    IsExchangeable (fun ω i ↦ ξ ω i + η ω) μ :=
  hξ.commonShock hξ_meas hη_meas h_indep measurable_add

/-- Affine common-shock exchangeability on a finite measure space $(\Omega, \mu)$ for an
exchangeable, $\mu$-almost everywhere measurable family $\xi : \Omega \to \iota \to M$ and an
independent $\mu$-almost everywhere measurable shock $\eta : \Omega \to M$. -/
theorem IsExchangeable.affine_commonShock {Ω ι R S M : Type*} [MeasurableSpace Ω]
    [MeasurableSpace M] [Add M] [MeasurableAdd₂ M] [SMul R M] [SMul S M]
    [MeasurableConstSMul R M] [MeasurableConstSMul S M]
    {ξ : Ω → ι → M} {η : Ω → M} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ) (hη_meas : AEMeasurable η μ)
    (h_indep : IndepFun ξ η μ) (a : R) (b : S) :
    IsExchangeable (fun ω i ↦ a • ξ ω i + b • η ω) μ :=
  hξ.commonShock hξ_meas hη_meas h_indep (g := fun x y ↦ a • x + b • y)
    (((measurable_const_smul a).comp measurable_fst).add
      ((measurable_const_smul b).comp measurable_snd))

/-- If an $\mathrm{Option}\,\iota$-indexed family combining a measurable variable
$\eta : \Omega \to \alpha$ at `Option.none` and measurable coordinates $\xi_i : \Omega \to \alpha$
at `Option.some` is mutually independent, then the bundled map $\xi : \Omega \to \iota \to \alpha$
is independent of $\eta$. -/
theorem indepFun_of_iIndepFun_option_elim {Ω ι α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {ξ : Ω → ι → α} {η : Ω → α} {μ : Measure Ω}
    (h_indep : iIndepFun (fun o : Option ι ↦ Option.elim o η fun i ω ↦ ξ ω i) μ)
    (hξ : ∀ i : ι, Measurable (fun ω ↦ ξ ω i)) (hη : Measurable η) :
    IndepFun ξ η μ := by
  have h_le (o : Option ι) :
      MeasurableSpace.comap (Option.elim o η fun i ω ↦ ξ ω i) ‹MeasurableSpace α› ≤
        ‹MeasurableSpace Ω› := Option.casesOn o hη.comap_le fun i ↦ (hξ i).comap_le
  have h_disj := indep_iSup_of_disjoint h_le h_indep.iIndep
    (S := Set.range (some : ι → Option ι)) (T := {none})
    (Set.disjoint_singleton_right.mpr (by rintro ⟨_, ⟨⟩⟩))
  have h_comap_ξ : MeasurableSpace.comap ξ inferInstance =
      ⨆ o ∈ Set.range (some : ι → Option ι),
        MeasurableSpace.comap (Option.elim o η fun i ω ↦ ξ ω i) ‹MeasurableSpace α› := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, iSup_range]
    exact iSup_congr fun _ ↦ by rw [MeasurableSpace.comap_comp]; rfl
  have h_comap_η : MeasurableSpace.comap η ‹MeasurableSpace α› =
      ⨆ o ∈ ({none} : Set (Option ι)),
        MeasurableSpace.comap (Option.elim o η fun i ω ↦ ξ ω i) ‹MeasurableSpace α› := by
    simp only [Set.mem_singleton_iff, iSup_iSup_eq_left, Option.elim_none]
  rwa [IndepFun_iff_Indep, h_comap_ξ, h_comap_η]

/-- Over a countable index set $\iota$, if an $\mathrm{Option}\,\iota$-indexed family combining a
$\mu$-almost everywhere measurable $\eta : \Omega \to \alpha$ at `Option.none` and $\mu$-almost
everywhere measurable coordinates $\xi_i : \Omega \to \alpha$ at `Option.some` is mutually
independent, then $\xi$ is independent of $\eta$. -/
theorem indepFun_of_iIndepFun_option_elim₀ {Ω ι α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Countable ι] {ξ : Ω → ι → α} {η : Ω → α} {μ : Measure Ω}
    (h_indep : iIndepFun (fun o : Option ι ↦ Option.elim o η fun i ω ↦ ξ ω i) μ)
    (hξ : ∀ i : ι, AEMeasurable (fun ω ↦ ξ ω i) μ) (hη : AEMeasurable η μ) :
    IndepFun ξ η μ := by
  let ξ' : Ω → ι → α := fun ω i ↦ (hξ i).mk (fun ω' ↦ ξ ω' i) ω
  have h_ae : ∀ o : Option ι,
      Option.elim o η (fun i ω ↦ ξ ω i) =ᵐ[μ] Option.elim o (hη.mk η) (fun i ω ↦ ξ' ω i) :=
    fun o ↦ Option.casesOn o hη.ae_eq_mk fun i ↦ (hξ i).ae_eq_mk
  have h_indep' : IndepFun ξ' (hη.mk η) μ :=
    indepFun_of_iIndepFun_option_elim (h_indep.congr h_ae)
      (fun i ↦ (hξ i).measurable_mk) hη.measurable_mk
  exact h_indep'.congr
    (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{ω | ∀ i : ι, ξ' ω i = ξ ω i}, ae_all_iff.mpr fun i ↦ (hξ i).ae_eq_mk.symm,
        fun _ hω ↦ funext hω⟩)
    hη.ae_eq_mk.symm

/-- Over a countable index set $\iota$ on a probability space $(\Omega, \mu)$, if the coordinates of
$\xi : \Omega \to \iota \to \alpha$ are mutually independent and pairwise identically distributed,
$\eta : \Omega \to \beta$ is $\mu$-almost everywhere measurable and independent of $\xi$, and
$g : \alpha \times \beta \to \gamma$ is measurable, then
$\omega \mapsto (i \mapsto g(\xi_i(\omega), \eta(\omega)))$ is exchangeable under $\mu$. -/
theorem isExchangeable_of_iIndepFun_commonShock {Ω ι α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [Countable ι]
    {ξ : Ω → ι → α} {η : Ω → β} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h_iid_indep : iIndepFun (fun i ω ↦ ξ ω i) μ)
    (h_ident : ∀ i j : ι, IdentDistrib (fun ω ↦ ξ ω i) (fun ω ↦ ξ ω j) μ μ)
    (hη_meas : AEMeasurable η μ) (h_indep : IndepFun ξ η μ) {g : α → β → γ}
    (hg : Measurable (Function.uncurry g)) :
    IsExchangeable (fun ω i ↦ g (ξ ω i) (η ω)) μ :=
  (IsExchangeable.of_iIndepFun_of_identDistrib h_iid_indep h_ident).commonShock
    (AEMeasurable.of_eval fun i ↦ (h_ident i i).aemeasurable_fst) hη_meas h_indep hg

/-- Additive common-shock exchangeability from countable mutually independent and pairwise
identically distributed coordinates on a probability space. -/
theorem isExchangeable_add_of_iIndepFun {Ω ι M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    [Add M] [MeasurableAdd₂ M] [Countable ι] {ξ : Ω → ι → M} {η : Ω → M} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h_iid_indep : iIndepFun (fun i ω ↦ ξ ω i) μ)
    (h_ident : ∀ i j : ι, IdentDistrib (fun ω ↦ ξ ω i) (fun ω ↦ ξ ω j) μ μ)
    (hη_meas : AEMeasurable η μ) (h_indep : IndepFun ξ η μ) :
    IsExchangeable (fun ω i ↦ ξ ω i + η ω) μ :=
  isExchangeable_of_iIndepFun_commonShock h_iid_indep h_ident hη_meas h_indep measurable_add

/-- Over a countable index set $\iota$, if the $\mathrm{Option}\,\iota$-indexed family combining
$\eta$ and $(\xi_i)$ via `Option.elim` is mutually independent, the coordinates $\xi_i$ are pairwise
identically distributed, $\eta$ is $\mu$-almost everywhere measurable, and
$g : \alpha \times \alpha \to \gamma$ is measurable, then
$\omega \mapsto (i \mapsto g(\xi_i(\omega), \eta(\omega)))$ is exchangeable under $\mu$. -/
theorem isExchangeable_commonShock_of_iIndepFun_option_elim {Ω ι α γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace γ] [Countable ι] {ξ : Ω → ι → α} {η : Ω → α}
    {μ : Measure Ω}
    (h_indep : iIndepFun (fun o : Option ι ↦ Option.elim o η fun i ω ↦ ξ ω i) μ)
    (h_ident : ∀ i j : ι, IdentDistrib (fun ω ↦ ξ ω i) (fun ω ↦ ξ ω j) μ μ)
    (hη_meas : AEMeasurable η μ) {g : α → α → γ} (hg : Measurable (Function.uncurry g)) :
    IsExchangeable (fun ω i ↦ g (ξ ω i) (η ω)) μ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have h_iid : iIndepFun (fun i ω ↦ ξ ω i) μ := h_indep.precomp (Option.some_injective ι)
  exact isExchangeable_of_iIndepFun_commonShock h_iid h_ident hη_meas
    (indepFun_of_iIndepFun_option_elim₀ h_indep
      (fun i ↦ (h_ident i i).aemeasurable_fst) hη_meas) hg

/-- Additive common-shock exchangeability over a countable index set $\iota$ from a mutually
independent $\mathrm{Option}\,\iota$-indexed family combining $\eta$ and pairwise identically
distributed coordinates $(\xi_i)$. -/
theorem isExchangeable_add_of_iIndepFun_option_elim {Ω ι M : Type*} [MeasurableSpace Ω]
    [MeasurableSpace M] [Add M] [MeasurableAdd₂ M] [Countable ι] {ξ : Ω → ι → M} {η : Ω → M}
    {μ : Measure Ω}
    (h_indep : iIndepFun (fun o : Option ι ↦ Option.elim o η fun i ω ↦ ξ ω i) μ)
    (h_ident : ∀ i j : ι, IdentDistrib (fun ω ↦ ξ ω i) (fun ω ↦ ξ ω j) μ μ)
    (hη_meas : AEMeasurable η μ) :
    IsExchangeable (fun ω i ↦ ξ ω i + η ω) μ :=
  isExchangeable_commonShock_of_iIndepFun_option_elim h_indep h_ident hη_meas measurable_add

end CommonShockExchangeability

section DeterministicPermutationSymmetrization

/-- The arithmetic mean weight $\bar{c} = \lvert\iota\rvert^{-1} \sum_{i \in \iota} c_i$ of a
weight vector $c : \iota \to \mathbb{R}$ over a finite index type $\iota$ (equal to $0$ when
$\iota$ is empty). -/
noncomputable def permAvgWeight {ι : Type*} [Fintype ι] (c : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, c i

/-- Definitional expansion of `ProbabilityTheory.permAvgWeight`. -/
lemma permAvgWeight_def {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    permAvgWeight c = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, c i := rfl

/-- The arithmetic mean weight of the zero weight vector is $0$. -/
@[simp, grind =]
lemma permAvgWeight_zero {ι : Type*} [Fintype ι] :
    permAvgWeight (0 : ι → ℝ) = 0 := by simp [permAvgWeight_def]

/-- Over a nonempty finite index type $\iota$, the arithmetic mean weight of the constant weight
vector `Function.const ι a` equals $a$. -/
@[simp, grind =]
lemma permAvgWeight_const {ι : Type*} [Fintype ι] [Nonempty ι] (a : ℝ) :
    permAvgWeight (Function.const ι a) = a := by
  have h_pos : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [permAvgWeight_def, Function.const_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h_pos, one_mul]

/-- Over a nonempty finite index type $\iota$, the arithmetic mean weight of the constant function
`fun _ ↦ a` equals $a$. -/
@[simp]
lemma permAvgWeight_fun_const {ι : Type*} [Fintype ι] [Nonempty ι] (a : ℝ) :
    permAvgWeight (fun _ : ι ↦ a) = a := permAvgWeight_const a

/-- Additivity of `ProbabilityTheory.permAvgWeight`:
$\overline{c_1 + c_2} = \overline{c_1} + \overline{c_2}$. -/
@[grind =]
lemma permAvgWeight_add {ι : Type*} [Fintype ι] (c₁ c₂ : ι → ℝ) :
    permAvgWeight (c₁ + c₂) = permAvgWeight c₁ + permAvgWeight c₂ := by
  simp only [permAvgWeight_def, Pi.add_apply, Finset.sum_add_distrib, mul_add]

/-- Negation rule for `ProbabilityTheory.permAvgWeight`: $\overline{-c} = -\bar{c}$. -/
@[simp, grind =]
lemma permAvgWeight_neg {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    permAvgWeight (-c) = -permAvgWeight c := by
  simp only [permAvgWeight_def, Pi.neg_apply, Finset.sum_neg_distrib, mul_neg]

/-- Subtraction rule for `ProbabilityTheory.permAvgWeight`:
$\overline{c_1 - c_2} = \overline{c_1} - \overline{c_2}$. -/
@[grind =]
lemma permAvgWeight_sub {ι : Type*} [Fintype ι] (c₁ c₂ : ι → ℝ) :
    permAvgWeight (c₁ - c₂) = permAvgWeight c₁ - permAvgWeight c₂ := by
  rw [sub_eq_add_neg, permAvgWeight_add, permAvgWeight_neg, sub_eq_add_neg]

/-- Scalar-multiplication rule for `ProbabilityTheory.permAvgWeight`:
$\overline{r \cdot c} = r \cdot \bar{c}$. -/
@[simp, grind =]
lemma permAvgWeight_smul {ι : Type*} [Fintype ι] (r : ℝ) (c : ι → ℝ) :
    permAvgWeight (r • c) = r * permAvgWeight c := by
  simp only [permAvgWeight_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

/-- Permutation invariance of `ProbabilityTheory.permAvgWeight`:
$\overline{c \circ \sigma} = \bar{c}$ for every $\sigma \in \mathrm{Perm}(\iota)$. -/
@[simp, grind =]
lemma permAvgWeight_comp_perm {ι : Type*} [Fintype ι] (c : ι → ℝ) (σ : Equiv.Perm ι) :
    permAvgWeight (c ∘ σ) = permAvgWeight c := by
  simp only [permAvgWeight_def, Function.comp_apply, Equiv.sum_comp σ]

/-- Function-form permutation invariance of `ProbabilityTheory.permAvgWeight`:
`permAvgWeight (fun i ↦ c (σ i)) = permAvgWeight c`. -/
@[simp]
lemma permAvgWeight_fun_comp_perm {ι : Type*} [Fintype ι] (c : ι → ℝ) (σ : Equiv.Perm ι) :
    permAvgWeight (fun i ↦ c (σ i)) = permAvgWeight c := permAvgWeight_comp_perm c σ

/-- Over a nonempty finite index type $\iota$, multiplying `ProbabilityTheory.permAvgWeight c` by
$\lvert\iota\rvert$ recovers $\sum_{i \in \iota} c_i$. -/
@[simp, grind =]
lemma card_mul_permAvgWeight {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → ℝ) :
    (Fintype.card ι : ℝ) * permAvgWeight c = ∑ i : ι, c i := by
  have h_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [permAvgWeight_def, ← mul_assoc, mul_inv_cancel₀ h_ne, one_mul]

/-- Nonnegativity of `ProbabilityTheory.permAvgWeight` for nonnegative coordinate weights. -/
lemma permAvgWeight_nonneg {ι : Type*} [Fintype ι] {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    0 ≤ permAvgWeight c :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦ hc i)

/-- Monotonicity of `ProbabilityTheory.permAvgWeight` with respect to pointwise order on weights. -/
lemma permAvgWeight_mono {ι : Type*} [Fintype ι] {c₁ c₂ : ι → ℝ} (hc : c₁ ≤ c₂) :
    permAvgWeight c₁ ≤ permAvgWeight c₂ :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hc i)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma permAvg_eval_eq {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup E] [Module ℝ E] (z : ι → E) (i : ι) :
    ((Fintype.card (Equiv.Perm ι) : ℝ)⁻¹) • (∑ σ : Equiv.Perm ι, z (σ i)) =
      ((Fintype.card ι : ℝ)⁻¹) • ∑ j : ι, z j := by
  have h_part : ∀ j : ι,
      (((Finset.univ : Finset (Equiv.Perm ι)).filter fun σ ↦ σ i = j).card : ℝ) *
        (Fintype.card ι : ℝ) = (Fintype.card (Equiv.Perm ι) : ℝ) := fun j ↦ by
    norm_cast
    have h1 := Finset.card_eq_sum_card_image (f := fun σ : Equiv.Perm ι ↦ σ i) Finset.univ
    have h_img : Finset.univ.image (fun σ : Equiv.Perm ι ↦ σ i) = Finset.univ :=
      Finset.ext fun k ↦ by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact ⟨Equiv.swap i k, Equiv.swap_apply_left i k⟩
    have h_eq : ∀ k : ι,
        ((Finset.univ : Finset (Equiv.Perm ι)).filter fun σ ↦ σ i = k).card =
          ((Finset.univ : Finset (Equiv.Perm ι)).filter fun σ ↦ σ i = j).card := fun k ↦
      Finset.card_bij (fun σ _ ↦ Equiv.swap k j * σ)
        (fun σ hσ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          rw [Equiv.Perm.mul_apply, hσ, Equiv.swap_apply_left])
        (fun _ _ _ _ h ↦ mul_left_cancel h)
        (fun τ hτ ↦ ⟨Equiv.swap k j * τ,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
             rw [Equiv.Perm.mul_apply, hτ, Equiv.swap_apply_right],
          by rw [← mul_assoc, Equiv.swap_mul_self, one_mul]⟩)
    rw [h_img, Finset.card_univ] at h1
    simp only [h1, h_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have h_decomp : (∑ σ : Equiv.Perm ι, z (σ i)) =
      ∑ j : ι,
        (((Finset.univ : Finset (Equiv.Perm ι)).filter fun σ ↦ σ i = j).card : ℝ) • z j := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm ι ↦ σ i)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_congr rfl fun σ hσ ↦ congr_arg z (Finset.mem_filter.mp hσ).2,
      Finset.sum_const, Nat.cast_smul_eq_nsmul]
  rw [h_decomp, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul]
  congr 1
  have h_perm_ne : (Fintype.card (Equiv.Perm ι) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h_stab_ne :
      (((Finset.univ : Finset (Equiv.Perm ι)).filter fun σ ↦ σ i = j).card : ℝ) ≠ 0 :=
    fun h0 ↦ h_perm_ne (by rw [← h_part j, h0, zero_mul])
  rw [← h_part j, mul_inv, mul_right_comm, inv_mul_cancel₀ h_stab_ne, one_mul]

/-- Deterministic permutation-averaging identity: for a finite index type $\iota$, real weights
$c : \iota \to \mathbb{R}$ with arithmetic mean $\bar{c}$, and any family $z : \iota \to E$ in a
real vector space $E$, $\lvert\mathrm{Perm}(\iota)\rvert^{-1} \sum_{\sigma \in \mathrm{Perm}(\iota)}
\sum_{i \in \iota} c_i \cdot z_{\sigma(i)} = \bar{c} \cdot \sum_{j \in \iota} z_j$. -/
theorem permAvg_sum_smul_eq {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (c : ι → ℝ) (z : ι → E) :
    ((Nat.card (Equiv.Perm ι) : ℝ)⁻¹) •
        ∑ᶠ σ : Equiv.Perm ι, ∑ i : ι, c i • z (σ i) =
      permAvgWeight c • ∑ j : ι, z j := by
  classical
  rw [Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype, Finset.sum_comm]
  have h_inner : ∀ i : ι, (∑ σ : Equiv.Perm ι, c i • z (σ i)) =
      c i • ∑ σ : Equiv.Perm ι, z (σ i) := fun _ ↦ Finset.smul_sum.symm
  simp_rw [h_inner]
  rw [Finset.smul_sum]
  have h_term : ∀ i : ι,
      ((Fintype.card (Equiv.Perm ι) : ℝ)⁻¹) • (c i • ∑ σ : Equiv.Perm ι, z (σ i)) =
        (c i * (Fintype.card ι : ℝ)⁻¹) • ∑ j : ι, z j := fun i ↦ by
    rw [smul_comm, permAvg_eval_eq z i, smul_smul]
  simp_rw [h_term, ← Finset.sum_smul, ← Finset.sum_mul, mul_comm _ (Fintype.card ι : ℝ)⁻¹,
    ← permAvgWeight_def]

private lemma card_perm_pos_and_sum_inv {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (0 : ℝ) < Fintype.card (Equiv.Perm ι) ∧
      ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm ι)),
        (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ = 1 := by
  have h_pos : (0 : ℝ) < Fintype.card (Equiv.Perm ι) := Nat.cast_pos.mpr Fintype.card_pos
  exact ⟨h_pos, by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ h_pos.ne']⟩

/-- Deterministic convex permutation-averaging (Jensen) inequality: if $\varphi : E \to \mathbb{R}$
is convex on $s \subseteq E$ and $\sum_{i \in \iota} c_i \cdot z_{\sigma(i)} \in s$ for all
$\sigma \in \mathrm{Perm}(\iota)$, then
$\varphi(\bar{c} \cdot \sum_{j \in \iota} z_j) \le \lvert\mathrm{Perm}(\iota)\rvert^{-1}
\sum_{\sigma \in \mathrm{Perm}(\iota)} \varphi(\sum_{i \in \iota} c_i \cdot z_{\sigma(i)})$. -/
theorem _root_.ConvexOn.le_permAvg_map_sum_smul {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] {s : Set E} {φ : E → ℝ}
    (hφ : ConvexOn ℝ s φ) (c : ι → ℝ) (z : ι → E)
    (hmem : ∀ σ : Equiv.Perm ι, (∑ i : ι, c i • z (σ i)) ∈ s) :
    φ (permAvgWeight c • ∑ j : ι, z j) ≤
      (Nat.card (Equiv.Perm ι) : ℝ)⁻¹ *
        ∑ᶠ σ : Equiv.Perm ι, φ (∑ i : ι, c i • z (σ i)) := by
  classical
  obtain ⟨h_pos, h_sum⟩ := card_perm_pos_and_sum_inv (ι := ι)
  rw [Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype]
  have h_jensen := hφ.map_sum_le (fun _ _ ↦ inv_nonneg.mpr h_pos.le) h_sum (fun σ _ ↦ hmem σ)
  have h_avg := permAvg_sum_smul_eq c z
  rw [Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype] at h_avg
  rw [← Finset.smul_sum, h_avg] at h_jensen
  simpa only [smul_eq_mul, Finset.mul_sum] using h_jensen

/-- Deterministic concave permutation-averaging (Jensen) inequality: if $\psi : E \to \mathbb{R}$
is concave on $s \subseteq E$ and $\sum_{i \in \iota} c_i \cdot z_{\sigma(i)} \in s$ for all
$\sigma \in \mathrm{Perm}(\iota)$, then
$\lvert\mathrm{Perm}(\iota)\rvert^{-1} \sum_{\sigma \in \mathrm{Perm}(\iota)}
\psi(\sum_{i \in \iota} c_i \cdot z_{\sigma(i)}) \le \psi(\bar{c} \cdot \sum_{j \in \iota} z_j)$.
-/
theorem _root_.ConcaveOn.permAvg_map_sum_smul_le {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] {s : Set E} {ψ : E → ℝ}
    (hψ : ConcaveOn ℝ s ψ) (c : ι → ℝ) (z : ι → E)
    (hmem : ∀ σ : Equiv.Perm ι, (∑ i : ι, c i • z (σ i)) ∈ s) :
    (Nat.card (Equiv.Perm ι) : ℝ)⁻¹ *
        ∑ᶠ σ : Equiv.Perm ι, ψ (∑ i : ι, c i • z (σ i)) ≤
      ψ (permAvgWeight c • ∑ j : ι, z j) := by
  classical
  simpa only [Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype, Pi.neg_apply,
    Finset.sum_neg_distrib, mul_neg, neg_le_neg_iff] using
    hψ.neg.le_permAvg_map_sum_smul c z hmem

/-- Deterministic strict convex permutation-averaging characterization: for strictly convex
$\varphi : E \to \mathbb{R}$ on $s \subseteq E$ with $\sum_i c_i z_{\sigma(i)} \in s$ for all
$\sigma$, strict inequality holds in `ConvexOn.le_permAvg_map_sum_smul` if and only if
$\sigma \mapsto \sum_i c_i z_{\sigma(i)}$ is non-constant on $\mathrm{Perm}(\iota)$. -/
theorem _root_.StrictConvexOn.lt_permAvg_map_sum_smul_iff {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] {s : Set E} {φ : E → ℝ}
    (hφ : StrictConvexOn ℝ s φ) (c : ι → ℝ) (z : ι → E)
    (hmem : ∀ σ : Equiv.Perm ι, (∑ i : ι, c i • z (σ i)) ∈ s) :
    φ (permAvgWeight c • ∑ j : ι, z j) <
        (Nat.card (Equiv.Perm ι) : ℝ)⁻¹ *
          ∑ᶠ σ : Equiv.Perm ι, φ (∑ i : ι, c i • z (σ i)) ↔
      ∃ σ τ : Equiv.Perm ι, (∑ i : ι, c i • z (σ i)) ≠ ∑ i : ι, c i • z (τ i) := by
  classical
  obtain ⟨h_pos, h_sum⟩ := card_perm_pos_and_sum_inv (ι := ι)
  rw [Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype]
  have h_strict := hφ.map_sum_lt_iff_of_pos (fun _ _ ↦ inv_pos.mpr h_pos) h_sum (fun σ _ ↦ hmem σ)
  have h_avg := permAvg_sum_smul_eq c z
  rw [Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype] at h_avg
  rw [← Finset.smul_sum, h_avg] at h_strict
  simpa only [smul_eq_mul, Finset.mul_sum, Finset.mem_univ, true_and] using h_strict

/-- Equality case of deterministic convex permutation averaging: for strictly convex
$\varphi : E \to \mathbb{R}$ on $s \subseteq E$ with $\sum_i c_i z_{\sigma(i)} \in s$ for all
$\sigma$, equality holds if and only if $\sigma \mapsto \sum_i c_i z_{\sigma(i)}$ is constant on
$\mathrm{Perm}(\iota)$. -/
theorem _root_.StrictConvexOn.eq_permAvg_map_sum_smul_iff {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] {s : Set E} {φ : E → ℝ}
    (hφ : StrictConvexOn ℝ s φ) (c : ι → ℝ) (z : ι → E)
    (hmem : ∀ σ : Equiv.Perm ι, (∑ i : ι, c i • z (σ i)) ∈ s) :
    φ (permAvgWeight c • ∑ j : ι, z j) =
        (Nat.card (Equiv.Perm ι) : ℝ)⁻¹ *
          ∑ᶠ σ : Equiv.Perm ι, φ (∑ i : ι, c i • z (σ i)) ↔
      ∀ σ τ : Equiv.Perm ι, (∑ i : ι, c i • z (σ i)) = ∑ i : ι, c i • z (τ i) := by
  have h_le := hφ.convexOn.le_permAvg_map_sum_smul c z hmem
  have h_eq_iff : φ (permAvgWeight c • ∑ j : ι, z j) =
      (Nat.card (Equiv.Perm ι) : ℝ)⁻¹ * ∑ᶠ σ : Equiv.Perm ι, φ (∑ i : ι, c i • z (σ i)) ↔
      ¬ φ (permAvgWeight c • ∑ j : ι, z j) <
        (Nat.card (Equiv.Perm ι) : ℝ)⁻¹ * ∑ᶠ σ : Equiv.Perm ι, φ (∑ i : ι, c i • z (σ i)) :=
    ⟨fun h hlt ↦ hlt.ne h, fun hnot ↦ eq_of_le_of_not_lt h_le hnot⟩
  rw [h_eq_iff, hφ.lt_permAvg_map_sum_smul_iff c z hmem]
  push Not
  rfl

end DeterministicPermutationSymmetrization

section ExpectedConvexSymmetrization

private lemma integrable_and_integral_permAvg_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {μ : Measure Ω} {u : Equiv.Perm ι → Ω → ℝ} {v : Ω → ℝ}
    (hint : ∀ σ : Equiv.Perm ι, Integrable (u σ) μ)
    (heq : ∀ σ : Equiv.Perm ι, ∫ ω, u σ ω ∂μ = ∫ ω, v ω ∂μ) :
    Integrable (fun ω ↦ (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ * ∑ σ : Equiv.Perm ι, u σ ω) μ ∧
      (∫ ω, (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ * ∑ σ : Equiv.Perm ι, u σ ω ∂μ) =
        ∫ ω, v ω ∂μ := by
  refine ⟨(integrable_finsetSum _ fun σ _ ↦ hint σ).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun σ _ ↦ hint σ]
  simp_rw [heq]
  have h_perm_ne : (Fintype.card (Equiv.Perm ι) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h_perm_ne,
    one_mul]

/-- Expected convex permutation-symmetrization inequality for an exchangeable, $\mu$-almost
everywhere measurable family $\xi : \Omega \to \iota \to E$ over finite $\iota$ and a function
$\varphi : E \to \mathbb{R}$ convex on $s \subseteq E$:
$\int_\Omega \varphi(\bar{c} \cdot \sum_i \xi_i)\,\mathrm{d}\mu \le
\int_\Omega \varphi(\sum_i c_i \cdot \xi_i)\,\mathrm{d}\mu$. -/
theorem IsExchangeable.integral_convexOn_permAvgWeight_smul_sum_le
    {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {ξ : Ω → ι → E} {μ : Measure Ω} (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ)
    {s : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ s φ) (c : ι → ℝ)
    (hφ_meas : AEStronglyMeasurable (fun x : ι → E ↦ φ (∑ i : ι, c i • x i)) (Measure.map ξ μ))
    (hmem : ∀ᵐ ω ∂μ, ∀ σ : Equiv.Perm ι, (∑ i : ι, c i • ξ ω (σ i)) ∈ s)
    (hint_avg : Integrable (fun ω ↦ φ (permAvgWeight c • ∑ i : ι, ξ ω i)) μ)
    (hint : Integrable (fun ω ↦ φ (∑ i : ι, c i • ξ ω i)) μ) :
    ∫ ω, φ (permAvgWeight c • ∑ i : ι, ξ ω i) ∂μ ≤ ∫ ω, φ (∑ i : ι, c i • ξ ω i) ∂μ := by
  classical
  obtain ⟨hint_rhs, h_int_eq⟩ := integrable_and_integral_permAvg_eq
    (u := fun σ ω ↦ φ (∑ i : ι, c i • ξ ω (σ i))) (v := fun ω ↦ φ (∑ i : ι, c i • ξ ω i))
    (fun σ ↦ (hξ.integrable_comp_perm_iff hξ_meas hφ_meas σ).mpr hint)
    (fun σ ↦ hξ.integral_comp_perm_eq hξ_meas hφ_meas σ)
  have h_ae : ∀ᵐ ω ∂μ, φ (permAvgWeight c • ∑ i : ι, ξ ω i) ≤
      (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm ι, φ (∑ i : ι, c i • ξ ω (σ i)) := by
    filter_upwards [hmem] with ω hω
    simpa only [Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype] using
      hφ.le_permAvg_map_sum_smul c (ξ ω) hω
  exact (integral_mono_ae hint_avg hint_rhs h_ae).trans_eq h_int_eq

/-- Parameterized expected convex permutation-symmetrization inequality on a finite measure space
$(\Omega, \mu)$ for an exchangeable family $\xi : \Omega \to \iota \to E$ over finite $\iota$ and
an independent $\mu$-almost everywhere measurable parameter $D : \Omega \to \delta$. -/
theorem IsExchangeable.integral_param_convexOn_permAvgWeight_smul_sum_le
    {Ω ι δ E : Type*} [MeasurableSpace Ω] [MeasurableSpace δ] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {ξ : Ω → ι → E} {D : Ω → δ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ) (hD_meas : AEMeasurable D μ)
    (h_indep : IndepFun ξ D μ) {s : Set E} {Φ : δ → E → ℝ}
    (hΦ : ∀ d : δ, ConvexOn ℝ s (Φ d)) (c : ι → ℝ)
    (hΦ_meas : AEStronglyMeasurable (fun z : (ι → E) × δ ↦ Φ z.2 (∑ i : ι, c i • z.1 i))
      (Measure.map (fun ω ↦ (ξ ω, D ω)) μ))
    (hmem : ∀ᵐ ω ∂μ, ∀ σ : Equiv.Perm ι, (∑ i : ι, c i • ξ ω (σ i)) ∈ s)
    (hint_avg : Integrable (fun ω ↦ Φ (D ω) (permAvgWeight c • ∑ i : ι, ξ ω i)) μ)
    (hint : Integrable (fun ω ↦ Φ (D ω) (∑ i : ι, c i • ξ ω i)) μ) :
    ∫ ω, Φ (D ω) (permAvgWeight c • ∑ i : ι, ξ ω i) ∂μ ≤
      ∫ ω, Φ (D ω) (∑ i : ι, c i • ξ ω i) ∂μ := by
  classical
  obtain ⟨hint_rhs, h_int_eq⟩ := integrable_and_integral_permAvg_eq
    (u := fun σ ω ↦ Φ (D ω) (∑ i : ι, c i • ξ ω (σ i)))
    (v := fun ω ↦ Φ (D ω) (∑ i : ι, c i • ξ ω i))
    (fun σ ↦ (hξ.integrable_comp_perm_prod_iff hξ_meas hD_meas h_indep
      (F := fun x d ↦ Φ d (∑ i : ι, c i • x i)) hΦ_meas σ).mpr hint)
    (fun σ ↦ hξ.integral_comp_perm_prod_eq hξ_meas hD_meas h_indep
      (F := fun x d ↦ Φ d (∑ i : ι, c i • x i)) hΦ_meas σ)
  have h_ae : ∀ᵐ ω ∂μ, Φ (D ω) (permAvgWeight c • ∑ i : ι, ξ ω i) ≤
      (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm ι, Φ (D ω) (∑ i : ι, c i • ξ ω (σ i)) := by
    filter_upwards [hmem] with ω hω
    simpa only [Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype] using
      (hΦ (D ω)).le_permAvg_map_sum_smul c (ξ ω) hω
  exact (integral_mono_ae hint_avg hint_rhs h_ae).trans_eq h_int_eq

/-- Expected concave permutation-symmetrization inequality for an exchangeable, $\mu$-almost
everywhere measurable family $\xi : \Omega \to \iota \to E$ over finite $\iota$ and a function
$\psi : E \to \mathbb{R}$ concave on $s \subseteq E$. -/
theorem IsExchangeable.integral_concaveOn_le_permAvgWeight_smul_sum
    {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {ξ : Ω → ι → E} {μ : Measure Ω} (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ)
    {s : Set E} {ψ : E → ℝ} (hψ : ConcaveOn ℝ s ψ) (c : ι → ℝ)
    (hψ_meas : AEStronglyMeasurable (fun x : ι → E ↦ ψ (∑ i : ι, c i • x i)) (Measure.map ξ μ))
    (hmem : ∀ᵐ ω ∂μ, ∀ σ : Equiv.Perm ι, (∑ i : ι, c i • ξ ω (σ i)) ∈ s)
    (hint : Integrable (fun ω ↦ ψ (∑ i : ι, c i • ξ ω i)) μ)
    (hint_avg : Integrable (fun ω ↦ ψ (permAvgWeight c • ∑ i : ι, ξ ω i)) μ) :
    ∫ ω, ψ (∑ i : ι, c i • ξ ω i) ∂μ ≤ ∫ ω, ψ (permAvgWeight c • ∑ i : ι, ξ ω i) ∂μ := by
  simpa only [Pi.neg_apply, integral_neg, neg_le_neg_iff] using
    hξ.integral_convexOn_permAvgWeight_smul_sum_le hξ_meas hψ.neg c hψ_meas.neg hmem
      hint_avg.neg hint.neg

/-- Parameterized expected concave permutation-symmetrization inequality on a finite measure space
for an exchangeable family $\xi : \Omega \to \iota \to E$ over finite $\iota$ and an independent
parameter $D : \Omega \to \delta$. -/
theorem IsExchangeable.integral_param_concaveOn_le_permAvgWeight_smul_sum
    {Ω ι δ E : Type*} [MeasurableSpace Ω] [MeasurableSpace δ] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {ξ : Ω → ι → E} {D : Ω → δ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ) (hD_meas : AEMeasurable D μ)
    (h_indep : IndepFun ξ D μ) {s : Set E} {Ψ : δ → E → ℝ}
    (hΨ : ∀ d : δ, ConcaveOn ℝ s (Ψ d)) (c : ι → ℝ)
    (hΨ_meas : AEStronglyMeasurable (fun z : (ι → E) × δ ↦ Ψ z.2 (∑ i : ι, c i • z.1 i))
      (Measure.map (fun ω ↦ (ξ ω, D ω)) μ))
    (hmem : ∀ᵐ ω ∂μ, ∀ σ : Equiv.Perm ι, (∑ i : ι, c i • ξ ω (σ i)) ∈ s)
    (hint : Integrable (fun ω ↦ Ψ (D ω) (∑ i : ι, c i • ξ ω i)) μ)
    (hint_avg : Integrable (fun ω ↦ Ψ (D ω) (permAvgWeight c • ∑ i : ι, ξ ω i)) μ) :
    ∫ ω, Ψ (D ω) (∑ i : ι, c i • ξ ω i) ∂μ ≤
      ∫ ω, Ψ (D ω) (permAvgWeight c • ∑ i : ι, ξ ω i) ∂μ := by
  simpa only [integral_neg, neg_le_neg_iff] using
    hξ.integral_param_convexOn_permAvgWeight_smul_sum_le hξ_meas hD_meas h_indep
      (Φ := fun d u ↦ -Ψ d u) (fun d ↦ (hΨ d).neg) c hΨ_meas.neg hmem hint_avg.neg hint.neg

/-- Strict expected convex permutation-symmetrization characterization: for strictly convex
$\varphi : E \to \mathbb{R}$ on $s \subseteq E$, strict inequality
$\int_\Omega \varphi(\bar{c} \sum_i \xi_i)\,\mathrm{d}\mu <
\int_\Omega \varphi(\sum_i c_i \xi_i)\,\mathrm{d}\mu$ holds if and only if the event on which
$\sigma \mapsto \sum_i c_i \xi_{\sigma(i)}(\omega)$ is non-constant has nonzero $\mu$-measure. -/
theorem IsExchangeable.integral_strictConvexOn_permAvgWeight_smul_sum_lt_iff
    {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {ξ : Ω → ι → E} {μ : Measure Ω} (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ)
    {s : Set E} {φ : E → ℝ} (hφ : StrictConvexOn ℝ s φ) (c : ι → ℝ)
    (hφ_meas : AEStronglyMeasurable (fun x : ι → E ↦ φ (∑ i : ι, c i • x i)) (Measure.map ξ μ))
    (hmem : ∀ᵐ ω ∂μ, ∀ σ : Equiv.Perm ι, (∑ i : ι, c i • ξ ω (σ i)) ∈ s)
    (hint_avg : Integrable (fun ω ↦ φ (permAvgWeight c • ∑ i : ι, ξ ω i)) μ)
    (hint : Integrable (fun ω ↦ φ (∑ i : ι, c i • ξ ω i)) μ) :
    ∫ ω, φ (permAvgWeight c • ∑ i : ι, ξ ω i) ∂μ < ∫ ω, φ (∑ i : ι, c i • ξ ω i) ∂μ ↔
      μ {ω | ∃ σ τ : Equiv.Perm ι,
        (∑ i : ι, c i • ξ ω (σ i)) ≠ ∑ i : ι, c i • ξ ω (τ i)} ≠ 0 := by
  classical
  let g : Ω → ℝ := fun ω ↦ (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ *
    ∑ σ : Equiv.Perm ι, φ (∑ i : ι, c i • ξ ω (σ i))
  let f : Ω → ℝ := fun ω ↦ φ (permAvgWeight c • ∑ i : ι, ξ ω i)
  obtain ⟨hint_g, h_int_g⟩ := integrable_and_integral_permAvg_eq
    (u := fun σ ω ↦ φ (∑ i : ι, c i • ξ ω (σ i))) (v := fun ω ↦ φ (∑ i : ι, c i • ξ ω i))
    (fun σ ↦ (hξ.integrable_comp_perm_iff hξ_meas hφ_meas σ).mpr hint)
    (fun σ ↦ hξ.integral_comp_perm_eq hξ_meas hφ_meas σ)
  have h_ae_le : f ≤ᵐ[μ] g := by
    filter_upwards [hmem] with ω hω
    simpa only [Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype] using
      hφ.convexOn.le_permAvg_map_sum_smul c (ξ ω) hω
  have h_le_int : ∫ ω, f ω ∂μ ≤ ∫ ω, g ω ∂μ := integral_mono_ae hint_avg hint_g h_ae_le
  have h_sub_nonneg : 0 ≤ᵐ[μ] fun ω ↦ g ω - f ω := h_ae_le.mono fun _ hω ↦ sub_nonneg.mpr hω
  have h_lhs_eq : (∫ ω, φ (permAvgWeight c • ∑ i : ι, ξ ω i) ∂μ) = ∫ ω, f ω ∂μ := rfl
  rw [← h_int_g, h_lhs_eq, lt_iff_le_and_ne, and_iff_right h_le_int, ne_comm, ← sub_ne_zero,
    ← integral_sub hint_g hint_avg, ne_eq,
    integral_eq_zero_iff_of_nonneg_ae h_sub_nonneg (hint_g.sub hint_avg),
    Filter.EventuallyEq, ae_iff]
  have h_set : {ω : Ω | ¬ (g ω - f ω = (0 : Ω → ℝ) ω)} =ᵐ[μ]
      {ω | ∃ σ τ : Equiv.Perm ι,
        (∑ i : ι, c i • ξ ω (σ i)) ≠ ∑ i : ι, c i • ξ ω (τ i)} := by
    filter_upwards [hmem] with ω hω
    dsimp only [Pi.zero_apply]
    have h_le_ω : f ω ≤ g ω := by
      simpa only [f, g, Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype] using
        hφ.convexOn.le_permAvg_map_sum_smul c (ξ ω) hω
    have h_lt_ω : f ω < g ω ↔
        ∃ σ τ : Equiv.Perm ι, (∑ i : ι, c i • ξ ω (σ i)) ≠ ∑ i : ι, c i • ξ ω (τ i) := by
      simpa only [f, g, Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype] using
        hφ.lt_permAvg_map_sum_smul_iff c (ξ ω) hω
    exact (sub_ne_zero.trans ne_comm).trans
      ((lt_iff_le_and_ne.trans (and_iff_right h_le_ω)).symm.trans h_lt_ω)
  rw [← ne_eq, measure_congr h_set]

end ExpectedConvexSymmetrization

section ShortfallMidpointExcessAndWitnesses

/-- Nonnegativity of the two-point midpoint excess for residual shortfall: for all
$d, u, v \in \mathbb{R}$,
$0 \le \frac{\max(d - u, 0) + \max(d - v, 0)}{2} - \max(d - \frac{u + v}{2}, 0)$. -/
theorem shortfallMidpointExcess_nonneg (d u v : ℝ) :
    0 ≤ (max (d - u) 0 + max (d - v) 0) / 2 - max (d - (u + v) / 2) 0 := by
  have h1 : d - (u + v) / 2 ≤ (max (d - u) 0 + max (d - v) 0) / 2 := by
    linarith [le_max_left (d - u) 0, le_max_left (d - v) 0]
  have h2 : (0 : ℝ) ≤ (max (d - u) 0 + max (d - v) 0) / 2 := by
    linarith [le_max_right (d - u) 0, le_max_right (d - v) 0]
  linarith [max_le h1 h2]

private lemma shortfallMidpointExcess_eq_of_lt {d u v : ℝ} (hu : u < d) (hv : d < v) :
    (max (d - u) 0 + max (d - v) 0) / 2 - max (d - (u + v) / 2) 0 =
      min |d - u| |d - v| / 2 := by
  rw [max_eq_left (by linarith : 0 ≤ d - u), max_eq_right (by linarith : d - v ≤ 0),
    abs_of_pos (by linarith : 0 < d - u), abs_sub_comm d v, abs_of_pos (by linarith : 0 < v - d)]
  rcases le_total (d - (u + v) / 2) 0 with hmid | hmid
  · rw [max_eq_right hmid, min_eq_left (by linarith)]; ring
  · rw [max_eq_left hmid, min_eq_right (by linarith)]; ring

/-- Exact two-point midpoint excess identity for residual shortfall: whenever
$\min(u, v) < d < \max(u, v)$,
$\frac{\max(d - u, 0) + \max(d - v, 0)}{2} - \max(d - \frac{u + v}{2}, 0) =
\frac{\min(\lvert d - u\rvert, \lvert d - v\rvert)}{2}$. -/
theorem shortfallMidpointExcess_eq_half_min_abs {d u v : ℝ} (hmin : min u v < d)
    (hmax : d < max u v) :
    (max (d - u) 0 + max (d - v) 0) / 2 - max (d - (u + v) / 2) 0 =
      min |d - u| |d - v| / 2 := by
  rcases le_total u v with huv | hvu
  · exact shortfallMidpointExcess_eq_of_lt
      (by rwa [min_eq_left huv] at hmin) (by rwa [max_eq_right huv] at hmax)
  · have h := shortfallMidpointExcess_eq_of_lt (u := v) (v := u)
      (by rwa [min_eq_right hvu] at hmin) (by rwa [max_eq_left hvu] at hmax)
    rw [add_comm (max (d - v) 0), add_comm v u, min_comm |d - v|] at h
    exact h

/-- Strict positivity of the two-point midpoint excess for residual shortfall whenever
$\min(u, v) < d < \max(u, v)$. -/
theorem shortfallMidpointExcess_pos {d u v : ℝ} (hmin : min u v < d) (hmax : d < max u v) :
    0 < (max (d - u) 0 + max (d - v) 0) / 2 - max (d - (u + v) / 2) 0 := by
  rw [shortfallMidpointExcess_eq_half_min_abs hmin hmax]
  rcases le_total u v with huv | hvu
  · have hu : u < d := by rwa [min_eq_left huv] at hmin
    have hv : d < v := by rwa [max_eq_right huv] at hmax
    exact half_pos (lt_min (abs_pos.mpr (by linarith)) (abs_pos.mpr (by linarith)))
  · have hv : v < d := by rwa [min_eq_right hvu] at hmin
    have hu : d < u := by rwa [max_eq_left hvu] at hmax
    exact half_pos (lt_min (abs_pos.mpr (by linarith)) (abs_pos.mpr (by linarith)))

private lemma isProbabilityMeasure_map_ulift_symm.{u} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (Measure.map (MeasurableEquiv.ulift : ULift.{u} α ≃ᵐ α).symm μ) where
  measure_univ := by
    rw [Measure.map_apply MeasurableEquiv.ulift.symm.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

private lemma isExchangeable_of_map_eq_id {Ω ι α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {f : Ω → ι → α} {μ : Measure Ω} {μ₀ : Measure (ι → α)} (hf : Measurable f)
    (hmap : Measure.map f μ = μ₀) (h₀ : IsExchangeable (id : (ι → α) → ι → α) μ₀) :
    IsExchangeable f μ := by
  rw [isExchangeable_iff]
  intro σ
  have h_perm : Measurable (fun (x : ι → α) j ↦ x (σ j)) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (σ j)
  have hcomp : (fun ω j ↦ f ω (σ j)) = (fun (x : ι → α) j ↦ x (σ j)) ∘ f := rfl
  rw [hcomp, ← Measure.map_map h_perm hf, hmap]
  have h_id := h₀.map_comp_perm σ
  rwa [Measure.map_id] at h_id

/-- Non-vacuity witness: in any universe, there exists a nontrivial probability space carrying an
exchangeable family $\xi : \Omega \to \mathrm{Fin}\,2 \to \mathbb{R}$ with distinct sample
coordinates and an independent non-constant common shock $\eta : \Omega \to \mathbb{R}$ whose
additive combination $\omega \mapsto (i \mapsto \xi_i(\omega) + \eta(\omega))$ is exchangeable. -/
theorem exists_isExchangeable_commonShock :
    ∃ (Ω : Type*) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (ξ : Ω → Fin 2 → ℝ) (η : Ω → ℝ)
      (_ : IsExchangeable ξ μ) (_ : IndepFun ξ η μ)
      (_ : ∃ ω : Ω, ξ ω 0 ≠ ξ ω 1) (_ : ∃ ω₁ ω₂ : Ω, η ω₁ ≠ η ω₂),
      IsExchangeable (fun ω i ↦ ξ ω i + η ω) μ := by
  let e : ULift (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) := MeasurableEquiv.ulift
  let ν₁ : Measure (ULift (Fin 2 → ℝ)) := Measure.map e.symm (unitCubeMeasure (Fin 2))
  have : IsProbabilityMeasure ν₁ := isProbabilityMeasure_map_ulift_symm (unitCubeMeasure (Fin 2))
  let μ₂ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ₂ :=
    ⟨by simp only [μ₂, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have hmap : Measure.map (e ∘ Prod.fst) (ν₁.prod μ₂) = unitCubeMeasure (Fin 2) := by
    rw [← Measure.map_map e.measurable measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul, e.map_map_symm]
  have h_exch_ξ := isExchangeable_of_map_eq_id (e.measurable.comp measurable_fst) hmap
    (isExchangeable_id_unitCubeMeasure (Fin 2))
  have h_indep : IndepFun (fun ω : ULift (Fin 2 → ℝ) × ℝ ↦ e ω.1) Prod.snd (ν₁.prod μ₂) :=
    indepFun_prod e.measurable measurable_id
  refine ⟨ULift (Fin 2 → ℝ) × ℝ, inferInstance, inferInstance, ν₁.prod μ₂, inferInstance,
    e ∘ Prod.fst, Prod.snd, h_exch_ξ, h_indep,
    ⟨(e.symm fun i ↦ (i : ℝ), 0), by simp [e.apply_symm_apply]⟩,
    ⟨(e.symm 0, 0), (e.symm 0, 1), by norm_num⟩,
    h_exch_ξ.add_commonShock (e.measurable.comp measurable_fst).aemeasurable
      measurable_snd.aemeasurable h_indep⟩

/-- Non-vacuity witness for strict convex permutation symmetrization of residual shortfall: in any
universe, there exists a nontrivial probability space over $\mathrm{Fin}\,2$ carrying an
exchangeable random vector $\xi$ and asymmetric weights $c$ with strictly smaller expected shortfall
at $\bar{c}$ than at $c$. -/
theorem exists_strict_symmetrization_shortfall :
    ∃ (Ω : Type*) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (ξ : Ω → Fin 2 → ℝ) (_ : IsExchangeable ξ μ)
      (c : Fin 2 → ℝ) (d : ℝ),
      ∫ ω, max (d - permAvgWeight c * ∑ i : Fin 2, ξ ω i) 0 ∂μ <
        ∫ ω, max (d - ∑ i : Fin 2, c i * ξ ω i) 0 ∂μ := by
  let x₀ : Fin 2 → ℝ := ![0, 2]
  let x₁ : Fin 2 → ℝ := ![2, 0]
  let μ₀ : Measure (Fin 2 → ℝ) :=
    (2⁻¹ : ENNReal) • Measure.dirac x₀ + (2⁻¹ : ENNReal) • Measure.dirac x₁
  have h_prob₀ : IsProbabilityMeasure μ₀ :=
    ⟨by simp only [μ₀, add_apply, smul_apply, Measure.dirac_apply, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one, ENNReal.inv_two_add_inv_two]⟩
  have hξ_exch₀ : IsExchangeable (id : (Fin 2 → ℝ) → Fin 2 → ℝ) μ₀ := by
    rw [isExchangeable_iff]
    intro σ
    dsimp only [id]; rw [Measure.map_id]
    have hm_σ : Measurable (fun (ω : Fin 2 → ℝ) j ↦ ω (σ j)) :=
      measurable_comp_perm measurable_id σ
    rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with hσ0 | hσ0
    · have hσ1 : σ 1 = 1 := (Fin.exists_fin_two.mp ⟨σ 1, rfl⟩).resolve_left fun h1 ↦
        absurd (σ.injective (h1.trans hσ0.symm)) (by norm_num)
      have h_eq : (fun (ω : Fin 2 → ℝ) j ↦ ω (σ j)) = id := by
        ext ω j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, id_eq, hσ0, hσ1]
      rw [h_eq, Measure.map_id]
    · have hσ1 : σ 1 = 0 := (Fin.exists_fin_two.mp ⟨σ 1, rfl⟩).resolve_right fun h1 ↦
        absurd (σ.injective (h1.trans hσ0.symm)) (by norm_num)
      have hx₀ : (fun j ↦ x₀ (σ j)) = x₁ := by ext j; fin_cases j <;> simp [x₀, x₁, hσ0, hσ1]
      have hx₁ : (fun j ↦ x₁ (σ j)) = x₀ := by ext j; fin_cases j <;> simp [x₀, x₁, hσ0, hσ1]
      ext s hs; classical
      rw [Measure.map_apply hm_σ hs]; dsimp only [μ₀]
      simp only [add_apply, smul_apply, Measure.dirac_apply' _ (hs.preimage hm_σ),
        Measure.dirac_apply' _ hs, Set.mem_preimage, Set.indicator_apply, Pi.one_apply, hx₀, hx₁]
      exact add_comm _ _
  let e : ULift (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) := MeasurableEquiv.ulift
  let μ : Measure (ULift (Fin 2 → ℝ)) := Measure.map e.symm μ₀
  have h_prob : IsProbabilityMeasure μ := isProbabilityMeasure_map_ulift_symm μ₀
  have hξ_exch : IsExchangeable (e : ULift (Fin 2 → ℝ) → Fin 2 → ℝ) μ :=
    isExchangeable_of_map_eq_id e.measurable e.map_map_symm hξ_exch₀
  let c : Fin 2 → ℝ := ![1, 0]
  refine ⟨ULift (Fin 2 → ℝ), inferInstance, inferInstance, μ, h_prob, e, hξ_exch, c, 1, ?_⟩
  have hc_avg : permAvgWeight c = 1 / 2 := by
    rw [permAvgWeight_def]; simp [Fin.sum_univ_two, c]
  have h_int : ∀ {f : (Fin 2 → ℝ) → ℝ}, Continuous f →
      ∫ ω, f (e ω) ∂μ = (1 / 2 : ℝ) * f x₀ + (1 / 2 : ℝ) * f x₁ := fun hf ↦ by
    rw [← integral_map e.measurable.aemeasurable hf.stronglyMeasurable.aestronglyMeasurable,
      e.map_map_symm]
    have h_ne_top : (2⁻¹ : ENNReal) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
    rw [integral_add_measure ((integrable_dirac (by norm_num)).smul_measure h_ne_top)
      ((integrable_dirac (by norm_num)).smul_measure h_ne_top),
      integral_smul_measure, integral_smul_measure,
      integral_dirac' _ x₀ hf.stronglyMeasurable, integral_dirac' _ x₁ hf.stronglyMeasurable]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, one_div]
  rw [h_int (f := fun x ↦ max (1 - permAvgWeight c * ∑ i : Fin 2, x i) 0) (by fun_prop),
    h_int (f := fun x ↦ max (1 - ∑ i : Fin 2, c i * x i) 0) (by fun_prop), hc_avg]
  simp [x₀, x₁, c, Fin.sum_univ_two]

end ShortfallMidpointExcessAndWitnesses

end ProbabilityTheory
