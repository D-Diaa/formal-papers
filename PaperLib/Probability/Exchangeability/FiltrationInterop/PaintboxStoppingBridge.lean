module

public import PaperLib.Probability.Exchangeability.Paintbox
public import PaperLib.Probability.Exchangeability.Partition
public import PaperLib.Probability.Exchangeability.ProductKernel
public import PaperLib.Probability.Exchangeability.Randomization
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Exchangeability.Basic
public import TauCeti.Probability.Exchangeability.Arrays.AldousHoover.Basic
public import TauCeti.Probability.Process.Filtration.Natural
public import TauCeti.Probability.Process.Filtration.RightCont
public import TauCeti.Probability.Process.Stopping

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Exchangeability.MixedIID.Implications

/-!
# Cross-Stack Exchangeability, Paintbox Kernel Mixtures, Covariance Bounds, and Stopping Bridges

This module provides an interoperability layer connecting four themes across probability theory
under standard Lean axioms:

1. **Conditionally i.i.d. product-kernel mixtures and cross-stack exchangeability**: bridging
   regular conditional distributions of infinite product Markov kernels
   (`ProbabilityTheory.IsRegularCondDist` with `ProbabilityTheory.Kernel.infinitePi`) and
   kernel-mixture path laws (`MeasureTheory.Measure.bind`) across
   `ProbabilityTheory.IsExchangeable`, `TauCeti.Probability.Exchangeable`,
   `TauCeti.Probability.FullyExchangeable`, and `TauCeti.Probability.Contractable`, together with
   a five-way `List.TFAE` equivalence (`isExchangeable_tfae_crossStack`).
2. **Latent block and Kingman paintbox projections of product-kernel mixtures**: proving that
   any coordinatewise measurable sequence admitting an infinite product regular conditional
   distribution induces an exchangeable random partition (`IsExchangeablePartition`)
   invariant under all permutations of $\mathbb{N}$ via `ProbabilityTheory.latentBlockSetoid` and
   `ProbabilityTheory.paintboxPartition`, and transferring almost-sure decreasing-rearrangement
   block frequencies (`TauCeti.decreasingRearrangement`) from conditional factor laws.
3. **Exchangeable subsampling covariance identity and correlation bounds**: working directly with
   Mathlib's `ProbabilityTheory.variance` (`Var[X; μ]`) and `ProbabilityTheory.covariance`
   (`cov[X, Y; μ]`), establishing the exact variance-of-sum identity and finite-$N$ lower bound
   $-\mathrm{Var}(X_0)/(N - 1) \le \mathrm{Cov}(X_0, X_1)$ for $N \ge 2$
   (`exchangeable_subsampling_covariance_identity` and its observable-composition form
   `exchangeable_subsampling_covariance_comp_identity`), and deducing nonnegativity of
   covariances for infinitely extendable exchangeable sequences
   (`infinite_exchangeable_covariance_nonneg` and `infinite_exchangeable_covariance_comp_nonneg`).
4. **Natural and right-continuous filtration stopping-time bridges**: establishing monotonicity of
   stopped $\sigma$-algebras (`MeasureTheory.IsStoppingTime.measurableSpace`) along filtrations and
   their right-continuations (`MeasureTheory.Filtration.rightCont`), discrete-time $\mathbb{N}$
   idempotence of right-continuous natural filtrations, and deterministic drift invariance
   (`naturalFiltration_add_deterministic_stopping_bridge`).
5. **Non-vacuity and sharpness witnesses**: a Gaussian location-mixture witness demonstrating
   jointly positive conditional exchangeability, paintbox partition exchangeability, and strictly
   positive pairwise covariance; a two-point uniform `Bool` anti-correlated witness attaining the
   sharp finite-$N$ bound $-1$; and a negative witness distinguishing non-exchangeable sequences by
   distinct marginal expectations.

## Main declarations (in `ProbabilityTheory.ExchangeabilityInterop`)

- `IsExchangeable.contractable`, `conditionallyIID_productKernel_isExchangeable`,
  `isExchangeable_of_bind_infinitePi`, `isExchangeable_tfae_crossStack`
- `latentBlockSetoid_of_regularCondDist_infinitePi`,
  `paintbox_induces_exchangeablePartition_bridge`,
  `ae_decreasingRearrangement_paintboxPartition_of_regularCondDist_uniform_Ico`
- `exchangeable_subsampling_covariance_identity`,
  `exchangeable_subsampling_covariance_comp_identity`,
  `infinite_exchangeable_covariance_nonneg`,
  `infinite_exchangeable_covariance_comp_nonneg`
- `isStoppingTime_measurableSpace_mono_filtration`,
  `rightContFiltration_hitting_stopping_bridge`,
  `naturalFiltration_nat_rightCont`,
  `naturalFiltration_add_deterministic_stopping_bridge`
- `exists_conditionallyIID_productKernel_exchangeable_witness`,
  `exists_finite_exchangeable_strictly_neg_covariance`,
  `exists_not_isExchangeable_of_distinct_means`
-/

public section

noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ProbabilityTheory.ExchangeabilityInterop

/-! ### Section 1: Conditionally i.i.d. product-kernel mixtures and cross-stack exchangeability -/

section CrossStackExchangeability

variable {Ω S : Type*} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [mS : MeasurableSpace S]

/-- Any `ProbabilityTheory.IsExchangeable` sequence on $\mathbb{N}$ with measurable coordinates is
contractable in the sense of `TauCeti.Probability.Contractable`. -/
theorem IsExchangeable.contractable {P : Measure Ω} {X : ℕ → Ω → S}
    (hX : ∀ n, Measurable (X n)) (hexch : IsExchangeable (fun ω n ↦ X n ω) P) :
    TauCeti.Probability.Contractable P X := by
  intro m k hk
  obtain ⟨π, _, hπ⟩ := exists_mem_finitary_extending_injection hk.injective
  have hproj : Measurable fun (x : ℕ → S) (i : Fin m) ↦ x i.val :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  have hcomp_k : (fun ω (i : Fin m) ↦ X (k i) ω) =
      (fun (x : ℕ → S) (i : Fin m) ↦ x i.val) ∘ (fun ω n ↦ X (π n) ω) := by
    ext ω i
    simp [hπ i]
  have hcomp_id : (fun ω (i : Fin m) ↦ X i.val ω) =
      (fun (x : ℕ → S) (i : Fin m) ↦ x i.val) ∘ (fun ω n ↦ X n ω) := rfl
  rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
    TauCeti.Probability.blockLaw_def, hcomp_k, hcomp_id,
    ← Measure.map_map hproj (Measurable.of_eval fun n ↦ hX (π n)),
    ← Measure.map_map hproj (Measurable.of_eval hX), isExchangeable_iff.mp hexch π]

/-- If the infinite product Markov kernel $\kappa^{\otimes \mathbb{N}}$ is a regular conditional
distribution of $\omega \mapsto (n \mapsto X_n(\omega))$ given a sub-$\sigma$-algebra
$\mathcal{G} \le m_\Omega$ on a probability space $(\Omega, P)$, then $X$ satisfies all four
symmetry notions across `PaperLib` and `TauCeti`: `ProbabilityTheory.IsExchangeable`,
`TauCeti.Probability.Exchangeable`, `TauCeti.Probability.FullyExchangeable`, and
`TauCeti.Probability.Contractable`. -/
theorem conditionallyIID_productKernel_isExchangeable
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (h𝒢 : 𝒢 ≤ mΩ) (hX : ∀ n, Measurable (X n))
    (κ : Kernel[𝒢, mS] Ω S) (hκ : @IsMarkovKernel Ω S 𝒢 mS κ)
    (hrcd : IsRegularCondDist 𝒢 (fun ω n ↦ X n ω) (@Kernel.infinitePi Ω S 𝒢 mS ℕ κ hκ) P) :
    IsExchangeable (fun ω n ↦ X n ω) P ∧
      TauCeti.Probability.Exchangeable P X ∧
      TauCeti.Probability.FullyExchangeable P X ∧
      TauCeti.Probability.Contractable P X := by
  have hmix : TauCeti.Probability.MixedIID P X := hrcd.mixedIID_of_infinitePi h𝒢 hX κ hκ
  have hexch : IsExchangeable (fun ω n ↦ X n ω) P := isExchangeable_of_mixedIID hmix
  exact ⟨hexch, hmix.exchangeable, isExchangeable_iff_fullyExchangeable.mp hexch, hmix.contractable⟩

/-- If the path law of a coordinatewise measurable sequence $X : \mathbb{N} \to \Omega \to S$
under $P$ equals the kernel mixture $P.\mathrm{bind}\,(\kappa^{\otimes \mathbb{N}})$ for a Markov
kernel $\kappa$, then $X$ is exchangeable across `ProbabilityTheory.IsExchangeable`,
`TauCeti.Probability.Exchangeable`, and `TauCeti.Probability.FullyExchangeable`. -/
theorem isExchangeable_of_bind_infinitePi
    {X : ℕ → Ω → S} {P : Measure Ω}
    (hX : ∀ n, Measurable (X n)) (κ : Kernel Ω S) [IsMarkovKernel κ]
    (hmap : P.map (fun ω n ↦ X n ω) = P.bind (Kernel.infinitePi ℕ κ)) :
    IsExchangeable (fun ω n ↦ X n ω) P ∧
      TauCeti.Probability.Exchangeable P X ∧
      TauCeti.Probability.FullyExchangeable P X := by
  have hmix : TauCeti.Probability.MixedIID P X := mixedIID_of_map_eq_bind_infinitePi hX κ hmap
  have hexch : IsExchangeable (fun ω n ↦ X n ω) P := by
    refine isExchangeable_iff.mpr fun σ ↦ ?_
    have hperm_meas : Measurable (fun (x : ℕ → S) (n : ℕ) ↦ x (σ n)) :=
      Measurable.of_eval fun n ↦ measurable_pi_apply (σ n)
    have hcomp : (fun ω n ↦ X (σ n) ω) =
        (fun (x : ℕ → S) (n : ℕ) ↦ x (σ n)) ∘ (fun ω n ↦ X n ω) := rfl
    rw [hcomp, ← Measure.map_map hperm_meas (Measurable.of_eval hX), hmap,
      Measure.map_bind (Kernel.aemeasurable (Kernel.infinitePi ℕ κ)) hperm_meas.aemeasurable]
    congr 1
    ext ω : 1
    rw [Kernel.infinitePi_apply]
    have hpi : (fun (x : ℕ → S) (n : ℕ) ↦ x (σ n)) =
        (MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ S) σ.symm : (ℕ → S) → (ℕ → S)) := by
      ext x n
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [hpi]
    simpa using Measure.infinitePi_map_piCongrLeft (μ := fun _ : ℕ ↦ κ ω) σ.symm
  exact ⟨hexch, hmix.exchangeable, isExchangeable_iff_fullyExchangeable.mp hexch⟩

/-- Five-way cross-stack `List.TFAE` equivalence for coordinatewise measurable sequences
$X : \mathbb{N} \to \Omega \to S$ on a probability space $(\Omega, P)$, uniting
`ProbabilityTheory.IsExchangeable`, `TauCeti.Probability.Exchangeable`,
`TauCeti.Probability.FullyExchangeable`, finitary permutation invariance, and finite-prefix
permutation invariance. -/
theorem isExchangeable_tfae_crossStack
    {X : ℕ → Ω → S} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ n, Measurable (X n)) :
    List.TFAE [
      IsExchangeable (fun ω n ↦ X n ω) P,
      TauCeti.Probability.Exchangeable P X,
      TauCeti.Probability.FullyExchangeable P X,
      ∀ π ∈ Equiv.Perm.finitary ℕ,
        P.map (fun ω n ↦ X (π n) ω) = P.map (fun ω n ↦ X n ω),
      ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
        P.map (fun ω (i : Fin n) ↦ X (σ i) ω) = P.map (fun ω (i : Fin n) ↦ X i ω)] := by
  have ht := isExchangeable_tfae (P := P) hX
  tfae_have 1 ↔ 2 := isExchangeable_iff_exchangeable fun n ↦ (hX n).aemeasurable
  tfae_have 1 ↔ 3 := isExchangeable_iff_fullyExchangeable
  tfae_have 1 ↔ 4 := ht.out 1 2
  tfae_have 1 ↔ 5 := ht.out 1 4
  tfae_finish

end CrossStackExchangeability

/-! ### Section 2: Kingman paintbox and latent block projections of product-kernel mixtures -/

section PaintboxAndLatentBlockBridge

private lemma measurable_natInitialDensity_latentVertexSet
    {𝒮 : Type*} [MeasurableSpace 𝒮] {S : Set 𝒮} (hS : MeasurableSet S) (n : ℕ) :
    Measurable (fun x : ℕ → 𝒮 ↦ natInitialDensity {j : ℕ | x j ∈ S} n) := by
  have heq : (fun x : ℕ → 𝒮 ↦ natInitialDensity {j : ℕ | x j ∈ S} n) =
      fun x : ℕ → 𝒮 ↦ (∑ k ∈ Finset.range n, S.indicator (1 : 𝒮 → ℝ) (x k)) / (n : ℝ) := by
    ext x
    rw [natInitialDensity_def, ← latentVertexSet_def S (fun k (y : ℕ → 𝒮) ↦ y k) x,
      cast_natInitialCount_latentVertexSet]
  rw [heq]
  refine (Finset.measurable_sum (Finset.range n) fun k _ ↦ ?_).div_const (n : ℝ)
  exact (measurable_const.indicator hS).comp (measurable_pi_apply k)

private lemma measurableSet_forall_hasAsymptoticDensity_latentVertexSet
    {𝒮 : Type*} [MeasurableSpace 𝒮] {S : ℕ → Set 𝒮} (hS : ∀ i : ℕ, MeasurableSet (S i))
    (p : ℕ → ℝ) :
    MeasurableSet {x : ℕ → 𝒮 | ∀ i : ℕ, HasAsymptoticDensity {j : ℕ | x j ∈ S i} (p i)} := by
  have heq : {x : ℕ → 𝒮 | ∀ i : ℕ, HasAsymptoticDensity {j : ℕ | x j ∈ S i} (p i)} =
      ⋂ i : ℕ, {x : ℕ → 𝒮 | Tendsto (fun n ↦ natInitialDensity {j : ℕ | x j ∈ S i} n)
        atTop (𝓝 (p i))} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, hasAsymptoticDensity_iff]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_tendsto (𝓝 (p i))
      (fun n ↦ measurable_natInitialDensity_latentVertexSet (hS i) n)

private lemma ae_forall_hasAsymptoticDensity_of_regularCondDist_infinitePi
    {Ω 𝒮 : Type*} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [m𝒮 : MeasurableSpace 𝒮]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → 𝒮} (h𝒢 : 𝒢 ≤ mΩ) (hX : ∀ n, Measurable (X n))
    (κ : Kernel[𝒢, m𝒮] Ω 𝒮) (hκ : @IsMarkovKernel Ω 𝒮 𝒢 m𝒮 κ)
    (hrcd : IsRegularCondDist 𝒢 (fun ω n ↦ X n ω) (@Kernel.infinitePi Ω 𝒮 𝒢 m𝒮 ℕ κ hκ) P)
    {S : ℕ → Set 𝒮} (hS : ∀ i : ℕ, MeasurableSet (S i))
    {p : ℕ → ℝ} (hκp : ∀ᵐ ω ∂P, ∀ i : ℕ, (κ ω).real (S i) = p i) :
    ∀ᵐ ω ∂P, ∀ i : ℕ, HasAsymptoticDensity {j : ℕ | X j ω ∈ S i} (p i) := by
  let D : Set (ℕ → 𝒮) := {x : ℕ → 𝒮 | ∀ i : ℕ, HasAsymptoticDensity {j : ℕ | x j ∈ S i} (p i)}
  have hD : MeasurableSet D := measurableSet_forall_hasAsymptoticDensity_latentVertexSet hS p
  have hmX : Measurable (fun ω n ↦ X n ω) := Measurable.of_eval hX
  have hnull_cond : ∀ᵐ ω ∂P, (@Kernel.infinitePi Ω 𝒮 𝒢 m𝒮 ℕ κ hκ ω).real Dᶜ = 0 := by
    filter_upwards [hκp] with ω hω
    have hprob : IsProbabilityMeasure (κ ω) :=
      @IsMarkovKernel.isProbabilityMeasure Ω 𝒮 𝒢 m𝒮 κ hκ ω
    let μω : Measure (ℕ → 𝒮) := Measure.infinitePi (fun _ : ℕ ↦ κ ω)
    have hindep : Pairwise (fun i j ↦ IndepFun (fun x : ℕ → 𝒮 ↦ x i) (fun x : ℕ → 𝒮 ↦ x j) μω) :=
      fun _ _ hij ↦
        (iIndepFun_infinitePi (P := fun _ : ℕ ↦ κ ω) fun _ ↦ measurable_id).indepFun hij
    have hident : ∀ i : ℕ,
        IdentDistrib (fun x : ℕ → 𝒮 ↦ x i) (fun x : ℕ → 𝒮 ↦ x 0) μω μω := fun i ↦
      { aemeasurable_fst := (measurable_pi_apply i).aemeasurable
        aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
        map_eq := by
          rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ κ ω) i).map_eq,
            (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ κ ω) 0).map_eq] }
    have hX₀ : ∀ i : ℕ, μω.real ((fun x : ℕ → 𝒮 ↦ x 0) ⁻¹' S i) = p i := fun i ↦ by
      have hmap0 : Measure.map (fun x : ℕ → 𝒮 ↦ x 0) μω = κ ω :=
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ κ ω) 0).map_eq
      have hpre : (Measure.map (fun x : ℕ → 𝒮 ↦ x 0) μω).real (S i) =
          μω.real ((fun x : ℕ → 𝒮 ↦ x 0) ⁻¹' S i) := by
        rw [Measure.real_def, Measure.real_def, Measure.map_apply (measurable_pi_apply 0) (hS i)]
      rw [← hpre, hmap0, hω i]
    have hae := ae_forall_hasAsymptoticDensity_latentVertexSet (μ := μω) hS hindep hident
    have hae_mem : ∀ᵐ x ∂μω, x ∈ D := by
      filter_upwards [hae] with x hx
      intro i
      simpa only [latentVertexSet_def, hX₀ i] using hx i
    have hcompl0 : μω Dᶜ = 0 := ae_iff.mp hae_mem
    rw [@Kernel.infinitePi_apply Ω 𝒮 𝒢 m𝒮 ℕ κ hκ ω]
    simpa [Measure.real_def, μω] using congr_arg ENNReal.toReal hcompl0
  have hint_eq :
      (∫ ω, (@Kernel.infinitePi Ω 𝒮 𝒢 m𝒮 ℕ κ hκ ω).real Dᶜ ∂P) =
        ∫ ω, (P⟦(fun ω n ↦ X n ω) ⁻¹' Dᶜ | 𝒢⟧) ω ∂P :=
    integral_congr_ae (hrcd.2 Dᶜ hD.compl)
  rw [integral_condExp h𝒢] at hint_eq
  have hlhs : (∫ ω, (@Kernel.infinitePi Ω 𝒮 𝒢 m𝒮 ℕ κ hκ ω).real Dᶜ ∂P) = 0 :=
    integral_eq_zero_of_ae hnull_cond
  have hrhs : (∫ ω, ((fun ω n ↦ X n ω) ⁻¹' Dᶜ).indicator (fun _ ↦ (1 : ℝ)) ω ∂P) =
      P.real ((fun ω n ↦ X n ω) ⁻¹' Dᶜ) := by
    rw [integral_indicator (hmX hD.compl), setIntegral_const, smul_eq_mul, mul_one]
  rw [hlhs, hrhs] at hint_eq
  have hmeas0 : P ((fun ω n ↦ X n ω) ⁻¹' Dᶜ) = 0 := by
    have hfin : P ((fun ω n ↦ X n ω) ⁻¹' Dᶜ) ≠ ⊤ := measure_ne_top P _
    exact (measureReal_eq_zero_iff hfin).mp hint_eq.symm
  exact ae_iff.mpr hmeas0

/-- **Latent block partition bridge for infinite product regular conditional distributions**: if
$X : \mathbb{N} \to \Omega \to \mathcal{S}$ has measurable coordinates and admits an infinite
product regular conditional distribution $\kappa^{\otimes \mathbb{N}}$ given
$\mathcal{G} \le m_\Omega$ on a probability space $(\Omega, P)$, then for any measurable family
$S : \mathbb{N} \to \mathrm{Set}\,\mathcal{S}$:
1. $\omega \mapsto \Pi_S(j \mapsto X_j(\omega))$ is an exchangeable random partition under $P$;
2. its law is invariant under *all* permutations $\sigma \in \mathrm{Perm}(\mathbb{N})$;
3. whenever $S$ is pairwise disjoint, $p \in \mathcal{A}$, and $P$-almost surely
   $\kappa(\omega)_{\mathbb{R}}(S_i) = p_i$ for all $i \in \mathbb{N}$, $P$-almost surely
   $\beta(\Pi_S(j \mapsto X_j(\omega)))^\downarrow = p^\downarrow$. -/
theorem latentBlockSetoid_of_regularCondDist_infinitePi
    {Ω 𝒮 : Type*} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [m𝒮 : MeasurableSpace 𝒮]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → 𝒮} (h𝒢 : 𝒢 ≤ mΩ) (hX : ∀ n, Measurable (X n))
    (κ : Kernel[𝒢, m𝒮] Ω 𝒮) (hκ : @IsMarkovKernel Ω 𝒮 𝒢 m𝒮 κ)
    (hrcd : IsRegularCondDist 𝒢 (fun ω n ↦ X n ω) (@Kernel.infinitePi Ω 𝒮 𝒢 m𝒮 ℕ κ hκ) P)
    {S : ℕ → Set 𝒮} (hS : ∀ i : ℕ, MeasurableSet (S i)) :
    IsExchangeablePartition P (fun ω ↦ latentBlockSetoid S (fun j ↦ X j ω)) ∧
      (∀ σ : Equiv.Perm ℕ,
        Measure.map (permSetoid σ ∘ fun ω ↦ latentBlockSetoid S (fun j ↦ X j ω)) P =
          Measure.map (fun ω ↦ latentBlockSetoid S (fun j ↦ X j ω)) P) ∧
      (∀ {p : ℕ → ℝ}, Pairwise (Function.onFun Disjoint S) → IsSubProbWeightSeq p →
        (∀ᵐ ω ∂P, ∀ i : ℕ, (κ ω).real (S i) = p i) →
        ∀ᵐ ω ∂P,
          TauCeti.decreasingRearrangement
            (blockAsymptoticDensity (latentBlockSetoid S (fun j ↦ X j ω))) =
            TauCeti.decreasingRearrangement p) := by
  have hexch : IsExchangeable (fun ω n ↦ X n ω) P :=
    hrcd.isExchangeable_of_infinitePi h𝒢 hX κ hκ
  have hpart : IsExchangeablePartition P (fun ω ↦ latentBlockSetoid S (fun j ↦ X j ω)) :=
    isExchangeablePartition_latentBlockSetoid hX (fun σ _ ↦ isExchangeable_iff.mp hexch σ) hS
  have hmeas_part : Measurable (fun ω ↦ latentBlockSetoid S (fun j ↦ X j ω)) :=
    (measurable_latentBlockSetoid hS).comp (Measurable.of_eval hX)
  have hperm : ∀ σ : Equiv.Perm ℕ,
      Measure.map (permSetoid σ ∘ fun ω ↦ latentBlockSetoid S (fun j ↦ X j ω)) P =
        Measure.map (fun ω ↦ latentBlockSetoid S (fun j ↦ X j ω)) P :=
    (isExchangeablePartition_iff_forall_perm hmeas_part).mp hpart
  refine ⟨hpart, hperm, fun {p} hdisj hp hκp ↦ ?_⟩
  filter_upwards [ae_forall_hasAsymptoticDensity_of_regularCondDist_infinitePi
    h𝒢 hX κ hκ hrcd hS hκp] with ω hω
  exact decreasingRearrangement_blockAsymptoticDensity_latentBlockSetoid hdisj hp hω

/-- **Kingman paintbox bridge for infinite product regular conditional distributions**: for a
coordinatewise measurable real sequence $U : \mathbb{N} \to \Omega \to \mathbb{R}$ admitting an
infinite product regular conditional distribution $\kappa^{\otimes \mathbb{N}}$ given
$\mathcal{G} \le m_\Omega$ on $(\Omega, P)$ and any $p : \mathbb{N} \to \mathbb{R}$:
1. `paintboxPartition p U` is an exchangeable random partition under $P$;
2. its law is invariant under all permutations $\sigma \in \mathrm{Perm}(\mathbb{N})$;
3. whenever $p \in \mathcal{A}$ and $P$-almost surely $\kappa(\omega)_{\mathbb{R}}(I_i(p)) = p_i$
   for all $i \in \mathbb{N}$, $P$-almost surely
   $\beta(\Pi_{p, U}(\omega))^\downarrow = p^\downarrow$. -/
theorem paintbox_induces_exchangeablePartition_bridge
    {Ω : Type*} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → ℝ} (h𝒢 : 𝒢 ≤ mΩ) (hU : ∀ n, Measurable (U n))
    (κ : Kernel[𝒢, inferInstance] Ω ℝ) (hκ : @IsMarkovKernel Ω ℝ 𝒢 inferInstance κ)
    (hrcd : IsRegularCondDist 𝒢 (fun ω n ↦ U n ω) (@Kernel.infinitePi Ω ℝ 𝒢 inferInstance ℕ κ hκ) P)
    (p : ℕ → ℝ) :
    IsExchangeablePartition P (paintboxPartition p U) ∧
      (∀ σ : Equiv.Perm ℕ,
        Measure.map (permSetoid σ ∘ paintboxPartition p U) P =
          Measure.map (paintboxPartition p U) P) ∧
      (IsSubProbWeightSeq p →
        (∀ᵐ ω ∂P, ∀ i : ℕ, (κ ω).real (paintboxInterval p i) = p i) →
        ∀ᵐ ω ∂P,
          TauCeti.decreasingRearrangement (blockAsymptoticDensity (paintboxPartition p U ω)) =
            TauCeti.decreasingRearrangement p) := by
  have hbase := latentBlockSetoid_of_regularCondDist_infinitePi h𝒢 hU κ hκ hrcd
    (measurableSet_paintboxInterval p)
  have hpart_eq : paintboxPartition p U =
      fun ω ↦ latentBlockSetoid (paintboxInterval p) (fun j ↦ U j ω) := rfl
  rw [hpart_eq]
  exact ⟨hbase.1, hbase.2.1, fun hp hκp ↦
    hbase.2.2 (pairwise_disjoint_paintboxInterval hp) hp hκp⟩

/-- Specialization of `paintbox_induces_exchangeablePartition_bridge` when the conditional factor
kernel $\kappa(\omega)$ is almost surely the uniform distribution $\mathrm{vol}|_{[0, 1)}$ and
$p \in \mathcal{A}^\downarrow$ is nonincreasing: $P$-almost surely
$\beta(\Pi_{p, U}(\omega))^\downarrow = p$. -/
theorem ae_decreasingRearrangement_paintboxPartition_of_regularCondDist_uniform_Ico
    {Ω : Type*} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → ℝ} (h𝒢 : 𝒢 ≤ mΩ) (hU : ∀ n, Measurable (U n))
    (κ : Kernel[𝒢, inferInstance] Ω ℝ) (hκ : @IsMarkovKernel Ω ℝ 𝒢 inferInstance κ)
    (hrcd : IsRegularCondDist 𝒢 (fun ω n ↦ U n ω) (@Kernel.infinitePi Ω ℝ 𝒢 inferInstance ℕ κ hκ) P)
    (hκ_unif : ∀ᵐ ω ∂P, κ ω = volume.restrict (Set.Ico 0 1))
    {p : ℕ → ℝ} (hp : IsDecreasingWeightSeq p) :
    ∀ᵐ ω ∂P,
      TauCeti.decreasingRearrangement (blockAsymptoticDensity (paintboxPartition p U ω)) = p := by
  have hκp : ∀ᵐ ω ∂P, ∀ i : ℕ, (κ ω).real (paintboxInterval p i) = p i := by
    filter_upwards [hκ_unif] with ω hω i
    rw [hω, volume_restrict_Ico_real_paintboxInterval hp.isSubProbWeightSeq i]
  filter_upwards [(paintbox_induces_exchangeablePartition_bridge h𝒢 hU κ hκ hrcd p).2.2
    hp.isSubProbWeightSeq hκp] with ω hω
  rwa [hp.decreasingRearrangement_eq_self] at hω

end PaintboxAndLatentBlockBridge

/-! ### Section 3: Exchangeable subsampling covariance identity and correlation bounds -/

section SubsamplingCovariance

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma exists_perm_pair_eq {N : ℕ} {i₁ j₁ i₂ j₂ : Fin N}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    ∃ σ : Equiv.Perm (Fin N), σ i₂ = i₁ ∧ σ j₂ = j₁ := by
  let τ₁ : Equiv.Perm (Fin N) := Equiv.swap i₂ i₁
  have hτ₁_i₂ : τ₁ i₂ = i₁ := Equiv.swap_apply_left i₂ i₁
  have hτ₁_j₂_ne : τ₁ j₂ ≠ i₁ := by
    rw [← hτ₁_i₂]
    exact τ₁.injective.ne h₂.symm
  let τ₂ : Equiv.Perm (Fin N) := Equiv.swap (τ₁ j₂) j₁
  refine ⟨τ₁.trans τ₂, ?_, ?_⟩
  · simp only [Equiv.trans_apply, hτ₁_i₂]
    exact Equiv.swap_apply_of_ne_of_ne hτ₁_j₂_ne.symm h₁
  · simp only [Equiv.trans_apply]
    exact Equiv.swap_apply_left (τ₁ j₂) j₁

private lemma isExchangeable_comp_measurable {ι S T : Type*} [Countable ι]
    [MeasurableSpace S] [MeasurableSpace T]
    {μ : Measure Ω} {X : ι → Ω → S}
    (hexch : IsExchangeable (fun ω i ↦ X i ω) μ)
    (hX : ∀ i, AEMeasurable (X i) μ)
    {f : S → T} (hf : Measurable f) :
    IsExchangeable (fun ω i ↦ (f ∘ X i) ω) μ := by
  refine isExchangeable_iff.mpr fun σ ↦ ?_
  let F : (ι → S) → (ι → T) := fun x i ↦ f (x i)
  have hF : Measurable F := Measurable.of_eval fun i ↦ hf.comp (measurable_pi_apply i)
  have hmσ : AEMeasurable (fun ω i ↦ X (σ i) ω) μ :=
    aemeasurable_pi_iff.mpr fun i ↦ hX (σ i)
  have hm : AEMeasurable (fun ω i ↦ X i ω) μ := aemeasurable_pi_iff.mpr hX
  have hc₁ : (fun ω i ↦ (f ∘ X (σ i)) ω) = F ∘ (fun ω i ↦ X (σ i) ω) := rfl
  have hc₂ : (fun ω i ↦ (f ∘ X i) ω) = F ∘ (fun ω i ↦ X i ω) := rfl
  rw [hc₁, hc₂, ← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hmσ,
    ← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hm, isExchangeable_iff.mp hexch σ]

private lemma map_coord_eq_of_isExchangeable {N : ℕ} {μ : Measure Ω}
    {X : Fin N → Ω → ℝ} (hexch : IsExchangeable (fun ω i ↦ X i ω) μ)
    (hX : ∀ i, AEMeasurable (X i) μ) (i j : Fin N) :
    μ.map (X i) = μ.map (X j) := by
  have hperm := isExchangeable_iff.mp hexch (Equiv.swap j i)
  have hcomp₁ : X i = (Function.eval j : (Fin N → ℝ) → ℝ) ∘ (fun ω k ↦ X (Equiv.swap j i k) ω) := by
    ext ω
    simp
  have hcomp₂ : X j = (Function.eval j : (Fin N → ℝ) → ℝ) ∘ (fun ω k ↦ X k ω) := rfl
  have hm₁ : AEMeasurable (fun ω k ↦ X (Equiv.swap j i k) ω) μ :=
    aemeasurable_pi_iff.mpr fun k ↦ hX (Equiv.swap j i k)
  have hm₂ : AEMeasurable (fun ω k ↦ X k ω) μ := aemeasurable_pi_iff.mpr hX
  rw [hcomp₁, hcomp₂,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply j).aemeasurable hm₁,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply j).aemeasurable hm₂, hperm]

private lemma map_pair_eq_of_isExchangeable {N : ℕ} {μ : Measure Ω}
    {X : Fin N → Ω → ℝ} (hexch : IsExchangeable (fun ω i ↦ X i ω) μ)
    (hX : ∀ i, AEMeasurable (X i) μ) {i₁ j₁ i₂ j₂ : Fin N}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    μ.map (fun ω ↦ (X i₁ ω, X j₁ ω)) = μ.map (fun ω ↦ (X i₂ ω, X j₂ ω)) := by
  obtain ⟨σ, hσi, hσj⟩ := exists_perm_pair_eq h₁ h₂
  have hperm := isExchangeable_iff.mp hexch σ
  let proj : (Fin N → ℝ) → ℝ × ℝ := fun x ↦ (x i₂, x j₂)
  have hproj : Measurable proj := (measurable_pi_apply i₂).prodMk (measurable_pi_apply j₂)
  have hcomp₁ : (fun ω ↦ (X i₁ ω, X j₁ ω)) = proj ∘ (fun ω k ↦ X (σ k) ω) := by
    ext ω <;> simp [proj, hσi, hσj]
  have hcomp₂ : (fun ω ↦ (X i₂ ω, X j₂ ω)) = proj ∘ (fun ω k ↦ X k ω) := rfl
  have hm₁ : AEMeasurable (fun ω k ↦ X (σ k) ω) μ :=
    aemeasurable_pi_iff.mpr fun k ↦ hX (σ k)
  have hm₂ : AEMeasurable (fun ω k ↦ X k ω) μ := aemeasurable_pi_iff.mpr hX
  rw [hcomp₁, hcomp₂, ← AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable hm₁,
    ← AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable hm₂, hperm]

/-- **Exchangeable subsampling covariance identity and finite-$N$ negative-correlation lower
bound**: for a probability space $(\Omega, \mu)$, $N \ge 2$, and a finitely exchangeable
square-integrable family $X : \mathrm{Fin}\,N \to \Omega \to \mathbb{R}$:
1. all coordinates share the same expectation;
2. all coordinates share the same variance $\mathrm{Var}_\mu(X_i)$;
3. all distinct ordered pairs $(i_1, j_1)$ and $(i_2, j_2)$ share the same covariance
   $\mathrm{Cov}_\mu(X_{i_1}, X_{j_1}) = \mathrm{Cov}_\mu(X_{i_2}, X_{j_2})$;
4. $\mathrm{Var}_\mu(\sum_{i=0}^{N-1} X_i) = N\,\mathrm{Var}_\mu(X_0)
   + N(N - 1)\,\mathrm{Cov}_\mu(X_0, X_1)$;
5. $-\mathrm{Var}_\mu(X_0)/(N - 1) \le \mathrm{Cov}_\mu(X_0, X_1)$. -/
theorem exchangeable_subsampling_covariance_identity
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (hN : 2 ≤ N)
    {X : Fin N → Ω → ℝ} (hexch : IsExchangeable (fun ω i ↦ X i ω) μ)
    (hX : ∀ i, MemLp (X i) 2 μ) :
    (∀ i j, ∫ ω, X i ω ∂μ = ∫ ω, X j ω ∂μ) ∧
      (∀ i j, Var[X i; μ] = Var[X j; μ]) ∧
      (∀ i₁ j₁ i₂ j₂, i₁ ≠ j₁ → i₂ ≠ j₂ →
        cov[X i₁, X j₁; μ] = cov[X i₂, X j₂; μ]) ∧
      Var[fun ω ↦ ∑ i : Fin N, X i ω; μ] =
        (N : ℝ) * Var[X ⟨0, by omega⟩; μ] +
          (N : ℝ) * ((N : ℝ) - 1) * cov[X ⟨0, by omega⟩, X ⟨1, by omega⟩; μ] ∧
      -Var[X ⟨0, by omega⟩; μ] / ((N : ℝ) - 1) ≤
        cov[X ⟨0, by omega⟩, X ⟨1, by omega⟩; μ] := by
  have hXaem : ∀ i, AEMeasurable (X i) μ := fun i ↦ (hX i).aemeasurable
  have hmean : ∀ i j, ∫ ω, X i ω ∂μ = ∫ ω, X j ω ∂μ := fun i j ↦ by
    have hi : ∫ ω, X i ω ∂μ = ∫ x, x ∂(μ.map (X i)) :=
      (integral_map (hXaem i) aestronglyMeasurable_id).symm
    have hj : ∫ ω, X j ω ∂μ = ∫ x, x ∂(μ.map (X j)) :=
      (integral_map (hXaem j) aestronglyMeasurable_id).symm
    rw [hi, hj, map_coord_eq_of_isExchangeable hexch hXaem i j]
  have hvar : ∀ i j, Var[X i; μ] = Var[X j; μ] := fun i j ↦ by
    have hi : Var[X i; μ] = Var[id; μ.map (X i)] :=
      (variance_map aemeasurable_id (hXaem i)).symm
    have hj : Var[X j; μ] = Var[id; μ.map (X j)] :=
      (variance_map aemeasurable_id (hXaem j)).symm
    rw [hi, hj, map_coord_eq_of_isExchangeable hexch hXaem i j]
  have hcov : ∀ i₁ j₁ i₂ j₂, i₁ ≠ j₁ → i₂ ≠ j₂ →
      cov[X i₁, X j₁; μ] = cov[X i₂, X j₂; μ] := fun i₁ j₁ i₂ j₂ h₁ h₂ ↦ by
    have hae₁ : AEMeasurable (fun ω ↦ (X i₁ ω, X j₁ ω)) μ := (hXaem i₁).prodMk (hXaem j₁)
    have hae₂ : AEMeasurable (fun ω ↦ (X i₂ ω, X j₂ ω)) μ := (hXaem i₂).prodMk (hXaem j₂)
    have h1 : cov[X i₁, X j₁; μ] =
        cov[Prod.fst, Prod.snd; μ.map (fun ω ↦ (X i₁ ω, X j₁ ω))] :=
      (covariance_map continuous_fst.aestronglyMeasurable continuous_snd.aestronglyMeasurable
        hae₁).symm
    have h2 : cov[X i₂, X j₂; μ] =
        cov[Prod.fst, Prod.snd; μ.map (fun ω ↦ (X i₂ ω, X j₂ ω))] :=
      (covariance_map continuous_fst.aestronglyMeasurable continuous_snd.aestronglyMeasurable
        hae₂).symm
    rw [h1, h2, map_pair_eq_of_isExchangeable hexch hXaem h₁ h₂]
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by
    intro h
    have : (0 : ℕ) = 1 := congr_arg Fin.val h
    omega
  have hsum_eq :
      Var[fun ω ↦ ∑ i : Fin N, X i ω; μ] =
        (N : ℝ) * Var[X i₀; μ] +
          (N : ℝ) * ((N : ℝ) - 1) * cov[X i₀, X i₁; μ] := by
    rw [variance_fun_sum hX]
    have hinner : ∀ i : Fin N,
        ∑ j : Fin N, cov[X i, X j; μ] =
          Var[X i₀; μ] + ((N : ℝ) - 1) * cov[X i₀, X i₁; μ] := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        covariance_self (hXaem i), hvar i i₀]
      have herase : ∑ j ∈ Finset.univ.erase i, cov[X i, X j; μ] =
          ((N : ℝ) - 1) * cov[X i₀, X i₁; μ] := by
        have hconst : ∀ j ∈ Finset.univ.erase i,
            cov[X i, X j; μ] = cov[X i₀, X i₁; μ] := fun j hj ↦
          hcov i j i₀ i₁ (Finset.ne_of_mem_erase hj).symm h01
        rw [Finset.sum_congr rfl hconst, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      rw [herase]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hbound : -Var[X i₀; μ] / ((N : ℝ) - 1) ≤ cov[X i₀, X i₁; μ] := by
    have hnonneg : 0 ≤ Var[fun ω ↦ ∑ i : Fin N, X i ω; μ] := variance_nonneg _ μ
    rw [hsum_eq] at hnonneg
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    rw [div_le_iff₀ hNm1_pos]
    nlinarith
  exact ⟨hmean, hvar, hcov, hsum_eq, hbound⟩

/-- Observable-composition form of `exchangeable_subsampling_covariance_identity` for an
exchangeable family $X : \mathrm{Fin}\,N \to \Omega \to S$ and a measurable observable
$f : S \to \mathbb{R}$ with $f \circ X_i \in L^2(\mu)$. -/
theorem exchangeable_subsampling_covariance_comp_identity
    {S : Type*} [MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (hN : 2 ≤ N)
    {X : Fin N → Ω → S} (hexch : IsExchangeable (fun ω i ↦ X i ω) μ)
    (hX : ∀ i, AEMeasurable (X i) μ)
    {f : S → ℝ} (hf : Measurable f) (hfX : ∀ i, MemLp (f ∘ X i) 2 μ) :
    (∀ i j, ∫ ω, (f ∘ X i) ω ∂μ = ∫ ω, (f ∘ X j) ω ∂μ) ∧
      (∀ i j, Var[f ∘ X i; μ] = Var[f ∘ X j; μ]) ∧
      (∀ i₁ j₁ i₂ j₂, i₁ ≠ j₁ → i₂ ≠ j₂ →
        cov[f ∘ X i₁, f ∘ X j₁; μ] = cov[f ∘ X i₂, f ∘ X j₂; μ]) ∧
      Var[fun ω ↦ ∑ i : Fin N, (f ∘ X i) ω; μ] =
        (N : ℝ) * Var[f ∘ X ⟨0, by omega⟩; μ] +
          (N : ℝ) * ((N : ℝ) - 1) *
            cov[f ∘ X ⟨0, by omega⟩, f ∘ X ⟨1, by omega⟩; μ] ∧
      -Var[f ∘ X ⟨0, by omega⟩; μ] / ((N : ℝ) - 1) ≤
        cov[f ∘ X ⟨0, by omega⟩, f ∘ X ⟨1, by omega⟩; μ] :=
  exchangeable_subsampling_covariance_identity hN
    (isExchangeable_comp_measurable hexch hX hf) hfX

/-- **Nonnegativity of covariances for infinitely extendable exchangeable sequences**: if
$X : \mathbb{N} \to \Omega \to \mathbb{R}$ is exchangeable (`IsExchangeable (fun ω n ↦ X n ω) μ`)
and square-integrable on a probability space $(\Omega, \mu)$, then
$0 \le \mathrm{Cov}_\mu(X_i, X_j)$ for all $i, j \in \mathbb{N}$. -/
theorem infinite_exchangeable_covariance_nonneg
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hexch : IsExchangeable (fun ω n ↦ X n ω) μ) (hX : ∀ n, MemLp (X n) 2 μ)
    (i j : ℕ) :
    0 ≤ cov[X i, X j; μ] := by
  by_cases hij : i = j
  · subst hij
    rw [covariance_self (hX i).aemeasurable]
    exact variance_nonneg (X i) μ
  · have hXaem : AEMeasurable (fun ω n ↦ X n ω) μ :=
      aemeasurable_pi_iff.mpr fun n ↦ (hX n).aemeasurable
    have hexch_fin : ∀ (M : ℕ), IsExchangeable (fun ω (k : Fin M) ↦ X k.val ω) μ := fun M ↦
      hexch.comp_embedding hXaem ⟨Fin.val, Fin.val_injective⟩
    have hcov01 : cov[X i, X j; μ] = cov[X 0, X 1; μ] := by
      let N := max i j + 2
      have h2 : 2 ≤ N := by omega
      have id := exchangeable_subsampling_covariance_identity h2 (hexch_fin N) (fun k ↦ hX k.val)
      have hiN : i < N := by omega
      have hjN : j < N := by omega
      have hne : (⟨i, hiN⟩ : Fin N) ≠ ⟨j, hjN⟩ := by
        intro h
        exact hij (congr_arg Fin.val h)
      have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by
        intro h
        have : (0 : ℕ) = 1 := congr_arg Fin.val h
        omega
      exact id.2.2.1 ⟨i, hiN⟩ ⟨j, hjN⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ hne h01
    rw [hcov01]
    by_contra hlt
    push Not at hlt
    have hneg : 0 < -cov[X 0, X 1; μ] := neg_pos.mpr hlt
    obtain ⟨M, hM⟩ := exists_nat_gt (Var[X 0; μ] / (-cov[X 0, X 1; μ]) + 2)
    have hM2 : 2 ≤ M := by
      have hv : 0 ≤ Var[X 0; μ] := variance_nonneg (X 0) μ
      have hdiv : 0 ≤ Var[X 0; μ] / (-cov[X 0, X 1; μ]) := div_nonneg hv hneg.le
      have : (2 : ℝ) < (M : ℝ) := by linarith
      exact_mod_cast this.le
    have idM := exchangeable_subsampling_covariance_identity hM2 (hexch_fin M) (fun k ↦ hX k.val)
    have hlow : -Var[X 0; μ] / ((M : ℝ) - 1) ≤ cov[X 0, X 1; μ] := idM.2.2.2.2
    have hMm1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      linarith
    have h1 : Var[X 0; μ] / (-cov[X 0, X 1; μ]) < (M : ℝ) - 1 := by linarith
    have h2 : Var[X 0; μ] < ((M : ℝ) - 1) * (-cov[X 0, X 1; μ]) :=
      (div_lt_iff₀ hneg).mp h1
    have h3 : -Var[X 0; μ] ≤ cov[X 0, X 1; μ] * ((M : ℝ) - 1) :=
      (div_le_iff₀ hMm1_pos).mp hlow
    linarith

/-- Observable-composition corollary of `infinite_exchangeable_covariance_nonneg`: for any
exchangeable sequence $X : \mathbb{N} \to \Omega \to S$ and measurable observable
$f : S \to \mathbb{R}$ with $f \circ X_n \in L^2(\mu)$,
$0 \le \mathrm{Cov}_\mu(f \circ X_i, f \circ X_j)$ for all $i, j \in \mathbb{N}$. -/
theorem infinite_exchangeable_covariance_comp_nonneg
    {S : Type*} [MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → S} (hexch : IsExchangeable (fun ω n ↦ X n ω) μ)
    (hX : ∀ n, AEMeasurable (X n) μ)
    {f : S → ℝ} (hf : Measurable f) (hfX : ∀ n, MemLp (f ∘ X n) 2 μ)
    (i j : ℕ) :
    0 ≤ cov[f ∘ X i, f ∘ X j; μ] :=
  infinite_exchangeable_covariance_nonneg (isExchangeable_comp_measurable hexch hX hf) hfX i j

end SubsamplingCovariance

/-! ### Section 4: Natural and right-continuous filtration stopping-time bridges -/

section FiltrationStoppingBridge

/-- Monotonicity of stopped $\sigma$-algebras (`MeasureTheory.IsStoppingTime.measurableSpace`)
with respect to inclusion of filtrations $\mathcal{F} \le \mathcal{G}$. -/
theorem isStoppingTime_measurableSpace_mono_filtration
    {ι Ω : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω}
    {ℱ 𝒢 : Filtration ι mΩ} {τ : Ω → WithTop ι}
    (hτ : IsStoppingTime ℱ τ) (hFG : ℱ ≤ 𝒢) :
    hτ.measurableSpace ≤ (hτ.mono_filtration hFG).measurableSpace := by
  intro s hs
  refine ⟨(iSup_mono hFG) s hs.1, fun i ↦ ?_⟩
  exact hFG i _ (hs.2 i)

/-- **Right-continuous filtration and stopping-time bridge**: for any filtration $\mathcal{F}$
indexed by a partial order $\iota$ and any $\mathcal{F}$-stopping time $\tau$:
1. $\tau$ is an $\mathcal{F}_+$-stopping time (`IsStoppingTime ℱ.rightCont τ`);
2. $\mathcal{F}_\tau \le (\mathcal{F}_+)_\tau$;
3. $\mathcal{F}_+(s) \le \mathcal{F}(t)$ for all $s < t$;
4. $\mathcal{F}_\tau \le \mathcal{G}_\tau$ whenever $\mathcal{F} \le \mathcal{G}$;
5. for any $\mathcal{F}$-adapted process $X : \iota \to \Omega \to \beta$ into a metrizable Borel
   space, $\mathcal{F}^X \le \mathcal{F}$, and whenever $\tau$ is an $\mathcal{F}^X$-stopping time,
   $\mathcal{F}^X_\tau \le \mathcal{F}_\tau \le (\mathcal{F}_+)_\tau$. -/
theorem rightContFiltration_hitting_stopping_bridge
    {ι Ω : Type*} [PartialOrder ι] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ι mΩ) {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) :
    IsStoppingTime ℱ.rightCont τ ∧
      hτ.measurableSpace ≤ (hτ.mono_filtration ℱ.le_rightCont).measurableSpace ∧
      (∀ {s t : ι}, s < t → ℱ.rightCont s ≤ ℱ t) ∧
      (∀ {𝒢 : Filtration ι mΩ} (hFG : ℱ ≤ 𝒢),
        hτ.measurableSpace ≤ (hτ.mono_filtration hFG).measurableSpace) ∧
      (∀ {β : Type*} [TopologicalSpace β] [TopologicalSpace.MetrizableSpace β]
        [MeasurableSpace β] [BorelSpace β]
        (X : ι → Ω → β) (hu : ∀ i, StronglyMeasurable (X i)),
        Adapted ℱ X →
          Filtration.natural X hu ≤ ℱ ∧
            ∀ (hτ_nat : IsStoppingTime (Filtration.natural X hu) τ),
              hτ_nat.measurableSpace ≤ hτ.measurableSpace ∧
                hτ.measurableSpace ≤ (hτ.mono_filtration ℱ.le_rightCont).measurableSpace) := by
  have hrc_stop : IsStoppingTime ℱ.rightCont τ := hτ.mono_filtration ℱ.le_rightCont
  have hrc_ms : hτ.measurableSpace ≤ hrc_stop.measurableSpace :=
    isStoppingTime_measurableSpace_mono_filtration hτ ℱ.le_rightCont
  refine ⟨hrc_stop, hrc_ms, fun hst ↦ ℱ.rightCont_le_of_lt hst,
    fun hFG ↦ isStoppingTime_measurableSpace_mono_filtration hτ hFG, ?_⟩
  intro β _ _ _ _ X hu hadapt
  have hnat_le : Filtration.natural X hu ≤ ℱ :=
    (Filtration.natural_le_iff X hu ℱ).mpr hadapt
  refine ⟨hnat_le, fun hτ_nat ↦ ?_⟩
  have hnat_ms : hτ_nat.measurableSpace ≤ hτ.measurableSpace :=
    isStoppingTime_measurableSpace_mono_filtration hτ_nat hnat_le
  exact ⟨hnat_ms, hrc_ms⟩

/-- In discrete time $\mathbb{N}$, the right-continuation of the natural filtration of any
strongly measurable process coincides with the natural filtration itself, and induces the same
stopped $\sigma$-algebra for every stopping time. -/
theorem naturalFiltration_nat_rightCont
    {Ω β : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace β] [TopologicalSpace.MetrizableSpace β]
    [MeasurableSpace β] [BorelSpace β]
    (Y : ℕ → Ω → β) (hY : ∀ n, StronglyMeasurable (Y n)) :
    (Filtration.natural Y hY).rightCont = Filtration.natural Y hY ∧
      ∀ {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime (Filtration.natural Y hY) τ),
        (hτ.mono_filtration (Filtration.natural Y hY).le_rightCont).measurableSpace =
          hτ.measurableSpace := by
  refine ⟨Filtration.rightCont_eq_self (Filtration.natural Y hY), fun hτ ↦ ?_⟩
  refine le_antisymm ?_
    (isStoppingTime_measurableSpace_mono_filtration hτ (Filtration.natural Y hY).le_rightCont)
  intro s hs
  refine ⟨?_, fun i ↦ ?_⟩
  · have hsup : (⨆ t, (Filtration.natural Y hY).rightCont t) = ⨆ t, Filtration.natural Y hY t := by
      rw [Filtration.rightCont_eq_self]
    exact hsup ▸ hs.1
  · have hi : (Filtration.natural Y hY).rightCont i = Filtration.natural Y hY i := by
      rw [Filtration.rightCont_eq_self]
    exact hi ▸ hs.2 i

/-- **Deterministic drift invariance for natural filtrations and stopping times**: adding a
deterministic function $d : \iota \to \mathbb{R}$ to a real process $W$ preserves its natural
filtration, its right-continuation (over any partial order $\iota$), the stopping-time property,
and the stopped $\sigma$-algebra. -/
theorem naturalFiltration_add_deterministic_stopping_bridge
    {ι Ω : Type*} [PartialOrder ι] {mΩ : MeasurableSpace Ω}
    (W : ι → Ω → ℝ) (hW : ∀ i, StronglyMeasurable (W i)) (d : ι → ℝ) :
    Filtration.natural (fun i ω ↦ W i ω + d i) (fun i ↦ (hW i).add_const (d i)) =
        Filtration.natural W hW ∧
      (Filtration.natural (fun i ω ↦ W i ω + d i)
          (fun i ↦ (hW i).add_const (d i))).rightCont =
        (Filtration.natural W hW).rightCont ∧
      ∀ {τ : Ω → WithTop ι} (hτ : IsStoppingTime (Filtration.natural W hW) τ),
        ∃ hτ' : IsStoppingTime
            (Filtration.natural (fun i ω ↦ W i ω + d i) (fun i ↦ (hW i).add_const (d i))) τ,
          hτ'.measurableSpace = hτ.measurableSpace := by
  have hnat_eq :
      Filtration.natural (fun i ω ↦ W i ω + d i) (fun i ↦ (hW i).add_const (d i)) =
        Filtration.natural W hW :=
    Filtration.natural_add_deterministic W hW d
  refine ⟨hnat_eq, by rw [hnat_eq], fun {τ} hτ ↦ ?_⟩
  have hτ' : IsStoppingTime
      (Filtration.natural (fun i ω ↦ W i ω + d i) (fun i ↦ (hW i).add_const (d i))) τ :=
    hτ.mono_filtration (le_of_eq hnat_eq.symm)
  refine ⟨hτ', le_antisymm ?_
    (isStoppingTime_measurableSpace_mono_filtration hτ (le_of_eq hnat_eq.symm))⟩
  exact isStoppingTime_measurableSpace_mono_filtration hτ' (le_of_eq hnat_eq)

end FiltrationStoppingBridge

/-! ### Section 5: Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def gaussianLocKernel : Kernel ℝ ℝ where
  toFun θ := gaussianReal θ 1
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun θ : ℝ ↦ gaussianReal θ 1 s) =
        fun θ : ℝ ↦ (gaussianReal 0 1) (Prod.mk θ ⁻¹' ((fun p : ℝ × ℝ ↦ p.2 + p.1) ⁻¹' s)) := by
      ext θ
      have hmap : gaussianReal θ 1 = (gaussianReal 0 1).map (· + θ) := by
        rw [gaussianReal_map_add_const, zero_add]
      rw [hmap, Measure.map_apply (measurable_add_const θ) hs]
      rfl
    rw [heq]
    exact measurable_measure_prodMk_left ((measurable_snd.add measurable_fst) hs)

private lemma gaussianLocKernel_apply (θ : ℝ) : gaussianLocKernel θ = gaussianReal θ 1 := rfl

private instance instIsMarkovKernelGaussianLocKernel : IsMarkovKernel gaussianLocKernel :=
  ⟨fun θ ↦ by
    rw [gaussianLocKernel_apply]
    infer_instance⟩

private lemma integral_eval_infinitePi_gaussianReal (θ : ℝ) (n : ℕ) :
    ∫ x : ℕ → ℝ, x n ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal θ 1) = θ := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal θ 1) n
  have h : ∫ x : ℕ → ℝ, id (x n) ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal θ 1) =
      ∫ y : ℝ, id y ∂((Measure.infinitePi fun _ : ℕ ↦ gaussianReal θ 1).map (Function.eval n)) :=
    (integral_map (measurable_pi_apply (X := fun _ : ℕ ↦ ℝ) n).aemeasurable
      aestronglyMeasurable_id).symm
  change ∫ x : ℕ → ℝ, id (x n) ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal θ 1) = θ
  rw [h, hmp.map_eq]
  exact integral_id_gaussianReal

private lemma integrable_eval_infinitePi_gaussianReal (θ : ℝ) (n : ℕ) :
    Integrable (fun x : ℕ → ℝ ↦ x n) (Measure.infinitePi fun _ : ℕ ↦ gaussianReal θ 1) := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal θ 1) n
  exact hmp.integrable_comp_of_integrable ((memLp_id_gaussianReal 1).integrable le_rfl)

private lemma integral_norm_eval_infinitePi_gaussianReal_le (θ : ℝ) (n : ℕ) :
    ∫ x : ℕ → ℝ, ‖x n‖ ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal θ 1) ≤
      ∫ y : ℝ, ‖y‖ ∂(gaussianReal 0 1) + |θ| := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal θ 1) n
  have h : ∫ x : ℕ → ℝ, ‖x n‖ ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal θ 1) =
      ∫ y : ℝ, ‖y‖ ∂((Measure.infinitePi fun _ : ℕ ↦ gaussianReal θ 1).map (Function.eval n)) :=
    (integral_map (measurable_pi_apply n).aemeasurable continuous_norm.aestronglyMeasurable).symm
  have hmap : gaussianReal θ 1 = (gaussianReal 0 1).map (· + θ) := by
    rw [gaussianReal_map_add_const, zero_add]
  rw [h, hmp.map_eq, hmap,
    integral_map (measurable_add_const θ).aemeasurable continuous_norm.aestronglyMeasurable]
  have hle : (fun y : ℝ ↦ ‖y + θ‖) ≤ fun y : ℝ ↦ ‖y‖ + |θ| := fun y ↦ by
    simpa [Real.norm_eq_abs] using norm_add_le y θ
  have hint_lhs : Integrable (fun y : ℝ ↦ ‖y + θ‖) (gaussianReal 0 1) :=
    (((memLp_id_gaussianReal 1).integrable le_rfl).add (integrable_const θ)).norm
  calc
    ∫ y : ℝ, ‖y + θ‖ ∂(gaussianReal 0 1)
      ≤ ∫ y : ℝ, (‖y‖ + |θ|) ∂(gaussianReal 0 1) :=
        integral_mono hint_lhs
          (((memLp_id_gaussianReal 1).integrable le_rfl).norm.add (integrable_const |θ|)) hle
    _ = (∫ y : ℝ, ‖y‖ ∂(gaussianReal 0 1)) + ∫ _ : ℝ, |θ| ∂(gaussianReal 0 1) :=
        integral_add ((memLp_id_gaussianReal 1).integrable le_rfl).norm (integrable_const |θ|)
    _ = ∫ y : ℝ, ‖y‖ ∂(gaussianReal 0 1) + |θ| := by
        simp

private lemma integral_mul_eval_infinitePi_gaussianReal (θ : ℝ) :
    ∫ x : ℕ → ℝ, x 0 * x 1 ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal θ 1) = θ * θ := by
  have hindep : IndepFun (fun x : ℕ → ℝ ↦ x 0) (fun x : ℕ → ℝ ↦ x 1)
      (Measure.infinitePi fun _ : ℕ ↦ gaussianReal θ 1) :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal θ 1) fun _ ↦ measurable_id).indepFun
      (by decide : (0 : ℕ) ≠ 1)
  rw [IndepFun.integral_fun_mul_eq_mul_integral hindep
      (integrable_eval_infinitePi_gaussianReal θ 0).aestronglyMeasurable
      (integrable_eval_infinitePi_gaussianReal θ 1).aestronglyMeasurable,
    integral_eval_infinitePi_gaussianReal θ 0, integral_eval_infinitePi_gaussianReal θ 1]

private lemma integrable_compProd_coord (n : ℕ) :
    Integrable (fun ω : ℝ × (ℕ → ℝ) ↦ ω.2 n)
      ((gaussianReal 0 1) ⊗ₘ Kernel.infinitePi ℕ gaussianLocKernel) := by
  have hm : Measurable (fun ω : ℝ × (ℕ → ℝ) ↦ ω.2 n) :=
    (measurable_pi_apply n).comp measurable_snd
  rw [Measure.integrable_compProd_iff hm.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun θ ↦ ?_, ?_⟩
  · rw [Kernel.infinitePi_apply]
    exact integrable_eval_infinitePi_gaussianReal θ n
  · have hsm : StronglyMeasurable
        (fun θ : ℝ ↦ ∫ x : ℕ → ℝ, ‖x n‖ ∂(Kernel.infinitePi ℕ gaussianLocKernel θ)) :=
      (hm.norm.stronglyMeasurable).integral_kernel_prod_right
    have hbound : ∀ θ : ℝ,
        ‖∫ x : ℕ → ℝ, ‖x n‖ ∂(Kernel.infinitePi ℕ gaussianLocKernel θ)‖ ≤
          (∫ y : ℝ, ‖y‖ ∂(gaussianReal 0 1)) + ‖θ‖ := fun θ ↦ by
      rw [Kernel.infinitePi_apply, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        Real.norm_eq_abs]
      exact integral_norm_eval_infinitePi_gaussianReal_le θ n
    exact ((integrable_const (∫ y : ℝ, ‖y‖ ∂(gaussianReal 0 1))).add
      ((memLp_id_gaussianReal 1).integrable le_rfl).norm).mono'
      hsm.aestronglyMeasurable (Filter.Eventually.of_forall hbound)

private lemma integrable_compProd_coord_mul :
    Integrable (fun ω : ℝ × (ℕ → ℝ) ↦ ω.2 0 * ω.2 1)
      ((gaussianReal 0 1) ⊗ₘ Kernel.infinitePi ℕ gaussianLocKernel) := by
  have hm : Measurable (fun ω : ℝ × (ℕ → ℝ) ↦ ω.2 0 * ω.2 1) :=
    ((measurable_pi_apply 0).comp measurable_snd).mul ((measurable_pi_apply 1).comp measurable_snd)
  rw [Measure.integrable_compProd_iff hm.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun θ ↦ ?_, ?_⟩
  · rw [Kernel.infinitePi_apply]
    have hindep : IndepFun (fun x : ℕ → ℝ ↦ x 0) (fun x : ℕ → ℝ ↦ x 1)
        (Measure.infinitePi fun _ : ℕ ↦ gaussianReal θ 1) :=
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal θ 1) fun _ ↦ measurable_id).indepFun
        (by decide : (0 : ℕ) ≠ 1)
    exact IndepFun.integrable_mul hindep
      (integrable_eval_infinitePi_gaussianReal θ 0) (integrable_eval_infinitePi_gaussianReal θ 1)
  · have hsm : StronglyMeasurable
        (fun θ : ℝ ↦ ∫ x : ℕ → ℝ, ‖x 0 * x 1‖ ∂(Kernel.infinitePi ℕ gaussianLocKernel θ)) :=
      (hm.norm.stronglyMeasurable).integral_kernel_prod_right
    have hbound : ∀ θ : ℝ,
        ‖∫ x : ℕ → ℝ, ‖x 0 * x 1‖ ∂(Kernel.infinitePi ℕ gaussianLocKernel θ)‖ ≤
          (∫ y : ℝ, ‖y‖ ∂(gaussianReal 0 1) + |θ|) *
            (∫ y : ℝ, ‖y‖ ∂(gaussianReal 0 1) + |θ|) := by
      intro θ
      rw [Kernel.infinitePi_apply, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      change ∫ x : ℕ → ℝ, ‖x 0 * x 1‖ ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal θ 1) ≤ _
      have hindep : IndepFun (fun x : ℕ → ℝ ↦ ‖x 0‖) (fun x : ℕ → ℝ ↦ ‖x 1‖)
          (Measure.infinitePi fun _ : ℕ ↦ gaussianReal θ 1) :=
        ((iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal θ 1) fun _ ↦ measurable_id).indepFun
          (by decide : (0 : ℕ) ≠ 1)).comp measurable_norm measurable_norm
      have hmul_int :
          ∫ x : ℕ → ℝ, ‖x 0 * x 1‖ ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal θ 1) =
            (∫ x : ℕ → ℝ, ‖x 0‖ ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal θ 1)) *
              (∫ x : ℕ → ℝ, ‖x 1‖ ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal θ 1)) := by
        simp_rw [norm_mul]
        exact IndepFun.integral_fun_mul_eq_mul_integral hindep
          (integrable_eval_infinitePi_gaussianReal θ 0).norm.aestronglyMeasurable
          (integrable_eval_infinitePi_gaussianReal θ 1).norm.aestronglyMeasurable
      rw [hmul_int]
      exact mul_le_mul (integral_norm_eval_infinitePi_gaussianReal_le θ 0)
        (integral_norm_eval_infinitePi_gaussianReal_le θ 1)
        (integral_nonneg fun _ ↦ norm_nonneg _)
        (add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (abs_nonneg θ))
    let C := ∫ y : ℝ, ‖y‖ ∂(gaussianReal 0 1)
    have hsq_int : Integrable (fun θ : ℝ ↦ (C + |θ|) * (C + |θ|)) (gaussianReal 0 1) := by
      have hid2 : Integrable (fun θ : ℝ ↦ θ ^ 2) (gaussianReal 0 1) :=
        (memLp_id_gaussianReal 2).integrable_sq
      have hid1 : Integrable (fun θ : ℝ ↦ |θ|) (gaussianReal 0 1) :=
        ((memLp_id_gaussianReal 1).integrable le_rfl).norm
      have hexp : (fun θ : ℝ ↦ (C + |θ|) * (C + |θ|)) =
          fun θ : ℝ ↦ C * C + (2 * C) * |θ| + θ ^ 2 := by
        ext θ
        have : |θ| * |θ| = θ ^ 2 := by rw [← sq, sq_abs]
        linarith
      rw [hexp]
      exact ((integrable_const _).add (hid1.const_mul _)).add hid2
    exact hsq_int.mono' hsm.aestronglyMeasurable (Filter.Eventually.of_forall hbound)

/-- **Gaussian location-mixture witness**: on $\mathbb{R} \times \mathbb{R}^{\mathbb{N}}$
under $P = \mathcal{N}(0, 1) \otimes_m (\theta \mapsto \mathcal{N}(\theta, 1)^{\otimes
\mathbb{N}})$, the coordinate process $X_n(\theta, x) = x_n$ is exchangeable, induces an
exchangeable dyadic paintbox random partition, has strictly positive off-diagonal covariance
$\mathrm{Cov}_P(X_0, X_1) = 1 > 0$, and admits $\kappa(\theta, x)^{\otimes \mathbb{N}}$ (with
$\kappa(\theta, x) = \mathcal{N}(\theta, 1)$) as a regular conditional distribution given
$\sigma(\mathrm{fst})$. -/
theorem exists_conditionallyIID_productKernel_exchangeable_witness :
    ∃ (P : Measure (ℝ × (ℕ → ℝ))) (_ : IsProbabilityMeasure P)
      (X : ℕ → ℝ × (ℕ → ℝ) → ℝ),
      (∀ n, Measurable (X n)) ∧
      IsExchangeable (fun ω n ↦ X n ω) P ∧
      IsExchangeablePartition P (paintboxPartition (fun n ↦ (1 / 2 : ℝ) ^ (n + 1)) X) ∧
      0 < cov[X 0, X 1; P] ∧
      ∃ (𝒢 : MeasurableSpace (ℝ × (ℕ → ℝ))) (_ : 𝒢 ≤ Prod.instMeasurableSpace)
        (κ : Kernel[𝒢, inferInstance] (ℝ × (ℕ → ℝ)) ℝ)
        (hκ : @IsMarkovKernel (ℝ × (ℕ → ℝ)) ℝ 𝒢 inferInstance κ),
        @IsRegularCondDist _ _ 𝒢 Prod.instMeasurableSpace _ (fun ω n ↦ X n ω)
          (@Kernel.infinitePi _ ℝ 𝒢 inferInstance ℕ κ hκ) P := by
  let P : Measure (ℝ × (ℕ → ℝ)) := (gaussianReal 0 1) ⊗ₘ Kernel.infinitePi ℕ gaussianLocKernel
  have h𝒢 : MeasurableSpace.comap (Prod.fst : ℝ × (ℕ → ℝ) → ℝ) inferInstance ≤
      Prod.instMeasurableSpace := measurable_fst.comap_le
  let κ : Kernel[MeasurableSpace.comap (Prod.fst : ℝ × (ℕ → ℝ) → ℝ) inferInstance, inferInstance]
      (ℝ × (ℕ → ℝ)) ℝ :=
    Kernel.comap gaussianLocKernel Prod.fst (comap_measurable Prod.fst)
  have hκ : @IsMarkovKernel (ℝ × (ℕ → ℝ)) ℝ
      (MeasurableSpace.comap (Prod.fst : ℝ × (ℕ → ℝ) → ℝ) inferInstance) inferInstance κ :=
    ⟨fun ω ↦ by
      rw [Kernel.comap_apply]
      change IsProbabilityMeasure (gaussianReal ω.1 1)
      infer_instance⟩
  let X : ℕ → ℝ × (ℕ → ℝ) → ℝ := fun n ω ↦ ω.2 n
  have hX : ∀ n, Measurable (X n) := fun n ↦ (measurable_pi_apply n).comp measurable_snd
  have hrcd : IsRegularCondDist (MeasurableSpace.comap (Prod.fst : ℝ × (ℕ → ℝ) → ℝ) inferInstance)
      (fun ω n ↦ X n ω)
      (@Kernel.infinitePi _ ℝ (MeasurableSpace.comap (Prod.fst : ℝ × (ℕ → ℝ) → ℝ) inferInstance)
        inferInstance ℕ κ hκ) P := by
    refine isRegularCondDist_iff.mpr ⟨inferInstance, fun B hB ↦ ?_⟩
    let f : ℝ → ℝ := fun θ ↦ (Kernel.infinitePi ℕ gaussianLocKernel θ).real B
    have hf_meas : Measurable f :=
      ((Kernel.infinitePi ℕ gaussianLocKernel).measurable_coe hB).ennreal_toReal
    have hf𝒢 : StronglyMeasurable[MeasurableSpace.comap (Prod.fst : ℝ × (ℕ → ℝ) → ℝ) inferInstance]
        (fun ω : ℝ × (ℕ → ℝ) ↦ f ω.1) :=
      hf_meas.stronglyMeasurable.comp_measurable (comap_measurable Prod.fst)
    have hf_int : Integrable (fun ω : ℝ × (ℕ → ℝ) ↦ f ω.1) P := by
      refine (integrable_const (1 : ℝ)).mono' (hf𝒢.mono h𝒢).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    have hind_int : Integrable
        (((fun ω n ↦ X n ω) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator ((Measurable.of_eval hX) hB)
    have hkeq : ∀ ω : ℝ × (ℕ → ℝ),
        ((@Kernel.infinitePi _ ℝ
          (MeasurableSpace.comap (Prod.fst : ℝ × (ℕ → ℝ) → ℝ) inferInstance)
          inferInstance ℕ κ hκ) ω).real B = f ω.1 := by
      intro ω
      rw [@Kernel.infinitePi_apply _ ℝ
        (MeasurableSpace.comap (Prod.fst : ℝ × (ℕ → ℝ) → ℝ) inferInstance)
        inferInstance ℕ κ hκ ω]
      simp [f, κ, Kernel.comap_apply, Kernel.infinitePi_apply]
    simp_rw [hkeq]
    refine ae_eq_condExp_of_forall_setIntegral_eq h𝒢 hind_int
      (fun s _ _ ↦ hf_int.integrableOn) ?_ hf𝒢.aestronglyMeasurable
    rintro s hs _
    obtain ⟨A, hA, rfl⟩ := hs
    have hpreA : (Prod.fst ⁻¹' A : Set (ℝ × (ℕ → ℝ))) = A ×ˢ Set.univ := by ext; simp
    have hpreB : ((fun ω n ↦ X n ω) ⁻¹' B : Set (ℝ × (ℕ → ℝ))) = Set.univ ×ˢ B := by ext; simp [X]
    have hprod_res :
        (P.restrict (A ×ˢ Set.univ)) =
          ((gaussianReal 0 1).restrict A) ⊗ₘ Kernel.infinitePi ℕ gaussianLocKernel := by
      refine Measure.ext fun E hE ↦ ?_
      rw [Measure.restrict_apply hE, Measure.compProd_apply (hE.inter (hA.prod MeasurableSet.univ)),
        Measure.compProd_apply hE, ← lintegral_indicator hA]
      refine lintegral_congr fun θ ↦ ?_
      by_cases hθ : θ ∈ A
      · simp only [Set.indicator_of_mem hθ]
        congr 1
        ext x
        simp [hθ]
      · simp only [Set.indicator_of_notMem hθ]
        have hemp : Prod.mk θ ⁻¹' (E ∩ A ×ˢ Set.univ) = ∅ := by
          ext x
          simp [hθ]
        rw [hemp, measure_empty]
    have hlhs : ∫ ω in A ×ˢ Set.univ, f ω.1 ∂P =
        (∫⁻ θ in A, (Kernel.infinitePi ℕ gaussianLocKernel θ) B ∂(gaussianReal 0 1)).toReal := by
      rw [hprod_res, Measure.integral_compProd]
      · simp_rw [integral_const, probReal_univ, one_smul]
        exact integral_toReal
          ((Kernel.infinitePi ℕ gaussianLocKernel).measurable_coe hB).aemeasurable
          (Filter.Eventually.of_forall fun θ ↦ measure_lt_top _ B)
      · rw [← hprod_res]
        exact hf_int.restrict
    have hrhs : ∫ ω in A ×ˢ Set.univ,
          ((fun ω n ↦ X n ω) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        (∫⁻ θ in A, (Kernel.infinitePi ℕ gaussianLocKernel θ) B ∂(gaussianReal 0 1)).toReal := by
      rw [hpreB, setIntegral_indicator (MeasurableSet.univ.prod hB), Set.prod_inter_prod,
        Set.inter_univ, Set.univ_inter, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, Measure.compProd_apply (hA.prod hB), ← lintegral_indicator hA]
      congr 1
      refine lintegral_congr fun θ ↦ ?_
      by_cases hθ : θ ∈ A
      · simp only [Set.indicator_of_mem hθ]
        congr 1
        ext x
        simp [hθ]
      · simp only [Set.indicator_of_notMem hθ]
        have hemp : Prod.mk θ ⁻¹' (A ×ˢ B) = ∅ := by
          ext x
          simp [hθ]
        rw [hemp, measure_empty]
    rw [hpreA, hlhs, hrhs]
  have hexch := (conditionallyIID_productKernel_isExchangeable h𝒢 hX κ hκ hrcd).1
  have hpart := (paintbox_induces_exchangeablePartition_bridge h𝒢 hX κ hκ hrcd
    (fun n ↦ (1 / 2 : ℝ) ^ (n + 1))).1
  have hmean0 : ∫ ω, X 0 ω ∂P = 0 := by
    dsimp only [P, X]
    rw [Measure.integral_compProd (integrable_compProd_coord 0)]
    simp_rw [Kernel.infinitePi_apply, gaussianLocKernel_apply,
      integral_eval_infinitePi_gaussianReal _ 0]
    exact integral_id_gaussianReal
  have hmean1 : ∫ ω, X 1 ω ∂P = 0 := by
    dsimp only [P, X]
    rw [Measure.integral_compProd (integrable_compProd_coord 1)]
    simp_rw [Kernel.infinitePi_apply, gaussianLocKernel_apply,
      integral_eval_infinitePi_gaussianReal _ 1]
    exact integral_id_gaussianReal
  have hcov_pos : 0 < cov[X 0, X 1; P] := by
    have hcov_eq : cov[X 0, X 1; P] = ∫ ω, X 0 ω * X 1 ω ∂P := by
      change ∫ ω, (X 0 ω - ∫ x, X 0 x ∂P) * (X 1 ω - ∫ x, X 1 x ∂P) ∂P = _
      simp_rw [hmean0, hmean1, sub_zero]
    rw [hcov_eq]
    dsimp only [P, X]
    rw [Measure.integral_compProd integrable_compProd_coord_mul]
    simp_rw [Kernel.infinitePi_apply, gaussianLocKernel_apply,
      integral_mul_eval_infinitePi_gaussianReal]
    have hvar : Var[id; gaussianReal 0 1] = ∫ θ : ℝ, θ ^ 2 ∂(gaussianReal 0 1) -
        (∫ θ : ℝ, θ ∂(gaussianReal 0 1)) ^ 2 :=
      variance_eq_sub (memLp_id_gaussianReal 2)
    rw [variance_id_gaussianReal, integral_id_gaussianReal] at hvar
    norm_num at hvar
    have hsq : ∫ θ : ℝ, θ * θ ∂(gaussianReal 0 1) = 1 := by
      simp_rw [← sq]
      linarith
    rw [hsq]
    norm_num
  exact ⟨P, inferInstance, X, hX, hexch, hpart, hcov_pos,
    MeasurableSpace.comap Prod.fst inferInstance, h𝒢, κ, hκ, hrcd⟩

private lemma integral_bool_uniform (f : Bool → ℝ) :
    ∫ b : Bool, f b ∂((1 / 2 : ℝ≥0∞) • Measure.count) =
      (1 / 2 : ℝ) * f false + (1 / 2 : ℝ) * f true := by
  rw [integral_smul_measure, integral_fintype]
  · simp [Measure.real_def]
    ring
  · exact Integrable.of_finite

/-- **Sharpness witness for the finite-$N$ negative-correlation bound**: on `Bool` under the
uniform probability measure, the anti-correlated Rademacher pair $X_0(b) = \pm 1$,
$X_1(b) = -X_0(b)$ is exchangeable with $\mathrm{Cov}(X_0, X_1) = -1 =
  -\mathrm{Var}(X_0)/(2 - 1) < 0$. -/
theorem exists_finite_exchangeable_strictly_neg_covariance :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (X : Fin 2 → Bool → ℝ),
      IsExchangeable (fun b i ↦ X i b) μ ∧
      (∀ i, MemLp (X i) 2 μ) ∧
      cov[X 0, X 1; μ] = -1 ∧
      cov[X 0, X 1; μ] < 0 ∧
      -Var[X 0; μ] / ((2 : ℝ) - 1) = cov[X 0, X 1; μ] := by
  let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count
  have hμ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have hcnt : (Measure.count : Measure Bool) Set.univ = 2 := by
      rw [Measure.count_univ]
      norm_num
    rw [show μ Set.univ = (1 / 2 : ℝ≥0∞) * (Measure.count : Measure Bool) Set.univ from rfl, hcnt,
      one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  let X : Fin 2 → Bool → ℝ :=
    fun i b ↦ if i = 0 then (if b then 1 else -1) else -(if b then 1 else -1)
  have hexch : IsExchangeable (fun b i ↦ X i b) μ := by
    refine isExchangeable_iff.mpr fun σ ↦ ?_
    by_cases h0 : σ 0 = 0
    · have hσ : σ = 1 := by
        ext i
        have h1 : σ 1 = 1 := by
          have hne : σ 1 ≠ 0 := by
            intro h
            exact (by decide : (1 : Fin 2) ≠ 0) (σ.injective (h.trans h0.symm))
          exact Fin.ext (by have := (σ 1).isLt; omega)
        fin_cases i
        · exact congr_arg Fin.val h0
        · exact congr_arg Fin.val h1
      subst hσ
      simp
    · have hσ0 : σ 0 = 1 := Fin.ext (by have := (σ 0).isLt; omega)
      have hσ1 : σ 1 = 0 := by
        have hne : σ 1 ≠ 1 := by
          intro h
          exact (by decide : (1 : Fin 2) ≠ 0) (σ.injective (h.trans hσ0.symm))
        exact Fin.ext (by have := (σ 1).isLt; omega)
      have hswap : (fun b (i : Fin 2) ↦ X (σ i) b) =
          (fun b (i : Fin 2) ↦ X i b) ∘ (! ·) := by
        ext b i
        fin_cases i <;> cases b <;> simp [X, hσ0, hσ1]
      have hnot_mp : MeasurePreserving (! ·) μ μ := by
        refine ⟨measurable_of_countable _, ?_⟩
        ext s _
        rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
        simp only [μ, smul_apply, smul_eq_mul]
        congr 1
        rw [Measure.count_apply MeasurableSet.of_discrete,
          Measure.count_apply MeasurableSet.of_discrete]
        congr 1
        exact Set.encard_preimage_of_bijective (Function.Involutive.bijective Bool.not_not) s
      rw [hswap, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
        hnot_mp.map_eq]
  have hX : ∀ i, MemLp (X i) 2 μ := fun _ ↦ MemLp.of_discrete
  have hmean0 : ∫ b, X 0 b ∂μ = 0 := by
    dsimp only [μ]
    rw [integral_bool_uniform]
    simp [X]
  have hmean1 : ∫ b, X 1 b ∂μ = 0 := by
    dsimp only [μ]
    rw [integral_bool_uniform]
    simp [X]
  have hvar0 : Var[X 0; μ] = 1 := by
    rw [variance_eq_integral (hX 0).aemeasurable]
    simp_rw [hmean0, sub_zero]
    dsimp only [μ]
    rw [integral_bool_uniform]
    simp [X]
    norm_num
  have hcov01 : cov[X 0, X 1; μ] = -1 := by
    change ∫ b, (X 0 b - ∫ x, X 0 x ∂μ) * (X 1 b - ∫ x, X 1 x ∂μ) ∂μ = -1
    simp_rw [hmean0, hmean1, sub_zero]
    dsimp only [μ]
    rw [integral_bool_uniform]
    simp [X]
    norm_num
  refine ⟨μ, hμ, X, hexch, hX, hcov01, by linarith, ?_⟩
  rw [hvar0, hcov01]
  norm_num

/-- **Negative witness for sequence exchangeability**: on `Unit` under `Measure.dirac ()`, the
deterministic sequence $X_0(()) = 0$ and $X_n(()) = 1$ ($n \ge 1$) has distinct marginal
expectations and therefore fails `ProbabilityTheory.IsExchangeable`. -/
theorem exists_not_isExchangeable_of_distinct_means :
    ∃ (P : Measure Unit) (_ : IsProbabilityMeasure P) (X : ℕ → Unit → ℝ),
      (∀ n, Measurable (X n)) ∧ ¬ IsExchangeable (fun ω n ↦ X n ω) P := by
  let P : Measure Unit := Measure.dirac ()
  let X : ℕ → Unit → ℝ := fun n _ ↦ if n = 0 then 0 else 1
  refine ⟨P, inferInstance, X, fun _ ↦ measurable_const, fun hexch ↦ ?_⟩
  have hexch2 : IsExchangeable (fun ω (i : Fin 2) ↦ X i.val ω) P :=
    hexch.comp_embedding (aemeasurable_pi_iff.mpr fun _ ↦ measurable_const.aemeasurable)
      ⟨Fin.val, Fin.val_injective⟩
  have hmean := (exchangeable_subsampling_covariance_identity (le_refl 2) hexch2
    (fun _ ↦ memLp_const _)).1 0 1
  simp [P, X] at hmean

end Witnesses

end ProbabilityTheory.ExchangeabilityInterop
