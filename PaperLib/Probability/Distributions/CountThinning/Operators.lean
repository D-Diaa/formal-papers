module

public import Mathlib.Probability.Distributions.Binomial
public import PaperLib.Probability.Distributions.CountThinning.Basic
public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import TauCeti.Probability.Distributions.Geometric.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Binomial.ConvolutionPower
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms
import TauCeti.Probability.Independence.InfinitePi

/-!
# Discrete-Count Thinning Operators and Pegram Mixtures

This module instantiates `PaperLib.ProbabilityTheory.countSum` for the classical discrete-count
thinning operators and defines Pegram's distributional mixing operator on $\mathbb{N}$-valued
counts, proved under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.pegramMix`: Pegram's two-branch mixing operator
  $(\phi, X) \star (1-\phi, Y)$.
- `PaperLib.ProbabilityTheory.genBinomProbLow`, `PaperLib.ProbabilityTheory.genBinomProbHigh`:
  component survival probabilities $\alpha(1-\theta)$ and $\alpha(1-\theta)+\theta$ in $[0, 1]$.
- `PaperLib.ProbabilityTheory.genBinomThin`: generalized binomial thinning operator
  $\alpha \circ_\theta X$.
- `PaperLib.ProbabilityTheory.nbThinProb`: geometric success probability $1/(1+\alpha) \in (0, 1]$
  for negative-binomial thinning $\alpha \ast X$.

## Main results

- **Binomial thinning ($\alpha \circ X$)**: `countSum_bernoulli_le_ae`,
  `countSum_bernoulli_zero_ae`, `countSum_bernoulli_one_ae`, `hasLaw_countSum_bernoulli_cond`,
  `pgf_countSum_bernoulli`, `integrable_countSum_bernoulli`, `integral_countSum_bernoulli`,
  `memLp_two_countSum_bernoulli`, `variance_countSum_bernoulli`,
  `covariance_countSum_bernoulli_right`, `covariance_countSum_bernoulli_left`,
  `covariance_countSum_bernoulli_pair`.
- **Pegram mixture ($(\phi, X) \star (1-\phi, Y)$)**: `pegramMix_apply`, `pegramMix_self`,
  `pegramMix_one`, `pegramMix_zero`, `measurable_pegramMix`, `aemeasurable_pegramMix`,
  `pegramMix_congr_ae`, `hasLaw_pegramMix`, `pgf_pegramMix`, `integrable_pegramMix`,
  `integral_pegramMix`, `memLp_two_pegramMix`, `integral_sq_pegramMix`, `variance_pegramMix`,
  `covariance_pegramMix_right`, `covariance_pegramMix_left`.
- **Generalized binomial thinning ($\alpha \circ_\theta X$)**: `coe_genBinomProbLow`,
  `coe_genBinomProbHigh`, `genBinomThin_apply`, `genBinomThin_zero_left`,
  `measurable_genBinomThin`, `aemeasurable_genBinomThin`, `genBinomThin_le_ae`,
  `hasLaw_genBinomThin_cond`, `pgf_genBinomThin`, `integrable_genBinomThin`,
  `integral_genBinomThin`, `memLp_two_genBinomThin`, `variance_genBinomThin`,
  `variance_genBinomThin_eq_binom_add`, `covariance_genBinomThin_right`,
  `covariance_genBinomThin_left`.
- **Negative-binomial thinning ($\alpha \ast X$)**: `coe_nbThinProb`,
  `hasLaw_countSum_geometric_cond`, `pgf_countSum_geometric`, `integrable_countSum_geometric`,
  `integral_countSum_geometric`, `memLp_two_countSum_geometric`, `variance_countSum_geometric`,
  `covariance_countSum_geometric_right`, `covariance_countSum_geometric_left`.

## References

- F. W. Steutel and K. van Harn, *Discrete Analogues of Self-Decomposability and Stability*,
  Ann. Probab. **7** (1979), 893–899, DOI `10.1214/aop/1176994950`.
- G. G. S. Pegram, *An autoregressive model for multilag Markov chains*, J. Appl. Probab. **17**
  (1980), 350–362, DOI `10.1017/s0021900200047185`.
- M. A. Al-Osh and A. A. Alzaid, *First-Order Integer-Valued Autoregressive (INAR(1)) Process*,
  J. Time Ser. Anal. **8** (1987), 261–275, DOI `10.1111/j.1467-9892.1987.tb00438.x`.
- E. McKenzie, *Some ARMA models for dependent sequences of Poisson counts*, Adv. in Appl.
  Probab. (1988), DOI `10.1017/s0001867800018395`.
- H. Joe, *Time series models with univariate margins in the convolution-closed infinitely
  divisible class*, J. Appl. Probab. **33** (1996), 664–677, DOI `10.1017/s0021900200100105`.
- N. L. Johnson, A. W. Kemp, and S. Kotz, *Univariate Discrete Distributions*, Wiley, 2005,
  DOI `10.1002/0471715816`.
- A. Biswas and P. X.-K. Song, *Discrete-valued ARMA processes*, Statist. Probab. Lett. **79**
  (2009), 1884–1889, DOI `10.1016/j.spl.2009.05.025`.
- C. Weiß, *An Introduction to Discrete-Valued Time Series*, Wiley, 2018,
  DOI `10.1002/9781119097013`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Private Bernoulli and independence helpers -/

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma ae_zero_or_one_of_hasLaw_bernoulli {B : Ω → ℕ} {φ : unitInterval}
    (hB : HasLaw B Ber((1 : ℕ), 0, φ) μ) : ∀ᵐ ω ∂μ, B ω = 0 ∨ B ω = 1 := by
  have hs : MeasurableSet (({0, 1} : Set ℕ)ᶜ) := MeasurableSet.of_discrete
  have hmeas0 : Ber((1 : ℕ), 0, φ) ({0, 1}ᶜ) = 0 := by
    rw [bernoulliMeasure_apply φ hs]
    simp
  have hpre : μ {ω | ¬(B ω = 0 ∨ B ω = 1)} = 0 := by
    have heq : {ω | ¬(B ω = 0 ∨ B ω = 1)} = B ⁻¹' ({0, 1}ᶜ) := by ext ω; simp
    rw [heq, ← Measure.map_apply_of_aemeasurable hB.aemeasurable hs, hB.map_eq, hmeas0]
  exact ae_iff.mpr hpre

private lemma bernoulli_le_one_ae {B : Ω → ℕ} {φ : unitInterval}
    (hB : HasLaw B Ber((1 : ℕ), 0, φ) μ) : ∀ᵐ ω ∂μ, B ω ≤ 1 :=
  (ae_zero_or_one_of_hasLaw_bernoulli hB).mono fun _ h ↦ by rcases h with h0 | h1 <;> omega

private lemma memLp_two_of_hasLaw_bernoulli [IsFiniteMeasure μ] {B : Ω → ℕ} {φ : unitInterval}
    (hB : HasLaw B Ber((1 : ℕ), 0, φ) μ) : MemLp (fun ω ↦ (B ω : ℝ)) 2 μ := by
  refine MemLp.of_bound ((measurable_of_countable _).comp_aemeasurable
    hB.aemeasurable).aestronglyMeasurable 1 ?_
  filter_upwards [bernoulli_le_one_ae hB] with ω hω
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hω

private lemma integral_of_hasLaw_bernoulli {B : Ω → ℕ} {φ : unitInterval}
    (hB : HasLaw B Ber((1 : ℕ), 0, φ) μ) :
    ∫ ω, (B ω : ℝ) ∂μ = (φ : ℝ) := by
  have hnat : HasLaw (fun ω ↦ (B ω : ℝ)) Ber((1 : ℝ), 0, φ) μ :=
    (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure φ).comp hB
  rw [hnat.integral_eq, TauCeti.Probability.integral_id_bernoulliMeasure]

private lemma variance_of_hasLaw_bernoulli {B : Ω → ℕ} {φ : unitInterval}
    (hB : HasLaw B Ber((1 : ℕ), 0, φ) μ) :
    Var[fun ω ↦ (B ω : ℝ); μ] = (φ : ℝ) * (1 - (φ : ℝ)) := by
  have hnat : HasLaw (fun ω ↦ (B ω : ℝ)) Ber((1 : ℝ), 0, φ) μ :=
    (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure φ).comp hB
  rw [hnat.variance_eq, TauCeti.Probability.variance_id_bernoulliMeasure]

private lemma pgf_of_hasLaw_bernoulli {B : Ω → ℕ} {φ : unitInterval}
    (hB : HasLaw B Ber((1 : ℕ), 0, φ) μ) (u : ℝ) :
    TauCeti.Probability.pgf B μ u = 1 + (φ : ℝ) * (u - 1) := by
  rw [TauCeti.Probability.HasLaw.pgf_eq hB u, TauCeti.Probability.pgf_bernoulliMeasure]
  ring

private lemma measure_preimage_one_of_hasLaw_bernoulli {B : Ω → ℕ} {φ : unitInterval}
    (hB : HasLaw B Ber((1 : ℕ), 0, φ) μ) :
    μ (B ⁻¹' {1}) = ENNReal.ofReal (φ : ℝ) := by
  rw [← Measure.map_apply_of_aemeasurable hB.aemeasurable (measurableSet_singleton 1), hB.map_eq,
    bernoulliMeasure_apply φ (measurableSet_singleton 1)]
  simp only [mem_singleton_iff, ↓reduceIte]
  rw [ENNReal.ofReal_eq_coe_nnreal φ.2.1]
  rfl

private lemma measure_preimage_zero_of_hasLaw_bernoulli {B : Ω → ℕ} {φ : unitInterval}
    (hB : HasLaw B Ber((1 : ℕ), 0, φ) μ) :
    μ (B ⁻¹' {0}) = ENNReal.ofReal (1 - (φ : ℝ)) := by
  rw [← Measure.map_apply_of_aemeasurable hB.aemeasurable (measurableSet_singleton 0), hB.map_eq,
    bernoulliMeasure_apply φ (measurableSet_singleton 0)]
  simp only [mem_singleton_iff, one_ne_zero, ↓reduceIte]
  rw [← unitInterval.coe_symm_eq φ, ENNReal.ofReal_eq_coe_nnreal (unitInterval.symm φ).2.1]
  rfl

private lemma aemeasurable_natCast {f : Ω → ℕ} (hf : AEMeasurable f μ) :
    AEMeasurable (fun ω ↦ (f ω : ℝ)) μ :=
  (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp_aemeasurable hf

private lemma covariance_eq_sub_of_memLp [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    cov[f, g; μ] = (∫ ω, f ω * g ω ∂μ) - (∫ ω, f ω ∂μ) * (∫ ω, g ω ∂μ) := by
  simpa only [Pi.mul_apply] using covariance_eq_sub hf hg

private lemma indepFun_middle_of_indepFun_fst_snd [IsProbabilityMeasure μ]
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {U : Ω → α} {B : Ω → β} {V : Ω → γ}
    (hU : AEMeasurable U μ) (hB : AEMeasurable B μ) (hV : AEMeasurable V μ)
    (hUBV : IndepFun U (fun ω ↦ (B ω, V ω)) μ) (hBV : IndepFun B V μ) :
    IndepFun B (fun ω ↦ (U ω, V ω)) μ := by
  have hUV : IndepFun U V μ := hUBV.comp measurable_id measurable_snd
  have hlaw_UBV : HasLaw (fun ω ↦ (U ω, (B ω, V ω)))
      ((μ.map U).prod ((μ.map B).prod (μ.map V))) μ :=
    hUBV.hasLaw_prod ⟨hU, rfl⟩ (hBV.hasLaw_prod ⟨hB, rfl⟩ ⟨hV, rfl⟩)
  have hlaw_UV : HasLaw (fun ω ↦ (U ω, V ω)) ((μ.map U).prod (μ.map V)) μ :=
    hUV.hasLaw_prod ⟨hU, rfl⟩ ⟨hV, rfl⟩
  have _ : IsProbabilityMeasure (μ.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU).mpr inferInstance
  have _ : IsProbabilityMeasure (μ.map B) :=
    (Measure.isProbabilityMeasure_map_iff hB).mpr inferInstance
  have _ : IsProbabilityMeasure (μ.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV).mpr inferInstance
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hB_eq : μ (B ⁻¹' s) = (μ.map B) s := (Measure.map_apply_of_aemeasurable hB hs).symm
  have hW_eq : μ ((fun ω ↦ (U ω, V ω)) ⁻¹' t) = ((μ.map U).prod (μ.map V)) t := by
    rw [← Measure.map_apply_of_aemeasurable (hU.prodMk hV) ht, hlaw_UV.map_eq]
  let f : α × β × γ → β × α × γ := fun p ↦ (p.2.1, (p.1, p.2.2))
  have hf : Measurable f :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hpre : B ⁻¹' s ∩ (fun ω ↦ (U ω, V ω)) ⁻¹' t =
      (fun ω ↦ (U ω, (B ω, V ω))) ⁻¹' (f ⁻¹' (s ×ˢ t)) := by
    ext ω; simp [f]
  have hf_meas : MeasurableSet (f ⁻¹' (s ×ˢ t)) := hf (hs.prod ht)
  rw [hpre, ← Measure.map_apply_of_aemeasurable (hU.prodMk (hB.prodMk hV)) hf_meas,
    hlaw_UBV.map_eq, Measure.prod_apply hf_meas]
  have hinner (a : α) :
      ((μ.map B).prod (μ.map V)) (Prod.mk a ⁻¹' (f ⁻¹' (s ×ˢ t))) =
        (μ.map B) s * (μ.map V) (Prod.mk a ⁻¹' t) := by
    have hpre_a : Prod.mk a ⁻¹' (f ⁻¹' (s ×ˢ t)) = s ×ˢ (Prod.mk a ⁻¹' t) := by
      ext ⟨b, c⟩; simp [f]
    rw [hpre_a, Measure.prod_prod]
  simp_rw [hinner]
  rw [lintegral_const_mul ((μ.map B) s) (measurable_measure_prodMk_left ht),
    ← Measure.prod_apply ht, hB_eq, hW_eq]

private lemma hasLaw_of_cond_of_indepFun [IsProbabilityMeasure μ]
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {X : Ω → α} {T : Ω → β} (hX : AEMeasurable X μ) (hT : AEMeasurable T μ)
    (hXT : IndepFun X T μ) {A : Set α} (hA : MeasurableSet A) (hμA : μ (X ⁻¹' A) ≠ 0) :
    HasLaw T (μ.map T) (cond μ (X ⁻¹' A)) := by
  have hT_cond : AEMeasurable T (cond μ (X ⁻¹' A)) :=
    hT.mono_ac cond_absolutelyContinuous
  refine ⟨hT_cond, Measure.ext fun s hs ↦ ?_⟩
  have hnull : NullMeasurableSet (X ⁻¹' A) μ := hX.nullMeasurable hA
  rw [Measure.map_apply_of_aemeasurable hT_cond hs, _root_.ProbabilityTheory.cond, smul_apply,
    Measure.restrict_apply₀' hnull, smul_eq_mul]
  let X' := hX.mk X
  let T' := hT.mk T
  have hinter : T ⁻¹' s ∩ X ⁻¹' A =ᵐ[μ] X' ⁻¹' A ∩ T' ⁻¹' s := by
    filter_upwards [hX.ae_eq_mk, hT.ae_eq_mk] with ω hωX hωT
    simp only [mem_inter_iff, mem_preimage]
    rw [and_comm, hωX, hωT]
  have hX'_eq : (X' ⁻¹' A : Set Ω) =ᵐ[μ] X ⁻¹' A :=
    hX.ae_eq_mk.mono fun ω hω ↦ by simp [X', hω]
  have hT'_eq : (T' ⁻¹' s : Set Ω) =ᵐ[μ] T ⁻¹' s :=
    hT.ae_eq_mk.mono fun ω hω ↦ by simp [T', hω]
  have hXT' : IndepFun X' T' μ := hXT.congr hX.ae_eq_mk hT.ae_eq_mk
  rw [measure_congr hinter, hXT'.measure_inter_preimage_eq_mul A s hA hs,
    measure_congr hX'_eq, measure_congr hT'_eq,
    ← mul_assoc, ENNReal.inv_mul_cancel hμA (measure_ne_top μ _), one_mul,
    Measure.map_apply_of_aemeasurable hT hs]

end Helpers

/-! ### 1. Binomial thinning ($\alpha \circ X$) -/

section BinomialThinning

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Domination by the base count.** Binomial thinning never exceeds the original count almost
surely: $\alpha \circ X \le X$ a.e. -/
theorem countSum_bernoulli_le_ae {α : unitInterval} {X : Ω → ℕ} {Z : ℕ → Ω → ℕ}
    (hZ : ∀ r, HasLaw (Z r) Ber((1 : ℕ), 0, α) μ) :
    countSum X Z ≤ᵐ[μ] X := by
  have hle : ∀ᵐ ω ∂μ, ∀ r, Z r ω ≤ 1 := ae_all_iff.2 fun r ↦ bernoulli_le_one_ae (hZ r)
  exact hle.mono fun _ hω ↦ countSum_le_of_le_one hω

/-- **Degenerate thinning at $\alpha = 0$.** When $\alpha = 0$, $\alpha \circ X = 0$ almost
surely. -/
theorem countSum_bernoulli_zero_ae {α : unitInterval} (hα : α = 0)
    {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} (hZ : ∀ r, HasLaw (Z r) Ber((1 : ℕ), 0, α) μ) :
    countSum X Z =ᵐ[μ] 0 := by
  have hZ0 : ∀ r, Z r =ᵐ[μ] (0 : Ω → ℕ) := fun r ↦ by
    have hmap : μ {ω | Z r ω ≠ 0} = 0 := by
      have heq : {ω | Z r ω ≠ 0} = Z r ⁻¹' ({0}ᶜ) := rfl
      rw [heq, ← Measure.map_apply_of_aemeasurable (hZ r).aemeasurable MeasurableSet.of_discrete,
        (hZ r).map_eq, hα, bernoulliMeasure_zero]
      simp
    exact ae_iff.mpr hmap
  exact (countSum_congr_ae (X := X) (X' := X) (Z' := 0) EventuallyEq.rfl hZ0).trans
    (Eventually.of_forall fun ω ↦ by simp [countSum_apply])

/-- **Identity thinning at $\alpha = 1$.** When $\alpha = 1$, $\alpha \circ X = X$ almost
surely. -/
theorem countSum_bernoulli_one_ae {α : unitInterval} (hα : α = 1)
    {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} (hZ : ∀ r, HasLaw (Z r) Ber((1 : ℕ), 0, α) μ) :
    countSum X Z =ᵐ[μ] X := by
  have hZ1 : ∀ r, Z r =ᵐ[μ] (fun _ : Ω ↦ 1) := fun r ↦ by
    have hmap : μ {ω | Z r ω ≠ 1} = 0 := by
      have heq : {ω | Z r ω ≠ 1} = Z r ⁻¹' ({1}ᶜ) := rfl
      rw [heq, ← Measure.map_apply_of_aemeasurable (hZ r).aemeasurable MeasurableSet.of_discrete,
        (hZ r).map_eq, hα, bernoulliMeasure_one]
      simp
    exact ae_iff.mpr hmap
  exact (countSum_congr_ae (X := X) (X' := X) (Z' := fun _ _ ↦ 1) EventuallyEq.rfl hZ1).trans
    (Eventually.of_forall fun ω ↦ by simp [countSum_apply])

/-- **Conditional binomial law.** Conditioned on $\{X = n\}$ of positive probability, the binomial
thinning `countSum X Z` has law $\mathrm{Bin}(n, \alpha)$. -/
theorem hasLaw_countSum_bernoulli_cond [IsProbabilityMeasure μ] {α : unitInterval}
    {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} (hX : AEMeasurable X μ)
    (hZ : ∀ r, HasLaw (Z r) Ber((1 : ℕ), 0, α) μ)
    (hXZ : IndepFun X (fun ω r ↦ Z r ω) μ) (hZi : iIndepFun Z μ)
    {n : ℕ} (hn : μ {ω | X ω = n} ≠ 0) :
    HasLaw (countSum X Z) (binomial n α) (cond μ {ω | X ω = n}) := by
  have hlaw := hasLaw_countSum_cond hX (fun r ↦ (hZ r).aemeasurable) hXZ hZi
    (fun r ↦ (hZ r).identDistrib (hZ 0)) hn
  rwa [(hZ 0).map_eq, TauCeti.Probability.bernoulliMeasure_convolutionPower] at hlaw

/-- **Probability generating function of binomial thinning.** For every $u \in [-1, 1]$,
$G_{\alpha \circ X}(u) = G_X(1 + \alpha(u - 1))$. -/
theorem pgf_countSum_bernoulli [IsProbabilityMeasure μ] {α : unitInterval}
    {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} (hX : AEMeasurable X μ)
    (hZ : ∀ r, HasLaw (Z r) Ber((1 : ℕ), 0, α) μ)
    (hXZ : IndepFun X (fun ω r ↦ Z r ω) μ) (hZi : iIndepFun Z μ)
    {u : ℝ} (hu : |u| ≤ 1) :
    TauCeti.Probability.pgf (countSum X Z) μ u =
      TauCeti.Probability.pgf X μ (1 + (α : ℝ) * (u - 1)) := by
  rw [pgf_countSum hX (fun r ↦ (hZ r).aemeasurable) hXZ hZi
    (fun r ↦ (hZ r).identDistrib (hZ 0)) hu, pgf_of_hasLaw_bernoulli (hZ 0) u]

/-- **Integrability of binomial thinning.** If $X \in L^1(\mu)$, then `countSum X Z` is
integrable. -/
theorem integrable_countSum_bernoulli {α : unitInterval}
    {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} (hX : AEMeasurable X μ)
    (hZ : ∀ r, HasLaw (Z r) Ber((1 : ℕ), 0, α) μ)
    (hX1 : Integrable (fun ω ↦ (X ω : ℝ)) μ) :
    Integrable (fun ω ↦ (countSum X Z ω : ℝ)) μ := by
  refine hX1.mono
    (aemeasurable_natCast
      (aemeasurable_countSum hX fun r ↦ (hZ r).aemeasurable)).aestronglyMeasurable ?_
  filter_upwards [countSum_bernoulli_le_ae hZ] with ω hω
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hω

/-- **Expectation of binomial thinning.** $\mathbb{E}[\alpha \circ X] = \alpha\,\mathbb{E}[X]$. -/
theorem integral_countSum_bernoulli [IsProbabilityMeasure μ] {α : unitInterval}
    {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} (hX : AEMeasurable X μ)
    (hZ : ∀ r, HasLaw (Z r) Ber((1 : ℕ), 0, α) μ)
    (hXZ : IndepFun X (fun ω r ↦ Z r ω) μ)
    (hX1 : Integrable (fun ω ↦ (X ω : ℝ)) μ) :
    ∫ ω, (countSum X Z ω : ℝ) ∂μ = (α : ℝ) * ∫ ω, (X ω : ℝ) ∂μ := by
  have hZ1 : Integrable (fun ω ↦ (Z 0 ω : ℝ)) μ :=
    (memLp_two_of_hasLaw_bernoulli (hZ 0)).integrable one_le_two
  rw [integral_countSum hX (fun r ↦ (hZ r).aemeasurable) hXZ
    (fun r ↦ (hZ r).identDistrib (hZ 0)) hX1 hZ1, integral_of_hasLaw_bernoulli (hZ 0)]

/-- **Second-moment closure for binomial thinning.** If $X \in L^2(\mu)$, then
$\alpha \circ X \in L^2(\mu)$. -/
theorem memLp_two_countSum_bernoulli {α : unitInterval}
    {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} (hX : AEMeasurable X μ)
    (hZ : ∀ r, HasLaw (Z r) Ber((1 : ℕ), 0, α) μ)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) :
    MemLp (fun ω ↦ (countSum X Z ω : ℝ)) 2 μ := by
  refine hX2.of_le
    (aemeasurable_natCast
      (aemeasurable_countSum hX fun r ↦ (hZ r).aemeasurable)).aestronglyMeasurable ?_
  filter_upwards [countSum_bernoulli_le_ae hZ] with ω hω
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hω

/-- **Variance of binomial thinning.** For $X \in L^2(\mu)$,
$\mathrm{Var}(\alpha \circ X) = \alpha(1-\alpha)\,\mathbb{E}[X] + \alpha^2\,\mathrm{Var}(X)$. -/
theorem variance_countSum_bernoulli [IsProbabilityMeasure μ] {α : unitInterval}
    {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} (hX : AEMeasurable X μ)
    (hZ : ∀ r, HasLaw (Z r) Ber((1 : ℕ), 0, α) μ)
    (hXZ : IndepFun X (fun ω r ↦ Z r ω) μ) (hZi : iIndepFun Z μ)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) :
    Var[fun ω ↦ (countSum X Z ω : ℝ); μ] =
      (α : ℝ) * (1 - (α : ℝ)) * (∫ ω, (X ω : ℝ) ∂μ) +
        (α : ℝ) ^ 2 * Var[fun ω ↦ (X ω : ℝ); μ] := by
  rw [variance_countSum hX (fun r ↦ (hZ r).aemeasurable) hXZ hZi
    (fun r ↦ (hZ r).identDistrib (hZ 0)) hX2 (memLp_two_of_hasLaw_bernoulli (hZ 0)),
    variance_of_hasLaw_bernoulli (hZ 0), integral_of_hasLaw_bernoulli (hZ 0)]

/-- **Covariance with an external variable (right argument) for binomial thinning.** -/
theorem covariance_countSum_bernoulli_right [IsProbabilityMeasure μ] {α : unitInterval}
    {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} {Y : Ω → ℝ}
    (hX : AEMeasurable X μ) (hZ : ∀ r, HasLaw (Z r) Ber((1 : ℕ), 0, α) μ)
    (hY : AEMeasurable Y μ) (hXZ : IndepFun (fun ω ↦ (X ω, Y ω)) (fun ω r ↦ Z r ω) μ)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) (hY2 : MemLp Y 2 μ) :
    cov[Y, fun ω ↦ (countSum X Z ω : ℝ); μ] =
      (α : ℝ) * cov[Y, fun ω ↦ (X ω : ℝ); μ] := by
  rw [covariance_countSum_right hX (fun r ↦ (hZ r).aemeasurable) hY hXZ
    (fun r ↦ (hZ r).identDistrib (hZ 0)) hX2 (memLp_two_of_hasLaw_bernoulli (hZ 0)) hY2,
    integral_of_hasLaw_bernoulli (hZ 0)]

/-- **Covariance with an external variable (left argument) for binomial thinning.** -/
theorem covariance_countSum_bernoulli_left [IsProbabilityMeasure μ] {α : unitInterval}
    {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} {Y : Ω → ℝ}
    (hX : AEMeasurable X μ) (hZ : ∀ r, HasLaw (Z r) Ber((1 : ℕ), 0, α) μ)
    (hY : AEMeasurable Y μ) (hXZ : IndepFun (fun ω ↦ (X ω, Y ω)) (fun ω r ↦ Z r ω) μ)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) (hY2 : MemLp Y 2 μ) :
    cov[fun ω ↦ (countSum X Z ω : ℝ), Y; μ] =
      (α : ℝ) * cov[fun ω ↦ (X ω : ℝ), Y; μ] := by
  rw [covariance_countSum_left hX (fun r ↦ (hZ r).aemeasurable) hY hXZ
    (fun r ↦ (hZ r).identDistrib (hZ 0)) hX2 (memLp_two_of_hasLaw_bernoulli (hZ 0)) hY2,
    integral_of_hasLaw_bernoulli (hZ 0)]

/-- **Bivariate cross-dependent binomial thinning covariance.** For i.i.d. Bernoulli counting
pairs `(Z₁ r, Z₂ r)` with marginals `Ber(1, 0, β₁)` and `Ber(1, 0, β₂)` independent of
`(X₁, X₂)`,
$\mathrm{Cov}(\beta_1 \circ X_1, \beta_2 \circ X_2) =
(P(Z^{(1)}_0 = 1, Z^{(2)}_0 = 1) - \beta_1 \beta_2)\,\mathbb{E}[\min(X_1, X_2)] +
\beta_1 \beta_2\,\mathrm{Cov}(X_1, X_2)$. -/
theorem covariance_countSum_bernoulli_pair [IsProbabilityMeasure μ] {β₁ β₂ : unitInterval}
    {X₁ X₂ : Ω → ℕ} {Z₁ Z₂ : ℕ → Ω → ℕ}
    (hX₁ : AEMeasurable X₁ μ) (hX₂ : AEMeasurable X₂ μ)
    (hZ₁ : ∀ r, HasLaw (Z₁ r) Ber((1 : ℕ), 0, β₁) μ)
    (hZ₂ : ∀ r, HasLaw (Z₂ r) Ber((1 : ℕ), 0, β₂) μ)
    (hZpair_i : iIndepFun (fun r ω ↦ (Z₁ r ω, Z₂ r ω)) μ)
    (hZpair_id : ∀ r, IdentDistrib (fun ω ↦ (Z₁ r ω, Z₂ r ω)) (fun ω ↦ (Z₁ 0 ω, Z₂ 0 ω)) μ μ)
    (hXZ : IndepFun (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω r ↦ (Z₁ r ω, Z₂ r ω)) μ)
    (hX₁2 : MemLp (fun ω ↦ (X₁ ω : ℝ)) 2 μ) (hX₂2 : MemLp (fun ω ↦ (X₂ ω : ℝ)) 2 μ) :
    cov[fun ω ↦ (countSum X₁ Z₁ ω : ℝ), fun ω ↦ (countSum X₂ Z₂ ω : ℝ); μ] =
      (μ.real {ω | Z₁ 0 ω = 1 ∧ Z₂ 0 ω = 1} - (β₁ : ℝ) * (β₂ : ℝ)) *
          (∫ ω, (min (X₁ ω) (X₂ ω) : ℝ) ∂μ) +
        (β₁ : ℝ) * (β₂ : ℝ) * cov[fun ω ↦ (X₁ ω : ℝ), fun ω ↦ (X₂ ω : ℝ); μ] := by
  have hZ₁2 := memLp_two_of_hasLaw_bernoulli (hZ₁ 0)
  have hZ₂2 := memLp_two_of_hasLaw_bernoulli (hZ₂ 0)
  have hind : (fun ω ↦ (Z₁ 0 ω : ℝ) * (Z₂ 0 ω : ℝ)) =ᵐ[μ]
      ({ω | Z₁ 0 ω = 1 ∧ Z₂ 0 ω = 1} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [ae_zero_or_one_of_hasLaw_bernoulli (hZ₁ 0),
      ae_zero_or_one_of_hasLaw_bernoulli (hZ₂ 0)] with ω h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
  have hset : NullMeasurableSet {ω | Z₁ 0 ω = 1 ∧ Z₂ 0 ω = 1} μ :=
    ((hZ₁ 0).aemeasurable.nullMeasurable (measurableSet_singleton 1)).inter
      ((hZ₂ 0).aemeasurable.nullMeasurable (measurableSet_singleton 1))
  have hprod : ∫ ω, (Z₁ 0 ω : ℝ) * (Z₂ 0 ω : ℝ) ∂μ = μ.real {ω | Z₁ 0 ω = 1 ∧ Z₂ 0 ω = 1} := by
    rw [integral_congr_ae hind, integral_indicator₀ hset]
    simp [measureReal_def]
  have hcov : cov[fun ω ↦ (Z₁ 0 ω : ℝ), fun ω ↦ (Z₂ 0 ω : ℝ); μ] =
      μ.real {ω | Z₁ 0 ω = 1 ∧ Z₂ 0 ω = 1} - (β₁ : ℝ) * (β₂ : ℝ) := by
    rw [covariance_eq_sub_of_memLp hZ₁2 hZ₂2, hprod,
      integral_of_hasLaw_bernoulli (hZ₁ 0), integral_of_hasLaw_bernoulli (hZ₂ 0)]
  rw [covariance_countSum_countSum hX₁ hX₂ (fun r ↦ (hZ₁ r).aemeasurable)
      (fun r ↦ (hZ₂ r).aemeasurable) hZpair_i hZpair_id hXZ hX₁2 hX₂2 hZ₁2 hZ₂2,
    hcov, integral_of_hasLaw_bernoulli (hZ₁ 0), integral_of_hasLaw_bernoulli (hZ₂ 0)]

end BinomialThinning

/-! ### 2. Pegram's mixing operator ($(\phi, X) \star (1-\phi, Y)$) -/

section PegramMixture

variable {Ω : Type*}

/-- **Pegram's mixing operator** choosing `X ω` when `B ω = 1` and `Y ω` otherwise:
for $B \sim \mathrm{Bernoulli}(\phi)$ independent of $(X, Y)$, this models the convex mixture
$(\phi, X) \star (1-\phi, Y)$. -/
def pegramMix (B : Ω → ℕ) (X Y : Ω → ℕ) (ω : Ω) : ℕ :=
  if B ω = 1 then X ω else Y ω

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.pegramMix`. -/
@[grind =]
theorem pegramMix_apply (B : Ω → ℕ) (X Y : Ω → ℕ) (ω : Ω) :
    pegramMix B X Y ω = if B ω = 1 then X ω else Y ω := by
  unfold pegramMix; rfl

/-- Pegram mixing two identical counts returns the common count. -/
@[simp]
theorem pegramMix_self (B X : Ω → ℕ) : pegramMix B X X = X := by
  ext ω; simp [pegramMix_apply]

/-- Selecting always with `1` in Pegram's mixture returns the first branch. -/
@[simp]
theorem pegramMix_one (X Y : Ω → ℕ) : pegramMix 1 X Y = X := by
  ext ω; simp [pegramMix_apply]

/-- Selecting always with `0` in Pegram's mixture returns the second branch. -/
@[simp]
theorem pegramMix_zero (X Y : Ω → ℕ) : pegramMix 0 X Y = Y := by
  ext ω; simp [pegramMix_apply]

variable [MeasurableSpace Ω]

private lemma measurable_pegramMix_triple :
    Measurable fun t : ℕ × ℕ × ℕ ↦ if t.1 = 1 then t.2.1 else t.2.2 :=
  measurable_of_countable _

/-- `PaperLib.ProbabilityTheory.pegramMix B X Y` is measurable whenever `B`, `X`, and `Y` are
measurable. -/
@[fun_prop]
theorem measurable_pegramMix {B X Y : Ω → ℕ}
    (hB : Measurable B) (hX : Measurable X) (hY : Measurable Y) :
    Measurable (pegramMix B X Y) :=
  measurable_pegramMix_triple.comp (hB.prodMk (hX.prodMk hY))

/-- `PaperLib.ProbabilityTheory.pegramMix B X Y` is almost everywhere measurable whenever `B`, `X`,
and `Y` are almost everywhere measurable. -/
@[fun_prop]
theorem aemeasurable_pegramMix {μ : Measure Ω} {B X Y : Ω → ℕ}
    (hB : AEMeasurable B μ) (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    AEMeasurable (pegramMix B X Y) μ :=
  measurable_pegramMix_triple.comp_aemeasurable (hB.prodMk (hX.prodMk hY))

/-- Almost everywhere equal selector and component counts yield almost everywhere equal Pegram
mixtures. -/
theorem pegramMix_congr_ae {μ : Measure Ω} {B B' X X' Y Y' : Ω → ℕ}
    (hB : B =ᵐ[μ] B') (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') :
    pegramMix B X Y =ᵐ[μ] pegramMix B' X' Y' := by
  filter_upwards [hB, hX, hY] with ω hωB hωX hωY
  simp [pegramMix_apply, hωB, hωX, hωY]

variable {μ : Measure Ω}

private lemma pegramMix_cast_ae {B X Y : Ω → ℕ} {φ : unitInterval}
    (hB : HasLaw B Ber((1 : ℕ), 0, φ) μ) :
    (fun ω ↦ (pegramMix B X Y ω : ℝ)) =ᵐ[μ]
      fun ω ↦ (B ω : ℝ) * (X ω : ℝ) + (1 - (B ω : ℝ)) * (Y ω : ℝ) := by
  filter_upwards [ae_zero_or_one_of_hasLaw_bernoulli hB] with ω hω
  rcases hω with h | h <;> simp [pegramMix_apply, h]

private lemma pegramMix_sq_cast_ae {B X Y : Ω → ℕ} {φ : unitInterval}
    (hB : HasLaw B Ber((1 : ℕ), 0, φ) μ) :
    (fun ω ↦ (pegramMix B X Y ω : ℝ) ^ 2) =ᵐ[μ]
      fun ω ↦ (B ω : ℝ) * (X ω : ℝ) ^ 2 + (1 - (B ω : ℝ)) * (Y ω : ℝ) ^ 2 := by
  filter_upwards [ae_zero_or_one_of_hasLaw_bernoulli hB] with ω hω
  rcases hω with h | h <;> simp [pegramMix_apply, h]

private lemma integral_bernoulli_linear [IsProbabilityMeasure μ] {φ : unitInterval}
    {B : Ω → ℕ} {f g : Ω → ℝ} (hB : HasLaw B Ber((1 : ℕ), 0, φ) μ)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hBf : IndepFun (fun ω ↦ (B ω : ℝ)) f μ)
    (hBg : IndepFun (fun ω ↦ 1 - (B ω : ℝ)) g μ) :
    ∫ ω, ((B ω : ℝ) * f ω + (1 - (B ω : ℝ)) * g ω) ∂μ =
      (φ : ℝ) * (∫ ω, f ω ∂μ) + (1 - (φ : ℝ)) * (∫ ω, g ω ∂μ) := by
  have hB_int : Integrable (fun ω ↦ (B ω : ℝ)) μ :=
    (memLp_two_of_hasLaw_bernoulli hB).integrable one_le_two
  have h1B_int : Integrable (fun ω ↦ 1 - (B ω : ℝ)) μ := (integrable_const 1).sub hB_int
  have hBf_int : Integrable (fun ω ↦ (B ω : ℝ) * f ω) μ := hBf.integrable_mul hB_int hf
  have hBg_int : Integrable (fun ω ↦ (1 - (B ω : ℝ)) * g ω) μ := hBg.integrable_mul h1B_int hg
  rw [integral_add hBf_int hBg_int]
  change (∫ ω, ((fun ω' ↦ (B ω' : ℝ)) * f) ω ∂μ) +
      (∫ ω, ((fun ω' ↦ 1 - (B ω' : ℝ)) * g) ω ∂μ) = _
  rw [hBf.integral_mul_eq_mul_integral hB_int.aestronglyMeasurable hf.aestronglyMeasurable,
    hBg.integral_mul_eq_mul_integral h1B_int.aestronglyMeasurable hg.aestronglyMeasurable,
    integral_sub (integrable_const 1) hB_int, integral_const, probReal_univ, smul_eq_mul, mul_one,
    integral_of_hasLaw_bernoulli hB]

/-- **Distributional law of Pegram's mixture.** If `B ~ Ber(1, 0, φ)` is independent of `(X, Y)`,
then `pegramMix B X Y` has law $\phi\,\mu_X + (1-\phi)\,\mu_Y$. -/
theorem hasLaw_pegramMix {φ : unitInterval}
    {B X Y : Ω → ℕ} (hB : HasLaw B Ber((1 : ℕ), 0, φ) μ)
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hBXY : IndepFun B (fun ω ↦ (X ω, Y ω)) μ) :
    HasLaw (pegramMix B X Y)
      ((ENNReal.ofReal (φ : ℝ)) • μ.map X + (ENNReal.ofReal (1 - (φ : ℝ))) • μ.map Y) μ := by
  have hm : AEMeasurable (pegramMix B X Y) μ := aemeasurable_pegramMix hB.aemeasurable hX hY
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable hm hs, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.map_apply_of_aemeasurable hX hs, Measure.map_apply_of_aemeasurable hY hs]
  let B' := hB.aemeasurable.mk B
  let X' := hX.mk X
  let Y' := hY.mk Y
  have hB' : Measurable B' := hB.aemeasurable.measurable_mk
  have hY' : Measurable Y' := hY.measurable_mk
  have hBXY' : IndepFun B' (fun ω ↦ (X' ω, Y' ω)) μ :=
    hBXY.congr hB.aemeasurable.ae_eq_mk (hX.ae_eq_mk.prodMk hY.ae_eq_mk)
  have hBX' : IndepFun B' X' μ := hBXY'.comp measurable_id measurable_fst
  have hBY' : IndepFun B' Y' μ := hBXY'.comp measurable_id measurable_snd
  have hinter_ae : (pegramMix B X Y ⁻¹' s : Set Ω) =ᵐ[μ]
      ((B' ⁻¹' {1} ∩ X' ⁻¹' s) ∪ (B' ⁻¹' {0} ∩ Y' ⁻¹' s)) := by
    filter_upwards [ae_zero_or_one_of_hasLaw_bernoulli hB, hB.aemeasurable.ae_eq_mk,
      hX.ae_eq_mk, hY.ae_eq_mk] with ω h01 hωB hωX hωY
    dsimp only [B', X', Y']
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff]
    rcases h01 with h0 | h1
    · have hB'0 : hB.aemeasurable.mk B ω = 0 := hωB.symm.trans h0
      simp [pegramMix_apply, h0, hB'0, hωY]
    · have hB'1 : hB.aemeasurable.mk B ω = 1 := hωB.symm.trans h1
      simp [pegramMix_apply, h1, hB'1, hωX]
  have hdisj : Disjoint (B' ⁻¹' {1} ∩ X' ⁻¹' s) (B' ⁻¹' {0} ∩ Y' ⁻¹' s) :=
    Set.disjoint_left.2 fun _ ⟨h1, _⟩ ⟨h0, _⟩ ↦ by
      simp only [mem_preimage, mem_singleton_iff] at h1 h0; omega
  have hm0 : MeasurableSet (B' ⁻¹' {0} ∩ Y' ⁻¹' s) :=
    (hB' (measurableSet_singleton 0)).inter (hY' hs)
  have hB1_eq : μ (B' ⁻¹' {1}) = ENNReal.ofReal (φ : ℝ) := by
    have hae : (B' ⁻¹' {1} : Set Ω) =ᵐ[μ] B ⁻¹' {1} :=
      hB.aemeasurable.ae_eq_mk.symm.mono fun ω hω ↦ by
        dsimp only [B']; simp [Set.mem_preimage, hω]
    rw [measure_congr hae, measure_preimage_one_of_hasLaw_bernoulli hB]
  have hB0_eq : μ (B' ⁻¹' {0}) = ENNReal.ofReal (1 - (φ : ℝ)) := by
    have hae : (B' ⁻¹' {0} : Set Ω) =ᵐ[μ] B ⁻¹' {0} :=
      hB.aemeasurable.ae_eq_mk.symm.mono fun ω hω ↦ by
        dsimp only [B']; simp [Set.mem_preimage, hω]
    rw [measure_congr hae, measure_preimage_zero_of_hasLaw_bernoulli hB]
  have hX'_eq : μ (X' ⁻¹' s) = μ (X ⁻¹' s) :=
    measure_congr (hX.ae_eq_mk.symm.mono fun ω hω ↦ by
      dsimp only [X']; simp [Set.mem_preimage, hω])
  have hY'_eq : μ (Y' ⁻¹' s) = μ (Y ⁻¹' s) :=
    measure_congr (hY.ae_eq_mk.symm.mono fun ω hω ↦ by
      dsimp only [Y']; simp [Set.mem_preimage, hω])
  rw [measure_congr hinter_ae, measure_union hdisj hm0,
    hBX'.measure_inter_preimage_eq_mul {1} s (measurableSet_singleton 1) hs,
    hBY'.measure_inter_preimage_eq_mul {0} s (measurableSet_singleton 0) hs,
    hB1_eq, hB0_eq, hX'_eq, hY'_eq]

/-- **Probability generating function of Pegram's mixture.** For every $u \in [-1, 1]$,
$G_{(\phi, X) \star (1-\phi, Y)}(u) = \phi\,G_X(u) + (1-\phi)\,G_Y(u)$. -/
theorem pgf_pegramMix [IsProbabilityMeasure μ] {φ : unitInterval}
    {B X Y : Ω → ℕ} (hB : HasLaw B Ber((1 : ℕ), 0, φ) μ)
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hBXY : IndepFun B (fun ω ↦ (X ω, Y ω)) μ) {u : ℝ} (hu : |u| ≤ 1) :
    TauCeti.Probability.pgf (pegramMix B X Y) μ u =
      (φ : ℝ) * TauCeti.Probability.pgf X μ u +
        (1 - (φ : ℝ)) * TauCeti.Probability.pgf Y μ u := by
  have hpow_le {Z : Ω → ℕ} (ω : Ω) : ‖u ^ Z ω‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hu
  have hBX : IndepFun (fun ω ↦ (B ω : ℝ)) (fun ω ↦ u ^ X ω) μ :=
    hBXY.comp (measurable_of_countable _)
      ((measurable_of_countable fun n : ℕ ↦ u ^ n).comp measurable_fst)
  have hBY : IndepFun (fun ω ↦ 1 - (B ω : ℝ)) (fun ω ↦ u ^ Y ω) μ :=
    hBXY.comp (measurable_of_countable fun b : ℕ ↦ 1 - (b : ℝ))
      ((measurable_of_countable fun n : ℕ ↦ u ^ n).comp measurable_snd)
  have huX_int : Integrable (fun ω ↦ u ^ X ω) μ :=
    Integrable.of_bound
      ((measurable_of_countable _).comp_aemeasurable hX).aestronglyMeasurable 1
      (Eventually.of_forall hpow_le)
  have huY_int : Integrable (fun ω ↦ u ^ Y ω) μ :=
    Integrable.of_bound
      ((measurable_of_countable _).comp_aemeasurable hY).aestronglyMeasurable 1
      (Eventually.of_forall hpow_le)
  have hsplit : (fun ω ↦ u ^ pegramMix B X Y ω) =ᵐ[μ]
      fun ω ↦ (B ω : ℝ) * u ^ X ω + (1 - (B ω : ℝ)) * u ^ Y ω := by
    filter_upwards [ae_zero_or_one_of_hasLaw_bernoulli hB] with ω hω
    rcases hω with h | h <;> simp [pegramMix_apply, h]
  simp only [TauCeti.Probability.pgf_def]
  rw [integral_congr_ae hsplit]
  exact integral_bernoulli_linear hB huX_int huY_int hBX hBY

/-- **Integrability of Pegram's mixture.** If $X, Y \in L^1(\mu)$, then `pegramMix B X Y` is
integrable. -/
@[fun_prop]
theorem integrable_pegramMix {B X Y : Ω → ℕ}
    (hB : AEMeasurable B μ) (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hX1 : Integrable (fun ω ↦ (X ω : ℝ)) μ) (hY1 : Integrable (fun ω ↦ (Y ω : ℝ)) μ) :
    Integrable (fun ω ↦ (pegramMix B X Y ω : ℝ)) μ := by
  refine (hX1.add hY1).mono
    (aemeasurable_natCast (aemeasurable_pegramMix hB hX hY)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  by_cases h : B ω = 1 <;> simp [pegramMix_apply, h]

/-- **Expectation of Pegram's mixture.** $\mathbb{E}[M] = \phi\,\mathbb{E}[X] +
(1-\phi)\,\mathbb{E}[Y]$. -/
theorem integral_pegramMix [IsProbabilityMeasure μ] {φ : unitInterval} {B X Y : Ω → ℕ}
    (hB : HasLaw B Ber((1 : ℕ), 0, φ) μ)
    (hBXY : IndepFun B (fun ω ↦ (X ω, Y ω)) μ)
    (hX1 : Integrable (fun ω ↦ (X ω : ℝ)) μ) (hY1 : Integrable (fun ω ↦ (Y ω : ℝ)) μ) :
    ∫ ω, (pegramMix B X Y ω : ℝ) ∂μ =
      (φ : ℝ) * (∫ ω, (X ω : ℝ) ∂μ) + (1 - (φ : ℝ)) * (∫ ω, (Y ω : ℝ) ∂μ) := by
  have hBX : IndepFun (fun ω ↦ (B ω : ℝ)) (fun ω ↦ (X ω : ℝ)) μ :=
    hBXY.comp (measurable_of_countable _) ((measurable_of_countable _).comp measurable_fst)
  have hBY : IndepFun (fun ω ↦ 1 - (B ω : ℝ)) (fun ω ↦ (Y ω : ℝ)) μ :=
    hBXY.comp (measurable_of_countable fun b : ℕ ↦ 1 - (b : ℝ))
      ((measurable_of_countable _).comp measurable_snd)
  rw [integral_congr_ae (pegramMix_cast_ae hB)]
  exact integral_bernoulli_linear hB hX1 hY1 hBX hBY

/-- **Second-moment closure for Pegram's mixture.** If $X, Y \in L^2(\mu)$, then
`pegramMix B X Y` belongs to $L^2(\mu)$. -/
theorem memLp_two_pegramMix {B X Y : Ω → ℕ}
    (hB : AEMeasurable B μ) (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) (hY2 : MemLp (fun ω ↦ (Y ω : ℝ)) 2 μ) :
    MemLp (fun ω ↦ (pegramMix B X Y ω : ℝ)) 2 μ := by
  refine (hX2.add hY2).of_le
    (aemeasurable_natCast (aemeasurable_pegramMix hB hX hY)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  by_cases h : B ω = 1 <;> simp [pegramMix_apply, h]

/-- **Second moment of Pegram's mixture.**
$\mathbb{E}[M^2] = \phi\,\mathbb{E}[X^2] + (1-\phi)\,\mathbb{E}[Y^2]$. -/
theorem integral_sq_pegramMix [IsProbabilityMeasure μ] {φ : unitInterval} {B X Y : Ω → ℕ}
    (hB : HasLaw B Ber((1 : ℕ), 0, φ) μ)
    (hBXY : IndepFun B (fun ω ↦ (X ω, Y ω)) μ)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) (hY2 : MemLp (fun ω ↦ (Y ω : ℝ)) 2 μ) :
    ∫ ω, (pegramMix B X Y ω : ℝ) ^ 2 ∂μ =
      (φ : ℝ) * (∫ ω, (X ω : ℝ) ^ 2 ∂μ) + (1 - (φ : ℝ)) * (∫ ω, (Y ω : ℝ) ^ 2 ∂μ) := by
  have hBX : IndepFun (fun ω ↦ (B ω : ℝ)) (fun ω ↦ (X ω : ℝ) ^ 2) μ :=
    hBXY.comp (measurable_of_countable _)
      ((measurable_of_countable fun n : ℕ ↦ (n : ℝ) ^ 2).comp measurable_fst)
  have hBY : IndepFun (fun ω ↦ 1 - (B ω : ℝ)) (fun ω ↦ (Y ω : ℝ) ^ 2) μ :=
    hBXY.comp (measurable_of_countable fun b : ℕ ↦ 1 - (b : ℝ))
      ((measurable_of_countable fun n : ℕ ↦ (n : ℝ) ^ 2).comp measurable_snd)
  rw [integral_congr_ae (pegramMix_sq_cast_ae hB)]
  exact integral_bernoulli_linear hB hX2.integrable_sq hY2.integrable_sq hBX hBY

/-- **Variance of Pegram's mixture.**
$\mathrm{Var}(M) = \phi\,\mathrm{Var}(X) + (1-\phi)\,\mathrm{Var}(Y) +
\phi(1-\phi)(\mathbb{E}[X] - \mathbb{E}[Y])^2$. -/
theorem variance_pegramMix [IsProbabilityMeasure μ] {φ : unitInterval} {B X Y : Ω → ℕ}
    (hB : HasLaw B Ber((1 : ℕ), 0, φ) μ) (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hBXY : IndepFun B (fun ω ↦ (X ω, Y ω)) μ)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) (hY2 : MemLp (fun ω ↦ (Y ω : ℝ)) 2 μ) :
    Var[fun ω ↦ (pegramMix B X Y ω : ℝ); μ] =
      (φ : ℝ) * Var[fun ω ↦ (X ω : ℝ); μ] + (1 - (φ : ℝ)) * Var[fun ω ↦ (Y ω : ℝ); μ] +
        (φ : ℝ) * (1 - (φ : ℝ)) * ((∫ ω, (X ω : ℝ) ∂μ) - (∫ ω, (Y ω : ℝ) ∂μ)) ^ 2 := by
  have hM2 := memLp_two_pegramMix hB.aemeasurable hX hY hX2 hY2
  rw [variance_eq_sub hM2, variance_eq_sub hX2, variance_eq_sub hY2]
  simp only [Pi.pow_apply]
  rw [integral_sq_pegramMix hB hBXY hX2 hY2,
    integral_pegramMix hB hBXY (hX2.integrable one_le_two) (hY2.integrable one_le_two)]
  ring

/-- **Covariance with an external variable (right argument) for Pegram's mixture.** -/
theorem covariance_pegramMix_right [IsProbabilityMeasure μ] {φ : unitInterval}
    {B X Y : Ω → ℕ} {W : Ω → ℝ}
    (hB : HasLaw B Ber((1 : ℕ), 0, φ) μ) (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hBWXY : IndepFun B (fun ω ↦ (W ω, X ω, Y ω)) μ)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) (hY2 : MemLp (fun ω ↦ (Y ω : ℝ)) 2 μ)
    (hW2 : MemLp W 2 μ) :
    cov[W, fun ω ↦ (pegramMix B X Y ω : ℝ); μ] =
      (φ : ℝ) * cov[W, fun ω ↦ (X ω : ℝ); μ] +
        (1 - (φ : ℝ)) * cov[W, fun ω ↦ (Y ω : ℝ); μ] := by
  have hBXY : IndepFun B (fun ω ↦ (X ω, Y ω)) μ :=
    hBWXY.comp measurable_id measurable_snd
  have hM2 := memLp_two_pegramMix hB.aemeasurable hX hY hX2 hY2
  have hWX_int : Integrable (fun ω ↦ W ω * (X ω : ℝ)) μ := hW2.integrable_mul hX2
  have hWY_int : Integrable (fun ω ↦ W ω * (Y ω : ℝ)) μ := hW2.integrable_mul hY2
  have hBWX : IndepFun (fun ω ↦ (B ω : ℝ)) (fun ω ↦ W ω * (X ω : ℝ)) μ :=
    hBWXY.comp (measurable_of_countable _)
      (measurable_fst.mul ((measurable_of_countable _).comp (measurable_fst.comp measurable_snd)))
  have hBWY : IndepFun (fun ω ↦ 1 - (B ω : ℝ)) (fun ω ↦ W ω * (Y ω : ℝ)) μ :=
    hBWXY.comp (measurable_of_countable fun b : ℕ ↦ 1 - (b : ℝ))
      (measurable_fst.mul ((measurable_of_countable _).comp (measurable_snd.comp measurable_snd)))
  have hprod : (fun ω ↦ W ω * (pegramMix B X Y ω : ℝ)) =ᵐ[μ]
      fun ω ↦ (B ω : ℝ) * (W ω * (X ω : ℝ)) + (1 - (B ω : ℝ)) * (W ω * (Y ω : ℝ)) := by
    filter_upwards [pegramMix_cast_ae hB] with ω hω
    rw [hω]; ring
  have hEprod : ∫ ω, W ω * (pegramMix B X Y ω : ℝ) ∂μ =
      (φ : ℝ) * (∫ ω, W ω * (X ω : ℝ) ∂μ) + (1 - (φ : ℝ)) * (∫ ω, W ω * (Y ω : ℝ) ∂μ) := by
    rw [integral_congr_ae hprod]
    exact integral_bernoulli_linear hB hWX_int hWY_int hBWX hBWY
  rw [covariance_eq_sub_of_memLp hW2 hM2, covariance_eq_sub_of_memLp hW2 hX2,
    covariance_eq_sub_of_memLp hW2 hY2, hEprod,
    integral_pegramMix hB hBXY (hX2.integrable one_le_two) (hY2.integrable one_le_two)]
  ring

/-- **Covariance with an external variable (left argument) for Pegram's mixture.** -/
theorem covariance_pegramMix_left [IsProbabilityMeasure μ] {φ : unitInterval}
    {B X Y : Ω → ℕ} {W : Ω → ℝ}
    (hB : HasLaw B Ber((1 : ℕ), 0, φ) μ) (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hBWXY : IndepFun B (fun ω ↦ (W ω, X ω, Y ω)) μ)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) (hY2 : MemLp (fun ω ↦ (Y ω : ℝ)) 2 μ)
    (hW2 : MemLp W 2 μ) :
    cov[fun ω ↦ (pegramMix B X Y ω : ℝ), W; μ] =
      (φ : ℝ) * cov[fun ω ↦ (X ω : ℝ), W; μ] +
        (1 - (φ : ℝ)) * cov[fun ω ↦ (Y ω : ℝ), W; μ] := by
  rw [covariance_comm, covariance_comm (fun ω ↦ (X ω : ℝ)) W,
    covariance_comm (fun ω ↦ (Y ω : ℝ)) W]
  exact covariance_pegramMix_right hB hX hY hBWXY hX2 hY2 hW2

end PegramMixture

/-! ### 3. Generalized binomial thinning ($\alpha \circ_\theta X$) -/

section GeneralizedBinomialThinning

/-- Lower component thinning parameter $\alpha(1 - \theta) \in [0, 1]$ for generalized binomial
thinning $\alpha \circ_\theta X$. -/
def genBinomProbLow (α θ : unitInterval) : unitInterval :=
  ⟨(α : ℝ) * (1 - (θ : ℝ)),
    mul_nonneg α.2.1 (sub_nonneg.mpr θ.2.2),
    by nlinarith [α.2.1, α.2.2, θ.2.1, θ.2.2]⟩

/-- Coercion of `genBinomProbLow` to `ℝ`. -/
@[simp]
theorem coe_genBinomProbLow (α θ : unitInterval) :
    ((genBinomProbLow α θ : unitInterval) : ℝ) = (α : ℝ) * (1 - (θ : ℝ)) := by
  unfold genBinomProbLow; rfl

/-- Upper component thinning parameter $\alpha(1 - \theta) + \theta \in [0, 1]$ for generalized
binomial thinning $\alpha \circ_\theta X$. -/
def genBinomProbHigh (α θ : unitInterval) : unitInterval :=
  ⟨(α : ℝ) * (1 - (θ : ℝ)) + (θ : ℝ),
    add_nonneg (mul_nonneg α.2.1 (sub_nonneg.mpr θ.2.2)) θ.2.1,
    by nlinarith [α.2.1, α.2.2, θ.2.1, θ.2.2]⟩

/-- Coercion of `genBinomProbHigh` to `ℝ`. -/
@[simp]
theorem coe_genBinomProbHigh (α θ : unitInterval) :
    ((genBinomProbHigh α θ : unitInterval) : ℝ) = (α : ℝ) * (1 - (θ : ℝ)) + (θ : ℝ) := by
  unfold genBinomProbHigh; rfl

variable {Ω : Type*}

/-- **Generalized binomial thinning operator** $\alpha \circ_\theta X$, mixing a low-rate
component `countSum X Z₁` (selected when `B ≠ 1`, probability $1 - \alpha$) with a high-rate
component `countSum X Z₂` (selected when `B = 1`, probability $\alpha$). -/
def genBinomThin (X B : Ω → ℕ) (Z₁ Z₂ : ℕ → Ω → ℕ) (ω : Ω) : ℕ :=
  pegramMix B (countSum X Z₂) (countSum X Z₁) ω

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.genBinomThin`. -/
@[grind =]
theorem genBinomThin_apply (X B : Ω → ℕ) (Z₁ Z₂ : ℕ → Ω → ℕ) (ω : Ω) :
    genBinomThin X B Z₁ Z₂ ω = pegramMix B (countSum X Z₂) (countSum X Z₁) ω := by
  unfold genBinomThin; rfl

/-- Generalized binomial thinning of the zero count vanishes identically. -/
@[simp]
theorem genBinomThin_zero_left (B : Ω → ℕ) (Z₁ Z₂ : ℕ → Ω → ℕ) :
    genBinomThin 0 B Z₁ Z₂ = 0 := by
  ext ω; simp [genBinomThin_apply]

variable [MeasurableSpace Ω]

/-- `PaperLib.ProbabilityTheory.genBinomThin` is measurable whenever `X`, `B`, and all `Z₁ r`,
`Z₂ r` are measurable. -/
@[fun_prop]
theorem measurable_genBinomThin {X B : Ω → ℕ} {Z₁ Z₂ : ℕ → Ω → ℕ}
    (hX : Measurable X) (hB : Measurable B)
    (hZ₁ : ∀ r, Measurable (Z₁ r)) (hZ₂ : ∀ r, Measurable (Z₂ r)) :
    Measurable (genBinomThin X B Z₁ Z₂) :=
  measurable_pegramMix hB (measurable_countSum hX hZ₂) (measurable_countSum hX hZ₁)

/-- `PaperLib.ProbabilityTheory.genBinomThin` is almost everywhere measurable whenever `X`, `B`,
and all `Z₁ r`, `Z₂ r` are almost everywhere measurable. -/
@[fun_prop]
theorem aemeasurable_genBinomThin {μ : Measure Ω} {X B : Ω → ℕ} {Z₁ Z₂ : ℕ → Ω → ℕ}
    (hX : AEMeasurable X μ) (hB : AEMeasurable B μ)
    (hZ₁ : ∀ r, AEMeasurable (Z₁ r) μ) (hZ₂ : ∀ r, AEMeasurable (Z₂ r) μ) :
    AEMeasurable (genBinomThin X B Z₁ Z₂) μ :=
  aemeasurable_pegramMix hB (aemeasurable_countSum hX hZ₂) (aemeasurable_countSum hX hZ₁)

variable {μ : Measure Ω}

/-- **Domination by the base count.** Generalized binomial thinning satisfies
$\alpha \circ_\theta X \le X$ almost surely. -/
theorem genBinomThin_le_ae {α θ : unitInterval} {X B : Ω → ℕ} {Z₁ Z₂ : ℕ → Ω → ℕ}
    (hZ₁ : ∀ r, HasLaw (Z₁ r) Ber((1 : ℕ), 0, genBinomProbLow α θ) μ)
    (hZ₂ : ∀ r, HasLaw (Z₂ r) Ber((1 : ℕ), 0, genBinomProbHigh α θ) μ) :
    genBinomThin X B Z₁ Z₂ ≤ᵐ[μ] X := by
  filter_upwards [countSum_bernoulli_le_ae (X := X) hZ₁,
    countSum_bernoulli_le_ae (X := X) hZ₂] with ω h1 h2
  rw [genBinomThin_apply, pegramMix_apply]
  split_ifs
  · exact h2
  · exact h1

/-- **Conditional law of generalized binomial thinning.** Conditioned on $\{X = n\}$ of positive
probability, `genBinomThin X B Z₁ Z₂` has the two-component binomial mixture law
$(1-\alpha)\,\mathrm{Bin}(n, \alpha(1-\theta)) +
\alpha\,\mathrm{Bin}(n, \alpha(1-\theta)+\theta)$. -/
theorem hasLaw_genBinomThin_cond [IsProbabilityMeasure μ] {α θ : unitInterval}
    {X B : Ω → ℕ} {Z₁ Z₂ : ℕ → Ω → ℕ}
    (hX : AEMeasurable X μ) (hB : HasLaw B Ber((1 : ℕ), 0, α) μ)
    (hZ₁ : ∀ r, HasLaw (Z₁ r) Ber((1 : ℕ), 0, genBinomProbLow α θ) μ) (hZ₁i : iIndepFun Z₁ μ)
    (hZ₂ : ∀ r, HasLaw (Z₂ r) Ber((1 : ℕ), 0, genBinomProbHigh α θ) μ) (hZ₂i : iIndepFun Z₂ μ)
    (hX_ind : IndepFun X (fun ω ↦ (B ω, (fun r ↦ Z₁ r ω, fun r ↦ Z₂ r ω))) μ)
    (hB_ind : IndepFun B (fun ω ↦ (fun r ↦ Z₁ r ω, fun r ↦ Z₂ r ω)) μ)
    {n : ℕ} (hn : μ {ω | X ω = n} ≠ 0) :
    HasLaw (genBinomThin X B Z₁ Z₂)
      ((ENNReal.ofReal (1 - (α : ℝ))) • binomial n (genBinomProbLow α θ) +
        (ENNReal.ofReal (α : ℝ)) • binomial n (genBinomProbHigh α θ))
      (cond μ {ω | X ω = n}) := by
  let ν := cond μ {ω | X ω = n}
  have _ : IsProbabilityMeasure ν := cond_isProbabilityMeasure hn
  let Zpair : Ω → (ℕ → ℕ) × (ℕ → ℕ) := fun ω ↦ (fun r ↦ Z₁ r ω, fun r ↦ Z₂ r ω)
  have hZpair_m : AEMeasurable Zpair μ :=
    (aemeasurable_pi_iff.2 fun r ↦ (hZ₁ r).aemeasurable).prodMk
      (aemeasurable_pi_iff.2 fun r ↦ (hZ₂ r).aemeasurable)
  have hS₁ : HasLaw (countSum X Z₁) (binomial n (genBinomProbLow α θ)) ν :=
    hasLaw_countSum_bernoulli_cond hX hZ₁
      (hX_ind.comp measurable_id (measurable_fst.comp measurable_snd)) hZ₁i hn
  have hS₂ : HasLaw (countSum X Z₂) (binomial n (genBinomProbHigh α θ)) ν :=
    hasLaw_countSum_bernoulli_cond hX hZ₂
      (hX_ind.comp measurable_id (measurable_snd.comp measurable_snd)) hZ₂i hn
  have hT_cond : HasLaw (fun ω ↦ (B ω, Zpair ω))
      (Ber((1 : ℕ), 0, α).prod (μ.map Zpair)) ν := by
    have hcond := hasLaw_of_cond_of_indepFun hX (hB.aemeasurable.prodMk hZpair_m)
      hX_ind (measurableSet_singleton n) hn
    have hprod := hB_ind.hasLaw_prod hB ⟨hZpair_m, rfl⟩
    exact ⟨hcond.aemeasurable, hcond.map_eq.trans hprod.map_eq⟩
  have _ : IsProbabilityMeasure (μ.map Zpair) :=
    (Measure.isProbabilityMeasure_map_iff hZpair_m).mpr inferInstance
  have hB_cond : HasLaw B Ber((1 : ℕ), 0, α) ν := by
    refine ⟨measurable_fst.comp_aemeasurable hT_cond.aemeasurable, ?_⟩
    have hcomp : Prod.fst ∘ (fun ω ↦ (B ω, Zpair ω)) = B := rfl
    rw [← hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        hT_cond.aemeasurable,
      hT_cond.map_eq, Measure.map_fst_prod, measure_univ, one_smul]
  have hZ_cond : HasLaw Zpair (μ.map Zpair) ν := by
    refine ⟨measurable_snd.comp_aemeasurable hT_cond.aemeasurable, ?_⟩
    have hcomp : Prod.snd ∘ (fun ω ↦ (B ω, Zpair ω)) = Zpair := rfl
    rw [← hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
        hT_cond.aemeasurable,
      hT_cond.map_eq, Measure.map_snd_prod, measure_univ, one_smul, hcomp]
  have hBZ_cond_ind : IndepFun B Zpair ν := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have hpre : B ⁻¹' s ∩ Zpair ⁻¹' t = (fun ω ↦ (B ω, Zpair ω)) ⁻¹' (s ×ˢ t) := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hT_cond.aemeasurable (hs.prod ht),
      hT_cond.map_eq, Measure.prod_prod, ← hB_cond.map_eq, ← hZ_cond.map_eq,
      Measure.map_apply_of_aemeasurable hB_cond.aemeasurable hs,
      Measure.map_apply_of_aemeasurable hZ_cond.aemeasurable ht]
  have hX_ae_n : X =ᵐ[ν] fun _ ↦ n := by
    rw [EventuallyEq, ae_iff]
    have hnull : NullMeasurableSet {ω | X ω = n} μ :=
      hX.nullMeasurable (measurableSet_singleton n)
    change (cond μ {ω | X ω = n}) {ω | X ω ≠ n} = 0
    rw [_root_.ProbabilityTheory.cond, smul_apply, Measure.restrict_apply₀' hnull]
    have hempty : {ω | X ω ≠ n} ∩ {ω | X ω = n} = ∅ := by ext ω; simp
    simp [hempty]
  let S₂n : Ω → ℕ := fun ω ↦ ∑ r ∈ Finset.range n, Z₂ r ω
  let S₁n : Ω → ℕ := fun ω ↦ ∑ r ∈ Finset.range n, Z₁ r ω
  have hS₂_ae : countSum X Z₂ =ᵐ[ν] S₂n :=
    hX_ae_n.mono fun ω hω ↦ by simp [countSum_apply, hω, S₂n]
  have hS₁_ae : countSum X Z₁ =ᵐ[ν] S₁n :=
    hX_ae_n.mono fun ω hω ↦ by simp [countSum_apply, hω, S₁n]
  have hBS_n : IndepFun B (fun ω ↦ (S₂n ω, S₁n ω)) ν := by
    let g : (ℕ → ℕ) × (ℕ → ℕ) → ℕ × ℕ :=
      fun p ↦ (∑ r ∈ Finset.range n, p.2 r, ∑ r ∈ Finset.range n, p.1 r)
    have hg : Measurable g :=
      (Finset.measurable_sum (Finset.range n) fun r _ ↦
        (measurable_pi_apply r).comp measurable_snd).prodMk
      (Finset.measurable_sum (Finset.range n) fun r _ ↦
        (measurable_pi_apply r).comp measurable_fst)
    exact hBZ_cond_ind.comp measurable_id hg
  have hBS : IndepFun B (fun ω ↦ (countSum X Z₂ ω, countSum X Z₁ ω)) ν :=
    hBS_n.congr EventuallyEq.rfl (hS₂_ae.symm.prodMk hS₁_ae.symm)
  have hmix := hasLaw_pegramMix hB_cond hS₂.aemeasurable hS₁.aemeasurable hBS
  rwa [hS₁.map_eq, hS₂.map_eq, add_comm] at hmix

private lemma indepFun_genBinom_pegram [IsProbabilityMeasure μ]
    {X B : Ω → ℕ} {Z₁ Z₂ : ℕ → Ω → ℕ}
    (hX : AEMeasurable X μ) (hB : AEMeasurable B μ)
    (hZ₁ : ∀ r, AEMeasurable (Z₁ r) μ) (hZ₂ : ∀ r, AEMeasurable (Z₂ r) μ)
    (hX_ind : IndepFun X (fun ω ↦ (B ω, (fun r ↦ Z₁ r ω, fun r ↦ Z₂ r ω))) μ)
    (hB_ind : IndepFun B (fun ω ↦ (fun r ↦ Z₁ r ω, fun r ↦ Z₂ r ω)) μ) :
    IndepFun B (fun ω ↦ (countSum X Z₂ ω, countSum X Z₁ ω)) μ := by
  have hZ_pi : AEMeasurable (fun ω ↦ (fun r ↦ Z₁ r ω, fun r ↦ Z₂ r ω)) μ :=
    (aemeasurable_pi_iff.2 hZ₁).prodMk (aemeasurable_pi_iff.2 hZ₂)
  have hB_XZ := indepFun_middle_of_indepFun_fst_snd hX hB hZ_pi hX_ind hB_ind
  let g : ℕ × ((ℕ → ℕ) × (ℕ → ℕ)) → ℕ × ℕ := fun p ↦
    (∑ r ∈ Finset.range p.1, p.2.2 r, ∑ r ∈ Finset.range p.1, p.2.1 r)
  have hg : Measurable g :=
    measurable_from_prod_countable_right fun n ↦
      (Finset.measurable_sum (Finset.range n) fun r _ ↦
        (measurable_pi_apply r).comp measurable_snd).prodMk
      (Finset.measurable_sum (Finset.range n) fun r _ ↦
        (measurable_pi_apply r).comp measurable_fst)
  simpa only [Function.comp_def, id_eq, g, countSum_apply] using hB_XZ.comp measurable_id hg

private lemma genBinom_indep_triple [IsProbabilityMeasure μ]
    {X B : Ω → ℕ} {Z₁ Z₂ : ℕ → Ω → ℕ}
    (hX : AEMeasurable X μ) (hB : AEMeasurable B μ)
    (hZ₁ : ∀ r, AEMeasurable (Z₁ r) μ) (hZ₂ : ∀ r, AEMeasurable (Z₂ r) μ)
    (hX_ind : IndepFun X (fun ω ↦ (B ω, (fun r ↦ Z₁ r ω, fun r ↦ Z₂ r ω))) μ)
    (hB_ind : IndepFun B (fun ω ↦ (fun r ↦ Z₁ r ω, fun r ↦ Z₂ r ω)) μ) :
    IndepFun X (fun ω r ↦ Z₁ r ω) μ ∧
      IndepFun X (fun ω r ↦ Z₂ r ω) μ ∧
      IndepFun B (fun ω ↦ (countSum X Z₂ ω, countSum X Z₁ ω)) μ :=
  ⟨hX_ind.comp measurable_id (measurable_fst.comp measurable_snd),
    hX_ind.comp measurable_id (measurable_snd.comp measurable_snd),
    indepFun_genBinom_pegram hX hB hZ₁ hZ₂ hX_ind hB_ind⟩

/-- **Probability generating function of generalized binomial thinning.** For every
$u \in [-1, 1]$,
$G_{\alpha \circ_\theta X}(u) = (1 - \alpha)\,G_X(1 + \alpha(1-\theta)(u - 1)) +
\alpha\,G_X(1 + (\alpha(1-\theta)+\theta)(u - 1))$. -/
theorem pgf_genBinomThin [IsProbabilityMeasure μ] {α θ : unitInterval}
    {X B : Ω → ℕ} {Z₁ Z₂ : ℕ → Ω → ℕ}
    (hX : AEMeasurable X μ) (hB : HasLaw B Ber((1 : ℕ), 0, α) μ)
    (hZ₁ : ∀ r, HasLaw (Z₁ r) Ber((1 : ℕ), 0, genBinomProbLow α θ) μ) (hZ₁i : iIndepFun Z₁ μ)
    (hZ₂ : ∀ r, HasLaw (Z₂ r) Ber((1 : ℕ), 0, genBinomProbHigh α θ) μ) (hZ₂i : iIndepFun Z₂ μ)
    (hX_ind : IndepFun X (fun ω ↦ (B ω, (fun r ↦ Z₁ r ω, fun r ↦ Z₂ r ω))) μ)
    (hB_ind : IndepFun B (fun ω ↦ (fun r ↦ Z₁ r ω, fun r ↦ Z₂ r ω)) μ)
    {u : ℝ} (hu : |u| ≤ 1) :
    TauCeti.Probability.pgf (genBinomThin X B Z₁ Z₂) μ u =
      (1 - (α : ℝ)) * TauCeti.Probability.pgf X μ
          (1 + ((genBinomProbLow α θ : unitInterval) : ℝ) * (u - 1)) +
        (α : ℝ) * TauCeti.Probability.pgf X μ
          (1 + ((genBinomProbHigh α θ : unitInterval) : ℝ) * (u - 1)) := by
  obtain ⟨hXZ₁, hXZ₂, hBS⟩ := genBinom_indep_triple hX hB.aemeasurable
    (fun r ↦ (hZ₁ r).aemeasurable) (fun r ↦ (hZ₂ r).aemeasurable) hX_ind hB_ind
  have hgen : genBinomThin X B Z₁ Z₂ = pegramMix B (countSum X Z₂) (countSum X Z₁) :=
    funext (genBinomThin_apply X B Z₁ Z₂)
  rw [hgen, pgf_pegramMix hB
      (aemeasurable_countSum hX fun r ↦ (hZ₂ r).aemeasurable)
      (aemeasurable_countSum hX fun r ↦ (hZ₁ r).aemeasurable) hBS hu,
    pgf_countSum_bernoulli hX hZ₁ hXZ₁ hZ₁i hu, pgf_countSum_bernoulli hX hZ₂ hXZ₂ hZ₂i hu,
    add_comm]

/-- **Integrability of generalized binomial thinning.** If $X \in L^1(\mu)$, then
`genBinomThin X B Z₁ Z₂` is integrable. -/
theorem integrable_genBinomThin {α θ : unitInterval}
    {X B : Ω → ℕ} {Z₁ Z₂ : ℕ → Ω → ℕ}
    (hX : AEMeasurable X μ) (hB : AEMeasurable B μ)
    (hZ₁ : ∀ r, HasLaw (Z₁ r) Ber((1 : ℕ), 0, genBinomProbLow α θ) μ)
    (hZ₂ : ∀ r, HasLaw (Z₂ r) Ber((1 : ℕ), 0, genBinomProbHigh α θ) μ)
    (hX1 : Integrable (fun ω ↦ (X ω : ℝ)) μ) :
    Integrable (fun ω ↦ (genBinomThin X B Z₁ Z₂ ω : ℝ)) μ :=
  integrable_pegramMix hB
    (aemeasurable_countSum hX fun r ↦ (hZ₂ r).aemeasurable)
    (aemeasurable_countSum hX fun r ↦ (hZ₁ r).aemeasurable)
    (integrable_countSum_bernoulli hX hZ₂ hX1) (integrable_countSum_bernoulli hX hZ₁ hX1)

/-- **Expectation of generalized binomial thinning.**
$\mathbb{E}[\alpha \circ_\theta X] = \alpha\,\mathbb{E}[X]$. -/
theorem integral_genBinomThin [IsProbabilityMeasure μ] {α θ : unitInterval}
    {X B : Ω → ℕ} {Z₁ Z₂ : ℕ → Ω → ℕ}
    (hX : AEMeasurable X μ) (hB : HasLaw B Ber((1 : ℕ), 0, α) μ)
    (hZ₁ : ∀ r, HasLaw (Z₁ r) Ber((1 : ℕ), 0, genBinomProbLow α θ) μ)
    (hZ₂ : ∀ r, HasLaw (Z₂ r) Ber((1 : ℕ), 0, genBinomProbHigh α θ) μ)
    (hX_ind : IndepFun X (fun ω ↦ (B ω, (fun r ↦ Z₁ r ω, fun r ↦ Z₂ r ω))) μ)
    (hB_ind : IndepFun B (fun ω ↦ (fun r ↦ Z₁ r ω, fun r ↦ Z₂ r ω)) μ)
    (hX1 : Integrable (fun ω ↦ (X ω : ℝ)) μ) :
    ∫ ω, (genBinomThin X B Z₁ Z₂ ω : ℝ) ∂μ = (α : ℝ) * ∫ ω, (X ω : ℝ) ∂μ := by
  obtain ⟨hXZ₁, hXZ₂, hBS⟩ := genBinom_indep_triple hX hB.aemeasurable
    (fun r ↦ (hZ₁ r).aemeasurable) (fun r ↦ (hZ₂ r).aemeasurable) hX_ind hB_ind
  simp_rw [genBinomThin_apply]
  rw [integral_pegramMix hB hBS
      (integrable_countSum_bernoulli hX hZ₂ hX1) (integrable_countSum_bernoulli hX hZ₁ hX1),
    integral_countSum_bernoulli hX hZ₂ hXZ₂ hX1,
    integral_countSum_bernoulli hX hZ₁ hXZ₁ hX1,
    coe_genBinomProbHigh, coe_genBinomProbLow]
  ring

/-- **Second-moment closure for generalized binomial thinning.** If $X \in L^2(\mu)$, then
`genBinomThin X B Z₁ Z₂` belongs to $L^2(\mu)$. -/
theorem memLp_two_genBinomThin {α θ : unitInterval}
    {X B : Ω → ℕ} {Z₁ Z₂ : ℕ → Ω → ℕ}
    (hX : AEMeasurable X μ) (hB : AEMeasurable B μ)
    (hZ₁ : ∀ r, HasLaw (Z₁ r) Ber((1 : ℕ), 0, genBinomProbLow α θ) μ)
    (hZ₂ : ∀ r, HasLaw (Z₂ r) Ber((1 : ℕ), 0, genBinomProbHigh α θ) μ)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) :
    MemLp (fun ω ↦ (genBinomThin X B Z₁ Z₂ ω : ℝ)) 2 μ :=
  memLp_two_pegramMix hB
    (aemeasurable_countSum hX fun r ↦ (hZ₂ r).aemeasurable)
    (aemeasurable_countSum hX fun r ↦ (hZ₁ r).aemeasurable)
    (memLp_two_countSum_bernoulli hX hZ₂ hX2) (memLp_two_countSum_bernoulli hX hZ₁ hX2)

/-- **Variance of generalized binomial thinning.** For $X \in L^2(\mu)$,
$\mathrm{Var}(\alpha \circ_\theta X) = \alpha(1-\alpha)(1-\theta^2)\,\mathbb{E}[X] +
\alpha(1-\alpha)\theta^2\,\mathbb{E}[X^2] + \alpha^2\,\mathrm{Var}(X)$. -/
theorem variance_genBinomThin [IsProbabilityMeasure μ] {α θ : unitInterval}
    {X B : Ω → ℕ} {Z₁ Z₂ : ℕ → Ω → ℕ}
    (hX : AEMeasurable X μ) (hB : HasLaw B Ber((1 : ℕ), 0, α) μ)
    (hZ₁ : ∀ r, HasLaw (Z₁ r) Ber((1 : ℕ), 0, genBinomProbLow α θ) μ) (hZ₁i : iIndepFun Z₁ μ)
    (hZ₂ : ∀ r, HasLaw (Z₂ r) Ber((1 : ℕ), 0, genBinomProbHigh α θ) μ) (hZ₂i : iIndepFun Z₂ μ)
    (hX_ind : IndepFun X (fun ω ↦ (B ω, (fun r ↦ Z₁ r ω, fun r ↦ Z₂ r ω))) μ)
    (hB_ind : IndepFun B (fun ω ↦ (fun r ↦ Z₁ r ω, fun r ↦ Z₂ r ω)) μ)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) :
    Var[fun ω ↦ (genBinomThin X B Z₁ Z₂ ω : ℝ); μ] =
      (α : ℝ) * (1 - (α : ℝ)) * (1 - (θ : ℝ) ^ 2) * (∫ ω, (X ω : ℝ) ∂μ) +
        (α : ℝ) * (1 - (α : ℝ)) * (θ : ℝ) ^ 2 * (∫ ω, (X ω : ℝ) ^ 2 ∂μ) +
        (α : ℝ) ^ 2 * Var[fun ω ↦ (X ω : ℝ); μ] := by
  obtain ⟨hXZ₁, hXZ₂, hBS⟩ := genBinom_indep_triple hX hB.aemeasurable
    (fun r ↦ (hZ₁ r).aemeasurable) (fun r ↦ (hZ₂ r).aemeasurable) hX_ind hB_ind
  have hX1 := hX2.integrable one_le_two
  simp_rw [genBinomThin_apply]
  rw [variance_pegramMix hB
      (aemeasurable_countSum hX fun r ↦ (hZ₂ r).aemeasurable)
      (aemeasurable_countSum hX fun r ↦ (hZ₁ r).aemeasurable) hBS
      (memLp_two_countSum_bernoulli hX hZ₂ hX2) (memLp_two_countSum_bernoulli hX hZ₁ hX2),
    variance_countSum_bernoulli hX hZ₂ hXZ₂ hZ₂i hX2,
    variance_countSum_bernoulli hX hZ₁ hXZ₁ hZ₁i hX2,
    integral_countSum_bernoulli hX hZ₂ hXZ₂ hX1,
    integral_countSum_bernoulli hX hZ₁ hXZ₁ hX1,
    variance_eq_sub hX2]
  simp only [Pi.pow_apply, coe_genBinomProbHigh, coe_genBinomProbLow]
  ring

/-- **Overdispersion decomposition of generalized binomial variance.**
$\mathrm{Var}(\alpha \circ_\theta X) = \alpha(1-\alpha)\,\mathbb{E}[X] +
\alpha^2\,\mathrm{Var}(X) + \alpha(1-\alpha)\theta^2\,\mathbb{E}[X(X-1)]$. -/
theorem variance_genBinomThin_eq_binom_add [IsProbabilityMeasure μ] {α θ : unitInterval}
    {X B : Ω → ℕ} {Z₁ Z₂ : ℕ → Ω → ℕ}
    (hX : AEMeasurable X μ) (hB : HasLaw B Ber((1 : ℕ), 0, α) μ)
    (hZ₁ : ∀ r, HasLaw (Z₁ r) Ber((1 : ℕ), 0, genBinomProbLow α θ) μ) (hZ₁i : iIndepFun Z₁ μ)
    (hZ₂ : ∀ r, HasLaw (Z₂ r) Ber((1 : ℕ), 0, genBinomProbHigh α θ) μ) (hZ₂i : iIndepFun Z₂ μ)
    (hX_ind : IndepFun X (fun ω ↦ (B ω, (fun r ↦ Z₁ r ω, fun r ↦ Z₂ r ω))) μ)
    (hB_ind : IndepFun B (fun ω ↦ (fun r ↦ Z₁ r ω, fun r ↦ Z₂ r ω)) μ)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) :
    Var[fun ω ↦ (genBinomThin X B Z₁ Z₂ ω : ℝ); μ] =
      (α : ℝ) * (1 - (α : ℝ)) * (∫ ω, (X ω : ℝ) ∂μ) +
        (α : ℝ) ^ 2 * Var[fun ω ↦ (X ω : ℝ); μ] +
        (α : ℝ) * (1 - (α : ℝ)) * (θ : ℝ) ^ 2 * ∫ ω, (X ω : ℝ) * ((X ω : ℝ) - 1) ∂μ := by
  have hsub : ∫ ω, (X ω : ℝ) * ((X ω : ℝ) - 1) ∂μ =
      (∫ ω, (X ω : ℝ) ^ 2 ∂μ) - (∫ ω, (X ω : ℝ) ∂μ) := by
    have hpt : (fun ω ↦ (X ω : ℝ) * ((X ω : ℝ) - 1)) =
        fun ω ↦ (X ω : ℝ) ^ 2 - (X ω : ℝ) := funext fun ω ↦ by ring
    rw [hpt, integral_sub hX2.integrable_sq (hX2.integrable one_le_two)]
  rw [variance_genBinomThin hX hB hZ₁ hZ₁i hZ₂ hZ₂i hX_ind hB_ind hX2, hsub]
  ring

/-- **Covariance with an external variable (right argument) for generalized binomial thinning.** -/
theorem covariance_genBinomThin_right [IsProbabilityMeasure μ] {α θ : unitInterval}
    {X B : Ω → ℕ} {Z₁ Z₂ : ℕ → Ω → ℕ} {W : Ω → ℝ}
    (hX : AEMeasurable X μ) (hB : HasLaw B Ber((1 : ℕ), 0, α) μ)
    (hZ₁ : ∀ r, HasLaw (Z₁ r) Ber((1 : ℕ), 0, genBinomProbLow α θ) μ)
    (hZ₂ : ∀ r, HasLaw (Z₂ r) Ber((1 : ℕ), 0, genBinomProbHigh α θ) μ)
    (hW : AEMeasurable W μ)
    (hXW_ind : IndepFun (fun ω ↦ (X ω, W ω)) (fun ω ↦ (B ω, (fun r ↦ Z₁ r ω, fun r ↦ Z₂ r ω))) μ)
    (hB_ind : IndepFun B (fun ω ↦ (fun r ↦ Z₁ r ω, fun r ↦ Z₂ r ω)) μ)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) (hW2 : MemLp W 2 μ) :
    cov[W, fun ω ↦ (genBinomThin X B Z₁ Z₂ ω : ℝ); μ] =
      (α : ℝ) * cov[W, fun ω ↦ (X ω : ℝ); μ] := by
  have hZ₁m := fun r ↦ (hZ₁ r).aemeasurable
  have hZ₂m := fun r ↦ (hZ₂ r).aemeasurable
  have hZ_pi : AEMeasurable (fun ω ↦ (fun r ↦ Z₁ r ω, fun r ↦ Z₂ r ω)) μ :=
    (aemeasurable_pi_iff.2 hZ₁m).prodMk (aemeasurable_pi_iff.2 hZ₂m)
  have hB_XWZ := indepFun_middle_of_indepFun_fst_snd (hX.prodMk hW) hB.aemeasurable hZ_pi
    hXW_ind hB_ind
  have hBWSS : IndepFun B (fun ω ↦ (W ω, countSum X Z₂ ω, countSum X Z₁ ω)) μ := by
    let φ : (ℕ × ℝ) × ((ℕ → ℕ) × (ℕ → ℕ)) → ℝ × ℕ × ℕ := fun p ↦
      (p.1.2, ∑ r ∈ Finset.range p.1.1, p.2.2 r, ∑ r ∈ Finset.range p.1.1, p.2.1 r)
    have hφ : Measurable φ := by
      let ψ : ℕ × (ℝ × ((ℕ → ℕ) × (ℕ → ℕ))) → ℝ × ℕ × ℕ := fun q ↦
        (q.2.1, ∑ r ∈ Finset.range q.1, q.2.2.2 r, ∑ r ∈ Finset.range q.1, q.2.2.1 r)
      have hψ : Measurable ψ := measurable_from_prod_countable_right fun n ↦
        measurable_fst.prodMk
          ((Finset.measurable_sum (Finset.range n) fun r _ ↦
            (measurable_pi_apply r).comp (measurable_snd.comp measurable_snd)).prodMk
          (Finset.measurable_sum (Finset.range n) fun r _ ↦
            (measurable_pi_apply r).comp (measurable_fst.comp measurable_snd)))
      have hcomp : φ = ψ ∘ fun p : (ℕ × ℝ) × ((ℕ → ℕ) × (ℕ → ℕ)) ↦ (p.1.1, (p.1.2, p.2)) :=
        rfl
      rw [hcomp]
      exact hψ.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    simpa only [Function.comp_def, id_eq, φ, countSum_apply] using hB_XWZ.comp measurable_id hφ
  have hXWZ₁ : IndepFun (fun ω ↦ (X ω, W ω)) (fun ω r ↦ Z₁ r ω) μ :=
    hXW_ind.comp measurable_id (measurable_fst.comp measurable_snd)
  have hXWZ₂ : IndepFun (fun ω ↦ (X ω, W ω)) (fun ω r ↦ Z₂ r ω) μ :=
    hXW_ind.comp measurable_id (measurable_snd.comp measurable_snd)
  simp_rw [genBinomThin_apply]
  rw [covariance_pegramMix_right hB
      (aemeasurable_countSum hX hZ₂m) (aemeasurable_countSum hX hZ₁m) hBWSS
      (memLp_two_countSum_bernoulli hX hZ₂ hX2) (memLp_two_countSum_bernoulli hX hZ₁ hX2) hW2,
    covariance_countSum_bernoulli_right hX hZ₂ hW hXWZ₂ hX2 hW2,
    covariance_countSum_bernoulli_right hX hZ₁ hW hXWZ₁ hX2 hW2,
    coe_genBinomProbHigh, coe_genBinomProbLow]
  ring

/-- **Covariance with an external variable (left argument) for generalized binomial thinning.** -/
theorem covariance_genBinomThin_left [IsProbabilityMeasure μ] {α θ : unitInterval}
    {X B : Ω → ℕ} {Z₁ Z₂ : ℕ → Ω → ℕ} {W : Ω → ℝ}
    (hX : AEMeasurable X μ) (hB : HasLaw B Ber((1 : ℕ), 0, α) μ)
    (hZ₁ : ∀ r, HasLaw (Z₁ r) Ber((1 : ℕ), 0, genBinomProbLow α θ) μ)
    (hZ₂ : ∀ r, HasLaw (Z₂ r) Ber((1 : ℕ), 0, genBinomProbHigh α θ) μ)
    (hW : AEMeasurable W μ)
    (hXW_ind : IndepFun (fun ω ↦ (X ω, W ω)) (fun ω ↦ (B ω, (fun r ↦ Z₁ r ω, fun r ↦ Z₂ r ω))) μ)
    (hB_ind : IndepFun B (fun ω ↦ (fun r ↦ Z₁ r ω, fun r ↦ Z₂ r ω)) μ)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) (hW2 : MemLp W 2 μ) :
    cov[fun ω ↦ (genBinomThin X B Z₁ Z₂ ω : ℝ), W; μ] =
      (α : ℝ) * cov[fun ω ↦ (X ω : ℝ), W; μ] := by
  rw [covariance_comm, covariance_comm (fun ω ↦ (X ω : ℝ)) W]
  exact covariance_genBinomThin_right hX hB hZ₁ hZ₂ hW hXW_ind hB_ind hX2 hW2

end GeneralizedBinomialThinning

/-! ### 4. Negative-binomial thinning ($\alpha \ast X$) -/

section NegativeBinomialThinning

/-- Success probability $1 / (1 + \alpha) \in (0, 1]$ of the geometric counting series for
negative-binomial thinning $\alpha \ast X$ ($\alpha \ge 0$). -/
def nbThinProb (α : ℝ≥0) : unitInterval :=
  ⟨1 / (1 + (α : ℝ)),
    div_nonneg zero_le_one (by positivity),
    div_le_one_of_le₀ (le_add_of_nonneg_right α.coe_nonneg) (by positivity)⟩

/-- Coercion of `nbThinProb` to `ℝ`. -/
@[simp]
theorem coe_nbThinProb (α : ℝ≥0) :
    ((nbThinProb α : unitInterval) : ℝ) = 1 / (1 + (α : ℝ)) := by
  unfold nbThinProb; rfl

private lemma nbThinProb_ne_zero (α : ℝ≥0) : nbThinProb α ≠ 0 := by
  intro h
  have hval := congrArg Subtype.val h
  change 1 / (1 + (α : ℝ)) = 0 at hval
  have hpos : (0 : ℝ) < 1 / (1 + (α : ℝ)) := by positivity
  linarith

private lemma nbThinProb_pos (α : ℝ≥0) : (0 : ℝ) < (nbThinProb α : ℝ) := by
  rw [coe_nbThinProb]; positivity

private lemma geometricMeasure_convolutionPower (p : unitInterval) (hp : p ≠ 0) (n : ℕ) :
    (geometricMeasure p).convolutionPower n =
      TauCeti.Probability.negativeBinomialMeasure (n : ℝ) (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) :=
    lt_of_le_of_ne p.2.1 (fun h ↦ hp (Subtype.ext h.symm))
  induction n with
  | zero =>
    rw [Measure.convolutionPower_zero, Nat.cast_zero,
      TauCeti.Probability.negativeBinomialMeasure_zero hp_pos p.2.2]
  | succ n ih =>
    rw [Measure.convolutionPower_succ, ih,
      TauCeti.Probability.geometricMeasure_eq_negativeBinomialMeasure_one p hp,
      TauCeti.Probability.negativeBinomialMeasure_conv_negativeBinomialMeasure
        (Nat.cast_nonneg n) zero_le_one]
    simp [Nat.cast_add]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma hasLaw_natCast_of_hasLaw_geometric {α : ℝ≥0} {Z : Ω → ℕ}
    (hZ : HasLaw Z (geometricMeasure (nbThinProb α)) μ) :
    HasLaw (fun ω ↦ (Z ω : ℝ)) (Measure.map Nat.cast (geometricMeasure (nbThinProb α))) μ :=
  HasLaw.comp ⟨(measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable, rfl⟩ hZ

private lemma memLp_two_of_hasLaw_geometric {α : ℝ≥0} {Z : Ω → ℕ}
    (hZ : HasLaw Z (geometricMeasure (nbThinProb α)) μ) :
    MemLp (fun ω ↦ (Z ω : ℝ)) 2 μ := by
  have hnb : MemLp id ((2 : ℝ≥0) : ℝ≥0∞)
      (Measure.map Nat.cast (TauCeti.Probability.negativeBinomialMeasure 1 (nbThinProb α : ℝ))) :=
    TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 2
  rw [← TauCeti.Probability.geometricMeasure_eq_negativeBinomialMeasure_one (nbThinProb α)
    (nbThinProb_ne_zero α)] at hnb
  have hnat := hasLaw_natCast_of_hasLaw_geometric hZ
  rw [← hnat.map_eq] at hnb
  exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hnat.aemeasurable).mp hnb

private lemma integral_of_hasLaw_geometric {α : ℝ≥0} {Z : Ω → ℕ}
    (hZ : HasLaw Z (geometricMeasure (nbThinProb α)) μ) :
    ∫ ω, (Z ω : ℝ) ∂μ = (α : ℝ) := by
  have hnat := hasLaw_natCast_of_hasLaw_geometric hZ
  rw [hnat.integral_eq, TauCeti.Probability.integral_id_map_cast_geometricMeasure, coe_nbThinProb]
  have hpos : (0 : ℝ) < 1 + (α : ℝ) := by positivity
  field_simp [hpos.ne']
  ring

private lemma variance_of_hasLaw_geometric {α : ℝ≥0} {Z : Ω → ℕ}
    (hZ : HasLaw Z (geometricMeasure (nbThinProb α)) μ) :
    Var[fun ω ↦ (Z ω : ℝ); μ] = (α : ℝ) * (1 + (α : ℝ)) := by
  have hnat := hasLaw_natCast_of_hasLaw_geometric hZ
  rw [hnat.variance_eq, TauCeti.Probability.variance_id_map_cast_geometricMeasure, coe_nbThinProb]
  have hpos : (0 : ℝ) < 1 + (α : ℝ) := by positivity
  field_simp [hpos.ne']
  ring

/-- **Conditional negative-binomial law.** Conditioned on $\{X = n\}$ of positive probability, the
negative-binomial thinning `countSum X Z` has law $\mathrm{NB}(n, 1/(1+\alpha))$. -/
theorem hasLaw_countSum_geometric_cond [IsProbabilityMeasure μ] {α : ℝ≥0}
    {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} (hX : AEMeasurable X μ)
    (hZ : ∀ r, HasLaw (Z r) (geometricMeasure (nbThinProb α)) μ)
    (hXZ : IndepFun X (fun ω r ↦ Z r ω) μ) (hZi : iIndepFun Z μ)
    {n : ℕ} (hn : μ {ω | X ω = n} ≠ 0) :
    HasLaw (countSum X Z) (TauCeti.Probability.negativeBinomialMeasure n (1 / (1 + (α : ℝ))))
      (cond μ {ω | X ω = n}) := by
  have hlaw := hasLaw_countSum_cond hX (fun r ↦ (hZ r).aemeasurable) hXZ hZi
    (fun r ↦ (hZ r).identDistrib (hZ 0)) hn
  rwa [(hZ 0).map_eq, geometricMeasure_convolutionPower (nbThinProb α) (nbThinProb_ne_zero α) n,
    coe_nbThinProb] at hlaw

/-- **Probability generating function of negative-binomial thinning.** For ALL $u \in [-1, 1]$,
$G_{\alpha \ast X}(u) = G_X\bigl(1 / (1 - \alpha(u - 1))\bigr)$. -/
theorem pgf_countSum_geometric [IsProbabilityMeasure μ] {α : ℝ≥0}
    {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} (hX : AEMeasurable X μ)
    (hZ : ∀ r, HasLaw (Z r) (geometricMeasure (nbThinProb α)) μ)
    (hXZ : IndepFun X (fun ω r ↦ Z r ω) μ) (hZi : iIndepFun Z μ)
    {u : ℝ} (hu : |u| ≤ 1) :
    TauCeti.Probability.pgf (countSum X Z) μ u =
      TauCeti.Probability.pgf X μ (1 / (1 - (α : ℝ) * (u - 1))) := by
  have hlt : |(1 - ((nbThinProb α : unitInterval) : ℝ)) * u| < 1 := by
    rw [abs_mul]
    have hnonneg : 0 ≤ 1 - ((nbThinProb α : unitInterval) : ℝ) :=
      sub_nonneg.mpr (nbThinProb α).2.2
    have hlt1 : 1 - ((nbThinProb α : unitInterval) : ℝ) < 1 := by
      linarith [nbThinProb_pos α]
    rw [abs_of_nonneg hnonneg]
    exact (mul_le_mul_of_nonneg_left hu hnonneg).trans_lt (by rwa [mul_one])
  have hpgf_Z0 : TauCeti.Probability.pgf (Z 0) μ u = 1 / (1 - (α : ℝ) * (u - 1)) := by
    rw [TauCeti.Probability.HasLaw.pgf_eq (hZ 0) u,
      TauCeti.Probability.pgf_geometricMeasure (nbThinProb_ne_zero α) hlt, coe_nbThinProb]
    have hpos : (0 : ℝ) < 1 + (α : ℝ) := by positivity
    have hden : 1 - (α : ℝ) * (u - 1) ≠ 0 := by
      have : (α : ℝ) * (u - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos α.coe_nonneg (sub_nonpos.mpr (abs_le.mp hu).2)
      linarith
    have hden2 : 1 - (1 - 1 / (1 + (α : ℝ))) * u ≠ 0 := by
      have heq : 1 - (1 - 1 / (1 + (α : ℝ))) * u =
          (1 - (α : ℝ) * (u - 1)) / (1 + (α : ℝ)) := by
        field_simp [hpos.ne']; ring
      rw [heq]
      exact div_ne_zero hden hpos.ne'
    have hden3 : 1 + (α : ℝ) - (α : ℝ) * u ≠ 0 := by
      have heq : 1 + (α : ℝ) - (α : ℝ) * u = 1 - (α : ℝ) * (u - 1) := by ring
      rwa [heq]
    field_simp [hpos.ne', hden, hden2, hden3]
    ring
  rw [pgf_countSum hX (fun r ↦ (hZ r).aemeasurable) hXZ hZi
    (fun r ↦ (hZ r).identDistrib (hZ 0)) hu, hpgf_Z0]

/-- **Integrability of negative-binomial thinning.** If $X \in L^1(\mu)$, then `countSum X Z` is
integrable. -/
theorem integrable_countSum_geometric [IsProbabilityMeasure μ] {α : ℝ≥0}
    {X : Ω → ℕ} {Z : ℕ → Ω → ℕ}
    (hX : AEMeasurable X μ) (hZ : ∀ r, HasLaw (Z r) (geometricMeasure (nbThinProb α)) μ)
    (hXZ : IndepFun X (fun ω r ↦ Z r ω) μ) (hX1 : Integrable (fun ω ↦ (X ω : ℝ)) μ) :
    Integrable (fun ω ↦ (countSum X Z ω : ℝ)) μ :=
  integrable_countSum hX (fun r ↦ (hZ r).aemeasurable) hXZ
    (fun r ↦ (hZ r).identDistrib (hZ 0)) hX1
    ((memLp_two_of_hasLaw_geometric (hZ 0)).integrable one_le_two)

/-- **Expectation of negative-binomial thinning.**
$\mathbb{E}[\alpha \ast X] = \alpha\,\mathbb{E}[X]$. -/
theorem integral_countSum_geometric [IsProbabilityMeasure μ] {α : ℝ≥0}
    {X : Ω → ℕ} {Z : ℕ → Ω → ℕ}
    (hX : AEMeasurable X μ) (hZ : ∀ r, HasLaw (Z r) (geometricMeasure (nbThinProb α)) μ)
    (hXZ : IndepFun X (fun ω r ↦ Z r ω) μ) (hX1 : Integrable (fun ω ↦ (X ω : ℝ)) μ) :
    ∫ ω, (countSum X Z ω : ℝ) ∂μ = (α : ℝ) * ∫ ω, (X ω : ℝ) ∂μ := by
  rw [integral_countSum hX (fun r ↦ (hZ r).aemeasurable) hXZ
      (fun r ↦ (hZ r).identDistrib (hZ 0)) hX1
      ((memLp_two_of_hasLaw_geometric (hZ 0)).integrable one_le_two),
    integral_of_hasLaw_geometric (hZ 0)]

/-- **Second-moment closure for negative-binomial thinning.** If $X \in L^2(\mu)$, then
`countSum X Z` belongs to $L^2(\mu)$. -/
theorem memLp_two_countSum_geometric [IsProbabilityMeasure μ] {α : ℝ≥0}
    {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} (hX : AEMeasurable X μ)
    (hZ : ∀ r, HasLaw (Z r) (geometricMeasure (nbThinProb α)) μ)
    (hXZ : IndepFun X (fun ω r ↦ Z r ω) μ) (hZi : iIndepFun Z μ)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) :
    MemLp (fun ω ↦ (countSum X Z ω : ℝ)) 2 μ :=
  memLp_two_countSum hX (fun r ↦ (hZ r).aemeasurable) hXZ hZi
    (fun r ↦ (hZ r).identDistrib (hZ 0)) hX2 (memLp_two_of_hasLaw_geometric (hZ 0))

/-- **Variance of negative-binomial thinning.** For $X \in L^2(\mu)$,
$\mathrm{Var}(\alpha \ast X) = \alpha(1+\alpha)\,\mathbb{E}[X] + \alpha^2\,\mathrm{Var}(X)$. -/
theorem variance_countSum_geometric [IsProbabilityMeasure μ] {α : ℝ≥0}
    {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} (hX : AEMeasurable X μ)
    (hZ : ∀ r, HasLaw (Z r) (geometricMeasure (nbThinProb α)) μ)
    (hXZ : IndepFun X (fun ω r ↦ Z r ω) μ) (hZi : iIndepFun Z μ)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) :
    Var[fun ω ↦ (countSum X Z ω : ℝ); μ] =
      (α : ℝ) * (1 + (α : ℝ)) * (∫ ω, (X ω : ℝ) ∂μ) +
        (α : ℝ) ^ 2 * Var[fun ω ↦ (X ω : ℝ); μ] := by
  rw [variance_countSum hX (fun r ↦ (hZ r).aemeasurable) hXZ hZi
      (fun r ↦ (hZ r).identDistrib (hZ 0)) hX2 (memLp_two_of_hasLaw_geometric (hZ 0)),
    variance_of_hasLaw_geometric (hZ 0), integral_of_hasLaw_geometric (hZ 0)]

/-- **Covariance with an external variable (right argument) for negative-binomial thinning.** -/
theorem covariance_countSum_geometric_right [IsProbabilityMeasure μ] {α : ℝ≥0}
    {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} {Y : Ω → ℝ}
    (hX : AEMeasurable X μ) (hZ : ∀ r, HasLaw (Z r) (geometricMeasure (nbThinProb α)) μ)
    (hY : AEMeasurable Y μ) (hXZ : IndepFun (fun ω ↦ (X ω, Y ω)) (fun ω r ↦ Z r ω) μ)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) (hY2 : MemLp Y 2 μ) :
    cov[Y, fun ω ↦ (countSum X Z ω : ℝ); μ] =
      (α : ℝ) * cov[Y, fun ω ↦ (X ω : ℝ); μ] := by
  rw [covariance_countSum_right hX (fun r ↦ (hZ r).aemeasurable) hY hXZ
      (fun r ↦ (hZ r).identDistrib (hZ 0)) hX2 (memLp_two_of_hasLaw_geometric (hZ 0)) hY2,
    integral_of_hasLaw_geometric (hZ 0)]

/-- **Covariance with an external variable (left argument) for negative-binomial thinning.** -/
theorem covariance_countSum_geometric_left [IsProbabilityMeasure μ] {α : ℝ≥0}
    {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} {Y : Ω → ℝ}
    (hX : AEMeasurable X μ) (hZ : ∀ r, HasLaw (Z r) (geometricMeasure (nbThinProb α)) μ)
    (hY : AEMeasurable Y μ) (hXZ : IndepFun (fun ω ↦ (X ω, Y ω)) (fun ω r ↦ Z r ω) μ)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) (hY2 : MemLp Y 2 μ) :
    cov[fun ω ↦ (countSum X Z ω : ℝ), Y; μ] =
      (α : ℝ) * cov[fun ω ↦ (X ω : ℝ), Y; μ] := by
  rw [covariance_countSum_left hX (fun r ↦ (hZ r).aemeasurable) hY hXZ
      (fun r ↦ (hZ r).identDistrib (hZ 0)) hX2 (memLp_two_of_hasLaw_geometric (hZ 0)) hY2,
    integral_of_hasLaw_geometric (hZ 0)]

end NegativeBinomialThinning

/-! ### 5. Nontrivial intended-domain witness on `Measure.infinitePi` -/

section Witness

private lemma map_indZero_geometric_half :
    Measure.map (fun k : ℕ ↦ if k = 0 then (1 : ℕ) else 0)
      (geometricMeasure (nbThinProb 1)) =
      Ber((1 : ℕ), 0, nbThinProb 1) := by
  have hp : nbThinProb 1 ≠ 0 := nbThinProb_ne_zero 1
  have hval : ((nbThinProb 1 : unitInterval) : ℝ) = 1 / 2 := by rw [coe_nbThinProb]; norm_num
  have hgeom0 : geometricMeasure (nbThinProb 1) {0} = ENNReal.ofReal (1 / 2) := by
    rw [geometricMeasure_singleton hp 0, hval]; simp
  have hid : HasLaw id Ber((1 : ℕ), 0, nbThinProb 1) Ber((1 : ℕ), 0, nbThinProb 1) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hber0 : Ber((1 : ℕ), 0, nbThinProb 1) {0} = ENNReal.ofReal (1 / 2) := by
    have h0 := measure_preimage_zero_of_hasLaw_bernoulli hid
    rw [Set.preimage_id, hval] at h0; rw [h0]; norm_num
  have hber1 : Ber((1 : ℕ), 0, nbThinProb 1) {1} = ENNReal.ofReal (1 / 2) := by
    have h1 := measure_preimage_one_of_hasLaw_bernoulli hid
    rw [Set.preimage_id, hval] at h1; exact h1
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k)]
  rcases k with _ | _ | k
  · have hpre : (fun m : ℕ ↦ if m = 0 then (1 : ℕ) else 0) ⁻¹' {0} = ({0} : Set ℕ)ᶜ := by
      ext m; simp
    rw [hpre, prob_compl_eq_one_sub (measurableSet_singleton 0), hgeom0, hber0,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  · have hpre : (fun m : ℕ ↦ if m = 0 then (1 : ℕ) else 0) ⁻¹' {1} = {0} := by ext m; simp
    rw [hpre, hgeom0, hber1]
  · have hpre : (fun m : ℕ ↦ if m = 0 then (1 : ℕ) else 0) ⁻¹' {k + 2} = ∅ := by
      ext m; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro hm; split_ifs at hm; omega
    rw [hpre, measure_empty, bernoulliMeasure_apply _ (measurableSet_singleton (k + 2))]
    simp

-- Joint intended-domain non-vacuity witness on `Measure.infinitePi`: coordinate projections over
-- `geometricMeasure (nbThinProb 1)` inhabit negative-binomial thinning (`α = 1 > 0`, conditional
-- law, positive mean and variance) and bivariate cross-dependent Bernoulli thinning
-- (`covariance_countSum_bernoulli_pair` with strictly positive cross-covariance term).
example :
    ∃ (α : ℝ≥0) (β₁ β₂ : unitInterval) (ν : Measure ℕ) (X : (ℕ → ℕ) → ℕ)
      (Z : ℕ → (ℕ → ℕ) → ℕ) (X₁ X₂ : (ℕ → ℕ) → ℕ) (Z₁ Z₂ : ℕ → (ℕ → ℕ) → ℕ),
      0 < (α : ℝ) ∧ IsProbabilityMeasure ν ∧
        let μ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ ν
        IsProbabilityMeasure μ ∧ AEMeasurable X μ ∧
          (∀ r, HasLaw (Z r) (geometricMeasure (nbThinProb α)) μ) ∧
          IndepFun X (fun ω r ↦ Z r ω) μ ∧ iIndepFun Z μ ∧
          MemLp (fun ω ↦ (X ω : ℝ)) 2 μ ∧ μ {ω | X ω = 1} ≠ 0 ∧
          HasLaw (countSum X Z)
            (TauCeti.Probability.negativeBinomialMeasure (1 : ℕ) (1 / (1 + (α : ℝ))))
            (cond μ {ω | X ω = 1}) ∧
          0 < ∫ ω, (countSum X Z ω : ℝ) ∂μ ∧ 0 < Var[fun ω ↦ (countSum X Z ω : ℝ); μ] ∧
          AEMeasurable X₁ μ ∧ AEMeasurable X₂ μ ∧
          (∀ r, HasLaw (Z₁ r) Ber((1 : ℕ), 0, β₁) μ) ∧
          (∀ r, HasLaw (Z₂ r) Ber((1 : ℕ), 0, β₂) μ) ∧
          iIndepFun (fun r ω ↦ (Z₁ r ω, Z₂ r ω)) μ ∧
          (∀ r, IdentDistrib (fun ω ↦ (Z₁ r ω, Z₂ r ω)) (fun ω ↦ (Z₁ 0 ω, Z₂ 0 ω)) μ μ) ∧
          IndepFun (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω r ↦ (Z₁ r ω, Z₂ r ω)) μ ∧
          MemLp (fun ω ↦ (X₁ ω : ℝ)) 2 μ ∧ MemLp (fun ω ↦ (X₂ ω : ℝ)) 2 μ ∧
          (μ.real {ω | Z₁ 0 ω = 1 ∧ Z₂ 0 ω = 1} - (β₁ : ℝ) * (β₂ : ℝ)) ≠ 0 ∧
          0 < cov[fun ω ↦ (countSum X₁ Z₁ ω : ℝ), fun ω ↦ (countSum X₂ Z₂ ω : ℝ); μ] := by
  let α : ℝ≥0 := 1
  let β : unitInterval := nbThinProb 1
  let ν : Measure ℕ := geometricMeasure (nbThinProb α)
  let μ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ ν
  let X : (ℕ → ℕ) → ℕ := fun ω ↦ ω 0
  let Z : ℕ → (ℕ → ℕ) → ℕ := fun r ω ↦ ω (r + 1)
  let indZero : ℕ → ℕ := fun k ↦ if k = 0 then 1 else 0
  let B : ℕ → (ℕ → ℕ) → ℕ := fun r ω ↦ indZero (ω (r + 1))
  have hν_prob : IsProbabilityMeasure ν := ProbabilityTheory.isProbabilityMeasure_geometricMeasure
  have hX : AEMeasurable X μ := (measurable_pi_apply 0).aemeasurable
  have hX_law : HasLaw X ν μ := by
    simpa only [Function.eval, X] using (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) 0).hasLaw
  have hZ : ∀ r, HasLaw (Z r) ν μ := fun r ↦ by
    simpa only [Function.eval, Z] using
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) (r + 1)).hasLaw
  have hST : Disjoint ({0} : Set ℕ) (Set.Ici 1) := by rw [Set.disjoint_singleton_left]; simp
  have hXZ : IndepFun X (fun ω r ↦ Z r ω) μ := by
    have hind := TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ ν) hST
    exact hind.comp (measurable_pi_apply ⟨0, rfl⟩)
      (Measurable.of_eval fun r ↦ measurable_pi_apply ⟨r + 1, Nat.le_add_left 1 r⟩)
  have hZi : iIndepFun Z μ :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν)).precomp Nat.succ_injective
  have hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ := memLp_two_of_hasLaw_geometric hX_law
  have hμX1 : μ {ω | X ω = 1} ≠ 0 := by
    have heq : {ω | X ω = 1} = X ⁻¹' {1} := rfl
    rw [heq, ← Measure.map_apply_of_aemeasurable hX (measurableSet_singleton 1), hX_law.map_eq,
      geometricMeasure_singleton (nbThinProb_ne_zero α) 1]
    simp only [coe_nbThinProb, α, NNReal.coe_one]; norm_num
  have hcond := hasLaw_countSum_geometric_cond hX hZ hXZ hZi hμX1
  have hX_mean : ∫ ω, (X ω : ℝ) ∂μ = 1 := by simpa [α] using integral_of_hasLaw_geometric hX_law
  have hX_var : Var[fun ω ↦ (X ω : ℝ); μ] = 2 := by
    rw [variance_of_hasLaw_geometric hX_law]; simp [α]; norm_num
  have hNB_mean : 0 < ∫ ω, (countSum X Z ω : ℝ) ∂μ := by
    rw [integral_countSum_geometric hX hZ hXZ (hX2.integrable one_le_two), hX_mean]; simp [α]
  have hNB_var : 0 < Var[fun ω ↦ (countSum X Z ω : ℝ); μ] := by
    rw [variance_countSum_geometric hX hZ hXZ hZi hX2, hX_mean, hX_var]; simp [α]; norm_num
  have hindZero_law : HasLaw indZero Ber((1 : ℕ), 0, β) ν :=
    ⟨(measurable_of_countable _).aemeasurable, map_indZero_geometric_half⟩
  have hB : ∀ r, HasLaw (B r) Ber((1 : ℕ), 0, β) μ := fun r ↦ hindZero_law.comp (hZ r)
  have hBpair_i : iIndepFun (fun r ω ↦ (B r ω, B r ω)) μ :=
    hZi.comp (fun _ k ↦ (indZero k, indZero k)) fun _ ↦ measurable_of_countable _
  have hBpair_id : ∀ r, IdentDistrib (fun ω ↦ (B r ω, B r ω))
      (fun ω ↦ (B 0 ω, B 0 ω)) μ μ := fun r ↦
    (Measure.identDistrib_eval_infinitePi ν (r + 1) 1).comp
      (measurable_of_countable fun k ↦ (indZero k, indZero k))
  have hXB : IndepFun (fun ω ↦ (X ω, X ω)) (fun ω r ↦ (B r ω, B r ω)) μ :=
    hXZ.comp (measurable_id.prodMk measurable_id) (Measurable.of_eval fun r ↦
      (measurable_of_countable fun k ↦ (indZero k, indZero k)).comp (measurable_pi_apply r))
  have hβ_val : (β : ℝ) = 1 / 2 := by simp only [β, coe_nbThinProb]; norm_num
  have hcross_eq : μ.real {ω | B 0 ω = 1 ∧ B 0 ω = 1} - (β : ℝ) * (β : ℝ) = 1 / 4 := by
    have hset : {ω | B 0 ω = 1 ∧ B 0 ω = 1} = B 0 ⁻¹' {1} := by ext ω; simp
    rw [hset, measureReal_def, measure_preimage_one_of_hasLaw_bernoulli (hB 0),
      ENNReal.toReal_ofReal β.2.1, hβ_val]
    norm_num
  have hcross_ne : μ.real {ω | B 0 ω = 1 ∧ B 0 ω = 1} - (β : ℝ) * (β : ℝ) ≠ 0 := by
    rw [hcross_eq]; norm_num
  have hcov_pos : 0 < cov[fun ω ↦ (countSum X B ω : ℝ), fun ω ↦ (countSum X B ω : ℝ); μ] := by
    rw [covariance_countSum_bernoulli_pair hX hX hB hB hBpair_i hBpair_id hXB hX2 hX2,
      hcross_eq, hβ_val, covariance_self (aemeasurable_natCast hX)]
    simp only [min_self, hX_mean, hX_var]; norm_num
  exact ⟨α, β, β, ν, X, Z, X, X, B, B, by simp [α], hν_prob, inferInstance, hX, hZ, hXZ, hZi,
    hX2, hμX1, hcond, hNB_mean, hNB_var, hX, hX, hB, hB, hBpair_i, hBpair_id, hXB, hX2, hX2,
    hcross_ne, hcov_pos⟩

end Witness

end PaperLib.ProbabilityTheory
