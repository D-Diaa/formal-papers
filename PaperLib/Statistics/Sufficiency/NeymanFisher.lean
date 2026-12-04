module

public import PaperLib.Statistics.Clustering.Standardization
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Statistics.Sufficiency.CochranSampleMean
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Measure-Theoretic Sufficiency and the Neyman–Fisher Factorization Theorem

Measure-theoretic sufficiency for sub-$\sigma$-algebras
(`ProbabilityTheory.IsSufficientSigmaAlgebra`) and measurable statistics
(`ProbabilityTheory.IsCondExpSufficientStatistic`), equivalence with parameter-free conditional
expectations of bounded measurable functions, composition invariance, the unconditional
Neyman–Fisher factorization theorem (proved under standard Lean axioms via Lebesgue conditional
expectation against a dominating $\sigma$-finite density measure and Halmos–Savage countable mixture
exhaustion, together with the dominated converse), maximum-likelihood factorization invariance, and
positive and negative witnesses on canonical Gaussian families.

## Main declarations

- `ProbabilityTheory.IsSufficientSigmaAlgebra`: sufficiency of a sub-$\sigma$-algebra $m \le m_0$
  for a family of measures $P : \Theta \to \mathrm{Measure}\,\Omega$, with
  `ProbabilityTheory.isSufficientSigmaAlgebra_def`,
  `ProbabilityTheory.isSufficientSigmaAlgebra_iff`,
  `ProbabilityTheory.IsSufficientSigmaAlgebra.le`,
  `ProbabilityTheory.IsSufficientSigmaAlgebra.condExp_indicator`,
  `ProbabilityTheory.isSufficientSigmaAlgebra_congr`,
  `ProbabilityTheory.IsSufficientSigmaAlgebra.condExp_bounded`, and
  `ProbabilityTheory.isSufficientSigmaAlgebra_iff_bounded`.
- `ProbabilityTheory.IsCondExpSufficientStatistic`: sufficiency of a measurable statistic
  $T : \Omega \to S$ via its generated sub-$\sigma$-algebra `MeasurableSpace.comap T mS`, with
  `ProbabilityTheory.isCondExpSufficientStatistic_def`,
  `ProbabilityTheory.isCondExpSufficientStatistic_iff`,
  `ProbabilityTheory.IsCondExpSufficientStatistic.measurable`,
  `ProbabilityTheory.IsCondExpSufficientStatistic.isSufficientSigmaAlgebra`,
  `ProbabilityTheory.IsCondExpSufficientStatistic.exists_measurable_condExp_indicator`,
  `ProbabilityTheory.IsCondExpSufficientStatistic.exists_measurable_condExp_bounded`,
  `ProbabilityTheory.IsCondExpSufficientStatistic.comp`,
  `ProbabilityTheory.IsCondExpSufficientStatistic.comp_of_leftInverse`,
  `ProbabilityTheory.IsCondExpSufficientStatistic.comp_measurableEmbedding`,
  `ProbabilityTheory.IsCondExpSufficientStatistic.comp_measurableEquiv`, and
  `ProbabilityTheory.isCondExpSufficientStatistic_id`.
- `ProbabilityTheory.IsCondExpSufficientStatistic.of_withDensity_comp`,
  `ProbabilityTheory.neyman_fisher_factorization_ennreal`,
  `ProbabilityTheory.neyman_fisher_factorization`,
  `ProbabilityTheory.exists_withDensity_factorization_of_isCondExpSufficientStatistic`, and
  `ProbabilityTheory.neyman_fisher_factorization_iff`: Neyman–Fisher factorization theorem and its
  dominated converse.
- `ProbabilityTheory.mle_factorization_invariance` and
  `ProbabilityTheory.mle_factorization_invariance_ennreal`: invariance of maximum-likelihood
  maximizers under Neyman–Fisher density factorization.
- `ProbabilityTheory.isCondExpSufficientStatistic_gaussianReal_id`,
  `ProbabilityTheory.isCondExpSufficientStatistic_sampleMean_pi_gaussianReal`,
  `ProbabilityTheory.not_isCondExpSufficientStatistic_const_gaussianReal`, and
  `ProbabilityTheory.gaussianReal_pi_mle_iff_eq_sampleMean`: positive and negative witnesses on
  canonical Gaussian location families.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### Sufficiency of sub-σ-algebras and measurable statistics -/

section SufficiencyDefinitions

/-- A $\sigma$-algebra $m$ on $\Omega$ is **sufficient** for a family of measures
$P : \Theta \to \mathrm{Measure}\,\Omega$ (relative to the ambient measurable space $m_0$) if
$m \le m_0$ and for every $m_0$-measurable set $A \subseteq \Omega$, there exists a parameter-free
$m$-measurable function $\varphi : \Omega \to \mathbb{R}$ serving as a version of the conditional
probability $\mathbb{E}_{P(\theta)}[\mathbf{1}_A \mid m]$ for every $\theta \in \Theta$. -/
def IsSufficientSigmaAlgebra {Θ Ω : Type*} [m₀ : MeasurableSpace Ω]
    (P : Θ → Measure Ω) (m : MeasurableSpace Ω) : Prop :=
  m ≤ m₀ ∧ ∀ A : Set Ω, MeasurableSet[m₀] A →
    ∃ φ : Ω → ℝ, Measurable[m] φ ∧
      ∀ θ : Θ, (P θ)[A.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[P θ] φ

/-- Unfolding characterization of `ProbabilityTheory.IsSufficientSigmaAlgebra`. -/
theorem isSufficientSigmaAlgebra_def {Θ Ω : Type*} [m₀ : MeasurableSpace Ω]
    (P : Θ → Measure Ω) (m : MeasurableSpace Ω) :
    @IsSufficientSigmaAlgebra Θ Ω m₀ P m ↔
      m ≤ m₀ ∧ ∀ A : Set Ω, MeasurableSet[m₀] A →
        ∃ φ : Ω → ℝ, Measurable[m] φ ∧
          ∀ θ : Θ, (P θ)[A.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[P θ] φ :=
  Iff.rfl

/-- Unfolding characterization of `ProbabilityTheory.IsSufficientSigmaAlgebra` with implicit
arguments. -/
theorem isSufficientSigmaAlgebra_iff {Θ Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Θ → Measure Ω} :
    IsSufficientSigmaAlgebra P m ↔
      m ≤ m₀ ∧ ∀ A : Set Ω, MeasurableSet[m₀] A →
        ∃ φ : Ω → ℝ, Measurable[m] φ ∧
          ∀ θ : Θ, (P θ)[A.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[P θ] φ :=
  Iff.rfl

/-- A sufficient $\sigma$-algebra is a sub-$\sigma$-algebra of the ambient measurable space. -/
theorem IsSufficientSigmaAlgebra.le {Θ Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Θ → Measure Ω} (hP : IsSufficientSigmaAlgebra P m) :
    m ≤ m₀ :=
  hP.1

/-- Elimination rule for `ProbabilityTheory.IsSufficientSigmaAlgebra` on measurable indicator
functions. -/
theorem IsSufficientSigmaAlgebra.condExp_indicator {Θ Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Θ → Measure Ω} (hP : IsSufficientSigmaAlgebra P m)
    {A : Set Ω} (hA : MeasurableSet A) :
    ∃ φ : Ω → ℝ, Measurable[m] φ ∧
      ∀ θ : Θ, (P θ)[A.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[P θ] φ :=
  hP.2 A hA

/-- Sufficiency of a $\sigma$-algebra is invariant under equality of $\sigma$-algebras. -/
theorem isSufficientSigmaAlgebra_congr {Θ Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Θ → Measure Ω} (h : m₁ = m₂) :
    IsSufficientSigmaAlgebra P m₁ ↔ IsSufficientSigmaAlgebra P m₂ := by
  subst h
  rfl

private lemma condExp_simpleFunc
    {Θ Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Θ → Measure Ω} [∀ θ, IsFiniteMeasure (P θ)]
    (hP : IsSufficientSigmaAlgebra P m) (s : SimpleFunc Ω ℝ) :
    ∃ φ : Ω → ℝ, Measurable[m] φ ∧ ∀ θ : Θ, (P θ)[s | m] =ᵐ[P θ] φ := by
  classical
  choose φ_ind hφ_meas hφ_ae using fun y : ℝ ↦
    hP.condExp_indicator (s.measurableSet_preimage {y})
  refine ⟨fun ω ↦ ∑ y ∈ s.range, y * φ_ind y ω, ?_, fun θ ↦ ?_⟩
  · exact Finset.measurable_sum s.range fun y _ ↦ measurable_const.mul (hφ_meas y)
  · have hs_eq : (s : Ω → ℝ) =
        ∑ y ∈ s.range, y • (s ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Set.indicator_apply,
        Set.mem_preimage, Set.mem_singleton_iff]
      rw [Finset.sum_eq_single (s ω)]
      · simp
      · intro y _ hy
        simp [hy.symm]
      · intro hmem
        exact False.elim (hmem (s.mem_range_self ω))
    have hint : ∀ y ∈ s.range,
        Integrable (y • (s ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ))) (P θ) := fun y _ ↦
      ((integrable_const (1 : ℝ)).indicator (s.measurableSet_preimage {y})).smul y
    have hsum := condExp_finsetSum hint m
    have hterm : ∀ᵐ ω ∂(P θ), ∀ y ∈ s.range,
        (P θ)[y • (s ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) | m] ω = y * φ_ind y ω := by
      refine (ae_ball_iff s.range.countable_toSet).mpr fun y _ ↦ ?_
      filter_upwards [condExp_smul y ((s ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ))) m,
        hφ_ae y θ] with ω hsmul hae
      simp only [Pi.smul_apply, smul_eq_mul] at hsmul
      rw [hsmul, hae]
    rw [hs_eq]
    filter_upwards [hsum, hterm] with ω hω_sum hω_term
    rw [hω_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun y hy ↦ hω_term y hy

private lemma condExp_nonneg_bounded
    {Θ Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Θ → Measure Ω} [∀ θ, IsFiniteMeasure (P θ)]
    (hP : IsSufficientSigmaAlgebra P m) {f : Ω → ℝ} (hf : Measurable f)
    (hnn : ∀ ω, 0 ≤ f ω) {C : ℝ} (hC : ∀ ω, f ω ≤ C) :
    ∃ φ : Ω → ℝ, Measurable[m] φ ∧ ∀ θ : Θ, (P θ)[f | m] =ᵐ[P θ] φ := by
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨ω₀⟩
  · exact ⟨fun _ ↦ 0, measurable_const, fun θ ↦ ae_of_all _ fun ω ↦ (IsEmpty.false ω).elim⟩
  let u : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (f ω)
  have hu : Measurable u := ENNReal.measurable_ofReal.comp hf
  let s : ℕ → SimpleFunc Ω ℝ := fun n ↦ (SimpleFunc.eapprox u n).map ENNReal.toReal
  have hs_le_f : ∀ n ω, s n ω ≤ f ω := fun n ω ↦
    ENNReal.toReal_le_of_le_ofReal (hnn ω)
      ((le_iSup (fun k ↦ (SimpleFunc.eapprox u k : SimpleFunc Ω ℝ≥0∞) ω) n).trans_eq
        (SimpleFunc.iSup_eapprox_apply hu ω))
  have hs_nn : ∀ n ω, 0 ≤ s n ω := fun _ _ ↦ ENNReal.toReal_nonneg
  have hs_leC : ∀ n ω, s n ω ≤ C := fun n ω ↦ (hs_le_f n ω).trans (hC ω)
  have hs_mono : ∀ n ω, s n ω ≤ s (n + 1) ω := fun n ω ↦
    ENNReal.toReal_mono (SimpleFunc.eapprox_lt_top u (n + 1) ω).ne
      (SimpleFunc.monotone_eapprox u (Nat.le_succ n) ω)
  have hs_tendsto : ∀ ω, Tendsto (fun n ↦ s n ω) atTop (𝓝 (f ω)) := fun ω ↦ by
    have ht := (ENNReal.tendsto_toReal (ENNReal.ofReal_ne_top : ENNReal.ofReal (f ω) ≠ ⊤)).comp
      (SimpleFunc.tendsto_eapprox hu ω)
    rw [ENNReal.toReal_ofReal (hnn ω)] at ht
    exact ht
  choose φ_seq hφ_meas hφ_ae using fun n ↦ condExp_simpleFunc hP (s n)
  refine ⟨fun ω ↦ limsup (fun n ↦ φ_seq n ω) atTop,
    @Measurable.limsup _ _ _ _ _ m _ _ _ φ_seq hφ_meas, fun θ ↦ ?_⟩
  have hm : m ≤ m₀ := hP.le
  have hs_int : ∀ n, Integrable (s n) (P θ) := fun n ↦
    Integrable.of_bound (s n).stronglyMeasurable.aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hs_nn n ω)]; exact hs_leC n ω)
  have hf_int : Integrable f (P θ) :=
    Integrable.of_bound hf.stronglyMeasurable.aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hnn ω)]; exact hC ω)
  have hmono_ae : ∀ᵐ ω ∂(P θ), Monotone (fun n ↦ φ_seq n ω) := by
    have hstep : ∀ n, φ_seq n ≤ᵐ[P θ] φ_seq (n + 1) := fun n ↦
      (hφ_ae n θ).symm.trans_le
        ((condExp_mono (hs_int n) (hs_int (n + 1)) (ae_of_all _ (hs_mono n))).trans_eq
          (hφ_ae (n + 1) θ))
    filter_upwards [ae_all_iff.mpr hstep] with ω hω
    exact monotone_nat_of_le_succ hω
  have hbdd_ae : ∀ᵐ ω ∂(P θ), ∀ n, φ_seq n ω ≤ C := by
    have hstep : ∀ n, φ_seq n ≤ᵐ[P θ] fun _ ↦ C := fun n ↦ by
      refine (hφ_ae n θ).symm.trans_le ?_
      calc (P θ)[s n | m] ≤ᵐ[P θ] (P θ)[fun _ : Ω ↦ C | m] :=
            condExp_mono (hs_int n) (integrable_const C) (ae_of_all _ (hs_leC n))
        _ = fun _ ↦ C := condExp_const hm C
    exact ae_all_iff.mpr hstep
  have h_tendsto_φ : ∀ᵐ ω ∂(P θ),
      Tendsto (fun n ↦ φ_seq n ω) atTop (𝓝 (limsup (fun n ↦ φ_seq n ω) atTop)) := by
    filter_upwards [hmono_ae, hbdd_ae] with ω hmono hbdd
    have hbdd_above : BddAbove (Set.range fun n ↦ φ_seq n ω) :=
      ⟨C, Set.forall_mem_range.mpr hbdd⟩
    have ht := tendsto_atTop_ciSup hmono hbdd_above
    rwa [ht.limsup_eq]
  have hL1 : Tendsto (fun n ↦ condExpL1 hm (P θ) (s n)) atTop
      (𝓝 (condExpL1 hm (P θ) f)) :=
    tendsto_condExpL1_of_dominated_convergence hm (fun _ ↦ C)
      (fun n ↦ (hs_int n).1) (integrable_const C)
      (fun n ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (hs_nn n ω)]; exact hs_leC n ω)
      (ae_of_all _ hs_tendsto)
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hL1).exists_seq_tendsto_ae
  have hφ_sub : ∀ᵐ ω ∂(P θ), ∀ k, φ_seq (ψ k) ω = (condExpL1 hm (P θ) (s (ψ k))) ω :=
    ae_all_iff.mpr fun k ↦ (hφ_ae (ψ k) θ).symm.trans (condExp_ae_eq_condExpL1 hm (s (ψ k)))
  filter_upwards [h_tendsto_φ, hψ_ae, hφ_sub, (condExp_ae_eq_condExpL1 hm f).symm]
    with ω hω_φ hω_ψ hω_eq hω_f
  have h1 : Tendsto (fun k ↦ φ_seq (ψ k) ω) atTop (𝓝 (limsup (fun n ↦ φ_seq n ω) atTop)) :=
    hω_φ.comp hψ_mono.tendsto_atTop
  have h2 : Tendsto (fun k ↦ φ_seq (ψ k) ω) atTop (𝓝 ((P θ)[f | m] ω)) := by
    have hψ_eq : (fun k ↦ φ_seq (ψ k) ω) = fun k ↦ (condExpL1 hm (P θ) (s (ψ k))) ω :=
      funext hω_eq
    rw [hψ_eq, ← hω_f]
    exact hω_ψ
  exact tendsto_nhds_unique h2 h1

/-- If $m$ is sufficient for a family of finite measures $P : \Theta \to \mathrm{Measure}\,\Omega$,
then every bounded $m_0$-measurable function $f : \Omega \to \mathbb{R}$ admits a parameter-free
$m$-measurable version of its conditional expectation $\mathbb{E}_{P(\theta)}[f \mid m]$. -/
theorem IsSufficientSigmaAlgebra.condExp_bounded
    {Θ Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Θ → Measure Ω} [∀ θ, IsFiniteMeasure (P θ)]
    (hP : IsSufficientSigmaAlgebra P m) {f : Ω → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    ∃ φ : Ω → ℝ, Measurable[m] φ ∧ ∀ θ : Θ, (P θ)[f | m] =ᵐ[P θ] φ := by
  let fpos : Ω → ℝ := fun ω ↦ max (f ω) 0
  let fneg : Ω → ℝ := fun ω ↦ max (-f ω) 0
  have hfpos_meas : Measurable fpos := hf.max measurable_const
  have hfneg_meas : Measurable fneg := hf.neg.max measurable_const
  have hfpos_nn : ∀ ω, 0 ≤ fpos ω := fun ω ↦ le_max_right _ _
  have hfneg_nn : ∀ ω, 0 ≤ fneg ω := fun ω ↦ le_max_right _ _
  have hfpos_le : ∀ ω, fpos ω ≤ C := fun ω ↦
    max_le ((le_abs_self (f ω)).trans (hC ω)) (le_trans (abs_nonneg (f ω)) (hC ω))
  have hfneg_le : ∀ ω, fneg ω ≤ C := fun ω ↦
    max_le ((neg_le_abs (f ω)).trans (hC ω)) (le_trans (abs_nonneg (f ω)) (hC ω))
  obtain ⟨φpos, hφpos_meas, hφpos_ae⟩ :=
    condExp_nonneg_bounded hP hfpos_meas hfpos_nn hfpos_le
  obtain ⟨φneg, hφneg_meas, hφneg_ae⟩ :=
    condExp_nonneg_bounded hP hfneg_meas hfneg_nn hfneg_le
  refine ⟨φpos - φneg, hφpos_meas.sub hφneg_meas, fun θ ↦ ?_⟩
  have hfpos_int : Integrable fpos (P θ) :=
    Integrable.of_bound hfpos_meas.stronglyMeasurable.aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hfpos_nn ω)]; exact hfpos_le ω)
  have hfneg_int : Integrable fneg (P θ) :=
    Integrable.of_bound hfneg_meas.stronglyMeasurable.aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hfneg_nn ω)]; exact hfneg_le ω)
  have hf_eq : f = fpos - fneg := by
    ext ω
    dsimp only [Pi.sub_apply, fpos, fneg]
    rcases le_total 0 (f ω) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  rw [hf_eq]
  exact (condExp_sub hfpos_int hfneg_int m).trans ((hφpos_ae θ).sub (hφneg_ae θ))

/-- For a family of finite measures, a $\sigma$-algebra $m$ is sufficient if and only if $m \le m_0$
and every bounded $m_0$-measurable real function has a parameter-free $m$-measurable version of its
conditional expectation. -/
theorem isSufficientSigmaAlgebra_iff_bounded
    {Θ Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Θ → Measure Ω} [∀ θ, IsFiniteMeasure (P θ)] :
    IsSufficientSigmaAlgebra P m ↔
      m ≤ m₀ ∧ ∀ f : Ω → ℝ, Measurable f → (∃ C : ℝ, ∀ ω, |f ω| ≤ C) →
        ∃ φ : Ω → ℝ, Measurable[m] φ ∧ ∀ θ : Θ, (P θ)[f | m] =ᵐ[P θ] φ := by
  refine ⟨fun hP ↦ ⟨hP.le, fun f hf ⟨C, hC⟩ ↦ hP.condExp_bounded hf hC⟩, ?_⟩
  rintro ⟨hm, hbdd⟩
  refine ⟨hm, fun A hA ↦ hbdd (A.indicator (fun _ ↦ (1 : ℝ)))
    (measurable_const.indicator hA) ⟨1, fun ω ↦ ?_⟩⟩
  by_cases hω : ω ∈ A <;> simp [hω]

/-- A measurable statistic $T : \Omega \to S$ is **sufficient** for a family of measures
$P : \Theta \to \mathrm{Measure}\,\Omega$ if $T$ is measurable and the pullback $\sigma$-algebra
$\sigma(T) = \mathrm{comap}\,T\,m_S$ is sufficient for $P$. -/
def IsCondExpSufficientStatistic {Θ Ω S : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S]
    (P : Θ → Measure Ω) (T : Ω → S) : Prop :=
  Measurable T ∧ IsSufficientSigmaAlgebra P (MeasurableSpace.comap T mS)

/-- Unfolding characterization of `ProbabilityTheory.IsCondExpSufficientStatistic`. -/
theorem isCondExpSufficientStatistic_def {Θ Ω S : Type*} [MeasurableSpace Ω]
    [mS : MeasurableSpace S] (P : Θ → Measure Ω) (T : Ω → S) :
    IsCondExpSufficientStatistic P T ↔
      Measurable T ∧ IsSufficientSigmaAlgebra P (MeasurableSpace.comap T mS) :=
  Iff.rfl

/-- Unfolding characterization of `ProbabilityTheory.IsCondExpSufficientStatistic` with implicit
arguments. -/
theorem isCondExpSufficientStatistic_iff {Θ Ω S : Type*} [MeasurableSpace Ω]
    [mS : MeasurableSpace S] {P : Θ → Measure Ω} {T : Ω → S} :
    IsCondExpSufficientStatistic P T ↔
      Measurable T ∧ IsSufficientSigmaAlgebra P (MeasurableSpace.comap T mS) :=
  Iff.rfl

/-- A sufficient statistic is measurable with respect to the ambient measurable space. -/
theorem IsCondExpSufficientStatistic.measurable {Θ Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P : Θ → Measure Ω} {T : Ω → S} (hT : IsCondExpSufficientStatistic P T) :
    Measurable T :=
  hT.1

/-- The pullback $\sigma$-algebra $\sigma(T)$ generated by a sufficient statistic $T$ is a
sufficient $\sigma$-algebra. -/
theorem IsCondExpSufficientStatistic.isSufficientSigmaAlgebra {Θ Ω S : Type*} [MeasurableSpace Ω]
    [mS : MeasurableSpace S] {P : Θ → Measure Ω} {T : Ω → S}
    (hT : IsCondExpSufficientStatistic P T) :
    IsSufficientSigmaAlgebra P (MeasurableSpace.comap T mS) :=
  hT.2

/-- Doob–Dynkin factorization of conditional probabilities for a sufficient statistic: for every
measurable set $A \subseteq \Omega$, there exists a parameter-free measurable function
$g : S \to \mathbb{R}$ such that $\mathbb{E}_{P(\theta)}[\mathbf{1}_A \mid \sigma(T)] = g \circ T$
$P(\theta)$-almost everywhere for every $\theta \in \Theta$. -/
theorem IsCondExpSufficientStatistic.exists_measurable_condExp_indicator
    {Θ Ω S : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S]
    {P : Θ → Measure Ω} {T : Ω → S} (hT : IsCondExpSufficientStatistic P T)
    {A : Set Ω} (hA : MeasurableSet A) :
    ∃ g : S → ℝ, Measurable g ∧
      ∀ θ : Θ, (P θ)[A.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap T mS] =ᵐ[P θ]
        g ∘ T := by
  obtain ⟨φ, hφ_meas, hφ_ae⟩ := hT.isSufficientSigmaAlgebra.condExp_indicator hA
  obtain ⟨g, hg_meas, rfl⟩ := hφ_meas.exists_eq_measurable_comp
  exact ⟨g, hg_meas, hφ_ae⟩

/-- Doob–Dynkin factorization of conditional expectations of bounded measurable functions for a
sufficient statistic on a family of finite measures. -/
theorem IsCondExpSufficientStatistic.exists_measurable_condExp_bounded
    {Θ Ω S : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S]
    {P : Θ → Measure Ω} [∀ θ, IsFiniteMeasure (P θ)] {T : Ω → S}
    (hT : IsCondExpSufficientStatistic P T) {f : Ω → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    ∃ g : S → ℝ, Measurable g ∧
      ∀ θ : Θ, (P θ)[f | MeasurableSpace.comap T mS] =ᵐ[P θ] g ∘ T := by
  obtain ⟨φ, hφ_meas, hφ_ae⟩ := hT.isSufficientSigmaAlgebra.condExp_bounded hf hC
  obtain ⟨g, hg_meas, rfl⟩ := hφ_meas.exists_eq_measurable_comp
  exact ⟨g, hg_meas, hφ_ae⟩

/-- Post-composition of a sufficient statistic $T : \Omega \to S$ with a measurable map
$f : S \to S'$ preserves sufficiency whenever $\sigma(T) \le \sigma(f \circ T)$. -/
theorem IsCondExpSufficientStatistic.comp
    {Θ Ω S S' : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S] [mS' : MeasurableSpace S']
    {P : Θ → Measure Ω} {T : Ω → S} (hT : IsCondExpSufficientStatistic P T)
    {f : S → S'} (hf : Measurable f)
    (hle : MeasurableSpace.comap T mS ≤ MeasurableSpace.comap (f ∘ T) mS') :
    IsCondExpSufficientStatistic P (f ∘ T) := by
  have hle' : MeasurableSpace.comap (f ∘ T) mS' ≤ MeasurableSpace.comap T mS := by
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hf.comap_le
  have heq : MeasurableSpace.comap (f ∘ T) mS' = MeasurableSpace.comap T mS :=
    le_antisymm hle' hle
  exact ⟨hf.comp hT.measurable,
    (isSufficientSigmaAlgebra_congr heq).mpr hT.isSufficientSigmaAlgebra⟩

/-- Post-composition with a measurable map admitting a measurable left inverse preserves sufficiency
of a statistic. -/
theorem IsCondExpSufficientStatistic.comp_of_leftInverse
    {Θ Ω S S' : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S] [mS' : MeasurableSpace S']
    {P : Θ → Measure Ω} {T : Ω → S} (hT : IsCondExpSufficientStatistic P T)
    {f : S → S'} (hf : Measurable f) {g : S' → S} (hg : Measurable g)
    (hgf : ∀ s, g (f s) = s) :
    IsCondExpSufficientStatistic P (f ∘ T) := by
  refine hT.comp hf ?_
  have hcomp : T = g ∘ (f ∘ T) := by
    ext ω
    exact (hgf (T ω)).symm
  conv_lhs => rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hg.comap_le

/-- Post-composition with a measurable embedding preserves sufficiency of a statistic. -/
theorem IsCondExpSufficientStatistic.comp_measurableEmbedding
    {Θ Ω S S' : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S] [mS' : MeasurableSpace S']
    {P : Θ → Measure Ω} {T : Ω → S} (hT : IsCondExpSufficientStatistic P T)
    {f : S → S'} (hf : MeasurableEmbedding f) :
    IsCondExpSufficientStatistic P (f ∘ T) :=
  hT.comp hf.measurable (by rw [← MeasurableSpace.comap_comp, hf.comap_eq])

/-- Post-composition with a measurable equivalence preserves sufficiency of a statistic. -/
theorem IsCondExpSufficientStatistic.comp_measurableEquiv
    {Θ Ω S S' : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S] [mS' : MeasurableSpace S']
    {P : Θ → Measure Ω} {T : Ω → S} (hT : IsCondExpSufficientStatistic P T) (e : S ≃ᵐ S') :
    IsCondExpSufficientStatistic P (e ∘ T) :=
  hT.comp_measurableEmbedding e.measurableEmbedding

/-- The identity map `id : Ω → Ω` is a sufficient statistic for any family of finite measures. -/
theorem isCondExpSufficientStatistic_id {Θ Ω : Type*} [m₀ : MeasurableSpace Ω]
    (P : Θ → Measure Ω) [∀ θ, IsFiniteMeasure (P θ)] :
    IsCondExpSufficientStatistic P id := by
  have hcomap : MeasurableSpace.comap (id : Ω → Ω) m₀ = m₀ := MeasurableSpace.comap_id
  refine ⟨measurable_id, hcomap.le, fun A hA ↦ ?_⟩
  refine ⟨A.indicator (fun _ ↦ (1 : ℝ)), ?_, fun θ ↦ ?_⟩
  · exact (measurable_const.indicator hA).mono hcomap.symm.le le_rfl
  · have hsm : StronglyMeasurable[MeasurableSpace.comap id m₀]
        (A.indicator (fun _ ↦ (1 : ℝ))) :=
      (measurable_const.indicator hA).stronglyMeasurable.mono hcomap.symm.le
    have hint : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) (P θ) :=
      (integrable_const (1 : ℝ)).indicator hA
    rw [condExp_of_stronglyMeasurable hcomap.le hsm hint]

end SufficiencyDefinitions

/-! ### Neyman–Fisher Factorization Theorem -/

section NeymanFisher

private lemma lintegral_condLExp_mul_eq {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] (hm : m ≤ m₀) (ν : Measure Ω) [SigmaFinite (ν.trim hm)]
    {X : Ω → ℝ≥0∞} (hX : Measurable X) {w : Ω → ℝ≥0∞} (hw : Measurable[m] w) :
    ∫⁻ ω, ν⁻[X | m] ω * w ω ∂ν = ∫⁻ ω, X ω * w ω ∂ν := by
  refine @Measurable.ennreal_induction Ω m
    (fun u ↦ ∫⁻ ω, ν⁻[X | m] ω * u ω ∂ν = ∫⁻ ω, X ω * u ω ∂ν) ?_ ?_ ?_ w hw
  · intro c s hs
    have h1 : (fun ω ↦ ν⁻[X | m] ω * s.indicator (fun _ ↦ c) ω) =
        s.indicator (fun ω ↦ c * ν⁻[X | m] ω) := by
      ext ω
      by_cases hω : ω ∈ s <;> simp [hω, mul_comm]
    have h2 : (fun ω ↦ X ω * s.indicator (fun _ ↦ c) ω) =
        s.indicator (fun ω ↦ c * X ω) := by
      ext ω
      by_cases hω : ω ∈ s <;> simp [hω, mul_comm]
    rw [h1, h2, lintegral_indicator (hm s hs), lintegral_indicator (hm s hs),
      lintegral_const_mul c ((measurable_condLExp m ν X).mono hm le_rfl),
      lintegral_const_mul c hX, setLIntegral_condLExp hm ν X hs]
  · intro u v _ hu hv ihu ihv
    have hm1 : Measurable (fun ω ↦ ν⁻[X | m] ω * u ω) :=
      ((measurable_condLExp m ν X).mono hm le_rfl).mul (hu.mono hm le_rfl)
    have hm2 : Measurable (fun ω ↦ X ω * u ω) := hX.mul (hu.mono hm le_rfl)
    have h1 : (fun ω ↦ ν⁻[X | m] ω * (u + v) ω) =
        fun ω ↦ ν⁻[X | m] ω * u ω + ν⁻[X | m] ω * v ω := by
      ext ω; exact mul_add _ _ _
    have h2 : (fun ω ↦ X ω * (u + v) ω) =
        fun ω ↦ X ω * u ω + X ω * v ω := by
      ext ω; exact mul_add _ _ _
    rw [h1, h2, lintegral_add_left hm1, lintegral_add_left hm2, ihu, ihv]
  · intro u hu hmono ih
    have hmono1 : Monotone (fun n ω ↦ ν⁻[X | m] ω * u n ω) := fun i j hij ω ↦ by
      dsimp only
      gcongr
      exact hmono hij ω
    have hmono2 : Monotone (fun n ω ↦ X ω * u n ω) := fun i j hij ω ↦ by
      dsimp only
      gcongr
      exact hmono hij ω
    have hm1 : ∀ n, Measurable (fun ω ↦ ν⁻[X | m] ω * u n ω) := fun n ↦
      ((measurable_condLExp m ν X).mono hm le_rfl).mul ((hu n).mono hm le_rfl)
    have hm2 : ∀ n, Measurable (fun ω ↦ X ω * u n ω) := fun n ↦
      hX.mul ((hu n).mono hm le_rfl)
    have hsup1 : (fun ω ↦ ν⁻[X | m] ω * ⨆ n, u n ω) = fun ω ↦ ⨆ n, ν⁻[X | m] ω * u n ω := by
      ext ω; exact ENNReal.mul_iSup (ν⁻[X | m] ω) (fun n ↦ u n ω)
    have hsup2 : (fun ω ↦ X ω * ⨆ n, u n ω) = fun ω ↦ ⨆ n, X ω * u n ω := by
      ext ω; exact ENNReal.mul_iSup (X ω) (fun n ↦ u n ω)
    rw [hsup1, hsup2, lintegral_iSup hm1 hmono1, lintegral_iSup hm2 hmono2]
    exact iSup_congr ih

/-- Sufficiency from a factorized density against a measure $\nu$ whose restriction
$\nu|_{\sigma(T)}$ is $\sigma$-finite. -/
theorem IsCondExpSufficientStatistic.of_withDensity_comp
    {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω] [mS : MeasurableSpace S]
    {P : Θ → Measure Ω} [∀ θ, IsFiniteMeasure (P θ)]
    {T : Ω → S} (hT : Measurable T)
    {ν : Measure Ω} [SigmaFinite (ν.trim hT.comap_le)]
    {g : Θ → S → ℝ≥0∞} (hg : ∀ θ, Measurable (g θ))
    (hP : ∀ θ, P θ = ν.withDensity (fun ω ↦ g θ (T ω))) :
    IsCondExpSufficientStatistic P T := by
  refine ⟨hT, hT.comap_le, fun A hA ↦ ?_⟩
  have hm : MeasurableSpace.comap T mS ≤ m₀ := hT.comap_le
  let X : Ω → ℝ≥0∞ := A.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hX : Measurable X := measurable_const.indicator hA
  let ψ : Ω → ℝ≥0∞ := ν⁻[X | MeasurableSpace.comap T mS]
  have hψ_meas : Measurable[MeasurableSpace.comap T mS] ψ :=
    measurable_condLExp (MeasurableSpace.comap T mS) ν X
  refine ⟨fun ω ↦ (ψ ω).toReal, hψ_meas.ennreal_toReal, fun θ ↦ ?_⟩
  let w : Ω → ℝ≥0∞ := fun ω ↦ g θ (T ω)
  have hw_m : Measurable[MeasurableSpace.comap T mS] w :=
    (hg θ).comp (measurable_iff_comap_le.mpr le_rfl)
  have hw_meas : Measurable w := hw_m.mono hm le_rfl
  have hsetL : ∀ s : Set Ω, MeasurableSet[MeasurableSpace.comap T mS] s →
      ∫⁻ ω in s, ψ ω ∂(P θ) = ∫⁻ ω in s, X ω ∂(P θ) := by
    intro s hs
    have hψ_s : Measurable (s.indicator ψ) := (hψ_meas.mono hm le_rfl).indicator (hm s hs)
    have hX_s : Measurable (s.indicator X) := hX.indicator (hm s hs)
    rw [hP θ, ← lintegral_indicator (hm s hs), ← lintegral_indicator (hm s hs),
      lintegral_withDensity_eq_lintegral_mul ν hw_meas hψ_s,
      lintegral_withDensity_eq_lintegral_mul ν hw_meas hX_s]
    have h1 : (w * s.indicator ψ) = fun ω ↦ ψ ω * s.indicator w ω := by
      ext ω; by_cases hω : ω ∈ s <;> simp [hω, mul_comm]
    have h2 : (w * s.indicator X) = fun ω ↦ X ω * s.indicator w ω := by
      ext ω; by_cases hω : ω ∈ s <;> simp [hω, mul_comm]
    rw [h1, h2]
    exact lintegral_condLExp_mul_eq hm ν hX (hw_m.indicator hs)
  have huniv_lt : ∫⁻ ω, ψ ω ∂(P θ) < ∞ := by
    rw [← setLIntegral_univ, hsetL Set.univ MeasurableSet.univ, setLIntegral_univ]
    calc ∫⁻ ω, X ω ∂(P θ) ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(P θ) :=
          lintegral_mono fun ω ↦ Set.indicator_le_self A (fun _ ↦ (1 : ℝ≥0∞)) ω
      _ = P θ Set.univ := lintegral_one
      _ < ∞ := measure_lt_top (P θ) Set.univ
  have hψ_lt_top : ∀ᵐ ω ∂(P θ), ψ ω < ∞ :=
    ae_lt_top (hψ_meas.mono hm le_rfl) huniv_lt.ne
  have hφ_int : Integrable (fun ω ↦ (ψ ω).toReal) (P θ) := by
    refine (integrable_toReal_iff (hψ_meas.mono hm le_rfl).aemeasurable ?_).mpr huniv_lt.ne
    filter_upwards [hψ_lt_top] with ω hω using hω.ne
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm
    ((integrable_const (1 : ℝ)).indicator hA)
    (fun t _ _ ↦ hφ_int.integrableOn) (fun s hs _ ↦ ?_)
    hψ_meas.ennreal_toReal.stronglyMeasurable.aestronglyMeasurable).symm
  have h_ofReal_ψ : (fun ω ↦ ENNReal.ofReal (ψ ω).toReal) =ᵐ[P θ] ψ := by
    filter_upwards [hψ_lt_top] with ω hω
    exact ENNReal.ofReal_toReal hω.ne
  have h_ofReal_X : (fun ω ↦ ENNReal.ofReal (A.indicator (fun _ ↦ (1 : ℝ)) ω)) = X := by
    ext ω
    by_cases hω : ω ∈ A <;> simp [X, hω]
  have h_enn : ENNReal.ofReal (∫ ω in s, (ψ ω).toReal ∂(P θ)) =
      ENNReal.ofReal (∫ ω in s, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂(P θ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hφ_int.integrableOn
        (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg),
      ofReal_integral_eq_lintegral_ofReal
        ((integrable_const (1 : ℝ)).indicator hA).integrableOn
        (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω),
      setLIntegral_congr_fun_ae (hm s hs) (h_ofReal_ψ.mono fun _ h _ ↦ h),
      h_ofReal_X, hsetL s hs]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
    (integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)).mp h_enn

private lemma exists_finiteMeasure_dominating_sigmaFinite
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ] :
    ∃ μ' : Measure Ω, IsFiniteMeasure μ' ∧ μ ≪ μ' := by
  let w : Ω → ℝ≥0∞ := fun x ↦
    ((2⁻¹ : ℝ≥0∞) ^ (spanningSetsIndex μ x + 1)) *
      (μ (spanningSets μ (spanningSetsIndex μ x)) + 1)⁻¹
  have hw_meas : Measurable w :=
    (measurable_of_countable (fun n : ℕ ↦
      ((2⁻¹ : ℝ≥0∞) ^ (n + 1)) * (μ (spanningSets μ n) + 1)⁻¹)).comp
      (measurableSet_spanningSetsIndex μ)
  have hw_pos : ∀ x, 0 < w x := by
    intro x
    set n := spanningSetsIndex μ x
    have h1 : (2⁻¹ : ℝ≥0∞) ^ (n + 1) ≠ 0 :=
      pow_ne_zero (n + 1) (ENNReal.inv_ne_zero.mpr (by norm_num))
    have hlt : μ (spanningSets μ n) + 1 < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨measure_spanningSets_lt_top μ n, ENNReal.one_lt_top⟩
    have h2 : (μ (spanningSets μ n) + 1)⁻¹ ≠ 0 := (ENNReal.inv_pos.mpr hlt.ne).ne'
    exact ENNReal.mul_pos h1 h2
  have hw_int : ∫⁻ x, w x ∂μ ≤ 1 := by
    let B : ℕ → Set Ω := disjointed (spanningSets μ)
    have hB_meas : ∀ n, MeasurableSet (B n) :=
      MeasurableSet.disjointed (measurableSet_spanningSets μ)
    have hB_disj : Pairwise fun i j ↦ Disjoint (B i) (B j) := disjoint_disjointed (spanningSets μ)
    have hB_univ : ⋃ n, B n = Set.univ :=
      (iUnion_disjointed (f := spanningSets μ)).trans (iUnion_spanningSets μ)
    rw [← setLIntegral_univ, ← hB_univ, lintegral_iUnion hB_meas hB_disj]
    have hterm : ∀ n : ℕ, ∫⁻ x in B n, w x ∂μ ≤ (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
      intro n
      have hcongr : ∫⁻ x in B n, w x ∂μ =
          ∫⁻ _ in B n, ((2⁻¹ : ℝ≥0∞) ^ (n + 1)) * (μ (spanningSets μ n) + 1)⁻¹ ∂μ := by
        refine setLIntegral_congr_fun (hB_meas n) fun x hx ↦ ?_
        dsimp only [w]
        rw [(spanningSetsIndex_eq_iff μ).mpr hx]
      rw [hcongr, setLIntegral_const, mul_assoc]
      refine mul_le_of_le_one_right' ?_
      have hle : μ (B n) ≤ μ (spanningSets μ n) + 1 :=
        (measure_mono (disjointed_subset (spanningSets μ) n)).trans le_self_add
      have hmul : (μ (spanningSets μ n) + 1)⁻¹ * μ (B n) ≤
          (μ (spanningSets μ n) + 1)⁻¹ * (μ (spanningSets μ n) + 1) :=
        mul_le_mul_of_nonneg_left hle bot_le
      exact hmul.trans (ENNReal.inv_mul_le_one (μ (spanningSets μ n) + 1))
    refine (tsum_le_tsum hterm).trans_eq ?_
    rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  refine ⟨μ.withDensity w,
    isFiniteMeasure_withDensity (hw_int.trans_lt ENNReal.one_lt_top).ne,
    withDensity_absolutelyContinuous' hw_meas.aemeasurable (ae_of_all _ fun x ↦ (hw_pos x).ne')⟩

private lemma exists_seq_dominating_family
    {Θ Ω : Type*} [MeasurableSpace Ω] [Nonempty Θ]
    (P : Θ → Measure Ω) [∀ θ, IsFiniteMeasure (P θ)]
    {μ : Measure Ω} [SigmaFinite μ] (hμ : ∀ θ, P θ ≪ μ) :
    ∃ (θSeq : ℕ → Θ) (c : ℕ → ℝ≥0∞),
      (∀ n, 0 < c n) ∧
      IsFiniteMeasure (Measure.sum fun n ↦ c n • P (θSeq n)) ∧
      ∀ θ, P θ ≪ Measure.sum fun n ↦ c n • P (θSeq n) := by
  obtain ⟨μ', hμ'_fin, hμ_ac⟩ := exists_finiteMeasure_dominating_sigmaFinite μ
  have hμ' : ∀ θ, P θ ≪ μ' := fun θ ↦ (hμ θ).trans hμ_ac
  let f : Θ → Ω → ℝ≥0∞ := fun θ ↦ (P θ).rnDeriv μ'
  have hf_meas : ∀ θ, Measurable (f θ) := fun θ ↦ Measure.measurable_rnDeriv (P θ) μ'
  have hf_eq : ∀ θ, μ'.withDensity (f θ) = P θ := fun θ ↦
    Measure.withDensity_rnDeriv_eq (P θ) μ' (hμ' θ)
  let S : Θ → Set Ω := fun θ ↦ {ω | 0 < f θ ω}
  have hS_meas : ∀ θ, MeasurableSet (S θ) := fun θ ↦
    measurableSet_lt measurable_const (hf_meas θ)
  have hP_compl : ∀ θ, P θ (S θ)ᶜ = 0 := by
    intro θ
    rw [← hf_eq θ, withDensity_apply _ (hS_meas θ).compl,
      setLIntegral_eq_zero_iff (hS_meas θ).compl (hf_meas θ)]
    refine (ae_restrict_iff' (hS_meas θ).compl).mp
      (ae_restrict_of_forall_mem (hS_meas θ).compl fun ω hω ↦ ?_)
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, nonpos_iff_eq_zero, S] at hω
    exact hω
  let supDiff : Set Ω → ℝ := fun U ↦ ⨆ θ : Θ, (μ' (S θ \ U)).toReal
  have hsup_bdd : ∀ U : Set Ω, BddAbove (Set.range fun θ : Θ ↦ (μ' (S θ \ U)).toReal) :=
    fun U ↦ ⟨(μ' Set.univ).toReal, Set.forall_mem_range.mpr fun θ ↦
      ENNReal.toReal_mono (measure_ne_top μ' Set.univ) (measure_mono (Set.subset_univ _))⟩
  have hsup_nn : ∀ U : Set Ω, 0 ≤ supDiff U := fun U ↦
    le_ciSup_of_le (hsup_bdd U) (Classical.arbitrary Θ) ENNReal.toReal_nonneg
  have exists_greedy : ∀ U : Set Ω, ∃ θ : Θ, supDiff U / 2 ≤ (μ' (S θ \ U)).toReal := by
    intro U
    rcases eq_or_lt_of_le (hsup_nn U) with h0 | hpos
    · exact ⟨Classical.arbitrary Θ, by rw [← h0, zero_div]; exact ENNReal.toReal_nonneg⟩
    · obtain ⟨θ, hθ⟩ := exists_lt_of_lt_ciSup (half_lt_self hpos)
      exact ⟨θ, hθ.le⟩
  choose chooseNext hchooseNext using exists_greedy
  let U : ℕ → Set Ω := Nat.rec ∅ (fun _ prev ↦ prev ∪ S (chooseNext prev))
  let θSeq : ℕ → Θ := fun n ↦ chooseNext (U n)
  have hU_meas : ∀ n, MeasurableSet (U n) := by
    intro n
    induction n with
    | zero => exact MeasurableSet.empty
    | succ n ih => exact ih.union (hS_meas _)
  have hU_mono : Monotone U := monotone_nat_of_le_succ fun _ ↦ Set.subset_union_left
  let D : ℕ → Set Ω := fun n ↦ S (θSeq n) \ U n
  have hD_meas : ∀ n, MeasurableSet (D n) := fun n ↦ (hS_meas _).diff (hU_meas n)
  have hD_disj : Pairwise fun i j ↦ Disjoint (D i) (D j) := by
    intro m n hmn
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · refine Set.disjoint_left.mpr fun ω hωm hωn ↦ hωn.2 ?_
      exact hU_mono (Nat.succ_le_of_lt hlt) (Set.mem_union_right (U m) hωm.1)
    · exact False.elim (hmn rfl)
    · refine Set.disjoint_right.mpr fun ω hωn hωm ↦ hωm.2 ?_
      exact hU_mono (Nat.succ_le_of_lt hgt) (Set.mem_union_right (U n) hωn.1)
  have hD_sum_ne_top : (∑' n : ℕ, μ' (D n)) ≠ ∞ := by
    rw [← measure_iUnion hD_disj hD_meas]
    exact measure_ne_top μ' _
  have hD_tendsto : Tendsto (fun n ↦ (μ' (D n)).toReal) atTop (𝓝 0) :=
    (ENNReal.summable_toReal hD_sum_ne_top).tendsto_atTop_zero
  have hsup_tendsto : Tendsto (fun n ↦ supDiff (U n)) atTop (𝓝 0) := by
    have hhalf : Tendsto (fun n ↦ supDiff (U n) / 2) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ div_nonneg (hsup_nn (U n)) zero_le_two)
        (fun n ↦ hchooseNext (U n)) hD_tendsto
    have h2 : Tendsto (fun n ↦ 2 * (supDiff (U n) / 2)) atTop (𝓝 (2 * 0)) := hhalf.const_mul 2
    simpa only [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), mul_zero] using h2
  let UInf : Set Ω := ⋃ n : ℕ, U n
  have hS_diff_null : ∀ θ : Θ, μ' (S θ \ UInf) = 0 := by
    intro θ
    have hle_zero : (μ' (S θ \ UInf)).toReal ≤ 0 := by
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds hsup_tendsto fun n ↦ ?_
      have hsub : S θ \ UInf ⊆ S θ \ U n :=
        Set.sdiff_subset_sdiff_right (Set.subset_iUnion U n)
      exact (ENNReal.toReal_mono (measure_ne_top μ' _) (measure_mono hsub)).trans
        (le_ciSup (hsup_bdd (U n)) θ)
    have htoReal0 : (μ' (S θ \ UInf)).toReal = 0 :=
      le_antisymm hle_zero ENNReal.toReal_nonneg
    simpa only [ENNReal.toReal_eq_zero_iff, measure_ne_top μ' _, or_false] using htoReal0
  let c : ℕ → ℝ≥0∞ := fun n ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1) * (P (θSeq n) Set.univ + 1)⁻¹
  have hc_pos : ∀ n, 0 < c n := fun n ↦
    ENNReal.mul_pos (ENNReal.pow_ne_zero (ENNReal.inv_ne_zero.mpr (by norm_num)) _)
      (ENNReal.inv_pos.mpr (ENNReal.add_lt_top.mpr
        ⟨measure_lt_top (P (θSeq n)) Set.univ, ENNReal.one_lt_top⟩).ne).ne'
  let PInf : Measure Ω := Measure.sum fun n ↦ c n • P (θSeq n)
  have hPInf_fin : IsFiniteMeasure PInf := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm : ∀ n : ℕ, (c n • P (θSeq n)) Set.univ ≤ (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
      intro n
      rw [smul_apply, smul_eq_mul, mul_assoc]
      refine mul_le_of_le_one_right' ?_
      have hmul : (P (θSeq n) Set.univ + 1)⁻¹ * P (θSeq n) Set.univ ≤
          (P (θSeq n) Set.univ + 1)⁻¹ * (P (θSeq n) Set.univ + 1) :=
        mul_le_mul_of_nonneg_left le_self_add bot_le
      exact hmul.trans (ENNReal.inv_mul_le_one (P (θSeq n) Set.univ + 1))
    refine (tsum_le_tsum hterm).trans_lt ?_
    rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
    exact ENNReal.one_lt_top
  refine ⟨θSeq, c, hc_pos, hPInf_fin, fun θ ↦ Measure.AbsolutelyContinuous.mk fun E hE hEP ↦ ?_⟩
  rw [Measure.sum_apply _ hE, tsum_eq_zero_iff] at hEP
  have hE_seq : ∀ n : ℕ, μ' (E ∩ S (θSeq n)) = 0 := by
    intro n
    have hPnE : P (θSeq n) E = 0 := by
      have hn0 := hEP n
      rw [smul_apply, smul_eq_mul, mul_eq_zero] at hn0
      exact hn0.resolve_left (hc_pos n).ne'
    have hES_meas : MeasurableSet (E ∩ S (θSeq n)) := hE.inter (hS_meas (θSeq n))
    have hint0 : ∫⁻ ω in E ∩ S (θSeq n), f (θSeq n) ω ∂μ' = 0 := by
      refine le_antisymm ?_ bot_le
      calc ∫⁻ ω in E ∩ S (θSeq n), f (θSeq n) ω ∂μ'
          ≤ ∫⁻ ω in E, f (θSeq n) ω ∂μ' :=
            lintegral_mono_set Set.inter_subset_left
        _ = P (θSeq n) E := by rw [← hf_eq (θSeq n), withDensity_apply _ hE]
        _ = 0 := hPnE
    have hae0 := (lintegral_eq_zero_iff (hf_meas (θSeq n))).mp hint0
    have hae_pos : ∀ᵐ ω ∂(μ'.restrict (E ∩ S (θSeq n))), f (θSeq n) ω ≠ 0 :=
      ae_restrict_of_forall_mem hES_meas fun ω hω ↦ ne_of_gt hω.2
    have hae_false : ∀ᵐ _ ∂(μ'.restrict (E ∩ S (θSeq n))), False := by
      filter_upwards [hae0, hae_pos] with ω h1 h2
      exact h2 h1
    simpa [Measure.restrict_apply_univ] using hae_false
  have hE_U : ∀ n : ℕ, μ' (E ∩ U n) = 0 := by
    intro n
    induction n with
    | zero => simp [U]
    | succ n ih =>
      have hsub : E ∩ U (n + 1) ⊆ (E ∩ U n) ∪ (E ∩ S (θSeq n)) := by
        intro ω ⟨hωE, hωU⟩
        rcases hωU with hωU | hωS
        · exact Or.inl ⟨hωE, hωU⟩
        · exact Or.inr ⟨hωE, hωS⟩
      exact measure_mono_null hsub (measure_union_null ih (hE_seq n))
  have hE_UInf : μ' (E ∩ UInf) = 0 := by
    rw [Set.inter_iUnion]
    exact measure_iUnion_null hE_U
  have hE_Sθ : μ' (E ∩ S θ) = 0 := by
    have hsub : E ∩ S θ ⊆ (E ∩ UInf) ∪ (S θ \ UInf) := by
      intro ω ⟨hωE, hωS⟩
      by_cases hωU : ω ∈ UInf
      · exact Or.inl ⟨hωE, hωU⟩
      · exact Or.inr ⟨hωS, hωU⟩
    exact measure_mono_null hsub (measure_union_null hE_UInf (hS_diff_null θ))
  have hP_ES : P θ (E ∩ S θ) = 0 := hμ' θ hE_Sθ
  have hP_ESc : P θ (E ∩ (S θ)ᶜ) = 0 := measure_mono_null Set.inter_subset_right (hP_compl θ)
  have hE_split : E ⊆ (E ∩ S θ) ∪ (E ∩ (S θ)ᶜ) := fun ω hω ↦
    if h : ω ∈ S θ then Or.inl ⟨hω, h⟩ else Or.inr ⟨hω, h⟩
  exact measure_mono_null hE_split (measure_union_null hP_ES hP_ESc)

/-- **Neyman–Fisher Factorization Theorem** ($\mathbb{R}_{\ge 0}^\infty$-valued density form):
if a family of probability measures $P : \Theta \to \mathrm{Measure}\,\Omega$ is dominated by a
$\sigma$-finite measure $\mu$ with densities $\frac{dP(\theta)}{d\mu}(\omega) = g_\theta(T(\omega))
\cdot h(\omega)$ for measurable $T : \Omega \to S$, $g_\theta : S \to [0, \infty]$, and
$h : \Omega \to [0, \infty]$, then $T$ is a sufficient statistic for $P$. -/
theorem neyman_fisher_factorization_ennreal
    {Θ Ω S : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S]
    {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {μ : Measure Ω} [SigmaFinite μ]
    {T : Ω → S} (hT : Measurable T)
    {g : Θ → S → ℝ≥0∞} (hg : ∀ θ, Measurable (g θ))
    {h : Ω → ℝ≥0∞} (hh : Measurable h)
    (hP : ∀ θ, P θ = μ.withDensity (fun ω ↦ g θ (T ω) * h ω)) :
    IsCondExpSufficientStatistic P T := by
  let _ : ∀ θ, IsFiniteMeasure (P θ) := fun θ ↦ inferInstance
  rcases isEmpty_or_nonempty Θ with hΘ | hΘ
  · exact ⟨hT, hT.comap_le, fun _ _ ↦ ⟨fun _ ↦ 0, measurable_const, fun θ ↦ IsEmpty.elim hΘ θ⟩⟩
  have hμ_ac : ∀ θ, P θ ≪ μ := fun θ ↦ by
    rw [hP θ]
    exact withDensity_absolutelyContinuous _ _
  obtain ⟨θSeq, c, _, hPInf_fin, hPInf_dom⟩ := exists_seq_dominating_family P hμ_ac
  let PInf : Measure Ω := Measure.sum fun n ↦ c n • P (θSeq n)
  let GInf : S → ℝ≥0∞ := fun s ↦ ∑' n : ℕ, c n * g (θSeq n) s
  have hGInf_meas : Measurable GInf :=
    Measurable.tsum fun n ↦ measurable_const.mul (hg (θSeq n))
  have hPInf_dens : PInf = μ.withDensity (fun ω ↦ GInf (T ω) * h ω) := by
    have h1 : ∀ n : ℕ, c n • P (θSeq n) =
        μ.withDensity (fun ω ↦ c n * (g (θSeq n) (T ω) * h ω)) := by
      intro n
      rw [hP (θSeq n)]
      exact (withDensity_smul (μ := μ) (c n) (((hg (θSeq n)).comp hT).mul hh)).symm
    have hsum_fn : (∑' n : ℕ, (fun ω ↦ c n * (g (θSeq n) (T ω) * h ω))) =
        fun ω ↦ GInf (T ω) * h ω := by
      ext ω
      rw [ENNReal.tsum_apply]
      dsimp only [GInf]
      have hmul := (ENNReal.tsum_mul_right (f := fun n ↦ c n * g (θSeq n) (T ω)) (a := h ω)).symm
      rw [hmul]
      exact tsum_congr fun n ↦ (mul_assoc _ _ _).symm
    have hsum_meas : PInf =
        Measure.sum fun n ↦ μ.withDensity (fun ω ↦ c n * (g (θSeq n) (T ω) * h ω)) := by
      dsimp only [PInf]
      simp_rw [h1]
    have htsum := @withDensity_tsum Ω _ μ ℕ _
      (fun n ω ↦ c n * (g (θSeq n) (T ω) * h ω))
      (fun n ↦ measurable_const.mul (((hg (θSeq n)).comp hT).mul hh))
    rw [hsum_meas, ← htsum, hsum_fn]
  classical
  let gTilde : Θ → S → ℝ≥0∞ := fun θ s ↦
    if GInf s = 0 ∨ GInf s = ⊤ then 0 else g θ s / GInf s
  have hgTilde_meas : ∀ θ, Measurable (gTilde θ) := fun θ ↦ by
    have hset : MeasurableSet {s : S | GInf s = 0 ∨ GInf s = ⊤} :=
      (hGInf_meas (measurableSet_singleton 0)).union (hGInf_meas (measurableSet_singleton ⊤))
    exact Measurable.ite hset measurable_const ((hg θ).div hGInf_meas)
  have h_top_null : ∀ᵐ ω ∂μ, GInf (T ω) * h ω < ∞ := by
    have huniv : ∫⁻ ω, GInf (T ω) * h ω ∂μ ≠ ∞ := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hPInf_dens]
      exact measure_ne_top PInf Set.univ
    exact ae_lt_top ((hGInf_meas.comp hT).mul hh) huniv
  refine IsCondExpSufficientStatistic.of_withDensity_comp hT (ν := PInf) hgTilde_meas fun θ ↦ ?_
  have hwd : (μ.withDensity (fun ω ↦ GInf (T ω) * h ω)).withDensity (gTilde θ ∘ T) =
      μ.withDensity ((fun ω ↦ GInf (T ω) * h ω) * (gTilde θ ∘ T)) :=
    (withDensity_mul μ ((hGInf_meas.comp hT).mul hh) ((hgTilde_meas θ).comp hT)).symm
  rw [hPInf_dens]
  change P θ = (μ.withDensity (fun ω ↦ GInf (T ω) * h ω)).withDensity (gTilde θ ∘ T)
  rw [hwd, hP θ]
  refine withDensity_congr_ae ?_
  have hE0_meas : MeasurableSet {ω : Ω | GInf (T ω) = 0} :=
    (hGInf_meas.comp hT) (measurableSet_singleton 0)
  have hPInf_E0 : PInf {ω : Ω | GInf (T ω) = 0} = 0 := by
    have hdens_eq : (fun ω ↦ GInf (T ω) * h ω) = (GInf ∘ T) * h := rfl
    rw [hPInf_dens, hdens_eq, withDensity_apply _ hE0_meas,
      setLIntegral_eq_zero_iff hE0_meas ((hGInf_meas.comp hT).mul hh)]
    refine (ae_restrict_iff' hE0_meas).mp
      (ae_restrict_of_forall_mem hE0_meas fun ω hω ↦ ?_)
    simp only [Set.mem_ofPred_eq] at hω
    simp [hω]
  have hPθ_E0 : P θ {ω : Ω | GInf (T ω) = 0} = 0 := hPInf_dom θ hPInf_E0
  have h_zero_ae : ∀ᵐ ω ∂μ, GInf (T ω) = 0 → g θ (T ω) * h ω = 0 := by
    have hint0 : ∫⁻ ω in {ω : Ω | GInf (T ω) = 0}, (g θ ∘ T * h) ω ∂μ = 0 := by
      have hdens_θ : (g θ ∘ T * h) = fun ω ↦ g θ (T ω) * h ω := rfl
      rw [hdens_θ, ← withDensity_apply _ hE0_meas, ← hP θ]
      exact hPθ_E0
    have hae := (ae_restrict_iff' hE0_meas).mp
      ((lintegral_eq_zero_iff (((hg θ).comp hT).mul hh)).mp hint0).eventually
    filter_upwards [hae] with ω hω h0
    exact hω h0
  filter_upwards [h_top_null, h_zero_ae] with ω hlt hzero
  dsimp only [gTilde, Pi.mul_apply, Function.comp_apply]
  by_cases h0 : GInf (T ω) = 0
  · simp [h0, hzero h0]
  · by_cases htop : GInf (T ω) = ⊤
    · have hh0 : h ω = 0 := by
        by_contra hhne
        rw [htop, ENNReal.top_mul hhne] at hlt
        exact lt_irrefl ⊤ hlt
      simp [htop, hh0]
    · simp only [h0, htop, or_self, ↓reduceIte]
      rw [mul_assoc, mul_comm (h ω), ← mul_assoc, ENNReal.mul_div_cancel h0 htop]

/-- **Neyman–Fisher Factorization Theorem** (real-valued density form): if a family of
probability measures $P : \Theta \to \mathrm{Measure}\,\Omega$ is dominated by a $\sigma$-finite
measure $\mu$ with densities $\frac{dP(\theta)}{d\mu}(\omega) = g_\theta(T(\omega))\,h(\omega)$ for
measurable $T : \Omega \to S$, nonnegative measurable $g_\theta : S \to \mathbb{R}$, and measurable
$h : \Omega \to \mathbb{R}$, then $T$ is a sufficient statistic for $P$. -/
theorem neyman_fisher_factorization
    {Θ Ω S : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S]
    {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {μ : Measure Ω} [SigmaFinite μ]
    {T : Ω → S} (hT : Measurable T)
    {g : Θ → S → ℝ} (hg : ∀ θ, Measurable (g θ)) (hg_nn : ∀ θ s, 0 ≤ g θ s)
    {h : Ω → ℝ} (hh : Measurable h)
    (hP : ∀ θ, P θ = μ.withDensity (fun ω ↦ ENNReal.ofReal (g θ (T ω) * h ω))) :
    IsCondExpSufficientStatistic P T := by
  refine neyman_fisher_factorization_ennreal (μ := μ) hT
    (fun θ ↦ ENNReal.measurable_ofReal.comp (hg θ)) (ENNReal.measurable_ofReal.comp hh)
    fun θ ↦ ?_
  rw [hP θ]
  refine withDensity_congr_ae (ae_of_all _ fun ω ↦ ?_)
  exact ENNReal.ofReal_mul (hg_nn θ (T ω))

private lemma exists_eq_measurable_comp_ennreal
    {Ω S : Type*} [mS : MeasurableSpace S]
    {T : Ω → S} {u : Ω → ℝ≥0∞} (hu : Measurable[MeasurableSpace.comap T mS] u) :
    ∃ g : S → ℝ≥0∞, Measurable g ∧ u = g ∘ T := by
  classical
  have htop_m : MeasurableSet[MeasurableSpace.comap T mS] {ω : Ω | u ω = ⊤} :=
    hu (measurableSet_singleton ⊤)
  obtain ⟨B, hB_meas, hB_eq⟩ := htop_m
  have huR_meas : Measurable[MeasurableSpace.comap T mS] (fun ω ↦ (u ω).toReal) :=
    hu.ennreal_toReal
  obtain ⟨gR, hgR_meas, hgR_eq⟩ := huR_meas.exists_eq_measurable_comp
  refine ⟨fun s ↦ if s ∈ B then ⊤ else ENNReal.ofReal (gR s),
    Measurable.ite hB_meas measurable_const (ENNReal.measurable_ofReal.comp hgR_meas), ?_⟩
  ext ω
  dsimp only [Function.comp_apply]
  have hω_iff : T ω ∈ B ↔ u ω = ⊤ := by
    have := Set.ext_iff.mp hB_eq ω
    simpa [Set.mem_preimage, Set.mem_ofPred_eq] using this
  by_cases htop : u ω = ⊤
  · simp [hω_iff.mpr htop, htop]
  · have hgR_val : gR (T ω) = (u ω).toReal := (congrFun hgR_eq ω).symm
    simp [mt hω_iff.mp htop, hgR_val, ENNReal.ofReal_toReal htop]

private lemma exists_withDensity_comp_of_isCondExpSufficientStatistic_dominating
    {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω] [mS : MeasurableSpace S]
    {P : Θ → Measure Ω} [∀ θ, IsFiniteMeasure (P θ)]
    (θSeq : ℕ → Θ) (c : ℕ → ℝ≥0∞)
    [hPInf_fin : IsFiniteMeasure (Measure.sum fun n ↦ c n • P (θSeq n))]
    (hPInf_dom : ∀ θ, P θ ≪ Measure.sum fun n ↦ c n • P (θSeq n))
    {T : Ω → S} (hT : IsCondExpSufficientStatistic P T) :
    ∃ g : Θ → S → ℝ≥0∞, (∀ θ, Measurable (g θ)) ∧
      ∀ θ, P θ = (Measure.sum fun n ↦ c n • P (θSeq n)).withDensity (fun ω ↦ g θ (T ω)) := by
  let PInf : Measure Ω := Measure.sum fun n ↦ c n • P (θSeq n)
  have hm : MeasurableSpace.comap T mS ≤ m₀ := hT.measurable.comap_le
  have hq : ∀ θ : Θ, ∃ gθ : S → ℝ≥0∞, Measurable gθ ∧
      P θ = PInf.withDensity (fun ω ↦ gθ (T ω)) := by
    intro θ
    let fθ : Ω → ℝ≥0∞ := (P θ).rnDeriv PInf
    have hfθ_meas : Measurable fθ := Measure.measurable_rnDeriv (P θ) PInf
    have hPθ_eq : P θ = PInf.withDensity fθ :=
      (Measure.withDensity_rnDeriv_eq (P θ) PInf (hPInf_dom θ)).symm
    let qθ : Ω → ℝ≥0∞ := PInf⁻[fθ | MeasurableSpace.comap T mS]
    have hqθ_meas : Measurable[MeasurableSpace.comap T mS] qθ :=
      measurable_condLExp (MeasurableSpace.comap T mS) PInf fθ
    obtain ⟨gθ, hgθ_meas, hgθ_eq⟩ := exists_eq_measurable_comp_ennreal hqθ_meas
    refine ⟨gθ, hgθ_meas, ?_⟩
    have hq_fun : (fun ω ↦ gθ (T ω)) = qθ := hgθ_eq.symm
    rw [hq_fun]
    refine Measure.ext fun A hA ↦ ?_
    obtain ⟨φA, hφA_meas, hφA_ae⟩ := hT.exists_measurable_condExp_indicator hA
    let ψA : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (φA (T ω))
    have hψA_meas : Measurable[MeasurableSpace.comap T mS] ψA :=
      (ENNReal.measurable_ofReal.comp hφA_meas).comp (measurable_iff_comap_le.mpr le_rfl)
    have hψA_ae_PInf :
        ψA =ᵐ[PInf] PInf⁻[A.indicator (fun _ ↦ (1 : ℝ≥0∞)) | MeasurableSpace.comap T mS] := by
      refine ae_eq_condLExp hm PInf (A.indicator (fun _ ↦ (1 : ℝ≥0∞))) hψA_meas fun B hB ↦ ?_
      have hB_m0 : MeasurableSet B := hm B hB
      have hterm : ∀ n : ℕ,
          (c n • P (θSeq n)).restrict B = c n • ((P (θSeq n)).restrict B) := fun n ↦
        Measure.restrict_smul (c n) (P (θSeq n)) B
      have hsum_restrict :
          PInf.restrict B = Measure.sum fun n ↦ c n • ((P (θSeq n)).restrict B) := by
        simp_rw [PInf, Measure.restrict_sum _ hB_m0, hterm]
      rw [hsum_restrict, lintegral_sum_measure, lintegral_sum_measure]
      refine tsum_congr fun n ↦ ?_
      rw [lintegral_smul_measure, lintegral_smul_measure]
      congr 1
      have h_nn : 0 ≤ᵐ[P (θSeq n)] fun ω ↦ φA (T ω) := by
        have h0 : (0 : Ω → ℝ) ≤ᵐ[P (θSeq n)]
            (P (θSeq n))[A.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap T mS] :=
          condExp_nonneg (ae_of_all _ fun ω ↦
            Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
        exact h0.trans (hφA_ae (θSeq n)).le
      have h_int_φ : IntegrableOn (fun ω ↦ φA (T ω)) B (P (θSeq n)) :=
        (integrable_condExp.congr (hφA_ae (θSeq n))).integrableOn
      have h_int_ind : IntegrableOn (A.indicator (fun _ ↦ (1 : ℝ))) B (P (θSeq n)) :=
        ((integrable_const (1 : ℝ)).indicator hA).integrableOn
      have h_eq_R : ∫ ω in B, φA (T ω) ∂(P (θSeq n)) =
          ∫ ω in B, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂(P (θSeq n)) := by
        change ∫ ω in B, (φA ∘ T) ω ∂(P (θSeq n)) =
          ∫ ω in B, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂(P (θSeq n))
        rw [setIntegral_congr_ae hB_m0 ((hφA_ae (θSeq n)).symm.mono fun _ h _ ↦ h),
          setIntegral_condExp hm ((integrable_const (1 : ℝ)).indicator hA) hB]
      have h_eq_enn : ENNReal.ofReal (∫ ω in B, φA (T ω) ∂(P (θSeq n))) =
          ENNReal.ofReal (∫ ω in B, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂(P (θSeq n))) :=
        congrArg ENNReal.ofReal h_eq_R
      rw [ofReal_integral_eq_lintegral_ofReal h_int_φ (ae_restrict_of_ae h_nn),
        ofReal_integral_eq_lintegral_ofReal h_int_ind
          (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)] at h_eq_enn
      refine h_eq_enn.trans (lintegral_congr_ae (ae_of_all _ fun ω ↦ ?_))
      by_cases hω : ω ∈ A <;> simp [hω]
    have hPθ_A : P θ A = ∫⁻ ω, ψA ω ∂(P θ) := by
      have h_nn : 0 ≤ᵐ[P θ] fun ω ↦ φA (T ω) := by
        have h0 : (0 : Ω → ℝ) ≤ᵐ[P θ]
            (P θ)[A.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap T mS] :=
          condExp_nonneg (ae_of_all _ fun ω ↦
            Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
        exact h0.trans (hφA_ae θ).le
      have h_int_φ : Integrable (fun ω ↦ φA (T ω)) (P θ) :=
        integrable_condExp.congr (hφA_ae θ)
      have h_eq_R : ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂(P θ) =
          ∫ ω, φA (T ω) ∂(P θ) := by
        rw [← integral_condExp hm]
        exact integral_congr_ae (hφA_ae θ)
      have h_eq_enn := congrArg ENNReal.ofReal h_eq_R
      rw [ofReal_integral_eq_lintegral_ofReal ((integrable_const (1 : ℝ)).indicator hA)
          (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω),
        ofReal_integral_eq_lintegral_ofReal h_int_φ h_nn] at h_eq_enn
      have hPθ_ind : P θ A = ∫⁻ x, ENNReal.ofReal (A.indicator (fun _ ↦ (1 : ℝ)) x) ∂(P θ) := by
        have hind : (fun x : Ω ↦ ENNReal.ofReal (A.indicator (fun _ ↦ (1 : ℝ)) x)) =
            A.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          ext x
          by_cases hx : x ∈ A <;> simp [hx]
        rw [hind, lintegral_indicator hA, setLIntegral_const, one_mul]
      exact hPθ_ind.trans h_eq_enn
    have h_lhs : ∫⁻ ω, (fθ * ψA) ω ∂PInf = ∫⁻ ω, qθ ω * ψA ω ∂PInf :=
      (lintegral_condLExp_mul_eq hm PInf hfθ_meas hψA_meas).symm
    have h_swap1 : ∫⁻ ω, qθ ω * ψA ω ∂PInf =
        ∫⁻ ω, qθ ω * PInf⁻[A.indicator (fun _ ↦ (1 : ℝ≥0∞)) | MeasurableSpace.comap T mS] ω
          ∂PInf := by
      refine lintegral_congr_ae ?_
      filter_upwards [hψA_ae_PInf] with ω hω
      rw [hω]
    have h_swap2 :
        (fun ω ↦ qθ ω * PInf⁻[A.indicator (fun _ ↦ (1 : ℝ≥0∞)) | MeasurableSpace.comap T mS] ω) =
        fun ω ↦ PInf⁻[A.indicator (fun _ ↦ (1 : ℝ≥0∞)) | MeasurableSpace.comap T mS] ω * qθ ω := by
      ext ω; exact mul_comm _ _
    have h_swap3 : (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω * qθ ω) =
        qθ * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext ω; exact mul_comm _ _
    have hψA_m0 : Measurable ψA := hψA_meas.mono hm le_rfl
    have hInd_m0 : Measurable (A.indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
      measurable_const.indicator hA
    rw [hPθ_A, hPθ_eq, lintegral_withDensity_eq_lintegral_mul PInf hfθ_meas hψA_m0,
      h_lhs, h_swap1, h_swap2,
      lintegral_condLExp_mul_eq hm PInf hInd_m0 hqθ_meas,
      h_swap3, ← lintegral_withDensity_eq_lintegral_mul PInf (hqθ_meas.mono hm le_rfl) hInd_m0]
    change ∫⁻ ω, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂(PInf.withDensity qθ) =
      (PInf.withDensity qθ) A
    rw [lintegral_indicator hA, setLIntegral_const, one_mul]
  choose g hg_meas hg_eq using hq
  exact ⟨g, hg_meas, hg_eq⟩

/-- **Converse of the Neyman–Fisher Factorization Theorem** ($\mathbb{R}_{\ge 0}^\infty$-valued
density form): if $T : \Omega \to S$ is a sufficient statistic for a family of finite measures
$P : \Theta \to \mathrm{Measure}\,\Omega$ dominated by a $\sigma$-finite measure $\mu$, then there
exist measurable $g : \Theta \to S \to [0, \infty]$ and $h : \Omega \to [0, \infty]$ such that
$P(\theta) = \mu.\mathrm{withDensity}(\omega \mapsto g_\theta(T(\omega)) \cdot h(\omega))$ for
all $\theta \in \Theta$. -/
theorem exists_withDensity_factorization_of_isCondExpSufficientStatistic
    {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω] [mS : MeasurableSpace S]
    {P : Θ → Measure Ω} [∀ θ, IsFiniteMeasure (P θ)]
    {μ : Measure Ω} [SigmaFinite μ] (hμ : ∀ θ, P θ ≪ μ)
    {T : Ω → S} (hT : IsCondExpSufficientStatistic P T) :
    ∃ (g : Θ → S → ℝ≥0∞) (h : Ω → ℝ≥0∞),
      (∀ θ, Measurable (g θ)) ∧ Measurable h ∧
      ∀ θ, P θ = μ.withDensity (fun ω ↦ g θ (T ω) * h ω) := by
  rcases isEmpty_or_nonempty Θ with hΘ | hΘ
  · exact ⟨fun _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ measurable_const, measurable_const,
      fun θ ↦ IsEmpty.elim hΘ θ⟩
  obtain ⟨θSeq, c, _, hPInf_fin, hPInf_dom⟩ := exists_seq_dominating_family P hμ
  let PInf : Measure Ω := Measure.sum fun n ↦ c n • P (θSeq n)
  have hPInf_ac : PInf ≪ μ :=
    Measure.absolutelyContinuous_sum_left fun n ↦ (hμ (θSeq n)).smul_left (c n)
  let h : Ω → ℝ≥0∞ := PInf.rnDeriv μ
  have hh_meas : Measurable h := Measure.measurable_rnDeriv PInf μ
  have hPInf_eq : PInf = μ.withDensity h := (Measure.withDensity_rnDeriv_eq PInf μ hPInf_ac).symm
  obtain ⟨g, hg_meas, hg_eq⟩ :=
    exists_withDensity_comp_of_isCondExpSufficientStatistic_dominating θSeq c hPInf_dom hT
  refine ⟨g, h, hg_meas, hh_meas, fun θ ↦ ?_⟩
  have hwd : (μ.withDensity h).withDensity (g θ ∘ T) = μ.withDensity (h * (g θ ∘ T)) :=
    (withDensity_mul μ hh_meas ((hg_meas θ).comp hT.measurable)).symm
  change P θ = μ.withDensity (fun ω ↦ g θ (T ω) * h ω)
  have hPθ' : P θ = (μ.withDensity h).withDensity (g θ ∘ T) := by
    rw [← hPInf_eq]
    exact hg_eq θ
  rw [hPθ', hwd]
  refine withDensity_congr_ae (ae_of_all _ fun ω ↦ ?_)
  exact mul_comm _ _

/-- Full **Neyman–Fisher Factorization Equivalence** (real-valued density form) for any family of
probability measures dominated by a $\sigma$-finite measure $\mu$. -/
theorem neyman_fisher_factorization_iff
    {Θ Ω S : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S]
    {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {μ : Measure Ω} [SigmaFinite μ] (hμ : ∀ θ, P θ ≪ μ)
    {T : Ω → S} (hT : Measurable T) :
    IsCondExpSufficientStatistic P T ↔
      ∃ (g : Θ → S → ℝ) (h : Ω → ℝ),
        (∀ θ, Measurable (g θ)) ∧ (∀ θ s, 0 ≤ g θ s) ∧
        Measurable h ∧ (∀ ω, 0 ≤ h ω) ∧
        ∀ θ, P θ = μ.withDensity (fun ω ↦ ENNReal.ofReal (g θ (T ω) * h ω)) := by
  let _ : ∀ θ, IsFiniteMeasure (P θ) := fun θ ↦ inferInstance
  refine ⟨fun hSuff ↦ ?_, fun ⟨g, h, hg, hg_nn, hh, _, hP⟩ ↦
    neyman_fisher_factorization hT hg hg_nn hh hP⟩
  rcases isEmpty_or_nonempty Θ with hΘ | hΘ
  · exact ⟨fun _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ measurable_const, fun _ _ ↦ zero_le_one,
      measurable_const, fun _ ↦ zero_le_one, fun θ ↦ IsEmpty.elim hΘ θ⟩
  obtain ⟨θSeq, c, _, hPInf_fin, hPInf_dom⟩ := exists_seq_dominating_family P hμ
  let PInf : Measure Ω := Measure.sum fun n ↦ c n • P (θSeq n)
  have hPInf_ac : PInf ≪ μ :=
    Measure.absolutelyContinuous_sum_left fun n ↦ (hμ (θSeq n)).smul_left (c n)
  let h_raw : Ω → ℝ≥0∞ := PInf.rnDeriv μ
  have hh_raw_meas : Measurable h_raw := Measure.measurable_rnDeriv PInf μ
  have hPInf_raw : PInf = μ.withDensity h_raw :=
    (Measure.withDensity_rnDeriv_eq PInf μ hPInf_ac).symm
  have hh_lt_top : ∀ᵐ ω ∂μ, h_raw ω < ∞ := by
    have huniv : ∫⁻ ω, h_raw ω ∂μ ≠ ∞ := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hPInf_raw]
      exact measure_ne_top PInf Set.univ
    exact ae_lt_top hh_raw_meas huniv
  let h : Ω → ℝ := fun ω ↦ (h_raw ω).toReal
  have hh_meas : Measurable h := hh_raw_meas.ennreal_toReal
  have hh_nn : ∀ ω, 0 ≤ h ω := fun _ ↦ ENNReal.toReal_nonneg
  have hPInf_real : PInf = μ.withDensity (fun ω ↦ ENNReal.ofReal (h ω)) := by
    rw [hPInf_raw]
    refine withDensity_congr_ae ?_
    filter_upwards [hh_lt_top] with ω hω
    exact (ENNReal.ofReal_toReal hω.ne).symm
  obtain ⟨g_raw, hg_raw_meas, hP_raw⟩ :=
    exists_withDensity_comp_of_isCondExpSufficientStatistic_dominating θSeq c hPInf_dom hSuff
  have hq_real : ∀ θ : Θ, ∃ gθ : S → ℝ, Measurable gθ ∧ (∀ s, 0 ≤ gθ s) ∧
      P θ = PInf.withDensity (fun ω ↦ ENNReal.ofReal (gθ (T ω))) := by
    intro θ
    have hPθ_eq : P θ = PInf.withDensity (fun ω ↦ g_raw θ (T ω)) := hP_raw θ
    have hlt_top : ∀ᵐ ω ∂PInf, g_raw θ (T ω) < ∞ := by
      have huniv : ∫⁻ ω, g_raw θ (T ω) ∂PInf ≠ ∞ := by
        rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hPθ_eq]
        exact measure_ne_top (P θ) Set.univ
      exact ae_lt_top ((hg_raw_meas θ).comp hT) huniv
    refine ⟨fun s ↦ (g_raw θ s).toReal, (hg_raw_meas θ).ennreal_toReal,
      fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
    rw [hPθ_eq]
    refine withDensity_congr_ae ?_
    filter_upwards [hlt_top] with ω hω
    exact (ENNReal.ofReal_toReal hω.ne).symm
  choose g hg_meas hg_nn hP_g using hq_real
  refine ⟨g, h, hg_meas, hg_nn, hh_meas, hh_nn, fun θ ↦ ?_⟩
  have hwd : (μ.withDensity (fun ω ↦ ENNReal.ofReal (h ω))).withDensity
      (fun ω ↦ ENNReal.ofReal (g θ (T ω))) =
      μ.withDensity ((fun ω ↦ ENNReal.ofReal (h ω)) * fun ω ↦ ENNReal.ofReal (g θ (T ω))) :=
    (withDensity_mul μ (ENNReal.measurable_ofReal.comp hh_meas)
      (ENNReal.measurable_ofReal.comp ((hg_meas θ).comp hT))).symm
  rw [hP_g θ, hPInf_real, hwd]
  refine withDensity_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.mul_apply]
  rw [mul_comm, ← ENNReal.ofReal_mul (hg_nn θ (T ω))]

end NeymanFisher

/-! ### Maximum-Likelihood Factorization Invariance -/

section MLEInvariance

/-- **Maximum-Likelihood Factorization Invariance**: if a likelihood or density family factors as
$p_\theta(\omega) = g_\theta(T(\omega))\,h(\omega)$ with $h(\omega) > 0$, then a parameter
$\theta_0$ maximizes $\theta \mapsto p_\theta(\omega)$ at $\omega$ if and only if it maximizes
$\theta \mapsto g_\theta(T(\omega))$. -/
theorem mle_factorization_invariance
    {Θ Ω S : Type*} {p : Θ → Ω → ℝ} {g : Θ → S → ℝ} {h : Ω → ℝ} {T : Ω → S}
    {ω : Ω} {θ₀ : Θ}
    (hp : ∀ θ, p θ ω = g θ (T ω) * h ω) (hh : 0 < h ω) :
    (∀ θ, p θ ω ≤ p θ₀ ω) ↔ (∀ θ, g θ (T ω) ≤ g θ₀ (T ω)) := by
  simp_rw [hp, mul_le_mul_iff_left₀ hh]

/-- Extended nonnegative real version of `ProbabilityTheory.mle_factorization_invariance` under
$0 < h(\omega) < \infty$. -/
theorem mle_factorization_invariance_ennreal
    {Θ Ω S : Type*} {p : Θ → Ω → ℝ≥0∞} {g : Θ → S → ℝ≥0∞} {h : Ω → ℝ≥0∞} {T : Ω → S}
    {ω : Ω} {θ₀ : Θ}
    (hp : ∀ θ, p θ ω = g θ (T ω) * h ω) (hh₀ : 0 < h ω) (hh_top : h ω ≠ ⊤) :
    (∀ θ, p θ ω ≤ p θ₀ ω) ↔ (∀ θ, g θ (T ω) ≤ g θ₀ (T ω)) := by
  simp_rw [hp]
  constructor
  · intro hmax θ
    have hle : g θ (T ω) * h ω * (h ω)⁻¹ ≤ g θ₀ (T ω) * h ω * (h ω)⁻¹ :=
      mul_le_mul_of_nonneg_right (hmax θ) bot_le
    rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hh₀.ne' hh_top, mul_one, mul_one] at hle
  · intro hmax θ
    exact mul_le_mul_of_nonneg_right (hmax θ) bot_le

end MLEInvariance

/-! ### Positive and negative witnesses on canonical families -/

section Witnesses

private lemma pi_withDensity_fin {n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Fin n → Measure α) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i ↦ (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity (fun x ↦ ∏ i, f i (x i)) := by
  induction n with
  | zero =>
    refine Measure.pi_eq fun s _ ↦ ?_
    simp
  | succ n ih =>
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
    have hmp : MeasurePreserving e.symm
        ((μ 0).prod (Measure.pi fun j : Fin n ↦ μ j.succ)) (Measure.pi μ) :=
      (measurePreserving_piFinSuccAbove μ 0).symm
    have h_ind : (Set.univ.pi s).indicator (fun x ↦ ∏ i, f i (x i)) ∘ e.symm =
        fun p : α × (Fin n → α) ↦
          (s 0).indicator (f 0) p.1 *
            (Set.univ.pi (fun j : Fin n ↦ s j.succ)).indicator
              (fun y ↦ ∏ j, f j.succ (y j)) p.2 := by
      ext ⟨x₀, y⟩
      have h0 : e.symm (x₀, y) 0 = x₀ := rfl
      have hsuc : ∀ j : Fin n, e.symm (x₀, y) j.succ = y j := fun _ ↦ rfl
      by_cases hx₀ : x₀ ∈ s 0 <;> by_cases hy : ∀ j : Fin n, y j ∈ s j.succ
      · have hall : e.symm (x₀, y) ∈ Set.univ.pi s := by
          rw [Set.mem_univ_pi]
          exact Fin.cases hx₀ hy
        simp [hall, hx₀, hy, Fin.prod_univ_succ, h0, hsuc]
      · obtain ⟨j, hj⟩ := not_forall.mp hy
        have hnmem : e.symm (x₀, y) ∉ Set.univ.pi s := fun hmem ↦
          hj (by simpa [hsuc] using hmem j.succ)
        simp [hnmem, hx₀, hy]
      · have hnmem : e.symm (x₀, y) ∉ Set.univ.pi s := fun hmem ↦
          hx₀ (by simpa [h0] using hmem 0)
        simp [hnmem, hx₀]
      · have hnmem : e.symm (x₀, y) ∉ Set.univ.pi s := fun hmem ↦
          hx₀ (by simpa [h0] using hmem 0)
        simp [hnmem, hx₀]
    have hm0 : AEMeasurable ((s 0).indicator (f 0)) (μ 0) :=
      ((hf 0).indicator (hs 0)).aemeasurable
    have hm1 : AEMeasurable
        ((Set.univ.pi fun j : Fin n ↦ s j.succ).indicator fun y ↦ ∏ j : Fin n, f j.succ (y j))
        (Measure.pi fun j : Fin n ↦ μ j.succ) :=
      ((Finset.univ.measurable_prod fun (j : Fin n) _ ↦
        (hf j.succ).comp (measurable_pi_apply j)).indicator
        (MeasurableSet.univ_pi fun j : Fin n ↦ hs j.succ)).aemeasurable
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs),
      ← hmp.lintegral_comp_emb e.symm.measurableEmbedding]
    simp_rw [← Function.comp_apply (f := (Set.univ.pi s).indicator _), h_ind]
    rw [lintegral_prod_mul hm0 hm1,
      lintegral_indicator (hs 0), ← withDensity_apply _ (hs 0),
      lintegral_indicator (MeasurableSet.univ_pi fun j : Fin n ↦ hs j.succ),
      ← withDensity_apply _ (MeasurableSet.univ_pi fun j : Fin n ↦ hs j.succ),
      ← ih (fun j ↦ μ j.succ) (fun j ↦ f j.succ) (fun j ↦ hf j.succ),
      Measure.pi_pi, Fin.prod_univ_succ]

private lemma prod_gaussianPDFReal_eq {n : ℕ} {σ : ℝ} (θ : ℝ) (x : Fin n → ℝ) :
    (∏ i : Fin n, gaussianPDFReal θ ⟨σ ^ 2, sq_nonneg σ⟩ (x i)) =
      ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ ^ n *
        Real.exp (-((n : ℝ) * (sampleMean x - θ) ^ 2 / (2 * σ ^ 2)))) *
        Real.exp (-(sampleSumSqDev x / (2 * σ ^ 2))) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  change (∏ i : Fin n, gaussianPDFReal θ v (x i)) = _
  simp_rw [gaussianPDFReal_def, hv_coe]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum]
  have hsum_div : ∑ i : Fin n, -(x i - θ) ^ 2 / (2 * σ ^ 2) =
      -(∑ i : Fin n, (x i - θ) ^ 2) / (2 * σ ^ 2) := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [hsum_div, sum_sq_sub_const_eq_sampleSumSqDev_add x θ, Fintype.card_fin]
  have hexp_eq : Real.exp (-(sampleSumSqDev x + (n : ℝ) * (sampleMean x - θ) ^ 2) /
      (2 * σ ^ 2)) =
      Real.exp (-((n : ℝ) * (sampleMean x - θ) ^ 2 / (2 * σ ^ 2))) *
        Real.exp (-(sampleSumSqDev x / (2 * σ ^ 2))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp_eq]
  ring

/-- Positive witness: the identity statistic `id : ℝ → ℝ` is sufficient for the univariate
Gaussian location family `{N(θ, 1) : θ ∈ ℝ}`. -/
theorem isCondExpSufficientStatistic_gaussianReal_id :
    IsCondExpSufficientStatistic (fun θ : ℝ ↦ gaussianReal θ (1 : ℝ≥0)) id :=
  isCondExpSufficientStatistic_id (fun θ : ℝ ↦ gaussianReal θ (1 : ℝ≥0))

/-- Positive witness via Neyman–Fisher factorization: for any sample size $n \in \mathbb{N}$ and
scale $\sigma > 0$, the sample mean `sampleMean : (Fin n → ℝ) → ℝ` is a sufficient statistic for
the i.i.d. Gaussian location family $\theta \mapsto \mathcal{N}(\theta, \sigma^2)^{\otimes n}$. -/
theorem isCondExpSufficientStatistic_sampleMean_pi_gaussianReal
    (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    IsCondExpSufficientStatistic
      (fun θ : ℝ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal θ ⟨σ ^ 2, sq_nonneg σ⟩)
      (sampleMean : (Fin n → ℝ) → ℝ) := by
  have hmeas_mean : Measurable (sampleMean : (Fin n → ℝ) → ℝ) := by
    rw [sampleMean_def]
    fun_prop
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let _ : ∀ θ : ℝ, IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ gaussianReal θ v) :=
    fun _ ↦ inferInstance
  have hv : v ≠ 0 := by
    intro h0
    have hsq : σ ^ 2 = 0 := congrArg NNReal.toReal h0
    exact hσ.ne' (sq_eq_zero_iff.mp hsq)
  let c₀ : ℝ := (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹
  let g : ℝ → ℝ → ℝ := fun θ s ↦
    c₀ ^ n * Real.exp (-((n : ℝ) * (s - θ) ^ 2 / (2 * σ ^ 2)))
  let h : (Fin n → ℝ) → ℝ := fun x ↦
    Real.exp (-(sampleSumSqDev x / (2 * σ ^ 2)))
  have hg_meas : ∀ θ : ℝ, Measurable (g θ) := fun θ ↦ by
    dsimp only [g]
    fun_prop
  have hg_nn : ∀ θ s : ℝ, 0 ≤ g θ s := fun θ s ↦ by
    dsimp only [g, c₀]
    positivity
  have hh_meas : Measurable h := by
    dsimp only [h]
    fun_prop
  refine neyman_fisher_factorization (μ := (volume : Measure (Fin n → ℝ)))
    hmeas_mean hg_meas hg_nn hh_meas fun θ ↦ ?_
  have hpi_eq :
      (Measure.pi fun _ : Fin n ↦ gaussianReal θ v) =
        (volume : Measure (Fin n → ℝ)).withDensity
          (fun x ↦ ∏ i : Fin n, gaussianPDF θ v (x i)) := by
    have hpi_fun : (fun _ : Fin n ↦ gaussianReal θ v) =
        fun _ : Fin n ↦ volume.withDensity (gaussianPDF θ v) :=
      funext fun _ ↦ gaussianReal_of_var_ne_zero θ hv
    have hsf : ∀ i : Fin n, SigmaFinite (volume.withDensity (gaussianPDF θ v)) := by
      intro i
      rw [← gaussianReal_of_var_ne_zero θ hv]
      infer_instance
    rw [hpi_fun, volume_pi]
    exact @pi_withDensity_fin n ℝ _ (fun _ ↦ volume) inferInstance
      (fun _ ↦ gaussianPDF θ v) (fun _ ↦ measurable_gaussianPDF θ v) hsf
  rw [hpi_eq]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  have henn_prod : (∏ i : Fin n, gaussianPDF θ v (x i)) =
      ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal θ v (x i)) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ gaussianPDFReal_nonneg θ v (x i)]
    rfl
  dsimp only
  rw [henn_prod]
  congr 1
  dsimp only [v]
  exact prod_gaussianPDFReal_eq θ x

/-- Negative witness: the trivial constant statistic `fun _ : ℝ ↦ ()` is not sufficient for the
univariate Gaussian location family `{N(θ, 1) : θ ∈ ℝ}`. -/
theorem not_isCondExpSufficientStatistic_const_gaussianReal :
    ¬ IsCondExpSufficientStatistic (fun θ : ℝ ↦ gaussianReal θ (1 : ℝ≥0)) (fun _ : ℝ ↦ ()) := by
  intro hSuff
  obtain ⟨g, _, hg_ae⟩ := hSuff.exists_measurable_condExp_indicator measurableSet_Iic
  have hprob : ∀ θ : ℝ,
      (gaussianReal θ (1 : ℝ≥0)).real (Set.Iic 0) = g () := by
    intro θ
    have hcomap : MeasurableSpace.comap (fun _ : ℝ ↦ ()) (inferInstance : MeasurableSpace Unit) =
        ⊥ := MeasurableSpace.comap_const ()
    have hbot : (gaussianReal θ (1 : ℝ≥0))[(Set.Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap (fun _ : ℝ ↦ ()) (inferInstance : MeasurableSpace Unit)] =
        fun _ ↦ ∫ x, (Set.Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x ∂(gaussianReal θ 1) := by
      rw [hcomap, condExp_bot]
    have hae := hg_ae θ
    rw [hbot] at hae
    change (fun _ : ℝ ↦
        ∫ x, (Set.Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x ∂(gaussianReal θ 1)) =ᵐ[
        gaussianReal θ 1] (fun _ : ℝ ↦ g ()) at hae
    have hint_eq := integral_congr_ae hae
    rw [integral_const, probReal_univ, one_smul, integral_indicator measurableSet_Iic,
      setIntegral_const, smul_eq_mul, mul_one, integral_const, probReal_univ, one_smul] at hint_eq
    exact hint_eq
  have h01 : (gaussianReal 1 (1 : ℝ≥0)) (Set.Iic 0) = (gaussianReal 0 (1 : ℝ≥0)) (Set.Iic 0) := by
    have hreal : (gaussianReal 1 (1 : ℝ≥0)).real (Set.Iic 0) =
        (gaussianReal 0 (1 : ℝ≥0)).real (Set.Iic 0) :=
      (hprob 1).trans (hprob 0).symm
    rwa [Measure.real, Measure.real,
      ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
  have hmap1 : (gaussianReal 1 (1 : ℝ≥0)) (Set.Iic 0) =
      (gaussianReal 0 (1 : ℝ≥0)) (Set.Iic (-1)) := by
    have hmap := gaussianReal_map_add_const (μ := 0) (v := (1 : ℝ≥0)) 1
    rw [zero_add] at hmap
    rw [← hmap]
    change (Measure.map (fun x : ℝ ↦ x + 1) (gaussianReal 0 (1 : ℝ≥0))) (Set.Iic 0) =
      (gaussianReal 0 (1 : ℝ≥0)) (Set.Iic (-1))
    rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic]
    constructor <;> intro hx <;> linarith
  have hsplit : (gaussianReal 0 (1 : ℝ≥0)) (Set.Iic 0) =
      (gaussianReal 0 (1 : ℝ≥0)) (Set.Iic (-1)) +
        (gaussianReal 0 (1 : ℝ≥0)) (Set.Ioc (-1) 0) := by
    have hunion : Set.Iic (0 : ℝ) = Set.Iic (-1) ∪ Set.Ioc (-1) 0 := by
      ext x
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hx
        rcases le_or_gt x (-1) with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ⟨h1, hx⟩
      · rintro (hx | ⟨_, hx⟩) <;> linarith
    rw [hunion, measure_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
  have hpos : 0 < (gaussianReal 0 (1 : ℝ≥0)) (Set.Ioc (-1) 0) := by
    refine (gaussianReal_absolutelyContinuous' 0 one_ne_zero).pos_mono ?_
    rw [Real.volume_Ioc]
    norm_num
  have hlt : (gaussianReal 0 (1 : ℝ≥0)) (Set.Iic (-1)) <
      (gaussianReal 0 (1 : ℝ≥0)) (Set.Iic 0) := by
    rw [hsplit]
    exact ENNReal.lt_add_right (measure_ne_top _ _) hpos.ne'
  rw [← hmap1, h01] at hlt
  exact lt_irrefl _ hlt

/-- Maximum-likelihood witness: for an i.i.d. Gaussian sample $x \in \mathbb{R}^n$ ($n \ge 1$) with
known variance $\sigma^2 > 0$, a parameter $\theta_0 \in \mathbb{R}$ maximizes the joint Gaussian
density $\theta \mapsto \prod_{i=1}^n \varphi_{\theta, \sigma^2}(x_i)$ if and only if
$\theta_0 = \bar{x}$. -/
theorem gaussianReal_pi_mle_iff_eq_sampleMean
    {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) (x : Fin n → ℝ) (θ₀ : ℝ) :
    (∀ θ : ℝ,
      (∏ i : Fin n, gaussianPDFReal θ ⟨σ ^ 2, sq_nonneg σ⟩ (x i)) ≤
        (∏ i : Fin n, gaussianPDFReal θ₀ ⟨σ ^ 2, sq_nonneg σ⟩ (x i))) ↔
      θ₀ = sampleMean x := by
  let c₀ : ℝ := (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹
  let p : ℝ → (Fin n → ℝ) → ℝ := fun θ y ↦
    ∏ i : Fin n, gaussianPDFReal θ ⟨σ ^ 2, sq_nonneg σ⟩ (y i)
  let g : ℝ → ℝ → ℝ := fun θ s ↦
    c₀ ^ n * Real.exp (-((n : ℝ) * (s - θ) ^ 2 / (2 * σ ^ 2)))
  let h : (Fin n → ℝ) → ℝ := fun y ↦ Real.exp (-(sampleSumSqDev y / (2 * σ ^ 2)))
  have hp : ∀ θ : ℝ, p θ x = g θ (sampleMean x) * h x := fun θ ↦
    prod_gaussianPDFReal_eq θ x
  have hh_pos : 0 < h x := Real.exp_pos _
  change (∀ θ : ℝ, p θ x ≤ p θ₀ x) ↔ θ₀ = sampleMean x
  rw [mle_factorization_invariance hp hh_pos]
  have hc₀_pos : 0 < c₀ ^ n := by dsimp only [c₀]; positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2σ_pos : 0 < 2 * σ ^ 2 := by positivity
  constructor
  · intro hmax
    have hle := hmax (sampleMean x)
    dsimp only [g] at hle
    rw [mul_le_mul_iff_right₀ hc₀_pos, Real.exp_le_exp] at hle
    have h0 : -((n : ℝ) * (sampleMean x - sampleMean x) ^ 2 / (2 * σ ^ 2)) = 0 := by ring
    rw [h0, neg_nonneg, div_nonpos_iff] at hle
    have hsq_nonpos : (n : ℝ) * (sampleMean x - θ₀) ^ 2 ≤ 0 := by
      rcases hle with ⟨_, hden⟩ | ⟨hnum, _⟩
      · exfalso; linarith
      · exact hnum
    have hsq0 : (sampleMean x - θ₀) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hsq_nonpos hn_pos) (sq_nonneg _)
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)).symm
  · rintro rfl θ
    dsimp only [g]
    rw [mul_le_mul_iff_right₀ hc₀_pos, Real.exp_le_exp]
    have h0 : -((n : ℝ) * (sampleMean x - sampleMean x) ^ 2 / (2 * σ ^ 2)) = 0 := by ring
    rw [h0, neg_nonpos]
    positivity

end Witnesses

end ProbabilityTheory
