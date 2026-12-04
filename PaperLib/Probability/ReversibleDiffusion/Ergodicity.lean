module

public import PaperLib.MeasureTheory.OptimalTransport.WeightedVariation
public import PaperLib.Probability.MarkovChain.HarrisErgodic
public import PaperLib.Probability.ReversibleDiffusion.Basic

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Reversible Divergence-Form Diffusions: Ergodicity, Mixing Rates, and Sharpness

Standard Lean axioms ergodic theory, convergence rates, polynomial lower bounds, and
hypothesis-sharpness
counterexamples for reversible symmetric divergence-form diffusions on
`EuclideanSpace ℝ (Fin d)`:

1. **Weighted $f$-variation and `weightedTVDist` bridge**: finiteness of
   `MeasureTheory.efVariationDist` and exact equality
   `MeasureTheory.fVariationDist W μ ν = ProbabilityTheory.weightedTVDist W μ ν` for nonnegative
   measurable weights integrable against finite measures `μ` and `ν`.
2. **Reversible stationary measure, skeleton Harris recurrence, total-variation ergodicity, and
   continuous-time non-confinement**: invariance of `lebesgueDensityMeasure π`, Lebesgue and
   stationary irreducibility of positive-step skeletons, compact-set Doeblin smallness and Dirac
   petite minorization (`IsPetiteSet`), global Harris recurrence, uniqueness of invariant
   probability measures, continuous-time total-variation and transition-density set-integral
   convergence, and almost-sure radial non-confinement when `0 < d`.
3. **Exponential and uniform exponential ergodicity, and polynomial $f$-variation lower bounds**:
   weighted exponential ergodicity from semigroup Lyapunov drift with compact sublevels, uniform
   total-variation exponential ergodicity from uniform ball-entry probabilities, and algebraic
   lower bounds on weighted variation distances from moment upper bounds and heavy-tail lower
   bounds.
4. **Sharpness counterexamples (under standard Lean axioms)**: non-existence of pre-explosion
   transition densities at
   zero diffusivity (`P x = Measure.dirac x`, `X t ω = e^{-t} • ω`), non-integrability of flat unit
   density on `EuclideanSpace ℝ (Fin 1)`, and non-existence of invariant probability measures under
   the 1D heat kernel.

## Main declarations

* `ProbabilityTheory.efVariationDist_lt_top_of_integrable`,
  `ProbabilityTheory.fVariationDist_eq_weightedTVDist`.
* `ProbabilityTheory.IsPetiteSet`, `ProbabilityTheory.IsSmallSetDoeblinMinorized.isPetiteSet_dirac`,
  `ProbabilityTheory.HasReversibleTransitionDensity.invariant_lebesgueDensityMeasure`,
  `ProbabilityTheory.HasReversibleTransitionDensity.isIrreducible_skeleton_volume`,
  `ProbabilityTheory.HasReversibleTransitionDensity.isIrreducible_skeleton`,
  `ProbabilityTheory.HasReversibleTransitionDensity.compact_isSmallSet`,
  `ProbabilityTheory.HasReversibleTransitionDensity.isHarrisRecurrent_skeleton`,
  `ProbabilityTheory.HasReversibleTransitionDensity.unique_invariant_probability`,
  `ProbabilityTheory.HasReversibleTransitionDensity.tendsto_tvDist_lebesgueDensityMeasure`,
  `ProbabilityTheory.HasReversibleTransitionDensity.tendsto_setIntegral_tdens`,
  `ProbabilityTheory.HasReversibleTransitionDensity.ae_limsup_norm_eq_top`.
* `HasReversibleTransitionDensity.exists_exponential_fVariation_of_semigroup_drift`,
  `HasReversibleTransitionDensity.exists_exponential_fVariationDist_of_semigroup_drift`,
  `HasReversibleTransitionDensity.exists_uniform_exponential_tvDist_of_entry_prob`,
  `ProbabilityTheory.efVariationDist_ge_of_moment_and_tail`,
  `ProbabilityTheory.weightedTVDist_ge_of_moment_and_tail`,
  `ProbabilityTheory.fVariationDist_ge_of_moment_and_tail`.
* `ProbabilityTheory.no_preExplosionTransitionDensity_of_zero_diffusivity`,
  `ProbabilityTheory.heatKernel1D`,
  `ProbabilityTheory.not_integrable_const_one_fin1`,
  `ProbabilityTheory.no_invariant_probability_of_heatKernel_flat_density`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Bridge between `MeasureTheory.fVariationDist` and `ProbabilityTheory.weightedTVDist` -/

section WeightedVariationBridge

variable {E : Type*} [MeasurableSpace E]

/-- If a nonnegative measurable weight `W : E → ℝ` is integrable against finite measures `μ` and
`ν`, then the extended weighted $f$-variation distance `MeasureTheory.efVariationDist W μ ν` is
finite. -/
theorem efVariationDist_lt_top_of_integrable {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {W : E → ℝ}
    (hW_meas : Measurable W) (hW_nn : ∀ x, 0 ≤ W x)
    (hμ : Integrable W μ) (hν : Integrable W ν) :
    MeasureTheory.efVariationDist W μ ν < ∞ := by
  rw [MeasureTheory.efVariationDist_eq_ofReal_integral hW_meas hW_nn
    (MeasureTheory.integrable_totalVariation_toSignedMeasure_sub_of_integrable hμ hν)]
  exact ENNReal.ofReal_lt_top

/-- **Bridge identity** between signed-measure Hahn–Jordan weighted $f$-variation distance
`MeasureTheory.fVariationDist` and dual observable supremum `ProbabilityTheory.weightedTVDist`
for nonnegative measurable weights integrable against finite measures `μ` and `ν`. -/
theorem fVariationDist_eq_weightedTVDist {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {W : E → ℝ}
    (hW_meas : Measurable W) (hW_nn : ∀ x, 0 ≤ W x)
    (hμ : Integrable W μ) (hν : Integrable W ν) :
    MeasureTheory.fVariationDist W μ ν = weightedTVDist W μ ν := by
  have hint := MeasureTheory.integrable_totalVariation_toSignedMeasure_sub_of_integrable hμ hν
  have ⟨hpos, hneg⟩ := integrable_add_measure.mp hint
  rw [MeasureTheory.fVariationDist_eq_integral hW_meas hW_nn hint,
    SignedMeasure.totalVariation, integral_add_measure hpos hneg,
    ← sub_inf_eq_toJordanDecomposition_posPart,
    ← sub_inf_left_eq_toJordanDecomposition_negPart,
    weightedTVDist_eq_integral_sub_inf hW_meas hW_nn hμ hν]

end WeightedVariationBridge

/-! ### 2. Reversible Stationary Measure, Skeleton Harris Recurrence, Ergodicity & Non-Confinement
-/

section PetiteAndHarrisHelpers

private lemma preimage_shift_frequently_coord {S : Type*} (A : Set S) :
    TauCeti.Probability.shift S ⁻¹' {ω : ℕ → S | ∃ᶠ n in atTop, ω n ∈ A} =
      {ω : ℕ → S | ∃ᶠ n in atTop, ω n ∈ A} := by
  ext ω
  simp only [mem_preimage, mem_ofPred_eq, Filter.frequently_atTop,
    TauCeti.Probability.shift_apply]
  exact ⟨fun h m ↦ let ⟨n, _hn, hm⟩ := h m; ⟨n + 1, by omega, hm⟩,
    fun h m ↦ let ⟨n, _hn, hm⟩ := h (m + 1)
      ⟨n - 1, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩⟩

variable {S : Type*} [MeasurableSpace S]

/-- **Continuous-time petite set** (Meyn–Tweedie 1993): a set `C : Set S` is `(q, δ, ν)`-petite for
a continuous-time transition family `κ : ℝ → Kernel S S` with sampling probability measure
`q : Measure ℝ` if `0 < δ`, `ν` is a probability measure on `S`, and the sampled kernel bounds
`ENNReal.ofReal δ * ν B ≤ ∫⁻ t, κ t x B ∂q` for every `x ∈ C` and measurable `B : Set S`. -/
def IsPetiteSet (κ : ℝ → Kernel S S) (q : Measure ℝ) (C : Set S) (δ : ℝ) (ν : Measure S) : Prop :=
  0 < δ ∧ IsProbabilityMeasure q ∧ IsProbabilityMeasure ν ∧
    ∀ x ∈ C, ∀ ⦃B : Set S⦄, MeasurableSet B →
      ENNReal.ofReal δ * ν B ≤ ∫⁻ t, κ t x B ∂q

/-- Definitional unfolding of `ProbabilityTheory.IsPetiteSet`. -/
theorem isPetiteSet_def (κ : ℝ → Kernel S S) (q : Measure ℝ) (C : Set S) (δ : ℝ) (ν : Measure S) :
    IsPetiteSet κ q C δ ν =
      (0 < δ ∧ IsProbabilityMeasure q ∧ IsProbabilityMeasure ν ∧
        ∀ x ∈ C, ∀ ⦃B : Set S⦄, MeasurableSet B →
          ENNReal.ofReal δ * ν B ≤ ∫⁻ t, κ t x B ∂q) := rfl

/-- Characterization of `ProbabilityTheory.IsPetiteSet`. -/
@[simp, grind =]
theorem isPetiteSet_iff {κ : ℝ → Kernel S S} {q : Measure ℝ} {C : Set S} {δ : ℝ} {ν : Measure S} :
    IsPetiteSet κ q C δ ν ↔
      0 < δ ∧ IsProbabilityMeasure q ∧ IsProbabilityMeasure ν ∧
        ∀ x ∈ C, ∀ ⦃B : Set S⦄, MeasurableSet B →
          ENNReal.ofReal δ * ν B ≤ ∫⁻ t, κ t x B ∂q := Iff.rfl

/-- Small-set Doeblin minorization of a skeleton `κ Δ` with `0 < δ` immediately yields petiteness
with respect to the Dirac sampling measure `Measure.dirac Δ`. -/
theorem IsSmallSetDoeblinMinorized.isPetiteSet_dirac {κ : ℝ → Kernel S S} {C : Set S}
    {δ : ℝ} {ν : Measure S} {Δ : ℝ} (hδ : 0 < δ)
    (hmin : IsSmallSetDoeblinMinorized (κ Δ) C δ ν) :
    IsPetiteSet κ (Measure.dirac Δ) C δ ν := by
  refine ⟨hδ, inferInstance, hmin.isProbabilityMeasure, fun x hx B hB ↦ ?_⟩
  rw [lintegral_dirac]
  exact hmin.le_apply hx hB

private lemma measurableSet_frequently_coord {A : Set S} (hA : MeasurableSet A) :
    MeasurableSet {ω : ℕ → S | ∃ᶠ n in atTop, ω n ∈ A} := by
  rw [show {ω : ℕ → S | ∃ᶠ n in atTop, ω n ∈ A} = ⋂ m, ⋃ n ≥ m, (fun ω : ℕ → S ↦ ω n) ⁻¹' A by
    ext ω; simp [Filter.frequently_atTop]]
  exact MeasurableSet.iInter fun _m ↦ MeasurableSet.iUnion fun n ↦
    MeasurableSet.iUnion fun _hn ↦ hA.preimage (measurable_pi_apply n)

/-- **Global Harris recurrence from stationary irreducibility and 1-step absolute continuity**: if
a Markov kernel `κ` is invariant and irreducible with respect to a probability measure `π`, and
every 1-step transition `κ x` is absolutely continuous with respect to `π`, then `κ` is globally
`π`-Harris recurrent. -/
theorem Kernel.isHarrisRecurrent_of_invariant_absolutelyContinuous {κ : Kernel S S}
    [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hinv : κ.Invariant π) [Kernel.IsIrreducible π κ] (hac : ∀ x : S, κ x ≪ π) :
    κ.IsHarrisRecurrent π := by
  rw [Kernel.isHarrisRecurrent_iff]
  intro x A hA hπA
  let E_io : Set (ℕ → S) := {ω : ℕ → S | ∃ᶠ n in atTop, ω n ∈ A}
  have hE_meas : MeasurableSet E_io := measurableSet_frequently_coord hA
  have hπ_one : TauCeti.Probability.markovChainLaw π κ E_io = 1 :=
    hinv.markovChainLaw_frequently_eq_one_of_isIrreducible hA hπA
  have hπ_compl : TauCeti.Probability.markovChainLaw π κ E_ioᶜ = 0 :=
    (prob_compl_eq_zero_iff hE_meas).mpr hπ_one
  have hae_π : ∀ᵐ y ∂π, κ.markovChainKernel y E_ioᶜ = 0 := by
    rw [Measure.markovChainLaw_eq_comp,
      Measure.bind_apply hE_meas.compl κ.markovChainKernel.aemeasurable,
      lintegral_eq_zero_iff (κ.markovChainKernel.measurable_coe hE_meas.compl)] at hπ_compl
    exact hπ_compl
  have hae_x : ∀ᵐ y ∂(κ x), κ.markovChainKernel y E_ioᶜ = 0 := (hac x).ae_le hae_π
  have hκx_compl : TauCeti.Probability.markovChainLaw (κ x) κ E_ioᶜ = 0 := by
    rw [Measure.markovChainLaw_eq_comp,
      Measure.bind_apply hE_meas.compl κ.markovChainKernel.aemeasurable,
      lintegral_eq_zero_iff (κ.markovChainKernel.measurable_coe hE_meas.compl)]
    exact hae_x
  have hκx_one : TauCeti.Probability.markovChainLaw (κ x) κ E_io = 1 :=
    (prob_compl_eq_zero_iff hE_meas).mp hκx_compl
  have hshift := Measure.markovChainLaw_map_shift_iterate (Measure.dirac x) κ 1
  rw [Function.iterate_one, pow_one, Measure.dirac_bind κ.measurable] at hshift
  rw [← hκx_one, ← hshift,
    Measure.map_apply TauCeti.Probability.measurable_shift hE_meas,
    preimage_shift_frequently_coord A]

end PetiteAndHarrisHelpers

section ReversibleErgodicity

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {π a : EuclideanSpace ℝ (Fin d) → ℝ}
  {ℱ : Filtration ℝ≥0 mΩ}
  {P : EuclideanSpace ℝ (Fin d) → Measure Ω}
  {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
  {tdens : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Under `IsLocalDivFormDiffusion`, every marginal law `(P x).map (X t)` is a probability
measure. -/
theorem IsLocalDivFormDiffusion.isProbabilityMeasure_map_X
    (hdiff : IsLocalDivFormDiffusion π a ℱ P X) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure ((P x).map (X t)) := by
  have : IsProbabilityMeasure (P x) := hdiff.isProb x
  exact ⟨by rw [Measure.map_apply (hdiff.measurable_X t) MeasurableSet.univ, preimage_univ,
    measure_univ]⟩

/-- Under `IsLocalDivFormDiffusion`, `diffusionTransitionKernel` is a Markov kernel at every
nonnegative time `t ≥ 0`. -/
theorem IsLocalDivFormDiffusion.isMarkovKernel_diffusionTransitionKernel
    (hdiff : IsLocalDivFormDiffusion π a ℱ P X) {t : ℝ} (ht : 0 ≤ t) :
    IsMarkovKernel (diffusionTransitionKernel P X hdiff.measurable_prob hdiff.measurable_X t) := by
  constructor
  intro x
  rw [diffusionTransitionKernel_of_nonneg hdiff.measurable_prob hdiff.measurable_X ht]
  exact hdiff.isProbabilityMeasure_map_X t x

/-- At `t = 0`, `diffusionTransitionKernel` of a local divergence-form diffusion equals
`Kernel.id`. -/
theorem IsLocalDivFormDiffusion.diffusionTransitionKernel_zero
    (hdiff : IsLocalDivFormDiffusion π a ℱ P X) :
    diffusionTransitionKernel P X hdiff.measurable_prob hdiff.measurable_X 0 = Kernel.id := by
  ext x A hA
  rw [diffusionTransitionKernel_of_nonneg hdiff.measurable_prob hdiff.measurable_X le_rfl,
    Measure.map_apply (hdiff.measurable_X 0) hA, Kernel.id_apply, Measure.dirac_apply' x hA]
  by_cases hx : x ∈ A
  · have hae : (X 0 ⁻¹' A : Set Ω) =ᵐ[P x] univ := by
      filter_upwards [hdiff.init_ae x] with ω hω
      simp [hx, hω]
    have : IsProbabilityMeasure (P x) := hdiff.isProb x
    rw [measure_congr hae, measure_univ, indicator_of_mem hx, Pi.one_apply]
  · have hae : (X 0 ⁻¹' A : Set Ω) =ᵐ[P x] ∅ := by
      filter_upwards [hdiff.init_ae x] with ω hω
      simp [hx, hω]
    rw [measure_congr hae, measure_empty, indicator_of_notMem hx]

/-- Fixed-(time, origin) spatial continuity of `y ↦ tdens t x y`. -/
theorem HasReversibleTransitionDensity.continuous_snd
    (hdens : HasReversibleTransitionDensity π P X tdens) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun y ↦ tdens t x y) :=
  (hdens.continuous_at_time ht).comp (continuous_const.prodMk continuous_id)

/-- Representation of `diffusionTransitionKernel` at `t > 0` via the Lebesgue set integral of
`tdens t x`. -/
theorem HasReversibleTransitionDensity.kernel_apply_eq_setLIntegral
    (hdens : HasReversibleTransitionDensity π P X tdens)
    (hP : ∀ {A : Set Ω}, MeasurableSet A → Measurable (fun x ↦ P x A))
    (hX : ∀ t : ℝ, Measurable (X t))
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    diffusionTransitionKernel P X hP hX t x A =
      ∫⁻ y in A, ENNReal.ofReal (tdens t x y) ∂volume := by
  rw [diffusionTransitionKernel_of_nonneg hP hX ht.le, Measure.map_apply (hX t) hA]
  have h1 := hdens.2.2.1 t ht x (A.indicator 1) (measurable_const.indicator hA)
  have hlhs : ∫⁻ ω, A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (X t ω) ∂P x =
      P x (X t ⁻¹' A) := by
    have hind : (fun ω ↦ A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (X t ω)) =
        (X t ⁻¹' A).indicator 1 := by
      ext ω; by_cases hω : X t ω ∈ A <;> simp [hω]
    rw [hind, lintegral_indicator_one (hA.preimage (hX t))]
  have hrhs : ∫⁻ y, A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) y *
        ENNReal.ofReal (tdens t x y) ∂volume =
      ∫⁻ y in A, ENNReal.ofReal (tdens t x y) ∂volume := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ A <;> simp [hy]
  exact hlhs.symm.trans (h1.trans hrhs)

/-- At `t > 0`, `diffusionTransitionKernel` equals `volume.withDensity` of `tdens t x`. -/
theorem HasReversibleTransitionDensity.kernel_eq_withDensity
    (hdens : HasReversibleTransitionDensity π P X tdens)
    (hP : ∀ {A : Set Ω}, MeasurableSet A → Measurable (fun x ↦ P x A))
    (hX : ∀ t : ℝ, Measurable (X t))
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    diffusionTransitionKernel P X hP hX t x =
      volume.withDensity (fun y ↦ ENNReal.ofReal (tdens t x y)) := by
  refine Measure.ext fun A hA ↦ ?_
  rw [hdens.kernel_apply_eq_setLIntegral hP hX ht x hA, withDensity_apply _ hA]

/-- Total Lebesgue mass `∫⁻ y, ENNReal.ofReal (tdens t x y) ∂volume = 1` at `t > 0`. -/
theorem HasReversibleTransitionDensity.lintegral_tdens_eq_one
    (hdiff : IsLocalDivFormDiffusion π a ℱ P X)
    (hdens : HasReversibleTransitionDensity π P X tdens)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ y, ENNReal.ofReal (tdens t x y) ∂volume = 1 := by
  have : IsMarkovKernel
      (diffusionTransitionKernel P X hdiff.measurable_prob hdiff.measurable_X t) :=
    hdiff.isMarkovKernel_diffusionTransitionKernel ht.le
  have h := hdens.kernel_apply_eq_setLIntegral hdiff.measurable_prob hdiff.measurable_X
    ht x MeasurableSet.univ
  rw [Measure.restrict_univ, measure_univ] at h
  exact h.symm

private lemma lebesgueDensityMeasure_absolutelyContinuous_volume
    (π : EuclideanSpace ℝ (Fin d) → ℝ) :
    lebesgueDensityMeasure π ≪ volume :=
  withDensity_absolutelyContinuous volume _

private lemma volume_absolutelyContinuous_lebesgueDensityMeasure
    (hπ_cont : Continuous π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) ≪ lebesgueDensityMeasure π := by
  have hZ : 0 < ∫ y, π y := integral_pos_of_continuous_pos hπ_cont hπ_pos hπ_int
  refine Measure.AbsolutelyContinuous.mk fun A hA hpiA ↦ ?_
  rw [lebesgueDensityMeasure_def, withDensity_apply _ hA,
    lintegral_eq_zero_iff (hπ_cont.const_mul _).measurable.ennreal_ofReal] at hpiA
  have hpos : ∀ x, ENNReal.ofReal ((∫ y, π y)⁻¹ * π x) ≠ 0 := fun x ↦
    (ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr hZ) (hπ_pos x))).ne'
  have hfalse : ∀ᵐ x ∂(volume.restrict A), False := hpiA.mono fun x hx ↦ hpos x hx
  rw [ae_iff] at hfalse
  simpa only [not_false_eq_true, ofPred_true, Measure.restrict_apply MeasurableSet.univ,
    univ_inter] using hfalse

/-- **Reversible stationary measure invariance**: `lebesgueDensityMeasure π` is invariant under
`diffusionTransitionKernel` for every `t ≥ 0`. -/
theorem HasReversibleTransitionDensity.invariant_lebesgueDensityMeasure
    (hdiff : IsLocalDivFormDiffusion π a ℱ P X)
    (hdens : HasReversibleTransitionDensity π P X tdens)
    (hπ_cont : Continuous π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    {t : ℝ} (ht : 0 ≤ t) :
    (diffusionTransitionKernel P X hdiff.measurable_prob hdiff.measurable_X t).Invariant
      (lebesgueDensityMeasure π) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [hdiff.diffusionTransitionKernel_zero]
    exact Measure.id_comp
  · set κ := diffusionTransitionKernel P X hdiff.measurable_prob hdiff.measurable_X
    set c : ℝ := (∫ y, π y)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (integral_pos_of_continuous_pos hπ_cont hπ_pos hπ_int)
    have hρ_meas : Measurable (fun x ↦ ENNReal.ofReal (c * π x)) :=
      (hπ_cont.const_mul c).measurable.ennreal_ofReal
    have hp_meas : Measurable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (tdens t xy.1 xy.2)) :=
      (hdens.continuous_at_time ht_pos).measurable.ennreal_ofReal
    rw [Kernel.Invariant]
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.bind_apply hA (κ t).aemeasurable, lebesgueDensityMeasure_def,
      lintegral_withDensity_eq_lintegral_mul _ hρ_meas ((κ t).measurable_coe hA),
      withDensity_apply _ hA]
    have hstep1 : ∀ x, ENNReal.ofReal (c * π x) * κ t x A =
        ∫⁻ y, A.indicator (fun y ↦
          ENNReal.ofReal (c * π y) * ENNReal.ofReal (tdens t y x)) y ∂volume := fun x ↦ by
      rw [hdens.kernel_apply_eq_setLIntegral hdiff.measurable_prob hdiff.measurable_X ht_pos x hA,
        ← lintegral_indicator hA,
        ← lintegral_const_mul _ ((hdens.continuous_snd ht_pos x).measurable.ennreal_ofReal.indicator
          hA)]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ A
      · simp only [hy, indicator_of_mem]
        rw [← ENNReal.ofReal_mul (mul_nonneg hc_pos.le (hπ_pos x).le),
          ← ENNReal.ofReal_mul (mul_nonneg hc_pos.le (hπ_pos y).le)]
        refine congrArg ENNReal.ofReal ?_
        have hdb := hdens.2.2.2.2 t ht_pos x y
        linarith [congrArg (fun r ↦ c * r) hdb]
      · simp [hy]
    refine (lintegral_congr hstep1).trans ?_
    have hjoint : AEMeasurable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        A.indicator (fun y ↦ ENNReal.ofReal (c * π y) * ENNReal.ofReal (tdens t xy.2 xy.1)) xy.2)
        (volume.prod volume) := by
      have hm1 : Measurable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (c * π xy.2) * ENNReal.ofReal (tdens t xy.2 xy.1)) :=
        (hρ_meas.comp measurable_snd).mul (hp_meas.comp (measurable_snd.prodMk measurable_fst))
      have hm_ind : Measurable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (univ ×ˢ A).indicator
            (fun q ↦ ENNReal.ofReal (c * π q.2) * ENNReal.ofReal (tdens t q.2 q.1)) xy) :=
        hm1.indicator (MeasurableSet.univ.prod hA)
      refine hm_ind.aemeasurable.congr (.of_forall fun xy ↦ ?_)
      by_cases hy : xy.2 ∈ A <;> simp [hy]
    rw [lintegral_lintegral_swap hjoint, ← lintegral_indicator hA]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ A
    · simp only [hy, indicator_of_mem]
      rw [lintegral_const_mul _ (hdens.continuous_snd ht_pos y).measurable.ennreal_ofReal,
        hdens.lintegral_tdens_eq_one hdiff ht_pos y, mul_one]
    · simp [hy]

/-- **Lebesgue irreducibility of positive-step skeletons**: for every `Δ > 0`, the skeleton kernel
`κ Δ` is `volume`-irreducible. -/
theorem HasReversibleTransitionDensity.isIrreducible_skeleton_volume
    (hdiff : IsLocalDivFormDiffusion π a ℱ P X)
    (hdens : HasReversibleTransitionDensity π P X tdens)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    (diffusionTransitionKernel P X hdiff.measurable_prob hdiff.measurable_X Δ).IsIrreducible
      volume := by
  refine ⟨fun A hA hvolA x ↦ ⟨1, ?_⟩⟩
  rw [pow_one, hdens.kernel_apply_eq_setLIntegral hdiff.measurable_prob hdiff.measurable_X
    hΔ x hA, gt_iff_lt,
    lintegral_pos_iff_support (hdens.continuous_snd hΔ x).measurable.ennreal_ofReal]
  have hsupp : Function.support (fun y ↦ ENNReal.ofReal (tdens Δ x y)) = univ :=
    eq_univ_iff_forall.mpr fun y ↦
      Function.mem_support.mpr (ENNReal.ofReal_pos.mpr (hdens.2.1 Δ hΔ x y)).ne'
  rwa [hsupp, Measure.restrict_apply MeasurableSet.univ, univ_inter]

/-- **Stationary irreducibility of positive-step skeletons**: for every `Δ > 0`, the skeleton
kernel `κ Δ` is irreducible with respect to `lebesgueDensityMeasure π`. -/
theorem HasReversibleTransitionDensity.isIrreducible_skeleton
    (hdiff : IsLocalDivFormDiffusion π a ℱ P X)
    (hdens : HasReversibleTransitionDensity π P X tdens)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    (diffusionTransitionKernel P X hdiff.measurable_prob hdiff.measurable_X Δ).IsIrreducible
      (lebesgueDensityMeasure π) := by
  have hirr := hdens.isIrreducible_skeleton_volume hdiff hΔ
  refine ⟨fun A hA hpiA x ↦ hirr.irreducible hA ?_ x⟩
  exact pos_iff_ne_zero.mpr fun hvol0 ↦
    hpiA.ne' (lebesgueDensityMeasure_absolutelyContinuous_volume π hvol0)

private lemma uniformUnitBallMeasure_prob :
    let B₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
    0 < volume B₁ ∧ volume B₁ < ∞ ∧
      IsProbabilityMeasure ((volume B₁)⁻¹ • volume.restrict B₁) ∧
      ((volume B₁)⁻¹ • volume.restrict B₁) B₁ = 1 := by
  set B₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
  have hpos : 0 < volume B₁ :=
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hlt : volume B₁ < ∞ := measure_closedBall_lt_top
  have hB₁_eq : ((volume B₁)⁻¹ • volume.restrict B₁) B₁ = 1 := by
    rw [smul_apply, Measure.restrict_apply measurableSet_closedBall, inter_self,
      smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' hlt.ne]
  have hprob : IsProbabilityMeasure ((volume B₁)⁻¹ • volume.restrict B₁) := by
    constructor
    rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' hlt.ne]
  exact ⟨hpos, hlt, hprob, hB₁_eq⟩

/-- **Compact sets are Doeblin small and Dirac-petite**: for every `Δ > 0` and every compact
`K : Set (EuclideanSpace ℝ (Fin d))`, there exist `δ ∈ (0, 1]` and a probability measure `ν`
concentrated on `Metric.closedBall 0 1` such that `K` satisfies both `IsSmallSetDoeblinMinorized`
for `κ Δ` and `IsPetiteSet` with respect to `Measure.dirac Δ`. -/
theorem HasReversibleTransitionDensity.compact_isSmallSet
    (hdiff : IsLocalDivFormDiffusion π a ℱ P X)
    (hdens : HasReversibleTransitionDensity π P X tdens)
    {Δ : ℝ} (hΔ : 0 < Δ) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    ∃ (δ : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d))),
      0 < δ ∧ δ ≤ 1 ∧ IsProbabilityMeasure ν ∧
      ν (Metric.closedBall 0 1) = 1 ∧
      IsSmallSetDoeblinMinorized
        (diffusionTransitionKernel P X hdiff.measurable_prob hdiff.measurable_X Δ) K δ ν ∧
      IsPetiteSet
        (diffusionTransitionKernel P X hdiff.measurable_prob hdiff.measurable_X)
        (Measure.dirac Δ) K δ ν := by
  set B₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
  obtain ⟨hvol_pos, hvol_lt, hν_prob, hν_B₁⟩ := uniformUnitBallMeasure_prob (d := d)
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := (volume B₁)⁻¹ • volume.restrict B₁
  have : IsProbabilityMeasure ν := hν_prob
  set κ := diffusionTransitionKernel P X hdiff.measurable_prob hdiff.measurable_X
  have : IsMarkovKernel (κ Δ) := hdiff.isMarkovKernel_diffusionTransitionKernel hΔ.le
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · have hmin : IsSmallSetDoeblinMinorized (κ Δ) ∅ 1 ν :=
      isSmallSetDoeblinMinorized_iff.mpr ⟨zero_le_one, hν_prob, fun _x hx ↦ False.elim hx⟩
    exact ⟨1, ν, zero_lt_one, le_rfl, hν_prob, hν_B₁, hmin,
      hmin.isPetiteSet_dirac zero_lt_one⟩
  · have hprod_cpt : IsCompact (K ×ˢ B₁) := hK.prod (isCompact_closedBall 0 1)
    have hprod_ne : (K ×ˢ B₁).Nonempty := hKne.prod ⟨0, mem_closedBall_self zero_le_one⟩
    obtain ⟨q₀, _hq₀_mem, hq₀_min_raw⟩ := hprod_cpt.exists_isMinOn hprod_ne
      (hdens.continuous_at_time hΔ).continuousOn
    have hq₀_min := isMinOn_iff.mp hq₀_min_raw
    set m : ℝ := tdens Δ q₀.1 q₀.2
    have hm_pos : 0 < m := hdens.2.1 Δ hΔ q₀.1 q₀.2
    have hvol_real_pos : 0 < (volume B₁).toReal := ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne
    set δ : ℝ := m * (volume B₁).toReal
    have hδ_pos : 0 < δ := mul_pos hm_pos hvol_real_pos
    have hmin : IsSmallSetDoeblinMinorized (κ Δ) K δ ν := by
      refine isSmallSetDoeblinMinorized_iff.mpr ⟨hδ_pos.le, hν_prob, fun x hx B hB ↦ ?_⟩
      rw [hdens.kernel_apply_eq_setLIntegral hdiff.measurable_prob hdiff.measurable_X hΔ x hB]
      have hνB : ENNReal.ofReal δ * ν B = ENNReal.ofReal m * volume (B ∩ B₁) := by
        dsimp only [δ, ν, B₁] at hvol_pos hvol_lt ⊢
        rw [ENNReal.ofReal_mul hm_pos.le, ENNReal.ofReal_toReal hvol_lt.ne,
          smul_apply, Measure.restrict_apply hB, smul_eq_mul,
          mul_assoc, ← mul_assoc (volume _) _ _, ENNReal.mul_inv_cancel hvol_pos.ne' hvol_lt.ne,
          one_mul]
      rw [hνB]
      calc ENNReal.ofReal m * volume (B ∩ B₁)
          = ∫⁻ _y in B ∩ B₁, ENNReal.ofReal m ∂volume := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ y in B ∩ B₁, ENNReal.ofReal (tdens Δ x y) ∂volume :=
            setLIntegral_mono' (hB.inter measurableSet_closedBall) fun y hy ↦
              ENNReal.ofReal_le_ofReal (hq₀_min (x, y) ⟨hx, hy.2⟩)
        _ ≤ ∫⁻ y in B, ENNReal.ofReal (tdens Δ x y) ∂volume :=
            lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) le_rfl
    exact ⟨δ, ν, hδ_pos, hmin.eps_le_one hKne, hν_prob, hν_B₁, hmin,
      hmin.isPetiteSet_dirac hδ_pos⟩

/-- **Global Harris recurrence of positive-step skeletons**: for every `Δ > 0`, `κ Δ` is globally
Harris recurrent with respect to `lebesgueDensityMeasure π`. -/
theorem HasReversibleTransitionDensity.isHarrisRecurrent_skeleton
    (hdiff : IsLocalDivFormDiffusion π a ℱ P X)
    (hdens : HasReversibleTransitionDensity π P X tdens)
    (hπ_cont : Continuous π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    @Kernel.IsHarrisRecurrent _ _
      (diffusionTransitionKernel P X hdiff.measurable_prob hdiff.measurable_X Δ)
      (hdiff.isMarkovKernel_diffusionTransitionKernel hΔ.le)
      (lebesgueDensityMeasure π) := by
  have : IsMarkovKernel
      (diffusionTransitionKernel P X hdiff.measurable_prob hdiff.measurable_X Δ) :=
    hdiff.isMarkovKernel_diffusionTransitionKernel hΔ.le
  have : IsProbabilityMeasure (lebesgueDensityMeasure π) :=
    isProbabilityMeasure_lebesgueDensityMeasure hπ_cont hπ_pos hπ_int
  have : (diffusionTransitionKernel P X hdiff.measurable_prob hdiff.measurable_X Δ).IsIrreducible
      (lebesgueDensityMeasure π) := hdens.isIrreducible_skeleton hdiff hΔ
  have hinv := hdens.invariant_lebesgueDensityMeasure hdiff hπ_cont hπ_pos hπ_int hΔ.le
  refine Kernel.isHarrisRecurrent_of_invariant_absolutelyContinuous hinv fun x ↦ ?_
  rw [hdens.kernel_eq_withDensity hdiff.measurable_prob hdiff.measurable_X hΔ x]
  exact (withDensity_absolutelyContinuous volume _).trans
    (volume_absolutelyContinuous_lebesgueDensityMeasure hπ_cont hπ_pos hπ_int)

/-- **Uniqueness of the invariant probability measure**: any probability measure invariant under
`κ Δ` for some `Δ > 0` equals `lebesgueDensityMeasure π`. -/
theorem HasReversibleTransitionDensity.unique_invariant_probability
    (hdiff : IsLocalDivFormDiffusion π a ℱ P X)
    (hdens : HasReversibleTransitionDensity π P X tdens)
    (hπ_cont : Continuous π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    {Δ : ℝ} (hΔ : 0 < Δ)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ_inv :
      (diffusionTransitionKernel P X hdiff.measurable_prob hdiff.measurable_X Δ).Invariant μ) :
    μ = lebesgueDensityMeasure π := by
  have : IsMarkovKernel
      (diffusionTransitionKernel P X hdiff.measurable_prob hdiff.measurable_X Δ) :=
    hdiff.isMarkovKernel_diffusionTransitionKernel hΔ.le
  have : IsProbabilityMeasure (lebesgueDensityMeasure π) :=
    isProbabilityMeasure_lebesgueDensityMeasure hπ_cont hπ_pos hπ_int
  exact (hdens.isHarrisRecurrent_skeleton hdiff hπ_cont hπ_pos hπ_int hΔ).eq_of_invariant
    (hdens.invariant_lebesgueDensityMeasure hdiff hπ_cont hπ_pos hπ_int hΔ.le) hμ_inv

/-- **Continuous-time total-variation convergence** (`weightedTVDist (fun _ ↦ 1)` form): for every
initial state `x`, the marginal law `(P x).map (X t)` converges in total variation to
`lebesgueDensityMeasure π` as `t → ∞`. -/
theorem HasReversibleTransitionDensity.tendsto_tvDist_lebesgueDensityMeasure
    (hdiff : IsLocalDivFormDiffusion π a ℱ P X)
    (hnonexp : IsNonExplosiveProcess P (ballExplosionTime X))
    (hdens : HasReversibleTransitionDensity π P X tdens)
    (hπ_cont : Continuous π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto
      (fun t : ℝ ↦
        weightedTVDist (fun _ ↦ 1) ((P x).map (X t)) (lebesgueDensityMeasure π))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (lebesgueDensityMeasure π) :=
    isProbabilityMeasure_lebesgueDensityMeasure hπ_cont hπ_pos hπ_int
  have hsemi := hdiff.isMarkovSemigroup_diffusionTransitionKernel hnonexp
  set κ := diffusionTransitionKernel P X hdiff.measurable_prob hdiff.measurable_X
  have : IsMarkovKernel (κ 1) := hsemi.isMarkovKernel zero_le_one
  have hharris := hdens.isHarrisRecurrent_skeleton hdiff hπ_cont hπ_pos hπ_int zero_lt_one
  have hinv1 := hdens.invariant_lebesgueDensityMeasure hdiff hπ_cont hπ_pos hπ_int zero_le_one
  set B₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
  obtain ⟨δ, ν, hδ, hδ1, _hν_prob, hν_B₁, hmin, _hpet⟩ :=
    hdens.compact_isSmallSet hdiff zero_lt_one (isCompact_closedBall 0 1)
  have hvol_B₁ : 0 < volume B₁ := uniformUnitBallMeasure_prob.1
  have hpi_B₁ : 0 < lebesgueDensityMeasure π B₁ := pos_iff_ne_zero.mpr fun h0 ↦
    hvol_B₁.ne' (volume_absolutelyContinuous_lebesgueDensityMeasure hπ_cont hπ_pos hπ_int h0)
  have hν_B₁_pos : 0 < ν B₁ := by rw [hν_B₁]; exact zero_lt_one
  have hdisc : Tendsto (fun n : ℕ ↦ tvDist (((κ 1) ^ n) x) (lebesgueDensityMeasure π))
      atTop (𝓝 0) :=
    hharris.tendsto_tvDist_pow_of_smallSet_pos hinv1 measurableSet_closedBall hδ hδ1 hmin
      hpi_B₁ hν_B₁_pos x
  have hcont_lim : Tendsto (fun t : ℝ ↦ tvDist (((κ 1) ^ ⌊t⌋₊) x) (lebesgueDensityMeasure π))
      atTop (𝓝 0) :=
    hdisc.comp tendsto_nat_floor_atTop
  refine squeeze_zero' (Eventually.of_forall fun _t ↦ weightedTVDist_nonneg _ _ _) ?_ hcont_lim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have : IsProbabilityMeasure ((P x).map (X t)) := hdiff.isProbabilityMeasure_map_X t x
  rw [weightedTVDist_one, ← diffusionTransitionKernel_of_nonneg hdiff.measurable_prob
    hdiff.measurable_X ht x]
  set n : ℕ := ⌊t⌋₊
  set s : ℝ := t - (n : ℝ)
  have hs : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le ht)
  have : IsMarkovKernel (κ s) := hsemi.isMarkovKernel hs
  have hts : t = (n : ℝ) * 1 + s := by dsimp only [s]; ring
  have hκt_eq : κ t x = (κ s) ∘ₘ (((κ 1) ^ n) x) := by
    rw [hts, hsemi.add_eq_comp (mul_nonneg (Nat.cast_nonneg n) zero_le_one) hs,
      hsemi.mul_nat_eq_pow zero_le_one n, Kernel.comp_apply]
  have hinv_s : (κ s) ∘ₘ lebesgueDensityMeasure π = lebesgueDensityMeasure π :=
    hdens.invariant_lebesgueDensityMeasure hdiff hπ_cont hπ_pos hπ_int hs
  rw [hκt_eq]
  conv_lhs => rw [← hinv_s]
  exact tvDist_comp_le (κ s) (by rw [measure_univ, measure_univ])

/-- `MeasureTheory.tvDist` version of
`HasReversibleTransitionDensity.tendsto_tvDist_lebesgueDensityMeasure`. -/
theorem HasReversibleTransitionDensity.tendsto_measureTheory_tvDist_lebesgueDensityMeasure
    (hdiff : IsLocalDivFormDiffusion π a ℱ P X)
    (hnonexp : IsNonExplosiveProcess P (ballExplosionTime X))
    (hdens : HasReversibleTransitionDensity π P X tdens)
    (hπ_cont : Continuous π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t : ℝ ↦ tvDist ((P x).map (X t)) (lebesgueDensityMeasure π)) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (lebesgueDensityMeasure π) :=
    isProbabilityMeasure_lebesgueDensityMeasure hπ_cont hπ_pos hπ_int
  refine (hdens.tendsto_tvDist_lebesgueDensityMeasure hdiff hnonexp hπ_cont hπ_pos
    hπ_int x).congr fun t ↦ ?_
  have : IsProbabilityMeasure ((P x).map (X t)) := hdiff.isProbabilityMeasure_map_X t x
  exact weightedTVDist_one _ _

/-- **Transition-density set-integral convergence**: for every `x` and measurable set `A`,
`∫ y in A, tdens t x y` converges to `(lebesgueDensityMeasure π).real A` as `t → ∞`. -/
theorem HasReversibleTransitionDensity.tendsto_setIntegral_tdens
    (hdiff : IsLocalDivFormDiffusion π a ℱ P X)
    (hnonexp : IsNonExplosiveProcess P (ballExplosionTime X))
    (hdens : HasReversibleTransitionDensity π P X tdens)
    (hπ_cont : Continuous π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    (x : EuclideanSpace ℝ (Fin d)) {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    Tendsto (fun t : ℝ ↦ ∫ y in A, tdens t x y) atTop
      (𝓝 ((lebesgueDensityMeasure π).real A)) := by
  have : IsProbabilityMeasure (lebesgueDensityMeasure π) :=
    isProbabilityMeasure_lebesgueDensityMeasure hπ_cont hπ_pos hπ_int
  have htv := hdens.tendsto_tvDist_lebesgueDensityMeasure hdiff hnonexp hπ_cont hπ_pos hπ_int x
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _t ↦ norm_nonneg _) ?_ htv
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hcont_y : Continuous (fun y ↦ tdens t x y) := hdens.continuous_snd ht x
  have huniv : ∫⁻ y, ENNReal.ofReal (tdens t x y) ∂volume = 1 :=
    hdens.lintegral_tdens_eq_one hdiff ht x
  have hint_t : Integrable (fun y ↦ tdens t x y) volume := by
    refine ⟨hcont_y.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : (fun y ↦ ‖tdens t x y‖ₑ) = fun y ↦ ENNReal.ofReal (tdens t x y) := by
      ext y
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (hdens.2.1 t ht x y)]
    rw [hcongr, huniv]
    exact ENNReal.one_lt_top
  have hset_eq : ∫ y in A, tdens t x y = ((P x).map (X t)).real A := by
    have h1 := hdens.kernel_apply_eq_setLIntegral hdiff.measurable_prob hdiff.measurable_X ht x hA
    rw [diffusionTransitionKernel_of_nonneg hdiff.measurable_prob hdiff.measurable_X ht.le] at h1
    have h2 := ofReal_integral_eq_lintegral_ofReal (hint_t.integrableOn (s := A))
      (Eventually.of_forall fun y ↦ (hdens.2.1 t ht x y).le)
    have hnn : 0 ≤ ∫ y in A, tdens t x y :=
      integral_nonneg fun y ↦ (hdens.2.1 t ht x y).le
    rw [measureReal_def, h1, ← h2, ENNReal.toReal_ofReal hnn]
  have : IsProbabilityMeasure ((P x).map (X t)) := hdiff.isProbabilityMeasure_map_X t x
  rw [Real.norm_eq_abs, hset_eq]
  let h : EuclideanSpace ℝ (Fin d) → ℝ := A.indicator fun _ ↦ 1
  have hm : Measurable h := measurable_const.indicator hA
  have hle : ∀ y, |h y| ≤ 1 := fun y ↦ by by_cases hy : y ∈ A <;> simp [h, hy]
  have hint_ind (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
      ∫ y, h y ∂μ = μ.real A := by
    dsimp only [h]
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  simpa only [hint_ind] using
    abs_integral_sub_le_weightedTVDist
      (μ := (P x).map (X t)) (ν := lebesgueDensityMeasure π) (W := fun _ ↦ (1 : ℝ))
      (integrable_const 1) (integrable_const 1) hm hle

/-- **Continuous-time almost-sure radial non-confinement**: in positive dimension `0 < d`, every
non-explosive local divergence-form diffusion admitting a strictly positive continuous transition
density is almost surely radially unbounded (`limsup_{t → ∞} ENNReal.ofReal ‖X t ω‖ = ∞`). -/
theorem HasReversibleTransitionDensity.ae_limsup_norm_eq_top (hd : 0 < d)
    (hdiff : IsLocalDivFormDiffusion π a ℱ P X)
    (hnonexp : IsNonExplosiveProcess P (ballExplosionTime X))
    (hdens : HasReversibleTransitionDensity π P X tdens)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P x, limsup (fun t : ℝ ↦ ENNReal.ofReal ‖X t ω‖) atTop = ∞ := by
  have : ∀ y, IsProbabilityMeasure (P y) := hdiff.isProb
  have hcm := (hdiff.nonExplosive_properties hnonexp).2.1
  have hnull_NM : ∀ (N M : ℕ),
      P x (⋂ k : ℕ, {ω : Ω |
        X ((M + k : ℕ) : ℝ) ω ∈ Metric.closedBall 0 ((N : ℝ) + 1)}) = 0 := by
    intro N M
    set K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 ((N : ℝ) + 1)
    have hK_meas : MeasurableSet K := measurableSet_closedBall
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    let z₀ : EuclideanSpace ℝ (Fin d) := ((N : ℝ) + 3) • e₀
    have hz₀_norm : ‖z₀‖ = (N : ℝ) + 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he₀_norm, mul_one]
    set B' : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall z₀ 1
    have hB'_meas : MeasurableSet B' := measurableSet_closedBall
    have hdisj : Disjoint K B' := by
      refine Set.disjoint_left.mpr fun y hyK hyB' ↦ ?_
      have hy1 : ‖y‖ ≤ (N : ℝ) + 1 := by simpa [K, dist_zero_right] using mem_closedBall.mp hyK
      have hy2 : ‖z₀ - y‖ ≤ 1 := by simpa [B', dist_eq_norm'] using mem_closedBall.mp hyB'
      have htri : ‖z₀‖ ≤ ‖y‖ + ‖z₀ - y‖ := by
        simpa only [add_sub_cancel] using norm_add_le y (z₀ - y)
      linarith
    have hprod_cpt : IsCompact (K ×ˢ B') :=
      (isCompact_closedBall 0 ((N : ℝ) + 1)).prod (isCompact_closedBall z₀ 1)
    have hprod_ne : (K ×ˢ B').Nonempty :=
      ⟨(0, z₀), mem_closedBall_self (by positivity), mem_closedBall_self zero_le_one⟩
    obtain ⟨q₀, _hq₀_mem, hq₀_min_raw⟩ := hprod_cpt.exists_isMinOn hprod_ne
      (hdens.continuous_at_time zero_lt_one).continuousOn
    have hq₀_min := isMinOn_iff.mp hq₀_min_raw
    set m : ℝ := tdens 1 q₀.1 q₀.2
    have hm_pos : 0 < m := hdens.2.1 1 zero_lt_one q₀.1 q₀.2
    have hvol_pos : 0 < volume B' :=
      (Metric.measure_ball_pos volume z₀ zero_lt_one).trans_le
        (measure_mono Metric.ball_subset_closedBall)
    have hvol_lt : volume B' < ∞ := measure_closedBall_lt_top
    set η : ℝ := m * (volume B').toReal
    have hη_pos : 0 < η := mul_pos hm_pos (ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne)
    have hstep_le : ∀ y ∈ K, (P y).real (X 1 ⁻¹' K) ≤ 1 - η := fun y hyK ↦ by
      have hB'_ge : ENNReal.ofReal η ≤ P y (X 1 ⁻¹' B') := by
        have hk := hdens.kernel_apply_eq_setLIntegral hdiff.measurable_prob hdiff.measurable_X
          zero_lt_one y hB'_meas
        rw [diffusionTransitionKernel_of_nonneg hdiff.measurable_prob hdiff.measurable_X
          zero_le_one, Measure.map_apply (hdiff.measurable_X 1) hB'_meas] at hk
        rw [hk]
        calc ENNReal.ofReal η
            = ENNReal.ofReal m * volume B' := by
              dsimp only [η]
              rw [ENNReal.ofReal_mul hm_pos.le, ENNReal.ofReal_toReal hvol_lt.ne]
          _ = ∫⁻ _z in B', ENNReal.ofReal m ∂volume := (setLIntegral_const B' _).symm
          _ ≤ ∫⁻ z in B', ENNReal.ofReal (tdens 1 y z) ∂volume :=
              setLIntegral_mono' hB'_meas fun z hz ↦
                ENNReal.ofReal_le_ofReal (hq₀_min (y, z) ⟨hyK, hz⟩)
      have hB'_real : η ≤ (P y).real (X 1 ⁻¹' B') := by
        have htr := ENNReal.toReal_mono (measure_ne_top _ _) hB'_ge
        rwa [ENNReal.toReal_ofReal hη_pos.le, ← measureReal_def] at htr
      have hdisj_pre : Disjoint (X 1 ⁻¹' K) (X 1 ⁻¹' B') := hdisj.preimage (X 1)
      have hsum_le : (P y).real (X 1 ⁻¹' K) + (P y).real (X 1 ⁻¹' B') ≤ 1 := by
        rw [← measureReal_union hdisj_pre (hB'_meas.preimage (hdiff.measurable_X 1))]
        exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
      linarith
    have h1η_nn : 0 ≤ 1 - η :=
      measureReal_nonneg.trans (hstep_le 0 (mem_closedBall_self (by positivity)))
    let E_fin (k : ℕ) : Set Ω :=
      ⋂ j ∈ Finset.range (k + 1), {ω : Ω | X ((M + j : ℕ) : ℝ) ω ∈ K}
    have hE_filt (k : ℕ) : MeasurableSet[ℱ ((M + k : ℕ) : ℝ).toNNReal] (E_fin k) := by
      refine Finset.measurableSet_biInter _ fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      set sj : ℝ≥0 := ((M + j : ℕ) : ℝ).toNNReal
      set sk : ℝ≥0 := ((M + k : ℕ) : ℝ).toNNReal
      have hsj_coe : (sj : ℝ) = ((M + j : ℕ) : ℝ) := Real.coe_toNNReal _ (Nat.cast_nonneg _)
      have hs_le : sj ≤ sk := Real.toNNReal_mono (Nat.cast_le.mpr (Nat.add_le_add_left hjk M))
      have hadj : Measurable[ℱ sj] (X ((M + j : ℕ) : ℝ)) := hsj_coe ▸ hdiff.adapted_X sj
      exact ℱ.mono hs_le _ (hK_meas.preimage hadj)
    have hE_amb (k : ℕ) : MeasurableSet (E_fin k) := ℱ.le _ _ (hE_filt k)
    have hind_bound : ∀ k : ℕ, (P x).real (E_fin k) ≤ (1 - η) ^ k := by
      intro k
      induction k with
      | zero =>
        rw [pow_zero]
        exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
      | succ k ih =>
        let sk : ℝ≥0 := (((M + k : ℕ) : ℝ) * 1).toNNReal
        have hsk_eq : sk = ((M + k : ℕ) : ℝ).toNNReal := by simp [sk]
        let g : Ω → ℝ := K.indicator (fun _ ↦ (1 : ℝ)) ∘ X (((M + k + 1 : ℕ) : ℝ) * 1)
        have hg_meas : Measurable g :=
          (measurable_const.indicator hK_meas).comp (hdiff.measurable_X _)
        have hg_int : Integrable g (P x) :=
          (integrable_const (1 : ℝ)).mono' hg_meas.aestronglyMeasurable
            (Eventually.of_forall fun ω ↦ by
              dsimp only [g, Function.comp_apply]
              by_cases hω : X (((M + k + 1 : ℕ) : ℝ) * 1) ω ∈ K <;>
                simp only [Real.norm_eq_abs, hω, not_false_eq_true, indicator_of_mem,
                  indicator_of_notMem, abs_one, abs_zero, le_rfl, zero_le_one])
        have hsucc_eq : E_fin (k + 1) =
            E_fin k ∩ {ω : Ω | X (((M + k + 1 : ℕ) : ℝ) * 1) ω ∈ K} := by
          ext ω
          simp only [E_fin, Finset.range_add_one, mem_iInter, Finset.mem_insert, mem_inter_iff,
            mem_ofPred_eq, mul_one, forall_eq_or_imp, Nat.add_assoc]
          exact and_comm
        have hreal_int : (P x).real (E_fin (k + 1)) = ∫ ω in E_fin k, g ω ∂P x := by
          have hind_eq : (E_fin (k + 1)).indicator (fun _ ↦ (1 : ℝ)) =
              (E_fin k).indicator g := by
            ext ω; rw [hsucc_eq]
            by_cases h1 : ω ∈ E_fin k <;>
              by_cases h2 : X (((M + k + 1 : ℕ) : ℝ) * 1) ω ∈ K <;>
              simp only [g, Function.comp_apply, mem_inter_iff, mem_ofPred_eq, h1, h2,
                and_self, and_false, false_and, not_false_eq_true, indicator_of_mem,
                indicator_of_notMem]
          have h1 : ∫ ω, (E_fin (k + 1)).indicator (fun _ ↦ (1 : ℝ)) ω ∂P x =
              (P x).real (E_fin (k + 1)) := by
            rw [integral_indicator (hE_amb (k + 1)), setIntegral_const, smul_eq_mul, mul_one]
          rw [← h1, hind_eq, integral_indicator (hE_amb k)]
        have : IsFiniteMeasure ((P x).trim (ℱ.le sk)) := isFiniteMeasure_trim (ℱ.le sk)
        have hce := setIntegral_condExp (ℱ.le sk) hg_int (hsk_eq ▸ hE_filt k)
        have hae_ce := hcm 1 zero_lt_one x K hK_meas (M + k)
        have hmem_k : ∀ ω ∈ E_fin k, X (((M + k : ℕ) : ℝ) * 1) ω ∈ K := fun ω hω ↦ by
          rw [mul_one]
          exact (mem_iInter₂.mp hω) k (Finset.mem_range.mpr (Nat.lt_succ_self k))
        calc (P x).real (E_fin (k + 1))
            = ∫ ω in E_fin k, g ω ∂P x := hreal_int
          _ = ∫ ω in E_fin k, (P x)[g | ℱ sk] ω ∂P x := hce.symm
          _ = ∫ ω in E_fin k, (P (X (((M + k : ℕ) : ℝ) * 1) ω)).real (X 1 ⁻¹' K) ∂P x :=
              setIntegral_congr_ae (hE_amb k) (hae_ce.mono fun ω hω _hmem ↦ hω)
          _ ≤ ∫ _ω in E_fin k, (1 - η) ∂P x :=
              setIntegral_mono_on (integrable_condExp.congr hae_ce).integrableOn
                (integrableOn_const (measure_ne_top _ _)) (hE_amb k)
                fun ω hω ↦ hstep_le _ (hmem_k ω hω)
          _ = (1 - η) * (P x).real (E_fin k) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ (1 - η) * (1 - η) ^ k := mul_le_mul_of_nonneg_left ih h1η_nn
          _ = (1 - η) ^ (k + 1) := (pow_succ' (1 - η) k).symm
    have hInter_eq : (⋂ k : ℕ, {ω : Ω | X ((M + k : ℕ) : ℝ) ω ∈ K}) = ⋂ k : ℕ, E_fin k := by
      ext ω; simp only [E_fin, mem_iInter, Finset.mem_range, mem_ofPred_eq]
      exact ⟨fun h k j _hj ↦ h j, fun h k ↦ h k k (Nat.lt_succ_self k)⟩
    rw [hInter_eq]
    have htend_meas := tendsto_measure_iInter_atTop (μ := P x) (s := E_fin)
      (fun k ↦ (hE_amb k).nullMeasurableSet)
      (fun k₁ k₂ hk ω hω ↦ by
        simp only [E_fin, mem_iInter, Finset.mem_range] at hω ⊢
        exact fun j hj ↦ hω j (Nat.lt_succ_of_le ((Nat.lt_succ_iff.mp hj).trans hk)))
      ⟨0, measure_ne_top _ _⟩
    have htend_real : Tendsto (fun k : ℕ ↦ (P x).real (E_fin k)) atTop (𝓝 0) :=
      squeeze_zero (fun _k ↦ measureReal_nonneg) hind_bound
        (tendsto_pow_atTop_nhds_zero_of_lt_one h1η_nn (by linarith))
    have htend_enn : Tendsto (fun k : ℕ ↦ P x (E_fin k)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using
        (ENNReal.tendsto_ofReal htend_real).congr fun k ↦ ENNReal.ofReal_toReal (measure_ne_top _ _)
    exact tendsto_nhds_unique htend_meas htend_enn
  have hfreq_ae : ∀ N : ℕ, ∀ᵐ ω ∂P x, ∃ᶠ k : ℕ in atTop, (N : ℝ) + 1 < ‖X (k : ℝ) ω‖ := fun N ↦ by
    rw [ae_iff]
    refine measure_mono_null (t := ⋃ M : ℕ, ⋂ k : ℕ,
      {ω : Ω | X ((M + k : ℕ) : ℝ) ω ∈ Metric.closedBall 0 ((N : ℝ) + 1)}) (fun ω hω ↦ ?_)
      (measure_iUnion_null_iff.mpr (hnull_NM N))
    simp only [mem_ofPred_eq, Filter.not_frequently, eventually_atTop, not_lt] at hω
    obtain ⟨M, hM⟩ := hω
    refine mem_iUnion.mpr ⟨M, mem_iInter.mpr fun k ↦ ?_⟩
    rw [mem_ofPred_eq, mem_closedBall, dist_zero_right]
    exact hM (M + k) (Nat.le_add_right M k)
  filter_upwards [ae_all_iff.mpr hfreq_ae] with ω hω
  rw [eq_top_iff]
  refine le_of_tendsto (x := atTop) (f := fun N : ℕ ↦ ENNReal.ofReal ((N : ℝ) + 1)) ?_ ?_
  · refine ENNReal.tendsto_nhds_top fun n ↦ ?_
    filter_upwards [eventually_ge_atTop n] with N hN
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    exact_mod_cast Nat.lt_succ_of_le hN
  · refine Eventually.of_forall fun N ↦ le_limsup_of_frequently_le ?_
    rw [Filter.frequently_atTop]
    intro b
    obtain ⟨M, hMb⟩ := exists_nat_ge b
    obtain ⟨k, hkM, hkN⟩ := Filter.frequently_atTop.mp (hω N) M
    exact ⟨(k : ℝ), hMb.trans (Nat.cast_le.mpr hkM), ENNReal.ofReal_le_ofReal hkN.le⟩

/-- Extended-norm (`‖X t ω‖ₑ`) spelling of
`HasReversibleTransitionDensity.ae_limsup_norm_eq_top`. -/
theorem HasReversibleTransitionDensity.ae_limsup_enorm_eq_top (hd : 0 < d)
    (hdiff : IsLocalDivFormDiffusion π a ℱ P X)
    (hnonexp : IsNonExplosiveProcess P (ballExplosionTime X))
    (hdens : HasReversibleTransitionDensity π P X tdens)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P x, limsup (fun t : ℝ ↦ ‖X t ω‖ₑ) atTop = ∞ := by
  simpa only [ofReal_norm] using hdens.ae_limsup_norm_eq_top hd hdiff hnonexp x

end ReversibleErgodicity

/-! ### 3. Exponential Ergodicity and Polynomial $f$-Variation Lower Bounds -/

section ExponentialAndLowerBounds

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {π a : EuclideanSpace ℝ (Fin d) → ℝ}
  {ℱ : Filtration ℝ≥0 mΩ}
  {P : EuclideanSpace ℝ (Fin d) → Measure Ω}
  {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
  {tdens : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Weighted total-variation exponential ergodicity from semigroup Lyapunov drift**: if `V ≥ 1`
has compact sublevel sets and satisfies an exponential semigroup drift inequality, then `V` is
integrable under `lebesgueDensityMeasure π` and `(P x).map (X t)` converges exponentially in
`weightedTVDist V`. -/
theorem HasReversibleTransitionDensity.exists_exponential_fVariation_of_semigroup_drift
    (hdiff : IsLocalDivFormDiffusion π a ℱ P X)
    (hnonexp : IsNonExplosiveProcess P (ballExplosionTime X))
    (hdens : HasReversibleTransitionDensity π P X tdens)
    (hπ_cont : Continuous π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_meas : Measurable V) (hV_ge1 : ∀ y, 1 ≤ V y)
    (hcpt : ∀ R : ℝ, IsCompact {y | V y ≤ R})
    (hdrift : ∃ c₀ > 0, ∃ D₀ ≥ 0, ∀ t ≥ 0, ∀ x,
      Integrable (fun ω ↦ V (X t ω)) (P x) ∧
        ∫ ω, V (X t ω) ∂P x ≤ Real.exp (-c₀ * t) * V x + D₀) :
    Integrable V (lebesgueDensityMeasure π) ∧
      ∃ C > 0, ∃ ρ > 0, ∀ x, ∀ t ≥ 0,
        weightedTVDist V ((P x).map (X t)) (lebesgueDensityMeasure π) ≤
          C * V x * Real.exp (-ρ * t) := by
  obtain ⟨c₀, hc₀, D₀, hD₀, hV_drift⟩ := hdrift
  set b : ℝ := D₀ * c₀
  have hb : 0 ≤ b := mul_nonneg hD₀ hc₀.le
  have hb_div : b / c₀ = D₀ := mul_div_cancel_right₀ D₀ hc₀.ne'
  set R : ℝ := 2 * (b / c₀) / (1 - Real.exp (-c₀ * 1)) + 1
  obtain ⟨α, ν, hα, _hα1, _hν_prob, _hν_B₁, hmin, _hpet⟩ :=
    hdens.compact_isSmallSet hdiff zero_lt_one (hcpt R)
  set κ := diffusionTransitionKernel P X hdiff.measurable_prob hdiff.measurable_X
  have hκ_drift : ∀ t ≥ 0, ∀ x, Integrable V (κ t x) ∧
      ∫ y, V y ∂(κ t x) ≤ Real.exp (-c₀ * t) * V x + b / c₀ := fun t ht x ↦ by
    rw [diffusionTransitionKernel_of_nonneg hdiff.measurable_prob hdiff.measurable_X ht, hb_div]
    obtain ⟨hint, hle⟩ := hV_drift t ht x
    refine ⟨(integrable_map_measure hV_meas.aestronglyMeasurable
      (hdiff.measurable_X t).aemeasurable).mpr hint, ?_⟩
    rwa [integral_map (hdiff.measurable_X t).aemeasurable hV_meas.aestronglyMeasurable]
  obtain ⟨π₀, _hπ₀_inv, hπ₀_uniq, hV_π₀, _hV_le, C, hC, ρ, hρ, hdecay⟩ :=
    existsUnique_invariant_exponential_ergodic_of_semigroup_drift_minorization
      (hdiff.isMarkovSemigroup_diffusionTransitionKernel hnonexp) hV_meas
      hV_ge1 hc₀ hb zero_lt_one hα (lt_add_one _) hκ_drift hmin
  have hpi_eq : lebesgueDensityMeasure π = π₀ :=
    hπ₀_uniq (lebesgueDensityMeasure π)
      (isProbabilityMeasure_lebesgueDensityMeasure hπ_cont hπ_pos hπ_int)
      fun t ht ↦ hdens.invariant_lebesgueDensityMeasure hdiff hπ_cont hπ_pos hπ_int ht
  rw [hpi_eq]
  refine ⟨hV_π₀, C, hC, ρ, hρ, fun x t ht ↦ ?_⟩
  simpa only [diffusionTransitionKernel_of_nonneg hdiff.measurable_prob hdiff.measurable_X ht]
    using hdecay t ht x

/-- `MeasureTheory.fVariationDist` corollary of
`HasReversibleTransitionDensity.exists_exponential_fVariation_of_semigroup_drift`. -/
theorem HasReversibleTransitionDensity.exists_exponential_fVariationDist_of_semigroup_drift
    (hdiff : IsLocalDivFormDiffusion π a ℱ P X)
    (hnonexp : IsNonExplosiveProcess P (ballExplosionTime X))
    (hdens : HasReversibleTransitionDensity π P X tdens)
    (hπ_cont : Continuous π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_meas : Measurable V) (hV_ge1 : ∀ y, 1 ≤ V y)
    (hcpt : ∀ R : ℝ, IsCompact {y | V y ≤ R})
    (hdrift : ∃ c₀ > 0, ∃ D₀ ≥ 0, ∀ t ≥ 0, ∀ x,
      Integrable (fun ω ↦ V (X t ω)) (P x) ∧
        ∫ ω, V (X t ω) ∂P x ≤ Real.exp (-c₀ * t) * V x + D₀) :
    Integrable V (lebesgueDensityMeasure π) ∧
      ∃ C > 0, ∃ ρ > 0, ∀ x, ∀ t ≥ 0,
        @MeasureTheory.fVariationDist _ _ V ((P x).map (X t)) (lebesgueDensityMeasure π)
          (by have : IsProbabilityMeasure ((P x).map (X t)) :=
                hdiff.isProbabilityMeasure_map_X t x; infer_instance)
          (by have : IsProbabilityMeasure (lebesgueDensityMeasure π) :=
                isProbabilityMeasure_lebesgueDensityMeasure hπ_cont hπ_pos hπ_int; infer_instance) ≤
          C * V x * Real.exp (-ρ * t) := by
  have : IsProbabilityMeasure (lebesgueDensityMeasure π) :=
    isProbabilityMeasure_lebesgueDensityMeasure hπ_cont hπ_pos hπ_int
  obtain ⟨hV_pi, C, hC, ρ, hρ, hdecay⟩ :=
    hdens.exists_exponential_fVariation_of_semigroup_drift hdiff hnonexp hπ_cont hπ_pos hπ_int
      hV_meas hV_ge1 hcpt hdrift
  obtain ⟨_c₀, _hc₀, _D₀, _hD₀, hV_drift⟩ := hdrift
  refine ⟨hV_pi, C, hC, ρ, hρ, fun x t ht ↦ ?_⟩
  have : IsProbabilityMeasure ((P x).map (X t)) := hdiff.isProbabilityMeasure_map_X t x
  have hV_map : Integrable V ((P x).map (X t)) :=
    (integrable_map_measure hV_meas.aestronglyMeasurable
      (hdiff.measurable_X t).aemeasurable).mpr (hV_drift t ht x).1
  rw [fVariationDist_eq_weightedTVDist hV_meas (fun y ↦ zero_le_one.trans (hV_ge1 y)) hV_map hV_pi]
  exact hdecay x t ht

private lemma closedBallEntryTime_mem_of_le_nonExplosive
    (hdiff : IsLocalDivFormDiffusion π a ℱ P X)
    (hnonexp : IsNonExplosiveProcess P (ballExplosionTime X))
    {R₀ t₀ : ℝ} (ht₀ : 0 ≤ t₀) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P x, closedBallEntryTime X R₀ ω ≤ ENNReal.ofReal t₀ →
      (closedBallEntryTime X R₀ ω).toReal ∈ Icc 0 t₀ ∧
        ‖X (closedBallEntryTime X R₀ ω).toReal ω‖ ≤ R₀ := by
  filter_upwards [hnonexp x, hdiff.continuousOn_preExplosion x] with ω hζ hcont hle
  have hτt₀ : (closedBallEntryTime X R₀ ω).toReal ≤ t₀ := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal ht₀] at htr
  set T₁ : ℝ := t₀ + 1
  have hc_norm : ContinuousOn (fun s ↦ ‖X s ω‖) (Icc 0 T₁) :=
    continuous_norm.comp_continuousOn (hcont T₁ (by linarith) (by simp [hζ]))
  let S : Set ℝ := {s ∈ Icc 0 T₁ | ‖X s ω‖ ≤ R₀}
  have hS_closed : IsClosed S := hc_norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hlt_T₁ : closedBallEntryTime X R₀ ω < ENNReal.ofReal T₁ :=
    hle.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (lt_add_one t₀))
  obtain ⟨s₀, hs₀_nn, hs₀_R, hs₀_lt⟩ : ∃ s₀ : ℝ, 0 ≤ s₀ ∧ ‖X s₀ ω‖ ≤ R₀ ∧ s₀ < T₁ := by
    rw [closedBallEntryTime_def] at hlt_T₁; by_contra! hall
    exact hlt_T₁.not_ge
      (le_iInf fun t ↦ le_iInf fun ht ↦ le_iInf fun hR ↦ ENNReal.ofReal_le_ofReal (hall t ht hR))
  have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
  have hcsInf_mem : sInf S ∈ S := hS_closed.csInf_mem ⟨s₀, ⟨hs₀_nn, hs₀_lt.le⟩, hs₀_R⟩ hS_bdd
  have hentry_eq : closedBallEntryTime X R₀ ω = ENNReal.ofReal (sInf S) := by
    rw [closedBallEntryTime_def]
    refine le_antisymm
      (iInf_le_of_le (sInf S) (iInf_le_of_le hcsInf_mem.1.1 (iInf_le_of_le hcsInf_mem.2 le_rfl)))
      (le_iInf fun t ↦ le_iInf fun ht ↦ le_iInf fun hR ↦ ENNReal.ofReal_le_ofReal ?_)
    by_cases htT₁ : t ≤ T₁
    · exact csInf_le hS_bdd ⟨⟨ht, htT₁⟩, hR⟩
    · exact (csInf_le hS_bdd ⟨⟨hs₀_nn, hs₀_lt.le⟩, hs₀_R⟩).trans
        (hs₀_lt.le.trans (not_le.mp htT₁).le)
  rw [hentry_eq, ENNReal.toReal_ofReal hcsInf_mem.1.1]
  exact ⟨⟨hcsInf_mem.1.1, by rwa [hentry_eq, ENNReal.toReal_ofReal hcsInf_mem.1.1] at hτt₀⟩,
    hcsInf_mem.2⟩

/-- **Uniform exponential total-variation ergodicity from uniform ball-entry probability**: if
every starting point `x` enters `Metric.closedBall 0 R₀` by time `t₀` with probability at least
`1 / 2`, then `(P x).map (X t)` converges to `lebesgueDensityMeasure π` at a uniform exponential
rate independent of `x`. -/
theorem HasReversibleTransitionDensity.exists_uniform_exponential_tvDist_of_entry_prob
    (hdiff : IsLocalDivFormDiffusion π a ℱ P X)
    (hnonexp : IsNonExplosiveProcess P (ballExplosionTime X))
    (hdens : HasReversibleTransitionDensity π P X tdens)
    (hπ_cont : Continuous π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    {R₀ t₀ : ℝ} (hR₀ : 0 < R₀) (ht₀ : 0 < t₀)
    (hentry : ∀ x,
      ENNReal.ofReal (1 / 2) ≤ P x {ω | closedBallEntryTime X R₀ ω ≤ ENNReal.ofReal t₀}) :
    ∃ C > 0, ∃ c > 0, ∀ x, ∀ t ≥ 0,
      weightedTVDist (fun _ ↦ 1) ((P x).map (X t)) (lebesgueDensityMeasure π) ≤
        C * Real.exp (-c * t) := by
  have hsm := (hdiff.nonExplosive_properties hnonexp).2.2.1
  set T₁ : ℝ := t₀ + 1
  have hT₁_pos : 0 < T₁ := by linarith
  set K_t : Set ℝ := Icc 1 T₁
  set B₀ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 R₀
  set B₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
  obtain ⟨hvol_pos, hvol_lt, hν_prob, _hν_B₁⟩ := uniformUnitBallMeasure_prob (d := d)
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := (volume B₁)⁻¹ • volume.restrict B₁
  have : IsProbabilityMeasure ν := hν_prob
  let Q : Set (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := K_t ×ˢ (B₀ ×ˢ B₁)
  have hQ_cpt : IsCompact Q :=
    isCompact_Icc.prod ((isCompact_closedBall 0 R₀).prod (isCompact_closedBall 0 1))
  have hQ_ne : Q.Nonempty :=
    ⟨(1, 0, 0), ⟨le_rfl, by linarith⟩, mem_closedBall_self hR₀.le, mem_closedBall_self zero_le_one⟩
  have hQ_sub : Q ⊆ Ioi (0 : ℝ) ×ˢ univ := fun q hq ↦ ⟨zero_lt_one.trans_le hq.1.1, trivial⟩
  obtain ⟨q₀, hq₀_mem, hq₀_min_raw⟩ := hQ_cpt.exists_isMinOn hQ_ne (hdens.1.mono hQ_sub)
  have hq₀_min := isMinOn_iff.mp hq₀_min_raw
  set m : ℝ := tdens q₀.1 q₀.2.1 q₀.2.2
  have hm_pos : 0 < m := hdens.2.1 q₀.1 (zero_lt_one.trans_le hq₀_mem.1.1) q₀.2.1 q₀.2.2
  set β₀ : ℝ := m * (volume B₁).toReal
  have hβ₀_pos : 0 < β₀ := mul_pos hm_pos (ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne)
  have hstep_min : ∀ {s : ℝ}, s ∈ K_t → ∀ {y : EuclideanSpace ℝ (Fin d)}, y ∈ B₀ →
      ∀ {A : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet A →
        ENNReal.ofReal β₀ * ν A ≤ P y (X s ⁻¹' A) := by
    intro s hs y hy A hA
    have hs_pos : 0 < s := zero_lt_one.trans_le hs.1
    have hk := hdens.kernel_apply_eq_setLIntegral hdiff.measurable_prob hdiff.measurable_X
      hs_pos y hA
    rw [diffusionTransitionKernel_of_nonneg hdiff.measurable_prob hdiff.measurable_X hs_pos.le,
      Measure.map_apply (hdiff.measurable_X s) hA] at hk
    rw [hk]
    have hνA : ENNReal.ofReal β₀ * ν A = ENNReal.ofReal m * volume (A ∩ B₁) := by
      dsimp only [β₀, ν, B₁] at hvol_pos hvol_lt ⊢
      rw [ENNReal.ofReal_mul hm_pos.le, ENNReal.ofReal_toReal hvol_lt.ne,
        smul_apply, Measure.restrict_apply hA, smul_eq_mul,
        mul_assoc, ← mul_assoc (volume _) _ _, ENNReal.mul_inv_cancel hvol_pos.ne' hvol_lt.ne,
        one_mul]
    rw [hνA]
    calc ENNReal.ofReal m * volume (A ∩ B₁)
        = ∫⁻ _z in A ∩ B₁, ENNReal.ofReal m ∂volume := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ z in A ∩ B₁, ENNReal.ofReal (tdens s y z) ∂volume :=
          setLIntegral_mono' (hA.inter measurableSet_closedBall) fun z hz ↦
            ENNReal.ofReal_le_ofReal (hq₀_min (s, y, z) ⟨hs, hy, hz.2⟩)
      _ ≤ ∫⁻ z in A, ENNReal.ofReal (tdens s y z) ∂volume :=
          lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) le_rfl
  set κ := diffusionTransitionKernel P X hdiff.measurable_prob hdiff.measurable_X
  set α : ℝ := (1 / 2) * β₀
  have hα_pos : 0 < α := mul_pos (by norm_num) hβ₀_pos
  have hmin_univ : IsSmallSetDoeblinMinorized (κ T₁) univ α ν := by
    refine isSmallSetDoeblinMinorized_iff.mpr ⟨hα_pos.le, hν_prob, fun x _hx A hA ↦ ?_⟩
    rw [diffusionTransitionKernel_of_nonneg hdiff.measurable_prob hdiff.measurable_X hT₁_pos.le,
      Measure.map_apply (hdiff.measurable_X T₁) hA]
    set E₀ : Set Ω := {ω : Ω | closedBallEntryTime X R₀ ω ≤ ENNReal.ofReal t₀}
    have hE₀_meas : MeasurableSet E₀ :=
      measurableSet_le (hdiff.measurable_entry hR₀) measurable_const
    have hsm_eq := hsm R₀ hR₀ t₀ ht₀.le T₁ (by linarith) x A hA
    have hae_min : ∀ᵐ ω ∂(P x).restrict E₀,
        ENNReal.ofReal β₀ * ν A ≤
          P (X (closedBallEntryTime X R₀ ω).toReal ω)
            (X (T₁ - (closedBallEntryTime X R₀ ω).toReal) ⁻¹' A) := by
      rw [ae_restrict_iff' hE₀_meas]
      filter_upwards [closedBallEntryTime_mem_of_le_nonExplosive hdiff hnonexp ht₀.le x]
        with ω hω hmem
      obtain ⟨⟨_hτ0, _hτt₀⟩, hnorm⟩ := hω hmem
      exact hstep_min ⟨by dsimp only [T₁]; linarith, by dsimp only [T₁]; linarith⟩
        (by rwa [mem_closedBall, dist_zero_right]) hA
    calc ENNReal.ofReal α * ν A
        = ENNReal.ofReal (1 / 2) * (ENNReal.ofReal β₀ * ν A) := by
          dsimp only [α]; rw [ENNReal.ofReal_mul (by norm_num), mul_assoc]
      _ ≤ P x E₀ * (ENNReal.ofReal β₀ * ν A) := mul_le_mul_of_nonneg_right (hentry x) bot_le
      _ = ∫⁻ _ω in E₀, (ENNReal.ofReal β₀ * ν A) ∂P x := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ ω in E₀, P (X (closedBallEntryTime X R₀ ω).toReal ω)
            (X (T₁ - (closedBallEntryTime X R₀ ω).toReal) ⁻¹' A) ∂P x := lintegral_mono_ae hae_min
      _ = P x (E₀ ∩ X T₁ ⁻¹' A) := hsm_eq.symm
      _ ≤ P x (X T₁ ⁻¹' A) := measure_mono inter_subset_right
  set R : ℝ := 2 * ((1 : ℝ) / 1) / (1 - Real.exp (-(1 : ℝ) * T₁)) + 1
  have hR_gt1 : 1 < R := by
    have hden : 0 < 1 - Real.exp (-(1 : ℝ) * T₁) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hq_pos : 0 < 2 * ((1 : ℝ) / 1) / (1 - Real.exp (-(1 : ℝ) * T₁)) :=
      div_pos (by norm_num) hden
    dsimp only [R]; linarith
  have hsub_univ : {y : EuclideanSpace ℝ (Fin d) | (1 : ℝ) ≤ R} = univ :=
    eq_univ_of_forall fun _y ↦ hR_gt1.le
  have hsemi := hdiff.isMarkovSemigroup_diffusionTransitionKernel hnonexp
  have hdrift_one : ∀ t ≥ 0, ∀ x,
      Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (κ t x) ∧
        ∫ _y, (1 : ℝ) ∂(κ t x) ≤ Real.exp (-(1 : ℝ) * t) * (1 : ℝ) + (1 : ℝ) / 1 := fun t ht x ↦ by
    have : IsMarkovKernel (κ t) := hsemi.isMarkovKernel ht
    refine ⟨integrable_const 1, ?_⟩
    rw [integral_const, smul_eq_mul, mul_one, Measure.real, measure_univ, ENNReal.toReal_one]
    linarith [Real.exp_pos (-(1 : ℝ) * t)]
  obtain ⟨π₀, _hπ₀_inv, hπ₀_uniq, _h1_int, _h1_le, C, hC, c, hc, hdecay⟩ :=
    existsUnique_invariant_exponential_ergodic_of_semigroup_drift_minorization hsemi
      (V := fun _ ↦ (1 : ℝ)) measurable_const (fun _y ↦ le_rfl)
      (δ := 1) (b := 1) (T := T₁) (R := R) (α := α)
      zero_lt_one zero_le_one hT₁_pos hα_pos (lt_add_one _) hdrift_one (hsub_univ.symm ▸ hmin_univ)
  rw [hπ₀_uniq (lebesgueDensityMeasure π)
    (isProbabilityMeasure_lebesgueDensityMeasure hπ_cont hπ_pos hπ_int)
    fun t ht ↦ hdens.invariant_lebesgueDensityMeasure hdiff hπ_cont hπ_pos hπ_int ht]
  refine ⟨C, hC, c, hc, fun x t ht ↦ ?_⟩
  simpa only [diffusionTransitionKernel_of_nonneg hdiff.measurable_prob hdiff.measurable_X ht,
    mul_one] using hdecay t ht x

section PolynomialMomentTailLowerBound

variable {E : Type*} [MeasurableSpace E]

private lemma indicator_moment_tail_lower_bound {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {V : E → ℝ}
    (hV_meas : Measurable V) (hV_ge1 : ∀ y, 1 ≤ V y)
    {β α_tail κ M : ℝ} (hβ_nn : 0 ≤ β) (hα1 : α_tail < 1) (hκ : 0 < κ)
    (hM : max 1 (κ / 2) ≤ M) (hμ_int : Integrable V μ) (hμ_le : ∫ y, V y ∂μ ≤ M)
    (hν_tail : ∀ u ≥ 1, κ * u ^ (-α_tail) ≤ ν.real {y | u < V y}) :
    ∃ g : E → ℝ, Measurable g ∧ (∀ y, |g y| ≤ (V y) ^ β) ∧
      Integrable g μ ∧ Integrable g ν ∧
      (κ / 2) * (2 * M / κ) ^ (-(α_tail - β) / (1 - α_tail)) ≤
        |∫ y, g y ∂μ - ∫ y, g y ∂ν| := by
  have h1α : 0 < 1 - α_tail := sub_pos.mpr hα1
  have hM_ge1 : 1 ≤ M := (le_max_left 1 (κ / 2)).trans hM
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  have hκM : κ / 2 ≤ M := (le_max_right 1 (κ / 2)).trans hM
  have h2Mκ_ge1 : 1 ≤ 2 * M / κ := (one_le_div hκ).mpr (by linarith)
  have h2Mκ_pos : 0 < 2 * M / κ := zero_lt_one.trans_le h2Mκ_ge1
  set u : ℝ := (2 * M / κ) ^ (1 / (1 - α_tail))
  have hu_ge1 : 1 ≤ u := Real.one_le_rpow h2Mκ_ge1 (div_nonneg zero_le_one h1α.le)
  have hu_pos : 0 < u := zero_lt_one.trans_le hu_ge1
  set A : Set E := {y : E | u < V y}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hV_meas
  let g : E → ℝ := A.indicator fun _ ↦ u ^ β
  have hg_meas : Measurable g := measurable_const.indicator hA
  have huβ_nn : 0 ≤ u ^ β := Real.rpow_nonneg hu_pos.le β
  have hg_le : ∀ y, |g y| ≤ (V y) ^ β := fun y ↦ by
    by_cases hy : y ∈ A
    · simp only [g, hy, indicator_of_mem, abs_of_nonneg huβ_nn]
      exact Real.rpow_le_rpow hu_pos.le hy.le hβ_nn
    · simp only [g, hy, not_false_eq_true, indicator_of_notMem, abs_zero]
      exact Real.rpow_nonneg (zero_le_one.trans (hV_ge1 y)) β
  have hg_μ : Integrable g μ := (integrable_const (u ^ β)).indicator hA
  have hg_ν : Integrable g ν := (integrable_const (u ^ β)).indicator hA
  have hν_int_g : κ * u ^ (β - α_tail) ≤ ∫ y, g y ∂ν := by
    have heq : ∫ y, g y ∂ν = u ^ β * ν.real A := by
      dsimp only [g]
      rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_comm]
    rw [heq, sub_eq_add_neg, Real.rpow_add hu_pos, ← mul_assoc, mul_comm κ (u ^ β), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hν_tail u hu_ge1) huβ_nn
  have hμ_A : μ.real A ≤ M / u := by
    refine (le_div_iff₀ hu_pos).mpr ?_
    calc μ.real A * u
        = ∫ _y in A, u ∂μ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ y in A, V y ∂μ :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top μ A))
            hμ_int.integrableOn hA fun y hy ↦ hy.le
      _ ≤ ∫ y, V y ∂μ :=
          setIntegral_le_integral hμ_int (Eventually.of_forall fun y ↦ zero_le_one.trans (hV_ge1 y))
      _ ≤ M := hμ_le
  have hu_pow_inv : u ^ (α_tail - 1) = κ / (2 * M) := by
    dsimp only [u]
    rw [← Real.rpow_mul h2Mκ_pos.le]
    have hexp : 1 / (1 - α_tail) * (α_tail - 1) = -1 := by field_simp [h1α.ne']; ring
    rw [hexp, Real.rpow_neg_one, inv_div]
  have hμ_int_g : ∫ y, g y ∂μ ≤ (κ / 2) * u ^ (β - α_tail) := by
    have heq : ∫ y, g y ∂μ = u ^ β * μ.real A := by
      dsimp only [g]
      rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_comm]
    rw [heq]
    calc u ^ β * μ.real A
        ≤ u ^ β * (M / u) := mul_le_mul_of_nonneg_left hμ_A huβ_nn
      _ = M * (u ^ β * u ^ (-(1 : ℝ))) := by
          rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
      _ = M * u ^ (β - 1) := by
          rw [← Real.rpow_add hu_pos, sub_eq_add_neg]
      _ = M * (u ^ (β - α_tail) * u ^ (α_tail - 1)) := by
          rw [← Real.rpow_add hu_pos]
          exact congrArg (fun r ↦ M * u ^ r) (by ring)
      _ = M * (u ^ (β - α_tail) * (κ / (2 * M))) := by rw [hu_pow_inv]
      _ = (κ / 2) * u ^ (β - α_tail) := by field_simp [hM_pos.ne']
  have hu_target : u ^ (β - α_tail) = (2 * M / κ) ^ (-(α_tail - β) / (1 - α_tail)) := by
    dsimp only [u]
    rw [← Real.rpow_mul h2Mκ_pos.le]
    exact congrArg (fun r ↦ (2 * M / κ) ^ r) (by ring)
  refine ⟨g, hg_meas, hg_le, hg_μ, hg_ν, ?_⟩
  rw [← hu_target, abs_sub_comm]
  exact (by linarith : (κ / 2) * u ^ (β - α_tail) ≤ ∫ y, g y ∂ν - ∫ y, g y ∂μ).trans
    (le_abs_self _)

/-- **Extended polynomial $f$-variation lower bound** (`ℝ≥0∞`, unconditional without `ν`-moment
finiteness): if `∫ V ∂μ ≤ M` and `ν.real {y | u < V y} ≥ κ * u ^ (-α_tail)` for `u ≥ 1`, then
`MeasureTheory.efVariationDist (fun y ↦ (V y) ^ β) μ ν` is bounded below by
`ENNReal.ofReal ((κ / 2) * (2 * M / κ) ^ (-(α_tail - β) / (1 - α_tail)))`. -/
theorem efVariationDist_ge_of_moment_and_tail {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {V : E → ℝ}
    (hV_meas : Measurable V) (hV_ge1 : ∀ y, 1 ≤ V y)
    {β α_tail κ M : ℝ} (hβ_nn : 0 ≤ β) (hα1 : α_tail < 1) (hκ : 0 < κ)
    (hM : max 1 (κ / 2) ≤ M) (hμ_int : Integrable V μ) (hμ_le : ∫ y, V y ∂μ ≤ M)
    (hν_tail : ∀ u ≥ 1, κ * u ^ (-α_tail) ≤ ν.real {y | u < V y}) :
    ENNReal.ofReal ((κ / 2) * (2 * M / κ) ^ (-(α_tail - β) / (1 - α_tail))) ≤
      MeasureTheory.efVariationDist (fun y ↦ (V y) ^ β) μ ν := by
  obtain ⟨g, hg_meas, hg_le, hg_μ, hg_ν, hlow⟩ :=
    indicator_moment_tail_lower_bound hV_meas hV_ge1 hβ_nn hα1 hκ hM hμ_int hμ_le hν_tail
  set σ : Measure E := μ ⊓ ν
  have : IsFiniteMeasure σ := isFiniteMeasure_of_le μ inf_le_left
  set P_pos : Measure E := μ - σ
  set N_neg : Measure E := ν - σ
  have hμ_eq : σ + P_pos = μ := add_comm σ P_pos ▸ Measure.sub_add_cancel_of_le inf_le_left
  have hν_eq : σ + N_neg = ν := add_comm σ N_neg ▸ Measure.sub_add_cancel_of_le inf_le_right
  have hg_σ : Integrable g σ := hg_μ.mono_measure inf_le_left
  have hg_P : Integrable g P_pos := hg_μ.mono_measure Measure.sub_le
  have hg_N : Integrable g N_neg := hg_ν.mono_measure Measure.sub_le
  have hdiff_eq : ∫ y, g y ∂μ - ∫ y, g y ∂ν =
      ∫ y, g y ∂(μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart -
        ∫ y, g y ∂(μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart := by
    rw [← sub_inf_eq_toJordanDecomposition_posPart,
      ← sub_inf_left_eq_toJordanDecomposition_negPart]
    change ∫ y, g y ∂μ - ∫ y, g y ∂ν = ∫ y, g y ∂P_pos - ∫ y, g y ∂N_neg
    rw [← hμ_eq, ← hν_eq, integral_add_measure hg_σ hg_P, integral_add_measure hg_σ hg_N]
    ring
  have hg_tv : Integrable g (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation :=
    MeasureTheory.integrable_totalVariation_toSignedMeasure_sub_of_integrable hg_μ hg_ν
  exact (ENNReal.ofReal_le_ofReal hlow).trans
    (hdiff_eq ▸ MeasureTheory.le_efVariationNorm hg_meas hg_le hg_tv)

private lemma integrable_rpow_of_integrable_ge_one {μ : Measure E} {V : E → ℝ}
    (hV_meas : Measurable V) (hV_ge1 : ∀ y, 1 ≤ V y) {β : ℝ} (hβ1 : β ≤ 1)
    (hμ_int : Integrable V μ) : Integrable (fun y ↦ (V y) ^ β) μ :=
  hμ_int.mono' (hV_meas.pow_const β).aestronglyMeasurable (Eventually.of_forall fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (hV_ge1 y)) β)]
    exact Real.rpow_le_self_of_one_le (hV_ge1 y) hβ1)

/-- **Polynomial `weightedTVDist` lower bound from linear moment control and heavy-tail lower
bound**: if `∫ V ∂μ ≤ M`, `ν.real {y | u < V y} ≥ κ * u ^ (-α_tail)` for `u ≥ 1`, and `(V ·) ^ β`
is integrable against `ν`, then `weightedTVDist (fun y ↦ (V y) ^ β) μ ν` is bounded below by
`(κ / 2) * (2 * M / κ) ^ (-(α_tail - β) / (1 - α_tail))`. -/
theorem weightedTVDist_ge_of_moment_and_tail {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {V : E → ℝ}
    (hV_meas : Measurable V) (hV_ge1 : ∀ y, 1 ≤ V y)
    {β α_tail κ M : ℝ} (hβ_nn : 0 ≤ β) (hβα : β < α_tail) (hα1 : α_tail < 1)
    (hκ : 0 < κ) (hM : max 1 (κ / 2) ≤ M)
    (hμ_int : Integrable V μ) (hμ_le : ∫ y, V y ∂μ ≤ M)
    (hν_tail : ∀ u ≥ 1, κ * u ^ (-α_tail) ≤ ν.real {y | u < V y})
    (hν_int : Integrable (fun y ↦ (V y) ^ β) ν) :
    (κ / 2) * (2 * M / κ) ^ (-(α_tail - β) / (1 - α_tail)) ≤
      weightedTVDist (fun y ↦ (V y) ^ β) μ ν := by
  have hμ_β := integrable_rpow_of_integrable_ge_one hV_meas hV_ge1 (hβα.trans hα1).le hμ_int
  obtain ⟨g, hg_meas, hg_le, _hg_μ, _hg_ν, hlow⟩ :=
    indicator_moment_tail_lower_bound hV_meas hV_ge1 hβ_nn hα1 hκ hM hμ_int hμ_le hν_tail
  exact hlow.trans (abs_integral_sub_le_weightedTVDist hμ_β hν_int hg_meas hg_le)

/-- **Polynomial `MeasureTheory.fVariationDist` lower bound from linear moment control and
heavy-tail lower bound**. -/
theorem fVariationDist_ge_of_moment_and_tail {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {V : E → ℝ}
    (hV_meas : Measurable V) (hV_ge1 : ∀ y, 1 ≤ V y)
    {β α_tail κ M : ℝ} (hβ_nn : 0 ≤ β) (hβα : β < α_tail) (hα1 : α_tail < 1)
    (hκ : 0 < κ) (hM : max 1 (κ / 2) ≤ M)
    (hμ_int : Integrable V μ) (hμ_le : ∫ y, V y ∂μ ≤ M)
    (hν_tail : ∀ u ≥ 1, κ * u ^ (-α_tail) ≤ ν.real {y | u < V y})
    (hν_int : Integrable (fun y ↦ (V y) ^ β) ν) :
    (κ / 2) * (2 * M / κ) ^ (-(α_tail - β) / (1 - α_tail)) ≤
      MeasureTheory.fVariationDist (fun y ↦ (V y) ^ β) μ ν := by
  have hμ_β := integrable_rpow_of_integrable_ge_one hV_meas hV_ge1 (hβα.trans hα1).le hμ_int
  rw [fVariationDist_eq_weightedTVDist (hV_meas.pow_const β)
    (fun y ↦ Real.rpow_nonneg (zero_le_one.trans (hV_ge1 y)) β) hμ_β hν_int]
  exact weightedTVDist_ge_of_moment_and_tail hV_meas hV_ge1 hβ_nn hβα hα1 hκ hM hμ_int hμ_le
    hν_tail hν_int

end PolynomialMomentTailLowerBound

end ExponentialAndLowerBounds

/-! ### 4. Hypothesis-Sharpness Counterexamples (under standard Lean axioms) -/

section SharpnessCounterexamples

/-- **Zero-diffusivity sharpness**: the deterministic contracting flow `X t ω = e^{-t} • ω` under
`P x = Measure.dirac x` on `EuclideanSpace ℝ (Fin 1)` admits no pre-explosion Lebesgue transition
density `HasPreExplosionTransitionDensity` with respect to the Gaussian weight
`x ↦ exp (-‖x‖ ^ 2 / 2)`. -/
theorem no_preExplosionTransitionDensity_of_zero_diffusivity :
    ¬ ∃ tdens : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ,
      HasPreExplosionTransitionDensity
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-‖x‖ ^ 2 / 2))
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ Measure.dirac x)
        (fun (t : ℝ) (ω : EuclideanSpace ℝ (Fin 1)) ↦ Real.exp (-t) • ω)
        tdens := by
  rintro ⟨tdens, hdens⟩
  let z₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
  let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball z₁ 1
  have h0_notMem : (0 : EuclideanSpace ℝ (Fin 1)) ∉ B := by
    rw [mem_ball, dist_zero_left]; have hz : ‖z₁‖ = 2 := by simp [z₁]
    linarith
  have hrep := hdens.2.2.1 1 zero_lt_one 0 (B.indicator 1)
    (measurable_const.indicator measurableSet_ball)
  have hlhs_zero : ∫⁻ ω in {ω : EuclideanSpace ℝ (Fin 1) |
      ENNReal.ofReal 1 <
        ballExplosionTime (fun (t : ℝ) (w : EuclideanSpace ℝ (Fin 1)) ↦ Real.exp (-t) • w) ω},
      B.indicator (1 : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞) (Real.exp (-1) • ω)
        ∂Measure.dirac 0 = 0 := by
    refine nonpos_iff_eq_zero.mp ((setLIntegral_le_lintegral _ _).trans_eq ?_)
    rw [lintegral_dirac, smul_zero, indicator_of_notMem h0_notMem]
  have hcont_y : Continuous (fun y ↦ tdens 1 0 y) :=
    continuousOn_univ.mp (hdens.1.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      fun _y _hy ↦ ⟨zero_lt_one, trivial⟩)
  have hrhs_eq : ∫⁻ y, B.indicator (1 : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞) y *
      ENNReal.ofReal (tdens 1 0 y) ∂volume =
      ∫⁻ y in B, ENNReal.ofReal (tdens 1 0 y) ∂volume := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ B <;> simp [B, hy]
  have hrhs_pos : 0 < ∫⁻ y in B, ENNReal.ofReal (tdens 1 0 y) ∂volume := by
    rw [lintegral_pos_iff_support hcont_y.measurable.ennreal_ofReal]
    have hsupp : Function.support (fun y ↦ ENNReal.ofReal (tdens 1 0 y)) = univ :=
      eq_univ_iff_forall.mpr fun y ↦
        Function.mem_support.mpr (ENNReal.ofReal_pos.mpr (hdens.2.1 1 zero_lt_one 0 y)).ne'
    rw [hsupp, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact Metric.measure_ball_pos volume z₁ zero_lt_one
  exact hrhs_pos.ne' (hrhs_eq.symm.trans (hrep.symm.trans hlhs_zero))

/-- **One-dimensional heat kernel** $(4 \pi t)^{-1/2} \exp(-\|x - y\|^2 / (4 t))$ on
`EuclideanSpace ℝ (Fin 1)`. -/
def heatKernel1D (t : ℝ) (x y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (4 * t))

/-- Definitional unfolding of `ProbabilityTheory.heatKernel1D`. -/
theorem heatKernel1D_def (t : ℝ) (x y : EuclideanSpace ℝ (Fin 1)) :
    heatKernel1D t x y =
      (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (4 * t)) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.heatKernel1D`. -/
@[simp, grind =]
theorem heatKernel1D_apply (t : ℝ) (x y : EuclideanSpace ℝ (Fin 1)) :
    heatKernel1D t x y =
      (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (4 * t)) := rfl

/-- In positive dimension `0 < d`, the flat constant density `1` is not integrable with respect to
Lebesgue `volume` on `EuclideanSpace ℝ (Fin d)`. -/
theorem not_integrable_const_one_euclideanSpace {d : ℕ} (hd : 0 < d) :
    ¬ Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ by have hnorm := congrArg norm h; simp at hnorm⟩
  rw [integrable_const_iff]; push Not
  exact ⟨one_ne_zero, fun _hfin ↦
    (measure_lt_top (volume : Measure (EuclideanSpace ℝ (Fin d))) univ).ne
      (measure_univ_of_isAddLeftInvariant volume)⟩

/-- On `EuclideanSpace ℝ (Fin 1)`, the flat constant density `1` is not Lebesgue integrable. -/
theorem not_integrable_const_one_fin1 :
    ¬ Integrable (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) volume :=
  not_integrable_const_one_euclideanSpace zero_lt_one

/-- **Non-existence of an invariant probability measure under the flat-density 1D heat kernel**:
any process `(P, X)` on `EuclideanSpace ℝ (Fin 1)` having `heatKernel1D` as reversible transition
density with respect to flat weight `1` admits no invariant probability measure. -/
theorem no_invariant_probability_of_heatKernel_flat_density
    {Ω : Type*} [MeasurableSpace Ω] {P : EuclideanSpace ℝ (Fin 1) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin 1)}
    (hP_meas : ∀ {A : Set Ω}, MeasurableSet A → Measurable (fun x ↦ P x A))
    (hX_meas : ∀ t : ℝ, Measurable (X t))
    (hdens : HasReversibleTransitionDensity (fun _ ↦ 1) P X heatKernel1D) :
    ¬ ∃ μ : Measure (EuclideanSpace ℝ (Fin 1)), IsProbabilityMeasure μ ∧
        ∀ t > 0, (diffusionTransitionKernel P X hP_meas hX_meas t).Invariant μ := by
  rintro ⟨μ, hμ_prob, hinv⟩
  have : IsProbabilityMeasure μ := hμ_prob
  have hball_zero : ∀ n : ℕ,
      μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) ((n : ℝ) + 1)) = 0 := fun n ↦ by
    set B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 ((n : ℝ) + 1)
    have hB : MeasurableSet B := measurableSet_closedBall
    have hvol_lt : volume B < ∞ := measure_closedBall_lt_top
    have hle_t : ∀ t : ℝ, 0 < t →
        μ B ≤ ENNReal.ofReal ((4 * Real.pi * t) ^ (-(1 : ℝ) / 2)) * volume B := fun t ht ↦ by
      have hμB_eq : μ B = ∫⁻ x, diffusionTransitionKernel P X hP_meas hX_meas t x B ∂μ :=
        (congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin 1)) ↦ ν B) (hinv t ht).def.symm).trans
          (Measure.bind_apply hB (diffusionTransitionKernel P X hP_meas hX_meas t).aemeasurable)
      rw [hμB_eq]
      have hpt : ∀ x, diffusionTransitionKernel P X hP_meas hX_meas t x B ≤
          ENNReal.ofReal ((4 * Real.pi * t) ^ (-(1 : ℝ) / 2)) * volume B := fun x ↦ by
        rw [hdens.kernel_apply_eq_setLIntegral hP_meas hX_meas ht x hB]
        refine (setLIntegral_mono' hB fun y _hy ↦ ENNReal.ofReal_le_ofReal ?_).trans_eq
          (setLIntegral_const B _)
        rw [heatKernel1D_apply]
        have hexp_le : Real.exp (-‖x - y‖ ^ 2 / (4 * t)) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        exact (mul_le_mul_of_nonneg_left hexp_le
          (Real.rpow_nonneg (by positivity) _)).trans_eq (mul_one _)
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_const, measure_univ, mul_one]
    have htend_rpow : Tendsto (fun t : ℝ ↦ (4 * Real.pi * t) ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun t : ℝ ↦ 4 * Real.pi * t) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity) tendsto_id
      refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlin).congr fun t ↦ ?_
      dsimp only [Function.comp_apply]; congr 1; ring
    have htend_enn : Tendsto
        (fun t : ℝ ↦ ENNReal.ofReal ((4 * Real.pi * t) ^ (-(1 : ℝ) / 2)) * volume B) atTop (𝓝 0) :=
      by simpa only [ENNReal.ofReal_zero, zero_mul] using
        ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal htend_rpow) (Or.inr hvol_lt.ne)
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto htend_enn ((eventually_gt_atTop (0 : ℝ)).mono hle_t))
  have huniv_eq : (⋃ n : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) ((n : ℝ) + 1)) =
      univ := eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    exact mem_iUnion.mpr ⟨n, by rw [mem_closedBall, dist_zero_right]; linarith⟩
  have huniv_zero : μ univ = 0 := huniv_eq ▸ measure_iUnion_null_iff.mpr hball_zero
  exact one_ne_zero (measure_univ.symm.trans huniv_zero)

end SharpnessCounterexamples

end ProbabilityTheory

end
