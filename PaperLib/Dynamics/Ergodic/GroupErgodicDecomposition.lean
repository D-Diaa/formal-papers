module

public import PaperLib.Dynamics.Ergodic.LindenstraussMaximal
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.GroupTheory.Amenable.Abelian

import PaperLib.Dynamics.Ergodic.LindenstraussErgodic
import PaperLib.Dynamics.Homogeneous.QuotientMeasure
import PaperLib.MeasureTheory.Group.FolnerExistence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Oxtoby Ergodic Decomposition and Koopman Eigenvalue Transfer for Group Actions

This module establishes **Oxtoby's Ergodic Decomposition Theorem** for continuous Borel actions of
locally compact Hausdorff groups admitting a compact left Følner sequence (in particular any
$\sigma$-compact locally compact amenable or abelian group) on a compact metrizable Borel space
`X`, and deduces the **Choquet–Koopman Eigenvalue Transfer Theorem** under standard Lean axioms:

1. **Oxtoby generic points and empirical limit measures**:
   - `MeasureTheory.IsOxtobyGenericPt`: convergence of orbital Følner averages `folnerAverage` on
     all `f : C(X, ℝ)`, Borel measurability (`measurableSet_isOxtobyGenericPt`) via countable dense
     uniform approximation in `C(X, ℝ)`, and full measure (`ae_isOxtobyGenericPt`) along tempered
     compact left Følner sequences.
   - `MeasureTheory.oxtobyMeasure`: Riesz–Markov–Kakutani empirical probability measure on `X`,
     with unconditional probability normalization (`instIsProbabilityMeasureOxtobyMeasure`),
     convergence and uniqueness on `C(X, ℝ)` (`tendsto_folnerAverage_integral_oxtobyMeasure`,
     `oxtobyMeasure_eq_of_tendsto_folnerAverage`), `G`-invariance
     (`smulInvariantMeasure_oxtobyMeasure`), and Borel measurability on measurable sets and
     nonnegative measurable integrands (`measurable_oxtobyMeasure_apply`,
     `measurable_lintegral_oxtobyMeasure`).
2. **Disintegration and almost-everywhere ergodicity**:
   - `MeasureTheory.ergodicDecompComponent`: unconditionally `G`-invariant probability kernel
     agreeing with `oxtobyMeasure` on generic points, satisfying the Lebesgue and Bochner
     barycenter disintegration identities (`lintegral_ergodicDecompComponent`,
     `integral_ergodicDecompComponent`) and almost-everywhere ergodicity
     (`ae_ergodicSMul_ergodicDecompComponent`), together with untempered Følner and amenable
     existential corollaries (`exists_ergodicDecomp_of_isCompactLeftFolnerSeq`,
     `exists_ergodicDecomp_of_amenable`).
3. **Choquet–Koopman eigenvalue transfer**:
   - `MeasureTheory.exists_ergodic_eigenfunction_of_isCompactLeftFolnerSeq` and
     `MeasureTheory.exists_ergodic_eigenfunction_of_invariant_eigenfunction`: transfer of any
     nonzero `Lp ℂ 2 μ` Koopman eigenfunction for a unitary character `χ : PontryaginDual G` from
     an invariant probability measure `μ` to an ergodic invariant probability measure `ν`.
4. **Non-vacuity and sharpness witness**:
   - `MeasureTheory.exists_nonergodic_distinct_ergodicDecompComponent_witness`: explicit
     non-ergodic `Multiplicative ℤ`-invariant probability measure on `Bool` decomposing into
     distinct ergodic Dirac components.

## Main declarations

- `MeasureTheory.IsOxtobyGenericPt`, `MeasureTheory.isOxtobyGenericPt_def`,
  `MeasureTheory.isOxtobyGenericPt_iff`, `MeasureTheory.measurableSet_isOxtobyGenericPt`,
  `MeasureTheory.ae_isOxtobyGenericPt`.
- `MeasureTheory.oxtobyMeasure`, `MeasureTheory.instIsProbabilityMeasureOxtobyMeasure`,
  `MeasureTheory.tendsto_folnerAverage_integral_oxtobyMeasure`,
  `MeasureTheory.oxtobyMeasure_eq_of_tendsto_folnerAverage`,
  `MeasureTheory.smulInvariantMeasure_oxtobyMeasure`,
  `MeasureTheory.measurable_oxtobyMeasure_apply`,
  `MeasureTheory.measurable_lintegral_oxtobyMeasure`.
- `MeasureTheory.ergodicDecompComponent`,
  `MeasureTheory.instIsProbabilityMeasureErgodicDecompComponent`,
  `MeasureTheory.smulInvariantMeasure_ergodicDecompComponent`,
  `MeasureTheory.lintegral_ergodicDecompComponent`,
  `MeasureTheory.integral_ergodicDecompComponent`,
  `MeasureTheory.ae_ergodicSMul_ergodicDecompComponent`,
  `MeasureTheory.exists_ergodicDecomp_of_isCompactLeftFolnerSeq`,
  `MeasureTheory.exists_ergodicDecomp_of_amenable`.
- `MeasureTheory.exists_ergodic_eigenfunction_of_isCompactLeftFolnerSeq`,
  `MeasureTheory.exists_ergodic_eigenfunction_of_invariant_eigenfunction`,
  `MeasureTheory.exists_nonergodic_distinct_ergodicDecompComponent_witness`.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology symmDiff

namespace MeasureTheory

/-! ### 1. Oxtoby generic points and empirical limit measures -/

section GenericPt

variable {G X : Type*} [MeasurableSpace G] [TopologicalSpace X] [SMul G X]

/-- A point `x : X` is **Oxtoby generic** along `F : ℕ → Set G` with respect to `m : Measure G` if
for every continuous observable `f : C(X, ℝ)` the Følner orbital averages
`folnerAverage m (F n) f x` converge in `ℝ` as `n → ∞`. -/
def IsOxtobyGenericPt (m : Measure G) (F : ℕ → Set G) (x : X) : Prop :=
  ∀ f : C(X, ℝ), ∃ c : ℝ, Tendsto (fun n ↦ folnerAverage m (F n) f x) atTop (𝓝 c)

/-- Definitional unfolding of `MeasureTheory.IsOxtobyGenericPt`. -/
theorem isOxtobyGenericPt_def (m : Measure G) (F : ℕ → Set G) (x : X) :
    IsOxtobyGenericPt m F x =
      ∀ f : C(X, ℝ), ∃ c : ℝ, Tendsto (fun n ↦ folnerAverage m (F n) f x) atTop (𝓝 c) := by
  rw [IsOxtobyGenericPt]

/-- Logical characterization of `MeasureTheory.IsOxtobyGenericPt`. -/
@[simp, grind =]
theorem isOxtobyGenericPt_iff (m : Measure G) (F : ℕ → Set G) (x : X) :
    IsOxtobyGenericPt m F x ↔
      ∀ f : C(X, ℝ), ∃ c : ℝ, Tendsto (fun n ↦ folnerAverage m (F n) f x) atTop (𝓝 c) := by
  rw [IsOxtobyGenericPt]

end GenericPt

section Definitions

variable {G X : Type*} [MeasurableSpace G] [TopologicalSpace X] [MeasurableSpace X] [SMul G X]

/-- The **Oxtoby empirical measure** at `x : X` along `F : ℕ → Set G`: a probability measure `ν`
whose integral represents `lim_{n → ∞} folnerAverage m (F n) f x` for all `f : C(X, ℝ)` when such
a probability measure exists, and `Measure.dirac x` otherwise. -/
noncomputable def oxtobyMeasure (m : Measure G) (F : ℕ → Set G) (x : X) : Measure X := by
  classical
  exact if h : ∃ ν : Measure X, IsProbabilityMeasure ν ∧
      ∀ f : C(X, ℝ), Tendsto (fun n ↦ folnerAverage m (F n) f x) atTop (𝓝 (∫ y, f y ∂ν))
    then h.choose else Measure.dirac x

/-- Outside `{x | IsOxtobyGenericPt m F x}`, `oxtobyMeasure m F x` defaults to `Measure.dirac x`. -/
theorem oxtobyMeasure_of_not_isOxtobyGenericPt {m : Measure G} {F : ℕ → Set G} {x : X}
    (hx : ¬ IsOxtobyGenericPt m F x) : oxtobyMeasure m F x = Measure.dirac x := by
  classical
  have hnot : ¬ ∃ ν : Measure X, IsProbabilityMeasure ν ∧
      ∀ f : C(X, ℝ), Tendsto (fun n ↦ folnerAverage m (F n) f x) atTop (𝓝 (∫ y, f y ∂ν)) :=
    fun ⟨ν, _, hν⟩ ↦ hx fun f ↦ ⟨∫ y, f y ∂ν, hν f⟩
  rw [oxtobyMeasure]
  exact dite_eq_right_iff.mpr fun h ↦ (hnot h).elim

/-- Every `oxtobyMeasure m F x` is unconditionally a probability measure. -/
instance instIsProbabilityMeasureOxtobyMeasure (m : Measure G) (F : ℕ → Set G) (x : X) :
    IsProbabilityMeasure (oxtobyMeasure m F x) := by
  classical
  rw [oxtobyMeasure]
  split_ifs with h
  · exact h.choose_spec.1
  · infer_instance

/-- The **Oxtoby ergodic decomposition component** of `μ : Measure X` at `ω : X`: equals
`oxtobyMeasure m F ω` when `IsOxtobyGenericPt m F ω` holds, and `μ` otherwise. -/
noncomputable def ergodicDecompComponent (m : Measure G) (F : ℕ → Set G) (μ : Measure X)
    (ω : X) : Measure X := by
  classical
  exact if IsOxtobyGenericPt m F ω then oxtobyMeasure m F ω else μ

/-- At an Oxtoby generic point `ω`, `ergodicDecompComponent m F μ ω` equals
`oxtobyMeasure m F ω`. -/
theorem ergodicDecompComponent_of_isOxtobyGenericPt {m : Measure G} {F : ℕ → Set G}
    {μ : Measure X} {ω : X} (hω : IsOxtobyGenericPt m F ω) :
    ergodicDecompComponent m F μ ω = oxtobyMeasure m F ω := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ (h hω).elim

/-- Outside the Oxtoby generic locus, `ergodicDecompComponent m F μ ω` equals `μ`. -/
theorem ergodicDecompComponent_of_not_isOxtobyGenericPt {m : Measure G} {F : ℕ → Set G}
    {μ : Measure X} {ω : X} (hω : ¬ IsOxtobyGenericPt m F ω) :
    ergodicDecompComponent m F μ ω = μ := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ (hω h).elim

/-- Every `ergodicDecompComponent m F μ ω` of a probability measure `μ` is unconditionally a
probability measure. -/
instance instIsProbabilityMeasureErgodicDecompComponent (m : Measure G) (F : ℕ → Set G)
    (μ : Measure X) [IsProbabilityMeasure μ] (ω : X) :
    IsProbabilityMeasure (ergodicDecompComponent m F μ ω) := by
  classical
  dsimp only [ergodicDecompComponent]
  split_ifs <;> infer_instance

end Definitions

/-! ### 2. Measurability, Riesz representation, and invariance of empirical measures -/

section ClosedApprox

private lemma continuousMap_abs_apply_le_norm {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : C(X, ℝ)) (x : X) : |f x| ≤ ‖f‖ := by
  simpa [Real.dist_eq, ContinuousMap.coe_zero, Pi.zero_apply] using
    (ContinuousMap.dist_apply_le_dist (f := f) (g := 0) x)

private lemma measure_ext_of_forall_integral_continuousMap {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] {ν₁ ν₂ : Measure X}
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h : ∀ f : C(X, ℝ), ∫ y, f y ∂ν₁ = ∫ y, f y ∂ν₂) : ν₁ = ν₂ :=
  Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ h f.toContinuousMap

/-- Any Borel probability measure `ν` on `X` whose integrals represent the Følner limits at `x`
coincides with `oxtobyMeasure m F x`. -/
theorem oxtobyMeasure_eq_of_tendsto_folnerAverage {G X : Type*} [MeasurableSpace G]
    [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    [SMul G X] {m : Measure G} {F : ℕ → Set G} {x : X} {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : ∀ f : C(X, ℝ), Tendsto (fun n ↦ folnerAverage m (F n) f x) atTop (𝓝 (∫ y, f y ∂ν))) :
    oxtobyMeasure m F x = ν := by
  classical
  have hex : ∃ μ₀ : Measure X, IsProbabilityMeasure μ₀ ∧
      ∀ f : C(X, ℝ), Tendsto (fun n ↦ folnerAverage m (F n) f x) atTop (𝓝 (∫ y, f y ∂μ₀)) :=
    ⟨ν, inferInstance, hν⟩
  have hdef : oxtobyMeasure m F x = hex.choose := by
    dsimp only [oxtobyMeasure]; split_ifs; rfl
  have := hex.choose_spec.1
  rw [hdef]
  exact measure_ext_of_forall_integral_continuousMap fun f ↦
    tendsto_nhds_unique (hex.choose_spec.2 f) (hν f)

private lemma exists_seq_continuousMap_tendsto_indicator_metric {X : Type*} [MetricSpace X]
    {K : Set X} (hK : IsClosed K) (hKne : K.Nonempty) :
    ∃ ψ : ℕ → C(X, ℝ), (∀ n x, 0 ≤ ψ n x ∧ ψ n x ≤ 1) ∧
      ∀ x, Tendsto (fun n ↦ ψ n x) atTop (𝓝 (K.indicator (1 : X → ℝ) x)) := by
  let ψ : ℕ → C(X, ℝ) := fun n ↦
    ⟨fun x ↦ max 0 (1 - ((n : ℝ) + 1) * Metric.infDist x K),
      continuous_const.max (continuous_const.sub
        (continuous_const.mul (Metric.continuous_infDist_pt K)))⟩
  refine ⟨ψ, fun n x ↦ ⟨le_max_left _ _, max_le zero_le_one ?_⟩, fun x ↦ ?_⟩
  · have hnn : 0 ≤ ((n : ℝ) + 1) * Metric.infDist x K :=
      mul_nonneg (by positivity) Metric.infDist_nonneg
    linarith
  · by_cases hx : x ∈ K
    · have hd : Metric.infDist x K = 0 := (hK.mem_iff_infDist_zero hKne).mp hx
      have heq : (fun n ↦ ψ n x) = fun _ ↦ (1 : ℝ) := funext fun n ↦ by simp [ψ, hd]
      rw [heq, Set.indicator_of_mem hx, Pi.one_apply]; exact tendsto_const_nhds
    · have hd_ne : Metric.infDist x K ≠ 0 := fun h0 ↦ hx ((hK.mem_iff_infDist_zero hKne).mpr h0)
      have hd_pos : 0 < Metric.infDist x K := lt_of_le_of_ne Metric.infDist_nonneg hd_ne.symm
      rw [Set.indicator_of_notMem hx]
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x K)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hn' : 1 / Metric.infDist x K < (n : ℝ) + 1 :=
        hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
      have hgt : 1 < ((n : ℝ) + 1) * Metric.infDist x K := (div_lt_iff₀ hd_pos).mp hn'
      exact max_eq_left (by linarith)

private lemma exists_seq_continuousMap_tendsto_indicator {X : Type*} [TopologicalSpace X]
    [MetrizableSpace X] {K : Set X} (hK : IsClosed K) (hKne : K.Nonempty) :
    ∃ ψ : ℕ → C(X, ℝ), (∀ n x, 0 ≤ ψ n x ∧ ψ n x ≤ 1) ∧
      ∀ x, Tendsto (fun n ↦ ψ n x) atTop (𝓝 (K.indicator (1 : X → ℝ) x)) :=
  @exists_seq_continuousMap_tendsto_indicator_metric X (TopologicalSpace.metrizableSpaceMetric X)
    K hK hKne

private lemma tendsto_integral_seq_indicator {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {K : Set X} (hK : IsClosed K) {ψ : ℕ → C(X, ℝ)}
    (hb : ∀ n x, 0 ≤ ψ n x ∧ ψ n x ≤ 1)
    (ht : ∀ x, Tendsto (fun n ↦ ψ n x) atTop (𝓝 (K.indicator (1 : X → ℝ) x)))
    (ν : Measure X) [IsFiniteMeasure ν] :
    Tendsto (fun n ↦ ∫ y, ψ n y ∂ν) atTop (𝓝 (ν K).toReal) := by
  rw [show (ν K).toReal = ∫ y, K.indicator (1 : X → ℝ) y ∂ν from
    (integral_indicator_one hK.measurableSet).symm]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (ψ n).continuous.measurable.aestronglyMeasurable) (integrable_const 1)
    (fun n ↦ Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb n y).1]; exact (hb n y).2)
    (Filter.Eventually.of_forall ht)

private lemma measurable_apply_of_forall_continuousMap {X : Type*} [TopologicalSpace X]
    [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] {ν : X → Measure X}
    (hprob : ∀ ω, IsProbabilityMeasure (ν ω))
    (hcont : ∀ f : C(X, ℝ), Measurable (fun ω ↦ ∫ y, f y ∂(ν ω)))
    {s : Set X} (hs : MeasurableSet s) :
    Measurable (fun ω ↦ ν ω s) := by
  have hclosed : ∀ K : Set X, IsClosed K → Measurable (fun ω ↦ ν ω K) := fun K hK ↦ by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp only [measure_empty]; exact measurable_const
    · obtain ⟨ψ, hb, ht⟩ := exists_seq_continuousMap_tendsto_indicator hK hKne
      have hconv : ∀ ω, Tendsto (fun n ↦ ∫ y, ψ n y ∂(ν ω)) atTop (𝓝 (ν ω K).toReal) := fun ω ↦ by
        have := hprob ω; exact tendsto_integral_seq_indicator hK hb ht (ν ω)
      have hm_real : Measurable (fun ω ↦ (ν ω K).toReal) :=
        measurable_of_tendsto_metrizable (fun n ↦ hcont (ψ n)) (tendsto_pi_nhds.mpr hconv)
      have heq : (fun ω ↦ ν ω K) = fun ω ↦ ENNReal.ofReal (ν ω K).toReal := funext fun ω ↦ by
        have := hprob ω; exact (ENNReal.ofReal_toReal (measure_ne_top (ν ω) K)).symm
      rw [heq]; exact ENNReal.measurable_ofReal.comp hm_real
  have hborel : ‹MeasurableSpace X› = MeasurableSpace.generateFrom {K : Set X | IsClosed K} :=
    BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed
  refine MeasurableSpace.induction_on_inter hborel isPiSystem_isClosed
    (by simp only [measure_empty]; exact measurable_const) hclosed ?_ ?_ s hs
  · intro t htm iht
    have heq : (fun ω ↦ ν ω tᶜ) = fun ω ↦ 1 - ν ω t := funext fun ω ↦ by
      have := hprob ω; exact prob_compl_eq_one_sub htm
    rw [heq]; exact measurable_const.sub iht
  · intro f hdisj hfm ihf
    have heq : (fun ω ↦ ν ω (⋃ i, f i)) = fun ω ↦ ∑' i, ν ω (f i) :=
      funext fun ω ↦ measure_iUnion hdisj hfm
    rw [heq]; exact Measurable.tsum ihf

private lemma measurable_lintegral_of_forall_measurableSet {X : Type*} [MeasurableSpace X]
    {ν : X → Measure X} (hmeas : ∀ s : Set X, MeasurableSet s → Measurable (fun ω ↦ ν ω s))
    {φ : X → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable (fun ω ↦ ∫⁻ y, φ y ∂(ν ω)) := by
  refine Measurable.ennreal_induction ?_ ?_ ?_ hφ
  · intro c s hs
    have heq : (fun ω ↦ ∫⁻ y, s.indicator (fun _ ↦ c) y ∂(ν ω)) = fun ω ↦ c * ν ω s :=
      funext fun ω ↦ lintegral_indicator_const hs c
    rw [heq]; exact measurable_const.mul (hmeas s hs)
  · intro f₁ f₂ _ hf₁ _ ih₁ ih₂
    have heq : (fun ω ↦ ∫⁻ y, (f₁ + f₂) y ∂(ν ω)) =
        fun ω ↦ (∫⁻ y, f₁ y ∂(ν ω)) + ∫⁻ y, f₂ y ∂(ν ω) :=
      funext fun ω ↦ lintegral_add_left hf₁ f₂
    rw [heq]; exact ih₁.add ih₂
  · intro f hfm hmono ih
    have heq : (fun ω ↦ ∫⁻ y, (⨆ n, f n y) ∂(ν ω)) = fun ω ↦ ⨆ n, ∫⁻ y, f n y ∂(ν ω) :=
      funext fun ω ↦ lintegral_iSup hfm hmono
    rw [heq]; exact Measurable.iSup ih

end ClosedApprox

section OrbitAverages

variable {G X : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [SMul G X] [ContinuousSMul G X]

private lemma continuous_folnerAverage_continuousMap [CompactSpace X] [MetrizableSpace X]
    (m : Measure G) [IsFiniteMeasureOnCompacts m] {F : Set G} (hFc : IsCompact F) (f : C(X, ℝ)) :
    Continuous (fun x : X ↦ folnerAverage m F f x) := by
  have : IsFiniteMeasure (m.restrict F) := ⟨by simpa using hFc.measure_lt_top⟩
  refine SeqContinuous.continuous fun u x₀ hu ↦ tendsto_const_nhds.mul ?_
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun _ ↦ (f.continuous.comp (continuous_id.smul
      continuous_const)).measurable.aestronglyMeasurable) (integrable_const ‖f‖)
    (fun k ↦ Filter.Eventually.of_forall fun g ↦ by
      simpa [Real.norm_eq_abs] using continuousMap_abs_apply_le_norm f (g • u k))
    (Filter.Eventually.of_forall fun g ↦
      f.continuous.tendsto (g • x₀) |>.comp ((continuous_const_smul g).tendsto x₀ |>.comp hu))

private lemma integrableOn_orbit_continuousMap [T2Space G] (m : Measure G)
    [IsFiniteMeasureOnCompacts m] {F : Set G} (hFc : IsCompact F) (f : C(X, ℝ)) (x : X) :
    IntegrableOn (fun g : G ↦ f (g • x)) F m :=
  (f.continuous.comp (continuous_id.smul continuous_const)).continuousOn.integrableOn_compact hFc

variable [T2Space G] [CompactSpace X]

private lemma abs_folnerAverage_continuousMap_le (m : Measure G) [IsFiniteMeasureOnCompacts m]
    {F : Set G} (hFc : IsCompact F) (hFpos : 0 < m F) (f : C(X, ℝ)) (x : X) :
    |folnerAverage m F f x| ≤ ‖f‖ := by
  have h1 : IntegrableOn (fun g : G ↦ |f (g • x)|) F m :=
    (continuous_abs.comp (f.continuous.comp
      (continuous_id.smul continuous_const))).continuousOn.integrableOn_compact hFc
  have h2 : IntegrableOn (fun _ : G ↦ ‖f‖) F m := integrableOn_const (hs := hFc.measure_lt_top.ne)
  exact (abs_folnerAverage_le m F f x).trans <|
    (folnerAverage_mono hFc.isClosed.measurableSet h1 h2
      (continuousMap_abs_apply_le_norm f)).trans_eq (folnerAverage_const hFpos
        hFc.measure_lt_top.ne ‖f‖ x)

private lemma abs_folnerAverage_sub_le_dist (m : Measure G) [IsFiniteMeasureOnCompacts m]
    {F : Set G} (hFc : IsCompact F) (hFpos : 0 < m F) (f g : C(X, ℝ)) (x : X) :
    |folnerAverage m F f x - folnerAverage m F g x| ≤ dist f g := by
  rw [← folnerAverage_sub (m := m) (F := F) (x := x) (integrableOn_orbit_continuousMap m hFc f x)
    (integrableOn_orbit_continuousMap m hFc g x)]
  simpa [dist_eq_norm] using abs_folnerAverage_continuousMap_le m hFc hFpos (f - g) x

end OrbitAverages

section KernelProperties

variable {G X : Type*} [Group G] [TopologicalSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] {m : Measure G} [IsFiniteMeasureOnCompacts m]
  [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [MulAction G X] [ContinuousSMul G X]

private lemma isOxtobyGenericPt_iff_forall_denseSeq {F : ℕ → Set G}
    (hF : IsCompactLeftFolnerSeq m F) (x : X) :
    IsOxtobyGenericPt m F x ↔
      ∀ k : ℕ, CauchySeq (fun n ↦ folnerAverage m (F n) (denseSeq C(X, ℝ) k) x) := by
  refine ⟨fun hx k ↦ (hx (denseSeq C(X, ℝ) k)).choose_spec.cauchySeq, fun h_cauchy f ↦ ?_⟩
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq C(X, ℝ)) f (ε / 3)
    (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (h_cauchy k) (ε / 3) (by positivity)
  refine ⟨N, fun m₁ hm₁ n₁ hn₁ ↦ ?_⟩
  let dk := denseSeq C(X, ℝ) k
  have h1 := abs_folnerAverage_sub_le_dist m (hF.isCompact m₁) (hF.measure_pos m₁) f dk x
  have h2 := abs_folnerAverage_sub_le_dist m (hF.isCompact n₁) (hF.measure_pos n₁) dk f x
  have h3 : |folnerAverage m (F m₁) dk x - folnerAverage m (F n₁) dk x| < ε / 3 := by
    simpa [Real.dist_eq, dk] using hN m₁ hm₁ n₁ hn₁
  have hk2 : dist dk f < ε / 3 := by simpa [dist_comm, dk] using hk
  have htri : |folnerAverage m (F m₁) f x - folnerAverage m (F n₁) f x| ≤
      (|folnerAverage m (F m₁) f x - folnerAverage m (F m₁) dk x| +
        |folnerAverage m (F m₁) dk x - folnerAverage m (F n₁) dk x|) +
      |folnerAverage m (F n₁) dk x - folnerAverage m (F n₁) f x| := by
    calc |folnerAverage m (F m₁) f x - folnerAverage m (F n₁) f x|
        = |((folnerAverage m (F m₁) f x - folnerAverage m (F m₁) dk x) +
            (folnerAverage m (F m₁) dk x - folnerAverage m (F n₁) dk x)) +
            (folnerAverage m (F n₁) dk x - folnerAverage m (F n₁) f x)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [Real.dist_eq]; linarith

variable [MeasurableSpace X] [BorelSpace X]

/-- The set `{x : X | IsOxtobyGenericPt m F x}` of Oxtoby generic points is Borel measurable. -/
theorem measurableSet_isOxtobyGenericPt {F : ℕ → Set G} (hF : IsCompactLeftFolnerSeq m F) :
    MeasurableSet {x : X | IsOxtobyGenericPt m F x} := by
  let E (k j m₁ n₁ : ℕ) : Set X :=
    {x : X | |folnerAverage m (F m₁) (denseSeq C(X, ℝ) k) x -
      folnerAverage m (F n₁) (denseSeq C(X, ℝ) k) x| ≤ 1 / ((j : ℝ) + 1)}
  have heq : {x : X | IsOxtobyGenericPt m F x} =
      ⋂ (k : ℕ) (j : ℕ), ⋃ (N : ℕ), ⋂ (m₁ : ℕ) (_ : N ≤ m₁) (n₁ : ℕ) (_ : N ≤ n₁),
        E k j m₁ n₁ := by
    apply Subset.antisymm
    · intro x hx
      have hc := (isOxtobyGenericPt_iff_forall_denseSeq hF x).mp hx
      refine mem_iInter.mpr fun k ↦ mem_iInter.mpr fun j ↦ ?_
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hc k) (1 / ((j : ℝ) + 1)) (by positivity)
      refine mem_iUnion.mpr ⟨N, mem_iInter.mpr fun m₁ ↦ mem_iInter.mpr fun hm₁ ↦
        mem_iInter.mpr fun n₁ ↦ mem_iInter.mpr fun hn₁ ↦ ?_⟩
      show x ∈ E k j m₁ n₁
      simpa [E, Real.dist_eq] using (hN m₁ hm₁ n₁ hn₁).le
    · intro x hx
      refine (isOxtobyGenericPt_iff_forall_denseSeq hF x).mpr fun k ↦ Metric.cauchySeq_iff.mpr ?_
      intro ε hε
      obtain ⟨j, hjε⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := mem_iUnion.mp ((mem_iInter.mp (mem_iInter.mp hx k)) j)
      refine ⟨N, fun m₁ hm₁ n₁ hn₁ ↦ ?_⟩
      have hle : x ∈ E k j m₁ n₁ :=
        mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hN m₁) hm₁) n₁) hn₁
      have hd : dist (folnerAverage m (F m₁) (denseSeq C(X, ℝ) k) x)
          (folnerAverage m (F n₁) (denseSeq C(X, ℝ) k) x) ≤ 1 / ((j : ℝ) + 1) := by
        simpa [E, Real.dist_eq] using hle
      exact hd.trans_lt hjε
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun m₁ ↦
      MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun n₁ ↦ MeasurableSet.iInter fun _ ↦ ?_
  have hc1 := continuous_folnerAverage_continuousMap m (hF.isCompact m₁) (denseSeq C(X, ℝ) k)
  have hc2 := continuous_folnerAverage_continuousMap m (hF.isCompact n₁) (denseSeq C(X, ℝ) k)
  exact isClosed_le (continuous_abs.comp (hc1.sub hc2)) continuous_const |>.measurableSet

/-- At any Oxtoby generic point `x : X` along a compact left Følner sequence `F`, the Følner
orbital averages of every `f : C(X, ℝ)` converge to `∫ y, f y ∂(oxtobyMeasure m F x)`. -/
theorem tendsto_folnerAverage_integral_oxtobyMeasure {F : ℕ → Set G}
    (hF : IsCompactLeftFolnerSeq m F) {x : X} (hx : IsOxtobyGenericPt m F x) (f : C(X, ℝ)) :
    Tendsto (fun n ↦ folnerAverage m (F n) f x) atTop (𝓝 (∫ y, f y ∂(oxtobyMeasure m F x))) := by
  choose limF hlimF using hx
  let L : C(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := limF
      map_add' f₁ f₂ := tendsto_nhds_unique (hlimF (f₁ + f₂)) <|
        ((hlimF f₁).add (hlimF f₂)).congr fun n ↦
          (folnerAverage_add (integrableOn_orbit_continuousMap m (hF.isCompact n) f₁ x)
            (integrableOn_orbit_continuousMap m (hF.isCompact n) f₂ x)).symm
      map_smul' c f₁ := tendsto_nhds_unique (hlimF (c • f₁)) <| by
        simpa [RingHom.id_apply, smul_eq_mul] using ((hlimF f₁).const_mul c).congr fun n ↦
          (folnerAverage_smul m (F n) c f₁ x).symm }
  have hL1 : L 1 = 1 := tendsto_nhds_unique (hlimF 1) <| tendsto_const_nhds.congr fun n ↦
    (folnerAverage_const (hF.measure_pos n) (hF.measure_ne_top n) 1 x).symm
  have hLpos : ∀ h : C(X, ℝ), 0 ≤ h → 0 ≤ L h := fun h hh ↦
    ge_of_tendsto' (hlimF h) fun _ ↦ folnerAverage_nonneg (fun y ↦ hh y) x
  obtain ⟨ν, hνprob, _, hνint⟩ :=
    LinearMap.exists_isProbabilityMeasure_integral_eq_div L (by linarith) hLpos
  have : IsProbabilityMeasure ν := hνprob
  have hν_tendsto : ∀ g : C(X, ℝ),
      Tendsto (fun n ↦ folnerAverage m (F n) g x) atTop (𝓝 (∫ y, g y ∂ν)) := fun g ↦ by
    have heq : ∫ y, g y ∂ν = limF g := by rw [hνint g, hL1, div_one]; rfl
    rw [heq]; exact hlimF g
  rw [oxtobyMeasure_eq_of_tendsto_folnerAverage hν_tendsto]; exact hν_tendsto f

/-- At any Oxtoby generic point `x : X` along a compact left Følner sequence `F` with respect to a
left-invariant locally finite measure `m`, `oxtobyMeasure m F x` is `G`-invariant. -/
theorem smulInvariantMeasure_oxtobyMeasure [IsTopologicalGroup G] [m.IsMulLeftInvariant]
    {F : ℕ → Set G} (hF : IsCompactLeftFolnerSeq m F) {x : X} (hx : IsOxtobyGenericPt m F x) :
    SMulInvariantMeasure G X (oxtobyMeasure m F x) := by
  let ν := oxtobyMeasure m F x
  refine ⟨fun g s hs ↦ ?_⟩
  have hmap : Measure.map (g • ·) ν = ν := by
    refine measure_ext_of_forall_integral_continuousMap fun f ↦ ?_
    rw [integral_map (continuous_const_smul g).measurable.aemeasurable
      f.continuous.aestronglyMeasurable]
    let fg : C(X, ℝ) := ⟨fun y ↦ f (g • y), f.continuous.comp (continuous_const_smul g)⟩
    have ht1 := tendsto_folnerAverage_integral_oxtobyMeasure hF hx f
    have ht2 := tendsto_folnerAverage_integral_oxtobyMeasure hF hx fg
    have hcob := (tendsto_folnerAverage_coboundary hF g f.continuous.measurable
      (continuousMap_abs_apply_le_norm f) x).congr fun n ↦
        folnerAverage_sub (integrableOn_orbit_continuousMap m (hF.isCompact n) f x)
          (integrableOn_orbit_continuousMap m (hF.isCompact n) fg x)
    exact (sub_eq_zero.mp (tendsto_nhds_unique (ht1.sub ht2) hcob)).symm
  exact (Measure.map_apply (continuous_const_smul g).measurable hs).symm.trans (congrArg (· s) hmap)

/-- Every `ergodicDecompComponent m F μ ω` of a `G`-invariant measure `μ` is unconditionally
`G`-invariant along any compact left Følner sequence `F`. -/
theorem smulInvariantMeasure_ergodicDecompComponent [IsTopologicalGroup G] [m.IsMulLeftInvariant]
    {F : ℕ → Set G} (hF : IsCompactLeftFolnerSeq m F) (μ : Measure X) [SMulInvariantMeasure G X μ]
    (ω : X) : SMulInvariantMeasure G X (ergodicDecompComponent m F μ ω) := by
  by_cases hω : IsOxtobyGenericPt m F ω
  · rw [ergodicDecompComponent_of_isOxtobyGenericPt hω]
    exact smulInvariantMeasure_oxtobyMeasure hF hω
  · rw [ergodicDecompComponent_of_not_isOxtobyGenericPt hω]; infer_instance

/-- For every `f : C(X, ℝ)`, the map `x ↦ ∫ y, f y ∂(oxtobyMeasure m F x)` is Borel measurable. -/
theorem measurable_integral_oxtobyMeasure_continuousMap {F : ℕ → Set G}
    (hF : IsCompactLeftFolnerSeq m F) (f : C(X, ℝ)) :
    Measurable (fun x : X ↦ ∫ y, f y ∂(oxtobyMeasure m F x)) := by
  classical
  let S : Set X := {x | IsOxtobyGenericPt m F x}
  let φ : ℕ → X → ℝ := fun n ↦ S.piecewise (folnerAverage m (F n) f) f
  have hφ_meas : ∀ n, Measurable (φ n) := fun n ↦
    Measurable.piecewise (measurableSet_isOxtobyGenericPt hF)
      (continuous_folnerAverage_continuousMap m (hF.isCompact n) f).measurable
      f.continuous.measurable
  refine measurable_of_tendsto_metrizable hφ_meas (tendsto_pi_nhds.mpr fun x ↦ ?_)
  by_cases hx : x ∈ S
  · exact (tendsto_folnerAverage_integral_oxtobyMeasure hF hx f).congr fun n ↦
      (Set.piecewise_eq_of_mem _ _ _ hx).symm
  · rw [oxtobyMeasure_of_not_isOxtobyGenericPt hx, integral_dirac]
    exact tendsto_const_nhds.congr fun n ↦ (Set.piecewise_eq_of_notMem _ _ _ hx).symm

/-- For every Borel set `s : Set X`, `x ↦ oxtobyMeasure m F x s` is Borel measurable. -/
theorem measurable_oxtobyMeasure_apply {F : ℕ → Set G} (hF : IsCompactLeftFolnerSeq m F)
    {s : Set X} (hs : MeasurableSet s) :
    Measurable (fun x : X ↦ oxtobyMeasure m F x s) :=
  measurable_apply_of_forall_continuousMap (fun _ ↦ inferInstance)
    (measurable_integral_oxtobyMeasure_continuousMap hF) hs

/-- For every Borel measurable `φ : X → ℝ≥0∞`, `x ↦ ∫⁻ y, φ y ∂(oxtobyMeasure m F x)` is Borel
measurable. -/
theorem measurable_lintegral_oxtobyMeasure {F : ℕ → Set G} (hF : IsCompactLeftFolnerSeq m F)
    {φ : X → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable (fun x : X ↦ ∫⁻ y, φ y ∂(oxtobyMeasure m F x)) :=
  measurable_lintegral_of_forall_measurableSet (fun _ hs ↦ measurable_oxtobyMeasure_apply hF hs) hφ

/-- For every Borel set `s : Set X`, `ω ↦ ergodicDecompComponent m F μ ω s` is Borel measurable. -/
theorem measurable_ergodicDecompComponent_apply {F : ℕ → Set G} (hF : IsCompactLeftFolnerSeq m F)
    (μ : Measure X) {s : Set X} (hs : MeasurableSet s) :
    Measurable (fun ω : X ↦ ergodicDecompComponent m F μ ω s) := by
  classical
  let S : Set X := {x | IsOxtobyGenericPt m F x}
  have heq : (fun ω : X ↦ ergodicDecompComponent m F μ ω s) =
      S.piecewise (fun ω ↦ oxtobyMeasure m F ω s) (fun _ ↦ μ s) := funext fun ω ↦ by
    by_cases hω : ω ∈ S
    · rw [Set.piecewise_eq_of_mem _ _ _ hω, ergodicDecompComponent_of_isOxtobyGenericPt hω]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hω, ergodicDecompComponent_of_not_isOxtobyGenericPt hω]
  rw [heq]
  exact Measurable.piecewise (measurableSet_isOxtobyGenericPt hF)
    (measurable_oxtobyMeasure_apply hF hs) measurable_const

/-- For every Borel measurable `φ : X → ℝ≥0∞`,
`ω ↦ ∫⁻ y, φ y ∂(ergodicDecompComponent m F μ ω)` is Borel measurable. -/
theorem measurable_lintegral_ergodicDecompComponent {F : ℕ → Set G}
    (hF : IsCompactLeftFolnerSeq m F) (μ : Measure X) {φ : X → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable (fun ω : X ↦ ∫⁻ y, φ y ∂(ergodicDecompComponent m F μ ω)) :=
  measurable_lintegral_of_forall_measurableSet
    (fun _ hs ↦ measurable_ergodicDecompComponent_apply hF μ hs) hφ

end KernelProperties

/-! ### 3. Full measure, disintegration identity, and almost-everywhere ergodicity -/

private lemma folnerAverage_ae_eq_self_of_invariant {G X : Type*} [TopologicalSpace G]
    [MeasurableSpace G] {m : Measure G} [IsFiniteMeasureOnCompacts m] [MeasurableSpace X]
    [SMul G X] [MeasurableSMul₂ G X] {F : Set G} (hFc : IsCompact F) (hFpos : 0 < m F)
    {ν : Measure X} [IsFiniteMeasure ν] {f₀ : X → ℝ} (hf₀_meas : Measurable f₀)
    (hf₀_inv : ∀ g : G, (fun x ↦ f₀ (g • x)) =ᵐ[ν] f₀) :
    folnerAverage m F f₀ =ᵐ[ν] f₀ := by
  have : IsFiniteMeasure (m.restrict F) := ⟨by simpa using hFc.measure_lt_top⟩
  let bad : Set (G × X) := {p | f₀ (p.1 • p.2) ≠ f₀ p.2}
  have hbad_meas : MeasurableSet bad := by
    have heq : bad = (fun p : G × X ↦ f₀ (p.1 • p.2) - f₀ p.2) ⁻¹' ({(0 : ℝ)}ᶜ) := by
      ext p; simp [bad, sub_eq_zero]
    rw [heq]
    exact ((hf₀_meas.comp measurable_smul).sub (hf₀_meas.comp measurable_snd))
      (measurableSet_singleton (0 : ℝ)).compl
  have hprod_zero : ((m.restrict F).prod ν) bad = 0 := by
    rw [Measure.prod_apply hbad_meas]
    have h0 : ∀ g : G, ν (Prod.mk g ⁻¹' bad) = 0 := fun g ↦ ae_iff.mp (hf₀_inv g)
    simp only [h0, lintegral_zero]
  have hsymm : ∫⁻ x, (m.restrict F) {g | f₀ (g • x) ≠ f₀ x} ∂ν = 0 :=
    (Measure.prod_apply_symm (μ := m.restrict F) (ν := ν) hbad_meas).symm.trans hprod_zero
  filter_upwards [(lintegral_eq_zero_iff (measurable_measure_prodMk_right hbad_meas)).mp hsymm]
    with x hx
  have hcongr : (fun g ↦ f₀ (g • x)) =ᵐ[m.restrict F] fun _ ↦ f₀ x := ae_iff.mpr hx
  have hF_pos : 0 < (m F).toReal := ENNReal.toReal_pos hFpos.ne' hFc.measure_lt_top.ne
  rw [folnerAverage_apply, integral_congr_ae hcongr, setIntegral_const, smul_eq_mul,
    Measure.real, ← mul_assoc, inv_mul_cancel₀ hF_pos.ne', one_mul]

section ErgodicDecomposition

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
  {m : Measure G} [m.IsHaarMeasure] [m.Regular]
  [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- Along any tempered compact left Følner sequence `F`, almost every point with respect to a
`G`-invariant finite measure `μ` on `X` is Oxtoby generic (`IsOxtobyGenericPt m F`). -/
theorem ae_isOxtobyGenericPt {F : ℕ → Set G} (hF : IsCompactLeftFolnerSeq m F)
    (hT : IsTemperedSeq m F) (μ : Measure X) [IsFiniteMeasure μ] [SMulInvariantMeasure G X μ] :
    ∀ᵐ x ∂μ, IsOxtobyGenericPt m F x := by
  have hk : ∀ k : ℕ, ∀ᵐ x ∂μ,
      CauchySeq (fun n ↦ folnerAverage m (F n) (denseSeq C(X, ℝ) k) x) := fun k ↦ by
    have hint : Integrable (denseSeq C(X, ℝ) k) μ :=
      (denseSeq C(X, ℝ) k).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    obtain ⟨_, _, _, _, hae⟩ := tendsto_folnerAverage_ae_of_isTemperedSeq hF hT hint
    exact hae.mono fun _ hx ↦ hx.cauchySeq
  filter_upwards [ae_all_iff.mpr hk] with x hx
  exact (isOxtobyGenericPt_iff_forall_denseSeq hF x).mpr hx

/-- Continuous-observable barycenter identity for `ergodicDecompComponent`. -/
theorem integral_ergodicDecompComponent_continuousMap {F : ℕ → Set G}
    (hF : IsCompactLeftFolnerSeq m F) (hT : IsTemperedSeq m F) (μ : Measure X)
    [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ] (f : C(X, ℝ)) :
    ∫ x, f x ∂μ = ∫ ω, (∫ x, f x ∂(ergodicDecompComponent m F μ ω)) ∂μ := by
  have hf_int : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hconst : ∀ n : ℕ, ∫ ω, folnerAverage m (F n) f ω ∂μ = ∫ x, f x ∂μ := fun n ↦
    integral_folnerAverage (hF.isCompact n).isClosed.measurableSet (hF.measure_pos n)
      (hF.isCompact n).measure_lt_top hf_int
  have hlim : Tendsto (fun n ↦ ∫ ω, folnerAverage m (F n) f ω ∂μ) atTop
      (𝓝 (∫ ω, (∫ x, f x ∂(ergodicDecompComponent m F μ ω)) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun n ↦ (continuous_folnerAverage_continuousMap m (hF.isCompact n)
        f).measurable.aestronglyMeasurable) (integrable_const ‖f‖)
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using
          abs_folnerAverage_continuousMap_le m (hF.isCompact n) (hF.measure_pos n) f ω) ?_
    filter_upwards [ae_isOxtobyGenericPt hF hT μ] with ω hω
    rw [ergodicDecompComponent_of_isOxtobyGenericPt hω]
    exact tendsto_folnerAverage_integral_oxtobyMeasure hF hω f
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hconst n).symm) hlim

/-- Setwise barycenter identity for `ergodicDecompComponent` on Borel measurable sets. -/
theorem measure_eq_lintegral_ergodicDecompComponent {F : ℕ → Set G}
    (hF : IsCompactLeftFolnerSeq m F) (hT : IsTemperedSeq m F) (μ : Measure X)
    [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ] {s : Set X} (hs : MeasurableSet s) :
    μ s = ∫⁻ ω, ergodicDecompComponent m F μ ω s ∂μ := by
  let ν := ergodicDecompComponent m F μ
  have hclosed : ∀ K : Set X, IsClosed K → μ K = ∫⁻ ω, ν ω K ∂μ := fun K hK ↦ by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    · obtain ⟨ψ, hb, ht⟩ := exists_seq_continuousMap_tendsto_indicator hK hKne
      have h1 : Tendsto (fun n ↦ ∫ x, ψ n x ∂μ) atTop (𝓝 (μ K).toReal) :=
        tendsto_integral_seq_indicator hK hb ht μ
      have hmeas_int : ∀ n, AEStronglyMeasurable (fun ω ↦ ∫ x, ψ n x ∂(ν ω)) μ := fun n ↦ by
        have hm := (measurable_lintegral_ergodicDecompComponent hF μ
          (ENNReal.measurable_ofReal.comp (ψ n).continuous.measurable)).ennreal_toReal
        exact hm.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun ω ↦
          (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦ (hb n x).1)
            (ψ n).continuous.measurable.aestronglyMeasurable).symm)
      have h2 : Tendsto (fun n ↦ ∫ ω, (∫ x, ψ n x ∂(ν ω)) ∂μ) atTop
          (𝓝 (∫ ω, (ν ω K).toReal ∂μ)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hmeas_int
          (integrable_const 1) (fun n ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
          (Filter.Eventually.of_forall fun ω ↦ tendsto_integral_seq_indicator hK hb ht (ν ω))
        have hnn : 0 ≤ ∫ x, ψ n x ∂(ν ω) := integral_nonneg fun x ↦ (hb n x).1
        have hle : ∫ x, ψ n x ∂(ν ω) ≤ ∫ _, (1 : ℝ) ∂(ν ω) :=
          integral_mono ((ψ n).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) (integrable_const 1) fun x ↦ (hb n x).2
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]; simpa using hle
      have heq_seq : (fun n ↦ ∫ x, ψ n x ∂μ) = fun n ↦ ∫ ω, (∫ x, ψ n x ∂(ν ω)) ∂μ :=
        funext fun n ↦ integral_ergodicDecompComponent_continuousMap hF hT μ (ψ n)
      rw [heq_seq] at h1
      have hreal_eq : (μ K).toReal = ∫ ω, (ν ω K).toReal ∂μ := tendsto_nhds_unique h1 h2
      have hmK : Measurable (fun ω ↦ ν ω K) :=
        measurable_ergodicDecompComponent_apply hF μ hK.measurableSet
      have hint_K : ∫⁻ ω, ν ω K ∂μ < ⊤ :=
        (lintegral_mono fun _ ↦ prob_le_one).trans_lt (by simp)
      rw [integral_toReal hmK.aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _)] at hreal_eq
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ K) hint_K.ne).mp hreal_eq
  have hborel : ‹MeasurableSpace X› = MeasurableSpace.generateFrom {K : Set X | IsClosed K} :=
    BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed
  refine MeasurableSpace.induction_on_inter hborel isPiSystem_isClosed (by simp) hclosed
    ?_ ?_ s hs
  · intro t htm iht
    have hm_t : Measurable (fun ω ↦ ν ω t) := measurable_ergodicDecompComponent_apply hF μ htm
    calc μ tᶜ = 1 - μ t := prob_compl_eq_one_sub htm
      _ = (∫⁻ _, (1 : ℝ≥0∞) ∂μ) - ∫⁻ ω, ν ω t ∂μ := by
          rw [iht, lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ ω, (1 - ν ω t) ∂μ := (lintegral_sub hm_t (iht ▸ measure_ne_top μ t)
          (Filter.Eventually.of_forall fun _ ↦ prob_le_one)).symm
      _ = ∫⁻ ω, ν ω tᶜ ∂μ := lintegral_congr fun _ ↦ (prob_compl_eq_one_sub htm).symm
  · intro f hdisj hfm ihf
    calc μ (⋃ i, f i)
        = ∑' i, ∫⁻ ω, ν ω (f i) ∂μ := (measure_iUnion hdisj hfm).trans (tsum_congr ihf)
      _ = ∫⁻ ω, ∑' i, ν ω (f i) ∂μ := (lintegral_tsum fun i ↦
          (measurable_ergodicDecompComponent_apply hF μ (hfm i)).aemeasurable).symm
      _ = ∫⁻ ω, ν ω (⋃ i, f i) ∂μ := lintegral_congr fun _ ↦ (measure_iUnion hdisj hfm).symm

/-- **Lebesgue barycenter disintegration identity** for `ergodicDecompComponent` on all Borel
measurable nonnegative functions `φ : X → ℝ≥0∞`. -/
theorem lintegral_ergodicDecompComponent {F : ℕ → Set G} (hF : IsCompactLeftFolnerSeq m F)
    (hT : IsTemperedSeq m F) (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
    {φ : X → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ x ∂μ = ∫⁻ ω, (∫⁻ x, φ x ∂(ergodicDecompComponent m F μ ω)) ∂μ := by
  let ν := ergodicDecompComponent m F μ
  refine Measurable.ennreal_induction ?_ ?_ ?_ hφ
  · intro c s hs
    calc ∫⁻ x, s.indicator (fun _ ↦ c) x ∂μ
        = c * ∫⁻ ω, ν ω s ∂μ := by
          rw [lintegral_indicator_const hs c,
            measure_eq_lintegral_ergodicDecompComponent hF hT μ hs]
      _ = ∫⁻ ω, c * ν ω s ∂μ :=
          (lintegral_const_mul c (measurable_ergodicDecompComponent_apply hF μ hs)).symm
      _ = ∫⁻ ω, (∫⁻ x, s.indicator (fun _ ↦ c) x ∂(ν ω)) ∂μ :=
          lintegral_congr fun _ ↦ (lintegral_indicator_const hs c).symm
  · intro f₁ f₂ _ hf₁ hf₂ ih₁ ih₂
    have hm₁ := measurable_lintegral_ergodicDecompComponent hF μ hf₁
    calc ∫⁻ x, (f₁ + f₂) x ∂μ
        = (∫⁻ ω, (∫⁻ x, f₁ x ∂(ν ω)) ∂μ) + ∫⁻ ω, (∫⁻ x, f₂ x ∂(ν ω)) ∂μ :=
          (lintegral_add_left hf₁ f₂).trans (by rw [ih₁, ih₂])
      _ = ∫⁻ ω, ((∫⁻ x, f₁ x ∂(ν ω)) + ∫⁻ x, f₂ x ∂(ν ω)) ∂μ := (lintegral_add_left hm₁ _).symm
      _ = ∫⁻ ω, (∫⁻ x, (f₁ + f₂) x ∂(ν ω)) ∂μ :=
          lintegral_congr fun _ ↦ (lintegral_add_left hf₁ f₂).symm
  · intro f hfm hmono ih
    have hm_seq : ∀ n, Measurable (fun ω ↦ ∫⁻ x, f n x ∂(ν ω)) := fun n ↦
      measurable_lintegral_ergodicDecompComponent hF μ (hfm n)
    have hmono_int : Monotone (fun n ω ↦ ∫⁻ x, f n x ∂(ν ω)) := fun _ _ hab _ ↦
      lintegral_mono fun x ↦ hmono hab x
    calc ∫⁻ x, (⨆ n, f n x) ∂μ
        = ⨆ n, ∫⁻ ω, (∫⁻ x, f n x ∂(ν ω)) ∂μ := (lintegral_iSup hfm hmono).trans (iSup_congr ih)
      _ = ∫⁻ ω, (⨆ n, ∫⁻ x, f n x ∂(ν ω)) ∂μ := (lintegral_iSup hm_seq hmono_int).symm
      _ = ∫⁻ ω, (∫⁻ x, (⨆ n, f n x) ∂(ν ω)) ∂μ :=
          lintegral_congr fun _ ↦ (lintegral_iSup hfm hmono).symm

private lemma barycenter_nonneg_measurable {F : ℕ → Set G} (hF : IsCompactLeftFolnerSeq m F)
    (hT : IsTemperedSeq m F) (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
    {h : X → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ x, 0 ≤ h x) (hh_int : Integrable h μ) :
    Integrable (fun ω ↦ ∫ x, h x ∂(ergodicDecompComponent m F μ ω)) μ ∧
      ∫ x, h x ∂μ = ∫ ω, (∫ x, h x ∂(ergodicDecompComponent m F μ ω)) ∂μ := by
  let ν := ergodicDecompComponent m F μ
  let φ : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (h x)
  have hφ_meas : Measurable φ := ENNReal.measurable_ofReal.comp hh_meas
  have h_eq : ∀ σ : Measure X, ∫ x, h x ∂σ = (∫⁻ x, φ x ∂σ).toReal := fun σ ↦
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hh_nn)
      hh_meas.aestronglyMeasurable
  have hl : ∫⁻ x, φ x ∂μ = ∫⁻ ω, (∫⁻ x, φ x ∂(ν ω)) ∂μ :=
    lintegral_ergodicDecompComponent hF hT μ hφ_meas
  have hfin : ∫⁻ x, φ x ∂μ < ⊤ := by
    have he : φ = fun x ↦ ‖h x‖ₑ := funext fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hh_nn x)]
    rw [he]; exact hh_int.hasFiniteIntegral
  have hm_ker : Measurable (fun ω ↦ ∫⁻ x, φ x ∂(ν ω)) :=
    measurable_lintegral_ergodicDecompComponent hF μ hφ_meas
  have hae_lt : ∀ᵐ ω ∂μ, ∫⁻ x, φ x ∂(ν ω) < ⊤ := ae_lt_top hm_ker (hl ▸ hfin.ne)
  have hint_ker : Integrable (fun ω ↦ ∫ x, h x ∂(ν ω)) μ :=
    ((integrable_toReal_iff hm_ker.aemeasurable (hae_lt.mono fun _ ↦ ne_of_lt)).mpr
      (hl ▸ hfin.ne)).congr (Filter.Eventually.of_forall fun ω ↦ (h_eq (ν ω)).symm)
  refine ⟨hint_ker, ?_⟩
  rw [h_eq μ, hl, ← integral_toReal hm_ker.aemeasurable hae_lt]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ (h_eq (ν ω)).symm)

/-- **Bochner barycenter disintegration identity** for `ergodicDecompComponent` on `L¹(μ; ℝ)`. -/
theorem integral_ergodicDecompComponent {F : ℕ → Set G} (hF : IsCompactLeftFolnerSeq m F)
    (hT : IsTemperedSeq m F) (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
    {f : X → ℝ} (hf : Integrable f μ) :
    (∀ᵐ ω ∂μ, Integrable f (ergodicDecompComponent m F μ ω)) ∧
      ∫ x, f x ∂μ = ∫ ω, (∫ x, f x ∂(ergodicDecompComponent m F μ ω)) ∂μ := by
  let ν := ergodicDecompComponent m F μ
  let f₀ : X → ℝ := hf.aestronglyMeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀_ae : f =ᵐ[μ] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hf₀_int : Integrable f₀ μ := hf.congr hf₀_ae
  obtain ⟨N, hbad_sub, hNm, hμN⟩ := exists_measurable_superset_of_null (ae_iff.mp hf₀_ae)
  have hae_N : ∀ᵐ ω ∂μ, ν ω N = 0 :=
    (lintegral_eq_zero_iff (measurable_ergodicDecompComponent_apply hF μ hNm)).mp
      ((measure_eq_lintegral_ergodicDecompComponent hF hT μ hNm).symm.trans hμN)
  have hae_congr : ∀ᵐ ω ∂μ, f =ᵐ[ν ω] f₀ :=
    hae_N.mono fun _ hω ↦ ae_iff.mpr (measure_mono_null hbad_sub hω)
  have hnorm_lint : ∫⁻ ω, (∫⁻ x, ‖f₀ x‖ₑ ∂(ν ω)) ∂μ = ∫⁻ x, ‖f₀ x‖ₑ ∂μ :=
    (lintegral_ergodicDecompComponent hF hT μ hf₀_meas.eNorm).symm
  have hae_fin : ∀ᵐ ω ∂μ, ∫⁻ x, ‖f₀ x‖ₑ ∂(ν ω) < ⊤ :=
    ae_lt_top (measurable_lintegral_ergodicDecompComponent hF μ hf₀_meas.eNorm)
      (hnorm_lint ▸ hf₀_int.hasFiniteIntegral.ne)
  have hae_int : ∀ᵐ ω ∂μ, Integrable f (ν ω) := by
    filter_upwards [hae_congr, hae_fin] with ω hfg hfin
    exact Integrable.congr ⟨hf₀_meas.aestronglyMeasurable, hfin⟩ hfg.symm
  let posf : X → ℝ := fun x ↦ max (f₀ x) 0
  let negf : X → ℝ := fun x ↦ max (-f₀ x) 0
  have hpos_meas : Measurable posf := hf₀_meas.max measurable_const
  have hneg_meas : Measurable negf := hf₀_meas.neg.max measurable_const
  have hpos_int : ∀ {σ : Measure X}, Integrable f₀ σ → Integrable posf σ := fun hσ ↦
    hσ.norm.mono' hpos_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have hneg_int : ∀ {σ : Measure X}, Integrable f₀ σ → Integrable negf σ := fun hσ ↦
    hσ.norm.mono' hneg_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (neg_le_abs _) (abs_nonneg _))
  obtain ⟨hint_p, hbary_p⟩ := barycenter_nonneg_measurable hF hT μ hpos_meas
    (fun _ ↦ le_max_right _ _) (hpos_int hf₀_int)
  obtain ⟨hint_n, hbary_n⟩ := barycenter_nonneg_measurable hF hT μ hneg_meas
    (fun _ ↦ le_max_right _ _) (hneg_int hf₀_int)
  have hf₀_eq : ∀ x, f₀ x = posf x - negf x := fun _ ↦ (max_zero_sub_max_neg_zero_eq_self _).symm
  refine ⟨hae_int, ?_⟩
  calc ∫ x, f x ∂μ
      = ∫ x, (posf x - negf x) ∂μ := by rw [integral_congr_ae hf₀_ae]; simp_rw [← hf₀_eq]
    _ = (∫ x, posf x ∂μ) - ∫ x, negf x ∂μ := integral_sub (hpos_int hf₀_int) (hneg_int hf₀_int)
    _ = ∫ ω, ((∫ x, posf x ∂(ν ω)) - ∫ x, negf x ∂(ν ω)) ∂μ := by
        rw [hbary_p, hbary_n, ← integral_sub hint_p hint_n]
    _ = ∫ ω, (∫ x, f x ∂(ν ω)) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hae_congr, hae_fin] with ω hfg hfin
        have hf₀_ω : Integrable f₀ (ν ω) := ⟨hf₀_meas.aestronglyMeasurable, hfin⟩
        rw [integral_congr_ae hfg]; simp_rw [hf₀_eq]
        exact (integral_sub (hpos_int hf₀_ω) (hneg_int hf₀_ω)).symm

private lemma ergodicSMul_of_forall_oxtoby_denseSeq_ae_const {F : ℕ → Set G}
    (hF : IsCompactLeftFolnerSeq m F) (hT : IsTemperedSeq m F) (ν : Measure X)
    [IsProbabilityMeasure ν] [SMulInvariantMeasure G X ν]
    (hconst : ∀ k : ℕ, (fun y ↦ ∫ z, denseSeq C(X, ℝ) k z ∂(oxtobyMeasure m F y)) =ᵐ[ν]
      const X (∫ z, denseSeq C(X, ℝ) k z ∂ν)) :
    ErgodicSMul G X ν := by
  refine ⟨fun {A} hA hA_inv ↦ ?_⟩
  let fA : X → ℝ := A.indicator 1
  have hfA_meas : Measurable fA := measurable_const.indicator hA
  have hfA_int : Integrable fA ν :=
    (integrable_indicator_iff hA).mpr (integrableOn_const (hs := measure_ne_top ν A))
  have hfA_inv : ∀ g : G, (fun x ↦ fA (g • x)) =ᵐ[ν] fA := fun g ↦ by
    filter_upwards [hA_inv g] with x hx
    have hiff : g • x ∈ A ↔ x ∈ A := hx
    by_cases hxA : x ∈ A <;> simp [fA, hxA, hiff]
  let p : ℝ := ∫ x, fA x ∂ν
  have hp_L1_zero : ∫ x, |fA x - p| ∂ν = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (integral_nonneg fun _ ↦ abs_nonneg _)
    rw [zero_add]
    have hdense_C : DenseRange (ContinuousMap.toLp 1 ν ℝ : C(X, ℝ) →L[ℝ] Lp ℝ 1 ν) :=
      ContinuousMap.toLp_denseRange (α := X) (E := ℝ) (𝕜 := ℝ) (μ := ν) ENNReal.one_ne_top
    have hdense_seq : DenseRange (fun k : ℕ ↦ ContinuousMap.toLp 1 ν ℝ (denseSeq C(X, ℝ) k)) :=
      hdense_C.comp (denseRange_denseSeq C(X, ℝ)) (ContinuousMap.toLp 1 ν ℝ).continuous
    obtain ⟨k, hk_dist⟩ :=
      Metric.denseRange_iff.mp hdense_seq (hfA_int.toL1 fA) (ε / 2) (by positivity)
    let dk := denseSeq C(X, ℝ) k
    have hdk_int : Integrable dk ν :=
      dk.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hL1_k : ∫ x, |fA x - dk x| ∂ν < ε / 2 := by
      have hsub := hfA_int.sub hdk_int
      have htoL1 : ContinuousMap.toLp 1 ν ℝ dk = hdk_int.toL1 dk :=
        Lp.ext ((ContinuousMap.coeFn_toLp (p := 1) (μ := ν) (𝕜 := ℝ) dk).trans
          hdk_int.coeFn_toL1.symm)
      have hnorm : ∫ x, |fA x - dk x| ∂ν = ‖hfA_int.toL1 fA - ContinuousMap.toLp 1 ν ℝ dk‖ := by
        rw [htoL1, ← Integrable.toL1_sub, Integrable.norm_toL1_eq_lintegral_eNorm _ hsub,
          ← ofReal_integral_norm_eq_lintegral_eNorm hsub,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
        simp [Real.norm_eq_abs]
      rw [dist_comm, dist_eq_norm] at hk_dist
      exact hnorm ▸ (by simpa [norm_sub_rev] using hk_dist)
    let ck : ℝ := ∫ z, dk z ∂ν
    have hp_ck : |p - ck| < ε / 2 := by
      rw [show p - ck = ∫ x, (fA x - dk x) ∂ν from (integral_sub hfA_int hdk_int).symm]
      exact (abs_integral_le_integral_abs (f := fun x ↦ fA x - dk x)).trans_lt hL1_k
    have hn_le : ∀ n : ℕ, ∫ x, |fA x - folnerAverage m (F n) dk x| ∂ν ≤
        ∫ x, |fA x - dk x| ∂ν := fun n ↦ by
      have hFn_m : MeasurableSet (F n) := (hF.isCompact n).isClosed.measurableSet
      have hFn_top : m (F n) < ⊤ := (hF.isCompact n).measure_lt_top
      have : IsFiniteMeasure (m.restrict (F n)) := ⟨by simpa using hFn_top⟩
      have hcontr := (integrable_folnerAverage hFn_m hFn_top (hfA_int.sub hdk_int)).2
      have hae_fA_orb : ∀ᵐ x ∂ν, IntegrableOn (fun g ↦ fA (g • x)) (F n) m :=
        ((MemLp.of_bound ((hfA_meas.comp measurable_smul :
            Measurable fun q : G × X ↦ fA (q.1 • q.2))).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun q : G × X ↦ by
            by_cases hq : q.1 • q.2 ∈ A <;> simp [fA, hq])).integrable one_le_two).prod_left_ae
      have hae_eq : (fun x ↦ |fA x - folnerAverage m (F n) dk x|) =ᵐ[ν]
          fun x ↦ |folnerAverage m (F n) (fun y ↦ fA y - dk y) x| := by
        filter_upwards [folnerAverage_ae_eq_self_of_invariant (hF.isCompact n) (hF.measure_pos n)
          hfA_meas hfA_inv, hae_fA_orb] with x hx_fix hx_int
        have hsub := folnerAverage_sub (f₁ := fA) (f₂ := dk) hx_int
          (integrableOn_orbit_continuousMap m (hF.isCompact n) dk x)
        change |fA x - folnerAverage m (F n) dk x| = |folnerAverage m (F n) (fA - ⇑dk) x|
        rw [hsub, hx_fix]
      exact (integral_congr_ae hae_eq).trans_le hcontr
    have htend : Tendsto (fun n ↦ ∫ x, |fA x - folnerAverage m (F n) dk x| ∂ν) atTop
        (𝓝 (∫ x, |fA x - ck| ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1 + ‖dk‖)
        (fun n ↦ continuous_abs.measurable.comp (hfA_meas.sub
          (continuous_folnerAverage_continuousMap m (hF.isCompact n) dk).measurable)
          |>.aestronglyMeasurable) (integrable_const (1 + ‖dk‖))
        (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
          have h1 : |fA x| ≤ 1 := by by_cases hxA : x ∈ A <;> simp [fA, hxA]
          have h2 := abs_folnerAverage_continuousMap_le m (hF.isCompact n) (hF.measure_pos n) dk x
          rw [Real.norm_eq_abs, abs_abs]
          exact (abs_sub _ _).trans (add_le_add h1 h2)) ?_
      filter_upwards [ae_isOxtobyGenericPt hF hT ν, hconst k] with x hx_gen hx_ck
      have ht := tendsto_folnerAverage_integral_oxtobyMeasure hF hx_gen dk
      rw [hx_ck, const_apply] at ht
      exact (tendsto_const_nhds.sub ht).abs
    have hlim_le : ∫ x, |fA x - ck| ∂ν ≤ ∫ x, |fA x - dk x| ∂ν := le_of_tendsto' htend hn_le
    have htri : ∫ x, |fA x - p| ∂ν ≤ ∫ x, |fA x - ck| ∂ν + |ck - p| := by
      have h1 : Integrable (fun x ↦ |fA x - ck|) ν := (hfA_int.sub (integrable_const ck)).abs
      calc ∫ x, |fA x - p| ∂ν
          ≤ ∫ x, (|fA x - ck| + |ck - p|) ∂ν :=
            integral_mono (hfA_int.sub (integrable_const p)).abs
              (h1.add (integrable_const |ck - p|)) fun x ↦ by simpa using abs_sub_le (fA x) ck p
        _ = ∫ x, |fA x - ck| ∂ν + |ck - p| := by
            rw [integral_add h1 (integrable_const |ck - p|), integral_const, probReal_univ,
              one_smul]
    rw [abs_sub_comm] at hp_ck; linarith
  have hfA_eq_p : fA =ᵐ[ν] const X p :=
    ((integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
      (hfA_int.sub (integrable_const p)).abs).mp hp_L1_zero).mono fun _ hx ↦
        sub_eq_zero.mp (abs_eq_zero.mp hx)
  rw [Filter.eventuallyEmptyOrUniv_iff]
  by_cases hp0 : p = 0
  · refine Or.inr ?_
    filter_upwards [hfA_eq_p] with x hx hxA
    dsimp only [fA, const_apply] at hx
    rw [hp0, Set.indicator_of_mem hxA, Pi.one_apply] at hx
    exact one_ne_zero hx
  · refine Or.inl ?_
    filter_upwards [hfA_eq_p] with x hx
    by_contra hxA
    dsimp only [fA, const_apply] at hx
    rw [Set.indicator_of_notMem hxA] at hx
    exact hp0 hx.symm

/-- **Oxtoby's Ergodic Decomposition Theorem (almost-everywhere ergodicity)**: along any tempered
compact left Følner sequence `F`, for `μ`-almost every `ω : X` the invariant probability measure
`ergodicDecompComponent m F μ ω` is ergodic (`ErgodicSMul G X`). -/
theorem ae_ergodicSMul_ergodicDecompComponent {F : ℕ → Set G} (hF : IsCompactLeftFolnerSeq m F)
    (hT : IsTemperedSeq m F) (μ : Measure X) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure G X μ] :
    ∀ᵐ ω ∂μ, ErgodicSMul G X (ergodicDecompComponent m F μ ω) := by
  let ν := ergodicDecompComponent m F μ
  let g : ℕ → X → ℝ := fun k y ↦ ∫ z, denseSeq C(X, ℝ) k z ∂(oxtobyMeasure m F y)
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦
    measurable_integral_oxtobyMeasure_continuousMap hF (denseSeq C(X, ℝ) k)
  have hg_bd : ∀ k y, |g k y| ≤ ‖denseSeq C(X, ℝ) k‖ := fun k y ↦ by
    calc |∫ z, denseSeq C(X, ℝ) k z ∂(oxtobyMeasure m F y)|
        ≤ ∫ z, |denseSeq C(X, ℝ) k z| ∂(oxtobyMeasure m F y) := abs_integral_le_integral_abs
      _ ≤ ∫ _, ‖denseSeq C(X, ℝ) k‖ ∂(oxtobyMeasure m F y) := integral_mono
          ((denseSeq C(X, ℝ) k).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).abs
          (integrable_const _) (continuousMap_abs_apply_le_norm _)
      _ = ‖denseSeq C(X, ℝ) k‖ := by simp
  have hg_int_ox : ∀ (k : ℕ) {ω : X}, IsOxtobyGenericPt m F ω →
      ∫ y, g k y ∂(ν ω) = g k ω := fun k {ω} hω ↦ by
    have : SMulInvariantMeasure G X (ν ω) := smulInvariantMeasure_ergodicDecompComponent hF μ ω
    let dk := denseSeq C(X, ℝ) k
    have hdk_int : Integrable dk (ν ω) :=
      dk.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hconst_n : ∀ n : ℕ, ∫ y, folnerAverage m (F n) dk y ∂(ν ω) = g k ω := fun n ↦ by
      rw [integral_folnerAverage (hF.isCompact n).isClosed.measurableSet (hF.measure_pos n)
        (hF.isCompact n).measure_lt_top hdk_int]
      dsimp only [ν, g, dk]; rw [ergodicDecompComponent_of_isOxtobyGenericPt hω]
    have htend : Tendsto (fun n ↦ ∫ y, folnerAverage m (F n) dk y ∂(ν ω)) atTop
        (𝓝 (∫ y, g k y ∂(ν ω))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖dk‖)
        (fun n ↦ (continuous_folnerAverage_continuousMap m (hF.isCompact n)
          dk).measurable.aestronglyMeasurable) (integrable_const ‖dk‖)
        (fun n ↦ Filter.Eventually.of_forall fun y ↦ by
          simpa [Real.norm_eq_abs] using
            abs_folnerAverage_continuousMap_le m (hF.isCompact n) (hF.measure_pos n) dk y) ?_
      filter_upwards [ae_isOxtobyGenericPt hF hT (ν ω)] with y hy
      exact tendsto_folnerAverage_integral_oxtobyMeasure hF hy dk
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr fun n ↦ (hconst_n n).symm)
  have hvar_zero : ∀ k : ℕ, ∀ᵐ ω ∂μ, ∫ y, (g k y - g k ω) ^ 2 ∂(ν ω) = 0 := fun k ↦ by
    let M := ‖denseSeq C(X, ℝ) k‖
    have hg_sq_le : ∀ y, g k y ^ 2 ≤ M ^ 2 := fun y ↦ by
      rw [← sq_abs (g k y)]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd k y) 2
    have hg_int : ∀ σ : Measure X, IsFiniteMeasure σ → Integrable (g k) σ := fun σ _ ↦
      (MemLp.of_bound (hg_meas k).aestronglyMeasurable M
        (Filter.Eventually.of_forall fun y ↦ by
          simpa [Real.norm_eq_abs] using hg_bd k y)).integrable one_le_two
    have hg2_int : ∀ σ : Measure X, IsFiniteMeasure σ → Integrable (fun y ↦ g k y ^ 2) σ :=
      fun σ _ ↦ (MemLp.of_bound ((hg_meas k).pow_const 2).aestronglyMeasurable (M ^ 2)
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact hg_sq_le y)).integrable one_le_two
    let V : X → ℝ := fun ω ↦ ∫ y, (g k y - g k ω) ^ 2 ∂(ν ω)
    obtain ⟨_, hg2_bary⟩ := integral_ergodicDecompComponent hF hT μ (hg2_int μ inferInstance)
    have hV_ae_eq : V =ᵐ[μ] fun ω ↦ (∫ y, g k y ^ 2 ∂(ν ω)) - g k ω ^ 2 := by
      filter_upwards [ae_isOxtobyGenericPt hF hT μ] with ω hω
      have hexp : ∀ y, (g k y - g k ω) ^ 2 = (g k y ^ 2 - (2 * g k ω) * g k y) + g k ω ^ 2 :=
        fun _ ↦ by ring
      have h1 := hg2_int (ν ω) inferInstance
      have h2 := (hg_int (ν ω) inferInstance).const_mul (2 * g k ω)
      dsimp only [V]; simp_rw [hexp]
      rw [integral_add (f := fun y ↦ g k y ^ 2 - (2 * g k ω) * g k y) (h1.sub h2)
        (integrable_const _), integral_sub h1 h2, integral_const_mul, integral_const,
        probReal_univ, one_smul, hg_int_ox k hω]
      ring
    have hint_g2_ker : Integrable (fun ω ↦ ∫ y, g k y ^ 2 ∂(ν ω)) μ := by
      refine (MemLp.of_bound ?_ (M ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)).integrable
        one_le_two
      · have hm := measurable_lintegral_ergodicDecompComponent hF μ
          (ENNReal.measurable_ofReal.comp ((hg_meas k).pow_const 2))
        exact hm.ennreal_toReal.aestronglyMeasurable.congr
          (Filter.Eventually.of_forall fun ω ↦
            (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
              ((hg_meas k).pow_const 2).aestronglyMeasurable).symm)
      · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
        exact (integral_mono (hg2_int (ν ω) inferInstance) (integrable_const _) hg_sq_le).trans_eq
          (by simp)
    have hV_int : Integrable V μ :=
      (hint_g2_ker.sub (hg2_int μ inferInstance)).congr hV_ae_eq.symm
    have hV_int_zero : ∫ ω, V ω ∂μ = 0 := by
      rw [integral_congr_ae hV_ae_eq, integral_sub hint_g2_ker (hg2_int μ inferInstance),
        ← hg2_bary, sub_self]
    exact (integral_eq_zero_iff_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      hV_int).mp hV_int_zero
  filter_upwards [ae_isOxtobyGenericPt hF hT μ, ae_all_iff.mpr hvar_zero] with ω hω hvar
  have : SMulInvariantMeasure G X (ν ω) := smulInvariantMeasure_ergodicDecompComponent hF μ ω
  refine ergodicSMul_of_forall_oxtoby_denseSeq_ae_const hF hT (ν ω) fun k ↦ ?_
  have hsq_int : Integrable (fun y ↦ (g k y - g k ω) ^ 2) (ν ω) :=
    (MemLp.of_bound (((hg_meas k).sub measurable_const).pow_const 2).aestronglyMeasurable
      ((2 * ‖denseSeq C(X, ℝ) k‖) ^ 2) (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        calc |g k y - g k ω| ≤ |g k y| + |g k ω| := abs_sub _ _
          _ ≤ ‖denseSeq C(X, ℝ) k‖ + ‖denseSeq C(X, ℝ) k‖ := add_le_add (hg_bd k y) (hg_bd k ω)
          _ = 2 * ‖denseSeq C(X, ℝ) k‖ := (two_mul _).symm)).integrable one_le_two
  have hae_zero := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_int).mp (hvar k)
  have hgk_eq : g k ω = ∫ z, denseSeq C(X, ℝ) k z ∂(ν ω) := by
    dsimp only [ν, g]; rw [ergodicDecompComponent_of_isOxtobyGenericPt hω]
  filter_upwards [hae_zero] with y hy
  rw [const_apply, ← hgk_eq]; exact sub_eq_zero.mp (sq_eq_zero_iff.mp hy)

/-- **Oxtoby's Ergodic Decomposition Theorem (general compact left Følner sequence)**: passing to a
tempered subsequence yields a Borel measurable family `ν : X → Measure X` of `G`-invariant Borel
probability measures disintegrating `μ` into `μ`-almost-everywhere ergodic components. -/
theorem exists_ergodicDecomp_of_isCompactLeftFolnerSeq {F : ℕ → Set G}
    (hF : IsCompactLeftFolnerSeq m F) (μ : Measure X) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure G X μ] :
    ∃ ν : X → Measure X,
      (∀ ω, IsProbabilityMeasure (ν ω)) ∧
      (∀ ω, SMulInvariantMeasure G X (ν ω)) ∧
      (∀ᵐ ω ∂μ, ErgodicSMul G X (ν ω)) ∧
      (∀ φ : X → ℝ≥0∞, Measurable φ → Measurable (fun ω ↦ ∫⁻ x, φ x ∂(ν ω))) ∧
      (∀ φ : X → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x ∂μ = ∫⁻ ω, (∫⁻ x, φ x ∂(ν ω)) ∂μ) := by
  obtain ⟨ψ, hψ_mono, hT⟩ := hF.exists_tempered_subseq
  have hF_sub : IsCompactLeftFolnerSeq m (F ∘ ψ) := hF.comp_tendsto hψ_mono.tendsto_atTop
  exact ⟨ergodicDecompComponent m (F ∘ ψ) μ, fun _ ↦ inferInstance,
    smulInvariantMeasure_ergodicDecompComponent hF_sub μ,
    ae_ergodicSMul_ergodicDecompComponent hF_sub hT μ,
    fun _ hφ ↦ measurable_lintegral_ergodicDecompComponent hF_sub μ hφ,
    fun _ hφ ↦ lintegral_ergodicDecompComponent hF_sub hT μ hφ⟩

/-- **Oxtoby's Ergodic Decomposition Theorem for $\sigma$-compact amenable groups** (including all
$\sigma$-compact locally compact abelian groups via `TauCeti.Amenable.of_commGroup`). -/
theorem exists_ergodicDecomp_of_amenable [SigmaCompactSpace G] [TauCeti.Amenable G]
    (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ] :
    ∃ ν : X → Measure X,
      (∀ ω, IsProbabilityMeasure (ν ω)) ∧
      (∀ ω, SMulInvariantMeasure G X (ν ω)) ∧
      (∀ᵐ ω ∂μ, ErgodicSMul G X (ν ω)) ∧
      (∀ φ : X → ℝ≥0∞, Measurable φ → Measurable (fun ω ↦ ∫⁻ x, φ x ∂(ν ω))) ∧
      (∀ φ : X → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x ∂μ = ∫⁻ ω, (∫⁻ x, φ x ∂(ν ω)) ∂μ) := by
  obtain ⟨F, hF⟩ := exists_isCompactLeftFolnerSeq_of_amenable (Measure.haar : Measure G)
  exact exists_ergodicDecomp_of_isCompactLeftFolnerSeq hF μ

end ErgodicDecomposition

/-! ### 4. Choquet–Koopman eigenvalue transfer theorem -/

section KoopmanEigenvalueTransfer

private lemma measurable_prod_slice_kernel {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {ν : X → Measure X} (hprob : ∀ ω, IsProbabilityMeasure (ν ω))
    (hmeas : ∀ t : Set X, MeasurableSet t → Measurable (fun ω ↦ ν ω t))
    {E : Set (Y × X)} (hE : MeasurableSet E) :
    Measurable (fun p : Y × X ↦ ν p.2 (Prod.mk p.1 ⁻¹' E)) := by
  refine MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod
    ?_ ?_ ?_ ?_ E hE
  · simp only [preimage_empty, measure_empty]; exact measurable_const
  · rintro _ ⟨s, hs, t, ht, rfl⟩
    have heq : (fun p : Y × X ↦ ν p.2 (Prod.mk p.1 ⁻¹' (s ×ˢ t))) =
        fun p ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * ν p.2 t := funext fun p ↦ by
      by_cases hp : p.1 ∈ s
      · have hpre : Prod.mk p.1 ⁻¹' (s ×ˢ t) = t := by ext x; simp [hp]
        simp [hp, hpre]
      · have hpre : Prod.mk p.1 ⁻¹' (s ×ˢ t) = ∅ := by ext x; simp [hp]
        simp [hp, hpre]
    rw [heq]
    exact ((measurable_const.indicator hs).comp measurable_fst).mul
      ((hmeas t ht).comp measurable_snd)
  · intro A hAm ihA
    have heq : (fun p : Y × X ↦ ν p.2 (Prod.mk p.1 ⁻¹' Aᶜ)) =
        fun p ↦ 1 - ν p.2 (Prod.mk p.1 ⁻¹' A) := funext fun p ↦ by
      have := hprob p.2
      exact prob_compl_eq_one_sub (hAm.preimage measurable_prodMk_left)
    rw [heq]; exact measurable_const.sub ihA
  · intro f hdisj hfm ihf
    have heq : (fun p : Y × X ↦ ν p.2 (Prod.mk p.1 ⁻¹' ⋃ i, f i)) =
        fun p ↦ ∑' i, ν p.2 (Prod.mk p.1 ⁻¹' f i) := funext fun p ↦ by
      rw [preimage_iUnion]
      exact measure_iUnion (fun _ _ hij ↦ (hdisj hij).preimage _)
        (fun i ↦ (hfm i).preimage measurable_prodMk_left)
    rw [heq]; exact Measurable.tsum ihf

private lemma measurable_lintegral_prod_kernel {Y X : Type*} [MeasurableSpace Y]
    [MeasurableSpace X] {ν : X → Measure X} (hprob : ∀ ω, IsProbabilityMeasure (ν ω))
    (hmeas : ∀ t : Set X, MeasurableSet t → Measurable (fun ω ↦ ν ω t))
    {Ψ : Y × X → ℝ≥0∞} (hΨ : Measurable Ψ) :
    Measurable (fun p : Y × X ↦ ∫⁻ x, Ψ (p.1, x) ∂(ν p.2)) := by
  refine Measurable.ennreal_induction ?_ ?_ ?_ hΨ
  · intro c E hE
    have heq : (fun p : Y × X ↦ ∫⁻ x, E.indicator (fun _ ↦ c) (p.1, x) ∂(ν p.2)) =
        fun p ↦ c * ν p.2 (Prod.mk p.1 ⁻¹' E) := funext fun p ↦ by
      have hind : (fun x ↦ E.indicator (fun _ ↦ c) (p.1, x)) =
          (Prod.mk p.1 ⁻¹' E).indicator (fun _ ↦ c) := by
        ext x; by_cases hx : (p.1, x) ∈ E <;> simp [hx]
      rw [hind, lintegral_indicator_const (hE.preimage measurable_prodMk_left) c]
    rw [heq]; exact measurable_const.mul (measurable_prod_slice_kernel hprob hmeas hE)
  · intro f₁ f₂ _ hf₁ _ ih₁ ih₂
    have heq : (fun p : Y × X ↦ ∫⁻ x, (f₁ + f₂) (p.1, x) ∂(ν p.2)) =
        fun p ↦ (∫⁻ x, f₁ (p.1, x) ∂(ν p.2)) + ∫⁻ x, f₂ (p.1, x) ∂(ν p.2) := funext fun p ↦
      lintegral_add_left (hf₁.comp measurable_prodMk_left) _
    rw [heq]; exact ih₁.add ih₂
  · intro f hfm hmono ih
    have heq : (fun p : Y × X ↦ ∫⁻ x, (⨆ n, f n (p.1, x)) ∂(ν p.2)) =
        fun p ↦ ⨆ n, ∫⁻ x, f n (p.1, x) ∂(ν p.2) := funext fun p ↦
      lintegral_iSup (fun n ↦ (hfm n).comp measurable_prodMk_left)
        (fun _ _ hab x ↦ hmono hab (p.1, x))
    rw [heq]; exact Measurable.iSup ih

/-- **Choquet–Koopman Eigenvalue Transfer Theorem (compact left Følner sequence form)**: if a
`G`-invariant Borel probability measure `μ` on a compact metrizable Borel space `X` admits a
nonzero `Lp ℂ 2 μ` Koopman eigenfunction for a unitary character `χ : PontryaginDual G` of a
$\sigma$-compact locally compact group `G`, then some **ergodic** `G`-invariant Borel probability
measure `ν` on `X` admits a nonzero `Lp ℂ 2 ν` Koopman eigenfunction with the same character `χ`. -/
theorem exists_ergodic_eigenfunction_of_isCompactLeftFolnerSeq
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SigmaCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableMul₂ G] {m : Measure G} [m.IsHaarMeasure] [m.Regular] {F : ℕ → Set G}
    (hF : IsCompactLeftFolnerSeq m F)
    [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X] {μ : Measure X} [IsProbabilityMeasure μ]
    [SMulInvariantMeasure G X μ] {χ : PontryaginDual G} {u : Lp ℂ 2 μ} (hu : u ≠ 0)
    (heig : ∀ g : G, Lp.compMeasurePreserving (g • ·) (measurePreserving_smul g μ) u =
      (χ g : ℂ) • u) :
    ∃ (ν : Measure X) (_ : IsProbabilityMeasure ν) (_ : ErgodicSMul G X ν) (v : Lp ℂ 2 ν),
      v ≠ 0 ∧ ∀ g : G, Lp.compMeasurePreserving (g • ·) (measurePreserving_smul g ν) v =
        (χ g : ℂ) • v := by
  obtain ⟨ψ, hψ_mono, hT⟩ := hF.exists_tempered_subseq
  let F' := F ∘ ψ
  have hF' : IsCompactLeftFolnerSeq m F' := hF.comp_tendsto hψ_mono.tendsto_atTop
  let ν := ergodicDecompComponent m F' μ
  let f₀ : X → ℂ := (Lp.aestronglyMeasurable u).mk u
  have hf₀_meas : Measurable f₀ := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  have hf₀_ae : (u : X → ℂ) =ᵐ[μ] f₀ := (Lp.aestronglyMeasurable u).ae_eq_mk
  have hf₀_mem : MemLp f₀ 2 μ := (Lp.memLp u).ae_eq hf₀_ae
  have hnorm2_bary : ∫⁻ ω, (∫⁻ x, ‖f₀ x‖ₑ ^ (2 : ℕ) ∂(ν ω)) ∂μ = ∫⁻ x, ‖f₀ x‖ₑ ^ (2 : ℕ) ∂μ :=
    (lintegral_ergodicDecompComponent hF' hT μ (hf₀_meas.eNorm.pow_const 2)).symm
  have hrpow : ∀ x, ‖f₀ x‖ₑ ^ (2 : ℝ) = ‖f₀ x‖ₑ ^ (2 : ℕ) := fun _ ↦ ENNReal.rpow_natCast _ 2
  have hnorm2_lt_top : ∫⁻ x, ‖f₀ x‖ₑ ^ (2 : ℕ) ∂μ < ⊤ := by
    have he : eLpNorm f₀ 2 μ < ⊤ := hf₀_mem
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hf₀_meas.aestronglyMeasurable] at he
    simp only [ENNReal.toReal_ofNat, one_div] at he
    simp_rw [hrpow] at he
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at he
    exact lt_irrefl ⊤ he
  have hnorm2_pos : 0 < ∫⁻ x, ‖f₀ x‖ₑ ^ (2 : ℕ) ∂μ := by
    by_contra hle
    rw [not_lt, nonpos_iff_eq_zero, lintegral_eq_zero_iff (hf₀_meas.eNorm.pow_const 2)] at hle
    apply hu; apply Lp.ext
    filter_upwards [hf₀_ae, hle, Lp.coeFn_zero ℂ 2 μ] with x hux hx0 hz0
    have hf0x : f₀ x = 0 := by simpa [sq] using hx0
    rw [hux, hf0x, hz0, Pi.zero_apply]
  let Φ : G × X → ℝ≥0∞ := fun p ↦ ‖f₀ (p.1 • p.2) - (χ p.1 : ℂ) * f₀ p.2‖ₑ ^ (2 : ℕ)
  have hΦ_meas : Measurable Φ :=
    ((hf₀_meas.comp measurable_smul).sub
      (((continuous_subtype_val.comp (map_continuous χ)).measurable.comp measurable_fst).mul
        (hf₀_meas.comp measurable_snd))).eNorm.pow_const 2
  have hΦ_g_meas : ∀ g : G, Measurable (fun x : X ↦ Φ (g, x)) := fun _ ↦
    hΦ_meas.comp measurable_prodMk_left
  have hΦ_μ_zero : ∀ g : G, ∫⁻ x, Φ (g, x) ∂μ = 0 := fun g ↦ by
    let cg : ℂ := (χ g : ℂ)
    have hcomp := Lp.coeFn_compMeasurePreserving u (measurePreserving_smul g μ)
    have hsm : ((cg • u : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] fun x ↦ cg * (u : X → ℂ) x := Lp.coeFn_smul cg u
    have heig_ae : (Lp.compMeasurePreserving (g • ·) (measurePreserving_smul g μ) u : X → ℂ) =ᵐ[μ]
        ((cg • u : Lp ℂ 2 μ) : X → ℂ) := by dsimp only [cg]; rw [heig g]
    have hg_orb : (fun x ↦ (u : X → ℂ) (g • x)) =ᵐ[μ] fun x ↦ f₀ (g • x) :=
      (measurePreserving_smul g μ).quasiMeasurePreserving.ae_eq_comp hf₀_ae
    rw [lintegral_eq_zero_iff (hΦ_g_meas g)]
    filter_upwards [hg_orb, hcomp, heig_ae, hsm, hf₀_ae] with x h1 h2 h23 h3 h4
    dsimp only [Function.comp_apply] at h2
    have hpt : f₀ (g • x) = cg * f₀ x := by rw [← h1, ← h2, h23, h3, h4]
    simp [Φ, cg, hpt]
  let K : CompactExhaustion G := CompactExhaustion.choice G
  have hKr_zero : ∀ r : ℕ, ∀ᵐ ω ∂μ, ∫⁻ g in K r, (∫⁻ x, Φ (g, x) ∂(ν ω)) ∂m = 0 := fun r ↦ by
    have : IsFiniteMeasure (m.restrict (K r)) := ⟨by simpa using (K.isCompact r).measure_lt_top⟩
    have hjoint : Measurable (fun p : G × X ↦ ∫⁻ x, Φ (p.1, x) ∂(ν p.2)) :=
      measurable_lintegral_prod_kernel (fun _ ↦ inferInstance)
        (fun _ ht ↦ measurable_ergodicDecompComponent_apply hF' μ ht) hΦ_meas
    have hswap : ∫⁻ ω, (∫⁻ g in K r, (∫⁻ x, Φ (g, x) ∂(ν ω)) ∂m) ∂μ =
        ∫⁻ g in K r, (∫⁻ ω, (∫⁻ x, Φ (g, x) ∂(ν ω)) ∂μ) ∂m :=
      (lintegral_lintegral_swap hjoint.aemeasurable).symm
    have hinner : ∀ g : G, ∫⁻ ω, (∫⁻ x, Φ (g, x) ∂(ν ω)) ∂μ = 0 := fun g ↦
      (lintegral_ergodicDecompComponent hF' hT μ (hΦ_g_meas g)).symm.trans (hΦ_μ_zero g)
    have htot : ∫⁻ ω, (∫⁻ g in K r, (∫⁻ x, Φ (g, x) ∂(ν ω)) ∂m) ∂μ = 0 := by
      rw [hswap]; simp [hinner]
    exact (lintegral_eq_zero_iff hjoint.lintegral_prod_left').mp htot
  have hae_fin : ∀ᵐ ω ∂μ, ∫⁻ x, ‖f₀ x‖ₑ ^ (2 : ℕ) ∂(ν ω) < ⊤ :=
    ae_lt_top (measurable_lintegral_ergodicDecompComponent hF' μ (hf₀_meas.eNorm.pow_const 2))
      (hnorm2_bary ▸ hnorm2_lt_top.ne)
  have hgood_ae : ∀ᵐ ω ∂μ, ErgodicSMul G X (ν ω) ∧ ∫⁻ x, ‖f₀ x‖ₑ ^ (2 : ℕ) ∂(ν ω) < ⊤ ∧
      ∀ r : ℕ, ∫⁻ g in K r, (∫⁻ x, Φ (g, x) ∂(ν ω)) ∂m = 0 := by
    filter_upwards [ae_ergodicSMul_ergodicDecompComponent hF' hT μ, hae_fin,
      ae_all_iff.mpr hKr_zero] with _ h1 h2 h3 using ⟨h1, h2, h3⟩
  have hex_ω : ∃ ω₀ : X, (0 < ∫⁻ x, ‖f₀ x‖ₑ ^ (2 : ℕ) ∂(ν ω₀)) ∧ ErgodicSMul G X (ν ω₀) ∧
      ∫⁻ x, ‖f₀ x‖ₑ ^ (2 : ℕ) ∂(ν ω₀) < ⊤ ∧
      ∀ r : ℕ, ∫⁻ g in K r, (∫⁻ x, Φ (g, x) ∂(ν ω₀)) ∂m = 0 := by
    by_contra hno; push Not at hno
    have hae_z : ∀ᵐ ω ∂μ, ∫⁻ x, ‖f₀ x‖ₑ ^ (2 : ℕ) ∂(ν ω) = 0 := by
      filter_upwards [hgood_ae] with ω ⟨h1, h2, h3⟩
      by_contra hne0
      obtain ⟨r, hr⟩ := hno ω (pos_iff_ne_zero.mpr hne0) h1 h2
      exact hr (h3 r)
    have hz : ∫⁻ ω, (∫⁻ x, ‖f₀ x‖ₑ ^ (2 : ℕ) ∂(ν ω)) ∂μ = 0 := lintegral_eq_zero_iff
      (measurable_lintegral_ergodicDecompComponent hF' μ (hf₀_meas.eNorm.pow_const 2)) |>.mpr hae_z
    exact hnorm2_pos.ne' (hnorm2_bary.symm.trans hz)
  obtain ⟨ω₀, hpos₀, herg₀, hfin₀, hKr₀⟩ := hex_ω
  let ν₀ := ν ω₀
  have hprob₀ : IsProbabilityMeasure ν₀ := inferInstance
  have : ErgodicSMul G X ν₀ := herg₀
  have hmem₀ : MemLp f₀ 2 ν₀ := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hf₀_meas.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]; simp_rw [hrpow]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin₀.ne
  let v : Lp ℂ 2 ν₀ := hmem₀.toLp f₀
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hv_ae : f₀ =ᵐ[ν₀] 0 := by
      filter_upwards [hmem₀.coeFn_toLp.symm,
        (congrArg (fun w : Lp ℂ 2 ν₀ ↦ (w : X → ℂ)) hv0) ▸ Lp.coeFn_zero ℂ 2 ν₀] with _ hx1 hx2
        using hx1.trans hx2
    exact hpos₀.ne' ((lintegral_eq_zero_iff (hf₀_meas.eNorm.pow_const 2)).mpr
      (hv_ae.mono fun _ hx ↦ by simp [hx]))
  have hae_g : ∀ᵐ g ∂m,
      Lp.compMeasurePreserving (g • ·) (measurePreserving_smul g ν₀) v = (χ g : ℂ) • v := by
    have hKr_ae : ∀ r : ℕ, ∀ᵐ g ∂(m.restrict (K r)), ∫⁻ x, Φ (g, x) ∂ν₀ = 0 := fun r ↦
      (lintegral_eq_zero_iff hΦ_meas.lintegral_prod_right').mp (hKr₀ r)
    have hall_ae : ∀ᵐ g ∂m, ∫⁻ x, Φ (g, x) ∂ν₀ = 0 := by
      let B : Set G := {g | ∫⁻ x, Φ (g, x) ∂ν₀ ≠ 0}
      have hB_sub : B ⊆ ⋃ r : ℕ, B ∩ K r := fun g hg ↦
        let ⟨r, hr⟩ := mem_iUnion.mp (K.iUnion_eq ▸ mem_univ g)
        mem_iUnion.mpr ⟨r, hg, hr⟩
      have hm_zero : ∀ r : ℕ, m (B ∩ K r) = 0 := fun r ↦ by
        simpa [Measure.restrict_apply', (K.isCompact r).isClosed.measurableSet, B] using
          ae_iff.mp (hKr_ae r)
      exact ae_iff.mpr (measure_mono_null hB_sub (measure_iUnion_null hm_zero))
    filter_upwards [hall_ae] with g hg
    let cg : ℂ := (χ g : ℂ)
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving v (measurePreserving_smul g ν₀),
      (measurePreserving_smul g ν₀).quasiMeasurePreserving.ae_eq_comp hmem₀.coeFn_toLp,
      Lp.coeFn_smul cg v, hmem₀.coeFn_toLp,
      (lintegral_eq_zero_iff (hΦ_g_meas g)).mp hg] with x hx1 hx2 hx3 hx4 hx5
    have hsub0 : f₀ (g • x) - cg * f₀ x = 0 := by simpa [Φ, cg, sq] using hx5
    change (Lp.compMeasurePreserving (g • ·) (measurePreserving_smul g ν₀) v : X → ℂ) x =
      ((cg • v : Lp ℂ 2 ν₀) : X → ℂ) x
    dsimp only [v, Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2 hx3 hx4 ⊢
    rw [hx1, hx2, hx3, hx4, sub_eq_zero.mp hsub0]
  have hcont_lhs : Continuous (fun g : G ↦
      Lp.compMeasurePreserving (g • ·) (measurePreserving_smul g ν₀) v) := by
    refine ((continuous_koopmanRep_apply (G := G) ν₀ (𝕜 := ℂ) (V := ℂ) v).comp
      continuous_inv).congr fun g ↦ ?_
    change koopmanRep G ν₀ ℂ ℂ g⁻¹ v = _
    rw [koopmanRep_apply]; apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving v (measurePreserving_smul g⁻¹⁻¹ ν₀),
      Lp.coeFn_compMeasurePreserving v (measurePreserving_smul g ν₀)] with x hx1 hx2
    change (Lp.compMeasurePreserving (g⁻¹⁻¹ • ·) _ v : X → ℂ) x = _
    rw [hx1, hx2]; simp
  have hcont_rhs : Continuous (fun g : G ↦ (χ g : ℂ) • v) :=
    (continuous_subtype_val.comp (map_continuous χ)).smul continuous_const
  let U : Set G := {g : G |
    Lp.compMeasurePreserving (g • ·) (measurePreserving_smul g ν₀) v ≠ (χ g : ℂ) • v}
  have hU_empty : U = ∅ :=
    (isClosed_eq hcont_lhs hcont_rhs).isOpen_compl.measure_eq_zero_iff m |>.mp (ae_iff.mp hae_g)
  refine ⟨ν₀, hprob₀, herg₀, v, hv_ne, fun g ↦ ?_⟩
  by_contra hg_ne
  have hgU : g ∈ U := hg_ne
  rw [hU_empty] at hgU; exact hgU

/-- **Choquet–Koopman Eigenvalue Transfer Theorem ($\sigma$-compact amenable / abelian form)**:
for any $\sigma$-compact locally compact amenable group `G` (in particular any $\sigma$-compact
locally compact commutative group `[CommGroup G]`), any Koopman character eigenvalue `χ` of a
`G`-invariant Borel probability measure `μ` on compact metrizable `X` transfers to an ergodic
`G`-invariant Borel probability measure `ν` on `X`. -/
theorem exists_ergodic_eigenfunction_of_invariant_eigenfunction
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SigmaCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableMul₂ G] [TauCeti.Amenable G]
    [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X]
    {μ : Measure X} [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
    {χ : PontryaginDual G} {u : Lp ℂ 2 μ} (hu : u ≠ 0)
    (heig : ∀ g : G, Lp.compMeasurePreserving (g • ·) (measurePreserving_smul g μ) u =
      (χ g : ℂ) • u) :
    ∃ (ν : Measure X) (_ : IsProbabilityMeasure ν) (_ : ErgodicSMul G X ν) (v : Lp ℂ 2 ν),
      v ≠ 0 ∧ ∀ g : G, Lp.compMeasurePreserving (g • ·) (measurePreserving_smul g ν) v =
        (χ g : ℂ) • v := by
  obtain ⟨F, hF⟩ := exists_isCompactLeftFolnerSeq_of_amenable (Measure.haar : Measure G)
  exact exists_ergodic_eigenfunction_of_isCompactLeftFolnerSeq hF hu heig

end KoopmanEigenvalueTransfer

/-! ### 5. Non-vacuity and sharpness witness -/

section Witness

@[instance_reducible]
private def trivialMulActionMulIntBool : MulAction (Multiplicative ℤ) Bool where
  smul _ b := b
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] trivialMulActionMulIntBool

private lemma discrete_count_isHaar_mulInt :
    (Measure.count : Measure (Multiplicative ℤ)).IsHaarMeasure := by
  have : IsFiniteMeasureOnCompacts (Measure.count : Measure (Multiplicative ℤ)) :=
    ⟨fun _ hK ↦ Measure.count_apply_lt_top.mpr hK.finite_of_discrete⟩
  have : (Measure.count : Measure (Multiplicative ℤ)).IsMulLeftInvariant := by
    refine ⟨fun g ↦ ?_⟩
    ext s _
    rw [Measure.map_apply (measurable_const_mul g) (isOpen_discrete s).measurableSet,
      Measure.count_apply (isOpen_discrete _).measurableSet,
      Measure.count_apply (isOpen_discrete s).measurableSet]
    have hpre : (g * ·) ⁻¹' s = (g⁻¹ * ·) '' s := by
      ext x
      exact ⟨fun hx ↦ ⟨g * x, hx, by simp⟩, fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa using hy⟩
    rw [hpre, (mul_right_injective g⁻¹).encard_image]
  have : (Measure.count : Measure (Multiplicative ℤ)).IsOpenPosMeasure :=
    ⟨fun _ _ ⟨x, hx⟩ ↦ ne_of_gt (lt_of_lt_of_le (by simp)
      (measure_mono (singleton_subset_iff.mpr hx)))⟩
  exact {}

/-- **Non-vacuity and sharpness witness**: on `X = Bool` with `G = Multiplicative ℤ` acting
trivially, the uniform measure `μ = (1 / 2) • dirac true + (1 / 2) • dirac false` is `G`-invariant
and not ergodic, whereas its Oxtoby ergodic decomposition components at `true` and `false` along a
tempered compact left Følner sequence are `Measure.dirac true` and `Measure.dirac false`, which are
distinct ergodic `G`-invariant probability measures. -/
theorem exists_nonergodic_distinct_ergodicDecompComponent_witness :
    ∃ (m : Measure (Multiplicative ℤ)) (_ : m.IsHaarMeasure) (_ : m.Regular)
      (F : ℕ → Set (Multiplicative ℤ)) (_ : MulAction (Multiplicative ℤ) Bool)
      (_ : ContinuousSMul (Multiplicative ℤ) Bool) (μ : Measure Bool)
      (_ : IsProbabilityMeasure μ) (_ : SMulInvariantMeasure (Multiplicative ℤ) Bool μ),
      IsCompactLeftFolnerSeq m F ∧ IsTemperedSeq m F ∧
      ¬ ErgodicSMul (Multiplicative ℤ) Bool μ ∧
      ergodicDecompComponent m F μ true = Measure.dirac true ∧
      ergodicDecompComponent m F μ false = Measure.dirac false ∧
      ErgodicSMul (Multiplicative ℤ) Bool (ergodicDecompComponent m F μ true) ∧
      ErgodicSMul (Multiplicative ℤ) Bool (ergodicDecompComponent m F μ false) ∧
      ergodicDecompComponent m F μ true ≠ ergodicDecompComponent m F μ false := by
  have hcont : ContinuousSMul (Multiplicative ℤ) Bool := ⟨continuous_snd⟩
  let m : Measure (Multiplicative ℤ) := Measure.count
  have hm_haar : m.IsHaarMeasure := discrete_count_isHaar_mulInt
  obtain ⟨F₀, hF₀⟩ := exists_isCompactLeftFolnerSeq_of_amenable m
  obtain ⟨ψ, hψ_mono, hT⟩ := hF₀.exists_tempered_subseq
  let F := F₀ ∘ ψ
  have hF : IsCompactLeftFolnerSeq m F := hF₀.comp_tendsto hψ_mono.tendsto_atTop
  let μ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  have hμ_inv : SMulInvariantMeasure (Multiplicative ℤ) Bool μ := ⟨fun _ _ _ ↦ rfl⟩
  have hμ_not_erg : ¬ ErgodicSMul (Multiplicative ℤ) Bool μ := fun herg ↦ by
    have hev := herg.aeconst_of_forall_preimage_smul_ae_eq (s := {true})
      (measurableSet_singleton true) (fun _ ↦ .rfl)
    have ht_half : μ {true} = (1 / 2 : ℝ≥0∞) := by simp [μ]
    have htc_half : μ {true}ᶜ = (1 / 2 : ℝ≥0∞) := by
      have hc : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
      rw [hc]; simp [μ]
    rcases Filter.eventuallyEmptyOrUniv_iff.mp hev with h_univ | h_empty
    · exact (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0) (htc_half ▸ ae_iff.mp h_univ)
    · have hsub : ({true} : Set Bool) ⊆ {a | ¬ a ∈ ({true} : Set Bool)}ᶜ := fun _ ha hna ↦ hna ha
      exact (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0)
        (ht_half ▸ measure_mono_null hsub (ae_iff.mp h_empty))
  have hcomp_dirac : ∀ b : Bool, ergodicDecompComponent m F μ b = Measure.dirac b := fun b ↦ by
    have havg : ∀ (f : C(Bool, ℝ)) (n : ℕ), folnerAverage m (F n) f b = f b := fun f n ↦
      folnerAverage_const (X := Bool) (hF.measure_pos n) (hF.measure_ne_top n) (f b) b
    have hgen : IsOxtobyGenericPt m F b := fun f ↦
      ⟨f b, tendsto_const_nhds.congr fun n ↦ (havg f n).symm⟩
    rw [ergodicDecompComponent_of_isOxtobyGenericPt hgen]
    exact oxtobyMeasure_eq_of_tendsto_folnerAverage fun f ↦ by
      rw [integral_dirac]; exact tendsto_const_nhds.congr fun n ↦ (havg f n).symm
  have herg_dirac : ∀ b : Bool, ErgodicSMul (Multiplicative ℤ) Bool (Measure.dirac b) := fun b ↦ by
    have : SMulInvariantMeasure (Multiplicative ℤ) Bool (Measure.dirac b) := ⟨fun _ _ _ ↦ rfl⟩
    refine ⟨fun {s} hs _ ↦ Filter.eventuallyEmptyOrUniv_iff.mpr ?_⟩
    by_cases hb : b ∈ s
    · exact Or.inl ((ae_dirac_iff hs).mpr hb)
    · exact Or.inr ((ae_dirac_iff hs.compl).mpr hb)
  have hne : Measure.dirac true ≠ Measure.dirac false := fun heq ↦ by
    have h := congrArg (fun ν : Measure Bool ↦ ν {true}) heq; simp at h
  refine ⟨m, hm_haar, inferInstance, F, trivialMulActionMulIntBool, hcont, μ, hμ_prob, hμ_inv,
    hF, hT, hμ_not_erg, hcomp_dirac true, hcomp_dirac false, ?_, ?_, ?_⟩
  · rw [hcomp_dirac true]; exact herg_dirac true
  · rw [hcomp_dirac false]; exact herg_dirac false
  · rw [hcomp_dirac true, hcomp_dirac false]; exact hne

end Witness

end MeasureTheory
