module

public import PaperLib.Dynamics.Birkhoff.FlowErgodic.Basic
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Condexp

import PaperLib.Dynamics.Birkhoff.FlowErgodic.ErgodicTheorem
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ErgodicDisintegration
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.MeasuredSets
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext
import TauCeti.Probability.Kernel.Invariant

/-!
# Ergodic Disintegration for Continuous-Time Flows and Semiflows

On a standard Borel space $(\Omega, \mathcal{B})$, regular conditional probability given the
semiflow-invariant $\sigma$-algebra $\mathcal{I}_\phi = \bigcap_{t \ge 0} \mathcal{I}_{\phi_t}$
(`MeasureTheory.semiflowInvariants`) disintegrates any finite $\phi$-invariant measure $\mu$ into
probability fibers almost every one of which is $\Phi$-invariant and $\Phi$-ergodic, and
decomposes time-one Kolmogorov--Sinai partition entropy over those fibers:

1. **Flow ergodic component kernel and mixing measure**:
   `MeasureTheory.flowErgodicComponentKernel`,
   `MeasureTheory.flowErgodicComponentProbMeasure`, and `MeasureTheory.flowErgodicMixingMeasure`
   package regular conditional probability given `semiflowInvariants φ` as a Markov kernel on
   $(\Omega, \mathcal{B})$ and push $\mu$ forward to `ProbabilityMeasure Ω`, together with
   disintegration (`MeasureTheory.flowErgodicComponentKernel_comp_self`,
   `MeasureTheory.flowErgodicMixingMeasure_bind`) and conditional expectation representation
   (`MeasureTheory.condExp_semiflowInvariants_ae_eq_integral_flowErgodicComponentKernel`).
2. **Almost-everywhere flow invariance**: for a continuous flow $\Phi : \mathbb{R} \to \Omega \to
   \Omega$ preserving a finite measure $\mu$ on a standard Borel space with outer continuous
   approximations to closed sets, $\mu$-almost every fiber is preserved by $\Phi_t$ for all
   $t \in \mathbb{R}$ (`MeasureTheory.ae_measurePreserving_flowErgodicComponentKernel`).
3. **Generating set-algebra criterion and almost-everywhere semiflow ergodicity**:
   continuous-time Cesàro decorrelation criterion
   (`MeasurePreserving.isErgodicSemiflow_prob_iff_tendsto_cesaro_of_generateFrom_isSetAlgebra`),
   $\mu$-almost-everywhere and mixing-law-almost-everywhere semiflow ergodicity
   (`MeasureTheory.ae_isErgodicSemiflow_flowErgodicComponentKernel`,
   `MeasureTheory.ae_isErgodicSemiflow_flowErgodicMixingMeasure`), and fiberwise Birkhoff
   convergence (`MeasureTheory.ae_tendsto_flowBirkhoffAverage_integral_flowErgodicComponentKernel`).
4. **Jacobs ergodic disintegration for time-one partition entropy**: for any finite measurable
   partition $P$ and $\phi_1$-preserving probability measure $\mu$,
   $h_\mu(\phi_1, P) = \int_\Omega h_{\kappa_{\mu,\phi}(\omega)}(\phi_1, P)\,\mathrm{d}\mu(\omega)$
   (`MeasureTheory.MeasurePreserving.dynamicalPartitionEntropy_eq_integral_flowErgodicComponent`,
   `MeasureTheory.MeasurePreserving.setIntegral_dynamicalPartitionEntropy_flowErgodicComponent`).

## Main declarations

- `MeasureTheory.flowErgodicComponentKernel`, `MeasureTheory.flowErgodicComponentProbMeasure`,
  `MeasureTheory.flowErgodicMixingMeasure`: conditional component kernel, bundled fiber
  probability measure, and Giry mixing measure with respect to `semiflowInvariants`.
- `MeasureTheory.ae_measurePreserving_flowErgodicComponentKernel`: $\mu$-almost-everywhere
  simultaneous invariance of fibers under all flow times $t \in \mathbb{R}$.
- `MeasurePreserving.isErgodicSemiflow_prob_iff_tendsto_cesaro_of_generateFrom_isSetAlgebra`,
  `MeasureTheory.ae_tendsto_cesaro_flowErgodicComponentKernel_inter`,
  `MeasureTheory.ae_isErgodicSemiflow_flowErgodicComponentKernel`,
  `MeasureTheory.ae_isErgodicSemiflow_flowErgodicMixingMeasure`: continuous-time Cesàro
  ergodicity criterion, almost-everywhere semiflow ergodicity of fibers and mixing law.
- `MeasureTheory.MeasurePreserving.dynamicalPartitionEntropy_eq_integral_flowErgodicComponent`,
  `MeasureTheory.MeasurePreserving.setIntegral_dynamicalPartitionEntropy_flowErgodicComponent`:
  Jacobs disintegration of time-one dynamical partition entropy over flow ergodic components.
-/

public section

open Filter Function ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology symmDiff

namespace MeasureTheory

section ComponentDefinitions

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- The **flow ergodic component kernel** of a finite measure $\mu$ on a standard Borel space
$\Omega$ with respect to a semiflow $\phi : \mathbb{R} \to \Omega \to \Omega$: the regular
conditional probability kernel `condExpKernel μ (semiflowInvariants φ)` viewed as a Markov
kernel on $(\Omega, \mathcal{B})$ along `semiflowInvariants_le φ`. -/
noncomputable def flowErgodicComponentKernel (μ : Measure Ω) [IsFiniteMeasure μ]
    (φ : ℝ → Ω → Ω) : Kernel Ω Ω :=
  (condExpKernel μ (semiflowInvariants φ)).comap id
    (measurable_id'' (semiflowInvariants_le φ))

/-- Definitional expansion of `MeasureTheory.flowErgodicComponentKernel`. -/
lemma flowErgodicComponentKernel_def (μ : Measure Ω) [IsFiniteMeasure μ] (φ : ℝ → Ω → Ω) :
    flowErgodicComponentKernel μ φ =
      (condExpKernel μ (semiflowInvariants φ)).comap id
        (measurable_id'' (semiflowInvariants_le φ)) := by rfl

/-- Pointwise evaluation of `MeasureTheory.flowErgodicComponentKernel` agrees with
`ProbabilityTheory.condExpKernel` given `MeasureTheory.semiflowInvariants φ`. -/
@[grind =]
lemma flowErgodicComponentKernel_apply (μ : Measure Ω) [IsFiniteMeasure μ] (φ : ℝ → Ω → Ω)
    (ω : Ω) :
    flowErgodicComponentKernel μ φ ω = condExpKernel μ (semiflowInvariants φ) ω := by rfl

/-- `MeasureTheory.flowErgodicComponentKernel` is a Markov kernel. -/
instance instIsMarkovKernelFlowErgodicComponentKernel (μ : Measure Ω) [IsFiniteMeasure μ]
    (φ : ℝ → Ω → Ω) : IsMarkovKernel (flowErgodicComponentKernel μ φ) := by
  rw [flowErgodicComponentKernel_def]; infer_instance

/-- The fiber of `MeasureTheory.flowErgodicComponentKernel` at $\omega \in \Omega$, bundled as an
element of `MeasureTheory.ProbabilityMeasure Ω`. -/
noncomputable def flowErgodicComponentProbMeasure (μ : Measure Ω) [IsFiniteMeasure μ]
    (φ : ℝ → Ω → Ω) (ω : Ω) : ProbabilityMeasure Ω :=
  ⟨flowErgodicComponentKernel μ φ ω, inferInstance⟩

/-- Definitional expansion of `MeasureTheory.flowErgodicComponentProbMeasure`. -/
lemma flowErgodicComponentProbMeasure_def (μ : Measure Ω) [IsFiniteMeasure μ] (φ : ℝ → Ω → Ω)
    (ω : Ω) :
    flowErgodicComponentProbMeasure μ φ ω =
      ⟨flowErgodicComponentKernel μ φ ω, inferInstance⟩ := by rfl

/-- Coercing `MeasureTheory.flowErgodicComponentProbMeasure` to `MeasureTheory.Measure Ω`
recovers the fiber of `MeasureTheory.flowErgodicComponentKernel`. -/
@[simp, grind =]
lemma coe_flowErgodicComponentProbMeasure (μ : Measure Ω) [IsFiniteMeasure μ] (φ : ℝ → Ω → Ω)
    (ω : Ω) :
    (flowErgodicComponentProbMeasure μ φ ω : Measure Ω) =
      flowErgodicComponentKernel μ φ ω := by rfl

/-- The fiber map `MeasureTheory.flowErgodicComponentProbMeasure` is measurable into the Giry
space `MeasureTheory.ProbabilityMeasure Ω`. -/
@[fun_prop]
theorem measurable_flowErgodicComponentProbMeasure (μ : Measure Ω) [IsFiniteMeasure μ]
    (φ : ℝ → Ω → Ω) :
    Measurable (flowErgodicComponentProbMeasure μ φ) :=
  (flowErgodicComponentKernel μ φ).measurable.subtype_mk

/-- The **flow ergodic mixing measure** on `MeasureTheory.ProbabilityMeasure Ω`, defined as the
pushforward of $\mu$ along `MeasureTheory.flowErgodicComponentProbMeasure`. -/
noncomputable def flowErgodicMixingMeasure (μ : Measure Ω) [IsFiniteMeasure μ]
    (φ : ℝ → Ω → Ω) : Measure (ProbabilityMeasure Ω) :=
  μ.map (flowErgodicComponentProbMeasure μ φ)

/-- Definitional expansion of `MeasureTheory.flowErgodicMixingMeasure`. -/
lemma flowErgodicMixingMeasure_def (μ : Measure Ω) [IsFiniteMeasure μ] (φ : ℝ → Ω → Ω) :
    flowErgodicMixingMeasure μ φ = μ.map (flowErgodicComponentProbMeasure μ φ) := by rfl

/-- Evaluation of `MeasureTheory.flowErgodicMixingMeasure` on a Giry-measurable subset of
`MeasureTheory.ProbabilityMeasure Ω`. -/
lemma flowErgodicMixingMeasure_apply (μ : Measure Ω) [IsFiniteMeasure μ] (φ : ℝ → Ω → Ω)
    {W : Set (ProbabilityMeasure Ω)} (hW : MeasurableSet W) :
    flowErgodicMixingMeasure μ φ W = μ (flowErgodicComponentProbMeasure μ φ ⁻¹' W) :=
  Measure.map_apply (measurable_flowErgodicComponentProbMeasure μ φ) hW

/-- For a finite measure $\mu$, `MeasureTheory.flowErgodicMixingMeasure` is a finite measure on
`MeasureTheory.ProbabilityMeasure Ω`. -/
instance instIsFiniteMeasureFlowErgodicMixingMeasure (μ : Measure Ω) [IsFiniteMeasure μ]
    (φ : ℝ → Ω → Ω) : IsFiniteMeasure (flowErgodicMixingMeasure μ φ) := by
  rw [flowErgodicMixingMeasure_def]; infer_instance

/-- For a probability measure $\mu$, `MeasureTheory.flowErgodicMixingMeasure` is a probability
measure on `MeasureTheory.ProbabilityMeasure Ω`. -/
instance instIsProbabilityMeasureFlowErgodicMixingMeasure (μ : Measure Ω) [IsProbabilityMeasure μ]
    (φ : ℝ → Ω → Ω) : IsProbabilityMeasure (flowErgodicMixingMeasure μ φ) :=
  ⟨by rw [flowErgodicMixingMeasure_apply μ φ MeasurableSet.univ, preimage_univ, measure_univ]⟩

end ComponentDefinitions

section DisintegrationAndCondExp

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- **Semiflow-invariant measurability of fibers.** For every measurable set $s \subseteq \Omega$,
the fiber evaluation $\omega \mapsto \kappa_{\mu, \phi}(\omega, s)$ is measurable with respect to
`MeasureTheory.semiflowInvariants φ`. -/
theorem measurable_semiflowInvariants_flowErgodicComponentKernel_apply (μ : Measure Ω)
    [IsFiniteMeasure μ] (φ : ℝ → Ω → Ω) {s : Set Ω} (hs : MeasurableSet s) :
    Measurable[semiflowInvariants φ] (fun ω ↦ flowErgodicComponentKernel μ φ ω s) := by
  simpa only [flowErgodicComponentKernel_apply] using measurable_condExpKernel hs

/-- **Disintegration identity (kernel composition form).** Composing
`MeasureTheory.flowErgodicComponentKernel` with $\mu$ recovers $\mu$. -/
@[simp]
theorem flowErgodicComponentKernel_comp_self (μ : Measure Ω) [IsFiniteMeasure μ]
    (φ : ℝ → Ω → Ω) :
    flowErgodicComponentKernel μ φ ∘ₘ μ = μ := by
  have hm : semiflowInvariants φ ≤ ‹MeasurableSpace Ω› := semiflowInvariants_le φ
  ext s hs
  rw [Measure.bind_apply hs (flowErgodicComponentKernel μ φ).aemeasurable,
    ← lintegral_trim hm (measurable_semiflowInvariants_flowErgodicComponentKernel_apply μ φ hs)]
  have hcongr :
      ∫⁻ ω, flowErgodicComponentKernel μ φ ω s ∂(μ.trim hm) =
        ∫⁻ ω, condExpKernel μ (semiflowInvariants φ) ω s ∂(μ.trim hm) :=
    lintegral_congr fun ω ↦ by rw [flowErgodicComponentKernel_apply]
  have hbind_trim :
      (condExpKernel μ (semiflowInvariants φ) ∘ₘ μ.trim hm) s =
        ∫⁻ ω, condExpKernel μ (semiflowInvariants φ) ω s ∂(μ.trim hm) :=
    Measure.bind_apply hs (condExpKernel μ (semiflowInvariants φ)).aemeasurable
  rw [hcongr, ← hbind_trim, condExpKernel_comp_trim hm]

/-- **Disintegration identity (setwise Lebesgue integral form).** For every measurable set
$s \subseteq \Omega$, $\int^- \omega,\, \kappa_{\mu, \phi}(\omega, s)\,d\mu(\omega) = \mu(s)$. -/
theorem lintegral_flowErgodicComponentKernel_apply (μ : Measure Ω) [IsFiniteMeasure μ]
    (φ : ℝ → Ω → Ω) {s : Set Ω} (hs : MeasurableSet s) :
    ∫⁻ ω, flowErgodicComponentKernel μ φ ω s ∂μ = μ s := by
  rw [← Measure.bind_apply hs (flowErgodicComponentKernel μ φ).aemeasurable,
    flowErgodicComponentKernel_comp_self]

/-- **Barycenter reconstruction for the flow ergodic mixing measure.** Binding
`MeasureTheory.flowErgodicMixingMeasure` along `ProbabilityMeasure.toMeasure` recovers $\mu$. -/
@[simp]
theorem flowErgodicMixingMeasure_bind (μ : Measure Ω) [IsFiniteMeasure μ] (φ : ℝ → Ω → Ω) :
    (flowErgodicMixingMeasure μ φ).bind
      (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω)) = μ := by
  have hcoe : Measurable (ProbabilityMeasure.toMeasure : ProbabilityMeasure Ω → Measure Ω) :=
    measurable_subtype_coe
  rw [flowErgodicMixingMeasure_def,
    Measure.bind_map (measurable_flowErgodicComponentProbMeasure μ φ).aemeasurable
      hcoe.aemeasurable]
  exact flowErgodicComponentKernel_comp_self μ φ

/-- **Conditional expectation representation.** For every Bochner-integrable observable
$f : \Omega \to F$ into a real Banach space $F$, the conditional expectation
$\mu[f \mid \mathcal{I}_\phi]$ agrees $\mu$-almost everywhere with fiberwise integration against
`MeasureTheory.flowErgodicComponentKernel`. -/
theorem condExp_semiflowInvariants_ae_eq_integral_flowErgodicComponentKernel {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {μ : Measure Ω} [IsFiniteMeasure μ]
    (φ : ℝ → Ω → Ω) {f : Ω → F} (hf : Integrable f μ) :
    μ[f | semiflowInvariants φ] =ᵐ[μ]
      fun ω ↦ ∫ y, f y ∂(flowErgodicComponentKernel μ φ ω) := by
  simpa only [flowErgodicComponentKernel_apply] using
    condExp_ae_eq_integral_condExpKernel (semiflowInvariants_le φ) hf

end DisintegrationAndCondExp

section FlowInvariance

private lemma preimage_flow_eq_of_semiflowInvariants {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] {Φ : Flow ℝ Ω} {E : Set Ω} (hE : MeasurableSet[semiflowInvariants Φ] E)
    (s : ℝ) :
    Φ s ⁻¹' E = E := by
  have hnonneg := (measurableSet_semiflowInvariants_iff.mp hE).2
  rcases le_total 0 s with hs | hs
  · exact hnonneg s hs
  · ext x
    have hneg := congrArg (Φ s x ∈ ·) (hnonneg (-s) (neg_nonneg.mpr hs))
    simp only [Set.mem_preimage, ← Φ.map_add, neg_add_cancel, Φ.map_zero_apply] at hneg
    exact (eq_iff_iff.mp hneg).symm

private lemma measurePreserving_flow_of_rat {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [HasOuterApproxClosed Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] (Φ : Flow ℝ Ω)
    (hΦq : ∀ q : ℚ, MeasurePreserving (Φ (q : ℝ)) ν ν) (t : ℝ) :
    MeasurePreserving (Φ t) ν ν := by
  refine ⟨(Φ.continuous_toFun t).measurable,
    ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_⟩
  rw [integral_map (Φ.continuous_toFun t).measurable.aemeasurable f.continuous.aestronglyMeasurable]
  have hq : ∀ n : ℕ, ∃ q : ℚ, t < (q : ℝ) ∧ (q : ℝ) < t + 1 / ((n : ℝ) + 1) :=
    fun n ↦ exists_rat_btwn (lt_add_of_pos_right t Nat.one_div_pos_of_nat)
  choose q hq_lo hq_hi using hq
  have hq_lim : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun n ↦ (hq_lo n).le) (fun n ↦ (hq_hi n).le)
  have hdom : Tendsto (fun n : ℕ ↦ ∫ y, f (Φ (q n : ℝ) y) ∂ν) atTop (𝓝 (∫ y, f (Φ t y) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun n ↦ (f.continuous.comp (Φ.continuous_toFun (q n : ℝ))).aestronglyMeasurable)
      (integrable_const ‖f‖) (fun n ↦ Eventually.of_forall fun y ↦ f.norm_coe_le_norm _)
      (Eventually.of_forall fun y ↦ ?_)
    exact (f.continuous.comp
      (Φ.continuous continuous_id continuous_const)).continuousAt.tendsto.comp hq_lim
  have hconst : (fun n : ℕ ↦ ∫ y, f (Φ (q n : ℝ) y) ∂ν) = fun _ ↦ ∫ y, f y ∂ν := by
    ext n
    have hmap := integral_map (Φ.continuous_toFun (q n : ℝ)).measurable.aemeasurable
      (f.continuous.aestronglyMeasurable : AEStronglyMeasurable f (ν.map (Φ (q n : ℝ))))
    rw [(hΦq (q n)).map_eq] at hmap
    exact hmap.symm
  rw [hconst] at hdom
  exact tendsto_nhds_unique hdom tendsto_const_nhds

/-- **Almost-everywhere simultaneous flow invariance of ergodic component fibers.** For a
continuous flow $\Phi : \mathbb{R} \to \Omega \to \Omega$ preserving a finite Borel measure $\mu$
on a standard Borel space $\Omega$ with `HasOuterApproxClosed`, for $\mu$-almost every
$\omega \in \Omega$, $\Phi_t$ preserves `flowErgodicComponentKernel μ Φ ω` for every
$t \in \mathbb{R}$. -/
theorem ae_measurePreserving_flowErgodicComponentKernel {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [StandardBorelSpace Ω] [HasOuterApproxClosed Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (Φ : Flow ℝ Ω)
    (hΦ : ∀ t : ℝ, MeasurePreserving (Φ t) μ μ) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ, MeasurePreserving (Φ t)
      (flowErgodicComponentKernel μ Φ ω) (flowErgodicComponentKernel μ Φ ω) := by
  have hall_q : ∀ᵐ ω ∂μ, ∀ q : ℚ,
      MeasurePreserving (Φ (q : ℝ))
        (flowErgodicComponentKernel μ Φ ω) (flowErgodicComponentKernel μ Φ ω) := by
    refine ae_all_iff.mpr fun q ↦ ?_
    have hmap := TauCeti.Probability.map_condExpKernel_ae_eq_of_invariant
      (m := semiflowInvariants Φ) (hΦ (q : ℝ)) fun s hs ↦ by
        rw [preimage_flow_eq_of_semiflowInvariants hs (q : ℝ)]
    filter_upwards [hmap] with ω hω
    rw [flowErgodicComponentKernel_apply]
    exact ⟨(Φ.continuous_toFun (q : ℝ)).measurable, hω⟩
  filter_upwards [hall_q] with ω hω
  exact measurePreserving_flow_of_rat Φ hω

end FlowInvariance

section GeneratingSetAlgebraAndErgodicity

section Criterion

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {φ : ℝ → Ω → Ω}

private lemma integrable_prod_indicator_flow (hφ_meas : Measurable (Function.uncurry φ))
    [IsFiniteMeasure ν] {A : Set Ω} (hA : MeasurableSet A) (N : ℕ) :
    Integrable (fun p : ℝ × Ω ↦
        A.indicator (fun _ ↦ (1 : ℝ)) p.2 * A.indicator (fun _ ↦ (1 : ℝ)) (φ p.1 p.2))
      ((volume.restrict (Set.Ioc (0 : ℝ) (N : ℝ))).prod ν) := by
  let f : Ω → ℝ := A.indicator fun _ ↦ (1 : ℝ)
  have hf_meas : Measurable f := measurable_const.indicator hA
  refine Integrable.of_bound ((hf_meas.comp measurable_snd).mul
    (hf_meas.comp hφ_meas)).aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hf_le : ∀ z : Ω, |f z| ≤ 1 := fun z ↦ by by_cases hz : z ∈ A <;> simp [f, hz]
  exact (mul_le_mul (hf_le p.2) (hf_le (φ p.1 p.2)) (abs_nonneg _) zero_le_one).trans_eq
    (mul_one 1)

private lemma intervalIntegrable_measureReal_inter_flow [IsFiniteMeasure ν]
    (hφ_meas : Measurable (Function.uncurry φ)) {A : Set Ω} (hA : MeasurableSet A) (N : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ ν.real (A ∩ φ t ⁻¹' A)) volume 0 (N : ℝ) := by
  have hint : Integrable (fun t : ℝ ↦
      ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x *
        A.indicator (fun _ ↦ (1 : ℝ)) (φ t x) ∂ν)
      (volume.restrict (Set.Ioc (0 : ℝ) (N : ℝ))) :=
    (integrable_prod_indicator_flow hφ_meas hA N).integral_prod_left
      (μ := volume.restrict (Set.Ioc (0 : ℝ) (N : ℝ))) (ν := ν)
  have heq : (fun t : ℝ ↦
      ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x *
        A.indicator (fun _ ↦ (1 : ℝ)) (φ t x) ∂ν) =
      fun t : ℝ ↦ ν.real (A ∩ φ t ⁻¹' A) := by
    ext t
    have hprod : (fun x : Ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) x *
        A.indicator (fun _ ↦ (1 : ℝ)) (φ t x)) =
        (A ∩ φ t ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x
      by_cases hxA : x ∈ A <;> by_cases hxφ : φ t x ∈ A <;> simp [hxA, hxφ]
    have hφt : Measurable (φ t) := hφ_meas.comp (measurable_const.prodMk measurable_id)
    rw [hprod]
    simpa only [smul_eq_mul, mul_one] using integral_indicator_const (1 : ℝ) (hA.inter (hφt hA))
  rw [heq] at hint
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg N)).mpr hint

private lemma integral_mul_flowBirkhoffAverage_eq_cesaro [IsFiniteMeasure ν]
    (hφ_meas : Measurable (Function.uncurry φ)) {A : Set Ω} (hA : MeasurableSet A) (N : ℕ) :
    ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x *
        flowBirkhoffAverage φ (A.indicator fun _ ↦ (1 : ℝ)) (N : ℝ) x ∂ν =
      (N : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(N : ℝ), ν.real (A ∩ φ t ⁻¹' A) := by
  rcases eq_or_ne N 0 with rfl | _
  · simp
  · let f : Ω → ℝ := A.indicator fun _ ↦ (1 : ℝ)
    have hint := integrable_prod_indicator_flow (ν := ν) hφ_meas hA N
    have hswap := integral_integral_swap (f := fun t x ↦ f x * f (φ t x)) hint
    have hlhs : ∫ x, f x * flowBirkhoffAverage φ f (N : ℝ) x ∂ν =
        (N : ℝ)⁻¹ * ∫ x, (∫ t in Set.Ioc (0 : ℝ) (N : ℝ), f x * f (φ t x)) ∂ν := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [flowBirkhoffAverage_def, flowOrbitalIntegral_def, smul_eq_mul,
        intervalIntegral.integral_of_le (Nat.cast_nonneg N), ← mul_assoc, mul_comm (f x),
        mul_assoc, integral_const_mul]
    have hrhs : ∫ t in Set.Ioc (0 : ℝ) (N : ℝ), (∫ x, f x * f (φ t x) ∂ν) =
        ∫ t in (0 : ℝ)..(N : ℝ), ν.real (A ∩ φ t ⁻¹' A) := by
      rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      have hprod : (fun x : Ω ↦ f x * f (φ t x)) =
          (A ∩ φ t ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x
        by_cases hxA : x ∈ A <;> by_cases hxφ : φ t x ∈ A <;> simp [f, hxA, hxφ]
      have hφt : Measurable (φ t) := hφ_meas.comp (measurable_const.prodMk measurable_id)
      rw [hprod]
      simpa only [smul_eq_mul, mul_one] using integral_indicator_const (1 : ℝ) (hA.inter (hφt hA))
    rw [hlhs, ← hswap, hrhs]

private lemma abs_measureReal_inter_flow_sub_le [IsFiniteMeasure ν]
    {t : ℝ} (ht_mp : MeasurePreserving (φ t) ν ν) {A E : Set Ω} (hA : MeasurableSet A)
    (hE : MeasurableSet E) (hφE : φ t ⁻¹' E = E) :
    |ν.real (A ∩ φ t ⁻¹' A) - ν.real E| ≤ 2 * ν.real (A ∆ E) := by
  have hsub : (A ∩ φ t ⁻¹' A) ∆ E ⊆ (A ∆ E) ∪ φ t ⁻¹' (A ∆ E) := by
    intro x hx
    have hxE : φ t x ∈ E ↔ x ∈ E := by rw [← Set.mem_preimage, hφE]
    simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union, Set.mem_preimage] at hx ⊢
    grind
  calc
    |ν.real (A ∩ φ t ⁻¹' A) - ν.real E|
        ≤ ν.real ((A ∩ φ t ⁻¹' A) ∆ E) :=
          abs_measureReal_sub_le_measureReal_symmDiff
            (hA.inter (ht_mp.measurable hA)).nullMeasurableSet hE.nullMeasurableSet
    _ ≤ ν.real (A ∆ E) + ν.real (φ t ⁻¹' (A ∆ E)) :=
          (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ = 2 * ν.real (A ∆ E) := by
          rw [ht_mp.measureReal_preimage (hA.symmDiff hE).nullMeasurableSet]; ring

/-- **Generating set-algebra criterion for semiflow ergodicity on a probability space.** If
$\mathcal{A}$ is an algebra of sets generating the measurable space on $\Omega$ and $\phi$ is a
jointly measurable probability-preserving semiflow on $(\Omega, \nu)$, then $\phi$ is an ergodic
semiflow with respect to $\nu$ if and only if
$\frac{1}{N}\int_0^N \nu_{\mathbb{R}}(A \cap \phi_t^{-1} A)\,\mathrm{d}t \to \nu_{\mathbb{R}}(A)^2$
as $N \to \infty$ for every $A \in \mathcal{A}$. -/
theorem MeasurePreserving.isErgodicSemiflow_prob_iff_tendsto_cesaro_of_generateFrom_isSetAlgebra
    [IsProbabilityMeasure ν] (h0 : ∀ x, φ 0 x = x)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φ (s + t) x = φ t (φ s x))
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) ν ν)
    {𝒜 : Set (Set Ω)} (h𝒜 : IsSetAlgebra 𝒜)
    (hgen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace Ω›) :
    IsErgodicSemiflow φ ν ↔
      ∀ A ∈ 𝒜,
        Tendsto (fun N : ℕ ↦
            (N : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(N : ℝ), ν.real (A ∩ φ t ⁻¹' A))
          atTop (𝓝 ((ν.real A) ^ 2)) := by
  have h𝒜_meas : ∀ ⦃A : Set Ω⦄, A ∈ 𝒜 → MeasurableSet A := fun A hA ↦
    hgen ▸ MeasurableSpace.measurableSet_generateFrom hA
  refine ⟨fun herg A hA_mem ↦ ?_, fun hlim ↦ ?_⟩
  · have hA : MeasurableSet A := h𝒜_meas hA_mem
    let f : Ω → ℝ := A.indicator fun _ ↦ (1 : ℝ)
    have hf_int : Integrable f ν := (integrable_const (1 : ℝ)).indicator hA
    have hl1 : Tendsto (fun N : ℕ ↦
        ∫ x, ‖flowBirkhoffAverage φ f (N : ℝ) x - ∫ y, f y ∂ν‖ ∂ν) atTop (𝓝 0) :=
      (herg.tendsto_integral_norm_flowBirkhoffAverage_sub_integral h0 hadd hφ_meas hφ_mp
        hf_int).comp tendsto_natCast_atTop_atTop
    have hdiff_lim : Tendsto (fun N : ℕ ↦
        ((N : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(N : ℝ), ν.real (A ∩ φ t ⁻¹' A)) - (ν.real A) ^ 2)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun N ↦ ?_) hl1
      have hba_int : Integrable (fun x ↦ flowBirkhoffAverage φ f (N : ℝ) x) ν := by
        have hjoint : StronglyMeasurable (Function.uncurry fun t x ↦ f (φ t x)) :=
          ((measurable_const.indicator hA).comp hφ_meas).stronglyMeasurable
        have hmeas_int : StronglyMeasurable (fun x ↦ ∫ t in Set.Ioc (0 : ℝ) (N : ℝ), f (φ t x)) :=
          hjoint.integral_prod_left (μ := volume.restrict (Set.Ioc (0 : ℝ) (N : ℝ)))
        have hfn_eq : (fun x ↦ flowBirkhoffAverage φ f (N : ℝ) x) =
            fun x ↦ (N : ℝ)⁻¹ * ∫ t in Set.Ioc (0 : ℝ) (N : ℝ), f (φ t x) := by
          ext x
          rw [flowBirkhoffAverage_def, flowOrbitalIntegral_def, smul_eq_mul,
            intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
        rw [hfn_eq]
        refine Integrable.of_bound (hmeas_int.const_mul (N : ℝ)⁻¹).aestronglyMeasurable 1
          (Eventually.of_forall fun x ↦ ?_)
        rcases eq_or_ne N 0 with rfl | hN
        · simp
        · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
          have hnorm_le : |∫ t in Set.Ioc (0 : ℝ) (N : ℝ), f (φ t x)| ≤ (N : ℝ) := by
            have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) (N : ℝ), ‖f (φ t x)‖ ≤ (1 : ℝ) := fun t _ ↦ by
              rw [Real.norm_eq_abs]
              by_cases ht : φ t x ∈ A
              · simp [f, ht]
              · simp [f, ht]
            have := norm_setIntegral_le_of_norm_le_const (μ := volume)
              (s := Set.Ioc (0 : ℝ) (N : ℝ)) (C := (1 : ℝ)) measure_Ioc_lt_top hbound
            simpa [Real.norm_eq_abs, Real.volume_real_Ioc_of_le hN_pos.le] using this
          exact (mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr hN_pos.le)).trans_eq
            (inv_mul_cancel₀ hN_pos.ne')
      have hsub_eq :
          ((N : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(N : ℝ), ν.real (A ∩ φ t ⁻¹' A)) - (ν.real A) ^ 2 =
            ∫ x in A, (flowBirkhoffAverage φ f (N : ℝ) x - ∫ y, f y ∂ν) ∂ν := by
        have hprod_int : ∫ x, f x * flowBirkhoffAverage φ f (N : ℝ) x ∂ν =
            ∫ x in A, flowBirkhoffAverage φ f (N : ℝ) x ∂ν := by
          rw [← integral_indicator hA]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          by_cases hx : x ∈ A <;> simp [f, hx]
        have hf_int_val : ∫ y, f y ∂ν = ν.real A := by
          simpa only [f, smul_eq_mul, mul_one] using integral_indicator_const (1 : ℝ) hA
        calc ((N : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(N : ℝ), ν.real (A ∩ φ t ⁻¹' A)) - (ν.real A) ^ 2
            = (∫ x in A, flowBirkhoffAverage φ f (N : ℝ) x ∂ν) - ν.real A * ν.real A := by
              rw [← integral_mul_flowBirkhoffAverage_eq_cesaro (ν := ν) hφ_meas hA N, hprod_int, sq]
          _ = ∫ x in A, (flowBirkhoffAverage φ f (N : ℝ) x - ∫ y, f y ∂ν) ∂ν := by
              rw [integral_sub hba_int.integrableOn (integrable_const _).integrableOn,
                setIntegral_const, smul_eq_mul, hf_int_val, mul_comm]
      rw [hsub_eq, Real.norm_eq_abs]
      calc
        |∫ x in A, (flowBirkhoffAverage φ f (N : ℝ) x - ∫ y, f y ∂ν) ∂ν|
            ≤ ∫ x in A, ‖flowBirkhoffAverage φ f (N : ℝ) x - ∫ y, f y ∂ν‖ ∂ν :=
              norm_integral_le_integral_norm
                fun x ↦ flowBirkhoffAverage φ f (N : ℝ) x - ∫ y, f y ∂ν
        _ ≤ ∫ x, ‖flowBirkhoffAverage φ f (N : ℝ) x - ∫ y, f y ∂ν‖ ∂ν :=
              setIntegral_le_integral (hba_int.sub (integrable_const _)).norm
                (Eventually.of_forall fun _ ↦ norm_nonneg _)
    simpa only [zero_add] using
      (hdiff_lim.add_const ((ν.real A) ^ 2)).congr fun N ↦ sub_add_cancel _ _
  · rw [isErgodicSemiflow_iff]
    intro E hE hφE
    have hcov : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ 𝒜 ∧ ν (⋃₀ D)ᶜ = 0 :=
      ⟨{Set.univ}, countable_singleton Set.univ, singleton_subset_iff.mpr h𝒜.univ_mem, by simp⟩
    have h_eq : (ν.real E) ^ 2 = ν.real E := by
      suffices hzero : |(ν.real E) ^ 2 - ν.real E| ≤ 0 from
        sub_eq_zero.mp (abs_nonpos_iff.mp hzero)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      let δ : ℝ := ε / 5
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨A, hA_mem, hAE_lt⟩ :=
        exists_measure_symmDiff_lt_of_generateFrom_isSetRing h𝒜.isSetRing hcov hgen.symm hE
          (ENNReal.ofReal_pos.mpr hδ_pos)
      have hA : MeasurableSet A := h𝒜_meas hA_mem
      have hAE_real : ν.real (A ∆ E) ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ_pos.le hAE_lt.le
      have hces_bound : ∀ᶠ N : ℕ in atTop,
          |((N : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(N : ℝ), ν.real (A ∩ φ t ⁻¹' A)) - ν.real E| ≤
            2 * ν.real (A ∆ E) := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hint_t := intervalIntegrable_measureReal_inter_flow (ν := ν) hφ_meas hA N
        have hconst : ν.real E = (N : ℝ)⁻¹ * ∫ _t in (0 : ℝ)..(N : ℝ), ν.real E := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hN_pos.ne', one_mul]
        nth_rw 1 [hconst]
        rw [← mul_sub, ← intervalIntegral.integral_sub hint_t intervalIntegrable_const,
          abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
        calc
          (N : ℝ)⁻¹ * |∫ t in (0 : ℝ)..(N : ℝ), (ν.real (A ∩ φ t ⁻¹' A) - ν.real E)|
              ≤ (N : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(N : ℝ), |ν.real (A ∩ φ t ⁻¹' A) - ν.real E| := by
                gcongr
                simpa only [Real.norm_eq_abs] using
                  intervalIntegral.norm_integral_le_integral_norm
                    (f := fun t ↦ ν.real (A ∩ φ t ⁻¹' A) - ν.real E) (Nat.cast_nonneg N)
          _ ≤ (N : ℝ)⁻¹ * ∫ _t in (0 : ℝ)..(N : ℝ), (2 * ν.real (A ∆ E)) := by
                gcongr
                refine intervalIntegral.integral_mono_on (Nat.cast_nonneg N)
                  (hint_t.sub intervalIntegrable_const).abs intervalIntegrable_const
                  fun t ht ↦ ?_
                exact abs_measureReal_inter_flow_sub_le (hφ_mp ht.1) hA hE (hφE t ht.1)
          _ = 2 * ν.real (A ∆ E) := by
                rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc,
                  inv_mul_cancel₀ hN_pos.ne', one_mul]
      have hlim_bound : |(ν.real A) ^ 2 - ν.real E| ≤ 2 * ν.real (A ∆ E) :=
        le_of_tendsto (((hlim A hA_mem).sub_const (ν.real E)).abs) hces_bound
      have hsq_bound : |(ν.real E) ^ 2 - (ν.real A) ^ 2| ≤ 2 * ν.real (A ∆ E) := by
        have hfac : (ν.real E) ^ 2 - (ν.real A) ^ 2 =
            (ν.real E - ν.real A) * (ν.real E + ν.real A) := by ring
        have hdiff : |ν.real E - ν.real A| ≤ ν.real (A ∆ E) := by
          rw [abs_sub_comm]
          exact abs_measureReal_sub_le_measureReal_symmDiff
            hA.nullMeasurableSet hE.nullMeasurableSet
        have hsum_nonneg : 0 ≤ ν.real E + ν.real A :=
          add_nonneg measureReal_nonneg measureReal_nonneg
        have hsum_le : ν.real E + ν.real A ≤ 2 := by
          have h1 : ν.real E ≤ 1 := (measureReal_mono (subset_univ E)).trans_eq probReal_univ
          have h2 : ν.real A ≤ 1 := (measureReal_mono (subset_univ A)).trans_eq probReal_univ
          linarith
        rw [hfac, abs_mul, abs_of_nonneg hsum_nonneg]
        exact (mul_le_mul hdiff hsum_le hsum_nonneg measureReal_nonneg).trans_eq (by ring)
      calc
        |(ν.real E) ^ 2 - ν.real E|
            = |((ν.real E) ^ 2 - (ν.real A) ^ 2) + ((ν.real A) ^ 2 - ν.real E)| := by ring_nf
        _ ≤ |(ν.real E) ^ 2 - (ν.real A) ^ 2| + |(ν.real A) ^ 2 - ν.real E| := abs_add_le _ _
        _ ≤ 4 * ν.real (A ∆ E) := by linarith
        _ ≤ 4 * δ := by gcongr
        _ ≤ ε := by dsimp [δ]; linarith
    have hprod : ν.real E * ν.real Eᶜ = 0 := by rw [measureReal_compl hE, probReal_univ]; linarith
    rcases mul_eq_zero.mp hprod with hE0 | hEc0
    · rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hE0
      exact Or.inl (hE0.resolve_right (measure_ne_top ν E))
    · rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hEc0
      exact Or.inr (hEc0.resolve_right (measure_ne_top ν Eᶜ))

end Criterion

section FiberErgodicity

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω}

private lemma ae_fiber_const_flowErgodicComponentKernel_real [IsFiniteMeasure μ]
    (φ : ℝ → Ω → Ω) {A : Set Ω} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ, ∀ᵐ y ∂(flowErgodicComponentKernel μ φ ω),
      (flowErgodicComponentKernel μ φ y).real A = (flowErgodicComponentKernel μ φ ω).real A := by
  let κ : Kernel Ω Ω := flowErgodicComponentKernel μ φ
  let g : Ω → ℝ := fun ω ↦ (κ ω).real A
  have hm : semiflowInvariants φ ≤ ‹MeasurableSpace Ω› := semiflowInvariants_le φ
  have hg_meas_inv : Measurable[semiflowInvariants φ] g :=
    ENNReal.measurable_toReal.comp
      (measurable_semiflowInvariants_flowErgodicComponentKernel_apply μ φ hA)
  have hg_meas : Measurable g := hg_meas_inv.mono hm le_rfl
  have hg_bound : ∀ ω : Ω, ‖g ω‖ ≤ 1 := fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (subset_univ A)).trans_eq probReal_univ
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall hg_bound)
  have hg2_meas_inv : Measurable[semiflowInvariants φ] (fun ω ↦ (g ω) ^ 2) :=
    hg_meas_inv.pow_const 2
  have hg2_bound : ∀ ω : Ω, ‖(g ω) ^ 2‖ ≤ 1 := fun ω ↦ by
    rw [norm_pow, sq_le_one_iff_abs_le_one, abs_norm]; exact hg_bound ω
  have hg2_int : Integrable (fun ω ↦ (g ω) ^ 2) μ :=
    Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall hg2_bound)
  have hce1 : ∀ᵐ ω ∂μ, ∫ y, g y ∂(κ ω) = g ω := by
    have h1 := condExp_semiflowInvariants_ae_eq_integral_flowErgodicComponentKernel φ hg_int
    rw [condExp_of_stronglyMeasurable hm hg_meas_inv.stronglyMeasurable hg_int] at h1
    exact h1.symm
  have hce2 : ∀ᵐ ω ∂μ, ∫ y, (g y) ^ 2 ∂(κ ω) = (g ω) ^ 2 := by
    have h2 := condExp_semiflowInvariants_ae_eq_integral_flowErgodicComponentKernel φ hg2_int
    rw [condExp_of_stronglyMeasurable hm hg2_meas_inv.stronglyMeasurable hg2_int] at h2
    exact h2.symm
  filter_upwards [hce1, hce2] with ω hω1 hω2
  have hg_int_ω : Integrable g (κ ω) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall hg_bound)
  have hg2_int_ω : Integrable (fun y ↦ (g y) ^ 2) (κ ω) :=
    Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall hg2_bound)
  have hsub_int_ω : Integrable (fun y ↦ (g y) ^ 2 - 2 * g ω * g y) (κ ω) :=
    hg2_int_ω.sub (hg_int_ω.const_mul (2 * g ω))
  have hexp_pt : ∀ y : Ω, (g y - g ω) ^ 2 = ((g y) ^ 2 - 2 * g ω * g y) + (g ω) ^ 2 :=
    fun _ ↦ by ring
  have hsq_int_ω : Integrable (fun y ↦ (g y - g ω) ^ 2) (κ ω) :=
    (hsub_int_ω.add (integrable_const ((g ω) ^ 2))).congr
      (Eventually.of_forall fun y ↦ (hexp_pt y).symm)
  have hint_sq_zero : ∫ y, (g y - g ω) ^ 2 ∂(κ ω) = 0 := by
    rw [integral_congr_ae (Eventually.of_forall hexp_pt),
      integral_add hsub_int_ω (integrable_const ((g ω) ^ 2)),
      integral_sub hg2_int_ω (hg_int_ω.const_mul (2 * g ω)),
      integral_const_mul, integral_const, probReal_univ, one_smul, hω1, hω2]
    ring
  have hae_zero : (fun y ↦ (g y - g ω) ^ 2) =ᵐ[κ ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun y ↦ sq_nonneg _) hsq_int_ω).mp
      hint_sq_zero
  filter_upwards [hae_zero] with y hy using sub_eq_zero.mp (sq_eq_zero_iff.mp hy)

/-- **Almost-everywhere continuous-time Cesàro decorrelation on flow ergodic component fibers.**
For a jointly measurable $\mu$-preserving semiflow $\phi$ on a finite standard Borel measure space
$(\Omega, \mu)$ and any measurable set $A \subseteq \Omega$, for $\mu$-almost every
$\omega \in \Omega$,
$\frac{1}{N} \int_0^N \kappa_{\mu, \phi}(\omega)(A \cap \phi_t^{-1} A)\,\mathrm{d}t \to
\kappa_{\mu, \phi}(\omega)(A)^2$ as $N \to \infty$. -/
theorem ae_tendsto_cesaro_flowErgodicComponentKernel_inter [IsFiniteMeasure μ]
    {φ : ℝ → Ω → Ω} (h0 : ∀ x, φ 0 x = x)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φ (s + t) x = φ t (φ s x))
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ)
    {A : Set Ω} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun N : ℕ ↦
        (N : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(N : ℝ),
          (flowErgodicComponentKernel μ φ ω).real (A ∩ φ t ⁻¹' A))
        atTop (𝓝 (((flowErgodicComponentKernel μ φ ω).real A) ^ 2)) := by
  let κ : Kernel Ω Ω := flowErgodicComponentKernel μ φ
  let f : Ω → ℝ := A.indicator fun _ ↦ (1 : ℝ)
  let g : Ω → ℝ := fun ω ↦ (κ ω).real A
  have hf_meas : Measurable f := measurable_const.indicator hA
  have hf_int : Integrable f μ := (integrable_const (1 : ℝ)).indicator hA
  have hce_g : μ[f | semiflowInvariants φ] =ᵐ[μ] g := by
    filter_upwards [condExp_semiflowInvariants_ae_eq_integral_flowErgodicComponentKernel φ hf_int]
      with ω hω
    rw [hω]
    simpa only [f, g, smul_eq_mul, mul_one] using integral_indicator_const (1 : ℝ) hA
  have hbirk_μ : ∀ᵐ y ∂(κ ∘ₘ μ),
      Tendsto (fun T : ℝ ↦ flowBirkhoffAverage φ f T y) atTop (𝓝 (g y)) := by
    rw [flowErgodicComponentKernel_comp_self μ φ]
    filter_upwards [ae_tendsto_flowBirkhoffAverage_condExp h0 hadd hφ_meas hφ_mp hf_int, hce_g]
      with y hy hgy
    rwa [hgy] at hy
  filter_upwards [Measure.ae_ae_of_ae_comp hbirk_μ,
    ae_fiber_const_flowErgodicComponentKernel_real φ hA] with ω hω_birk hω_const
  have hpt : ∀ᵐ y ∂(κ ω),
      Tendsto (fun N : ℕ ↦ f y * flowBirkhoffAverage φ f (N : ℝ) y) atTop (𝓝 (f y * g ω)) := by
    filter_upwards [hω_birk, hω_const] with y hy hgy
    dsimp only [g, κ] at hy ⊢
    rw [hgy] at hy
    exact (hy.comp tendsto_natCast_atTop_atTop).const_mul (f y)
  have hba_sm : ∀ N : ℕ, StronglyMeasurable (fun y ↦ f y * flowBirkhoffAverage φ f (N : ℝ) y) :=
    fun N ↦ by
      have hjoint : StronglyMeasurable (Function.uncurry fun t y ↦ f (φ t y)) :=
        (hf_meas.comp hφ_meas).stronglyMeasurable
      have hmeas_int : StronglyMeasurable (fun y ↦ ∫ t in Set.Ioc (0 : ℝ) (N : ℝ), f (φ t y)) :=
        hjoint.integral_prod_left (μ := volume.restrict (Set.Ioc (0 : ℝ) (N : ℝ)))
      have hfn_eq : (fun y ↦ f y * flowBirkhoffAverage φ f (N : ℝ) y) =
          fun y ↦ f y * ((N : ℝ)⁻¹ * ∫ t in Set.Ioc (0 : ℝ) (N : ℝ), f (φ t y)) := by
        ext y
        rw [flowBirkhoffAverage_def, flowOrbitalIntegral_def, smul_eq_mul,
          intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
      rw [hfn_eq]
      exact hf_meas.stronglyMeasurable.mul (hmeas_int.const_mul (N : ℝ)⁻¹)
  have hba_bound : ∀ (N : ℕ) (y : Ω), ‖f y * flowBirkhoffAverage φ f (N : ℝ) y‖ ≤ 1 := fun N y ↦ by
    have hf_le : ∀ z : Ω, |f z| ≤ 1 := fun z ↦ by by_cases hz : z ∈ A <;> simp [f, hz]
    have havg_le : |flowBirkhoffAverage φ f (N : ℝ) y| ≤ 1 := by
      rcases eq_or_ne N 0 with rfl | hN
      · simp
      · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
        rw [flowBirkhoffAverage_def, flowOrbitalIntegral_def, smul_eq_mul, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
        have hnorm_le : |∫ t in (0 : ℝ)..(N : ℝ), f (φ t y)| ≤ (N : ℝ) := by
          have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
            (b := (N : ℝ)) (C := (1 : ℝ)) fun t _ ↦ by
              rw [Real.norm_eq_abs]; exact hf_le (φ t y)
          simpa [Real.norm_eq_abs, abs_of_nonneg hN_pos.le] using this
        exact (mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr hN_pos.le)).trans_eq
          (inv_mul_cancel₀ hN_pos.ne')
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hf_le y) havg_le (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun N ↦ (hba_sm N).aestronglyMeasurable) (integrable_const (1 : ℝ))
    (fun N ↦ Eventually.of_forall (hba_bound N)) hpt
  have hlim_val : ∫ y, f y * g ω ∂(κ ω) = ((κ ω).real A) ^ 2 := by
    rw [integral_mul_const]
    have hf_int_ω : ∫ y, f y ∂(κ ω) = (κ ω).real A := by
      simpa only [f, smul_eq_mul, mul_one] using integral_indicator_const (1 : ℝ) hA
    rw [hf_int_ω]
    exact (sq ((κ ω).real A)).symm
  have hterm_val : ∀ N : ℕ,
      ∫ y, f y * flowBirkhoffAverage φ f (N : ℝ) y ∂(κ ω) =
        (N : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(N : ℝ), (κ ω).real (A ∩ φ t ⁻¹' A) :=
    fun N ↦ integral_mul_flowBirkhoffAverage_eq_cesaro (ν := κ ω) hφ_meas hA N
  exact (hlim_val ▸ hdom).congr hterm_val

/-- **Almost-everywhere semiflow ergodicity of flow ergodic component fibers.** For a continuous
flow $\Phi : \mathbb{R} \to \Omega \to \Omega$ preserving a finite Borel measure $\mu$ on a
standard Borel space $\Omega$ with `HasOuterApproxClosed`, for $\mu$-almost every
$\omega \in \Omega$, $\Phi$ is an ergodic semiflow with respect to
`flowErgodicComponentKernel μ Φ ω`. -/
theorem ae_isErgodicSemiflow_flowErgodicComponentKernel [TopologicalSpace Ω] [BorelSpace Ω]
    [HasOuterApproxClosed Ω] [IsFiniteMeasure μ] (Φ : Flow ℝ Ω)
    (hΦ : ∀ t : ℝ, MeasurePreserving (Φ t) μ μ) :
    ∀ᵐ ω ∂μ, IsErgodicSemiflow Φ (flowErgodicComponentKernel μ Φ ω) := by
  let 𝒜 : Set (Set Ω) := generateSetAlgebra (MeasurableSpace.countableGeneratingSet Ω)
  have h𝒜 : IsSetAlgebra 𝒜 := isSetAlgebra_generateSetAlgebra
  have h𝒜_count : 𝒜.Countable :=
    countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  have h𝒜_gen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace Ω› :=
    generateFrom_generateSetAlgebra_eq.trans MeasurableSpace.generateFrom_countableGeneratingSet
  have hall : ∀ᵐ ω ∂μ, ∀ A ∈ 𝒜,
      Tendsto (fun N : ℕ ↦
        (N : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(N : ℝ),
          (flowErgodicComponentKernel μ Φ ω).real (A ∩ Φ t ⁻¹' A))
        atTop (𝓝 (((flowErgodicComponentKernel μ Φ ω).real A) ^ 2)) :=
    (ae_ball_iff h𝒜_count).mpr fun A hA ↦
      ae_tendsto_cesaro_flowErgodicComponentKernel_inter Φ.map_zero_apply
        (fun _ _ _ _ x ↦ by rw [add_comm, Φ.map_add]) Φ.cont'.measurable (fun t _ ↦ hΦ t)
        (h𝒜_gen ▸ MeasurableSpace.measurableSet_generateFrom hA)
  filter_upwards [ae_measurePreserving_flowErgodicComponentKernel Φ hΦ, hall] with ω hmp hces
  exact (MeasurePreserving.isErgodicSemiflow_prob_iff_tendsto_cesaro_of_generateFrom_isSetAlgebra
    Φ.map_zero_apply (fun _ _ _ _ x ↦ by rw [add_comm, Φ.map_add]) Φ.cont'.measurable
    (fun t _ ↦ hmp t) h𝒜 h𝒜_gen).mpr hces

/-- **Fiberwise continuous-time Birkhoff ergodic limit.** If a jointly measurable semiflow
$\phi : \mathbb{R} \to \Omega \to \Omega$ preserves a finite measure $\mu$ on a standard Borel space
$\Omega$, then for every Bochner-integrable observable $f : \Omega \to E$ into a real Banach space
$E$, for $\mu$-almost every $\omega \in \Omega$, the time averages $A_T^\phi f(\omega)$ converge to
$\int_\Omega f(y)\,\kappa_{\mu, \phi}(\omega, \mathrm{d}y)$ as $T \to +\infty$. -/
theorem ae_tendsto_flowBirkhoffAverage_integral_flowErgodicComponentKernel [IsFiniteMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : ℝ → Ω → Ω} (h0 : ∀ x, φ 0 x = x)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φ (s + t) x = φ t (φ s x))
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ)
    {f : Ω → E} (hf : Integrable f μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun T : ℝ ↦ flowBirkhoffAverage φ f T ω) atTop
      (𝓝 (∫ y, f y ∂(flowErgodicComponentKernel μ φ ω))) := by
  filter_upwards [ae_tendsto_flowBirkhoffAverage_condExp h0 hadd hφ_meas hφ_mp hf,
    condExp_semiflowInvariants_ae_eq_integral_flowErgodicComponentKernel φ hf] with ω hlim hce
  rwa [hce] at hlim

end FiberErgodicity

section MixingMeasureErgodicity

/-- **Giry measurability of flow-invariant ergodic probability measures.** On a countably generated
Borel space $\Omega$ with `HasOuterApproxClosed`, for any continuous flow $\Phi : \mathbb{R} \to
\Omega \to \Omega$, the set of $\Phi$-invariant, $\Phi$-ergodic probability measures is measurable
in `MeasureTheory.ProbabilityMeasure Ω`. -/
theorem measurableSet_flowInvariant_isErgodicSemiflow_probabilityMeasure {Ω : Type*}
    [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] [HasOuterApproxClosed Ω] (Φ : Flow ℝ Ω) :
    MeasurableSet {P : ProbabilityMeasure Ω |
      (∀ t : ℝ, MeasurePreserving (Φ t) (P : Measure Ω) (P : Measure Ω)) ∧
        IsErgodicSemiflow Φ (P : Measure Ω)} := by
  let 𝒜 : Set (Set Ω) := generateSetAlgebra (MeasurableSpace.countableGeneratingSet Ω)
  have h𝒜 : IsSetAlgebra 𝒜 := isSetAlgebra_generateSetAlgebra
  have h𝒜_count : 𝒜.Countable :=
    countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  have h𝒜_gen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace Ω› :=
    generateFrom_generateSetAlgebra_eq.trans MeasurableSpace.generateFrom_countableGeneratingSet
  have h𝒜_meas : ∀ ⦃A : Set Ω⦄, A ∈ 𝒜 → MeasurableSet A := fun A hA ↦
    h𝒜_gen ▸ MeasurableSpace.measurableSet_generateFrom hA
  have hchar :
      {P : ProbabilityMeasure Ω |
        (∀ t : ℝ, MeasurePreserving (Φ t) (P : Measure Ω) (P : Measure Ω)) ∧
          IsErgodicSemiflow Φ (P : Measure Ω)} =
        (⋂ q : ℚ, ⋂ A ∈ 𝒜,
          {P : ProbabilityMeasure Ω | (P : Measure Ω) (Φ (q : ℝ) ⁻¹' A) = (P : Measure Ω) A}) ∩
          ⋂ A ∈ 𝒜, {P : ProbabilityMeasure Ω |
            Tendsto (fun N : ℕ ↦
              (N : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(N : ℝ), (P : Measure Ω).real (A ∩ Φ t ⁻¹' A))
              atTop (𝓝 (((P : Measure Ω).real A) ^ 2))} := by
    ext P
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    refine ⟨fun ⟨hmp, herg⟩ ↦ ⟨fun q A hA ↦ (hmp (q : ℝ)).measure_preimage
        (h𝒜_meas hA).nullMeasurableSet,
      (MeasurePreserving.isErgodicSemiflow_prob_iff_tendsto_cesaro_of_generateFrom_isSetAlgebra
        Φ.map_zero_apply (fun _ _ _ _ x ↦ by rw [add_comm, Φ.map_add]) Φ.cont'.measurable
        (fun t _ ↦ hmp t) h𝒜 h𝒜_gen).mp herg⟩, ?_⟩
    rintro ⟨hinv_q, hces⟩
    have hmp_q : ∀ q : ℚ, MeasurePreserving (Φ (q : ℝ)) (P : Measure Ω) (P : Measure Ω) :=
      fun q ↦ ⟨(Φ.continuous_toFun (q : ℝ)).measurable,
        ext_of_generate_finite 𝒜 h𝒜_gen.symm h𝒜.isSetRing.isSetSemiring.isPiSystem
          (fun A hA ↦ by
            rw [Measure.map_apply (Φ.continuous_toFun _).measurable (h𝒜_meas hA)]
            exact hinv_q q A hA)
          (by simp)⟩
    have hmp : ∀ t : ℝ, MeasurePreserving (Φ t) (P : Measure Ω) (P : Measure Ω) :=
      measurePreserving_flow_of_rat Φ hmp_q
    exact ⟨hmp,
      (MeasurePreserving.isErgodicSemiflow_prob_iff_tendsto_cesaro_of_generateFrom_isSetAlgebra
        Φ.map_zero_apply (fun _ _ _ _ x ↦ by rw [add_comm, Φ.map_add]) Φ.cont'.measurable
        (fun t _ ↦ hmp t) h𝒜 h𝒜_gen).mpr hces⟩
  rw [hchar]
  refine MeasurableSet.inter
    (MeasurableSet.iInter fun q ↦ MeasurableSet.biInter h𝒜_count fun A hA ↦ ?_)
    (MeasurableSet.biInter h𝒜_count fun A hA ↦ ?_)
  · exact measurableSet_eq_fun
      (TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply
        ((Φ.continuous_toFun (q : ℝ)).measurable (h𝒜_meas hA)))
      (TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply (h𝒜_meas hA))
  · refine MeasureTheory.measurableSet_tendsto_fun (fun N ↦ ?_) ?_
    · let f : Ω → ℝ := A.indicator fun _ ↦ (1 : ℝ)
      let g : Ω → ℝ := fun x ↦ f x * flowOrbitalIntegral Φ f (N : ℝ) x
      have hf_meas : Measurable f := measurable_const.indicator (h𝒜_meas hA)
      have hf_nn : ∀ z : Ω, 0 ≤ f z := fun z ↦ by
        by_cases hz : z ∈ A <;> simp [f, hz]
      have hg_sm : StronglyMeasurable g := by
        have hjoint : StronglyMeasurable (Function.uncurry fun t x ↦ f (Φ t x)) :=
          (hf_meas.comp Φ.cont'.measurable).stronglyMeasurable
        have hint_sm : StronglyMeasurable (fun x ↦ ∫ t in Set.Ioc (0 : ℝ) (N : ℝ), f (Φ t x)) :=
          hjoint.integral_prod_left (μ := volume.restrict (Set.Ioc (0 : ℝ) (N : ℝ)))
        have hfb_sm : StronglyMeasurable (fun x ↦ flowOrbitalIntegral Φ f (N : ℝ) x) := by
          simpa only [flowOrbitalIntegral_def, intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
            using hint_sm
        exact hf_meas.stronglyMeasurable.mul hfb_sm
      have hg_nn : ∀ x : Ω, 0 ≤ g x := fun x ↦ by
        refine mul_nonneg (hf_nn x) ?_
        rw [flowOrbitalIntegral_def]
        exact intervalIntegral.integral_nonneg (Nat.cast_nonneg N) fun t _ ↦ hf_nn (Φ t x)
      have heq : (fun P : ProbabilityMeasure Ω ↦
          (N : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(N : ℝ), (P : Measure Ω).real (A ∩ Φ t ⁻¹' A)) =
          fun P : ProbabilityMeasure Ω ↦
            (N : ℝ)⁻¹ * (∫⁻ x, ENNReal.ofReal (g x) ∂(P : Measure Ω)).toReal := by
        ext P
        have hg_bd : ∀ x : Ω, ‖g x‖ ≤ (N : ℝ) := fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn x)]
          have hf_le : f x ≤ 1 := by by_cases hx : x ∈ A <;> simp [f, hx]
          have hcont_t : Measurable (fun t : ℝ ↦ f (Φ t x)) :=
            hf_meas.comp (Φ.cont'.measurable.comp (measurable_id.prodMk measurable_const))
          have horb_int : IntervalIntegrable (fun t ↦ f (Φ t x)) volume 0 (N : ℝ) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg N)).mpr
              (Integrable.of_bound hcont_t.aestronglyMeasurable 1 (Eventually.of_forall fun t ↦ by
                rw [Real.norm_eq_abs]; by_cases ht : Φ t x ∈ A <;> simp [f, ht]))
          have horb_le : flowOrbitalIntegral Φ f (N : ℝ) x ≤ (N : ℝ) := by
            rw [flowOrbitalIntegral_def]
            simpa using intervalIntegral.integral_mono_on (Nat.cast_nonneg N) horb_int
              (intervalIntegrable_const (c := (1 : ℝ))) fun t _ ↦ by
                by_cases ht : Φ t x ∈ A <;> simp [f, ht]
          calc g x = f x * flowOrbitalIntegral Φ f (N : ℝ) x := rfl
            _ ≤ 1 * flowOrbitalIntegral Φ f (N : ℝ) x :=
              mul_le_mul_of_nonneg_right hf_le (by
                rw [flowOrbitalIntegral_def]
                exact intervalIntegral.integral_nonneg (Nat.cast_nonneg N) fun t _ ↦ hf_nn (Φ t x))
            _ ≤ N := by linarith
        have hg_int_P : Integrable g (P : Measure Ω) :=
          Integrable.of_bound hg_sm.aestronglyMeasurable (N : ℝ) (Eventually.of_forall hg_bd)
        rw [← integral_mul_flowBirkhoffAverage_eq_cesaro (ν := (P : Measure Ω))
            Φ.cont'.measurable (h𝒜_meas hA) N,
          show (fun x ↦ f x * flowBirkhoffAverage Φ f (N : ℝ) x) =
            fun x ↦ (N : ℝ)⁻¹ * g x from funext fun x ↦ by
              rw [flowBirkhoffAverage_def, smul_eq_mul]; ring,
          integral_const_mul, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn)
            hg_sm.aestronglyMeasurable]
      rw [heq]
      exact measurable_const.mul (ENNReal.measurable_toReal.comp
        ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hg_sm.measurable)).comp
          measurable_subtype_coe))
    · exact (TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply_toReal
        (h𝒜_meas hA)).pow_const 2

/-- **Almost-everywhere semiflow ergodicity under the flow ergodic mixing measure.** For a
continuous flow $\Phi : \mathbb{R} \to \Omega \to \Omega$ preserving a finite Borel measure $\mu$
on a standard Borel space $\Omega$ with `HasOuterApproxClosed`, $\Phi$ is an ergodic semiflow for
`flowErgodicMixingMeasure μ Φ`-almost every probability measure. -/
theorem ae_isErgodicSemiflow_flowErgodicMixingMeasure {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [StandardBorelSpace Ω] [HasOuterApproxClosed Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (Φ : Flow ℝ Ω)
    (hΦ : ∀ t : ℝ, MeasurePreserving (Φ t) μ μ) :
    ∀ᵐ P : ProbabilityMeasure Ω ∂(flowErgodicMixingMeasure μ Φ),
      IsErgodicSemiflow Φ (P : Measure Ω) := by
  have hall : ∀ᵐ P : ProbabilityMeasure Ω ∂(flowErgodicMixingMeasure μ Φ),
      (∀ t : ℝ, MeasurePreserving (Φ t) (P : Measure Ω) (P : Measure Ω)) ∧
        IsErgodicSemiflow Φ (P : Measure Ω) := by
    rw [flowErgodicMixingMeasure_def, ae_map_iff
      (measurable_flowErgodicComponentProbMeasure μ Φ).aemeasurable
      (measurableSet_flowInvariant_isErgodicSemiflow_probabilityMeasure Φ)]
    exact (ae_measurePreserving_flowErgodicComponentKernel Φ hΦ).and
      (ae_isErgodicSemiflow_flowErgodicComponentKernel Φ hΦ)
  exact hall.mono fun _ h ↦ h.2

end MixingMeasureErgodicity

end GeneratingSetAlgebraAndErgodicity

section FlowJacobsDisintegration

section BinHelpers

variable {Ω : Type*}

private noncomputable def binUnit (N : ℕ) (x : ℝ) : Fin (N + 1) :=
  ⟨min N ⌊(N : ℝ) * x⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

private lemma binUnit_bounds {N : ℕ} (hN : 0 < N) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((binUnit N x).1 : ℝ) / N ≤ x ∧ x ≤ (((binUnit N x).1 : ℝ) + 1) / N := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  dsimp only [binUnit]; rcases le_or_gt N ⌊(N : ℝ) * x⌋₊ with hge | hlt
  · rw [min_eq_left hge]
    have hfl : (N : ℝ) ≤ (N : ℝ) * x := (Nat.cast_le.mpr hge).trans (Nat.floor_le (by positivity))
    rw [show x = 1 from le_antisymm hx1 (by nlinarith), div_self hNr.ne']
    exact ⟨le_rfl, (one_le_div hNr).mpr (by linarith)⟩
  · rw [min_eq_right hlt.le, div_le_iff₀ hNr, le_div_iff₀ hNr, mul_comm _ (N : ℝ)]
    exact ⟨Nat.floor_le (by positivity), (Nat.lt_floor_add_one _).le⟩

private lemma measurable_binUnit {m : MeasurableSpace Ω} (N : ℕ) {f : Ω → ℝ}
    (hf : Measurable[m] f) : @Measurable Ω (Fin (N + 1)) m ⊤ (fun ω ↦ binUnit N (f ω)) := by
  intro s _
  have hpre : (fun ω ↦ binUnit N (f ω)) ⁻¹' s =
      ⋃ c ∈ s, (fun ω ↦ min N ⌊(N : ℝ) * f ω⌋₊) ⁻¹' {c.1} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨binUnit N (f ω), h, rfl⟩,
      fun ⟨c, hc, hval⟩ ↦ by convert hc; exact Fin.ext hval⟩
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable s) fun c _ ↦
    ((measurable_from_top (f := fun k : ℕ ↦ min N k)).comp
      (Nat.measurable_floor.comp (measurable_const.mul hf))) (measurableSet_singleton c.1)

end BinHelpers

section PartitionHelpers

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma sum_measureReal_inter_parts {μ : Measure Ω} [IsFiniteMeasure μ]
    {P : Finpartition (Set.univ : Set Ω)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {B : Set Ω} (hB : MeasurableSet B) :
    ∑ A ∈ P.parts, μ.real (A ∩ B) = μ.real B := by
  have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
  have hunion : (⋃ A ∈ P.parts, A ∩ B) = B :=
    Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right) fun x hxB ↦
      let ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
      Set.mem_iUnion₂.mpr ⟨A, hA, hxA, hxB⟩
  conv_rhs => rw [← hunion]
  exact (measureReal_biUnion_finset (μ := μ) (f := fun A ↦ A ∩ B)
    (fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
    (fun A hA ↦ (hP A hA).inter hB)).symm

private lemma cond_real_apply {μ : Measure Ω} {E A : Set Ω} (hE : MeasurableSet E) :
    (ProbabilityTheory.cond μ E).real A = μ.real (A ∩ E) / μ.real E := by
  rw [Measure.real, ProbabilityTheory.cond_apply hE, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← Measure.real, ← Measure.real, div_eq_inv_mul, Set.inter_comm]

private lemma isProbabilityMeasure_cond_of_ne_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    {E : Set Ω} (hE0 : μ E ≠ 0) : IsProbabilityMeasure (ProbabilityTheory.cond μ E) :=
  ⟨by rw [ProbabilityTheory.cond, FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply_univ,
    smul_eq_mul, ENNReal.inv_mul_cancel hE0 (measure_ne_top μ E)]⟩

private lemma measurePreserving_cond_of_semiflowInvariants {μ : Measure Ω} {φ : ℝ → Ω → Ω}
    (h1 : MeasurePreserving (φ 1) μ μ) {E : Set Ω}
    (hE : MeasurableSet[semiflowInvariants φ] E) :
    MeasurePreserving (φ 1) (ProbabilityTheory.cond μ E) (ProbabilityTheory.cond μ E) := by
  have hE1 : MeasurableSet[MeasurableSpace.invariants (φ 1)] E :=
    semiflowInvariants_le_invariants zero_le_one E hE
  refine ⟨h1.measurable, ?_⟩
  ext A hA
  have hpre : E ∩ φ 1 ⁻¹' A = φ 1 ⁻¹' (E ∩ A) := by rw [Set.preimage_inter, hE1.2]
  rw [Measure.map_apply h1.measurable hA, ProbabilityTheory.cond_apply hE1.1,
    ProbabilityTheory.cond_apply hE1.1, hpre,
    h1.measure_preimage (hE1.1.inter hA).nullMeasurableSet]

end PartitionHelpers

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]

private lemma ae_measurePreserving_time_flowErgodicComponentKernel {μ : Measure Ω}
    [IsFiniteMeasure μ] {φ : ℝ → Ω → Ω} {t : ℝ} (ht : 0 ≤ t)
    (ht_mp : MeasurePreserving (φ t) μ μ) :
    ∀ᵐ ω ∂μ, MeasurePreserving (φ t)
      (flowErgodicComponentKernel μ φ ω) (flowErgodicComponentKernel μ φ ω) := by
  have hmap := TauCeti.Probability.map_condExpKernel_ae_eq_of_invariant
    (m := semiflowInvariants φ) ht_mp fun s hs ↦ by
      rw [(measurableSet_semiflowInvariants_iff.mp hs).2 t ht]
  filter_upwards [hmap] with ω hω
  rw [flowErgodicComponentKernel_apply]
  exact ⟨ht_mp.measurable, hω⟩

private lemma measurable_semiflowInvariants_partitionEntropy_flowErgodicComponent
    {μ : Measure Ω} [IsFiniteMeasure μ] (φ : ℝ → Ω → Ω)
    {P : Finpartition (Set.univ : Set Ω)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    Measurable[semiflowInvariants φ]
      (fun ω ↦ partitionEntropy (flowErgodicComponentKernel μ φ ω) P) := by
  simp_rw [partitionEntropy_def]
  refine Finset.measurable_sum (m := semiflowInvariants φ) P.parts fun A hA ↦ ?_
  exact Real.continuous_negMulLog.measurable.comp (ENNReal.measurable_toReal.comp
    (measurable_semiflowInvariants_flowErgodicComponentKernel_apply μ φ (hP A hA)))

private lemma integrable_flowErgodicComponent_real {μ : Measure Ω} [IsFiniteMeasure μ]
    (φ : ℝ → Ω → Ω) {B : Set Ω} (hB : MeasurableSet B) :
    Integrable (fun ω ↦ (flowErgodicComponentKernel μ φ ω).real B) μ :=
  Integrable.of_bound ((ENNReal.measurable_toReal.comp
    (measurable_semiflowInvariants_flowErgodicComponentKernel_apply μ φ hB)).mono
    (semiflowInvariants_le φ) le_rfl).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ B)).trans_eq probReal_univ)

private lemma integrable_partitionEntropy_flowErgodicComponent {μ : Measure Ω} [IsFiniteMeasure μ]
    (φ : ℝ → Ω → Ω) {R : Finpartition (Set.univ : Set Ω)} (hR : ∀ B ∈ R.parts, MeasurableSet B) :
    Integrable (fun ω ↦ partitionEntropy (flowErgodicComponentKernel μ φ ω) R) μ :=
  Integrable.of_bound
    ((measurable_semiflowInvariants_partitionEntropy_flowErgodicComponent φ hR).mono
      (semiflowInvariants_le φ) le_rfl).aestronglyMeasurable
    (max 0 (Real.log R.parts.card))
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (partitionEntropy_nonneg _)]
      exact (partitionEntropy_le_log_card hR).trans (le_max_right _ _))

/-- For every measurable finite partition $P$ and $\phi : \mathbb{R} \to \Omega \to \Omega$ with
$\phi_1$ measurable on a standard Borel space,
$\omega \mapsto h_{\kappa_{\mu, \phi}(\omega)}(\phi_1, P)$ is measurable with respect to
`MeasureTheory.semiflowInvariants φ`. -/
theorem measurable_semiflowInvariants_dynamicalPartitionEntropy_flowErgodicComponent
    {μ : Measure Ω} [IsFiniteMeasure μ] {φ : ℝ → Ω → Ω} (h1 : Measurable (φ 1))
    {P : Finpartition (Set.univ : Set Ω)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    Measurable[semiflowInvariants φ]
      (fun ω ↦ dynamicalPartitionEntropy (φ 1) (flowErgodicComponentKernel μ φ ω) P) := by
  let g : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal
    (partitionEntropy (flowErgodicComponentKernel μ φ ω)
      (P.dynamicalRefinement (φ 1) (n + 1)) / ((n + 1 : ℕ) : ℝ))
  have hg_meas (n : ℕ) : Measurable[semiflowInvariants φ] (g n) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_semiflowInvariants_partitionEntropy_flowErgodicComponent
        φ (fun _ hC ↦ P.measurableSet_of_mem_dynamicalRefinement hP h1 (n + 1) hC)).div_const _)
  have hinf_eq :
      (fun ω ↦ dynamicalPartitionEntropy (φ 1) (flowErgodicComponentKernel μ φ ω) P) =
        fun ω ↦ (⨅ n : ℕ, g n ω).toReal := by
    ext ω; let ν := flowErgodicComponentKernel μ φ ω
    have hnn (n : ℕ) : 0 ≤ partitionEntropy ν (P.dynamicalRefinement (φ 1) (n + 1)) /
        ((n + 1 : ℕ) : ℝ) :=
      div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg _)
    have hbdd : BddBelow ((fun n : ℕ ↦ partitionEntropy ν (P.dynamicalRefinement (φ 1) n) /
        (n : ℝ)) '' Set.Ici 1) :=
      ⟨0, by rintro _ ⟨k, _, rfl⟩; exact div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg k)⟩
    have hof : ENNReal.ofReal (dynamicalPartitionEntropy (φ 1) ν P) = ⨅ n : ℕ, g n ω := by
      refine le_antisymm (le_iInf fun n ↦ ENNReal.ofReal_le_ofReal ?_) ?_
      · rw [dynamicalPartitionEntropy_def]
        exact csInf_le hbdd ⟨n + 1, Set.mem_Ici.mpr (Nat.le_add_left 1 n), rfl⟩
      · have hlt : (⨅ n : ℕ, g n ω) ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf_le (fun n ↦ g n ω) 0)
        rw [← ENNReal.ofReal_toReal hlt]; refine ENNReal.ofReal_le_ofReal ?_
        rw [dynamicalPartitionEntropy_def]
        refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
        rintro _ ⟨m, hm, rfl⟩
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Set.mem_Ici.mp hm)
        simpa only [g, Nat.add_comm 1 n] using
          ENNReal.toReal_le_of_le_ofReal (hnn n) (iInf_le (fun k ↦ g k ω) n)
    rw [← hof, ENNReal.toReal_ofReal (dynamicalPartitionEntropy_nonneg (φ 1) P)]
  rw [hinf_eq]
  exact ENNReal.measurable_toReal.comp
    (Measurable.iInf (mδ := semiflowInvariants φ) hg_meas)

/-- On a standard Borel probability space with $\phi_1$ preserving $\mu$, the fiberwise time-one
dynamical partition entropy $\omega \mapsto h_{\kappa_{\mu, \phi}(\omega)}(\phi_1, P)$ is
integrable. -/
theorem integrable_dynamicalPartitionEntropy_flowErgodicComponent {μ : Measure Ω}
    [IsProbabilityMeasure μ] {φ : ℝ → Ω → Ω} (h1 : MeasurePreserving (φ 1) μ μ)
    {P : Finpartition (Set.univ : Set Ω)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    Integrable
      (fun ω ↦ dynamicalPartitionEntropy (φ 1) (flowErgodicComponentKernel μ φ ω) P) μ := by
  have hmeas : Measurable
      (fun ω ↦ dynamicalPartitionEntropy (φ 1) (flowErgodicComponentKernel μ φ ω) P) :=
    (measurable_semiflowInvariants_dynamicalPartitionEntropy_flowErgodicComponent
      h1.measurable hP).mono (semiflowInvariants_le φ) le_rfl
  refine Integrable.of_bound hmeas.aestronglyMeasurable (max 0 (Real.log P.parts.card)) ?_
  filter_upwards [ae_measurePreserving_time_flowErgodicComponentKernel zero_le_one h1] with ω hmp
  rw [Real.norm_eq_abs, abs_of_nonneg (dynamicalPartitionEntropy_nonneg (φ 1) P)]
  exact ((hmp.dynamicalPartitionEntropy_le_partitionEntropy hP).trans
    (partitionEntropy_le_log_card hP)).trans (le_max_right _ _)

private lemma tendsto_setIntegral_partitionEntropy_flowErgodicComponent_div {μ : Measure Ω}
    [IsProbabilityMeasure μ] {φ : ℝ → Ω → Ω} (h1 : MeasurePreserving (φ 1) μ μ)
    {P : Finpartition (Set.univ : Set Ω)} (hP : ∀ A ∈ P.parts, MeasurableSet A) (E : Set Ω) :
    Tendsto (fun m : ℕ ↦ ∫ ω in E, partitionEntropy (flowErgodicComponentKernel μ φ ω)
          (P.dynamicalRefinement (φ 1) m) / (m : ℝ) ∂μ) atTop
      (𝓝 (∫ ω in E, dynamicalPartitionEntropy (φ 1) (flowErgodicComponentKernel μ φ ω) P ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ max 0 (Real.log P.parts.card))
    (fun m ↦ ((measurable_semiflowInvariants_partitionEntropy_flowErgodicComponent φ
      (fun _ hC ↦ P.measurableSet_of_mem_dynamicalRefinement hP h1.measurable m hC)).div_const
      (m : ℝ)).mono (semiflowInvariants_le φ) le_rfl |>.aestronglyMeasurable)
    (integrable_const _) (fun m ↦ ?_) (by
      filter_upwards
        [ae_restrict_of_ae (ae_measurePreserving_time_flowErgodicComponentKernel zero_le_one h1)]
        with ω hmp
      exact hmp.tendsto_partitionEntropy_div hP)
  filter_upwards
    [ae_restrict_of_ae (ae_measurePreserving_time_flowErgodicComponentKernel zero_le_one h1)]
    with ω hmp
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg m))]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hsub : ∀ n : ℕ, partitionEntropy (flowErgodicComponentKernel μ φ ω)
        (P.dynamicalRefinement (φ 1) n) ≤
        (n : ℝ) * partitionEntropy (flowErgodicComponentKernel μ φ ω) P := by
      have h := hmp.subadditive_partitionEntropy hP
      intro n; induction n with
      | zero => simp
      | succ k ih =>
        have hstep := h k 1; dsimp only at hstep; rw [Finpartition.dynamicalRefinement_one] at hstep
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; exact hstep.trans (add_le_add ih le_rfl)
    exact ((div_le_iff₀ hm_pos).mpr ((hsub m).trans_eq (mul_comm _ _))).trans
      ((partitionEntropy_le_log_card hP).trans (le_max_right _ _))

private lemma setIntegral_flowErgodicComponentKernel_real {μ : Measure Ω} [IsFiniteMeasure μ]
    {φ : ℝ → Ω → Ω} {B E : Set Ω} (hB : MeasurableSet B)
    (hE : MeasurableSet[semiflowInvariants φ] E) :
    ∫ ω in E, (flowErgodicComponentKernel μ φ ω).real B ∂μ = μ.real (B ∩ E) := by
  have hE_meas : MeasurableSet E := semiflowInvariants_le φ E hE
  have hcongr : (fun ω ↦ (flowErgodicComponentKernel μ φ ω).real B) =ᵐ[μ]
      μ[B.indicator (fun _ ↦ (1 : ℝ)) | semiflowInvariants φ] := by
    filter_upwards [condExp_semiflowInvariants_ae_eq_integral_flowErgodicComponentKernel (μ := μ) φ
      ((integrable_const (1 : ℝ)).indicator hB)] with ω hω
    rw [hω, integral_indicator_const _ hB, smul_eq_mul, mul_one]
  rw [setIntegral_congr_ae hE_meas (hcongr.mono fun _ h _ ↦ h),
    setIntegral_condExp (semiflowInvariants_le φ)
      ((integrable_const (1 : ℝ)).indicator hB) hE,
    setIntegral_indicator hB, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]

private lemma setIntegral_partitionEntropy_flowErgodicComponent_le {μ : Measure Ω}
    [IsFiniteMeasure μ] {φ : ℝ → Ω → Ω} {R : Finpartition (Set.univ : Set Ω)}
    (hR : ∀ B ∈ R.parts, MeasurableSet B) {E : Set Ω} (hE : MeasurableSet[semiflowInvariants φ] E) :
    ∫ ω in E, partitionEntropy (flowErgodicComponentKernel μ φ ω) R ∂μ ≤
      μ.real E * partitionEntropy (ProbabilityTheory.cond μ E) R := by
  by_cases hE0 : μ E = 0
  · have hEr : μ.real E = 0 := by simp [Measure.real, hE0]
    rw [setIntegral_measure_zero _ hE0, hEr, zero_mul]
  · have : IsProbabilityMeasure (ProbabilityTheory.cond μ E) :=
      isProbabilityMeasure_cond_of_ne_zero hE0
    have hE_meas : MeasurableSet E := semiflowInvariants_le φ E hE
    have hEr_pos : 0 < μ.real E := ENNReal.toReal_pos hE0 (measure_ne_top μ E)
    have hnml_bdd {B : Set Ω} (ω : Ω) :
        ‖Real.negMulLog ((flowErgodicComponentKernel μ φ ω).real B)‖ ≤ 1 := by
      have h0 : 0 ≤ (flowErgodicComponentKernel μ φ ω).real B := measureReal_nonneg
      have h1 : (flowErgodicComponentKernel μ φ ω).real B ≤ 1 :=
        (measureReal_mono (Set.subset_univ B)).trans_eq probReal_univ
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.negMulLog_nonneg h0 h1)]
      linarith [Real.negMulLog_le_one_sub_self h0]
    have hg_meas (B : Set Ω) (hB : B ∈ R.parts) :
        Measurable (fun ω ↦ (flowErgodicComponentKernel μ φ ω).real B) :=
      (ENNReal.measurable_toReal.comp
        (measurable_semiflowInvariants_flowErgodicComponentKernel_apply μ φ (hR B hB))).mono
        (semiflowInvariants_le φ) le_rfl
    have hpart (B : Set Ω) (hB : B ∈ R.parts) :
        ∫ ω in E, Real.negMulLog ((flowErgodicComponentKernel μ φ ω).real B) ∂μ ≤
          μ.real E * Real.negMulLog ((ProbabilityTheory.cond μ E).real B) := by
      let g : Ω → ℝ := fun ω ↦ (flowErgodicComponentKernel μ φ ω).real B
      have hg_int : Integrable g (ProbabilityTheory.cond μ E) :=
        Integrable.of_bound (hg_meas B hB).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
          exact (measureReal_mono (Set.subset_univ B)).trans_eq probReal_univ)
      have hng_int : Integrable (Real.negMulLog ∘ g) (ProbabilityTheory.cond μ E) :=
        Integrable.of_bound (Real.continuous_negMulLog.measurable.comp
          (hg_meas B hB)).aestronglyMeasurable 1 (Eventually.of_forall hnml_bdd)
      have hj := Real.concaveOn_negMulLog.le_map_integral
        Real.continuous_negMulLog.continuousOn isClosed_Ici
        (Eventually.of_forall fun ω ↦ (measureReal_nonneg : g ω ∈ Set.Ici (0 : ℝ))) hg_int hng_int
      have hcond_int (f : Ω → ℝ) :
          ∫ ω, f ω ∂(ProbabilityTheory.cond μ E) = (μ.real E)⁻¹ * ∫ ω in E, f ω ∂μ := by
        rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real,
          smul_eq_mul]
      rw [hcond_int, hcond_int, setIntegral_flowErgodicComponentKernel_real (hR B hB) hE] at hj
      simp_rw [← div_eq_inv_mul] at hj; rw [← cond_real_apply hE_meas] at hj
      exact ((div_le_iff₀ hEr_pos).mp hj).trans_eq (mul_comm _ _)
    simp_rw [partitionEntropy_def]
    rw [integral_finsetSum R.parts (f := fun B ω ↦
      Real.negMulLog ((flowErgodicComponentKernel μ φ ω).real B)) fun B hB ↦
      (Integrable.of_bound (Real.continuous_negMulLog.measurable.comp
        (hg_meas B hB)).aestronglyMeasurable 1 (Eventually.of_forall hnml_bdd)).integrableOn,
      Finset.mul_sum]
    exact Finset.sum_le_sum hpart

private lemma setIntegral_dynamicalPartitionEntropy_flowErgodicComponent_le {μ : Measure Ω}
    [IsProbabilityMeasure μ] {φ : ℝ → Ω → Ω} (h1 : MeasurePreserving (φ 1) μ μ)
    {P : Finpartition (Set.univ : Set Ω)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {E : Set Ω} (hE : MeasurableSet[semiflowInvariants φ] E) :
    ∫ ω in E, dynamicalPartitionEntropy (φ 1) (flowErgodicComponentKernel μ φ ω) P ∂μ ≤
      μ.real E * dynamicalPartitionEntropy (φ 1) (ProbabilityTheory.cond μ E) P := by
  by_cases hE0 : μ E = 0
  · rw [setIntegral_measure_zero _ hE0, show μ.real E = 0 by simp [Measure.real, hE0], zero_mul]
  · have : IsProbabilityMeasure (ProbabilityTheory.cond μ E) :=
      isProbabilityMeasure_cond_of_ne_zero hE0
    refine le_of_tendsto_of_tendsto
      (tendsto_setIntegral_partitionEntropy_flowErgodicComponent_div h1 hP E)
      (((measurePreserving_cond_of_semiflowInvariants h1 hE).tendsto_partitionEntropy_div
        hP).const_mul (μ.real E)) (Eventually.of_forall fun m ↦ ?_)
    dsimp only; rw [integral_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (setIntegral_partitionEntropy_flowErgodicComponent_le
      (fun _ hC ↦ P.measurableSet_of_mem_dynamicalRefinement hP h1.measurable m hC) hE)
      (Nat.cast_nonneg m)

/-- **Jacobs' Ergodic Disintegration Theorem for Time-One Flow Partition Entropy**: on a standard
Borel probability space $(\Omega, \mathcal{B}, \mu)$, for every semiflow $\phi : \mathbb{R} \to
\Omega \to \Omega$ with $\phi_1$ preserving $\mu$ and every measurable finite partition $P$,
$h_\mu(\phi_1, P) =
\int_\Omega h_{\kappa_{\mu, \phi}(\omega)}(\phi_1, P)\,\mathrm{d}\mu(\omega)$. -/
theorem MeasurePreserving.dynamicalPartitionEntropy_eq_integral_flowErgodicComponent
    {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : ℝ → Ω → Ω}
    (h1 : MeasurePreserving (φ 1) μ μ)
    {P : Finpartition (Set.univ : Set Ω)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    dynamicalPartitionEntropy (φ 1) μ P =
      ∫ ω, dynamicalPartitionEntropy (φ 1) (flowErgodicComponentKernel μ φ ω) P ∂μ := by
  have hle_upper : ∫ ω, dynamicalPartitionEntropy (φ 1) (flowErgodicComponentKernel μ φ ω) P ∂μ ≤
      dynamicalPartitionEntropy (φ 1) μ P := by
    have h := setIntegral_dynamicalPartitionEntropy_flowErgodicComponent_le h1 hP
      (E := Set.univ) MeasurableSet.univ
    have hcond_univ : ProbabilityTheory.cond μ Set.univ = μ := by simp [ProbabilityTheory.cond]
    simpa only [Measure.restrict_univ, probReal_univ, one_mul, hcond_univ] using h
  refine le_antisymm ?_ hle_upper
  have hdom : Tendsto (fun m : ℕ ↦ (1 / (m : ℝ)) * ∫ ω, partitionEntropy
      (flowErgodicComponentKernel μ φ ω) (P.dynamicalRefinement (φ 1) m) ∂μ + 1 / (m : ℝ)) atTop
      (𝓝 (∫ ω, dynamicalPartitionEntropy (φ 1) (flowErgodicComponentKernel μ φ ω) P ∂μ)) := by
    have h1_lim := tendsto_setIntegral_partitionEntropy_flowErgodicComponent_div h1 hP Set.univ
    simp only [Measure.restrict_univ] at h1_lim
    simpa only [add_zero] using (h1_lim.congr fun m ↦ by rw [integral_div]; ring).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  refine ge_of_tendsto hdom ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let R := P.dynamicalRefinement (φ 1) m
  have hR : ∀ B ∈ R.parts, MeasurableSet B :=
    fun _ hB ↦ P.measurableSet_of_mem_dynamicalRefinement hP h1.measurable m hB
  have huniv_ne : (Set.univ : Set Ω) ≠ ⊥ := fun h ↦
    one_ne_zero ((measure_univ (μ := μ)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))
  have hk_pos : (0 : ℝ) < R.parts.card := Nat.cast_pos.mpr (R.parts_nonempty huniv_ne).card_pos
  have huc : UniformContinuousOn Real.negMulLog (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_negMulLog.continuousOn
  obtain ⟨η, hη_pos, hη⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (1 / (R.parts.card : ℝ)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hN_pos : 0 < N := by
    by_contra h0; have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0; simp at hN; linarith [one_div_pos.mpr hη_pos]
  have hN_inv_lt : (1 : ℝ) / N < η := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    exact ((div_lt_iff₀ hη_pos).mp hN).trans_eq (mul_comm _ _)
  let bin : Ω → (R.parts → Fin (N + 1)) := fun ω B ↦
    binUnit N ((flowErgodicComponentKernel μ φ ω).real B.1)
  let Q : Finpartition (Set.univ : Set Ω) := Finpartition.ofFibers bin
  have hQ_inv : ∀ E ∈ Q.parts, MeasurableSet[semiflowInvariants φ] E := fun E hE ↦ by
    obtain ⟨ω₀, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hE
    rw [show bin ⁻¹' {bin ω₀} = ⋂ B : R.parts,
      (fun ω ↦ binUnit N ((flowErgodicComponentKernel μ φ ω).real B.1)) ⁻¹' {bin ω₀ B} by
        ext ω; simp [bin, funext_iff]]
    exact MeasurableSet.iInter fun B ↦ measurable_binUnit N (ENNReal.measurable_toReal.comp
      (measurable_semiflowInvariants_flowErgodicComponentKernel_apply μ φ (hR B.1 B.2)))
      MeasurableSpace.measurableSet_top
  have hQ_inv_one : ∀ E ∈ Q.parts, MeasurableSet[MeasurableSpace.invariants (φ 1)] E :=
    fun E hE ↦ semiflowInvariants_le_invariants zero_le_one E (hQ_inv E hE)
  have hQ_meas : ∀ E ∈ Q.parts, MeasurableSet E :=
    fun E hE ↦ semiflowInvariants_le φ E (hQ_inv E hE)
  rw [h1.dynamicalPartitionEntropy_eq_sum_cond_of_invariants hP hQ_inv_one]
  have hint_full := integrable_partitionEntropy_flowErgodicComponent (μ := μ) φ hR
  have hcell_bound (E : Set Ω) (hE : E ∈ Q.parts) :
      μ.real E * dynamicalPartitionEntropy (φ 1) (ProbabilityTheory.cond μ E) P ≤
        (1 / (m : ℝ)) * (∫ ω in E, partitionEntropy (flowErgodicComponentKernel μ φ ω) R ∂μ +
          μ.real E) := by
    by_cases hE0 : μ E = 0
    · rw [setIntegral_measure_zero _ hE0, show μ.real E = 0 by simp [Measure.real, hE0]]; simp
    · have : IsProbabilityMeasure (ProbabilityTheory.cond μ E) :=
        isProbabilityMeasure_cond_of_ne_zero hE0
      have hEr_pos : 0 < μ.real E := ENNReal.toReal_pos hE0 (measure_ne_top μ E)
      have hdyn_le : dynamicalPartitionEntropy (φ 1) (ProbabilityTheory.cond μ E) P ≤
          (1 / (m : ℝ)) * partitionEntropy (ProbabilityTheory.cond μ E) R := by
        rw [dynamicalPartitionEntropy_def, one_div_mul_eq_div]
        refine csInf_le ⟨0, ?_⟩ ⟨m, Set.mem_Ici.mpr hm, rfl⟩
        rintro _ ⟨k, _, rfl⟩; exact div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg k)
      obtain ⟨ω₀, hE_eq⟩ := Finpartition.mem_ofFibers_parts.mp hE
      have hH_on : ∀ ω ∈ E, partitionEntropy (ProbabilityTheory.cond μ E) R ≤
          partitionEntropy (flowErgodicComponentKernel μ φ ω) R + 1 := fun ω hω ↦ by
        have hsum_le : ∑ B ∈ R.parts, Real.negMulLog ((ProbabilityTheory.cond μ E).real B) ≤
            ∑ B ∈ R.parts, (Real.negMulLog ((flowErgodicComponentKernel μ φ ω).real B) +
              1 / (R.parts.card : ℝ)) := Finset.sum_le_sum fun B hB ↦ by
          let c : ℕ := (bin ω₀ ⟨B, hB⟩).1
          have hbounds (x : Ω) (hx : x ∈ E) :
              (c : ℝ) / N ≤ (flowErgodicComponentKernel μ φ x).real B ∧
                (flowErgodicComponentKernel μ φ x).real B ≤ ((c : ℝ) + 1) / N := by
            have hx' : bin x = bin ω₀ := by simpa [← hE_eq] using hx
            have hc_eq : (binUnit N ((flowErgodicComponentKernel μ φ x).real B)).1 = c :=
              congrArg Fin.val (congrFun hx' ⟨B, hB⟩)
            rw [← hc_eq]
            exact binUnit_bounds hN_pos measureReal_nonneg
              ((measureReal_mono (Set.subset_univ B)).trans_eq probReal_univ)
          have hg_int :=
            (integrable_flowErgodicComponent_real (μ := μ) φ (hR B hB)).integrableOn (s := E)
          have havg_lo : (c : ℝ) / N ≤ (ProbabilityTheory.cond μ E).real B := by
            rw [cond_real_apply (hQ_meas E hE),
              ← setIntegral_flowErgodicComponentKernel_real (hR B hB) (hQ_inv E hE),
              le_div_iff₀ hEr_pos]
            exact (by rw [setIntegral_const, smul_eq_mul, mul_comm] :
                (c : ℝ) / N * μ.real E = ∫ _ in E, (c : ℝ) / N ∂μ).trans_le
              (setIntegral_mono_on (integrable_const _).integrableOn hg_int (hQ_meas E hE)
                fun x hx ↦ (hbounds x hx).1)
          have havg_hi : (ProbabilityTheory.cond μ E).real B ≤ ((c : ℝ) + 1) / N := by
            rw [cond_real_apply (hQ_meas E hE),
              ← setIntegral_flowErgodicComponentKernel_real (hR B hB) (hQ_inv E hE),
              div_le_iff₀ hEr_pos]
            exact (setIntegral_mono_on hg_int (integrable_const _).integrableOn (hQ_meas E hE)
              fun x hx ↦ (hbounds x hx).2).trans_eq
                (by rw [setIntegral_const, smul_eq_mul, mul_comm])
          have hωb := hbounds ω hω
          have hdiff : dist ((ProbabilityTheory.cond μ E).real B)
              ((flowErgodicComponentKernel μ φ ω).real B) < η := by
            rw [Real.dist_eq]; refine (abs_le.mpr ?_).trans_lt hN_inv_lt
            have hsub : ((c : ℝ) + 1) / N - (c : ℝ) / N = 1 / (N : ℝ) := by ring
            constructor <;> linarith
          have hdist := hη _ ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ B)).trans_eq
            probReal_univ⟩ _ ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ B)).trans_eq
            probReal_univ⟩ hdiff
          rw [Real.dist_eq] at hdist; linarith [(le_abs_self _).trans hdist.le]
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_one_div_cancel hk_pos.ne'] at hsum_le
        exact hsum_le
      have hE_int : μ.real E * partitionEntropy (ProbabilityTheory.cond μ E) R ≤
          (∫ ω in E, partitionEntropy (flowErgodicComponentKernel μ φ ω) R ∂μ) + μ.real E :=
        (by rw [setIntegral_const, smul_eq_mul] :
            μ.real E * partitionEntropy (ProbabilityTheory.cond μ E) R =
              ∫ _ in E, partitionEntropy (ProbabilityTheory.cond μ E) R ∂μ).trans_le <|
          (setIntegral_mono_on (integrable_const _).integrableOn
            (hint_full.integrableOn.add (integrable_const _).integrableOn) (hQ_meas E hE)
            hH_on).trans_eq (by
              dsimp only [Pi.add_apply]
              rw [integral_add hint_full.integrableOn (integrable_const _).integrableOn,
                setIntegral_const, smul_eq_mul, mul_one])
      calc μ.real E * dynamicalPartitionEntropy (φ 1) (ProbabilityTheory.cond μ E) P
          ≤ μ.real E * ((1 / (m : ℝ)) * partitionEntropy (ProbabilityTheory.cond μ E) R) :=
            mul_le_mul_of_nonneg_left hdyn_le measureReal_nonneg
        _ = (1 / (m : ℝ)) * (μ.real E * partitionEntropy (ProbabilityTheory.cond μ E) R) := by ring
        _ ≤ (1 / (m : ℝ)) * ((∫ ω in E, partitionEntropy (flowErgodicComponentKernel μ φ ω) R ∂μ) +
              μ.real E) := mul_le_mul_of_nonneg_left hE_int (one_div_nonneg.mpr hm_pos.le)
  have hQ_union : (⋃ E ∈ Q.parts, E) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using Q.sup_parts
  have hsum_int :
      ∑ E ∈ Q.parts, ∫ ω in E, partitionEntropy (flowErgodicComponentKernel μ φ ω) R ∂μ =
        ∫ ω, partitionEntropy (flowErgodicComponentKernel μ φ ω) R ∂μ := by
    rw [← integral_biUnion_finset Q.parts hQ_meas (fun _ h₁ _ h₂ hne ↦ Q.disjoint h₁ h₂ hne)
      (fun _ _ ↦ hint_full.integrableOn), hQ_union, Measure.restrict_univ]
  have hsum_prob : ∑ E ∈ Q.parts, μ.real E = 1 := by
    simpa [Measure.real] using sum_measureReal_inter_parts (μ := μ) hQ_meas MeasurableSet.univ
  exact (Finset.sum_le_sum hcell_bound).trans_eq (by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_int, hsum_prob]; ring)

/-- **Semiflow-invariant restriction of Jacobs' time-one disintegration**: for any
`semiflowInvariants φ`-measurable set $E$,
$\int_E h_{\kappa_{\mu, \phi}(\omega)}(\phi_1, P)\,\mathrm{d}\mu(\omega) = \mu_{\mathbb{R}}(E)\,
h_{\mu[\cdot \mid E]}(\phi_1, P)$. -/
theorem MeasurePreserving.setIntegral_dynamicalPartitionEntropy_flowErgodicComponent
    {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : ℝ → Ω → Ω}
    (h1 : MeasurePreserving (φ 1) μ μ)
    {P : Finpartition (Set.univ : Set Ω)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {E : Set Ω} (hE : MeasurableSet[semiflowInvariants φ] E) :
    ∫ ω in E, dynamicalPartitionEntropy (φ 1) (flowErgodicComponentKernel μ φ ω) P ∂μ =
      μ.real E * dynamicalPartitionEntropy (φ 1) (ProbabilityTheory.cond μ E) P := by
  have hE_meas : MeasurableSet E := semiflowInvariants_le φ E hE
  have h1_le := setIntegral_dynamicalPartitionEntropy_flowErgodicComponent_le h1 hP hE
  have h2_le := setIntegral_dynamicalPartitionEntropy_flowErgodicComponent_le h1 hP hE.compl
  have hsum_lhs :
      (∫ ω in E, dynamicalPartitionEntropy (φ 1) (flowErgodicComponentKernel μ φ ω) P ∂μ) +
        (∫ ω in Eᶜ, dynamicalPartitionEntropy (φ 1) (flowErgodicComponentKernel μ φ ω) P ∂μ) =
      dynamicalPartitionEntropy (φ 1) μ P := by
    rw [integral_add_compl hE_meas
        (integrable_dynamicalPartitionEntropy_flowErgodicComponent h1 hP),
      ← h1.dynamicalPartitionEntropy_eq_integral_flowErgodicComponent hP]
  have hsum_rhs :
      μ.real E * dynamicalPartitionEntropy (φ 1) (ProbabilityTheory.cond μ E) P +
        μ.real Eᶜ * dynamicalPartitionEntropy (φ 1) (ProbabilityTheory.cond μ Eᶜ) P =
      dynamicalPartitionEntropy (φ 1) μ P := by
    let Q : Finpartition (Set.univ : Set Ω) := Finpartition.bipartition E
    have hQ_inv : ∀ C ∈ Q.parts, MeasurableSet[MeasurableSpace.invariants (φ 1)] C :=
      fun C hC ↦ semiflowInvariants_le_invariants zero_le_one C
        (@Finpartition.measurableSet_of_mem_bipartition Ω (semiflowInvariants φ) E C hE hC)
    have hE_ne : E ≠ Eᶜ := fun heq ↦ by
      have huniv_ne : (Set.univ : Set Ω) ≠ ∅ := fun h ↦
        one_ne_zero ((measure_univ (μ := μ)).symm.trans (by rw [h, measure_empty]))
      obtain ⟨x, _⟩ := Set.nonempty_iff_ne_empty.mpr huniv_ne
      have hx : x ∈ E ↔ x ∈ Eᶜ := by rw [← heq]
      simp only [Set.mem_compl_iff, iff_not_self] at hx
    symm
    rw [h1.dynamicalPartitionEntropy_eq_sum_cond_of_invariants hP hQ_inv]
    dsimp only [Q]
    rw [Finpartition.parts_bipartition, Finset.sum_erase _ (by simp), Finset.sum_pair hE_ne]
  linarith

end FlowJacobsDisintegration

end MeasureTheory
