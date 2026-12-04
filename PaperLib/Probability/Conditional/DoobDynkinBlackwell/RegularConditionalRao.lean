module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

import PaperLib.MeasureTheory.MeasurableSpace.DoobDynkin
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Moments.Variance

/-!
# Doob–Dynkin Factorization, Regular Conditional Probability Kernels, and Rao–Blackwell Theory

This module develops Doob–Dynkin factorization, regular conditional probability kernels,
Carathéodory joint measurability and disintegration, and conditional Jensen / Rao–Blackwell
inequalities:

1. **Doob–Dynkin Factorization Lemma** (`doobDynkin_measurable_factorization`,
   `doobDynkin_real_factorization`, `doobDynkin_stronglyMeasurable_factorization`,
   `doobDynkin_comap_le_iff`, `condExp_doobDynkin_factorization`): characterization of
   `σ(X)`-measurability as Borel factorization `Y = g ∘ X` for standard Borel and completely
   metrizable codomains, together with `doobDynkin_comap_le_iff` and pointwise Borel factorization
   of conditional expectations `P[Y | σ(X)]`.
2. **Regular Conditional Probability Kernels** (`IsRegularCondProb`, `regularCondProbKernel`,
   `exists_regularCondProb`, `isRegularCondProb_iff_condExp_ae_eq`,
   `IsRegularCondProb.ae_eq_unique`): Markov kernel characterization of regular conditional
   distributions, equivalence with conditional expectation of indicators, existence on standard
   Borel spaces via rational-CDF Stieltjes kernels (`condCDF`, `condKernelCDF`, `condKernelReal`),
   and almost-sure uniqueness on countably generated measurable spaces.
3. **Carathéodory Joint Measurability, Fubini-Style Disintegration & Tower Property**
   (`IsCaratheodory`, `IsCaratheodory.measurable`, `IsCaratheodory.stronglyMeasurable`,
   `IsRegularCondProb.condExp_prod_ae_eq_integral`, `regularCondKernel_disintegration_tower`):
   joint measurability of Carathéodory integrands on separable pseudometric spaces, disintegration
   of `P[f(X, Y) | G]` via regular conditional kernels, and the nested-`σ`-algebra tower identity.
4. **Conditional Jensen, Rao–Blackwell Risk Reduction & Law of Total Variance**
   (`lawOfTotalVariance`, `lawOfTotalVariance_kernel`, `conditionalJensen_kernel`,
   `conditionalJensen_ae`, `raoBlackwell_unbiased`, `raoBlackwell_convexLoss_le`,
   `raoBlackwell_mse_eq_add`): Eve's law in conditional-variance and regular-kernel forms,
   conditional Jensen's inequality, `raoBlackwell_unbiased` expectation preservation, and
   convex-loss / MSE risk reduction under conditioning.
5. **Concrete Examples**: internal examples exhibit an explicit `Bool × Bool` probability space
   with a non-trivial regular conditional kernel showing strict positivity of both terms in Eve's
   law, a non-continuous Carathéodory integrand, and Doob–Dynkin factorization examples.
-/

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal Topology MeasureTheory ProbabilityTheory

namespace PaperLib.Probability.Conditional.DoobDynkin

public section

/-! ### Section 1: Doob–Dynkin Measurable Factorization -/

/-- **Doob–Dynkin Factorization Lemma**: a map `Y : Ω → β` into a nonempty standard Borel space
is measurable with respect to the pullback `σ`-algebra `mα.comap X` if and only if there exists a
measurable function `g : α → β` such that `Y = g ∘ X`. -/
theorem doobDynkin_measurable_factorization
    {Ω α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    [Nonempty β] [StandardBorelSpace β] {X : Ω → α} {Y : Ω → β} :
    Measurable[mα.comap X] Y ↔ ∃ g : α → β, Measurable g ∧ Y = g ∘ X := by
  rw [measurable_iff_comap_le]
  exact MeasurableSpace.comap_le_comap_iff_exists_measurable_comp

/-- Real-valued specialization of the Doob–Dynkin factorization lemma. -/
theorem doobDynkin_real_factorization
    {Ω α : Type*} [mα : MeasurableSpace α] {X : Ω → α} {Y : Ω → ℝ} :
    Measurable[mα.comap X] Y ↔ ∃ g : α → ℝ, Measurable g ∧ Y = g ∘ X :=
  doobDynkin_measurable_factorization

/-- Strongly measurable Doob–Dynkin factorization into a nonempty completely metrizable space. -/
theorem doobDynkin_stronglyMeasurable_factorization
    {Ω α β : Type*} [mα : MeasurableSpace α] [TopologicalSpace β]
    [Nonempty β] [IsCompletelyMetrizableSpace β] {X : Ω → α} {Y : Ω → β} :
    StronglyMeasurable[mα.comap X] Y ↔ ∃ g : α → β, StronglyMeasurable g ∧ Y = g ∘ X := by
  constructor
  · exact StronglyMeasurable.exists_eq_measurable_comp
  · rintro ⟨g, hg, rfl⟩
    exact hg.comp_measurable (comap_measurable X)

/-- Pullback `σ`-algebra inclusion `mβ.comap Y ≤ mα.comap X` holds if and only if `Y` factors
measurably through `X`, for a nonempty standard Borel codomain `β`. -/
theorem doobDynkin_comap_le_iff
    {Ω α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    [Nonempty β] [StandardBorelSpace β] {X : Ω → α} {Y : Ω → β} :
    mβ.comap Y ≤ mα.comap X ↔ ∃ g : α → β, Measurable g ∧ Y = g ∘ X :=
  MeasurableSpace.comap_le_comap_iff_exists_measurable_comp

/-- **Doob–Dynkin Factorization of Conditional Expectations**: for any real-valued function `Y`,
the conditional expectation `P[Y | mα.comap X]` factors pointwise as `g ∘ X` for a Borel
measurable function `g : α → ℝ`. -/
theorem condExp_doobDynkin_factorization
    {Ω α : Type*} {_mΩ : MeasurableSpace Ω} [mα : MeasurableSpace α]
    (P : Measure Ω) {X : Ω → α} (Y : Ω → ℝ) :
    ∃ g : α → ℝ, Measurable g ∧ P[Y | mα.comap X] = g ∘ X :=
  doobDynkin_real_factorization.mp stronglyMeasurable_condExp.measurable

/-- Banach-space Doob–Dynkin factorization of conditional expectations: for any complete normed
space `F`, `P[Y | mα.comap X]` factors pointwise as `g ∘ X` for a strongly measurable
`g : α → F`. -/
theorem condExp_doobDynkin_factorization_banach
    {Ω α F : Type*} {_mΩ : MeasurableSpace Ω} [mα : MeasurableSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (P : Measure Ω) {X : Ω → α} (Y : Ω → F) :
    ∃ g : α → F, StronglyMeasurable g ∧ P[Y | mα.comap X] = g ∘ X :=
  doobDynkin_stronglyMeasurable_factorization.mp stronglyMeasurable_condExp

/-! ### Section 2: Regular Conditional Probability Kernels, Existence & A.S. Uniqueness -/

/-- A Markov kernel `κ` from `(Ω, G)` to `(E, mE)` is a **regular conditional probability** of
`Y : Ω → E` given a `σ`-algebra `G` under `P` if for every `G`-measurable event `B` and every
measurable set `A ⊆ E`, `∫⁻ ω in B, κ ω A ∂P = P (B ∩ Y ⁻¹' A)`. -/
def IsRegularCondProb {Ω E : Type*} (G : MeasurableSpace Ω) {_mΩ : MeasurableSpace Ω}
    [mE : MeasurableSpace E] (P : Measure Ω) (Y : Ω → E)
    (κ : @ProbabilityTheory.Kernel Ω E G mE) : Prop :=
  ProbabilityTheory.IsMarkovKernel κ ∧
    ∀ B : Set Ω, MeasurableSet[G] B → ∀ A : Set E, MeasurableSet A →
      ∫⁻ ω in B, κ ω A ∂P = P (B ∩ Y ⁻¹' A)

/-- Definitional characterization of `IsRegularCondProb`. -/
theorem isRegularCondProb_def {Ω E : Type*} (G : MeasurableSpace Ω) {_mΩ : MeasurableSpace Ω}
    [mE : MeasurableSpace E] (P : Measure Ω) (Y : Ω → E)
    (κ : @ProbabilityTheory.Kernel Ω E G mE) :
    IsRegularCondProb G P Y κ ↔
      ProbabilityTheory.IsMarkovKernel κ ∧
        ∀ B : Set Ω, MeasurableSet[G] B → ∀ A : Set E, MeasurableSet A →
          ∫⁻ ω in B, κ ω A ∂P = P (B ∩ Y ⁻¹' A) :=
  Iff.rfl

/-- Unfolding equivalence for `IsRegularCondProb`. -/
theorem isRegularCondProb_iff {Ω E : Type*} (G : MeasurableSpace Ω) {_mΩ : MeasurableSpace Ω}
    [mE : MeasurableSpace E] (P : Measure Ω) (Y : Ω → E)
    (κ : @ProbabilityTheory.Kernel Ω E G mE) :
    IsRegularCondProb G P Y κ ↔
      ProbabilityTheory.IsMarkovKernel κ ∧
        ∀ B : Set Ω, MeasurableSet[G] B → ∀ A : Set E, MeasurableSet A →
          ∫⁻ ω in B, κ ω A ∂P = P (B ∩ Y ⁻¹' A) :=
  Iff.rfl

/-- A regular conditional probability kernel is a Markov kernel. -/
theorem IsRegularCondProb.isMarkovKernel
    {Ω E : Type*} {G _mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]
    {P : Measure Ω} {Y : Ω → E} {κ : @ProbabilityTheory.Kernel Ω E G mE}
    (hκ : IsRegularCondProb G P Y κ) :
    ProbabilityTheory.IsMarkovKernel κ :=
  hκ.1

/-- Set Lebesgue-integral disintegration identity for a regular conditional probability kernel. -/
theorem IsRegularCondProb.setLIntegral_eq
    {Ω E : Type*} {G _mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]
    {P : Measure Ω} {Y : Ω → E} {κ : @ProbabilityTheory.Kernel Ω E G mE}
    (hκ : IsRegularCondProb G P Y κ)
    {B : Set Ω} (hB : MeasurableSet[G] B) {A : Set E} (hA : MeasurableSet A) :
    ∫⁻ ω in B, κ ω A ∂P = P (B ∩ Y ⁻¹' A) :=
  hκ.2 B hB A hA

/-- Full-space Lebesgue-integral identity for a regular conditional probability kernel. -/
theorem IsRegularCondProb.lintegral_eq
    {Ω E : Type*} {G mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]
    {P : Measure Ω} {Y : Ω → E} {κ : @ProbabilityTheory.Kernel Ω E G mE}
    (hκ : IsRegularCondProb G P Y κ) {A : Set E} (hA : MeasurableSet A) :
    ∫⁻ ω, κ ω A ∂P = P (Y ⁻¹' A) := by
  simpa using hκ.setLIntegral_eq MeasurableSet.univ hA

/-- Real-valued Bochner set-integral identity for a regular conditional probability kernel
under a finite measure `P`. -/
theorem IsRegularCondProb.setIntegral_real_eq
    {Ω E : Type*} {G mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] (hG : G ≤ mΩ)
    {Y : Ω → E} {κ : @ProbabilityTheory.Kernel Ω E G mE} (hκ : IsRegularCondProb G P Y κ)
    {B : Set Ω} (hB : MeasurableSet[G] B) {A : Set E} (hA : MeasurableSet A) :
    ∫ ω in B, (κ ω).real A ∂P = P.real (B ∩ Y ⁻¹' A) := by
  have : ProbabilityTheory.IsMarkovKernel κ := hκ.isMarkovKernel
  have hsm : StronglyMeasurable[G] (fun ω ↦ (κ ω).real A) :=
    (@Kernel.measurable_coe Ω E G mE κ A hA).ennreal_toReal.stronglyMeasurable
  have hint : IntegrableOn (fun ω ↦ (κ ω).real A) B P :=
    (Integrable.of_bound (hsm.mono hG).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (subset_univ A)).trans_eq probReal_univ)).integrableOn
  have hnonneg : ∀ᵐ ω ∂P.restrict B, 0 ≤ (κ ω).real A :=
    Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg
  have hlint : ∫⁻ ω in B, ENNReal.ofReal ((κ ω).real A) ∂P = ∫⁻ ω in B, κ ω A ∂P :=
    lintegral_congr fun ω ↦ by rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top (κ ω) A)]
  rw [Measure.real, ← hκ.setLIntegral_eq hB hA, ← hlint,
    ← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg)]

private lemma isProbabilityMeasure_trim_of_le
    {Ω : Type*} {G mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hG : G ≤ mΩ) :
    @IsProbabilityMeasure Ω G (P.trim hG) :=
  ⟨by rw [trim_measurableSet_eq hG MeasurableSet.univ, measure_univ]⟩

private lemma isProbabilityMeasure_map_of_aemeasurable
    {Ω α : Type*} {mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → α} (hf : AEMeasurable f P) :
    IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α) :
    μ.real A ≤ 1 :=
  (measureReal_mono (subset_univ A)).trans_eq probReal_univ

/-- **Equivalence with Conditional Expectation**: under `G ≤ mΩ`, `[IsProbabilityMeasure P]`, and
`Measurable Y`, a kernel `κ` is a regular conditional probability of `Y` given `G` if and only if
`κ` is Markov and `(κ ·).real A =ᵐ[P] P⟦Y ⁻¹' A | G⟧` for every measurable set `A ⊆ E`. -/
theorem isRegularCondProb_iff_condExp_ae_eq
    {Ω E : Type*} {G mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ)
    {Y : Ω → E} (hY : Measurable Y)
    (κ : @ProbabilityTheory.Kernel Ω E G mE) :
    IsRegularCondProb G P Y κ ↔
      ProbabilityTheory.IsMarkovKernel κ ∧
        ∀ A : Set E, MeasurableSet A →
          (fun ω ↦ (κ ω).real A) =ᵐ[P] P⟦Y ⁻¹' A | G⟧ := by
  have hint_κ_of : ∀ (_ : ProbabilityTheory.IsMarkovKernel κ) {A : Set E}, MeasurableSet A →
      StronglyMeasurable[G] (fun ω ↦ (κ ω).real A) ∧ Integrable (fun ω ↦ (κ ω).real A) P := by
    intro _ A hA
    have hsm : StronglyMeasurable[G] (fun ω ↦ (κ ω).real A) :=
      (@Kernel.measurable_coe Ω E G mE κ A hA).ennreal_toReal.stronglyMeasurable
    refine ⟨hsm, Integrable.of_bound (hsm.mono hG).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)⟩
    rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one_of_prob (κ ω) A
  constructor
  · intro hκ
    refine ⟨hκ.isMarkovKernel, fun A hA ↦ ?_⟩
    have hYA : MeasurableSet (Y ⁻¹' A) := hY hA
    have hint_ind : Integrable ((Y ⁻¹' A).indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator hYA
    obtain ⟨hmeas_κ, hint_κ⟩ := hint_κ_of hκ.isMarkovKernel hA
    refine ae_eq_condExp_of_forall_setIntegral_eq hG hint_ind
      (fun _ _ _ ↦ hint_κ.integrableOn) ?_ hmeas_κ.aestronglyMeasurable
    intro B hB _
    rw [hκ.setIntegral_real_eq hG hB hA,
      setIntegral_indicator hYA, setIntegral_const, smul_eq_mul, mul_one, inter_comm]
  · rintro ⟨hM, hce⟩
    refine ⟨hM, fun B hB A hA ↦ ?_⟩
    have hYA : MeasurableSet (Y ⁻¹' A) := hY hA
    have hint_ind : Integrable ((Y ⁻¹' A).indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator hYA
    obtain ⟨_, hint_κ⟩ := hint_κ_of hM hA
    have h_ae_B : ∀ᵐ ω ∂P.restrict B, (κ ω).real A = (P⟦Y ⁻¹' A | G⟧) ω :=
      ae_restrict_of_ae (hce A hA)
    have h_int_eq : ∫ ω in B, (κ ω).real A ∂P = P.real (B ∩ Y ⁻¹' A) := by
      rw [integral_congr_ae h_ae_B, setIntegral_condExp hG hint_ind hB,
        setIntegral_indicator hYA, setIntegral_const, smul_eq_mul, mul_one, inter_comm]
    have h_ofReal : ∫⁻ ω in B, κ ω A ∂P = ENNReal.ofReal (∫ ω in B, (κ ω).real A ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_κ.integrableOn
        (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)]
      refine lintegral_congr fun ω ↦ ?_
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top (κ ω) A)]
    rw [h_ofReal, h_int_eq, Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]

/-- Canonical regular conditional probability kernel of `Y : Ω → E` given `G` under `P`,
constructed via `ProbabilityTheory.condDistrib` on the `G`-measurable space `(Ω, G)`. -/
noncomputable def regularCondProbKernel
    {Ω E : Type*} (G : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]
    [Nonempty E] [StandardBorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → E) : @ProbabilityTheory.Kernel Ω E G mE :=
  @ProbabilityTheory.condDistrib Ω Ω E mE _ _ mΩ G Y id P _

/-- The canonical regular conditional probability kernel is a Markov kernel. -/
theorem isMarkovKernel_regularCondProbKernel
    {Ω E : Type*} (G : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]
    [Nonempty E] [StandardBorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → E) :
    ProbabilityTheory.IsMarkovKernel (regularCondProbKernel G P Y) := by
  unfold regularCondProbKernel; infer_instance

/-- The canonical kernel `regularCondProbKernel G P Y` is a regular conditional probability of `Y`
given `G` whenever `G ≤ mΩ` and `Y` is measurable. -/
theorem isRegularCondProb_regularCondProbKernel
    {Ω E : Type*} {G mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]
    [Nonempty E] [StandardBorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ)
    {Y : Ω → E} (hY : Measurable Y) :
    IsRegularCondProb G P Y (regularCondProbKernel G P Y) := by
  refine ⟨isMarkovKernel_regularCondProbKernel G P Y, fun B hB A hA ↦ ?_⟩
  have hid : @Measurable Ω Ω mΩ G id := measurable_id'' hG
  have hB' : MeasurableSet[G.comap id] B := by rwa [MeasurableSpace.comap_id]
  exact @ProbabilityTheory.setLIntegral_condDistrib_of_measurableSet
    Ω Ω E mE _ _ mΩ P _ id Y G A hid hY.aemeasurable hA B hB'

/-- **Existence of Regular Conditional Probability Kernels on Standard Borel Spaces**:
for any probability measure `P`, sub-`σ`-algebra `G ≤ mΩ`, and measurable `Y : Ω → E` valued in a
nonempty standard Borel space `E`, there exists a regular conditional probability kernel `κ` of `Y`
given `G`. -/
theorem exists_regularCondProb
    {Ω E : Type*} {G mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]
    [Nonempty E] [StandardBorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ)
    {Y : Ω → E} (hY : Measurable Y) :
    ∃ κ : @ProbabilityTheory.Kernel Ω E G mE, IsRegularCondProb G P Y κ :=
  ⟨regularCondProbKernel G P Y, isRegularCondProb_regularCondProbKernel hG hY⟩

private lemma stieltjes_kernel_of_joint
    {Ω : Type*} [G : MeasurableSpace Ω] (ρ : Measure (Ω × ℝ)) [IsProbabilityMeasure ρ] :
    ∃ κ : Kernel Ω ℝ, IsMarkovKernel κ ∧
      (∀ {B : Set Ω} {A : Set ℝ}, MeasurableSet B → MeasurableSet A →
        ∫⁻ ω in B, κ ω A ∂ρ.fst = ρ (B ×ˢ A)) ∧
      (∀ ω x, κ ω (Set.Iic x) = ENNReal.ofReal (ProbabilityTheory.condCDF ρ ω x)) := by
  let κ0 : Kernel Unit (Ω × ℝ) := Kernel.const Unit ρ
  have : IsMarkovKernel κ0 := ⟨fun _ ↦ inferInstance⟩
  let hcdf := ProbabilityTheory.isCondKernelCDF_condCDF ρ
  let κ : Kernel Ω ℝ :=
    Kernel.comap (Kernel.condKernelUnitReal κ0) (fun ω : Ω ↦ ((), ω)) measurable_prodMk_left
  refine ⟨κ, inferInstance, fun {B A} hB hA ↦ ?_, fun ω x ↦ ?_⟩
  · have hlint := ProbabilityTheory.setLIntegral_toKernel_prod hcdf () hB hA
    change ∫⁻ ω in B, (Kernel.condKernelUnitReal κ0 ((), ω)) A ∂ρ.fst = ρ (B ×ˢ A)
    have hκ0_eq : Kernel.condKernelUnitReal κ0 = hcdf.toKernel := rfl
    rw [hκ0_eq]; simpa using hlint
  · have hst := ProbabilityTheory.measure_condCDF_Iic ρ ω x
    change (Kernel.condKernelUnitReal κ0 ((), ω)) (Set.Iic x) = _
    have hκ0_eq : Kernel.condKernelUnitReal κ0 = hcdf.toKernel := rfl
    rw [hκ0_eq, hcdf.toKernel_apply]; exact hst

private lemma condKernelReal_of_joint
    {Ω : Type*} [G : MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (ρ : Measure (Ω × ℝ)) [IsProbabilityMeasure ρ] :
    let κ0 : Kernel Unit (Ω × ℝ) := Kernel.const Unit ρ
    ∃ κ : Kernel Ω ℝ,
      IsMarkovKernel κ ∧
      (∀ {B : Set Ω} {A : Set ℝ}, MeasurableSet B → MeasurableSet A →
        ∫⁻ ω in B, κ ω A ∂ρ.fst = ρ (B ×ˢ A)) ∧
      ProbabilityTheory.IsCondKernelCDF (Kernel.condKernelCDF κ0) κ0
        (@Kernel.fst Unit Ω ℝ inferInstance G inferInstance κ0) ∧
      (∀ ω x, κ ω (Set.Iic x) = ENNReal.ofReal (Kernel.condKernelCDF κ0 ((), ω) x)) := by
  let κ0 : Kernel Unit (Ω × ℝ) := Kernel.const Unit ρ
  have : IsMarkovKernel κ0 := ⟨fun _ ↦ inferInstance⟩
  let hcdf := Kernel.isCondKernelCDF_condKernelCDF κ0
  let κ : Kernel Ω ℝ :=
    Kernel.comap (Kernel.condKernelReal κ0) (fun ω : Ω ↦ ((), ω)) measurable_prodMk_left
  refine ⟨κ, inferInstance, fun {B A} hB hA ↦ ?_, hcdf, fun ω x ↦ ?_⟩
  · have hlint := ProbabilityTheory.setLIntegral_toKernel_prod hcdf () hB hA
    have hfst : κ0.fst () = ρ.fst := by rw [Kernel.fst_apply, Kernel.const_apply]; rfl
    change ∫⁻ ω in B, (Kernel.condKernelReal κ0 ((), ω)) A ∂ρ.fst = ρ (B ×ˢ A)
    have hκr_eq : Kernel.condKernelReal κ0 = hcdf.toKernel := rfl
    rw [hκr_eq, ← hfst]; exact hlint
  · change (Kernel.condKernelReal κ0 ((), ω)) (Set.Iic x) = _
    have hκr_eq : Kernel.condKernelReal κ0 = hcdf.toKernel := rfl
    rw [hκr_eq]; exact hcdf.toKernel_Iic ((), ω) x

private lemma fst_map_diag_real
    {Ω : Type*} {G mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (hG : G ≤ mΩ) {Y : Ω → ℝ} (hY : Measurable Y) :
    let ρ : @Measure (Ω × ℝ) (G.prod inferInstance) :=
      @Measure.map Ω (Ω × ℝ) mΩ (G.prod inferInstance) (fun ω ↦ (ω, Y ω)) P
    (@Measure.fst Ω ℝ G inferInstance ρ) = P.trim hG := by
  intro ρ
  have hdiag : @Measurable Ω (Ω × ℝ) mΩ (G.prod inferInstance) (fun ω ↦ (ω, Y ω)) :=
    @Measurable.prodMk Ω mΩ Ω ℝ G inferInstance _ _ (measurable_id'' hG) hY
  refine @Measure.ext Ω G _ _ fun B hB ↦ ?_
  rw [@Measure.fst_apply Ω ℝ G inferInstance ρ B hB,
    @Measure.map_apply Ω (Ω × ℝ) mΩ (G.prod inferInstance) P _ hdiag (Prod.fst ⁻¹' B)
      ((@_root_.measurable_fst Ω ℝ G inferInstance) hB),
    trim_measurableSet_eq hG hB]; rfl

private lemma isRegularCondProb_of_joint_prod
    {Ω : Type*} {G mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (hG : G ≤ mΩ) {Y : Ω → ℝ} (hY : Measurable Y)
    {κ : @ProbabilityTheory.Kernel Ω ℝ G inferInstance}
    (hM : ProbabilityTheory.IsMarkovKernel κ)
    (hlint : ∀ {B : Set Ω} {A : Set ℝ}, MeasurableSet[G] B → MeasurableSet A →
      ∫⁻ ω in B, κ ω A ∂(@Measure.fst Ω ℝ G inferInstance
        (@Measure.map Ω (Ω × ℝ) mΩ (G.prod inferInstance) (fun ω ↦ (ω, Y ω)) P)) =
      (@Measure.map Ω (Ω × ℝ) mΩ (G.prod inferInstance) (fun ω ↦ (ω, Y ω)) P) (B ×ˢ A)) :
    IsRegularCondProb G P Y κ := by
  let ρ : @Measure (Ω × ℝ) (G.prod inferInstance) :=
    @Measure.map Ω (Ω × ℝ) mΩ (G.prod inferInstance) (fun ω ↦ (ω, Y ω)) P
  have hdiag : @Measurable Ω (Ω × ℝ) mΩ (G.prod inferInstance) (fun ω ↦ (ω, Y ω)) :=
    @Measurable.prodMk Ω mΩ Ω ℝ G inferInstance _ _ (measurable_id'' hG) hY
  have hfst : (@Measure.fst Ω ℝ G inferInstance ρ) = P.trim hG := fst_map_diag_real hG hY
  refine ⟨hM, fun B hB A hA ↦ ?_⟩
  rw [← setLIntegral_trim hG (@Kernel.measurable_coe Ω ℝ G inferInstance κ A hA) hB,
    ← hfst, hlint hB hA,
    @Measure.map_apply Ω (Ω × ℝ) mΩ (G.prod inferInstance) P _ hdiag (B ×ˢ A)
      (@MeasurableSet.prod Ω ℝ G inferInstance B A hB hA)]; rfl

private lemma measurable_diag_trim
    {Ω E : Type*} {G mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]
    (hG : G ≤ mΩ) {Y : Ω → E} (hY : Measurable Y) :
    @Measurable Ω (Ω × E) mΩ (G.prod mE) (fun ω ↦ (ω, Y ω)) :=
  @Measurable.prodMk Ω mΩ Ω E G mE _ _ (measurable_id'' hG) hY

private lemma isProbabilityMeasure_map_diag_trim
    {Ω E : Type*} {G mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ) {Y : Ω → E} (hY : Measurable Y) :
    @IsProbabilityMeasure (Ω × E) (G.prod mE)
      (@Measure.map Ω (Ω × E) mΩ (G.prod mE) (fun ω ↦ (ω, Y ω)) P) :=
  @isProbabilityMeasure_map_of_aemeasurable Ω (Ω × E) mΩ (G.prod mE) P _ _
    (@Measurable.aemeasurable Ω (Ω × E) mΩ (G.prod mE) _ P (measurable_diag_trim hG hY))

private lemma isFiniteKernel_const_trim
    {E : Type*} {mE : MeasurableSpace E} (ρ : Measure E) [IsProbabilityMeasure ρ] :
    IsFiniteKernel (Kernel.const Unit ρ) := by
  have : IsMarkovKernel (Kernel.const Unit ρ) := ⟨fun _ ↦ inferInstance⟩; infer_instance

/-- **Real-Valued Rational-CDF Stieltjes Representation (General `G`)**:
for any real-valued measurable random variable `Y : Ω → ℝ` and sub-`σ`-algebra `G ≤ mΩ`, the
conditional CDF `ProbabilityTheory.condCDF` of the joint law `(ω ↦ (ω, Y ω))_* P` on
`(Ω × ℝ, G ⊗ ℬ(ℝ))` yields a regular conditional probability kernel whose evaluation on
`(-∞, x]` equals `ENNReal.ofReal (condCDF ρ ω x)`. -/
theorem regularCondProbKernel_real_stieltjes
    {Ω : Type*} {G mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hG : G ≤ mΩ) {Y : Ω → ℝ} (hY : Measurable Y) :
    let ρ : @Measure (Ω × ℝ) (G.prod inferInstance) :=
      @Measure.map Ω (Ω × ℝ) mΩ (G.prod inferInstance) (fun ω ↦ (ω, Y ω)) P
    ∃ κ : @ProbabilityTheory.Kernel Ω ℝ G inferInstance,
      IsRegularCondProb G P Y κ ∧
        ∀ (ω : Ω) (x : ℝ),
          κ ω (Set.Iic x) = ENNReal.ofReal (@ProbabilityTheory.condCDF Ω G ρ ω x) := by
  let ρ : @Measure (Ω × ℝ) (G.prod inferInstance) :=
    @Measure.map Ω (Ω × ℝ) mΩ (G.prod inferInstance) (fun ω ↦ (ω, Y ω)) P
  have hρ_prob : @IsProbabilityMeasure (Ω × ℝ) (G.prod inferInstance) ρ :=
    isProbabilityMeasure_map_diag_trim hG hY
  obtain ⟨κ, hM, hlint, hst⟩ := @stieltjes_kernel_of_joint Ω G ρ hρ_prob
  exact ⟨κ, isRegularCondProb_of_joint_prod hG hY hM hlint, hst⟩

/-- **Rational-CDF Kernel Disintegration via `condKernelCDF` and `condKernelReal`**:
when `(Ω, G)` is countably generated, the kernel constructed from Mathlib's rational-CDF Stieltjes
family `ProbabilityTheory.Kernel.condKernelCDF` (`isCondKernelCDF_condKernelCDF`,
`condKernelReal`) yields a regular conditional probability of `Y : Ω → ℝ` given `G`. -/
theorem isRegularCondProb_condKernelReal
    {Ω : Type*} {G mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hG : G ≤ mΩ) [hCG : @MeasurableSpace.CountablyGenerated Ω G]
    {Y : Ω → ℝ} (hY : Measurable Y) :
    let ρ : @Measure (Ω × ℝ) (G.prod inferInstance) :=
      @Measure.map Ω (Ω × ℝ) mΩ (G.prod inferInstance) (fun ω ↦ (ω, Y ω)) P
    let κ0 : @ProbabilityTheory.Kernel Unit (Ω × ℝ) inferInstance (G.prod inferInstance) :=
      @Kernel.const Unit (Ω × ℝ) inferInstance (G.prod inferInstance) ρ
    ∃ (hκ0 : @ProbabilityTheory.IsFiniteKernel Unit (Ω × ℝ) inferInstance
        (G.prod inferInstance) κ0)
      (κ : @ProbabilityTheory.Kernel Ω ℝ G inferInstance),
      IsRegularCondProb G P Y κ ∧
        @ProbabilityTheory.IsCondKernelCDF Unit Ω inferInstance G
          (@Kernel.condKernelCDF Unit Ω inferInstance G _ κ0 hκ0) κ0
          (@Kernel.fst Unit Ω ℝ inferInstance G inferInstance κ0) ∧
        ∀ (ω : Ω) (x : ℝ),
          κ ω (Set.Iic x) =
            ENNReal.ofReal (@Kernel.condKernelCDF Unit Ω inferInstance G _ κ0 hκ0 ((), ω) x) := by
  let ρ : @Measure (Ω × ℝ) (G.prod inferInstance) :=
    @Measure.map Ω (Ω × ℝ) mΩ (G.prod inferInstance) (fun ω ↦ (ω, Y ω)) P
  have hρ_prob : @IsProbabilityMeasure (Ω × ℝ) (G.prod inferInstance) ρ :=
    isProbabilityMeasure_map_diag_trim hG hY
  have hκ0 : @ProbabilityTheory.IsFiniteKernel Unit (Ω × ℝ) inferInstance
      (G.prod inferInstance) (@Kernel.const Unit (Ω × ℝ) inferInstance (G.prod inferInstance) ρ) :=
    @isFiniteKernel_const_trim (Ω × ℝ) (G.prod inferInstance) ρ hρ_prob
  obtain ⟨κ, hM, hlint, hcdf, hst⟩ := @condKernelReal_of_joint Ω G hCG ρ hρ_prob
  exact ⟨hκ0, κ, isRegularCondProb_of_joint_prod hG hY hM hlint, hcdf, hst⟩

/-- Countability of the `π`-system generated by a countable collection of sets. -/
private lemma countable_generatePiSystem {E : Type*} {S : Set (Set E)} (hS : S.Countable) :
    (generatePiSystem S).Countable := by
  classical
  have : Countable S := hS.to_subtype
  let f : Finset S → Set E := fun t ↦ ⋂ s ∈ t, (s : Set E)
  refine (Set.countable_range f).mono fun A hA ↦ ?_
  induction hA using generatePiSystem_induction with
  | base s hs =>
    refine ⟨{⟨s, hs⟩}, ?_⟩; ext y
    simp only [f, mem_iInter, Finset.mem_singleton]
    exact ⟨fun h ↦ h ⟨s, hs⟩ rfl, fun h _ ht ↦ ht ▸ h⟩
  | inter u _ v _ _ ihu ihv =>
    rcases ihu with ⟨t₁, rfl⟩; rcases ihv with ⟨t₂, rfl⟩
    refine ⟨t₁ ∪ t₂, ?_⟩; ext y
    simp only [f, mem_iInter, Finset.mem_union, mem_inter_iff]
    exact ⟨fun h ↦ ⟨fun s hs ↦ h s (Or.inl hs), fun s hs ↦ h s (Or.inr hs)⟩,
      fun ⟨h₁, h₂⟩ s hs ↦ hs.elim (h₁ s) (h₂ s)⟩

/-- **Almost-Sure Uniqueness of Regular Conditional Probabilities**:
on any countably generated measurable space `E`, any two regular conditional probability kernels
`κ₁, κ₂` of `Y : Ω → E` given `G ≤ mΩ` under a probability measure `P` agree `P`-almost surely. -/
theorem IsRegularCondProb.ae_eq_unique
    {Ω E : Type*} {G mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ)
    {Y : Ω → E} {κ₁ κ₂ : @ProbabilityTheory.Kernel Ω E G mE}
    (hκ₁ : IsRegularCondProb G P Y κ₁) (hκ₂ : IsRegularCondProb G P Y κ₂) :
    ∀ᵐ ω ∂P, κ₁ ω = κ₂ ω := by
  have : ProbabilityTheory.IsMarkovKernel κ₁ := hκ₁.isMarkovKernel
  have : ProbabilityTheory.IsMarkovKernel κ₂ := hκ₂.isMarkovKernel
  obtain ⟨S, hS_count, hS_gen⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := E)
  let C : Set (Set E) := generatePiSystem S
  have hC_count : C.Countable := countable_generatePiSystem hS_count
  have hC_pi : IsPiSystem C := isPiSystem_generatePiSystem S
  have hC_gen : mE = MeasurableSpace.generateFrom C := by
    rw [generateFrom_generatePiSystem_eq, ← hS_gen]
  have hC_meas : ∀ A ∈ C, MeasurableSet A := fun A hA ↦ by
    rw [hC_gen]; exact MeasurableSpace.measurableSet_generateFrom hA
  have h_each : ∀ A ∈ C, ∀ᵐ ω ∂P, κ₁ ω A = κ₂ ω A := fun A hA ↦ by
    have hAm : MeasurableSet A := hC_meas A hA
    have htrim_eq : (fun ω ↦ κ₁ ω A) =ᵐ[P.trim hG] (fun ω ↦ κ₂ ω A) := by
      have : @IsProbabilityMeasure Ω G (P.trim hG) := isProbabilityMeasure_trim_of_le hG
      refine @ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite Ω G (P.trim hG) _ _ _
        (@Kernel.measurable_coe Ω E G mE κ₁ A hAm) (@Kernel.measurable_coe Ω E G mE κ₂ A hAm) ?_
      intro B hB _
      rw [setLIntegral_trim hG (@Kernel.measurable_coe Ω E G mE κ₁ A hAm) hB,
        setLIntegral_trim hG (@Kernel.measurable_coe Ω E G mE κ₂ A hAm) hB,
        hκ₁.setLIntegral_eq hB hAm, hκ₂.setLIntegral_eq hB hAm]
    exact ae_of_ae_trim hG htrim_eq
  have h_all : ∀ᵐ ω ∂P, ∀ A ∈ C, κ₁ ω A = κ₂ ω A := (ae_ball_iff hC_count).mpr h_each
  filter_upwards [h_all] with ω hω
  refine Measure.ext_of_generateFrom_of_cover (S := C) (T := {Set.univ}) hC_gen
    (countable_singleton _) hC_pi (by simp) (by simp) ?_ (by simp)
  intro t ht s hs; rw [mem_singleton_iff.mp ht, inter_univ]; exact hω s hs

private lemma compProd_eq_of_setLIntegral
    {Ω E : Type*} [G : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P_G : Measure Ω} [IsProbabilityMeasure P_G] {κ : Kernel Ω E} [IsMarkovKernel κ]
    {ρ : Measure (Ω × E)}
    (h : ∀ {B : Set Ω} {A : Set E}, MeasurableSet B → MeasurableSet A →
      ∫⁻ ω in B, κ ω A ∂P_G = ρ (B ×ˢ A)) :
    P_G ⊗ₘ κ = ρ := by
  refine Measure.ext_prod fun {B A} hB hA ↦ ?_; rw [Measure.compProd_apply_prod hB hA, h hB hA]

/-- Composition-product characterization: a regular conditional probability kernel `κ` satisfies
`(P.trim hG) ⊗ₘ κ = (ω ↦ (ω, Y ω))_* P` on `(Ω × E, G ⊗ mE)`. -/
theorem IsRegularCondProb.compProd_trim_eq_map
    {Ω E : Type*} {G mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ)
    {Y : Ω → E} (hY : Measurable Y)
    {κ : @ProbabilityTheory.Kernel Ω E G mE} (hκ : IsRegularCondProb G P Y κ) :
    @Measure.compProd Ω E G mE (P.trim hG) κ =
      @Measure.map Ω (Ω × E) mΩ (G.prod mE) (fun ω ↦ (ω, Y ω)) P := by
  have hM := hκ.isMarkovKernel
  have hP : @IsProbabilityMeasure Ω G (P.trim hG) := isProbabilityMeasure_trim_of_le hG
  have hdiag : @Measurable Ω (Ω × E) mΩ (G.prod mE) (fun ω ↦ (ω, Y ω)) :=
    @Measurable.prodMk Ω mΩ Ω E G mE _ _ (measurable_id'' hG) hY
  refine @compProd_eq_of_setLIntegral Ω E G mE (P.trim hG) hP κ hM _ fun {B A} hB hA ↦ ?_
  rw [setLIntegral_trim hG (@Kernel.measurable_coe Ω E G mE κ A hA) hB, hκ.setLIntegral_eq hB hA,
    @Measure.map_apply Ω (Ω × E) mΩ (G.prod mE) P _ hdiag (B ×ˢ A)
      (@MeasurableSet.prod Ω E G mE B A hB hA)]; rfl

/-- Marginal law recovery: composing a regular conditional probability kernel with `P.trim hG`
recovers the distribution `P.map Y`. -/
theorem IsRegularCondProb.map_eq
    {Ω E : Type*} {G mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ)
    {Y : Ω → E} (hY : Measurable Y)
    {κ : @ProbabilityTheory.Kernel Ω E G mE} (hκ : IsRegularCondProb G P Y κ) :
    @Measure.bind Ω E G mE (P.trim hG) κ = P.map Y := by
  have : ProbabilityTheory.IsMarkovKernel κ := hκ.isMarkovKernel
  have : @IsProbabilityMeasure Ω G (P.trim hG) := isProbabilityMeasure_trim_of_le hG
  ext A hA
  rw [@Measure.bind_apply Ω E G mE (P.trim hG) κ A hA
      (@Kernel.aemeasurable Ω E G mE κ (P.trim hG)),
    lintegral_trim hG (@Kernel.measurable_coe Ω E G mE κ A hA),
    hκ.lintegral_eq hA, Measure.map_apply hY hA]

/-! ### Section 3: Carathéodory Joint Measurability, Fubini Disintegration & Tower Property -/

/-- A function `f : α × E → F` is a **Carathéodory integrand** if `x ↦ f (x, y)` is measurable for
every fixed `y : E` and `y ↦ f (x, y)` is continuous for every fixed `x : α`. -/
def IsCaratheodory {α E F : Type*} [MeasurableSpace α] [TopologicalSpace E] [TopologicalSpace F]
    [MeasurableSpace F] (f : α × E → F) : Prop :=
  (∀ y : E, Measurable fun x ↦ f (x, y)) ∧ (∀ x : α, Continuous fun y ↦ f (x, y))

/-- Definitional characterization of `IsCaratheodory`. -/
theorem isCaratheodory_def {α E F : Type*} [MeasurableSpace α] [TopologicalSpace E]
    [TopologicalSpace F] [MeasurableSpace F] (f : α × E → F) :
    IsCaratheodory f ↔
      (∀ y : E, Measurable fun x ↦ f (x, y)) ∧ (∀ x : α, Continuous fun y ↦ f (x, y)) :=
  Iff.rfl

/-- Unfolding equivalence for `IsCaratheodory`. -/
theorem isCaratheodory_iff {α E F : Type*} [MeasurableSpace α] [TopologicalSpace E]
    [TopologicalSpace F] [MeasurableSpace F] (f : α × E → F) :
    IsCaratheodory f ↔
      (∀ y : E, Measurable fun x ↦ f (x, y)) ∧ (∀ x : α, Continuous fun y ↦ f (x, y)) :=
  Iff.rfl

/-- First-coordinate measurability of a Carathéodory integrand. -/
theorem IsCaratheodory.measurable_fst {α E F : Type*} [MeasurableSpace α] [TopologicalSpace E]
    [TopologicalSpace F] [MeasurableSpace F] {f : α × E → F} (hf : IsCaratheodory f) (y : E) :
    Measurable fun x ↦ f (x, y) :=
  hf.1 y

/-- Second-coordinate continuity of a Carathéodory integrand. -/
theorem IsCaratheodory.continuous_snd {α E F : Type*} [MeasurableSpace α] [TopologicalSpace E]
    [TopologicalSpace F] [MeasurableSpace F] {f : α × E → F} (hf : IsCaratheodory f) (x : α) :
    Continuous fun y ↦ f (x, y) :=
  hf.2 x

/-- Helper constructing measurable nearest-ball indices into a dense sequence of a separable
pseudometric space. -/
private lemma exists_measurable_dense_approx
    {E : Type*} [PseudoMetricSpace E] [SeparableSpace E] [Nonempty E]
    [MeasurableSpace E] [OpensMeasurableSpace E] :
    ∃ (d : ℕ → E) (idx : ℕ → E → ℕ),
      (∀ n, Measurable (idx n)) ∧
      ∀ y : E, Tendsto (fun n ↦ d (idx n y)) atTop (𝓝 y) := by
  classical
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
  have h_ex : ∀ (n : ℕ) (y : E), ∃ k : ℕ, dist y (d k) < 1 / ((n : ℝ) + 1) :=
    fun n y ↦ hd.exists_dist_lt y (by positivity)
  let idx : ℕ → E → ℕ := fun n y ↦ Nat.find (h_ex n y)
  refine ⟨d, idx, fun n ↦ ?_, fun y ↦ ?_⟩
  · refine measurable_to_countable fun y ↦ ?_
    let k := idx n y
    have hpre : idx n ⁻¹' ({k} : Set ℕ) =
        {z : E | dist z (d k) < 1 / ((n : ℝ) + 1)} \
          ⋃ j : ℕ, ⋃ (_ : j ∈ Finset.range k), {z : E | dist z (d j) < 1 / ((n : ℝ) + 1)} := by
      ext z
      simp only [mem_preimage, Set.mem_sdiff, Set.mem_ofPred_eq, mem_iUnion,
        Finset.mem_range, exists_prop, not_exists, not_and]
      change Nat.find (h_ex n z) = k ↔ _
      rw [Nat.find_eq_iff]
    rw [hpre]
    have hopen : ∀ j : ℕ, MeasurableSet {z : E | dist z (d j) < 1 / ((n : ℝ) + 1)} := fun j ↦
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const).measurableSet
    exact (hopen k).diff (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hopen j)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_comm]
    have hspec : dist y (d (idx n y)) < 1 / ((n : ℝ) + 1) := Nat.find_spec (h_ex n y)
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    exact (hspec.trans_le hle).trans hN

/-- **Carathéodory Joint Measurability**: any Carathéodory integrand `f : α × E → F` on a
measurable space `α` and a separable pseudometric space `E` (with `[OpensMeasurableSpace E]`)
into a pseudometrizable Borel space `F` is jointly measurable. -/
@[fun_prop]
theorem IsCaratheodory.measurable
    {α E F : Type*} [MeasurableSpace α] [PseudoMetricSpace E] [SeparableSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    [TopologicalSpace F] [PseudoMetrizableSpace F] [MeasurableSpace F] [BorelSpace F]
    {f : α × E → F} (hf : IsCaratheodory f) :
    Measurable f := by
  cases isEmpty_or_nonempty E with
  | inl hE =>
    have : IsEmpty (α × E) := inferInstance
    exact measurable_of_empty f
  | inr hE =>
    obtain ⟨d, idx, hidx_meas, hidx_lim⟩ := exists_measurable_dense_approx (E := E)
    let fn : ℕ → α × E → F := fun n p ↦ f (p.1, d (idx n p.2))
    have hfn_meas : ∀ n, Measurable (fn n) := by
      intro n
      have hswap_meas : Measurable (fun p : ℕ × α ↦ f (p.2, d p.1)) :=
        measurable_from_prod_countable_right fun k ↦ hf.1 (d k)
      have hstep : Measurable (fun p : α × ℕ ↦ f (p.1, d p.2)) :=
        hswap_meas.comp measurable_swap
      have hpair : Measurable (fun p : α × E ↦ (p.1, idx n p.2)) :=
        (@_root_.measurable_fst α E _ _).prodMk
          ((hidx_meas n).comp (@_root_.measurable_snd α E _ _))
      exact hstep.comp hpair
    have h_lim : ∀ p : α × E, Tendsto (fun n ↦ fn n p) atTop (𝓝 (f p)) := fun p ↦
      ((hf.2 p.1).tendsto p.2).comp (hidx_lim p.2)
    exact measurable_of_tendsto_metrizable hfn_meas (tendsto_pi_nhds.mpr h_lim)

/-- **Carathéodory Joint Strong Measurability**: if `f : α × E → F` is a Carathéodory integrand
with `E` a separable pseudometric space (`[OpensMeasurableSpace E]`) and `F` a second-countable
pseudometrizable Borel space (in particular `F = ℝ`), then `f` is jointly strongly measurable. -/
@[fun_prop]
theorem IsCaratheodory.stronglyMeasurable
    {α E F : Type*} [MeasurableSpace α] [PseudoMetricSpace E] [SeparableSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    [TopologicalSpace F] [PseudoMetrizableSpace F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F]
    {f : α × E → F} (hf : IsCaratheodory f) :
    StronglyMeasurable f :=
  hf.measurable.stronglyMeasurable

/-- Strong-measurability Carathéodory theorem without second countability on `F`, assuming
`∀ y, StronglyMeasurable (fun x ↦ f (x, y))` and `[MetricSpace E] [SeparableSpace E]`. -/
theorem stronglyMeasurable_of_continuous_snd_of_stronglyMeasurable_fst
    {α E F : Type*} [MeasurableSpace α] [MetricSpace E] [SeparableSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    [TopologicalSpace F] [PseudoMetrizableSpace F]
    {f : α × E → F}
    (hf_sm : ∀ y : E, StronglyMeasurable fun x ↦ f (x, y))
    (hf_cont : ∀ x : α, Continuous fun y ↦ f (x, y)) :
    StronglyMeasurable f := by
  have h := MeasureTheory.stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun y x ↦ f (x, y)) hf_cont hf_sm
  exact h.comp_measurable measurable_swap

private lemma comp_measurable_prodMk_trim
    {Ω α E F : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace E]
    [TopologicalSpace F]
    {X : Ω → α} (hX : Measurable X) {f : α × E → F} (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun p : Ω × E ↦ f (X p.1, p.2)) :=
  hf.comp_measurable ((hX.comp measurable_fst).prodMk measurable_snd)

private lemma integrable_map_of_measurable
    {Ω β F : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [NormedAddCommGroup F]
    {P : Measure Ω} {φ : Ω → β} (hφ : Measurable φ)
    {g : β → F} (hg_sm : StronglyMeasurable g) (hg_int : Integrable (fun ω ↦ g (φ ω)) P) :
    Integrable g (P.map φ) :=
  (integrable_map_measure hg_sm.aestronglyMeasurable hφ.aemeasurable).mpr hg_int

private lemma setIntegral_map_of_measurable
    {Ω β F : Type*} [mΩ : MeasurableSpace Ω] [mβ : MeasurableSpace β]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure Ω} {φ : Ω → β} (hφ : Measurable φ)
    {g : β → F} (hg_sm : StronglyMeasurable g) {S : Set β} (hS : MeasurableSet S) :
    ∫ y in S, g y ∂(P.map φ) = ∫ ω in φ ⁻¹' S, g (φ ω) ∂P := by
  rw [← integral_indicator hS,
    integral_map hφ.aemeasurable (hg_sm.indicator hS).aestronglyMeasurable,
    ← integral_indicator (hφ hS)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases hω : φ ω ∈ S <;> simp [hω]

private lemma integrable_compProd_trim
    {Ω α E F : Type*} [G : MeasurableSpace Ω] [_mα : MeasurableSpace α] [mE : MeasurableSpace E]
    [NormedAddCommGroup F]
    {P_G : Measure Ω} {κ : Kernel Ω E}
    {ρ : Measure (Ω × E)} (hcp : P_G ⊗ₘ κ = ρ)
    (X : Ω → α) (f : α × E → F)
    (hf_int : Integrable (fun p : Ω × E ↦ f (X p.1, p.2)) ρ) :
    Integrable (fun p : Ω × E ↦ f (X p.1, p.2)) (P_G ⊗ₘ κ) := by
  rwa [hcp]

private lemma integrable_ae_trim
    {Ω α E F : Type*} [G : MeasurableSpace Ω] [mα : MeasurableSpace α] [mE : MeasurableSpace E]
    [NormedAddCommGroup F]
    {P_G : Measure Ω} [IsProbabilityMeasure P_G] {κ : Kernel Ω E} [IsMarkovKernel κ]
    {ρ : Measure (Ω × E)} (hcp : P_G ⊗ₘ κ = ρ)
    {X : Ω → α} (hX : Measurable X)
    {f : α × E → F} (hf : StronglyMeasurable f)
    (hf_int : Integrable (fun p : Ω × E ↦ f (X p.1, p.2)) ρ) :
    ∀ᵐ ω ∂P_G, Integrable (fun y ↦ f (X ω, y)) (κ ω) := by
  have hg_sm := comp_measurable_prodMk_trim hX hf
  have hg_int := integrable_compProd_trim hcp X f hf_int
  exact ((Measure.integrable_compProd_iff hg_sm.aestronglyMeasurable).mp hg_int).1

private lemma integrable_integral_trim
    {Ω α E F : Type*} [G : MeasurableSpace Ω] [mα : MeasurableSpace α] [mE : MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P_G : Measure Ω} [IsProbabilityMeasure P_G] {κ : Kernel Ω E} [IsMarkovKernel κ]
    {ρ : Measure (Ω × E)} (hcp : P_G ⊗ₘ κ = ρ)
    {X : Ω → α} (hX : Measurable X)
    {f : α × E → F} (hf : StronglyMeasurable f)
    (hf_int : Integrable (fun p : Ω × E ↦ f (X p.1, p.2)) ρ) :
    Integrable (fun ω ↦ ∫ y, f (X ω, y) ∂(κ ω)) P_G := by
  have hg_sm := comp_measurable_prodMk_trim hX hf
  have hg_int := integrable_compProd_trim hcp X f hf_int
  have hint_norm := ((Measure.integrable_compProd_iff hg_sm.aestronglyMeasurable).mp hg_int).2
  refine Integrable.mono hint_norm hg_sm.integral_kernel_prod_right'.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact norm_integral_le_integral_norm _

private lemma integral_kernel_stronglyMeasurable_trim
    {Ω α E F : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Ω → α} (hX : Measurable X) {κ : Kernel Ω E} [IsMarkovKernel κ]
    {f : α × E → F} (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun ω ↦ ∫ y, f (X ω, y) ∂(κ ω)) :=
  (comp_measurable_prodMk_trim hX hf).integral_kernel_prod_right'

private lemma setIntegral_compProd_trim
    {Ω α E F : Type*} [G : MeasurableSpace Ω] [_mα : MeasurableSpace α] [mE : MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P_G : Measure Ω} [IsProbabilityMeasure P_G] {κ : Kernel Ω E} [IsMarkovKernel κ]
    {ρ : Measure (Ω × E)} (hcp : P_G ⊗ₘ κ = ρ)
    (X : Ω → α) (f : α × E → F)
    (hf_int : Integrable (fun p : Ω × E ↦ f (X p.1, p.2)) ρ)
    {B : Set Ω} (hB : MeasurableSet B) :
    ∫ ω in B, ∫ y, f (X ω, y) ∂(κ ω) ∂P_G =
      ∫ p in B ×ˢ Set.univ, f (X p.1, p.2) ∂ρ := by
  have hg_int := integrable_compProd_trim hcp X f hf_int
  have hset := Measure.setIntegral_compProd hB MeasurableSet.univ hg_int.integrableOn
  simp_rw [Measure.restrict_univ, hcp] at hset
  exact hset.symm

private lemma regularCondProb_compProd_integrable_setup
    {Ω α E F : Type*} {G mΩ : MeasurableSpace Ω} [mα : MeasurableSpace α] [mE : MeasurableSpace E]
    [NormedAddCommGroup F]
    {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ)
    {X : Ω → α} (hX : Measurable[G] X) {Y : Ω → E} (hY : Measurable Y)
    {κ : @ProbabilityTheory.Kernel Ω E G mE} (hκ : IsRegularCondProb G P Y κ)
    {f : α × E → F} (hf : StronglyMeasurable f)
    (hf_int : Integrable (fun ω ↦ f (X ω, Y ω)) P) :
    ProbabilityTheory.IsMarkovKernel κ ∧
      @IsProbabilityMeasure Ω G (P.trim hG) ∧
      @Measurable Ω (Ω × E) mΩ (G.prod mE) (fun ω ↦ (ω, Y ω)) ∧
      @StronglyMeasurable (Ω × E) F _ (G.prod mE) (fun p ↦ f (X p.1, p.2)) ∧
      Integrable[G.prod mE] (fun p : Ω × E ↦ f (X p.1, p.2))
        (@Measure.compProd Ω E G mE (P.trim hG) κ) := by
  have hM := hκ.isMarkovKernel
  have hP : @IsProbabilityMeasure Ω G (P.trim hG) := isProbabilityMeasure_trim_of_le hG
  have hdiag : @Measurable Ω (Ω × E) mΩ (G.prod mE) (fun ω ↦ (ω, Y ω)) :=
    measurable_diag_trim hG hY
  have hg_sm := @comp_measurable_prodMk_trim Ω α E F G mα mE _ X hX f hf
  have hg_int_map := @integrable_map_of_measurable Ω (Ω × E) F mΩ (G.prod mE) _
    P (fun ω ↦ (ω, Y ω)) hdiag (fun p ↦ f (X p.1, p.2)) hg_sm hf_int
  refine ⟨hM, hP, hdiag, hg_sm, ?_⟩
  rw [hκ.compProd_trim_eq_map hG hY]
  exact hg_int_map

/-- Almost-everywhere integrability of sections `y ↦ f (X ω, y)` with respect to a regular
conditional probability kernel `κ`. -/
theorem IsRegularCondProb.integrable_ae
    {Ω α E F : Type*} {G mΩ : MeasurableSpace Ω} [mα : MeasurableSpace α] [mE : MeasurableSpace E]
    [NormedAddCommGroup F]
    {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ)
    {X : Ω → α} (hX : Measurable[G] X) {Y : Ω → E} (hY : Measurable Y)
    {κ : @ProbabilityTheory.Kernel Ω E G mE} (hκ : IsRegularCondProb G P Y κ)
    {f : α × E → F} (hf : StronglyMeasurable f)
    (hf_int : Integrable (fun ω ↦ f (X ω, Y ω)) P) :
    ∀ᵐ ω ∂P, Integrable (fun y ↦ f (X ω, y)) (κ ω) := by
  obtain ⟨hM, hP, _, _, hg_cp⟩ :=
    regularCondProb_compProd_integrable_setup hG hX hY hκ hf hf_int
  exact ae_of_ae_trim hG
    (@integrable_ae_trim Ω α E F G mα mE _ (P.trim hG) hP κ hM _ rfl X hX f hf hg_cp)

/-- Global integrability of the conditional-kernel integral `ω ↦ ∫ y, f (X ω, y) ∂(κ ω)`. -/
theorem IsRegularCondProb.integrable_integral
    {Ω α E F : Type*} {G mΩ : MeasurableSpace Ω} [mα : MeasurableSpace α] [mE : MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ)
    {X : Ω → α} (hX : Measurable[G] X) {Y : Ω → E} (hY : Measurable Y)
    {κ : @ProbabilityTheory.Kernel Ω E G mE} (hκ : IsRegularCondProb G P Y κ)
    {f : α × E → F} (hf : StronglyMeasurable f)
    (hf_int : Integrable (fun ω ↦ f (X ω, Y ω)) P) :
    Integrable (fun ω ↦ ∫ y, f (X ω, y) ∂(κ ω)) P := by
  obtain ⟨hM, hP, _, _, hg_cp⟩ :=
    regularCondProb_compProd_integrable_setup hG hX hY hκ hf hf_int
  exact integrable_of_integrable_trim hG
    (@integrable_integral_trim Ω α E F G mα mE _ _ (P.trim hG) hP κ hM _ rfl X hX f hf hg_cp)

/-- **Fubini-Style Disintegration for Regular Conditional Kernels**:
for any `G`-measurable `X : Ω → α`, measurable `Y : Ω → E`, regular conditional probability kernel
`κ` of `Y` given `G`, and jointly strongly measurable `f : α × E → F` with `f(X, Y)` integrable,
`P[fun ω ↦ f (X ω, Y ω) | G] =ᵐ[P] fun ω ↦ ∫ y, f (X ω, y) ∂(κ ω)`. -/
theorem IsRegularCondProb.condExp_prod_ae_eq_integral
    {Ω α E F : Type*} {G mΩ : MeasurableSpace Ω} [mα : MeasurableSpace α] [mE : MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ)
    {X : Ω → α} (hX : Measurable[G] X) {Y : Ω → E} (hY : Measurable Y)
    {κ : @ProbabilityTheory.Kernel Ω E G mE} (hκ : IsRegularCondProb G P Y κ)
    {f : α × E → F} (hf : StronglyMeasurable f)
    (hf_int : Integrable (fun ω ↦ f (X ω, Y ω)) P) :
    P[fun ω ↦ f (X ω, Y ω) | G] =ᵐ[P] fun ω ↦ ∫ y, f (X ω, y) ∂(κ ω) := by
  obtain ⟨hM, hP, hdiag, hg_sm, hg_cp⟩ :=
    regularCondProb_compProd_integrable_setup hG hX hY hκ hf hf_int
  have hI_sm : StronglyMeasurable[G] (fun ω ↦ ∫ y, f (X ω, y) ∂(κ ω)) :=
    @integral_kernel_stronglyMeasurable_trim Ω α E F G mα mE _ _ X hX κ hM f hf
  have hI_int : Integrable (fun ω ↦ ∫ y, f (X ω, y) ∂(κ ω)) P :=
    hκ.integrable_integral hG hX hY hf hf_int
  refine (ae_eq_condExp_of_forall_setIntegral_eq hG hf_int
    (fun B _ _ ↦ hI_int.integrableOn) ?_ hI_sm.aestronglyMeasurable).symm
  intro B hB _
  have hset := @setIntegral_compProd_trim Ω α E F G mα mE _ _ (P.trim hG) hP κ hM _
    (hκ.compProd_trim_eq_map hG hY) X f
    (by rwa [← hκ.compProd_trim_eq_map hG hY]) B hB
  rw [setIntegral_trim hG hI_sm hB, hset,
    @setIntegral_map_of_measurable Ω (Ω × E) F mΩ (G.prod mE) _ _
      P (fun ω ↦ (ω, Y ω)) hdiag (fun p ↦ f (X p.1, p.2)) hg_sm (B ×ˢ Set.univ)
      (@MeasurableSet.prod Ω E G mE B Set.univ hB MeasurableSet.univ)]
  have hpre : (fun ω ↦ (ω, Y ω)) ⁻¹' (B ×ˢ (Set.univ : Set E)) = B := by
    ext ω; simp
  rw [hpre]

/-- Total expectation identity for regular conditional probability kernels. -/
theorem IsRegularCondProb.integral_prod_eq_integral_integral
    {Ω α E F : Type*} {G mΩ : MeasurableSpace Ω} [mα : MeasurableSpace α] [mE : MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ)
    {X : Ω → α} (hX : Measurable[G] X) {Y : Ω → E} (hY : Measurable Y)
    {κ : @ProbabilityTheory.Kernel Ω E G mE} (hκ : IsRegularCondProb G P Y κ)
    {f : α × E → F} (hf : StronglyMeasurable f)
    (hf_int : Integrable (fun ω ↦ f (X ω, Y ω)) P) :
    ∫ ω, f (X ω, Y ω) ∂P = ∫ ω, (∫ y, f (X ω, y) ∂(κ ω)) ∂P := by
  rw [← integral_condExp hG, integral_congr_ae (hκ.condExp_prod_ae_eq_integral hG hX hY hf hf_int)]

/-- **Carathéodory Bounded Disintegration**: if `f : α × E → ℝ` is a bounded Carathéodory
integrand on a separable pseudometric space `E`, then `P[f(X, Y) | G] =ᵐ[P] ∫ y, f(X ·, y) ∂κ ·`. -/
theorem IsRegularCondProb.condExp_caratheodory_ae_eq_integral
    {Ω α E : Type*} {G mΩ : MeasurableSpace Ω} [mα : MeasurableSpace α]
    [PseudoMetricSpace E] [SeparableSpace E] [mE : MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ)
    {X : Ω → α} (hX : Measurable[G] X) {Y : Ω → E} (hY : Measurable Y)
    {κ : @ProbabilityTheory.Kernel Ω E G mE} (hκ : IsRegularCondProb G P Y κ)
    {f : α × E → ℝ} (hf : IsCaratheodory f) {C : ℝ} (hC : ∀ x y, |f (x, y)| ≤ C) :
    P[fun ω ↦ f (X ω, Y ω) | G] =ᵐ[P] fun ω ↦ ∫ y, f (X ω, y) ∂(κ ω) := by
  have hf_sm : StronglyMeasurable f := hf.stronglyMeasurable
  have hXY : Measurable (fun ω ↦ (X ω, Y ω)) := (hX.mono hG le_rfl).prodMk hY
  have hf_int : Integrable (fun ω ↦ f (X ω, Y ω)) P :=
    Integrable.of_bound (hf_sm.comp_measurable hXY).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hC (X ω) (Y ω))
  exact hκ.condExp_prod_ae_eq_integral hG hX hY hf_sm hf_int

/-- **Regular Conditional Kernel Disintegration & Tower Property**:
for nested sub-`σ`-algebras `G₁ ≤ G₂ ≤ mΩ`, a `G₁`-measurable `X : Ω → α`, measurable `Y : Ω → E`,
regular conditional probability kernels `κ₁` (given `G₁`) and `κ₂` (given `G₂`), and a jointly
strongly measurable integrable `f : α × E → ℝ`, we simultaneously have:
1. Disintegration at `G₂`: `P[f(X, Y) | G₂] =ᵐ[P] ω ↦ ∫ y, f (X ω, y) ∂(κ₂ ω)`;
2. Tower property `G₁ ≤ G₂`:
   `P[ω ↦ ∫ y, f (X ω, y) ∂(κ₂ ω) | G₁] =ᵐ[P] ω ↦ ∫ y, f (X ω, y) ∂(κ₁ ω)`;
3. Total expectation: `∫ ω, f (X ω, Y ω) ∂P = ∫ ω, (∫ y, f (X ω, y) ∂(κ₂ ω)) ∂P`. -/
theorem regularCondKernel_disintegration_tower
    {Ω α E : Type*} {G₁ G₂ mΩ : MeasurableSpace Ω} [mα : MeasurableSpace α] [mE : MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hG₁₂ : G₁ ≤ G₂) (hG₂ : G₂ ≤ mΩ)
    {X : Ω → α} (hX : Measurable[G₁] X) {Y : Ω → E} (hY : Measurable Y)
    {κ₁ : @ProbabilityTheory.Kernel Ω E G₁ mE} {κ₂ : @ProbabilityTheory.Kernel Ω E G₂ mE}
    (hκ₁ : IsRegularCondProb G₁ P Y κ₁) (hκ₂ : IsRegularCondProb G₂ P Y κ₂)
    {f : α × E → ℝ} (hf : StronglyMeasurable f)
    (hf_int : Integrable (fun ω ↦ f (X ω, Y ω)) P) :
    (P[fun ω ↦ f (X ω, Y ω) | G₂] =ᵐ[P] fun ω ↦ ∫ y, f (X ω, y) ∂(κ₂ ω)) ∧
    (P[fun ω ↦ ∫ y, f (X ω, y) ∂(κ₂ ω) | G₁] =ᵐ[P] fun ω ↦ ∫ y, f (X ω, y) ∂(κ₁ ω)) ∧
    (∫ ω, f (X ω, Y ω) ∂P = ∫ ω, (∫ y, f (X ω, y) ∂(κ₂ ω)) ∂P) := by
  have hdis₂ : P[fun ω ↦ f (X ω, Y ω) | G₂] =ᵐ[P] fun ω ↦ ∫ y, f (X ω, y) ∂(κ₂ ω) :=
    hκ₂.condExp_prod_ae_eq_integral hG₂ (hX.mono hG₁₂ le_rfl) hY hf hf_int
  have hdis₁ : P[fun ω ↦ f (X ω, Y ω) | G₁] =ᵐ[P] fun ω ↦ ∫ y, f (X ω, y) ∂(κ₁ ω) :=
    hκ₁.condExp_prod_ae_eq_integral (hG₁₂.trans hG₂) hX hY hf hf_int
  have htower :
      P[fun ω ↦ ∫ y, f (X ω, y) ∂(κ₂ ω) | G₁] =ᵐ[P] fun ω ↦ ∫ y, f (X ω, y) ∂(κ₁ ω) := by
    have h1 : P[fun ω ↦ ∫ y, f (X ω, y) ∂(κ₂ ω) | G₁] =ᵐ[P]
        P[P[fun ω ↦ f (X ω, Y ω) | G₂] | G₁] := condExp_congr_ae hdis₂.symm
    have h2 : P[P[fun ω ↦ f (X ω, Y ω) | G₂] | G₁] =ᵐ[P] P[fun ω ↦ f (X ω, Y ω) | G₁] :=
      condExp_condExp_of_le hG₁₂ hG₂
    exact (h1.trans h2).trans hdis₁
  have htot : ∫ ω, f (X ω, Y ω) ∂P = ∫ ω, (∫ y, f (X ω, y) ∂(κ₂ ω)) ∂P :=
    hκ₂.integral_prod_eq_integral_integral hG₂ (hX.mono hG₁₂ le_rfl) hY hf hf_int
  exact ⟨hdis₂, htower, htot⟩

/-! ### Section 4: Conditional Jensen, Rao–Blackwell & Law of Total Variance -/

/-- **Law of Total Variance (Eve's Law)**: for any square-integrable real random variable `Y` on a
probability space and sub-`σ`-algebra `G ≤ mΩ`,
`Var[Y; P] = 𝔼[Var(Y | G)] + Var(𝔼[Y | G])`. -/
theorem lawOfTotalVariance
    {Ω : Type*} {G mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hG : G ≤ mΩ) {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    Var[Y; P] = (∫ ω, Var[Y; P | G] ω ∂P) + Var[P[Y | G]; P] :=
  (ProbabilityTheory.integral_condVar_add_variance_condExp hG hY).symm

/-- Almost-sure identification of conditional variance `Var[Y; P | G]` with the variance of the
identity under a regular conditional probability kernel `κ` of `Y` given `G`. -/
theorem IsRegularCondProb.condVar_ae_eq_variance_kernel
    {Ω : Type*} {G mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hG : G ≤ mΩ) {Y : Ω → ℝ} (hY : Measurable Y)
    (hY2 : MemLp Y 2 P) {κ : @ProbabilityTheory.Kernel Ω ℝ G inferInstance}
    (hκ : IsRegularCondProb G P Y κ) :
    Var[Y; P | G] =ᵐ[P] fun ω ↦ Var[id; κ ω] := by
  have : ProbabilityTheory.IsMarkovKernel κ := hκ.isMarkovKernel
  have hY_int : Integrable Y P := hY2.integrable one_le_two
  have hYsq_int : Integrable (fun ω ↦ Y ω ^ 2) P := hY2.integrable_sq
  have hce₁ : P[Y | G] =ᵐ[P] fun ω ↦ ∫ y, y ∂(κ ω) :=
    hκ.condExp_prod_ae_eq_integral hG (X := fun _ ↦ ()) measurable_const hY
      (f := fun p : Unit × ℝ ↦ p.2) continuous_snd.stronglyMeasurable hY_int
  have hce₂ : P[Y ^ 2 | G] =ᵐ[P] fun ω ↦ ∫ y, y ^ 2 ∂(κ ω) :=
    hκ.condExp_prod_ae_eq_integral hG (X := fun _ ↦ ()) measurable_const hY
      (f := fun p : Unit × ℝ ↦ p.2 ^ 2) (continuous_snd.pow 2).stronglyMeasurable hYsq_int
  have hae_sq : ∀ᵐ ω ∂P, Integrable (fun y : ℝ ↦ y ^ 2) (κ ω) :=
    hκ.integrable_ae hG (X := fun _ ↦ ()) measurable_const hY
      (f := fun p : Unit × ℝ ↦ p.2 ^ 2) (continuous_snd.pow 2).stronglyMeasurable hYsq_int
  have hcv := ProbabilityTheory.condVar_ae_eq_condExp_sq_sub_sq_condExp hG hY2
  filter_upwards [hcv, hce₁, hce₂, hae_sq] with ω hcvω h₁ω h₂ω hsqω
  have hmem2 : MemLp (id : ℝ → ℝ) 2 (κ ω) := by
    rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
    exact hsqω
  rw [hcvω, Pi.sub_apply, Pi.pow_apply, h₁ω, h₂ω, ProbabilityTheory.variance_eq_sub hmem2]
  rfl

/-- **Law of Total Variance via Regular Conditional Kernel**:
for any square-integrable measurable `Y : Ω → ℝ` and regular conditional probability kernel `κ` of
`Y` given `G`,
`Var[Y; P] = (∫ ω, Var[id; κ ω] ∂P) + Var[fun ω ↦ ∫ y, y ∂(κ ω); P]`. -/
theorem lawOfTotalVariance_kernel
    {Ω : Type*} {G mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hG : G ≤ mΩ) {Y : Ω → ℝ} (hY : Measurable Y)
    (hY2 : MemLp Y 2 P) {κ : @ProbabilityTheory.Kernel Ω ℝ G inferInstance}
    (hκ : IsRegularCondProb G P Y κ) :
    Var[Y; P] = (∫ ω, Var[id; κ ω] ∂P) + Var[fun ω ↦ ∫ y, y ∂(κ ω); P] := by
  have hY_int : Integrable Y P := hY2.integrable one_le_two
  have hce₁ : P[Y | G] =ᵐ[P] fun ω ↦ ∫ y, y ∂(κ ω) :=
    hκ.condExp_prod_ae_eq_integral hG (X := fun _ ↦ ()) measurable_const hY
      (f := fun p : Unit × ℝ ↦ p.2) continuous_snd.stronglyMeasurable hY_int
  rw [lawOfTotalVariance hG hY2,
    integral_congr_ae (hκ.condVar_ae_eq_variance_kernel hG hY hY2),
    ProbabilityTheory.variance_congr hce₁]

/-- **Kernel-Level Conditional Jensen's Inequality**:
for any continuous convex function `φ : ℝ → ℝ`, integrable measurable `Y : Ω → ℝ` with `φ ∘ Y`
integrable, and regular conditional kernel `κ` of `Y` given `G`,
`φ (∫ y, y ∂(κ ω)) ≤ ∫ y, φ y ∂(κ ω)` holds `P`-almost surely. -/
theorem conditionalJensen_kernel
    {Ω : Type*} {G mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hG : G ≤ mΩ) {Y : Ω → ℝ} (hY : Measurable Y)
    (hY_int : Integrable Y P) {κ : @ProbabilityTheory.Kernel Ω ℝ G inferInstance}
    (hκ : IsRegularCondProb G P Y κ) {φ : ℝ → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ)
    (hφY_int : Integrable (φ ∘ Y) P) :
    ∀ᵐ ω ∂P, φ (∫ y, y ∂(κ ω)) ≤ ∫ y, φ y ∂(κ ω) := by
  have : ProbabilityTheory.IsMarkovKernel κ := hκ.isMarkovKernel
  have hae_Y : ∀ᵐ ω ∂P, Integrable (id : ℝ → ℝ) (κ ω) :=
    hκ.integrable_ae hG (X := fun _ ↦ ()) measurable_const hY
      (f := fun p : Unit × ℝ ↦ p.2) continuous_snd.stronglyMeasurable hY_int
  have hae_φY : ∀ᵐ ω ∂P, Integrable φ (κ ω) :=
    hκ.integrable_ae hG (X := fun _ ↦ ()) measurable_const hY
      (f := fun p : Unit × ℝ ↦ φ p.2) (hφ_cont.comp continuous_snd).stronglyMeasurable hφY_int
  filter_upwards [hae_Y, hae_φY] with ω hYω hφω
  exact hφ_conv.map_integral_le hφ_cont.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ ↦ mem_univ _) hYω hφω

/-- **Conditional Expectation Jensen's Inequality**:
for any continuous convex function `φ : ℝ → ℝ` and integrable measurable `Y : Ω → ℝ` with `φ ∘ Y`
integrable, `φ (P[Y | G] ω) ≤ P[φ ∘ Y | G] ω` holds `P`-almost surely. -/
theorem conditionalJensen_ae
    {Ω : Type*} {G mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hG : G ≤ mΩ) {Y : Ω → ℝ} (hY : Measurable Y)
    (hY_int : Integrable Y P) {φ : ℝ → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ)
    (hφY_int : Integrable (φ ∘ Y) P) :
    (fun ω ↦ φ (P[Y | G] ω)) ≤ᵐ[P] P[φ ∘ Y | G] := by
  let κ := regularCondProbKernel G P Y
  have hκ : IsRegularCondProb G P Y κ := isRegularCondProb_regularCondProbKernel hG hY
  have hce₁ : P[Y | G] =ᵐ[P] fun ω ↦ ∫ y, y ∂(κ ω) :=
    hκ.condExp_prod_ae_eq_integral hG (X := fun _ ↦ ()) measurable_const hY
      (f := fun p : Unit × ℝ ↦ p.2) continuous_snd.stronglyMeasurable hY_int
  have hce₂ : P[φ ∘ Y | G] =ᵐ[P] fun ω ↦ ∫ y, φ y ∂(κ ω) :=
    hκ.condExp_prod_ae_eq_integral hG (X := fun _ ↦ ()) measurable_const hY
      (f := fun p : Unit × ℝ ↦ φ p.2) (hφ_cont.comp continuous_snd).stronglyMeasurable hφY_int
  have hj := conditionalJensen_kernel hG hY hY_int hκ hφ_conv hφ_cont hφY_int
  filter_upwards [hce₁, hce₂, hj] with ω h₁ h₂ h₃
  rw [h₁, h₂]; exact h₃

/-- **Rao–Blackwell Preservation of Unbiasedness**: conditioning an estimator `δ` on a
sub-`σ`-algebra `G ≤ mΩ` preserves its expectation. -/
theorem raoBlackwell_unbiased
    {Ω : Type*} {G mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hG : G ≤ mΩ) {δ : Ω → ℝ} {θ : ℝ}
    (h_unb : ∫ ω, δ ω ∂P = θ) :
    ∫ ω, P[δ | G] ω ∂P = θ := by
  rw [integral_condExp hG, h_unb]

/-- **Rao–Blackwell Convex-Loss Risk Reduction**:
for any nonnegative continuous convex loss `L : ℝ → ℝ`, parameter `θ : ℝ`, and integrable
measurable estimator `δ : Ω → ℝ` with finite risk `∫ L(δ - θ) ∂P`, conditioning on `G ≤ mΩ`
never increases expected loss: `∫ ω, L (P[δ | G] ω - θ) ∂P ≤ ∫ ω, L (δ ω - θ) ∂P`. -/
theorem raoBlackwell_convexLoss_le
    {Ω : Type*} {G mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hG : G ≤ mΩ) {δ : Ω → ℝ} (hδ : Measurable δ)
    (hδ_int : Integrable δ P) (θ : ℝ) {L : ℝ → ℝ}
    (hL_conv : ConvexOn ℝ Set.univ L) (hL_cont : Continuous L)
    (hL_nonneg : ∀ x : ℝ, 0 ≤ L x)
    (hL_int : Integrable (fun ω ↦ L (δ ω - θ)) P) :
    ∫ ω, L (P[δ | G] ω - θ) ∂P ≤ ∫ ω, L (δ ω - θ) ∂P := by
  let φ : ℝ → ℝ := fun x ↦ L (x - θ)
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hshift : a • x + b • y - θ = a • (x - θ) + b • (y - θ) := by
      simp only [smul_eq_mul]; linear_combination θ * hab
    simpa only [φ, hshift] using hL_conv.2 (mem_univ (x - θ)) (mem_univ (y - θ)) ha hb hab
  have hφ_cont : Continuous φ := hL_cont.comp (continuous_id.sub continuous_const)
  have hj : (fun ω ↦ L (P[δ | G] ω - θ)) ≤ᵐ[P] P[fun ω ↦ L (δ ω - θ) | G] :=
    conditionalJensen_ae hG hδ hδ_int hφ_conv hφ_cont hL_int
  have h_lhs_sm : StronglyMeasurable (fun ω ↦ L (P[δ | G] ω - θ)) :=
    hφ_cont.comp_stronglyMeasurable (stronglyMeasurable_condExp.mono hG)
  have h_lhs_int : Integrable (fun ω ↦ L (P[δ | G] ω - θ)) P := by
    refine Integrable.mono' (integrable_condExp (m := G) (f := fun ω ↦ L (δ ω - θ)) (μ := P))
      h_lhs_sm.aestronglyMeasurable ?_
    filter_upwards [hj] with ω hω
    rw [Real.norm_of_nonneg (hL_nonneg _)]; exact hω
  calc
    ∫ ω, L (P[δ | G] ω - θ) ∂P
        ≤ ∫ ω, P[fun ω' ↦ L (δ ω' - θ) | G] ω ∂P :=
          integral_mono_ae h_lhs_int integrable_condExp hj
    _ = ∫ ω, L (δ ω - θ) ∂P := integral_condExp hG

/-- **Rao–Blackwell Pythagorean MSE Decomposition**:
for any square-integrable estimator `δ : Ω → ℝ` and parameter `θ : ℝ`,
`𝔼[(δ - θ)²] = 𝔼[Var(δ | G)] + 𝔼[(𝔼[δ | G] - θ)²]`. -/
theorem raoBlackwell_mse_eq_add
    {Ω : Type*} {G mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hG : G ≤ mΩ) {δ : Ω → ℝ} (hδ2 : MemLp δ 2 P) (θ : ℝ) :
    ∫ ω, (δ ω - θ) ^ 2 ∂P =
      (∫ ω, Var[δ; P | G] ω ∂P) + ∫ ω, (P[δ | G] ω - θ) ^ 2 ∂P := by
  have hce2 : MemLp (P[δ | G]) 2 P := hδ2.condExp one_le_two
  have hmean : ∫ ω, P[δ | G] ω ∂P = ∫ ω, δ ω ∂P := integral_condExp hG
  have hvar_δ : Var[δ; P] = (∫ ω, δ ω ^ 2 ∂P) - (∫ ω, δ ω ∂P) ^ 2 :=
    ProbabilityTheory.variance_eq_sub hδ2
  have hvar_ce : Var[P[δ | G]; P] = (∫ ω, P[δ | G] ω ^ 2 ∂P) - (∫ ω, P[δ | G] ω ∂P) ^ 2 :=
    ProbabilityTheory.variance_eq_sub hce2
  have hmse_expand : ∀ (Z : Ω → ℝ), MemLp Z 2 P →
      ∫ ω, (Z ω - θ) ^ 2 ∂P = (∫ ω, Z ω ^ 2 ∂P) - 2 * θ * (∫ ω, Z ω ∂P) + θ ^ 2 := by
    intro Z hZ2
    have hZ_int : Integrable Z P := hZ2.integrable one_le_two
    have h1 : (fun ω ↦ (Z ω - θ) ^ 2) = fun ω ↦ (Z ω ^ 2 - (2 * θ) * Z ω) + θ ^ 2 := by
      ext ω; ring
    have hsub : Integrable (fun ω ↦ Z ω ^ 2 - (2 * θ) * Z ω) P :=
      hZ2.integrable_sq.sub (hZ_int.const_mul (2 * θ))
    rw [h1, integral_add hsub (integrable_const (θ ^ 2)),
      integral_sub hZ2.integrable_sq (hZ_int.const_mul (2 * θ)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  have hmse_δ := hmse_expand δ hδ2; have hmse_ce := hmse_expand (P[δ | G]) hce2
  have heve := lawOfTotalVariance hG hδ2
  rw [hmean] at hvar_ce hmse_ce; linarith

/-- **Rao–Blackwell MSE Risk Reduction**:
for any square-integrable estimator `δ : Ω → ℝ` and parameter `θ : ℝ`,
`𝔼[(𝔼[δ | G] - θ)²] ≤ 𝔼[(δ - θ)²]`. -/
theorem raoBlackwell_mse_le
    {Ω : Type*} {G mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hG : G ≤ mΩ) {δ : Ω → ℝ} (hδ2 : MemLp δ 2 P) (θ : ℝ) :
    ∫ ω, (P[δ | G] ω - θ) ^ 2 ∂P ≤ ∫ ω, (δ ω - θ) ^ 2 ∂P := by
  have hdecomp := raoBlackwell_mse_eq_add hG hδ2 θ
  have hnonneg : 0 ≤ ∫ ω, Var[δ; P | G] ω ∂P :=
    integral_nonneg_of_ae (condExp_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _))
  linarith

/-! ### Section 5: Concrete Non-Vacuity & Sharpness Examples -/

/-- Uniform probability measure on `Bool × Bool` assigning mass `1 / 4` to each of the four
atoms. -/
private noncomputable def witnessMeasure : Measure (Bool × Bool) :=
  ((1 : ℝ≥0∞) / 4) •
    (Measure.dirac (false, false) + Measure.dirac (false, true) +
      Measure.dirac (true, false) + Measure.dirac (true, true))

/-- The `σ`-algebra on `Bool × Bool` generated by the first coordinate `Prod.fst`. -/
@[instance_reducible]
private def witnessG : MeasurableSpace (Bool × Bool) :=
  MeasurableSpace.comap (Prod.fst : Bool × Bool → Bool) inferInstance

/-- Random variable `Y (b₁, b₂) = 2 · 𝟙(b₁) + 𝟙(b₂)` taking values `{0, 1, 2, 3}` on
`Bool × Bool`. -/
private def witnessY (p : Bool × Bool) : ℝ :=
  (if p.1 then (2 : ℝ) else 0) + (if p.2 then (1 : ℝ) else 0)

private noncomputable def witnessKernelFun (p : Bool × Bool) : Measure ℝ :=
  ((1 : ℝ≥0∞) / 2) • Measure.dirac (if p.1 then (2 : ℝ) else 0) +
  ((1 : ℝ≥0∞) / 2) • Measure.dirac (if p.1 then (3 : ℝ) else 1)

private lemma measurable_witnessKernelFun :
    @Measurable (Bool × Bool) (Measure ℝ) witnessG inferInstance witnessKernelFun := by
  have hfst : @Measurable (Bool × Bool) Bool witnessG inferInstance Prod.fst :=
    comap_measurable Prod.fst
  have hbool : Measurable fun b : Bool ↦
      ((1 : ℝ≥0∞) / 2) • Measure.dirac (if b then (2 : ℝ) else 0) +
      ((1 : ℝ≥0∞) / 2) • Measure.dirac (if b then (3 : ℝ) else 1) :=
    measurable_of_countable _
  exact hbool.comp hfst

/-- Explicit regular conditional probability kernel of `witnessY` given `witnessG`. -/
private noncomputable def witnessKernel :
    @ProbabilityTheory.Kernel (Bool × Bool) ℝ witnessG inferInstance :=
  @ProbabilityTheory.Kernel.mk (Bool × Bool) ℝ witnessG inferInstance
    witnessKernelFun measurable_witnessKernelFun

/-- Pointwise evaluation formula for `witnessKernel`. -/
private lemma witnessKernel_apply (p : Bool × Bool) :
    witnessKernel p =
      ((1 : ℝ≥0∞) / 2) • Measure.dirac (if p.1 then (2 : ℝ) else 0) +
      ((1 : ℝ≥0∞) / 2) • Measure.dirac (if p.1 then (3 : ℝ) else 1) := by
  rw [witnessKernel, @ProbabilityTheory.Kernel.coe_mk (Bool × Bool) ℝ witnessG inferInstance
    witnessKernelFun measurable_witnessKernelFun]
  rfl

/-- `witnessMeasure` is a probability measure on `Bool × Bool`. -/
private lemma isProbabilityMeasure_witnessMeasure : IsProbabilityMeasure witnessMeasure := by
  constructor
  simp only [witnessMeasure, smul_apply, add_apply, measure_univ, smul_eq_mul]
  have h4 : (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 := by norm_num
  rw [h4, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]

/-- `witnessG` is a sub-`σ`-algebra of the discrete `σ`-algebra on `Bool × Bool`. -/
private lemma witnessG_le : witnessG ≤ (inferInstance : MeasurableSpace (Bool × Bool)) :=
  measurable_fst.comap_le

private lemma lintegral_witnessMeasure (f : Bool × Bool → ℝ≥0∞) :
    ∫⁻ p, f p ∂witnessMeasure =
      ((1 : ℝ≥0∞) / 4) *
        (f (false, false) + f (false, true) + f (true, false) + f (true, true)) := by
  simp only [witnessMeasure, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac,
    smul_eq_mul]

private lemma integral_witnessMeasure (f : Bool × Bool → ℝ) :
    ∫ p, f p ∂witnessMeasure =
      (1 / 4 : ℝ) * (f (false, false) + f (false, true) + f (true, false) + f (true, true)) := by
  have h14 : ((1 : ℝ≥0∞) / 4).toReal = (1 / 4 : ℝ) := by norm_num
  simp only [witnessMeasure, integral_smul_measure, integral_add_measure
    (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_add_measure
      ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp)))
      (integrable_dirac (by simp)),
    integral_add_measure
      (((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).add_measure
        (integrable_dirac (by simp)))
      (integrable_dirac (by simp)),
    integral_dirac, h14, smul_eq_mul]

/-- `witnessKernel` is a regular conditional probability of `witnessY` given `witnessG`. -/
private theorem isRegularCondProb_witness :
    IsRegularCondProb witnessG witnessMeasure witnessY witnessKernel := by
  have hM : ProbabilityTheory.IsMarkovKernel witnessKernel := by
    refine ⟨fun p ↦ ⟨?_⟩⟩
    rw [witnessKernel_apply]; simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  refine ⟨hM, fun B hB A hA ↦ ?_⟩
  rcases hB with ⟨S, -, rfl⟩
  have hlhs : ∫⁻ p in Prod.fst ⁻¹' S, witnessKernel p A ∂witnessMeasure =
      ∫⁻ p, (Prod.fst ⁻¹' S).indicator (fun q ↦ witnessKernel q A) p ∂witnessMeasure :=
    (lintegral_indicator (measurable_fst (MeasurableSet.of_discrete (s := S))) _).symm
  rw [hlhs, lintegral_witnessMeasure]
  simp only [witnessMeasure, smul_apply, add_apply, Measure.dirac_apply' _
    ((measurable_fst (MeasurableSet.of_discrete (s := S))).inter (Measurable.of_discrete hA)),
    smul_eq_mul]
  have hterm : ∀ b : Bool,
      (Prod.fst ⁻¹' S).indicator (fun q ↦ witnessKernel q A) (b, false) +
        (Prod.fst ⁻¹' S).indicator (fun q ↦ witnessKernel q A) (b, true) =
      (Prod.fst ⁻¹' S ∩ witnessY ⁻¹' A).indicator 1 (b, false) +
        (Prod.fst ⁻¹' S ∩ witnessY ⁻¹' A).indicator 1 (b, true) := fun b ↦ by
    by_cases hb : b ∈ S
    · simp only [indicator_of_mem (show (b, false) ∈ Prod.fst ⁻¹' S from hb),
        indicator_of_mem (show (b, true) ∈ Prod.fst ⁻¹' S from hb), witnessKernel_apply,
        add_apply, smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
      have hhalf : ∀ x y : ℝ≥0∞,
          ((1 / 2) * x + (1 / 2) * y) + ((1 / 2) * x + (1 / 2) * y) = x + y := fun x y ↦ by
        calc
          ((1 / 2 : ℝ≥0∞) * x + (1 / 2) * y) + ((1 / 2) * x + (1 / 2) * y)
              = ((1 / 2 : ℝ≥0∞) + 1 / 2) * x + ((1 / 2 : ℝ≥0∞) + 1 / 2) * y := by ring
          _ = x + y := by
              rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num), one_mul, one_mul]
      rw [hhalf]
      have hind : ∀ q : Bool × Bool, q.1 ∈ S →
          (Prod.fst ⁻¹' S ∩ witnessY ⁻¹' A).indicator (1 : Bool × Bool → ℝ≥0∞) q =
            A.indicator 1 (witnessY q) := fun q hq ↦ by
        by_cases hA_q : witnessY q ∈ A
        · simp [indicator_of_mem (show q ∈ Prod.fst ⁻¹' S ∩ witnessY ⁻¹' A from ⟨hq, hA_q⟩),
            indicator_of_mem hA_q]
        · simp [indicator_of_notMem
              (show q ∉ Prod.fst ⁻¹' S ∩ witnessY ⁻¹' A from fun h ↦ hA_q h.2),
            indicator_of_notMem hA_q]
      rw [hind (b, false) hb, hind (b, true) hb]
      cases b
      · rw [show witnessY (false, false) = 0 by norm_num [witnessY],
          show witnessY (false, true) = 1 by norm_num [witnessY]]
        simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [show witnessY (true, false) = 2 by norm_num [witnessY],
          show witnessY (true, true) = 3 by norm_num [witnessY]]
        simp only [↓reduceIte]
    · simp [show (b, false) ∉ Prod.fst ⁻¹' S from hb,
        show (b, true) ∉ Prod.fst ⁻¹' S from hb]
  congr 1
  calc
    _ = ((Prod.fst ⁻¹' S).indicator (fun q ↦ witnessKernel q A) (false, false) +
          (Prod.fst ⁻¹' S).indicator (fun q ↦ witnessKernel q A) (false, true)) +
        ((Prod.fst ⁻¹' S).indicator (fun q ↦ witnessKernel q A) (true, false) +
          (Prod.fst ⁻¹' S).indicator (fun q ↦ witnessKernel q A) (true, true)) := by ring
    _ = _ := by rw [hterm false, hterm true]; ring

private lemma witnessKernel_integral_id (p : Bool × Bool) :
    ∫ y, y ∂(witnessKernel p) = if p.1 then (5 / 2 : ℝ) else 1 / 2 := by
  have h12 : ((1 : ℝ≥0∞) / 2).toReal = (1 / 2 : ℝ) := by norm_num
  rw [witnessKernel_apply, integral_add_measure
    ((integrable_dirac (by simp)).smul_measure (by norm_num))
    ((integrable_dirac (by simp)).smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, h12]
  cases p.1 <;> norm_num

private lemma witnessKernel_variance_id (p : Bool × Bool) :
    Var[id; witnessKernel p] = (1 / 4 : ℝ) := by
  have : ProbabilityTheory.IsMarkovKernel witnessKernel := isRegularCondProb_witness.isMarkovKernel
  rw [ProbabilityTheory.variance_eq_integral measurable_id.aemeasurable]
  have hm := witnessKernel_integral_id p
  simp only [id_eq] at hm ⊢
  rw [hm, witnessKernel_apply]
  have h12 : ((1 : ℝ≥0∞) / 2).toReal = (1 / 2 : ℝ) := by norm_num
  rw [integral_add_measure
    ((integrable_dirac (by simp)).smul_measure (by norm_num))
    ((integrable_dirac (by simp)).smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, h12]
  cases p.1 <;> norm_num

/-- Both terms in Eve's law (`𝔼[Var(Y | G)] = 1 / 4` and `Var(𝔼[Y | G]) = 1`, summing to
`Var(Y) = 5 / 4`) are strictly positive on the concrete `Bool × Bool` witness. -/
private theorem witness_eve_both_pos :
    (∫ p, Var[id; witnessKernel p] ∂witnessMeasure = (1 / 4 : ℝ)) ∧
    (Var[fun p ↦ ∫ y, y ∂(witnessKernel p); witnessMeasure] = (1 : ℝ)) ∧
    (Var[witnessY; witnessMeasure] = (5 / 4 : ℝ)) ∧
    (0 < ∫ p, Var[id; witnessKernel p] ∂witnessMeasure) ∧
    (0 < Var[fun p ↦ ∫ y, y ∂(witnessKernel p); witnessMeasure]) := by
  have : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  have h1 : ∫ p, Var[id; witnessKernel p] ∂witnessMeasure = (1 / 4 : ℝ) := by
    simp_rw [witnessKernel_variance_id]; rw [integral_const, probReal_univ, one_smul]
  have h2 : Var[fun p ↦ ∫ y, y ∂(witnessKernel p); witnessMeasure] = (1 : ℝ) := by
    simp_rw [witnessKernel_integral_id]
    rw [ProbabilityTheory.variance_eq_integral Measurable.of_discrete.aemeasurable,
      integral_witnessMeasure]
    have hmean : ∫ p, (if p.1 then (5 / 2 : ℝ) else 1 / 2) ∂witnessMeasure = (3 / 2 : ℝ) := by
      rw [integral_witnessMeasure]; norm_num
    rw [hmean]; norm_num
  have hY2 : MemLp witnessY 2 witnessMeasure := by
    refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 3
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rcases p with ⟨_ | _, _ | _⟩ <;> norm_num [witnessY]
  have h3 : Var[witnessY; witnessMeasure] = (5 / 4 : ℝ) := by
    rw [@lawOfTotalVariance_kernel (Bool × Bool) witnessG inferInstance witnessMeasure _
      witnessG_le witnessY Measurable.of_discrete hY2 witnessKernel isRegularCondProb_witness,
      h1, h2]; norm_num
  exact ⟨h1, h2, h3, by linarith, by linarith⟩

/-- Explicit non-continuous Carathéodory integrand `(x, y) ↦ 𝟙(x > 0) + y²` on `ℝ × ℝ`. -/
private noncomputable def witnessCaratheodory (p : ℝ × ℝ) : ℝ :=
  (if p.1 ≤ 0 then (0 : ℝ) else 1) + p.2 ^ 2

/-- `witnessCaratheodory` satisfies `IsCaratheodory` and is therefore jointly measurable. -/
private theorem isCaratheodory_witness :
    IsCaratheodory witnessCaratheodory ∧ Measurable witnessCaratheodory := by
  have hc : IsCaratheodory witnessCaratheodory :=
    ⟨fun y ↦ show Measurable fun x : ℝ ↦ (if x ≤ 0 then (0 : ℝ) else 1) + y ^ 2 from
        (Measurable.ite measurableSet_Iic measurable_const measurable_const).add measurable_const,
      fun x ↦ show Continuous fun y : ℝ ↦ (if x ≤ 0 then (0 : ℝ) else 1) + y ^ 2 from
        continuous_const.add (continuous_id.pow 2)⟩
  exact ⟨hc, IsCaratheodory.measurable hc⟩

/-- Positive Doob–Dynkin witness: `x ↦ x ^ 2` is measurable with respect to `σ(id)` and factors
measurably through `id : ℝ → ℝ`. -/
private theorem doobDynkin_sq_factors_through_id :
    Measurable[(borel ℝ).comap (id : ℝ → ℝ)] (fun x : ℝ ↦ x ^ 2) ∧
      ∃ g : ℝ → ℝ, Measurable g ∧ (fun x : ℝ ↦ x ^ 2) = g ∘ id := by
  have hmeas : Measurable[(borel ℝ).comap (id : ℝ → ℝ)] (fun x : ℝ ↦ x ^ 2) := by
    rw [measurable_iff_comap_le, BorelSpace.measurable_eq (α := ℝ)]
    exact MeasurableSpace.comap_sq_le_comap_id_real
  exact ⟨hmeas, ⟨fun x ↦ x ^ 2, measurable_id.pow_const 2, rfl⟩⟩

/-- Negative Doob–Dynkin sharpness witness: `id : ℝ → ℝ` does not factor through `x ↦ x ^ 2` and
is therefore not measurable with respect to `σ(x ↦ x ^ 2)`. -/
private theorem doobDynkin_id_not_factors_through_sq :
    ¬ Measurable[(borel ℝ).comap (fun x : ℝ ↦ x ^ 2)] (id : ℝ → ℝ) ∧
      ¬ ∃ g : ℝ → ℝ, Measurable g ∧ (id : ℝ → ℝ) = g ∘ (fun x : ℝ ↦ x ^ 2) := by
  have hnot_fac : ¬ ∃ g : ℝ → ℝ, Measurable g ∧ (id : ℝ → ℝ) = g ∘ (fun x : ℝ ↦ x ^ 2) := by
    rintro ⟨g, -, hg⟩
    have h1 : (1 : ℝ) = g (1 ^ 2) := congr_fun hg 1
    have h2 : (-1 : ℝ) = g ((-1) ^ 2) := congr_fun hg (-1)
    linarith [h1, h2, congr_arg g (show (1 : ℝ) ^ 2 = (-1) ^ 2 by norm_num)]
  have hnot_meas : ¬ Measurable[(borel ℝ).comap (fun x : ℝ ↦ x ^ 2)] (id : ℝ → ℝ) := fun hm ↦
    hnot_fac (doobDynkin_real_factorization.mp (by rwa [BorelSpace.measurable_eq (α := ℝ)]))
  exact ⟨hnot_meas, hnot_fac⟩

end

end PaperLib.Probability.Conditional.DoobDynkin
