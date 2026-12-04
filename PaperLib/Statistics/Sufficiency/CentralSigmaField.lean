module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
public import Mathlib.Probability.Independence.Conditional

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Central Dimension Reduction Sigma-Fields

Null-completed sub-$\sigma$-algebras, sufficient dimension-reduction (SDR) $\sigma$-fields
$\mathcal{G} \subseteq \overline{\sigma(X)}$ satisfying $Y \perp\!\!\!\perp X \mid \mathcal{G}$,
the conditional-probability sufficiency characterization, equivalence with conditional
independence on standard Borel spaces, and existence, inclusion minimality, and uniqueness of the
central dimension-reduction $\sigma$-field $\mathcal{S}_{Y \mid X}$ under $\sigma$-finite
conditional domination, proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.nullCompleteSubalgebra`: $P$-null completion of a sub-$\sigma$-algebra
  inside an ambient $\sigma$-algebra `m₀`, together with `le_nullCompleteSubalgebra`,
  `nullCompleteSubalgebra_le`, `nullCompleteSubalgebra_mono`, `nullCompleteSubalgebra_idem`,
  `condExp_nullCompleteSubalgebra_ae_eq`, `aestronglyMeasurable_of_le_nullCompleteSubalgebra`, and
  `measurable_of_ae_eq_of_nullCompleteSubalgebra`.
- `ProbabilityTheory.IsSDRSigmaField`, `ProbabilityTheory.IsCompleteSDRSigmaField`,
  `ProbabilityTheory.centralSDRSigmaField`: dimension-reduction $\sigma$-fields, $P$-complete SDR
  $\sigma$-fields, and the central SDR $\sigma$-field $\mathcal{S}_{Y \mid X}$.
- `ProbabilityTheory.isSDRSigmaField_iff_forall_condExp_ae_eq`,
  `ProbabilityTheory.isSDRSigmaField_iff_isCompleteSDRSigmaField_nullCompleteSubalgebra`,
  `ProbabilityTheory.isCompleteSDRSigmaField_nullCompleteSubalgebra_comap`,
  `ProbabilityTheory.isSDRSigmaField_iff_condIndep`: conditional-probability sufficiency
  characterization of SDR $\sigma$-fields, null-completion equivalence, full-covariate completion,
  and standard-Borel `CondIndep` equivalence.
- `ProbabilityTheory.isCompleteSDRSigmaField_centralSDRSigmaField`,
  `ProbabilityTheory.centralSDRSigmaField_le`,
  `ProbabilityTheory.eq_centralSDRSigmaField_of_isMinimum`: existence, inclusion minimality, and
  uniqueness of $\mathcal{S}_{Y \mid X}$ under $\sigma$-finite conditional domination.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Null-completed sub-sigma-algebras -/

section NullComplete

variable {Ω : Type*}

/-- The $P$-null completion of a sub-$\sigma$-algebra `G` inside an ambient $\sigma$-algebra
`m₀`: the $\sigma$-algebra of `m₀`-measurable sets that agree $P$-almost everywhere with some
`G`-measurable set. -/
@[instance_reducible]
def nullCompleteSubalgebra (m₀ : MeasurableSpace Ω) (P : Measure Ω)
    (G : MeasurableSpace Ω) : MeasurableSpace Ω :=
  m₀ ⊓ eventuallyMeasurableSpace G (ae P)

/-- Defining formula of `nullCompleteSubalgebra`. -/
theorem nullCompleteSubalgebra_def (m₀ : MeasurableSpace Ω) (P : Measure Ω)
    (G : MeasurableSpace Ω) :
    nullCompleteSubalgebra m₀ P G = m₀ ⊓ eventuallyMeasurableSpace G (ae P) :=
  rfl

/-- Characterization of measurable sets in `nullCompleteSubalgebra m₀ P G`. -/
@[simp]
theorem measurableSet_nullCompleteSubalgebra_iff (m₀ : MeasurableSpace Ω) (P : Measure Ω)
    (G : MeasurableSpace Ω) (s : Set Ω) :
    MeasurableSet[nullCompleteSubalgebra m₀ P G] s ↔
      MeasurableSet[m₀] s ∧ ∃ t, MeasurableSet[G] t ∧ s =ᵐ[P] t :=
  Iff.rfl

/-- Every null-completed sub-$\sigma$-algebra inside `m₀` is contained in `m₀`. -/
theorem nullCompleteSubalgebra_le (m₀ : MeasurableSpace Ω) (P : Measure Ω)
    (G : MeasurableSpace Ω) :
    nullCompleteSubalgebra m₀ P G ≤ m₀ :=
  inf_le_left

/-- Every sub-$\sigma$-algebra `G ≤ m₀` is contained in its $P$-null completion inside `m₀`. -/
theorem le_nullCompleteSubalgebra (m₀ : MeasurableSpace Ω) (P : Measure Ω)
    {G : MeasurableSpace Ω} (hG : G ≤ m₀) :
    G ≤ nullCompleteSubalgebra m₀ P G :=
  le_inf hG le_eventuallyMeasurableSpace

/-- Monotonicity of `nullCompleteSubalgebra` in the underlying sub-$\sigma$-algebra. -/
theorem nullCompleteSubalgebra_mono (m₀ : MeasurableSpace Ω) (P : Measure Ω)
    {G₁ G₂ : MeasurableSpace Ω} (h : G₁ ≤ G₂) :
    nullCompleteSubalgebra m₀ P G₁ ≤ nullCompleteSubalgebra m₀ P G₂ :=
  fun _ ⟨hs₀, t, ht, hst⟩ ↦ ⟨hs₀, t, h _ ht, hst⟩

/-- Idempotence of $P$-null completion inside `m₀`. -/
@[simp]
theorem nullCompleteSubalgebra_idem (m₀ : MeasurableSpace Ω) (P : Measure Ω)
    (G : MeasurableSpace Ω) :
    nullCompleteSubalgebra m₀ P (nullCompleteSubalgebra m₀ P G) =
      nullCompleteSubalgebra m₀ P G := by
  refine le_antisymm ?_ (le_nullCompleteSubalgebra m₀ P (nullCompleteSubalgebra_le m₀ P G))
  rintro s ⟨hs₀, t, ⟨_, u, hu, htu⟩, hst⟩
  exact ⟨hs₀, u, hu, hst.trans htu⟩

/-- Conditioning an integrable function on `nullCompleteSubalgebra m₀ P G` agrees $P$-almost
everywhere with conditioning on `G`. -/
theorem condExp_nullCompleteSubalgebra_ae_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    (hG : G ≤ m₀) [SigmaFinite (P.trim hG)] (f : Ω → E) :
    P[f | nullCompleteSubalgebra m₀ P G] =ᵐ[P] P[f | G] := by
  by_cases hf : Integrable f P
  swap
  · simp only [condExp_of_not_integrable hf]
    rfl
  have hG' : nullCompleteSubalgebra m₀ P G ≤ m₀ := nullCompleteSubalgebra_le m₀ P G
  have hGG' : G ≤ nullCompleteSubalgebra m₀ P G := le_nullCompleteSubalgebra m₀ P hG
  have : SigmaFinite (P.trim hG') := sigmaFiniteTrim_mono hG' hGG'
  refine (ae_eq_condExp_of_forall_setIntegral_eq hG' hf
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_)
    (stronglyMeasurable_condExp.mono hGG').aestronglyMeasurable).symm
  rcases hs with ⟨_, t, ht, hst⟩
  rw [setIntegral_congr_set hst, setIntegral_condExp hG hf ht, setIntegral_congr_set hst.symm]

/-- Any function valued in a complete metric space that is strongly measurable with respect to a
$\sigma$-algebra contained in `nullCompleteSubalgebra m₀ P H` is $P$-almost everywhere strongly
measurable with respect to `H`. -/
theorem aestronglyMeasurable_of_le_nullCompleteSubalgebra {E : Type*} [MetricSpace E]
    [CompleteSpace E] {G H m₀ : MeasurableSpace Ω} {P : Measure Ω}
    (hGH : G ≤ nullCompleteSubalgebra m₀ P H) {f : Ω → E} (hf : StronglyMeasurable[G] f) :
    AEStronglyMeasurable[H] f P := by
  classical
  rcases isEmpty_or_nonempty E with hE | hE
  · have : IsEmpty Ω := Function.isEmpty f
    exact ⟨f, StronglyMeasurable.of_subsingleton_dom, EventuallyEq.rfl⟩
  let z₀ : E := hE.some
  induction f, hf using StronglyMeasurable.induction' with
  | const z => exact aestronglyMeasurable_const
  | @pcw g₁ g₂ s _ _ hs h₁ h₂ =>
    rcases hGH _ hs with ⟨_, t, ht, hst⟩
    refine ⟨t.piecewise (h₁.mk g₁) (h₂.mk g₂),
      h₁.stronglyMeasurable_mk.piecewise ht h₂.stronglyMeasurable_mk, ?_⟩
    filter_upwards [hst, h₁.ae_eq_mk, h₂.ae_eq_mk] with ω hω hω₁ hω₂
    by_cases hωs : ω ∈ s
    · have hωt : ω ∈ t := hω.mp hωs
      simp [hωs, hωt, hω₁]
    · have hωt : ω ∉ t := fun ht_mem ↦ hωs (hω.mpr ht_mem)
      simp [hωs, hωt, hω₂]
  | @lim g i _ _ h₁ h₂ =>
    let g' : ℕ → Ω → E := fun n ↦ (h₁ n).mk (g n)
    let S : Set Ω := {ω | CauchySeq fun n ↦ g' n ω}
    have hS_eq : S = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m : ℕ, ⋂ (_ : N ≤ m), ⋂ n : ℕ, ⋂ (_ : N ≤ n),
        {ω | dist (g' m ω) (g' n ω) < 1 / ((k : ℝ) + 1)} := by
      ext ω
      simp only [S, mem_ofPred_eq, Metric.cauchySeq_iff, mem_iInter, mem_iUnion]
      refine ⟨fun h k ↦ h _ (one_div_pos.mpr (Nat.cast_add_one_pos k)), fun h ε hε ↦ ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h k
      exact ⟨N, fun m hm n hn ↦ (hN m hm n hn).trans hk⟩
    have hS : MeasurableSet[H] S := by
      rw [hS_eq]
      exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
        MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
        ((h₁ m).stronglyMeasurable_mk.dist (h₁ n).stronglyMeasurable_mk).measurable
          measurableSet_Iio
    let h_seq : ℕ → Ω → E := fun n ↦ S.piecewise (g' n) (fun _ ↦ z₀)
    let f' : Ω → E := fun ω ↦ atTop.limUnder (fun n ↦ h_seq n ω)
    have hh_sm : ∀ n, StronglyMeasurable[H] (h_seq n) := fun n ↦
      (h₁ n).stronglyMeasurable_mk.piecewise hS stronglyMeasurable_const
    have h_conv : ∀ ω, Tendsto (fun n ↦ h_seq n ω) atTop (𝓝 (f' ω)) := by
      intro ω
      by_cases hω : ω ∈ S
      · obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hω
        have h_eq : (fun n ↦ h_seq n ω) = fun n ↦ g' n ω :=
          funext fun n ↦ by simp [h_seq, hω]
        have hl' : Tendsto (fun n ↦ h_seq n ω) atTop (𝓝 l) := h_eq ▸ hl
        simpa only [f', hl'.limUnder_eq] using hl'
      · have h_eq : (fun n ↦ h_seq n ω) = fun _ ↦ z₀ :=
          funext fun n ↦ by simp [h_seq, hω]
        have hl' : Tendsto (fun n ↦ h_seq n ω) atTop (𝓝 z₀) := h_eq ▸ tendsto_const_nhds
        simpa only [f', hl'.limUnder_eq] using hl'
    refine ⟨f', stronglyMeasurable_of_tendsto atTop hh_sm (tendsto_pi_nhds.mpr h_conv), ?_⟩
    filter_upwards [ae_all_iff.mpr fun n ↦ (h₁ n).ae_eq_mk] with ω hω
    have h_eq_g : (fun n ↦ g' n ω) = fun n ↦ g n ω :=
      funext fun n ↦ (hω n).symm
    have htend' : Tendsto (fun n ↦ g' n ω) atTop (𝓝 (i ω)) := h_eq_g ▸ h₂ ω
    have hωS : ω ∈ S := htend'.cauchySeq
    have h_eq_h : (fun n ↦ h_seq n ω) = fun n ↦ g' n ω :=
      funext fun n ↦ by simp [h_seq, hωS]
    have htend_h : Tendsto (fun n ↦ h_seq n ω) atTop (𝓝 (i ω)) := h_eq_h ▸ htend'
    exact htend_h.limUnder_eq.symm

/-- If `G` contains all $P$-null sets in `m₀`, then any `m₀`-measurable function agreeing
$P$-almost everywhere with a `G`-measurable function is `G`-measurable. -/
theorem measurable_of_ae_eq_of_nullCompleteSubalgebra {β : Type*} [MeasurableSpace β]
    {G m₀ : MeasurableSpace Ω} {P : Measure Ω}
    (hGc : nullCompleteSubalgebra m₀ P G ≤ G) {f g : Ω → β}
    (hf : Measurable[m₀] f) (hg : Measurable[G] g) (hfg : f =ᵐ[P] g) :
    Measurable[G] f :=
  fun _ hs ↦ hGc _ ⟨hf hs, _, hg hs, hfg.preimage _⟩

end NullComplete

/-! ### 2. Dimension-reduction sigma-fields and sufficiency characterization -/

section SDRSigmaField

variable {Ω 𝒳 𝒴 : Type*} [m𝒳 : MeasurableSpace 𝒳] [m𝒴 : MeasurableSpace 𝒴]

/-- A sub-$\sigma$-algebra `G` is a *sufficient dimension-reduction (SDR) $\sigma$-field* for `Y`
given `X` under `P` if `G` lies inside the $P$-null completion of $\sigma(X)$ and $Y$ and $X$ are
conditionally independent given `G`. -/
def IsSDRSigmaField {m₀ : MeasurableSpace Ω} (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (G : MeasurableSpace Ω) : Prop :=
  G ≤ nullCompleteSubalgebra m₀ P (MeasurableSpace.comap X m𝒳) ∧
    ∀ C, MeasurableSet C → ∀ A, MeasurableSet A →
      P⟦Y ⁻¹' C ∩ X ⁻¹' A | G⟧ =ᵐ[P] P⟦Y ⁻¹' C | G⟧ * P⟦X ⁻¹' A | G⟧

/-- Defining equivalence for `IsSDRSigmaField`. -/
theorem isSDRSigmaField_def {m₀ : MeasurableSpace Ω} (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (G : MeasurableSpace Ω) :
    IsSDRSigmaField P X Y G ↔
      G ≤ nullCompleteSubalgebra m₀ P (MeasurableSpace.comap X m𝒳) ∧
        ∀ C, MeasurableSet C → ∀ A, MeasurableSet A →
          P⟦Y ⁻¹' C ∩ X ⁻¹' A | G⟧ =ᵐ[P] P⟦Y ⁻¹' C | G⟧ * P⟦X ⁻¹' A | G⟧ :=
  Iff.rfl

/-- Unfolding equivalence for `IsSDRSigmaField`. -/
@[simp, grind =]
theorem isSDRSigmaField_iff {m₀ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → 𝒳} {Y : Ω → 𝒴}
    {G : MeasurableSpace Ω} :
    IsSDRSigmaField P X Y G ↔
      G ≤ nullCompleteSubalgebra m₀ P (MeasurableSpace.comap X m𝒳) ∧
        ∀ C, MeasurableSet C → ∀ A, MeasurableSet A →
          P⟦Y ⁻¹' C ∩ X ⁻¹' A | G⟧ =ᵐ[P] P⟦Y ⁻¹' C | G⟧ * P⟦X ⁻¹' A | G⟧ :=
  Iff.rfl

/-- Every SDR $\sigma$-field is a sub-$\sigma$-algebra of the ambient $\sigma$-algebra `m₀`. -/
theorem IsSDRSigmaField.le_m₀ {m₀ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → 𝒳} {Y : Ω → 𝒴}
    {G : MeasurableSpace Ω} (hG : IsSDRSigmaField P X Y G) : G ≤ m₀ :=
  hG.1.trans (nullCompleteSubalgebra_le m₀ P _)

/-- A $P$-complete sufficient dimension-reduction $\sigma$-field for `Y` given `X`: an SDR
$\sigma$-field containing all $P$-null sets in `m₀`. -/
def IsCompleteSDRSigmaField {m₀ : MeasurableSpace Ω} (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (G : MeasurableSpace Ω) : Prop :=
  nullCompleteSubalgebra m₀ P G ≤ G ∧ IsSDRSigmaField P X Y G

/-- Defining equivalence for `IsCompleteSDRSigmaField`. -/
theorem isCompleteSDRSigmaField_def {m₀ : MeasurableSpace Ω} (P : Measure Ω) (X : Ω → 𝒳)
    (Y : Ω → 𝒴) (G : MeasurableSpace Ω) :
    IsCompleteSDRSigmaField P X Y G ↔
      nullCompleteSubalgebra m₀ P G ≤ G ∧ IsSDRSigmaField P X Y G :=
  Iff.rfl

/-- Unfolding equivalence for `IsCompleteSDRSigmaField`. -/
@[simp, grind =]
theorem isCompleteSDRSigmaField_iff {m₀ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → 𝒳}
    {Y : Ω → 𝒴} {G : MeasurableSpace Ω} :
    IsCompleteSDRSigmaField P X Y G ↔
      nullCompleteSubalgebra m₀ P G ≤ G ∧ IsSDRSigmaField P X Y G :=
  Iff.rfl

/-- Any $P$-complete SDR $\sigma$-field equals its own $P$-null completion inside `m₀`. -/
theorem IsCompleteSDRSigmaField.nullCompleteSubalgebra_eq {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → 𝒳} {Y : Ω → 𝒴} {G : MeasurableSpace Ω} (hG : IsCompleteSDRSigmaField P X Y G) :
    nullCompleteSubalgebra m₀ P G = G :=
  le_antisymm hG.1 (le_nullCompleteSubalgebra m₀ P hG.2.le_m₀)

/-- The *central dimension-reduction $\sigma$-field* (or *central $\sigma$-field*)
$\mathcal{S}_{Y \mid X}$, defined as the intersection of all $P$-complete SDR $\sigma$-fields for
`Y` given `X`. -/
@[instance_reducible]
def centralSDRSigmaField {m₀ : MeasurableSpace Ω} (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → 𝒴) :
    MeasurableSpace Ω :=
  sInf {G | IsCompleteSDRSigmaField P X Y G}

/-- Defining formula for `centralSDRSigmaField`. -/
theorem centralSDRSigmaField_def {m₀ : MeasurableSpace Ω} (P : Measure Ω) (X : Ω → 𝒳)
    (Y : Ω → 𝒴) :
    centralSDRSigmaField P X Y = sInf {G | IsCompleteSDRSigmaField P X Y G} :=
  rfl

/-- Every $P$-complete SDR $\sigma$-field contains `centralSDRSigmaField P X Y`. -/
theorem centralSDRSigmaField_le {m₀ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → 𝒳} {Y : Ω → 𝒴}
    {G : MeasurableSpace Ω} (hG : IsCompleteSDRSigmaField P X Y G) :
    centralSDRSigmaField P X Y ≤ G :=
  sInf_le hG

/-- Uniqueness of a least $P$-complete SDR $\sigma$-field: any $P$-complete SDR $\sigma$-field
contained in every other $P$-complete SDR $\sigma$-field coincides with `centralSDRSigmaField`. -/
theorem eq_centralSDRSigmaField_of_isMinimum {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → 𝒳} {Y : Ω → 𝒴} {S : MeasurableSpace Ω} (hS : IsCompleteSDRSigmaField P X Y S)
    (hmin : ∀ {G : MeasurableSpace Ω}, IsCompleteSDRSigmaField P X Y G → S ≤ G) :
    S = centralSDRSigmaField P X Y :=
  le_antisymm (le_sInf fun _ hG ↦ hmin hG) (centralSDRSigmaField_le hS)

/-- **Conditional-probability sufficiency characterization**: for a sub-$\sigma$-algebra
$\mathcal{G} \subseteq \overline{\sigma(X)}$, one has $Y \perp\!\!\!\perp X \mid \mathcal{G}$ if
and only if $\mathbb{P}(Y \in C \mid X) = \mathbb{P}(Y \in C \mid \mathcal{G})$ $\mathbb{P}$-a.s.
for every measurable $C$. -/
theorem isSDRSigmaField_iff_forall_condExp_ae_eq {G m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒴} (hY : Measurable Y)
    (hG : G ≤ nullCompleteSubalgebra m₀ P (MeasurableSpace.comap X m𝒳)) :
    IsSDRSigmaField P X Y G ↔
      ∀ C, MeasurableSet C →
        P⟦Y ⁻¹' C | MeasurableSpace.comap X m𝒳⟧ =ᵐ[P] P⟦Y ⁻¹' C | G⟧ := by
  have hmX : MeasurableSpace.comap X m𝒳 ≤ m₀ := hX.comap_le
  have hmXBar : nullCompleteSubalgebra m₀ P (MeasurableSpace.comap X m𝒳) ≤ m₀ :=
    nullCompleteSubalgebra_le m₀ P _
  have hmXXBar :
      MeasurableSpace.comap X m𝒳 ≤ nullCompleteSubalgebra m₀ P (MeasurableSpace.comap X m𝒳) :=
    le_nullCompleteSubalgebra m₀ P hmX
  have hGm₀ : G ≤ m₀ := hG.trans hmXBar
  refine ⟨fun hSDR C hC ↦ ?_, fun hEq ↦ ⟨hG, fun C hC A hA ↦ ?_⟩⟩
  · let fY : Ω → ℝ := (Y ⁻¹' C).indicator (fun _ ↦ 1)
    have hfY_int : Integrable fY P :=
      Integrable.indicator (integrable_const 1) (hY hC)
    have hW_meas :
        AEStronglyMeasurable[MeasurableSpace.comap X m𝒳] (P⟦Y ⁻¹' C | G⟧) P :=
      aestronglyMeasurable_of_le_nullCompleteSubalgebra hG stronglyMeasurable_condExp
    refine (ae_eq_condExp_of_forall_setIntegral_eq hmX hfY_int
      (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_) hW_meas).symm
    rcases hs with ⟨A, hA, rfl⟩
    let fX : Ω → ℝ := (X ⁻¹' A).indicator (fun _ ↦ 1)
    have hfX_int : Integrable fX P :=
      Integrable.indicator (integrable_const 1) (hX hA)
    have hfYX_eq : (fun ω ↦ (P⟦Y ⁻¹' C | G⟧) ω * fX ω) =
        (X ⁻¹' A).indicator (P⟦Y ⁻¹' C | G⟧) := by
      ext ω
      by_cases hω : ω ∈ X ⁻¹' A <;> simp [fX, hω]
    have hprod_eq : (fun ω ↦ fY ω * fX ω) = (Y ⁻¹' C ∩ X ⁻¹' A).indicator (fun _ ↦ 1) := by
      ext ω
      by_cases hω₁ : ω ∈ Y ⁻¹' C <;> by_cases hω₂ : ω ∈ X ⁻¹' A <;> simp [fY, fX, hω₁, hω₂]
    have hW_mul_int : Integrable (fun ω ↦ (P⟦Y ⁻¹' C | G⟧) ω * fX ω) P := by
      rw [hfYX_eq]
      exact Integrable.indicator integrable_condExp (hX hA)
    have h1 : ∫ ω in X ⁻¹' A, (P⟦Y ⁻¹' C | G⟧) ω ∂P =
        ∫ ω, P[fun ω' ↦ (P⟦Y ⁻¹' C | G⟧) ω' * fX ω' | G] ω ∂P := by
      rw [← integral_indicator (hX hA), ← hfYX_eq, integral_condExp hGm₀]
    have h2 : P[fun ω ↦ (P⟦Y ⁻¹' C | G⟧) ω * fX ω | G] =ᵐ[P]
        P⟦Y ⁻¹' C | G⟧ * P⟦X ⁻¹' A | G⟧ :=
      condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hW_mul_int hfX_int
    have h3 : P[fun ω ↦ fY ω * fX ω | G] =ᵐ[P] P⟦Y ⁻¹' C | G⟧ * P⟦X ⁻¹' A | G⟧ := by
      rw [hprod_eq]
      exact hSDR.2 C hC A hA
    rw [h1, integral_congr_ae (h2.trans h3.symm), integral_condExp hGm₀]
    have h4 : (X ⁻¹' A).indicator fY = fun ω ↦ fY ω * fX ω := by
      ext ω
      by_cases hω₁ : ω ∈ Y ⁻¹' C <;> by_cases hω₂ : ω ∈ X ⁻¹' A <;> simp [fY, fX, hω₁, hω₂]
    rw [← integral_indicator (hX hA), h4]
  · let fY : Ω → ℝ := (Y ⁻¹' C).indicator (fun _ ↦ 1)
    let fX : Ω → ℝ := (X ⁻¹' A).indicator (fun _ ↦ 1)
    have hfY_int : Integrable fY P :=
      Integrable.indicator (integrable_const 1) (hY hC)
    have hfX_int : Integrable fX P :=
      Integrable.indicator (integrable_const 1) (hX hA)
    have hprod_eq : (Y ⁻¹' C ∩ X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) = fun ω ↦ fY ω * fX ω := by
      ext ω
      by_cases hω₁ : ω ∈ Y ⁻¹' C <;> by_cases hω₂ : ω ∈ X ⁻¹' A <;> simp [fY, fX, hω₁, hω₂]
    have hfYX_int : Integrable (fun ω ↦ fY ω * fX ω) P := by
      rw [← hprod_eq]
      exact Integrable.indicator (integrable_const 1) ((hY hC).inter (hX hA))
    have hfX_meas : MeasurableSet[MeasurableSpace.comap X m𝒳] (X ⁻¹' A) := ⟨A, hA, rfl⟩
    have hfX_sm :
        StronglyMeasurable[nullCompleteSubalgebra m₀ P (MeasurableSpace.comap X m𝒳)] fX :=
      (stronglyMeasurable_const.indicator hfX_meas).mono hmXXBar
    have h_tower : P[fun ω ↦ fY ω * fX ω | G] =ᵐ[P]
        P[P[fun ω ↦ fY ω * fX ω |
          nullCompleteSubalgebra m₀ P (MeasurableSpace.comap X m𝒳)] | G] :=
      (condExp_condExp_of_le hG hmXBar).symm
    have h_pull_bar :
        P[fun ω ↦ fY ω * fX ω |
          nullCompleteSubalgebra m₀ P (MeasurableSpace.comap X m𝒳)] =ᵐ[P]
        P[fY | nullCompleteSubalgebra m₀ P (MeasurableSpace.comap X m𝒳)] * fX :=
      condExp_mul_of_stronglyMeasurable_right hfX_sm hfYX_int hfY_int
    have h_null :
        P[fY | nullCompleteSubalgebra m₀ P (MeasurableSpace.comap X m𝒳)] =ᵐ[P]
          P[fY | MeasurableSpace.comap X m𝒳] :=
      condExp_nullCompleteSubalgebra_ae_eq hmX fY
    have h_eq : P[fY | MeasurableSpace.comap X m𝒳] =ᵐ[P] P[fY | G] := hEq C hC
    have h_mid :
        P[fun ω ↦ fY ω * fX ω |
          nullCompleteSubalgebra m₀ P (MeasurableSpace.comap X m𝒳)] =ᵐ[P]
        P[fY | G] * fX :=
      h_pull_bar.trans ((h_null.trans h_eq).mul EventuallyEq.rfl)
    have hWfX_eq : P[fY | G] * fX = (X ⁻¹' A).indicator (P[fY | G]) := by
      ext ω
      by_cases hω : ω ∈ X ⁻¹' A <;> simp [fX, hω]
    have hWfX_int : Integrable (P[fY | G] * fX) P := by
      rw [hWfX_eq]
      exact Integrable.indicator integrable_condExp (hX hA)
    have h_pull_G : P[P[fY | G] * fX | G] =ᵐ[P] P[fY | G] * P[fX | G] :=
      condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hWfX_int hfX_int
    rw [hprod_eq]
    exact h_tower.trans ((condExp_congr_ae h_mid).trans h_pull_G)

/-- A sub-$\sigma$-algebra $\mathcal{G} \subseteq \overline{\sigma(X)}$ is an SDR $\sigma$-field
if and only if its $P$-null completion $\mathcal{G} \vee \mathcal{N}$ is a $P$-complete SDR
$\sigma$-field. -/
theorem isSDRSigmaField_iff_isCompleteSDRSigmaField_nullCompleteSubalgebra
    {G m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒴} (hY : Measurable Y)
    (hG : G ≤ nullCompleteSubalgebra m₀ P (MeasurableSpace.comap X m𝒳)) :
    IsSDRSigmaField P X Y G ↔ IsCompleteSDRSigmaField P X Y (nullCompleteSubalgebra m₀ P G) := by
  have hmXBar : nullCompleteSubalgebra m₀ P G ≤
      nullCompleteSubalgebra m₀ P (MeasurableSpace.comap X m𝒳) := by
    calc
      nullCompleteSubalgebra m₀ P G
          ≤ nullCompleteSubalgebra m₀ P
              (nullCompleteSubalgebra m₀ P (MeasurableSpace.comap X m𝒳)) :=
        nullCompleteSubalgebra_mono m₀ P hG
      _ = nullCompleteSubalgebra m₀ P (MeasurableSpace.comap X m𝒳) :=
        nullCompleteSubalgebra_idem m₀ P _
  have hGm₀ : G ≤ m₀ := hG.trans (nullCompleteSubalgebra_le m₀ P _)
  rw [isSDRSigmaField_iff_forall_condExp_ae_eq hX hY hG,
    isCompleteSDRSigmaField_iff,
    isSDRSigmaField_iff_forall_condExp_ae_eq hX hY hmXBar]
  have hidem : nullCompleteSubalgebra m₀ P (nullCompleteSubalgebra m₀ P G) ≤
      nullCompleteSubalgebra m₀ P G :=
    (nullCompleteSubalgebra_idem m₀ P G).le
  simp only [hidem, true_and]
  refine forall₂_congr fun C _ ↦ ?_
  have hnull := condExp_nullCompleteSubalgebra_ae_eq (P := P) hGm₀
    ((Y ⁻¹' C).indicator (fun _ ↦ (1 : ℝ)))
  exact ⟨fun h ↦ h.trans hnull.symm, fun h ↦ h.trans hnull⟩

/-- For any measurable `X`, the $P$-null completion of $\sigma(X)$ is always a $P$-complete SDR
$\sigma$-field for `Y` given `X`. -/
theorem isCompleteSDRSigmaField_nullCompleteSubalgebra_comap {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → 𝒴} (hY : Measurable Y) :
    IsCompleteSDRSigmaField P X Y (nullCompleteSubalgebra m₀ P (MeasurableSpace.comap X m𝒳)) := by
  have hle := le_nullCompleteSubalgebra m₀ P hX.comap_le
  rw [← isSDRSigmaField_iff_isCompleteSDRSigmaField_nullCompleteSubalgebra hX hY hle,
    isSDRSigmaField_iff_forall_condExp_ae_eq hX hY hle]
  intro _ _
  rfl

/-- On a standard Borel space, `IsSDRSigmaField P X Y G` is equivalent to Mathlib's conditional
independence `CondIndep G (comap Y) (comap X)` together with
`G ≤ nullCompleteSubalgebra m₀ P (comap X)`. -/
theorem isSDRSigmaField_iff_condIndep [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → 𝒴} (hY : Measurable Y) {G : MeasurableSpace Ω}
    (hG : G ≤ nullCompleteSubalgebra m₀ P (MeasurableSpace.comap X m𝒳)) :
    IsSDRSigmaField P X Y G ↔
      CondIndep (mΩ := m₀) G (MeasurableSpace.comap Y m𝒴) (MeasurableSpace.comap X m𝒳)
        (hG.trans (nullCompleteSubalgebra_le m₀ P _)) P := by
  have hmG := hG.trans (nullCompleteSubalgebra_le m₀ P _)
  rw [condIndep_iff (mΩ := m₀) G (MeasurableSpace.comap Y m𝒴) (MeasurableSpace.comap X m𝒳)
    hmG hY.comap_le hX.comap_le P, isSDRSigmaField_iff]
  simp only [hG, true_and]
  constructor
  · rintro h t₁ t₂ ⟨C, hC, rfl⟩ ⟨A, hA, rfl⟩
    exact h C hC A hA
  · intro h C hC A hA
    exact h (Y ⁻¹' C) (X ⁻¹' A) ⟨C, hC, rfl⟩ ⟨A, hA, rfl⟩

end SDRSigmaField

/-! ### 3. Existence and uniqueness of the central SDR sigma-field -/

section CentralExistence

/-- Replacing a nonzero $\sigma$-finite measure `ν` by a mutually absolutely continuous
probability measure `ν₀`. -/
private lemma exists_isProbabilityMeasure_absolutelyContinuous {𝒴 : Type*} [MeasurableSpace 𝒴]
    (ν : Measure 𝒴) [SigmaFinite ν] (hν : ν ≠ 0) :
    ∃ ν₀ : Measure 𝒴, IsProbabilityMeasure ν₀ ∧ ν ≪ ν₀ ∧ ν₀ ≪ ν := by
  obtain ⟨ν₁, _, hνν₁, hν₁ν⟩ := exists_isFiniteMeasure_absolutelyContinuous ν
  have hν₁_ne : ν₁ ≠ 0 := by
    intro h
    apply hν
    ext s _
    exact hνν₁ (by simp [h])
  have huniv_ne : ν₁ univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp hν₁_ne
  have huniv_top : ν₁ univ ≠ ∞ := measure_ne_top ν₁ univ
  let ν₀ : Measure 𝒴 := (ν₁ univ)⁻¹ • ν₁
  have hprob : IsProbabilityMeasure ν₀ :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel huniv_ne huniv_top]⟩
  refine ⟨ν₀, hprob, Measure.AbsolutelyContinuous.mk fun s hs hs₀ ↦ ?_,
    Measure.AbsolutelyContinuous.mk fun s hs hsn ↦ ?_⟩
  · rw [smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.inv_eq_zero] at hs₀
    exact hνν₁ (hs₀.resolve_left huniv_top)
  · rw [smul_apply, smul_eq_mul, hν₁ν hsn, mul_zero]

/-- Evaluating a list of weighted rectangle indicators on a product space. -/
private def rectListEval {α β : Type*} (L : List (ℝ × Set α × Set β)) (z : α × β) : ℝ :=
  (L.map fun t ↦ t.1 * t.2.1.indicator (fun _ ↦ (1 : ℝ)) z.1 *
    t.2.2.indicator (fun _ ↦ (1 : ℝ)) z.2).sum

private lemma rectListEval_nil {α β : Type*} (z : α × β) :
    rectListEval ([] : List (ℝ × Set α × Set β)) z = 0 := by
  simp [rectListEval]

private lemma rectListEval_cons {α β : Type*} (t : ℝ × Set α × Set β)
    (L : List (ℝ × Set α × Set β)) (z : α × β) :
    rectListEval (t :: L) z =
      t.1 * t.2.1.indicator (fun _ ↦ (1 : ℝ)) z.1 * t.2.2.indicator (fun _ ↦ (1 : ℝ)) z.2 +
        rectListEval L z := by
  simp [rectListEval]

private lemma rectListEval_append {α β : Type*} (L₁ L₂ : List (ℝ × Set α × Set β)) (z : α × β) :
    rectListEval (L₁ ++ L₂) z = rectListEval L₁ z + rectListEval L₂ z := by
  simp [rectListEval, List.map_append, List.sum_append]

private lemma rectListEval_map_neg {α β : Type*} (L : List (ℝ × Set α × Set β)) :
    rectListEval (L.map fun t ↦ (-t.1, t.2)) = -rectListEval L := by
  ext z
  induction L with
  | nil => simp [rectListEval_nil]
  | cons u L' ihL =>
    simp only [List.map_cons, rectListEval_cons, ihL, Pi.neg_apply]
    ring

private lemma measurable_rectListEval {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (L : List (ℝ × Set α × Set β))
    (hL : ∀ t ∈ L, MeasurableSet t.2.1 ∧ MeasurableSet t.2.2) :
    Measurable (rectListEval L) := by
  induction L with
  | nil =>
    have hzero : rectListEval ([] : List (ℝ × Set α × Set β)) = fun _ ↦ 0 := by
      ext z
      exact rectListEval_nil z
    rw [hzero]
    exact measurable_const
  | cons t L ih =>
    have ht := hL t List.mem_cons_self
    have hL' := ih fun u hu ↦ hL u (List.mem_cons_of_mem t hu)
    have hhead : Measurable fun z : α × β ↦
        t.1 * t.2.1.indicator (fun _ ↦ (1 : ℝ)) z.1 * t.2.2.indicator (fun _ ↦ (1 : ℝ)) z.2 :=
      (measurable_const.mul ((measurable_const.indicator ht.1).comp measurable_fst)).mul
        ((measurable_const.indicator ht.2).comp measurable_snd)
    have heq : rectListEval (t :: L) = (fun z : α × β ↦
        t.1 * t.2.1.indicator (fun _ ↦ (1 : ℝ)) z.1 * t.2.2.indicator (fun _ ↦ (1 : ℝ)) z.2) +
        rectListEval L := by
      ext z
      exact rectListEval_cons t L z
    rw [heq]
    exact hhead.add hL'

/-- Approximation of measurable set indicators on a finite product space by finite linear
combinations of measurable rectangle indicators in $L^1(\mu \otimes \nu)$. -/
private lemma exists_rectList_indicator_eLpNorm_sub_le {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {s : Set (α × β)} (hs : MeasurableSet s) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ L : List (ℝ × Set α × Set β),
      (∀ t ∈ L, MeasurableSet t.2.1 ∧ MeasurableSet t.2.2) ∧
        eLpNorm (rectListEval L - s.indicator (fun _ ↦ (1 : ℝ))) 1 (μ.prod ν) ≤ η := by
  induction s, hs using MeasurableSpace.induction_on_inter
      generateFrom_prod.symm isPiSystem_prod generalizing η with
  | empty =>
    refine ⟨[], fun _ h ↦ absurd h (List.not_mem_nil), ?_⟩
    have hzero : (rectListEval ([] : List (ℝ × Set α × Set β)) -
        (∅ : Set (α × β)).indicator (fun _ ↦ (1 : ℝ))) = 0 := by
      ext z
      simp [rectListEval_nil]
    rw [hzero, eLpNorm_zero]
    exact bot_le
  | basic s hs =>
    rcases hs with ⟨A, hA, B, hB, rfl⟩
    refine ⟨[(1, A, B)], fun t ht ↦ ?_, ?_⟩
    · simp only [List.mem_singleton] at ht
      subst ht
      exact ⟨hA, hB⟩
    · have hzero : rectListEval [(1, A, B)] - (A ×ˢ B).indicator (fun _ ↦ (1 : ℝ)) = 0 := by
        ext z
        by_cases hz₁ : z.1 ∈ A <;> by_cases hz₂ : z.2 ∈ B <;>
          simp [rectListEval_cons, rectListEval_nil, hz₁, hz₂]
      rw [hzero, eLpNorm_zero]
      exact bot_le
  | compl s hs ih =>
    rcases ih hη with ⟨L, hLm, hLe⟩
    refine ⟨(1, univ, univ) :: L.map (fun t ↦ (-t.1, t.2)), fun t ht ↦ ?_, ?_⟩
    · simp only [List.mem_cons, List.mem_map] at ht
      rcases ht with rfl | ⟨u, hu, rfl⟩
      · exact ⟨MeasurableSet.univ, MeasurableSet.univ⟩
      · exact hLm u hu
    · have hsub : rectListEval ((1, univ, univ) :: L.map fun t ↦ (-t.1, t.2)) -
          sᶜ.indicator (fun _ ↦ (1 : ℝ)) =
          -(rectListEval L - s.indicator (fun _ ↦ (1 : ℝ))) := by
        ext z
        have h1 : rectListEval ((1, univ, univ) :: L.map fun t ↦ (-t.1, t.2)) z =
            1 - rectListEval L z := by
          rw [rectListEval_cons, rectListEval_map_neg]
          simp [sub_eq_add_neg]
        by_cases hz : z ∈ s <;> simp [h1, hz]
      rw [hsub, eLpNorm_neg]
      exact hLe
  | iUnion f hfd hfm ih =>
    let η₁ : ℝ≥0∞ := η / 2
    have hη₁ : η₁ ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hη, ENNReal.ofNat_ne_top⟩
    have hη_add : η₁ + η₁ = η := ENNReal.add_halves η
    have hsum_lt : (∑' n, (μ.prod ν) (f n)) < ∞ := by
      rw [← measure_iUnion hfd hfm]
      exact measure_lt_top (μ.prod ν) _
    have htend : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (μ.prod ν) (f n)) atTop
        (𝓝 (∑' n, (μ.prod ν) (f n))) :=
      ENNReal.tendsto_nat_tsum _
    have htail_lt : ∃ N : ℕ,
        (∑' n, (μ.prod ν) (f n)) - (∑ n ∈ Finset.range N, (μ.prod ν) (f n)) ≤ η₁ := by
      by_cases hS0 : (∑' n, (μ.prod ν) (f n)) = 0
      · exact ⟨0, by simp [hS0]⟩
      · let S := ∑' n, (μ.prod ν) (f n)
        let ε := min S η₁
        have hε_pos : 0 < ε := lt_min (pos_iff_ne_zero.mpr hS0) (pos_iff_ne_zero.mpr hη₁)
        have hlt : S - ε < S := ENNReal.sub_lt_self hsum_lt.ne hS0 hε_pos.ne'
        obtain ⟨N, hN⟩ := ((tendsto_order.1 htend).1 (S - ε) hlt).exists
        refine ⟨N, ?_⟩
        calc
          S - ∑ n ∈ Finset.range N, (μ.prod ν) (f n) ≤ S - (S - ε) :=
            tsub_le_tsub_left hN.le S
          _ = ε := ENNReal.sub_sub_cancel hsum_lt.ne (min_le_left S η₁)
          _ ≤ η₁ := min_le_right S η₁
    rcases htail_lt with ⟨N, hN⟩
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · refine ⟨[], fun _ h ↦ absurd h (List.not_mem_nil), ?_⟩
      have hmeas_union : MeasurableSet (⋃ n, f n) := MeasurableSet.iUnion hfm
      have hdiff : (rectListEval ([] : List (ℝ × Set α × Set β)) -
          (⋃ n, f n).indicator (fun _ ↦ (1 : ℝ))) =
          -(⋃ n, f n).indicator (fun _ ↦ (1 : ℝ)) := by
        ext z
        simp [rectListEval_nil]
      rw [hdiff, eLpNorm_neg,
        eLpNorm_indicator_const hmeas_union.nullMeasurableSet one_ne_zero ENNReal.coe_ne_top]
      simp only [eNorm_one, one_mul, ENNReal.toReal_one, div_one, ENNReal.rpow_one,
        measure_iUnion hfd hfm]
      simp only [Finset.range_zero, Finset.sum_empty, tsub_zero] at hN
      exact hN.trans (le_add_of_nonneg_left bot_le |>.trans_eq hη_add)
    · let δ : ℝ≥0∞ := η₁ / (N : ℝ≥0∞)
      have hδ : δ ≠ 0 :=
        ENNReal.div_ne_zero.mpr ⟨hη₁, ENNReal.natCast_ne_top N⟩
      choose L_fun hL_meas hL_norm using fun n ↦ ih n hδ
      let L : List (ℝ × Set α × Set β) := (List.range N).flatMap L_fun
      refine ⟨L, fun t ht ↦ ?_, ?_⟩
      · rw [List.mem_flatMap] at ht
        rcases ht with ⟨n, _, htn⟩
        exact hL_meas n t htn
      · have hL_eval : ∀ k : ℕ, rectListEval ((List.range k).flatMap L_fun) =
            ∑ n ∈ Finset.range k, rectListEval (L_fun n) := by
          intro k
          induction k with
          | zero =>
            ext z
            simp [rectListEval_nil]
          | succ k ihk =>
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
              Finset.sum_range_succ]
            ext z
            rw [rectListEval_append, Pi.add_apply, ihk]
        have hdisj_lt : ∀ z, (⋃ n, f n).indicator (fun _ ↦ (1 : ℝ)) z =
            (∑ n ∈ Finset.range N, (f n).indicator (fun _ ↦ (1 : ℝ)) z) +
              (⋃ n, f (N + n)).indicator (fun _ ↦ (1 : ℝ)) z := by
          intro z
          by_cases hz : z ∈ ⋃ n, f n
          · rw [Set.indicator_of_mem hz]
            rcases Set.mem_iUnion.mp hz with ⟨m, hm⟩
            by_cases hmN : m < N
            · have hsum_m :
                  (∑ n ∈ Finset.range N, (f n).indicator (fun _ ↦ (1 : ℝ)) z) = 1 := by
                rw [Finset.sum_eq_single m]
                · exact Set.indicator_of_mem hm _
                · intro n _ hnm
                  have hzn : z ∉ f n := fun hn ↦
                    absurd (hfd hnm) (Set.not_disjoint_iff.mpr ⟨z, hn, hm⟩)
                  exact Set.indicator_of_notMem hzn _
                · intro hm_mem
                  exact absurd (Finset.mem_range.mpr hmN) hm_mem
              have hz_tail : z ∉ ⋃ n, f (N + n) := by
                intro hz'
                rcases Set.mem_iUnion.mp hz' with ⟨k, hk⟩
                have hmk : m = N + k := by
                  by_contra hne
                  exact absurd (hfd hne) (Set.not_disjoint_iff.mpr ⟨z, hm, hk⟩)
                omega
              rw [hsum_m, Set.indicator_of_notMem hz_tail, add_zero]
            · have hsum_m :
                  (∑ n ∈ Finset.range N, (f n).indicator (fun _ ↦ (1 : ℝ)) z) = 0 := by
                refine Finset.sum_eq_zero fun n hn ↦ ?_
                have hnm : n ≠ m := by
                  rw [Finset.mem_range] at hn
                  omega
                have hzn : z ∉ f n := fun hzn' ↦
                  absurd (hfd hnm) (Set.not_disjoint_iff.mpr ⟨z, hzn', hm⟩)
                exact Set.indicator_of_notMem hzn _
              obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (not_lt.mp hmN)
              have hmk : z ∈ f (N + k) := hk ▸ hm
              have hz_tail : z ∈ ⋃ n, f (N + n) := Set.mem_iUnion.mpr ⟨k, hmk⟩
              rw [hsum_m, Set.indicator_of_mem hz_tail, zero_add]
          · have hz_n : ∀ n, z ∉ f n := fun n hn ↦ hz (Set.mem_iUnion.mpr ⟨n, hn⟩)
            have hz_tail : z ∉ ⋃ n, f (N + n) := fun hz' ↦
              let ⟨k, hk⟩ := Set.mem_iUnion.mp hz'
              hz_n (N + k) hk
            simp [hz, hz_n, hz_tail]
        have hsplit : rectListEval L - (⋃ n, f n).indicator (fun _ ↦ (1 : ℝ)) =
            (∑ n ∈ Finset.range N, (rectListEval (L_fun n) -
              (f n).indicator (fun _ ↦ (1 : ℝ)))) -
              (⋃ n, f (N + n)).indicator (fun _ ↦ (1 : ℝ)) := by
          ext z
          simp only [L, hL_eval N, Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib,
            hdisj_lt z]
          ring
        have htri : eLpNorm (rectListEval L - (⋃ n, f n).indicator (fun _ ↦ (1 : ℝ))) 1
            (μ.prod ν) ≤
            (∑ n ∈ Finset.range N,
              eLpNorm (rectListEval (L_fun n) - (f n).indicator (fun _ ↦ (1 : ℝ))) 1 (μ.prod ν)) +
              eLpNorm ((⋃ n, f (N + n)).indicator (fun _ ↦ (1 : ℝ))) 1 (μ.prod ν) := by
          rw [hsplit]
          exact (eLpNorm_sub_le le_rfl).trans (add_le_add (eLpNorm_sum_le le_rfl) le_rfl)
        have hsum_bound : (∑ n ∈ Finset.range N,
            eLpNorm (rectListEval (L_fun n) - (f n).indicator (fun _ ↦ (1 : ℝ))) 1 (μ.prod ν)) ≤
            η₁ := by
          calc
            (∑ n ∈ Finset.range N,
                eLpNorm (rectListEval (L_fun n) - (f n).indicator (fun _ ↦ (1 : ℝ))) 1 (μ.prod ν))
                ≤ ∑ _n ∈ Finset.range N, δ := Finset.sum_le_sum fun n _ ↦ hL_norm n
            _ = (N : ℝ≥0∞) * (η₁ / (N : ℝ≥0∞)) := by simp [δ]
            _ ≤ η₁ := ENNReal.mul_div_le
        have htail_bound :
            eLpNorm ((⋃ n, f (N + n)).indicator (fun _ ↦ (1 : ℝ))) 1 (μ.prod ν) ≤ η₁ := by
          have hmeas_tail : MeasurableSet (⋃ n, f (N + n)) :=
            MeasurableSet.iUnion fun n ↦ hfm (N + n)
          rw [eLpNorm_indicator_const hmeas_tail.nullMeasurableSet one_ne_zero ENNReal.coe_ne_top]
          simp only [eNorm_one, one_mul, ENNReal.toReal_one, div_one, ENNReal.rpow_one]
          have hdisj_shift : Pairwise fun i j ↦ Disjoint (f (N + i)) (f (N + j)) :=
            fun i j hij ↦ hfd (by omega)
          rw [measure_iUnion hdisj_shift fun n ↦ hfm (N + n)]
          have htsum_eq : (∑' n, (μ.prod ν) (f (N + n))) =
              (∑' n, (μ.prod ν) (f n)) - ∑ n ∈ Finset.range N, (μ.prod ν) (f n) := by
            have hadd_gen : ∀ k : ℕ, (∑ n ∈ Finset.range k, (μ.prod ν) (f n)) +
                (∑' n, (μ.prod ν) (f (k + n))) = ∑' n, (μ.prod ν) (f n) := by
              intro k
              induction k with
              | zero => simp
              | succ k ihk =>
                rw [Finset.sum_range_succ, add_assoc, ← ihk]
                congr 1
                rw [tsum_eq_zero_add' (f := fun n ↦ (μ.prod ν) (f (k + n)))
                  CompleteLattice.summable]
                simp only [Nat.add_zero]
                congr 1
                exact tsum_congr fun n ↦ by congr 2; omega
            have hadd := hadd_gen N
            have hfin : (∑ n ∈ Finset.range N, (μ.prod ν) (f n)) ≠ ∞ :=
              ((le_self_add.trans_eq hadd).trans_lt hsum_lt).ne
            rw [add_comm] at hadd
            exact ENNReal.eq_sub_of_add_eq hfin hadd
          rw [htsum_eq]
          exact hN
        exact htri.trans ((add_le_add hsum_bound htail_bound).trans_eq hη_add)

/-- Approximation of any $L^1(\mu \otimes \nu)$ function by a finite linear combination of
measurable rectangle indicators. -/
private lemma exists_rectList_eLpNorm_sub_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : α × β → ℝ} (hf : Integrable f (μ.prod ν)) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ L : List (ℝ × Set α × Set β),
      (∀ t ∈ L, MeasurableSet t.2.1 ∧ MeasurableSet t.2.2) ∧
        eLpNorm (f - rectListEval L) 1 (μ.prod ν) ≤ ε := by
  let P_rect : (α × β → ℝ) → Prop := fun g ↦
    ∃ L : List (ℝ × Set α × Set β),
      (∀ t ∈ L, MeasurableSet t.2.1 ∧ MeasurableSet t.2.2) ∧ g = rectListEval L
  have h_ind : ∀ (c : ℝ) ⦃s : Set (α × β)⦄, MeasurableSet s → (μ.prod ν) s < ∞ →
      ∀ {δ : ℝ≥0∞}, δ ≠ 0 →
        ∃ g, eLpNorm (g - s.indicator fun _ ↦ c) 1 (μ.prod ν) ≤ δ ∧ P_rect g := by
    intro c s hs _ δ hδ
    by_cases hc : c = 0
    · refine ⟨rectListEval [], ?_, ?_⟩
      · have hzero : (rectListEval ([] : List (ℝ × Set α × Set β)) -
            s.indicator (fun _ ↦ c)) = 0 := by
          ext z
          simp [rectListEval_nil, hc]
        rw [hzero, eLpNorm_zero]
        exact bot_le
      · exact ⟨[], fun _ h ↦ absurd h (List.not_mem_nil), rfl⟩
    · let δ' : ℝ≥0∞ := δ / ‖c‖ₑ
      have hδ' : δ' ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hδ, eNorm_ne_top⟩
      obtain ⟨L, hLm, hLe⟩ := exists_rectList_indicator_eLpNorm_sub_le μ ν hs hδ'
      refine ⟨rectListEval (L.map fun t ↦ (c * t.1, t.2)), ?_, ⟨L.map fun t ↦ (c * t.1, t.2),
        fun t ht ↦ ?_, rfl⟩⟩
      · have hscale : rectListEval (L.map fun t ↦ (c * t.1, t.2)) - s.indicator (fun _ ↦ c) =
            c • (rectListEval L - s.indicator (fun _ ↦ (1 : ℝ))) := by
          ext z
          have hLmap : ∀ M : List (ℝ × Set α × Set β),
              rectListEval (M.map fun t ↦ (c * t.1, t.2)) z = c * rectListEval M z := by
            intro M
            induction M with
            | nil => simp [rectListEval_nil]
            | cons u L' ihL =>
              rw [List.map_cons, rectListEval_cons, ihL, rectListEval_cons]
              ring
          by_cases hz : z ∈ s <;> simp [hLmap L, hz, mul_sub]
        rw [hscale, eLpNorm_const_smul]
        calc
          ‖c‖ₑ * eLpNorm (rectListEval L - s.indicator (fun _ ↦ (1 : ℝ))) 1 (μ.prod ν)
              ≤ ‖c‖ₑ * (δ / ‖c‖ₑ) := mul_le_mul_of_nonneg_left hLe bot_le
          _ ≤ δ := ENNReal.mul_div_le
      · rw [List.mem_map] at ht
        rcases ht with ⟨u, hu, rfl⟩
        exact hLm u hu
  have h_add : ∀ g₁ g₂, P_rect g₁ → P_rect g₂ → P_rect (g₁ + g₂) := by
    rintro g₁ g₂ ⟨L₁, hL₁, hg₁⟩ ⟨L₂, hL₂, hg₂⟩
    refine ⟨L₁ ++ L₂, fun t ht ↦ ?_, ?_⟩
    · rcases List.mem_append.mp ht with h | h
      · exact hL₁ t h
      · exact hL₂ t h
    · ext z
      rw [Pi.add_apply, hg₁, hg₂, rectListEval_append]
  obtain ⟨g, hg_norm, L, hLm, rfl⟩ := MemLp.induction_dense ENNReal.one_ne_top P_rect
    h_ind h_add ((memLp_one_iff_integrable).mpr hf) hε
  exact ⟨L, hLm, hg_norm⟩

/-- Uniqueness on product spaces from rectangle integrals: if `f, g : Ω × 𝒴 → ℝ` are
`(m₁.prod m₂)`-strongly measurable and `(P.prod ν₀)`-integrable, and agree in integral over all
rectangles `A ×ˢ B` with `A` `m₁`-measurable and `B ∈ 𝒫₂` for a $\pi$-system `𝒫₂` containing
`univ` and generating `m₂`, then `f =ᵐ[P.prod ν₀] g`. -/
private lemma ae_eq_of_forall_setIntegral_prod_eq {Ω 𝒴 : Type*}
    {m₁ m₀ : MeasurableSpace Ω} {m₂ m𝒴 : MeasurableSpace 𝒴}
    (hm₁ : m₁ ≤ m₀) (hm₂ : m₂ ≤ m𝒴) {P : @Measure Ω m₀} {ν₀ : @Measure 𝒴 m𝒴}
    [IsFiniteMeasure P] [IsFiniteMeasure ν₀]
    {𝒫₂ : Set (Set 𝒴)} (hpi₂ : IsPiSystem 𝒫₂) (huniv₂ : univ ∈ 𝒫₂)
    (hgen₂ : m₂ = MeasurableSpace.generateFrom 𝒫₂)
    {f g : Ω × 𝒴 → ℝ} (hf_sm : StronglyMeasurable[m₁.prod m₂] f)
    (hg_sm : StronglyMeasurable[m₁.prod m₂] g)
    (hf_int : Integrable f (P.prod ν₀)) (hg_int : Integrable g (P.prod ν₀))
    (hrect : ∀ A, MeasurableSet[m₁] A → ∀ B ∈ 𝒫₂,
      ∫ z in A ×ˢ B, f z ∂(P.prod ν₀) = ∫ z in A ×ˢ B, g z ∂(P.prod ν₀)) :
    f =ᵐ[P.prod ν₀] g := by
  have hm12 : m₁.prod m₂ ≤ m₀.prod m𝒴 := MeasurableSpace.prod_mono hm₁ hm₂
  have hrect_all : ∀ A, MeasurableSet[m₁] A → ∀ B, MeasurableSet[m₂] B →
      ∫ z in A ×ˢ B, f z ∂(P.prod ν₀) = ∫ z in A ×ˢ B, g z ∂(P.prod ν₀) := by
    intro A hA B hB
    induction B, hB using MeasurableSpace.induction_on_inter hgen₂ hpi₂ with
    | empty => simp
    | basic B hB => exact hrect A hA B hB
    | compl B hB ihB =>
      have hind : (A ×ˢ Bᶜ).indicator f = (A ×ˢ univ).indicator f - (A ×ˢ B).indicator f := by
        ext ⟨ω, y⟩
        by_cases hω : ω ∈ A <;> by_cases hy : y ∈ B <;> simp [hω, hy]
      have hsub : (A ×ˢ Bᶜ).indicator g = (A ×ˢ univ).indicator g - (A ×ˢ B).indicator g := by
        ext ⟨ω, y⟩
        by_cases hω : ω ∈ A <;> by_cases hy : y ∈ B <;> simp [hω, hy]
      have huniv_eq := hrect A hA univ huniv₂
      simp_rw [← integral_indicator ((hm₁ _ hA).prod (hm₂ _ hB.compl)), hind, hsub, Pi.sub_apply]
      rw [integral_sub (hf_int.indicator ((hm₁ _ hA).prod MeasurableSet.univ))
          (hf_int.indicator ((hm₁ _ hA).prod (hm₂ _ hB))),
        integral_sub (hg_int.indicator ((hm₁ _ hA).prod MeasurableSet.univ))
          (hg_int.indicator ((hm₁ _ hA).prod (hm₂ _ hB))),
        integral_indicator ((hm₁ _ hA).prod MeasurableSet.univ),
        integral_indicator ((hm₁ _ hA).prod (hm₂ _ hB)),
        integral_indicator ((hm₁ _ hA).prod MeasurableSet.univ),
        integral_indicator ((hm₁ _ hA).prod (hm₂ _ hB)),
        huniv_eq, ihB]
    | iUnion B hBd hBm ihB =>
      have hprod_eq : A ×ˢ ⋃ n, B n = ⋃ n, A ×ˢ B n := prod_iUnion
      have hdisj : Pairwise fun i j ↦ Disjoint (A ×ˢ B i) (A ×ˢ B j) :=
        fun i j hij ↦ Set.disjoint_prod.mpr (Or.inr (hBd hij))
      have hmeas : ∀ n, MeasurableSet (A ×ˢ B n) :=
        fun n ↦ (hm₁ _ hA).prod (hm₂ _ (hBm n))
      rw [hprod_eq, integral_iUnion hmeas hdisj hf_int.integrableOn,
        integral_iUnion hmeas hdisj hg_int.integrableOn]
      exact tsum_congr ihB
  have hprod_all : ∀ S, MeasurableSet[m₁.prod m₂] S →
      ∫ z in S, f z ∂(P.prod ν₀) = ∫ z in S, g z ∂(P.prod ν₀) := by
    intro S hS
    induction S, hS using MeasurableSpace.induction_on_inter
        generateFrom_prod.symm isPiSystem_prod with
    | empty => simp
    | basic S hS =>
      rcases hS with ⟨A, hA, B, hB, rfl⟩
      exact hrect_all A hA B hB
    | compl S hS ihS =>
      have huniv : ∫ z, f z ∂(P.prod ν₀) = ∫ z, g z ∂(P.prod ν₀) := by
        simpa only [univ_prod_univ, setIntegral_univ] using
          hrect_all univ (@MeasurableSet.univ Ω m₁) univ (@MeasurableSet.univ 𝒴 m₂)
      rw [setIntegral_compl (hm12 _ hS) hf_int, setIntegral_compl (hm12 _ hS) hg_int,
        huniv, ihS]
    | iUnion S hSd hSm ihS =>
      have hmeas : ∀ n, MeasurableSet (S n) := fun n ↦ hm12 _ (hSm n)
      rw [integral_iUnion hmeas hSd hf_int.integrableOn,
        integral_iUnion hmeas hSd hg_int.integrableOn]
      exact tsum_congr ihS
  exact ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hm12
    (fun S _ _ ↦ hf_int.integrableOn) (fun S _ _ ↦ hg_int.integrableOn)
    (fun S hS _ ↦ hprod_all S hS) hf_sm.aestronglyMeasurable hg_sm.aestronglyMeasurable

/-- Fubini evaluation of a rectangle set integral against the inner slice integral. -/
private lemma setIntegral_prod_rect_eq {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    {P : Measure Ω} {ν₀ : Measure 𝒴} [IsFiniteMeasure P] [IsFiniteMeasure ν₀]
    {f : Ω × 𝒴 → ℝ} (hf : Integrable f (P.prod ν₀)) {A : Set Ω} (hA : MeasurableSet A)
    {B : Set 𝒴} (hB : MeasurableSet B) :
    ∫ q in A ×ˢ B, f q ∂(P.prod ν₀) =
      ∫ ω in A, (∫ y, (univ ×ˢ B).indicator f (ω, y) ∂ν₀) ∂P := by
  have h1 : Integrable ((A ×ˢ B).indicator f) (P.prod ν₀) :=
    hf.indicator (hA.prod hB)
  have h2 : (fun ω ↦ ∫ y, (A ×ˢ B).indicator f (ω, y) ∂ν₀) =
      A.indicator (fun ω ↦ ∫ y, (univ ×ˢ B).indicator f (ω, y) ∂ν₀) := by
    ext ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      by_cases hy : y ∈ B <;> simp [hω, hy]
    · rw [Set.indicator_of_notMem hω]
      have hzero : ∀ y, (A ×ˢ B).indicator f (ω, y) = 0 := fun y ↦ by simp [hω]
      simp_rw [hzero, integral_zero]
  rw [← integral_indicator (hA.prod hB), integral_prod _ h1, h2, integral_indicator hA]

/-- **Existence of the central dimension-reduction $\sigma$-field**: if `P.map (X, Y)` is
dominated by `(P.map X).prod ν` for a $\sigma$-finite measure `ν`, then
`centralSDRSigmaField P X Y` is a $P$-complete SDR $\sigma$-field (and hence the unique minimum
$P$-complete SDR $\sigma$-field). -/
theorem isCompleteSDRSigmaField_centralSDRSigmaField {Ω 𝒳 𝒴 : Type*}
    [m𝒳 : MeasurableSpace 𝒳] [m𝒴 : MeasurableSpace 𝒴] [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒴} (hY : Measurable Y)
    {ν : Measure 𝒴} [SigmaFinite ν]
    (hdom : P.map (fun ω ↦ (X ω, Y ω)) ≪ (P.map X).prod ν) :
    IsCompleteSDRSigmaField P X Y (centralSDRSigmaField P X Y) := by
  have hν_ne : ν ≠ 0 := by
    intro hν0
    have hmap0 : P.map (fun ω ↦ (X ω, Y ω)) univ = 0 :=
      hdom (by simp [hν0])
    rw [Measure.map_apply (hX.prodMk hY) MeasurableSet.univ, preimage_univ, measure_univ] at hmap0
    exact one_ne_zero hmap0
  obtain ⟨ν₀, hν₀_prob, hνν₀, _⟩ := exists_isProbabilityMeasure_absolutelyContinuous ν hν_ne
  have hdom₀ : P.map (fun ω ↦ (X ω, Y ω)) ≪ (P.map X).prod ν₀ :=
    hdom.trans (Measure.AbsolutelyContinuous.rfl.prod hνν₀)
  let μXY := P.map (fun ω ↦ (X ω, Y ω))
  let μX := P.map X
  let p : 𝒳 × 𝒴 → ℝ := fun z ↦ (μXY.rnDeriv (μX.prod ν₀) z).toReal
  have hp_meas : Measurable p := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hp_nonneg : ∀ z, 0 ≤ p z := fun _ ↦ ENNReal.toReal_nonneg
  have hp_int : Integrable p (μX.prod ν₀) := Measure.integrable_toReal_rnDeriv
  have hmX : MeasurableSpace.comap X m𝒳 ≤ m₀ := hX.comap_le
  have hmXBar : nullCompleteSubalgebra m₀ P (MeasurableSpace.comap X m𝒳) ≤ m₀ :=
    nullCompleteSubalgebra_le m₀ P _
  have hmXXBar :
      MeasurableSpace.comap X m𝒳 ≤ nullCompleteSubalgebra m₀ P (MeasurableSpace.comap X m𝒳) :=
    le_nullCompleteSubalgebra m₀ P hmX
  let F : Ω × 𝒴 → ℝ := fun q ↦ p (X q.1, q.2)
  have hX_mX : Measurable[MeasurableSpace.comap X m𝒳] X := Measurable.of_comap_le le_rfl
  have hF_meas_mX : Measurable[(MeasurableSpace.comap X m𝒳).prod m𝒴] F :=
    hp_meas.comp (hX_mX.prodMap measurable_id)
  have hF_sm_mX : StronglyMeasurable[(MeasurableSpace.comap X m𝒳).prod m𝒴] F :=
    hF_meas_mX.stronglyMeasurable
  have hmp : MeasurePreserving (Prod.map X id) (P.prod ν₀) (μX.prod ν₀) :=
    ⟨hX.prodMap measurable_id, by
      rw [← Measure.map_prod_map P ν₀ hX measurable_id, Measure.map_id]⟩
  have hF_int : Integrable F (P.prod ν₀) := hmp.integrable_comp_of_integrable hp_int
  have hF_condExp : ∀ C, MeasurableSet C →
      (fun ω ↦ ∫ y, (univ ×ˢ C).indicator F (ω, y) ∂ν₀) =ᵐ[P]
        P⟦Y ⁻¹' C | MeasurableSpace.comap X m𝒳⟧ := by
    intro C hC
    let gC : Ω → ℝ := fun ω ↦ ∫ y, (univ ×ˢ C).indicator F (ω, y) ∂ν₀
    have hgC_sm : StronglyMeasurable[MeasurableSpace.comap X m𝒳] gC :=
      @StronglyMeasurable.integral_prod_right' Ω 𝒴 ℝ (MeasurableSpace.comap X m𝒳) m𝒴 ν₀
        _ _ _ _
        (hF_sm_mX.indicator (@MeasurableSet.univ Ω (MeasurableSpace.comap X m𝒳) |>.prod hC))
    have hgC_int : Integrable gC P :=
      (hF_int.indicator ((hmX _ MeasurableSet.univ).prod hC)).integral_prod_left
    have hfY_int : Integrable ((Y ⁻¹' C).indicator (fun _ ↦ (1 : ℝ))) P :=
      Integrable.indicator (integrable_const 1) (hY hC)
    refine ae_eq_condExp_of_forall_setIntegral_eq hmX hfY_int
      (fun _ _ _ ↦ hgC_int.integrableOn) (fun s hs _ ↦ ?_) hgC_sm.aestronglyMeasurable
    rcases hs with ⟨A, hA, rfl⟩
    rw [← setIntegral_prod_rect_eq hF_int (hX hA) hC]
    have hpre : (Prod.map X id) ⁻¹' (A ×ˢ C) = (X ⁻¹' A) ×ˢ C := by
      ext ⟨ω, y⟩
      simp
    have hmp_int : ∫ q in (X ⁻¹' A) ×ˢ C, F q ∂(P.prod ν₀) =
        ∫ z in A ×ˢ C, p z ∂(μX.prod ν₀) := by
      have hind_eq : ((Prod.map X id) ⁻¹' (A ×ˢ C)).indicator F =
          ((A ×ˢ C).indicator p) ∘ Prod.map X id := by
        ext ⟨ω, y⟩
        by_cases hq : (X ω, y) ∈ A ×ˢ C <;> simp [F, hq]
      rw [← integral_indicator ((hX hA).prod hC), ← hpre, hind_eq,
        ← integral_indicator (hA.prod hC), ← hmp.map_eq,
        integral_map hmp.measurable.aemeasurable
          ((hp_meas.indicator (hA.prod hC)).aestronglyMeasurable)]
      rfl
    have hrn : ∫ z in A ×ˢ C, p z ∂(μX.prod ν₀) = μXY.real (A ×ˢ C) := by
      have h := setIntegral_toReal_rnDeriv_mul (f := fun _ ↦ (1 : ℝ)) hdom₀ (hA.prod hC)
      simpa only [p, mul_one, setIntegral_const, smul_eq_mul] using h
    have hprob_eq : μXY.real (A ×ˢ C) =
        ∫ ω in X ⁻¹' A, (Y ⁻¹' C).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
      have hpre' : (fun ω ↦ (X ω, Y ω)) ⁻¹' (A ×ˢ C) = X ⁻¹' A ∩ Y ⁻¹' C := by
        ext ω
        simp
      have hind : (X ⁻¹' A).indicator ((Y ⁻¹' C).indicator (fun _ ↦ (1 : ℝ))) =
          (X ⁻¹' A ∩ Y ⁻¹' C).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω
        by_cases h₁ : ω ∈ X ⁻¹' A <;> by_cases h₂ : ω ∈ Y ⁻¹' C <;> simp [h₁, h₂]
      rw [measureReal_def, Measure.map_apply (hX.prodMk hY) (hA.prod hC), hpre',
        ← measureReal_def, ← integral_indicator (hX hA), hind,
        integral_indicator ((hX hA).inter (hY hC)), setIntegral_const, smul_eq_mul, mul_one]
    rw [hmp_int, hrn, hprob_eq]
  -- Trim `P.prod ν₀` to `(comap X).prod m𝒴` and approximate `F` in `L¹` by rectangle sums.
  have hmProd : (MeasurableSpace.comap X m𝒳).prod m𝒴 ≤ m₀.prod m𝒴 :=
    MeasurableSpace.prod_mono hmX le_rfl
  let μ_prod_trim : @Measure (Ω × 𝒴) ((MeasurableSpace.comap X m𝒳).prod m𝒴) :=
    @Measure.prod Ω 𝒴 (MeasurableSpace.comap X m𝒳) m𝒴 (P.trim hmX) ν₀
  have hμ_fin : @IsFiniteMeasure (Ω × 𝒴) ((MeasurableSpace.comap X m𝒳).prod m𝒴) μ_prod_trim :=
    @Measure.prod.instIsFiniteMeasure Ω 𝒴 (MeasurableSpace.comap X m𝒳) m𝒴 (P.trim hmX) ν₀
      inferInstance inferInstance
  have hP_mX_eq : μ_prod_trim = (P.prod ν₀).trim hmProd := by
    refine @Measure.ext_prod Ω 𝒴 (MeasurableSpace.comap X m𝒳) m𝒴
      μ_prod_trim ((P.prod ν₀).trim hmProd) hμ_fin fun {s t} hs ht ↦ ?_
    have hst : MeasurableSet[(MeasurableSpace.comap X m𝒳).prod m𝒴] (s ×ˢ t) :=
      @MeasurableSet.prod Ω 𝒴 (MeasurableSpace.comap X m𝒳) m𝒴 s t hs ht
    rw [@Measure.prod_prod Ω 𝒴 (MeasurableSpace.comap X m𝒳) m𝒴 (P.trim hmX) ν₀ _ s t,
      trim_measurableSet_eq hmProd hst, Measure.prod_prod, trim_measurableSet_eq hmX hs]
  have hF_int_mX : Integrable F μ_prod_trim := by
    rw [hP_mX_eq]
    exact hF_int.trim hmProd hF_sm_mX
  have hex_seq : ∀ n : ℕ, ∃ L : List (ℝ × Set Ω × Set 𝒴),
      (∀ t ∈ L, MeasurableSet[MeasurableSpace.comap X m𝒳] t.2.1 ∧ MeasurableSet t.2.2) ∧
        eLpNorm (F - rectListEval L) 1 μ_prod_trim ≤ (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
    intro n
    have hε : (1 / 2 : ℝ≥0∞) ^ (n + 1) ≠ 0 :=
      pow_ne_zero _ (ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.ofNat_ne_top⟩)
    exact @exists_rectList_eLpNorm_sub_le Ω 𝒴 (MeasurableSpace.comap X m𝒳) m𝒴
      (P.trim hmX) ν₀ _ _ F hF_int_mX _ hε
  choose L_seq hL_meas hL_norm using hex_seq
  have htend_L1 : Tendsto (fun n ↦ eLpNorm (rectListEval (L_seq n) - F) 1
      μ_prod_trim) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1)) atTop (𝓝 0) := by
      have hlt : (1 / 2 : ℝ≥0∞) < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
      exact (ENNReal.tendsto_pow_atTop_nhds_zero_iff.mpr hlt).comp (tendsto_add_atTop_nat 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun _ ↦ bot_le) (fun n ↦ ?_)
    rw [← eLpNorm_neg, neg_sub]
    exact hL_norm n
  obtain ⟨ns, _, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero htend_L1).exists_seq_tendsto_ae'
  have hns_ae_prod : ∀ᵐ q ∂(P.prod ν₀),
      Tendsto (fun k ↦ rectListEval (L_seq (ns k)) q) atTop (𝓝 (F q)) := by
    rw [hP_mX_eq] at hns_ae
    exact ae_of_ae_trim hmProd hns_ae
  -- Countable generator family `𝒢₀`, π-system `𝒫₀`, and sub-σ-algebra `𝒞₀ ≤ m𝒴`.
  let 𝒢₀ : Set (Set 𝒴) := { C | ∃ k : ℕ, ∃ t ∈ L_seq (ns k), C = t.2.2 }
  have h𝒢₀_count : 𝒢₀.Countable := by
    have hEq : 𝒢₀ =
        ⋃ k : ℕ, (fun t : ℝ × Set Ω × Set 𝒴 ↦ t.2.2) '' {t | t ∈ L_seq (ns k)} := by
      ext C
      simp [𝒢₀]
    rw [hEq]
    exact Set.countable_iUnion fun k ↦ (L_seq (ns k)).finite_toSet.countable.image _
  let 𝒫₀ : Set (Set 𝒴) :=
    { E | ∃ K : Finset (Set 𝒴), (∀ C ∈ K, C ∈ 𝒢₀) ∧ E = ⋂ C ∈ K, C }
  have hpi₀ : IsPiSystem 𝒫₀ := by
    rintro E₁ ⟨K₁, hK₁, rfl⟩ E₂ ⟨K₂, hK₂, rfl⟩ _
    classical
    refine ⟨K₁ ∪ K₂, fun C hC ↦ ?_, ?_⟩
    · rcases Finset.mem_union.mp hC with h | h
      · exact hK₁ C h
      · exact hK₂ C h
    · ext y
      simp only [mem_inter_iff, mem_iInter, Finset.mem_union]
      exact ⟨fun ⟨h1, h2⟩ i hi ↦ hi.elim (h1 i) (h2 i),
        fun h ↦ ⟨fun i hi ↦ h i (Or.inl hi), fun i hi ↦ h i (Or.inr hi)⟩⟩
  have huniv₀ : univ ∈ 𝒫₀ := ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩
  have h𝒫₀_sub : ∀ E ∈ 𝒫₀, MeasurableSet E := by
    rintro E ⟨K, hK, rfl⟩
    refine Finset.measurableSet_biInter K fun C hC ↦ ?_
    rcases hK C hC with ⟨k, t, ht, rfl⟩
    exact (hL_meas (ns k) t ht).2
  have h𝒫₀_count : 𝒫₀.Countable := by
    have : Countable 𝒢₀ := h𝒢₀_count.to_subtype
    let φ : Finset 𝒢₀ → Set 𝒴 := fun K ↦ ⋂ C ∈ K, (C : Set 𝒴)
    have hsub : 𝒫₀ ⊆ range φ := by
      rintro E ⟨K, hK, rfl⟩
      classical
      let K' : Finset 𝒢₀ := K.attach.map ⟨fun C ↦ ⟨C.1, hK C.1 C.2⟩,
        fun a b h ↦ Subtype.ext (Subtype.mk.inj h)⟩
      refine ⟨K', ?_⟩
      ext y
      simp only [φ, K', mem_iInter, Finset.mem_map, Finset.mem_attach, true_and]
      exact ⟨fun h C hC ↦ h ⟨C, hK C hC⟩ ⟨⟨C, hC⟩, rfl⟩,
        fun h ⟨C, _⟩ ⟨⟨C', hC'⟩, hEq⟩ ↦ Subtype.mk.inj hEq ▸ h C' hC'⟩
    exact (Set.countable_range φ).mono hsub
  let Pν₀ : Measure (Ω × 𝒴) := P.prod ν₀
  let 𝒞₀ : MeasurableSpace 𝒴 := MeasurableSpace.generateFrom 𝒫₀
  let _ : MeasurableSpace 𝒴 := m𝒴
  have h𝒞₀_le : 𝒞₀ ≤ m𝒴 := MeasurableSpace.generateFrom_le h𝒫₀_sub
  -- `(comap X) ⊗ 𝒞₀`-measurable version `F_tilde` of `F` and slice integrals `ζ E`.
  let F_tilde : Ω × 𝒴 → ℝ :=
    fun q ↦ (limsup (fun k ↦ ENNReal.ofReal (rectListEval (L_seq (ns k)) q)) atTop).toReal
  have hF_tilde_meas : Measurable[(MeasurableSpace.comap X m𝒳).prod 𝒞₀] F_tilde := by
    have hterm : ∀ k : ℕ, Measurable[(MeasurableSpace.comap X m𝒳).prod 𝒞₀]
        (fun q ↦ ENNReal.ofReal (rectListEval (L_seq (ns k)) q)) := by
      intro k
      refine Measurable.ennreal_ofReal
        (@measurable_rectListEval Ω 𝒴 (MeasurableSpace.comap X m𝒳) 𝒞₀ (L_seq (ns k))
          fun t ht ↦ ⟨(hL_meas (ns k) t ht).1, MeasurableSpace.measurableSet_generateFrom
            ⟨{t.2.2}, fun C hC ↦ ?_, by simp⟩⟩)
      rw [Finset.mem_singleton] at hC
      exact hC ▸ ⟨k, t, ht, rfl⟩
    exact (Measurable.limsup hterm).ennreal_toReal
  have hF_tilde_sm : StronglyMeasurable[(MeasurableSpace.comap X m𝒳).prod 𝒞₀] F_tilde :=
    hF_tilde_meas.stronglyMeasurable
  have hF_tilde_ae : F_tilde =ᵐ[Pν₀] F := by
    filter_upwards [hns_ae_prod] with q hq
    have hcont : Tendsto (fun k ↦ ENNReal.ofReal (rectListEval (L_seq (ns k)) q))
        atTop (𝓝 (ENNReal.ofReal (F q))) :=
      (ENNReal.continuous_ofReal.tendsto (F q)).comp hq
    simp only [F_tilde, hcont.limsup_eq]
    exact ENNReal.toReal_ofReal (hp_nonneg _)
  have hF_tilde_int : Integrable F_tilde Pν₀ := hF_int.congr hF_tilde_ae.symm
  let ζ : Set 𝒴 → Ω → ℝ := fun E ω ↦ ∫ y, (univ ×ˢ E).indicator F_tilde (ω, y) ∂ν₀
  have hζ_sm_mX : ∀ E, MeasurableSet[𝒞₀] E →
      StronglyMeasurable[MeasurableSpace.comap X m𝒳] (ζ E) := by
    intro E hE
    have hunivE : MeasurableSet[(MeasurableSpace.comap X m𝒳).prod 𝒞₀] (univ ×ˢ E) :=
      @MeasurableSet.prod Ω 𝒴 (MeasurableSpace.comap X m𝒳) 𝒞₀ univ E
        (@MeasurableSet.univ Ω (MeasurableSpace.comap X m𝒳)) hE
    exact @StronglyMeasurable.integral_prod_right' Ω 𝒴 ℝ (MeasurableSpace.comap X m𝒳) m𝒴 ν₀
      _ _ _ _ ((hF_tilde_sm.indicator hunivE).mono (MeasurableSpace.prod_mono le_rfl h𝒞₀_le))
  have hζ_int : ∀ E, MeasurableSet E → Integrable (ζ E) P := fun E hE ↦
    (hF_tilde_int.indicator
      (@MeasurableSet.prod Ω 𝒴 m₀ m𝒴 univ E MeasurableSet.univ hE)).integral_prod_left
  have hζ_ae_condExp : ∀ E, MeasurableSet E →
      ζ E =ᵐ[P] P⟦Y ⁻¹' E | MeasurableSpace.comap X m𝒳⟧ := by
    intro E hE
    have hae_slice : ∀ᵐ ω ∂P,
        (fun y ↦ (univ ×ˢ E).indicator F_tilde (ω, y)) =ᵐ[ν₀]
          (fun y ↦ (univ ×ˢ E).indicator F (ω, y)) := by
      filter_upwards [Measure.ae_ae_of_ae_prod hF_tilde_ae] with ω hω
      filter_upwards [hω] with y hy
      by_cases hyE : y ∈ E <;> simp [hyE, hy]
    have h1 : ζ E =ᵐ[P] fun ω ↦ ∫ y, (univ ×ˢ E).indicator F (ω, y) ∂ν₀ := by
      filter_upwards [hae_slice] with ω hω
      exact integral_congr_ae hω
    exact h1.trans (hF_condExp E hE)
  -- Define `S₀ = ⨆ E ∈ 𝒫₀, σ(ζ E)` and `S_star = nullCompleteSubalgebra m₀ P S₀`.
  let S₀ : MeasurableSpace Ω := ⨆ E : 𝒫₀, MeasurableSpace.comap (ζ E.1) inferInstance
  let S_star : MeasurableSpace Ω := nullCompleteSubalgebra m₀ P S₀
  let _ : MeasurableSpace Ω := m₀
  have hS₀_mX : S₀ ≤ MeasurableSpace.comap X m𝒳 := by
    refine iSup_le fun E ↦ ?_
    exact (hζ_sm_mX E.1 (MeasurableSpace.measurableSet_generateFrom E.2)).measurable.comap_le
  have hS_star_mXBar :
      S_star ≤ nullCompleteSubalgebra m₀ P (MeasurableSpace.comap X m𝒳) :=
    nullCompleteSubalgebra_mono m₀ P hS₀_mX
  have hS_star_m₀ : S_star ≤ m₀ := nullCompleteSubalgebra_le m₀ P S₀
  have hS_star_comp : nullCompleteSubalgebra m₀ P S_star ≤ S_star :=
    (nullCompleteSubalgebra_idem m₀ P S₀).le
  -- Minimality: every complete SDR σ-field `G` contains `S_star`.
  have hmin : ∀ G : MeasurableSpace Ω, IsCompleteSDRSigmaField P X Y G → S_star ≤ G := by
    intro G hG
    let _ : MeasurableSpace Ω := m₀
    have hGc : nullCompleteSubalgebra m₀ P G ≤ G := hG.1
    have hGmX : G ≤ nullCompleteSubalgebra m₀ P (MeasurableSpace.comap X m𝒳) := hG.2.1
    have hGm₀ : G ≤ m₀ := hG.2.le_m₀
    have hG𝒞₀_le : G.prod 𝒞₀ ≤ m₀.prod m𝒴 := MeasurableSpace.prod_mono hGm₀ h𝒞₀_le
    let F_G : Ω × 𝒴 → ℝ := Pν₀[F_tilde | G.prod 𝒞₀]
    have hFG_sm : StronglyMeasurable[G.prod 𝒞₀] F_G := stronglyMeasurable_condExp
    have hFG_int : Integrable F_G Pν₀ := integrable_condExp
    have hFG_rect : ∀ B,
        MeasurableSet[nullCompleteSubalgebra m₀ P (MeasurableSpace.comap X m𝒳)] B →
        ∀ C, MeasurableSet[𝒞₀] C →
        ∫ q in B ×ˢ C, F_G q ∂Pν₀ = ∫ q in B ×ˢ C, F_tilde q ∂Pν₀ := by
      intro B hB C hC
      have hCmY : MeasurableSet C := h𝒞₀_le _ hC
      let gGC : Ω → ℝ := fun ω ↦ ∫ y, (univ ×ˢ C).indicator F_G (ω, y) ∂ν₀
      have hgGC_sm : StronglyMeasurable[G] gGC :=
        @StronglyMeasurable.integral_prod_right' Ω 𝒴 ℝ G m𝒴 ν₀ _ _ _ _
          ((hFG_sm.indicator
            (@MeasurableSet.prod Ω 𝒴 G 𝒞₀ univ C (@MeasurableSet.univ Ω G) hC)).mono
            (MeasurableSpace.prod_mono le_rfl h𝒞₀_le))
      have hgGC_int : Integrable gGC P :=
        (hFG_int.indicator (MeasurableSet.univ.prod hCmY)).integral_prod_left
      have hgGC_ae : gGC =ᵐ[P] P⟦Y ⁻¹' C | G⟧ := by
        have hfY_int : Integrable ((Y ⁻¹' C).indicator (fun _ ↦ (1 : ℝ))) P :=
          Integrable.indicator (integrable_const 1) (hY hCmY)
        refine ae_eq_condExp_of_forall_setIntegral_eq hGm₀ hfY_int
          (fun _ _ _ ↦ hgGC_int.integrableOn) (fun H hH _ ↦ ?_) hgGC_sm.aestronglyMeasurable
        rw [← setIntegral_prod_rect_eq hFG_int (hGm₀ _ hH) hCmY,
          setIntegral_condExp hG𝒞₀_le hF_tilde_int (@MeasurableSet.prod Ω 𝒴 G 𝒞₀ H C hH hC),
          setIntegral_prod_rect_eq hF_tilde_int (hGm₀ _ hH) hCmY,
          setIntegral_congr_ae (hGm₀ _ hH) ((hζ_ae_condExp C hCmY).mono fun ω hω _ ↦ hω),
          setIntegral_congr_ae (hGm₀ _ hH)
            (((isSDRSigmaField_iff_forall_condExp_ae_eq hX hY hGmX).mp hG.2 C hCmY).mono
              fun ω hω _ ↦ hω),
          setIntegral_condExp hGm₀ hfY_int hH]
      have hgGC_mX : gGC =ᵐ[P] P⟦Y ⁻¹' C | MeasurableSpace.comap X m𝒳⟧ :=
        hgGC_ae.trans ((isSDRSigmaField_iff_forall_condExp_ae_eq hX hY hGmX).mp hG.2 C hCmY).symm
      rcases hB with ⟨hBm₀, B', hB', hBB'⟩
      rw [setIntegral_prod_rect_eq hFG_int hBm₀ hCmY,
        setIntegral_congr_set hBB',
        setIntegral_congr_ae (hmX _ hB') (hgGC_mX.mono fun ω hω _ ↦ hω),
        ← setIntegral_congr_ae (hmX _ hB') ((hζ_ae_condExp C hCmY).mono fun ω hω _ ↦ hω),
        ← setIntegral_prod_rect_eq hF_tilde_int (hmX _ hB') hCmY]
      have hprod_ae : (B ×ˢ C : Set (Ω × 𝒴)) =ᵐ[Pν₀] B' ×ˢ C := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hBB'] with q hq
        exact and_congr_left' hq
      exact setIntegral_congr_set hprod_ae.symm
    have hFG_ae : F_G =ᵐ[Pν₀] F_tilde := by
      refine ae_eq_of_forall_setIntegral_prod_eq hmXBar h𝒞₀_le
        (@MeasurableSpace.isPiSystem_measurableSet 𝒴 𝒞₀) (@MeasurableSet.univ 𝒴 𝒞₀)
        (@MeasurableSpace.generateFrom_measurableSet 𝒴 𝒞₀).symm
        (hFG_sm.mono (MeasurableSpace.prod_mono hGmX le_rfl))
        (hF_tilde_sm.mono (MeasurableSpace.prod_mono hmXXBar le_rfl))
        hFG_int hF_tilde_int (fun B hB C hC ↦ hFG_rect B hB C hC)
    have hS₀_G : S₀ ≤ G := by
      refine iSup_le fun E ↦ ?_
      have hEC₀ : MeasurableSet[𝒞₀] E.1 := MeasurableSpace.measurableSet_generateFrom E.2
      let gGE : Ω → ℝ := fun ω ↦ ∫ y, (univ ×ˢ E.1).indicator F_G (ω, y) ∂ν₀
      have hgGE_meas : Measurable[G] gGE :=
        (@StronglyMeasurable.integral_prod_right' Ω 𝒴 ℝ G m𝒴 ν₀ _ _ _ _
          ((hFG_sm.indicator
            (@MeasurableSet.prod Ω 𝒴 G 𝒞₀ univ E.1 (@MeasurableSet.univ Ω G) hEC₀)).mono
            (MeasurableSpace.prod_mono le_rfl h𝒞₀_le))).measurable
      have hζ_meas_m₀ : Measurable[m₀] (ζ E.1) :=
        (hζ_sm_mX E.1 hEC₀).measurable.mono hmX le_rfl
      have hζ_ae_gGE : ζ E.1 =ᵐ[P] gGE := by
        filter_upwards [Measure.ae_ae_of_ae_prod hFG_ae] with ω hω
        refine integral_congr_ae ?_
        filter_upwards [hω] with y hy
        by_cases hyE : y ∈ E.1 <;> simp [hyE, hy]
      exact (measurable_of_ae_eq_of_nullCompleteSubalgebra hGc
        hζ_meas_m₀ hgGE_meas hζ_ae_gGE).comap_le
    calc
      S_star = nullCompleteSubalgebra m₀ P S₀ := rfl
      _ ≤ nullCompleteSubalgebra m₀ P G := nullCompleteSubalgebra_mono m₀ P hS₀_G
      _ ≤ G := hGc
  -- Verify `IsSDRSigmaField P X Y S_star`.
  have hS_star_SDR : IsSDRSigmaField P X Y S_star := by
    rw [isSDRSigmaField_iff_forall_condExp_ae_eq hX hY hS_star_mXBar]
    have hS𝒞₀_le : S_star.prod 𝒞₀ ≤ m₀.prod m𝒴 := MeasurableSpace.prod_mono hS_star_m₀ h𝒞₀_le
    let F_star : Ω × 𝒴 → ℝ := Pν₀[F_tilde | S_star.prod 𝒞₀]
    have hFstar_sm : StronglyMeasurable[S_star.prod 𝒞₀] F_star := stronglyMeasurable_condExp
    have hFstar_int : Integrable F_star Pν₀ := integrable_condExp
    have hFstar_rect : ∀ B,
        MeasurableSet[nullCompleteSubalgebra m₀ P (MeasurableSpace.comap X m𝒳)] B →
        ∀ E ∈ 𝒫₀,
        ∫ q in B ×ˢ E, F_star q ∂Pν₀ = ∫ q in B ×ˢ E, F_tilde q ∂Pν₀ := by
      intro B hB E hE
      have hEmY : MeasurableSet E := h𝒫₀_sub E hE
      have hEC₀ : MeasurableSet[𝒞₀] E := MeasurableSpace.measurableSet_generateFrom hE
      let gSE : Ω → ℝ := fun ω ↦ ∫ y, (univ ×ˢ E).indicator F_star (ω, y) ∂ν₀
      have hgSE_sm : StronglyMeasurable[S_star] gSE :=
        @StronglyMeasurable.integral_prod_right' Ω 𝒴 ℝ S_star m𝒴 ν₀ _ _ _ _
          ((hFstar_sm.indicator
            (@MeasurableSet.prod Ω 𝒴 S_star 𝒞₀ univ E (@MeasurableSet.univ Ω S_star) hEC₀)).mono
            (MeasurableSpace.prod_mono le_rfl h𝒞₀_le))
      have hgSE_int : Integrable gSE P :=
        (hFstar_int.indicator (MeasurableSet.univ.prod hEmY)).integral_prod_left
      have hζE_sm : StronglyMeasurable[S_star] (ζ E) := by
        have h1 : Measurable[S₀] (ζ E) :=
          (Measurable.of_comap_le le_rfl).mono (le_iSup
            (fun E' : 𝒫₀ ↦ MeasurableSpace.comap (ζ E'.1) inferInstance) ⟨E, hE⟩) le_rfl
        exact (h1.mono (le_nullCompleteSubalgebra m₀ P (hS₀_mX.trans hmX))
          le_rfl).stronglyMeasurable
      have hgSE_ae : gSE =ᵐ[P] ζ E := by
        refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hS_star_m₀
          (fun _ _ _ ↦ hgSE_int.integrableOn) (fun _ _ _ ↦ (hζ_int E hEmY).integrableOn)
          (fun G hG _ ↦ ?_) hgSE_sm.aestronglyMeasurable hζE_sm.aestronglyMeasurable
        rw [← setIntegral_prod_rect_eq hFstar_int (hS_star_m₀ _ hG) hEmY,
          setIntegral_condExp hS𝒞₀_le hF_tilde_int
            (@MeasurableSet.prod Ω 𝒴 S_star 𝒞₀ G E hG hEC₀),
          setIntegral_prod_rect_eq hF_tilde_int (hS_star_m₀ _ hG) hEmY]
      rcases hB with ⟨hBm₀, B', hB', hBB'⟩
      rw [setIntegral_prod_rect_eq hFstar_int hBm₀ hEmY,
        setIntegral_congr_set hBB',
        setIntegral_congr_ae (hmX _ hB') (hgSE_ae.mono fun ω hω _ ↦ hω),
        ← setIntegral_prod_rect_eq hF_tilde_int (hmX _ hB') hEmY]
      have hprod_ae : (B ×ˢ E : Set (Ω × 𝒴)) =ᵐ[Pν₀] B' ×ˢ E := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hBB'] with q hq
        exact and_congr_left' hq
      exact setIntegral_congr_set hprod_ae.symm
    have hFstar_ae : F_star =ᵐ[Pν₀] F_tilde :=
      ae_eq_of_forall_setIntegral_prod_eq hmXBar h𝒞₀_le hpi₀ huniv₀ rfl
        (hFstar_sm.mono (MeasurableSpace.prod_mono hS_star_mXBar le_rfl))
        (hF_tilde_sm.mono (MeasurableSpace.prod_mono hmXXBar le_rfl))
        hFstar_int hF_tilde_int hFstar_rect
    intro C hC
    let hC_star : Ω → ℝ := fun ω ↦ ∫ y, (univ ×ˢ C).indicator F_star (ω, y) ∂ν₀
    have hhC_sm : StronglyMeasurable[S_star] hC_star :=
      @StronglyMeasurable.integral_prod_right' Ω 𝒴 ℝ S_star m𝒴 ν₀ _ _ _ _
        ((hFstar_sm.mono (MeasurableSpace.prod_mono le_rfl h𝒞₀_le)).indicator
          (@MeasurableSet.prod Ω 𝒴 S_star m𝒴 univ C (@MeasurableSet.univ Ω S_star) hC))
    have hhC_int : Integrable hC_star P :=
      (hFstar_int.indicator (MeasurableSet.univ.prod hC)).integral_prod_left
    have hhC_ae_ζ : hC_star =ᵐ[P] ζ C := by
      filter_upwards [Measure.ae_ae_of_ae_prod hFstar_ae] with ω hω
      refine integral_congr_ae ?_
      filter_upwards [hω] with y hy
      by_cases hyC : y ∈ C <;> simp [hyC, hy]
    have hhC_ae_mX : hC_star =ᵐ[P] P⟦Y ⁻¹' C | MeasurableSpace.comap X m𝒳⟧ :=
      hhC_ae_ζ.trans (hζ_ae_condExp C hC)
    have hfY_int : Integrable ((Y ⁻¹' C).indicator (fun _ ↦ (1 : ℝ))) P :=
      Integrable.indicator (integrable_const 1) (hY hC)
    have hhC_ae_Sstar : hC_star =ᵐ[P] P⟦Y ⁻¹' C | S_star⟧ := by
      refine ae_eq_condExp_of_forall_setIntegral_eq hS_star_m₀ hfY_int
        (fun _ _ _ ↦ hhC_int.integrableOn) (fun G hG _ ↦ ?_) hhC_sm.aestronglyMeasurable
      rcases hS_star_mXBar _ hG with ⟨_, G', hG', hGG'⟩
      rw [setIntegral_congr_ae (hS_star_m₀ _ hG) (hhC_ae_mX.mono fun ω hω _ ↦ hω),
        setIntegral_congr_set hGG',
        setIntegral_condExp hmX hfY_int hG',
        setIntegral_congr_set hGG'.symm]
    exact hhC_ae_mX.symm.trans hhC_ae_Sstar
  have hS_star_comp_SDR : IsCompleteSDRSigmaField P X Y S_star := ⟨hS_star_comp, hS_star_SDR⟩
  have hcentral_eq : centralSDRSigmaField P X Y = S_star :=
    (eq_centralSDRSigmaField_of_isMinimum hS_star_comp_SDR fun hG ↦ hmin _ hG).symm
  rwa [hcentral_eq]

end CentralExistence

end ProbabilityTheory
