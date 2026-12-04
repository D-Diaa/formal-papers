module

public import PaperLib.Statistics.InferentialModel.Basic
public import Mathlib.Probability.Kernel.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Measure.Real

/-!
# Non-Invertible Functional Models and Dempster–Shafer Belief Functions

This module develops the Dempster–Shafer random-set formulation of non-invertible functional models
(following Dempster 2008 and Dawid 2020) on top of
`PaperLib.Statistics.InferentialModel.Basic`:

1. **Dempster–Shafer random-set belief and plausibility**:
   `PaperLib.ProbabilityTheory.singletonPRS`,
   `PaperLib.ProbabilityTheory.dsBelief`, `PaperLib.ProbabilityTheory.dsPlausibility`, bridges to
   `ProbabilityTheory.belief` and `ProbabilityTheory.plausibility`, Choquet capacity laws, and
   collapse to additive pushforward probability under almost-sure invertibility.
2. **Comparison with Inferential Models and random-selection generalizations**: Martin–Liu
   upper-bound dominance (`PaperLib.ProbabilityTheory.belief_le_dsBelief_of_ae_mem`,
   `PaperLib.ProbabilityTheory.dsPlausibility_le_plausibility_of_ae_mem`) specialized to
   `ProbabilityTheory.sublevelPRS`, Hannig's deterministic pushforward and Markov-kernel selection
   sandwiches (`PaperLib.ProbabilityTheory.dsBelief_le_map_selection`,
   `PaperLib.ProbabilityTheory.map_selection_le_dsPlausibility`,
   `PaperLib.ProbabilityTheory.dsBelief_le_bind_kernel`,
   `PaperLib.ProbabilityTheory.bind_kernel_le_dsPlausibility`), and endpoint-attaining selections
   (`PaperLib.ProbabilityTheory.exists_selection_attaining_endpoints`).
3. **Concrete non-degenerate witness**: the Bernoulli threshold model
   `PaperLib.ProbabilityTheory.bernoulliThresholdFun` on `[0, 1]` under
   `TauCeti.Probability.uniformMeasure 0 1`, showing a strict belief–plausibility gap `1 / 2 < 1`,
   strict dominance by a symmetric `sublevelPRS`, and distinct selection probabilities `1 / 2 < 1`.

## Main declarations

- `PaperLib.ProbabilityTheory.singletonPRS`, `PaperLib.ProbabilityTheory.dsBelief`,
  `PaperLib.ProbabilityTheory.dsPlausibility`: singleton PRS and Dempster–Shafer
  belief/plausibility.
- `PaperLib.ProbabilityTheory.dsBelief_eq_belief_singletonPRS`,
  `PaperLib.ProbabilityTheory.dsPlausibility_eq_one_sub_dsBelief_compl`,
  `PaperLib.ProbabilityTheory.dsPlausibility_eq_plausibility_singletonPRS`: IM bridges and duality.
- `PaperLib.ProbabilityTheory.dsBelief_superadditive_disjoint`,
  `PaperLib.ProbabilityTheory.dsPlausibility_subadditive_union`,
  `PaperLib.ProbabilityTheory.dsBelief_eq_dsPlausibility_of_ae_unique`,
  `PaperLib.ProbabilityTheory.dsBelief_eq_map_real_of_ae_inv`: capacity axioms and invertible
  collapse.
- `PaperLib.ProbabilityTheory.belief_le_dsBelief_of_ae_mem`,
  `PaperLib.ProbabilityTheory.dsPlausibility_le_plausibility_of_ae_mem`,
  `PaperLib.ProbabilityTheory.belief_sublevelPRS_le_dsBelief`,
  `PaperLib.ProbabilityTheory.dsPlausibility_le_plausibility_sublevelPRS`: IM comparison envelopes.
- `PaperLib.ProbabilityTheory.dsBelief_le_map_selection`,
  `PaperLib.ProbabilityTheory.map_selection_le_dsPlausibility`,
  `PaperLib.ProbabilityTheory.dsBelief_le_bind_kernel`,
  `PaperLib.ProbabilityTheory.bind_kernel_le_dsPlausibility`,
  `PaperLib.ProbabilityTheory.exists_selection_attaining_endpoints`: selection sandwiches and
  sensitivity.
- `PaperLib.ProbabilityTheory.bernoulliThresholdFun`,
  `PaperLib.ProbabilityTheory.bernoulliUpperHalf`,
  `PaperLib.ProbabilityTheory.dsBelief_bernoulliThresholdFun`,
  `PaperLib.ProbabilityTheory.dsPlausibility_bernoulliThresholdFun`,
  `PaperLib.ProbabilityTheory.belief_sublevelPRS_bernoulliThresholdFun_lt_dsBelief`,
  `PaperLib.ProbabilityTheory.exists_measurable_selections_bernoulliThresholdFun`: Bernoulli
  witness.

## References

- A. P. Dempster, *Upper and Lower Probabilities Induced by a Multivalued Mapping* (1967),
  The Annals of Mathematical Statistics 38 (2), 325–339, `doi:10.1214/aoms/1177698950`.
- G. Shafer, *A Mathematical Theory of Evidence* (1976), Princeton University Press,
  `doi:10.2307/j.ctv10vm1qb`.
- A. P. Dawid and M. Stone, *The Functional-Model Basis of Fiducial Inference* (1982),
  The Annals of Statistics 10 (4), 1054–1067, `doi:10.1214/aos/1176345970`.
- J. Hannig, *On Generalized Fiducial Inference* (2009), Statistica Sinica 19 (2), 491–544.
- R. Martin and C. Liu, *Inferential Models: Reasoning with Uncertainty* (2016),
  Chapman & Hall/CRC, Boca Raton, FL.
- A. P. Dawid, *Fiducial Inference and Functional Models* (2020), Phil. Trans. R. Soc. A.
-/

public section

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

open Filter MeasureTheory Set
open scoped ENNReal

section DempsterShaferBelief

/-- The singleton predictive random set $\mathcal{S}_{\mathrm{sing}}(u) = \{u\}$ on `Aux`. -/
@[expose] def singletonPRS (Aux : Type*) : PredictiveRandomSet Aux Aux :=
  ⟨fun u ↦ {u}, range singleton⟩

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.singletonPRS`. -/
lemma singletonPRS_def (Aux : Type*) : singletonPRS Aux = ⟨fun u ↦ {u}, range singleton⟩ := rfl

/-- Carrier evaluation of `PaperLib.ProbabilityTheory.singletonPRS`. -/
@[simp, grind =] lemma singletonPRS_carrier (Aux : Type*) (u : Aux) :
    (singletonPRS Aux).carrier u = {u} := rfl

/-- Support family of `PaperLib.ProbabilityTheory.singletonPRS`. -/
@[simp, grind =] lemma singletonPRS_support (Aux : Type*) :
    (singletonPRS Aux).support = range singleton := rfl

/-- Dempster–Shafer random-set belief
$\mathrm{Bel}_x(A) = P_0^{\mathrm{r}}(\{e \mid \Theta_x(e) \subseteq A\})$. -/
@[expose] noncomputable def dsBelief {Param Error Sample : Type*} [MeasurableSpace Error]
    (P₀ : Measure Error) (f : Param → Error → Sample) (x : Sample) (A : Set Param) : ℝ :=
  P₀.real {e : Error | assocFocalSet f x e ⊆ A}

/-- Functional definitional unfolding of `PaperLib.ProbabilityTheory.dsBelief`. -/
lemma dsBelief_def {Param Error Sample : Type*} [MeasurableSpace Error] (P₀ : Measure Error)
    (f : Param → Error → Sample) (x : Sample) :
    dsBelief P₀ f x = fun A ↦ P₀.real {e : Error | assocFocalSet f x e ⊆ A} := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.dsBelief`. -/
@[simp, grind =] lemma dsBelief_apply {Param Error Sample : Type*} [MeasurableSpace Error]
    (P₀ : Measure Error) (f : Param → Error → Sample) (x : Sample) (A : Set Param) :
    dsBelief P₀ f x A = P₀.real {e : Error | assocFocalSet f x e ⊆ A} := rfl

/-- Characterization of `PaperLib.ProbabilityTheory.dsBelief` as
`P₀.real (aEvent (assocFocalSet f) A x)`. -/
lemma dsBelief_eq_measureReal_aEvent {Param Error Sample : Type*} [MeasurableSpace Error]
    (P₀ : Measure Error) (f : Param → Error → Sample) (x : Sample) (A : Set Param) :
    dsBelief P₀ f x A = P₀.real (aEvent (assocFocalSet f) A x) := rfl

/-- Dempster–Shafer random-set plausibility
$\mathrm{Pl}_x(A) = P_0^{\mathrm{r}}(\{e \mid (\Theta_x(e) \cap A).\mathrm{Nonempty}\})$. -/
@[expose] noncomputable def dsPlausibility {Param Error Sample : Type*} [MeasurableSpace Error]
    (P₀ : Measure Error) (f : Param → Error → Sample) (x : Sample) (A : Set Param) : ℝ :=
  P₀.real {e : Error | (assocFocalSet f x e ∩ A).Nonempty}

/-- Functional definitional unfolding of `PaperLib.ProbabilityTheory.dsPlausibility`. -/
lemma dsPlausibility_def {Param Error Sample : Type*} [MeasurableSpace Error] (P₀ : Measure Error)
    (f : Param → Error → Sample) (x : Sample) :
    dsPlausibility P₀ f x = fun A ↦ P₀.real {e : Error | (assocFocalSet f x e ∩ A).Nonempty} := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.dsPlausibility`. -/
@[simp, grind =] lemma dsPlausibility_apply {Param Error Sample : Type*} [MeasurableSpace Error]
    (P₀ : Measure Error) (f : Param → Error → Sample) (x : Sample) (A : Set Param) :
    dsPlausibility P₀ f x A = P₀.real {e : Error | (assocFocalSet f x e ∩ A).Nonempty} := rfl

/-- Dempster–Shafer belief coincides with `belief` evaluated on `singletonPRS Error`. -/
theorem dsBelief_eq_belief_singletonPRS {Param Error Sample : Type*} [MeasurableSpace Error]
    (P₀ : Measure Error) (f : Param → Error → Sample) (x : Sample) (A : Set Param) :
    dsBelief P₀ f x A = belief P₀ (assocFocalSet f) (singletonPRS Error) A x := by
  rw [dsBelief_apply, belief_apply]; congr 1; ext e
  simp only [mem_ofPred_eq, singletonPRS_carrier, singleton_subset_iff, mem_aEvent_iff]

/-- Under a probability measure $P_0$ and measurability of $\{e \mid \Theta_x(e) \subseteq A^c\}$,
Dempster–Shafer plausibility satisfies $\mathrm{Pl}_x(A) = 1 - \mathrm{Bel}_x(A^c)$. -/
theorem dsPlausibility_eq_one_sub_dsBelief_compl {Param Error Sample : Type*}
    [MeasurableSpace Error] (P₀ : Measure Error) [IsProbabilityMeasure P₀]
    (f : Param → Error → Sample) (x : Sample) (A : Set Param)
    (hm : MeasurableSet {e : Error | assocFocalSet f x e ⊆ Aᶜ}) :
    dsPlausibility P₀ f x A = 1 - dsBelief P₀ f x Aᶜ := by
  have heq : {e : Error | (assocFocalSet f x e ∩ A).Nonempty} =
      {e : Error | assocFocalSet f x e ⊆ Aᶜ}ᶜ := by
    ext e; simp only [mem_ofPred_eq, mem_compl_iff, subset_compl_iff_disjoint_right,
      not_disjoint_iff_nonempty_inter]
  rw [dsPlausibility_apply, dsBelief_apply, heq, probReal_compl_eq_one_sub hm]

/-- Under a probability measure $P_0$ and measurability of $\{e \mid \Theta_x(e) \subseteq A^c\}$,
Dempster–Shafer plausibility coincides with `plausibility` evaluated on `singletonPRS Error`. -/
theorem dsPlausibility_eq_plausibility_singletonPRS {Param Error Sample : Type*}
    [MeasurableSpace Error] (P₀ : Measure Error) [IsProbabilityMeasure P₀]
    (f : Param → Error → Sample) (x : Sample) (A : Set Param)
    (hm : MeasurableSet {e : Error | assocFocalSet f x e ⊆ Aᶜ}) :
    dsPlausibility P₀ f x A = plausibility P₀ (assocFocalSet f) (singletonPRS Error) A x := by
  rw [dsPlausibility_eq_one_sub_dsBelief_compl P₀ f x A hm, dsBelief_eq_belief_singletonPRS,
    plausibility_def]

/-- Nonnegativity of Dempster–Shafer belief for any measure $P_0$. -/
theorem dsBelief_nonneg {Param Error Sample : Type*} [MeasurableSpace Error] (P₀ : Measure Error)
    (f : Param → Error → Sample) (x : Sample) (A : Set Param) :
    0 ≤ dsBelief P₀ f x A := measureReal_nonneg

/-- Under a probability measure $P_0$, Dempster–Shafer belief never exceeds $1$. -/
theorem dsBelief_le_one {Param Error Sample : Type*} [MeasurableSpace Error] (P₀ : Measure Error)
    [IsProbabilityMeasure P₀] (f : Param → Error → Sample) (x : Sample) (A : Set Param) :
    dsBelief P₀ f x A ≤ 1 := measureReal_le_one

/-- Under a probability measure $P_0$, Dempster–Shafer belief in `univ` equals $1$. -/
theorem dsBelief_univ {Param Error Sample : Type*} [MeasurableSpace Error] (P₀ : Measure Error)
    [IsProbabilityMeasure P₀] (f : Param → Error → Sample) (x : Sample) :
    dsBelief P₀ f x univ = 1 := by simp [dsBelief_apply]

/-- Monotonicity of Dempster–Shafer belief in $A$ under a finite measure $P_0$. -/
theorem dsBelief_mono {Param Error Sample : Type*} [MeasurableSpace Error] (P₀ : Measure Error)
    [IsFiniteMeasure P₀] (f : Param → Error → Sample) (x : Sample) {A₁ A₂ : Set Param}
    (hA : A₁ ⊆ A₂) : dsBelief P₀ f x A₁ ≤ dsBelief P₀ f x A₂ :=
  measureReal_mono (fun _ he ↦ he.trans hA) (measure_ne_top P₀ _)

/-- Nonnegativity of Dempster–Shafer plausibility for any measure $P_0$. -/
theorem dsPlausibility_nonneg {Param Error Sample : Type*} [MeasurableSpace Error]
    (P₀ : Measure Error) (f : Param → Error → Sample) (x : Sample) (A : Set Param) :
    0 ≤ dsPlausibility P₀ f x A := measureReal_nonneg

/-- Under a probability measure $P_0$, Dempster–Shafer plausibility never exceeds $1$. -/
theorem dsPlausibility_le_one {Param Error Sample : Type*} [MeasurableSpace Error]
    (P₀ : Measure Error) [IsProbabilityMeasure P₀] (f : Param → Error → Sample) (x : Sample)
    (A : Set Param) : dsPlausibility P₀ f x A ≤ 1 := measureReal_le_one

/-- Dempster–Shafer plausibility of the empty assertion vanishes for any measure $P_0$. -/
theorem dsPlausibility_empty {Param Error Sample : Type*} [MeasurableSpace Error]
    (P₀ : Measure Error) (f : Param → Error → Sample) (x : Sample) :
    dsPlausibility P₀ f x ∅ = 0 := by simp [dsPlausibility_apply]

/-- Monotonicity of Dempster–Shafer plausibility in $A$ under a finite measure $P_0$. -/
theorem dsPlausibility_mono {Param Error Sample : Type*} [MeasurableSpace Error]
    (P₀ : Measure Error) [IsFiniteMeasure P₀] (f : Param → Error → Sample) (x : Sample)
    {A₁ A₂ : Set Param} (hA : A₁ ⊆ A₂) :
    dsPlausibility P₀ f x A₁ ≤ dsPlausibility P₀ f x A₂ :=
  measureReal_mono (fun _ ⟨θ, hθf, hθA⟩ ↦ ⟨θ, hθf, hA hθA⟩) (measure_ne_top P₀ _)

/-- When $\Theta_x(e)$ is nonempty $P_0$-almost surely, Dempster–Shafer belief in `∅` vanishes. -/
theorem dsBelief_empty_eq_zero {Param Error Sample : Type*} [MeasurableSpace Error]
    (P₀ : Measure Error) {f : Param → Error → Sample} {x : Sample}
    (hne : ∀ᵐ e ∂P₀, (assocFocalSet f x e).Nonempty) : dsBelief P₀ f x ∅ = 0 := by
  have hsub : {e : Error | assocFocalSet f x e ⊆ ∅} ⊆
      {e : Error | (assocFocalSet f x e).Nonempty}ᶜ :=
    fun _ he hne' ↦ hne'.ne_empty (eq_empty_of_subset he rfl)
  rw [dsBelief_apply, measureReal_def, measure_mono_null hsub (mem_ae_iff.mp hne),
    ENNReal.toReal_zero]

/-- Under a probability measure $P_0$ with $\Theta_x(e)$ nonempty $P_0$-almost surely,
Dempster–Shafer plausibility of `univ` equals $1$. -/
theorem dsPlausibility_univ_eq_one {Param Error Sample : Type*} [MeasurableSpace Error]
    (P₀ : Measure Error) [IsProbabilityMeasure P₀] {f : Param → Error → Sample} {x : Sample}
    (hne : ∀ᵐ e ∂P₀, (assocFocalSet f x e).Nonempty) : dsPlausibility P₀ f x univ = 1 := by
  have hae : {e : Error | (assocFocalSet f x e ∩ univ).Nonempty} =ᵐ[P₀] univ :=
    hne.mono fun _ he ↦ by simp [he]
  rw [dsPlausibility_apply, measureReal_congr hae, probReal_univ]

/-- Under a finite measure $P_0$ with $\Theta_x(e)$ nonempty $P_0$-almost surely, Dempster–Shafer
belief never exceeds plausibility. -/
theorem dsBelief_le_dsPlausibility {Param Error Sample : Type*} [MeasurableSpace Error]
    (P₀ : Measure Error) [IsFiniteMeasure P₀] {f : Param → Error → Sample} {x : Sample}
    (hne : ∀ᵐ e ∂P₀, (assocFocalSet f x e).Nonempty) (A : Set Param) :
    dsBelief P₀ f x A ≤ dsPlausibility P₀ f x A := by
  have hae : ({e : Error | assocFocalSet f x e ⊆ A} : Set Error) ≤ᵐ[P₀]
      {e : Error | (assocFocalSet f x e ∩ A).Nonempty} :=
    hne.mono fun _ ⟨θ, hθ⟩ hsub ↦ ⟨θ, hθ, hsub hθ⟩
  rw [dsBelief_apply, dsPlausibility_apply]
  exact ENNReal.toReal_mono (measure_ne_top P₀ _) (measure_mono_ae hae)

/-- For disjoint $A_1, A_2$ under a finite measure $P_0$ with $\Theta_x(e)$ nonempty almost surely
and a measurable containment event for $A_2$, Dempster–Shafer belief is superadditive. -/
theorem dsBelief_superadditive_disjoint {Param Error Sample : Type*} [MeasurableSpace Error]
    (P₀ : Measure Error) [IsFiniteMeasure P₀] {f : Param → Error → Sample} {x : Sample}
    (hne : ∀ᵐ e ∂P₀, (assocFocalSet f x e).Nonempty) {A₁ A₂ : Set Param} (hdisj : Disjoint A₁ A₂)
    (hm₂ : MeasurableSet {e : Error | assocFocalSet f x e ⊆ A₂}) :
    dsBelief P₀ f x A₁ + dsBelief P₀ f x A₂ ≤ dsBelief P₀ f x (A₁ ∪ A₂) := by
  have hsub : {e : Error | assocFocalSet f x e ⊆ A₁} ∩ {e : Error | assocFocalSet f x e ⊆ A₂} ⊆
      {e : Error | (assocFocalSet f x e).Nonempty}ᶜ :=
    fun _ ⟨h₁, h₂⟩ ⟨θ, hθ⟩ ↦ disjoint_left.mp hdisj (h₁ hθ) (h₂ hθ)
  have hd : AEDisjoint P₀ {e : Error | assocFocalSet f x e ⊆ A₁}
      {e : Error | assocFocalSet f x e ⊆ A₂} := measure_mono_null hsub (mem_ae_iff.mp hne)
  rw [dsBelief_apply, dsBelief_apply, dsBelief_apply, ← measureReal_union₀ hm₂.nullMeasurableSet hd]
  exact measureReal_mono fun _ h ↦ h.elim
    (fun h₁ ↦ h₁.trans subset_union_left) (fun h₂ ↦ h₂.trans subset_union_right)

/-- Under a finite measure $P_0$, Dempster–Shafer plausibility is subadditive on binary unions. -/
theorem dsPlausibility_subadditive_union {Param Error Sample : Type*} [MeasurableSpace Error]
    (P₀ : Measure Error) [IsFiniteMeasure P₀] (f : Param → Error → Sample) (x : Sample)
    (A₁ A₂ : Set Param) :
    dsPlausibility P₀ f x (A₁ ∪ A₂) ≤ dsPlausibility P₀ f x A₁ + dsPlausibility P₀ f x A₂ := by
  have hunion : {e : Error | (assocFocalSet f x e ∩ (A₁ ∪ A₂)).Nonempty} ⊆
      {e : Error | (assocFocalSet f x e ∩ A₁).Nonempty} ∪
        {e : Error | (assocFocalSet f x e ∩ A₂).Nonempty} := fun _ ⟨θ, hθf, hθA⟩ ↦
    hθA.imp (fun h₁ ↦ ⟨θ, hθf, h₁⟩) (fun h₂ ↦ ⟨θ, hθf, h₂⟩)
  rw [dsPlausibility_apply, dsPlausibility_apply, dsPlausibility_apply]
  exact (measureReal_mono hunion (measure_ne_top _ _)).trans (measureReal_union_le _ _)

/-- When $\theta \mapsto f(\theta, e) = x$ admits a unique solution $P_0$-almost surely,
Dempster–Shafer belief and plausibility collapse to the same value. -/
theorem dsBelief_eq_dsPlausibility_of_ae_unique {Param Error Sample : Type*} [MeasurableSpace Error]
    (P₀ : Measure Error) {f : Param → Error → Sample} {x : Sample}
    (huniq : ∀ᵐ e ∂P₀, ∃! θ, f θ e = x) (A : Set Param) :
    dsBelief P₀ f x A = dsPlausibility P₀ f x A := by
  have hae : {e : Error | assocFocalSet f x e ⊆ A} =ᵐ[P₀]
      {e : Error | (assocFocalSet f x e ∩ A).Nonempty} := by
    filter_upwards [huniq] with e ⟨θ, hθ, hθu⟩
    simp only [assocFocalSet_subset_iff]
    refine ⟨fun hsub ↦ ⟨θ, mem_assocFocalSet_iff.mpr hθ, hsub θ hθ⟩,
      fun ⟨θ', hθ', hA⟩ θ'' hθ'' ↦ ?_⟩
    rw [hθu θ'' hθ'', ← hθu θ' (mem_assocFocalSet_iff.mp hθ')]
    exact hA
  rw [dsBelief_apply, dsPlausibility_apply, measureReal_congr hae]

/-- When `assocFocalSet f x e = {inv e}` $P_0$-almost surely for an `AEMeasurable` inversion
map `inv : Error → Param`, `dsBelief` equals the pushforward probability `(P₀.map inv).real A`. -/
theorem dsBelief_eq_map_real_of_ae_inv {Param Error Sample : Type*} [MeasurableSpace Error]
    [MeasurableSpace Param] (P₀ : Measure Error) {f : Param → Error → Sample} {x : Sample}
    {inv : Error → Param} (hinv : AEMeasurable inv P₀)
    (hae : ∀ᵐ e ∂P₀, assocFocalSet f x e = {inv e}) {A : Set Param} (hA : MeasurableSet A) :
    dsBelief P₀ f x A = (P₀.map inv).real A := by
  have heq : {e : Error | assocFocalSet f x e ⊆ A} =ᵐ[P₀] inv ⁻¹' A := by
    filter_upwards [hae] with e he
    simp only [mem_preimage]; exact he ▸ singleton_subset_iff
  rw [dsBelief_apply, measureReal_congr heq, map_measureReal_apply_of_aemeasurable hinv hA]

end DempsterShaferBelief

section InferentialModelAndSelectionComparison

/-- **Martin–Liu Inferential Model Upper Bound (Belief)**: for any finite measure $P_0$ and any
predictive random set $\mathcal{S}$ with $e \in \mathcal{S}(e)$ $P_0$-almost surely, IM belief
never exceeds Dempster–Shafer belief. -/
theorem belief_le_dsBelief_of_ae_mem {Param Error Sample : Type*} [MeasurableSpace Error]
    (P₀ : Measure Error) [IsFiniteMeasure P₀] (f : Param → Error → Sample)
    (S : PredictiveRandomSet Error Error) (hS : ∀ᵐ e ∂P₀, e ∈ S.carrier e) (A : Set Param)
    (x : Sample) : belief P₀ (assocFocalSet f) S A x ≤ dsBelief P₀ f x A := by
  have hae : ({e : Error | S.carrier e ⊆ aEvent (assocFocalSet f) A x} : Set Error) ≤ᵐ[P₀]
      {e : Error | assocFocalSet f x e ⊆ A} :=
    hS.mono fun _ heS hsub ↦ mem_aEvent_iff.mp (hsub heS)
  rw [belief_apply, dsBelief_apply]
  exact ENNReal.toReal_mono (measure_ne_top P₀ _) (measure_mono_ae hae)

/-- **Martin–Liu Inferential Model Lower Bound (Plausibility)**: under a probability measure $P_0$,
any $\mathcal{S}$ with $e \in \mathcal{S}(e)$ almost surely, and measurable
$\{e \mid \Theta_x(e) \subseteq A^c\}$, `dsPlausibility` never exceeds IM plausibility. -/
theorem dsPlausibility_le_plausibility_of_ae_mem {Param Error Sample : Type*}
    [MeasurableSpace Error] (P₀ : Measure Error) [IsProbabilityMeasure P₀]
    (f : Param → Error → Sample) (S : PredictiveRandomSet Error Error)
    (hS : ∀ᵐ e ∂P₀, e ∈ S.carrier e) (A : Set Param) (x : Sample)
    (hm : MeasurableSet {e : Error | assocFocalSet f x e ⊆ Aᶜ}) :
    dsPlausibility P₀ f x A ≤ plausibility P₀ (assocFocalSet f) S A x := by
  rw [dsPlausibility_eq_one_sub_dsBelief_compl P₀ f x A hm, plausibility_def]
  exact sub_le_sub_left (belief_le_dsBelief_of_ae_mem P₀ f S hS Aᶜ x) 1

/-- Every point $u \in \mathrm{Aux}$ belongs to `(sublevelPRS h).carrier u`. -/
lemma mem_sublevelPRS_carrier {Aux : Type*} (h : Aux → ℝ) (u : Aux) :
    u ∈ (sublevelPRS h).carrier u := by simp only [sublevelPRS_carrier, mem_sublevelSet_iff, le_rfl]

/-- Specialization of `PaperLib.ProbabilityTheory.belief_le_dsBelief_of_ae_mem` to
`sublevelPRS h`. -/
theorem belief_sublevelPRS_le_dsBelief {Param Error Sample : Type*} [MeasurableSpace Error]
    (P₀ : Measure Error) [IsFiniteMeasure P₀] (f : Param → Error → Sample) (h : Error → ℝ)
    (A : Set Param) (x : Sample) :
    belief P₀ (assocFocalSet f) (sublevelPRS h) A x ≤ dsBelief P₀ f x A :=
  belief_le_dsBelief_of_ae_mem P₀ f (sublevelPRS h)
    (Eventually.of_forall (mem_sublevelPRS_carrier h)) A x

/-- Specialization of `PaperLib.ProbabilityTheory.dsPlausibility_le_plausibility_of_ae_mem` to
`sublevelPRS h`. -/
theorem dsPlausibility_le_plausibility_sublevelPRS {Param Error Sample : Type*}
    [MeasurableSpace Error] (P₀ : Measure Error) [IsProbabilityMeasure P₀]
    (f : Param → Error → Sample) (h : Error → ℝ) (A : Set Param) (x : Sample)
    (hm : MeasurableSet {e : Error | assocFocalSet f x e ⊆ Aᶜ}) :
    dsPlausibility P₀ f x A ≤ plausibility P₀ (assocFocalSet f) (sublevelPRS h) A x :=
  dsPlausibility_le_plausibility_of_ae_mem P₀ f (sublevelPRS h)
    (Eventually.of_forall (mem_sublevelPRS_carrier h)) A x hm

/-- **Hannig Deterministic Selection Lower Bound**: for any `AEMeasurable` selection
`sel : Error → Param` in `assocFocalSet f x e` almost surely, `dsBelief ≤ (P₀.map sel).real A`. -/
theorem dsBelief_le_map_selection {Param Error Sample : Type*} [MeasurableSpace Error]
    [MeasurableSpace Param] (P₀ : Measure Error) [IsFiniteMeasure P₀]
    (f : Param → Error → Sample) (x : Sample) {A : Set Param} (hA : MeasurableSet A)
    {sel : Error → Param} (hsel : AEMeasurable sel P₀)
    (hmem : ∀ᵐ e ∂P₀, sel e ∈ assocFocalSet f x e) : dsBelief P₀ f x A ≤ (P₀.map sel).real A := by
  have hae : ({e : Error | assocFocalSet f x e ⊆ A} : Set Error) ≤ᵐ[P₀] sel ⁻¹' A :=
    hmem.mono fun _ he hsub ↦ hsub he
  rw [dsBelief_apply, map_measureReal_apply_of_aemeasurable hsel hA]
  exact ENNReal.toReal_mono (measure_ne_top P₀ _) (measure_mono_ae hae)

/-- **Hannig Deterministic Selection Upper Bound**: for any `AEMeasurable` selection
`sel : Error → Param` in `assocFocalSet f x e` almost surely,
`(P₀.map sel).real A ≤ dsPlausibility`. -/
theorem map_selection_le_dsPlausibility {Param Error Sample : Type*} [MeasurableSpace Error]
    [MeasurableSpace Param] (P₀ : Measure Error) [IsFiniteMeasure P₀]
    (f : Param → Error → Sample) (x : Sample) {A : Set Param} (hA : MeasurableSet A)
    {sel : Error → Param} (hsel : AEMeasurable sel P₀)
    (hmem : ∀ᵐ e ∂P₀, sel e ∈ assocFocalSet f x e) :
    (P₀.map sel).real A ≤ dsPlausibility P₀ f x A := by
  have hae : (sel ⁻¹' A : Set Error) ≤ᵐ[P₀] {e : Error | (assocFocalSet f x e ∩ A).Nonempty} :=
    hmem.mono fun _ he hA' ↦ ⟨_, he, hA'⟩
  rw [dsPlausibility_apply, map_measureReal_apply_of_aemeasurable hsel hA]
  exact ENNReal.toReal_mono (measure_ne_top P₀ _) (measure_mono_ae hae)

private lemma measure_bind_kernel_ne_top {Error Param : Type*} [MeasurableSpace Error]
    [MeasurableSpace Param] (P₀ : Measure Error) [IsFiniteMeasure P₀] (κ : Kernel Error Param)
    [IsMarkovKernel κ] {A : Set Param} (hA : MeasurableSet A) : (P₀.bind κ) A ≠ ⊤ := by
  rw [Measure.bind_apply hA κ.aemeasurable]
  refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun _ ↦ prob_le_one) ?_)
  simp [measure_lt_top P₀ univ]

/-- **Hannig Stochastic Markov-Kernel Selection Lower Bound**: for any Markov kernel
`κ : Kernel Error Param` supported almost surely on `assocFocalSet f x e`,
`dsBelief ≤ (P₀.bind κ).real A`. -/
theorem dsBelief_le_bind_kernel {Param Error Sample : Type*} [MeasurableSpace Error]
    [MeasurableSpace Param] (P₀ : Measure Error) [IsFiniteMeasure P₀]
    (f : Param → Error → Sample) (x : Sample) {A : Set Param} (hA : MeasurableSet A)
    (κ : Kernel Error Param) [IsMarkovKernel κ]
    (hmem : ∀ᵐ e ∂P₀, ∀ᵐ θ ∂(κ e), θ ∈ assocFocalSet f x e) :
    dsBelief P₀ f x A ≤ (P₀.bind κ).real A := by
  let M : Set Error := {e : Error | κ e A = 1}
  have hM : MeasurableSet M := (κ.measurable_coe hA) (measurableSet_singleton 1)
  have hae : ({e : Error | assocFocalSet f x e ⊆ A} : Set Error) ≤ᵐ[P₀] M :=
    hmem.mono fun _ he hsub ↦ (mem_ae_iff_prob_eq_one hA).mp (he.mono fun _ hθ ↦ hsub hθ)
  have hle : P₀ {e : Error | assocFocalSet f x e ⊆ A} ≤ (P₀.bind κ) A := by
    calc P₀ {e : Error | assocFocalSet f x e ⊆ A}
        ≤ P₀ M := measure_mono_ae hae
      _ = ∫⁻ e, M.indicator 1 e ∂P₀ := (lintegral_indicator_one hM).symm
      _ ≤ ∫⁻ e, κ e A ∂P₀ := lintegral_mono fun e ↦ by
          by_cases he : e ∈ M
          · simp only [indicator_of_mem he, Pi.one_apply]; exact (show κ e A = 1 from he).ge
          · simp [indicator_of_notMem he]
      _ = (P₀.bind κ) A := (Measure.bind_apply hA κ.aemeasurable).symm
  rw [dsBelief_apply, measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_bind_kernel_ne_top P₀ κ hA) hle

/-- **Hannig Stochastic Markov-Kernel Selection Upper Bound**: for any Markov kernel
`κ : Kernel Error Param` supported almost surely on `assocFocalSet f x e`,
`(P₀.bind κ).real A ≤ dsPlausibility`. -/
theorem bind_kernel_le_dsPlausibility {Param Error Sample : Type*} [MeasurableSpace Error]
    [MeasurableSpace Param] (P₀ : Measure Error) [IsFiniteMeasure P₀]
    (f : Param → Error → Sample) (x : Sample) {A : Set Param} (hA : MeasurableSet A)
    (κ : Kernel Error Param) [IsMarkovKernel κ]
    (hmem : ∀ᵐ e ∂P₀, ∀ᵐ θ ∂(κ e), θ ∈ assocFocalSet f x e) :
    (P₀.bind κ).real A ≤ dsPlausibility P₀ f x A := by
  let M : Set Error := {e : Error | 0 < κ e A}
  have hM : MeasurableSet M := (κ.measurable_coe hA) measurableSet_Ioi
  have hae : M ≤ᵐ[P₀] {e : Error | (assocFocalSet f x e ∩ A).Nonempty} := by
    filter_upwards [hmem] with e he hpos
    by_contra hdisj
    have hsub : A ⊆ {θ | θ ∉ assocFocalSet f x e} := fun _ hθA hθf ↦ hdisj ⟨_, hθf, hθA⟩
    exact (show 0 < κ e A from hpos).ne' (measure_mono_null hsub (mem_ae_iff.mp he))
  have hle : (P₀.bind κ) A ≤ P₀ {e : Error | (assocFocalSet f x e ∩ A).Nonempty} := by
    calc (P₀.bind κ) A
        = ∫⁻ e, κ e A ∂P₀ := Measure.bind_apply hA κ.aemeasurable
      _ ≤ ∫⁻ e, M.indicator 1 e ∂P₀ := lintegral_mono fun e ↦ by
          by_cases he : e ∈ M
          · simp only [indicator_of_mem he, Pi.one_apply]; exact prob_le_one
          · simp [indicator_of_notMem he,
              show κ e A = 0 from le_antisymm (not_lt.mp <| by exact he) bot_le]
      _ = P₀ M := lintegral_indicator_one hM
      _ ≤ P₀ {e : Error | (assocFocalSet f x e ∩ A).Nonempty} := measure_mono_ae hae
  rw [dsPlausibility_apply, measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top P₀ _) hle

/-- **Selection Sensitivity**: whenever every `assocFocalSet f x e` is nonempty, there exist
selections `selIn` and `selOut` inside `assocFocalSet f x e` whose $A$-preimages coincide with the
plausibility and belief events, attaining both `dsPlausibility` and `dsBelief`. -/
theorem exists_selection_attaining_endpoints {Param Error Sample : Type*} [MeasurableSpace Error]
    (P₀ : Measure Error) (f : Param → Error → Sample) (x : Sample) (A : Set Param)
    (hne : ∀ e, (assocFocalSet f x e).Nonempty) :
    ∃ selIn selOut : Error → Param,
      (∀ e, selIn e ∈ assocFocalSet f x e) ∧ (∀ e, selOut e ∈ assocFocalSet f x e) ∧
      selIn ⁻¹' A = {e : Error | (assocFocalSet f x e ∩ A).Nonempty} ∧
      selOut ⁻¹' A = {e : Error | assocFocalSet f x e ⊆ A} ∧
      P₀.real (selIn ⁻¹' A) = dsPlausibility P₀ f x A ∧
      P₀.real (selOut ⁻¹' A) = dsBelief P₀ f x A := by
  classical
  let selIn : Error → Param := fun e ↦
    if h : (assocFocalSet f x e ∩ A).Nonempty then h.some else (hne e).some
  let selOut : Error → Param := fun e ↦
    if h : (assocFocalSet f x e ∩ Aᶜ).Nonempty then h.some else (hne e).some
  have hIn_mem : ∀ e, selIn e ∈ assocFocalSet f x e := fun e ↦ by
    dsimp only [selIn]; split_ifs with h; exacts [h.some_mem.1, (hne e).some_mem]
  have hOut_mem : ∀ e, selOut e ∈ assocFocalSet f x e := fun e ↦ by
    dsimp only [selOut]; split_ifs with h; exacts [h.some_mem.1, (hne e).some_mem]
  have hIn_pre : selIn ⁻¹' A = {e : Error | (assocFocalSet f x e ∩ A).Nonempty} := by
    ext e; simp only [mem_preimage, mem_ofPred_eq]; dsimp only [selIn]; split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ h.some_mem.2⟩
    · exact ⟨fun hA ↦ False.elim (h ⟨(hne e).some, (hne e).some_mem, hA⟩),
        fun h' ↦ False.elim (h h')⟩
  have hOut_pre : selOut ⁻¹' A = {e : Error | assocFocalSet f x e ⊆ A} := by
    ext e; simp only [mem_preimage, mem_ofPred_eq]; dsimp only [selOut]; split_ifs with h
    · exact ⟨fun hA ↦ False.elim (h.some_mem.2 hA),
        fun hsub ↦ False.elim (h.some_mem.2 (hsub h.some_mem.1))⟩
    · have hsub : assocFocalSet f x e ⊆ A := fun θ hθ ↦ by by_contra hn; exact h ⟨θ, hθ, hn⟩
      exact ⟨fun _ ↦ hsub, fun _ ↦ hsub (hne e).some_mem⟩
  exact ⟨selIn, selOut, hIn_mem, hOut_mem, hIn_pre, hOut_pre,
    by rw [hIn_pre, dsPlausibility_apply], by rw [hOut_pre, dsBelief_apply]⟩

/-- Strict selection-sensitivity gap: whenever every `assocFocalSet f x e` is nonempty and
`dsBelief P₀ f x A < dsPlausibility P₀ f x A`, there exist selections inside
`assocFocalSet f x e` with strictly different $A$-preimage probabilities. -/
theorem exists_selection_lt_of_dsBelief_lt_dsPlausibility {Param Error Sample : Type*}
    [MeasurableSpace Error] (P₀ : Measure Error) (f : Param → Error → Sample) (x : Sample)
    (A : Set Param) (hne : ∀ e, (assocFocalSet f x e).Nonempty)
    (hlt : dsBelief P₀ f x A < dsPlausibility P₀ f x A) :
    ∃ selOut selIn : Error → Param,
      (∀ e, selOut e ∈ assocFocalSet f x e) ∧ (∀ e, selIn e ∈ assocFocalSet f x e) ∧
      P₀.real (selOut ⁻¹' A) < P₀.real (selIn ⁻¹' A) := by
  obtain ⟨selIn, selOut, hIn, hOut, _, _, hPl, hBel⟩ :=
    exists_selection_attaining_endpoints P₀ f x A hne
  exact ⟨selOut, selIn, hOut, hIn, by rw [hBel, hPl]; exact hlt⟩

end InferentialModelAndSelectionComparison

section BernoulliThresholdWitness

/-- Single-trial Bernoulli threshold functional association `f θ e = decide (e ≤ θ.1)` on
`Set.Icc (0 : ℝ) 1` and `ℝ`. -/
@[expose] noncomputable def bernoulliThresholdFun (θ : Icc (0 : ℝ) 1) (e : ℝ) : Bool :=
  decide (e ≤ θ.1)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.bernoulliThresholdFun`. -/
lemma bernoulliThresholdFun_def (θ : Icc (0 : ℝ) 1) (e : ℝ) :
    bernoulliThresholdFun θ e = decide (e ≤ θ.1) := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.bernoulliThresholdFun`. -/
@[simp, grind =] lemma bernoulliThresholdFun_apply (θ : Icc (0 : ℝ) 1) (e : ℝ) :
    bernoulliThresholdFun θ e = decide (e ≤ θ.1) := rfl

/-- The upper-half assertion `{θ : Icc (0 : ℝ) 1 | 1 / 2 ≤ θ.1}`. -/
@[expose] def bernoulliUpperHalf : Set (Icc (0 : ℝ) 1) :=
  {θ : Icc (0 : ℝ) 1 | (1 / 2 : ℝ) ≤ θ.1}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.bernoulliUpperHalf`. -/
lemma bernoulliUpperHalf_def : bernoulliUpperHalf = {θ : Icc (0 : ℝ) 1 | (1 / 2 : ℝ) ≤ θ.1} := rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.bernoulliUpperHalf`. -/
@[simp, grind =] lemma mem_bernoulliUpperHalf_iff (θ : Icc (0 : ℝ) 1) :
    θ ∈ bernoulliUpperHalf ↔ (1 / 2 : ℝ) ≤ θ.1 := Iff.rfl

/-- Under `uniformMeasure 0 1`, `assocFocalSet bernoulliThresholdFun true e` is nonempty a.e. -/
theorem ae_nonempty_assocFocalSet_bernoulliThresholdFun :
    ∀ᵐ e ∂TauCeti.Probability.uniformMeasure 0 1,
      (assocFocalSet bernoulliThresholdFun true e).Nonempty :=
  TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ he ↦
    ⟨⟨1, zero_le_one, le_rfl⟩, mem_assocFocalSet_iff.mpr (by simp [he.2])⟩

/-- Exact identification of the $a$-event for `bernoulliThresholdFun` at `true` and
`bernoulliUpperHalf` as `Set.Ici (1 / 2 : ℝ)`. -/
theorem aEvent_bernoulliThresholdFun_true :
    aEvent (assocFocalSet bernoulliThresholdFun) bernoulliUpperHalf true = Ici (1 / 2 : ℝ) := by
  ext e
  simp only [mem_aEvent_iff, assocFocalSet_subset_iff, mem_bernoulliUpperHalf_iff,
    bernoulliThresholdFun_apply, decide_eq_true_eq, mem_Ici]
  refine ⟨fun h ↦ ?_, fun he θ hθ ↦ he.trans hθ⟩
  by_contra hlt
  have hnot : e < 1 / 2 := lt_of_not_ge hlt
  let θ₀ : Icc (0 : ℝ) 1 := ⟨max 0 e, le_max_left 0 e, max_le zero_le_one (by linarith)⟩
  exact (not_le_of_gt (max_lt (by norm_num) hnot)) (h θ₀ (le_max_right 0 e))

/-- Exact Dempster–Shafer belief for the Bernoulli threshold model at `true` and
`bernoulliUpperHalf`: `dsBelief = 1 / 2`. -/
theorem dsBelief_bernoulliThresholdFun :
    dsBelief (TauCeti.Probability.uniformMeasure 0 1) bernoulliThresholdFun true
      bernoulliUpperHalf = 1 / 2 := by
  have hset : {e : ℝ | assocFocalSet bernoulliThresholdFun true e ⊆ bernoulliUpperHalf} =
      Ici (1 / 2 : ℝ) := by simpa [aEvent_def] using aEvent_bernoulliThresholdFun_true
  rw [dsBelief_apply, hset, measureReal_def,
    TauCeti.Probability.uniformMeasure_Ici zero_lt_one (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- Exact Dempster–Shafer plausibility for the Bernoulli threshold model at `true` and
`bernoulliUpperHalf`: `dsPlausibility = 1`. -/
theorem dsPlausibility_bernoulliThresholdFun :
    dsPlausibility (TauCeti.Probability.uniformMeasure 0 1) bernoulliThresholdFun true
      bernoulliUpperHalf = 1 := by
  have hinter : {e : ℝ | (assocFocalSet bernoulliThresholdFun true e ∩
      bernoulliUpperHalf).Nonempty} = Iic (1 : ℝ) := by
    ext e
    simp only [mem_ofPred_eq, Set.Nonempty, mem_inter_iff, mem_assocFocalSet_iff,
      bernoulliThresholdFun_apply, decide_eq_true_eq, mem_bernoulliUpperHalf_iff, mem_Iic]
    exact ⟨fun ⟨θ, hθe, _⟩ ↦ hθe.trans θ.2.2, fun he ↦ ⟨⟨1, zero_le_one, le_rfl⟩, he, by norm_num⟩⟩
  have hae : Iic (1 : ℝ) =ᵐ[TauCeti.Probability.uniformMeasure 0 1] univ :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ he ↦ by simp [he.2]
  rw [dsPlausibility_apply, hinter, measureReal_congr hae, probReal_univ]

/-- Strict non-invertible belief–plausibility separation (`1 / 2 < 1`) on the Bernoulli threshold
model. -/
theorem dsBelief_lt_dsPlausibility_bernoulliThresholdFun :
    dsBelief (TauCeti.Probability.uniformMeasure 0 1) bernoulliThresholdFun true
        bernoulliUpperHalf <
      dsPlausibility (TauCeti.Probability.uniformMeasure 0 1) bernoulliThresholdFun true
        bernoulliUpperHalf := by
  rw [dsBelief_bernoulliThresholdFun, dsPlausibility_bernoulliThresholdFun]; norm_num

/-- For the symmetric sublevel PRS `sublevelPRS (fun e : ℝ ↦ |e - 1 / 2|)`, IM belief in
`bernoulliUpperHalf` vanishes (`0`) and is strictly dominated by `dsBelief` (`1 / 2`). -/
theorem belief_sublevelPRS_bernoulliThresholdFun_lt_dsBelief :
    belief (TauCeti.Probability.uniformMeasure 0 1) (assocFocalSet bernoulliThresholdFun)
        (sublevelPRS fun e : ℝ ↦ |e - 1 / 2|) bernoulliUpperHalf true = 0 ∧
      belief (TauCeti.Probability.uniformMeasure 0 1) (assocFocalSet bernoulliThresholdFun)
          (sublevelPRS fun e : ℝ ↦ |e - 1 / 2|) bernoulliUpperHalf true <
        dsBelief (TauCeti.Probability.uniformMeasure 0 1) bernoulliThresholdFun true
          bernoulliUpperHalf := by
  have hsub : {e : ℝ | (sublevelPRS fun e : ℝ ↦ |e - 1 / 2|).carrier e ⊆
      aEvent (assocFocalSet bernoulliThresholdFun) bernoulliUpperHalf true} ⊆ {(1 / 2 : ℝ)} := by
    intro e he; rw [aEvent_bernoulliThresholdFun_true] at he
    have hmem : 1 / 2 - |e - 1 / 2| ∈ (sublevelPRS fun e : ℝ ↦ |e - 1 / 2|).carrier e := by
      simp only [sublevelPRS_carrier, mem_sublevelSet_iff]
      rw [show 1 / 2 - |e - 1 / 2| - 1 / 2 = -|e - 1 / 2| by ring, abs_neg, abs_abs]
    have hle : (1 / 2 : ℝ) ≤ 1 / 2 - |e - 1 / 2| := mem_Ici.mp (he hmem)
    exact mem_singleton_iff.mpr (sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith)))
  have hnull_sing : TauCeti.Probability.uniformMeasure 0 1 {(1 / 2 : ℝ)} = 0 := by
    rw [TauCeti.Probability.uniformMeasure_apply,
      measure_mono_null inter_subset_left Real.volume_singleton, mul_zero]
  have hbel0 : belief (TauCeti.Probability.uniformMeasure 0 1) (assocFocalSet bernoulliThresholdFun)
      (sublevelPRS fun e : ℝ ↦ |e - 1 / 2|) bernoulliUpperHalf true = 0 := by
    rw [belief_apply, measureReal_def, measure_mono_null hsub hnull_sing, ENNReal.toReal_zero]
  exact ⟨hbel0, by rw [hbel0, dsBelief_bernoulliThresholdFun]; norm_num⟩

/-- On `bernoulliUpperHalfᶜ`, `dsPlausibility = 1 / 2` is strictly dominated by IM plausibility
(`1`) for `sublevelPRS (fun e : ℝ ↦ |e - 1 / 2|)`. -/
theorem dsPlausibility_compl_bernoulliThresholdFun_lt_plausibility :
    dsPlausibility (TauCeti.Probability.uniformMeasure 0 1) bernoulliThresholdFun true
        bernoulliUpperHalfᶜ = 1 / 2 ∧
      plausibility (TauCeti.Probability.uniformMeasure 0 1) (assocFocalSet bernoulliThresholdFun)
          (sublevelPRS fun e : ℝ ↦ |e - 1 / 2|) bernoulliUpperHalfᶜ true = 1 ∧
        dsPlausibility (TauCeti.Probability.uniformMeasure 0 1) bernoulliThresholdFun true
            bernoulliUpperHalfᶜ <
          plausibility (TauCeti.Probability.uniformMeasure 0 1)
            (assocFocalSet bernoulliThresholdFun) (sublevelPRS fun e : ℝ ↦ |e - 1 / 2|)
            bernoulliUpperHalfᶜ true := by
  have hset : {e : ℝ | (assocFocalSet bernoulliThresholdFun true e ∩
      bernoulliUpperHalfᶜ).Nonempty} = Iio (1 / 2 : ℝ) := by
    ext e; simp only [mem_ofPred_eq, Set.Nonempty, mem_inter_iff, mem_assocFocalSet_iff,
      bernoulliThresholdFun_apply, decide_eq_true_eq, mem_compl_iff, mem_bernoulliUpperHalf_iff,
      not_le, mem_Iio]
    exact ⟨fun ⟨_, hθe, hθlt⟩ ↦ hθe.trans_lt hθlt, fun he ↦
      ⟨⟨max 0 e, le_max_left 0 e, max_le zero_le_one (by linarith)⟩, le_max_right 0 e,
        max_lt (by norm_num) he⟩⟩
  have hdsPl : dsPlausibility (TauCeti.Probability.uniformMeasure 0 1) bernoulliThresholdFun true
      bernoulliUpperHalfᶜ = 1 / 2 := by
    rw [dsPlausibility_apply, hset, measureReal_def,
      TauCeti.Probability.uniformMeasure_Iio zero_lt_one (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have himPl : plausibility (TauCeti.Probability.uniformMeasure 0 1)
      (assocFocalSet bernoulliThresholdFun) (sublevelPRS fun e : ℝ ↦ |e - 1 / 2|)
      bernoulliUpperHalfᶜ true = 1 := by
    rw [plausibility_def, compl_compl, belief_sublevelPRS_bernoulliThresholdFun_lt_dsBelief.1,
      sub_zero]
  exact ⟨hdsPl, himPl, by rw [hdsPl, himPl]; norm_num⟩

/-- Explicit measurable selections for the Bernoulli threshold model attaining the distinct
sandwich endpoints `1 / 2` and `1` on `bernoulliUpperHalf`. -/
theorem exists_measurable_selections_bernoulliThresholdFun :
    ∃ selOut selIn : ℝ → Icc (0 : ℝ) 1,
      Measurable selOut ∧ Measurable selIn ∧
      (∀ᵐ e ∂TauCeti.Probability.uniformMeasure 0 1,
        selOut e ∈ assocFocalSet bernoulliThresholdFun true e) ∧
      (∀ᵐ e ∂TauCeti.Probability.uniformMeasure 0 1,
        selIn e ∈ assocFocalSet bernoulliThresholdFun true e) ∧
      ((TauCeti.Probability.uniformMeasure 0 1).map selOut).real bernoulliUpperHalf = 1 / 2 ∧
      ((TauCeti.Probability.uniformMeasure 0 1).map selIn).real bernoulliUpperHalf = 1 ∧
      ((TauCeti.Probability.uniformMeasure 0 1).map selOut).real bernoulliUpperHalf <
        ((TauCeti.Probability.uniformMeasure 0 1).map selIn).real bernoulliUpperHalf := by
  let selOut : ℝ → Icc (0 : ℝ) 1 := fun e ↦
    ⟨max 0 (min 1 e), le_max_left 0 _, max_le zero_le_one (min_le_left 1 e)⟩
  let selIn : ℝ → Icc (0 : ℝ) 1 := fun _ ↦ ⟨1, zero_le_one, le_rfl⟩
  have hOut_meas : Measurable selOut :=
    Measurable.subtype_mk (measurable_const.max (measurable_const.min measurable_id))
  have hIn_meas : Measurable selIn := measurable_const
  have hOut_mem : ∀ᵐ e ∂TauCeti.Probability.uniformMeasure 0 1,
      selOut e ∈ assocFocalSet bernoulliThresholdFun true e :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun e he ↦ by
      simp only [mem_assocFocalSet_iff, bernoulliThresholdFun_apply, decide_eq_true_eq, selOut]
      exact le_max_of_le_right (le_min he.2 le_rfl)
  have hIn_mem : ∀ᵐ e ∂TauCeti.Probability.uniformMeasure 0 1,
      selIn e ∈ assocFocalSet bernoulliThresholdFun true e :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun e he ↦ by
      simp only [mem_assocFocalSet_iff, bernoulliThresholdFun_apply, decide_eq_true_eq, selIn]
      exact he.2
  have hA : MeasurableSet bernoulliUpperHalf := by
    rw [bernoulliUpperHalf_def]; exact measurable_subtype_coe measurableSet_Ici
  have hOut_pre : selOut ⁻¹' bernoulliUpperHalf = Ici (1 / 2 : ℝ) := by
    ext e; simp only [mem_preimage, mem_bernoulliUpperHalf_iff, mem_Ici, selOut, le_max_iff,
      le_min_iff]
    exact ⟨by rintro (h | ⟨_, he⟩); · { norm_num at h }; · exact he,
      fun he ↦ Or.inr ⟨by norm_num, he⟩⟩
  have hIn_pre : selIn ⁻¹' bernoulliUpperHalf = univ := by
    ext e; simp only [mem_preimage, mem_bernoulliUpperHalf_iff, mem_univ, iff_true, selIn]; norm_num
  have hOut_prob : ((TauCeti.Probability.uniformMeasure 0 1).map selOut).real
      bernoulliUpperHalf = 1 / 2 := by
    rw [map_measureReal_apply hOut_meas hA, hOut_pre, measureReal_def,
      TauCeti.Probability.uniformMeasure_Ici zero_lt_one (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hIn_prob : ((TauCeti.Probability.uniformMeasure 0 1).map selIn).real
      bernoulliUpperHalf = 1 := by rw [map_measureReal_apply hIn_meas hA, hIn_pre, probReal_univ]
  exact ⟨selOut, selIn, hOut_meas, hIn_meas, hOut_mem, hIn_mem, hOut_prob, hIn_prob,
    by rw [hOut_prob, hIn_prob]; norm_num⟩

end BernoulliThresholdWitness

end PaperLib.ProbabilityTheory
