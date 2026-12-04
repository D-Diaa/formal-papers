module

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Conditional Mutual Information, Conditional Multi-Information, and Capacity–Redundancy

This module extends `InformationTheory.condMutualInfoRV` from
`PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo` with its `condDistrib`
integral representation (`PaperLib.InformationTheory.condMutualInfoRV_eq_lintegral_condDistrib`),
develops measure-theoretic conditional multi-information (conditional total correlation)
$I_{\mathrm{tot}, P}(Y \mid W)$ on standard Borel spaces via regular conditional distributions,
together with finite product Markov kernels (`PaperLib.InformationTheory.kernelPi'`), exact chain
rules in $\mathbb{R}_{\ge 0}^\infty$ without finiteness hypotheses, conditional data-processing
inequalities, the general Capacity–Redundancy identity, and the cluster-partition grouping
identity.

## Main declarations

* `PaperLib.InformationTheory.kernelPiFin`, `PaperLib.InformationTheory.kernelPi'`,
  `PaperLib.InformationTheory.kernelPi_apply'`: finite indexed product of Markov kernels.
* `PaperLib.InformationTheory.condMutualInfoRV_eq_lintegral_condDistrib`,
  `PaperLib.InformationTheory.condMutualInfoRV_comp_equiv_left'`,
  `PaperLib.InformationTheory.condMutualInfoRV_comp_equiv_right'`,
  `PaperLib.InformationTheory.condMutualInfoRV_comp_equiv_cond`,
  `PaperLib.InformationTheory.condMutualInfoRV_comp_self_left`,
  `PaperLib.InformationTheory.condMutualInfoRV_comp_self_right`: `condDistrib` integral
  representation, equivalence invariance, and deterministic vanishing of conditional mutual
  information.
* `PaperLib.InformationTheory.condMultiInfoRV`, `PaperLib.InformationTheory.condMultiInfoRV_def`,
  `PaperLib.InformationTheory.condMultiInfoRV_eq_zero_iff_condDistrib`,
  `PaperLib.InformationTheory.condMultiInfoRV_eq_zero_iff_iCondIndepFun`: conditional
  multi-information (total correlation) and characterization of conditional mutual independence.
* `PaperLib.InformationTheory.mutualInfoRV_prod_left`,
  `PaperLib.InformationTheory.condMutualInfoRV_prod_left'`,
  `PaperLib.InformationTheory.condMutualInfoRV_le_mutualInfoRV_prod`: exact unconditional and
  conditional chain rules in $\mathbb{R}_{\ge 0}^\infty$.
* `PaperLib.InformationTheory.condMutualInfoRV_le_of_condIndepFun`,
  `PaperLib.InformationTheory.condMutualInfoRV_pi_le_sum_of_iCondIndepFun`: conditional
  data-processing and subadditivity inequalities.
* `PaperLib.InformationTheory.sum_mutualInfoRV_add_condMultiInfoRV`,
  `PaperLib.InformationTheory.sum_condMutualInfoRV_add_condMultiInfoRV`,
  `PaperLib.InformationTheory.sum_mutualInfoRV_le_add_multiInfo`,
  `PaperLib.InformationTheory.sum_condMutualInfoRV_le_add_condMultiInfoRV`: general
  measure-theoretic Capacity–Redundancy identities and upper bounds.
* `PaperLib.InformationTheory.multiInfo_eq_multiInfo_grouping_add_sum`,
  `PaperLib.InformationTheory.condMultiInfoRV_eq_condMultiInfoRV_grouping_add_sum`: exact partition
  grouping identities for total correlation and conditional total correlation.
-/

public section

open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal NNReal

namespace PaperLib.InformationTheory

section KernelPi

variable {γ : Type*} [MeasurableSpace γ]

/-- Finite product of kernels indexed by `Fin n`. -/
noncomputable def kernelPiFin :
    ∀ (n : ℕ) {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)],
      (∀ i, Kernel γ (α i)) → Kernel γ (Π i, α i)
  | 0, _, _, _ => Kernel.deterministic (fun _ i ↦ Fin.elim0 i) (by fun_prop)
  | n + 1, α, _, κ =>
      ((κ 0) ×ₖ kernelPiFin n (fun j ↦ κ ((0 : Fin (n + 1)).succAbove j))).map
        (MeasurableEquiv.piFinSuccAbove α 0).symm

/-- Definitional unfolding of `kernelPiFin` at `0`. -/
theorem kernelPiFin_zero {α : Fin 0 → Type*} [∀ i, MeasurableSpace (α i)]
    (κ : ∀ i, Kernel γ (α i)) :
    kernelPiFin 0 κ = Kernel.deterministic (fun _ i ↦ Fin.elim0 i) (by fun_prop) := by
  rfl

/-- Definitional unfolding of `kernelPiFin` at `n + 1`. -/
theorem kernelPiFin_succ {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (κ : ∀ i, Kernel γ (α i)) :
    kernelPiFin (n + 1) κ =
      ((κ 0) ×ₖ kernelPiFin n (fun j ↦ κ ((0 : Fin (n + 1)).succAbove j))).map
        (MeasurableEquiv.piFinSuccAbove α 0).symm := by
  rfl

/-- `kernelPiFin` of Markov kernels is a Markov kernel. -/
instance instIsMarkovKernelKernelPiFin :
    ∀ (n : ℕ) {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
      (κ : ∀ i, Kernel γ (α i)) [∀ i, IsMarkovKernel (κ i)],
      IsMarkovKernel (kernelPiFin n κ)
  | 0, _, _, _, _ => by rw [kernelPiFin_zero]; infer_instance
  | n + 1, α, _, κ, _ => by
      rw [kernelPiFin_succ]
      have : IsMarkovKernel (kernelPiFin n (fun j ↦ κ ((0 : Fin (n + 1)).succAbove j))) :=
        instIsMarkovKernelKernelPiFin n (fun j ↦ κ ((0 : Fin (n + 1)).succAbove j))
      exact Kernel.IsMarkovKernel.map _ (MeasurableEquiv.piFinSuccAbove α 0).symm.measurable

private lemma eq_of_subsingleton_prob' {X : Type*} [MeasurableSpace X] [Subsingleton X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν := by
  ext s _
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [Subsingleton.eq_univ_of_nonempty hne, measure_univ, measure_univ]

/-- Pointwise evaluation of `kernelPiFin` on Markov kernels is `Measure.pi`. -/
theorem kernelPiFin_apply :
    ∀ (n : ℕ) {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
      (κ : ∀ i, Kernel γ (α i)) [∀ i, IsMarkovKernel (κ i)] (w : γ),
      kernelPiFin n κ w = Measure.pi fun i ↦ κ i w
  | 0, α, _, κ, _, w => by
      have : IsProbabilityMeasure (kernelPiFin 0 κ w) := IsMarkovKernel.isProbabilityMeasure w
      exact eq_of_subsingleton_prob' _ _
  | n + 1, α, _, κ, _, w => by
      have : IsMarkovKernel (kernelPiFin n (fun j ↦ κ ((0 : Fin (n + 1)).succAbove j))) :=
        instIsMarkovKernelKernelPiFin n (fun j ↦ κ ((0 : Fin (n + 1)).succAbove j))
      rw [kernelPiFin_succ, Kernel.map_apply _ (MeasurableEquiv.piFinSuccAbove α 0).symm.measurable,
        Kernel.prod_apply, kernelPiFin_apply n (fun j ↦ κ ((0 : Fin (n + 1)).succAbove j)) w]
      exact (measurePreserving_piFinSuccAbove (fun i ↦ κ i w) 0).symm.map_eq

/-- Finite product of kernels indexed by an arbitrary `Fintype` `ι`. -/
noncomputable def kernelPi' {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (κ : ∀ i, Kernel γ (α i)) : Kernel γ (Π i, α i) :=
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  (kernelPiFin (Fintype.card ι) (fun k ↦ κ (e k))).map (MeasurableEquiv.piCongrLeft α e)

/-- Definitional unfolding of `kernelPi'`. -/
theorem kernelPi_def' {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (κ : ∀ i, Kernel γ (α i)) :
    kernelPi' κ =
      let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
      (kernelPiFin (Fintype.card ι) (fun k ↦ κ (e k))).map
        (MeasurableEquiv.piCongrLeft α e) := by
  rfl

/-- `kernelPi'` of Markov kernels is a Markov kernel. -/
instance instIsMarkovKernelKernelPi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (κ : ∀ i, Kernel γ (α i)) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (kernelPi' κ) := by
  rw [kernelPi_def']
  exact Kernel.IsMarkovKernel.map _ (MeasurableEquiv.piCongrLeft α _).measurable

/-- Pointwise evaluation of `kernelPi'` on Markov kernels equals `Measure.pi`. -/
@[simp, grind =]
theorem kernelPi_apply' {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (κ : ∀ i, Kernel γ (α i)) [∀ i, IsMarkovKernel (κ i)] (w : γ) :
    kernelPi' κ w = Measure.pi fun i ↦ κ i w := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [kernelPi_def', Kernel.map_apply _ (MeasurableEquiv.piCongrLeft α e).measurable,
    kernelPiFin_apply]
  exact Measure.pi_map_piCongrLeft e (fun i ↦ κ i w)

end KernelPi

section MeasurabilityHelpers

private lemma klDiv_map_measurableEquiv' {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma measurable_mutualInfo_kernel {γ α β : Type*} [MeasurableSpace γ]
    [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] [StandardBorelSpace β]
    (κ : Kernel γ (α × β)) [IsMarkovKernel κ] :
    Measurable fun w ↦ mutualInfo (κ w) := by
  have : IsMarkovKernel (κ.map Prod.fst) := Kernel.IsMarkovKernel.map κ measurable_fst
  have : IsMarkovKernel (κ.map Prod.snd) := Kernel.IsMarkovKernel.map κ measurable_snd
  let η : Kernel γ (α × β) := κ.map Prod.fst ×ₖ κ.map Prod.snd
  have h_eq : (fun w ↦ mutualInfo (κ w)) = fun w ↦ klDiv (κ w) (η w) := by
    funext w
    rw [mutualInfo_def, Kernel.prod_apply, Kernel.map_apply _ measurable_fst,
      Kernel.map_apply _ measurable_snd]
    rfl
  rw [h_eq]
  exact ProbabilityTheory.Kernel.measurable_klDiv κ η

private lemma measurable_multiInfo_kernel {ι : Type*} [Fintype ι] {γ : Type*}
    [MeasurableSpace γ] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, StandardBorelSpace (α i)]
    (κ : Kernel γ (Π i, α i)) [IsMarkovKernel κ] :
    Measurable fun w ↦ multiInfo (κ w) := by
  have hev : ∀ i : ι, IsMarkovKernel (κ.map (Function.eval i)) :=
    fun i ↦ Kernel.IsMarkovKernel.map κ (measurable_pi_apply i)
  let η : Kernel γ (Π i, α i) := kernelPi' fun i ↦ κ.map (Function.eval i)
  have h_eq : (fun w ↦ multiInfo (κ w)) = fun w ↦ klDiv (κ w) (η w) := by
    funext w
    rw [multiInfo_def, kernelPi_apply']
    simp_rw [Kernel.map_apply _ (measurable_pi_apply _)]
  rw [h_eq]
  exact ProbabilityTheory.Kernel.measurable_klDiv κ η

/-- Multi-information is invariant under reindexing coordinates along an equivalence. -/
theorem multiInfo_map_piCongrLeft {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : Measure (Π i, α i)) [IsProbabilityMeasure μ] (e : κ ≃ ι) :
    multiInfo (μ.map (MeasurableEquiv.piCongrLeft α e).symm) = multiInfo μ := by
  let φ := MeasurableEquiv.piCongrLeft α e
  have hμ : (μ.map φ.symm).map φ = μ := MeasurableEquiv.map_map_symm φ
  have heval : ∀ k : κ, (μ.map φ.symm).map (Function.eval k) = μ.map (Function.eval (e k)) :=
    fun k ↦ by
      conv_rhs => rw [← hμ]
      rw [Measure.map_map (measurable_pi_apply (e k)) φ.measurable]
      congr 1; funext x; exact (MeasurableEquiv.piCongrLeft_apply_apply e x k).symm
  have hpi : (Measure.pi fun k : κ ↦ (μ.map φ.symm).map (Function.eval k)).map φ =
      Measure.pi fun i : ι ↦ μ.map (Function.eval i) := by
    simp_rw [heval]
    exact Measure.pi_map_piCongrLeft e (fun i ↦ μ.map (Function.eval i))
  rw [multiInfo_def, multiInfo_def, ← klDiv_map_measurableEquiv' (μ.map φ.symm) _ φ, hpi, hμ]

private lemma lintegral_condDistrib_comp_equiv {Ω β γ γ' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [MeasurableSpace γ'] (e : γ ≃ᵐ γ')
    {Y : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hW : AEMeasurable W P)
    {f : Measure β → ℝ≥0∞}
    (hf : Measurable fun w' ↦ f (condDistrib Y (e ∘ W) P w')) :
    ∫⁻ w', f (condDistrib Y (e ∘ W) P w') ∂(P.map (e ∘ W)) =
      ∫⁻ w, f (condDistrib Y W P w) ∂(P.map W) := by
  rw [← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hW,
    lintegral_map hf e.measurable]
  refine lintegral_congr_ae ?_
  let κ := condDistrib Y W P
  let κ' := κ.comap e.symm e.symm.measurable
  have h1 : condDistrib Y (e ∘ W) P =ᵐ[P.map (e ∘ W)] κ' := by
    refine condDistrib_ae_eq_of_measure_eq_compProd (e.measurable.comp_aemeasurable hW) hY ?_
    let ep : γ × β ≃ᵐ γ' × β := e.prodCongr (MeasurableEquiv.refl β)
    have hmap : P.map (fun ω ↦ ((e ∘ W) ω, Y ω)) = (P.map (fun ω ↦ (W ω, Y ω))).map ep := by
      rw [AEMeasurable.map_map_of_aemeasurable ep.measurable.aemeasurable (hW.prodMk hY)]
      rfl
    rw [hmap, ← compProd_map_condDistrib hW hY,
      ← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hW]
    ext s hs
    rw [ep.map_apply s, Measure.compProd_apply (ep.measurable hs), Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) e.measurable]
    refine lintegral_congr fun w ↦ ?_
    rw [Kernel.comap_apply, e.symm_apply_apply]
    rfl
  rw [← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hW] at h1
  filter_upwards [ae_of_ae_map e.measurable.aemeasurable h1] with w hw
  rw [hw, Kernel.comap_apply, e.symm_apply_apply]

end MeasurabilityHelpers

section Definitions

variable {Ω α β γ : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ]

/-- Representation of conditional mutual information $I_P(U; V \mid W)$ as the expected
mutual information of the regular conditional distribution `ProbabilityTheory.condDistrib`. -/
theorem condMutualInfoRV_eq_lintegral_condDistrib {U : Ω → α} {V : Ω → β} {W : Ω → γ}
    {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRV U V W P =
      ∫⁻ w, mutualInfo (condDistrib (fun ω ↦ (U ω, V ω)) W P w) ∂(P.map W) := by
  simp_rw [← sampleCondMutualInfo_def]
  exact condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hU hV hW

/-- **Conditional multi-information** (or **conditional total correlation**)
$I_{\mathrm{tot}, P}(Y \mid W)$ of a finite family of random variables $(Y_i)_{i \in \iota}$ given
$W : \Omega \to \gamma$ under a finite measure $P$. -/
noncomputable def condMultiInfoRV {ι : Type*} [Fintype ι] {δ : ι → Type*}
    [∀ i, MeasurableSpace (δ i)] [∀ i, StandardBorelSpace (δ i)] [∀ i, Nonempty (δ i)]
    (Y : Π i, Ω → δ i) (W : Ω → γ) (P : Measure Ω) [IsFiniteMeasure P] : ℝ≥0∞ :=
  ∫⁻ w, multiInfo (condDistrib (fun ω i ↦ Y i ω) W P w) ∂(P.map W)

/-- Definitional unfolding of `condMultiInfoRV`. -/
theorem condMultiInfoRV_def {ι : Type*} [Fintype ι] {δ : ι → Type*}
    [∀ i, MeasurableSpace (δ i)] [∀ i, StandardBorelSpace (δ i)] [∀ i, Nonempty (δ i)]
    (Y : Π i, Ω → δ i) (W : Ω → γ) (P : Measure Ω) [IsFiniteMeasure P] :
    condMultiInfoRV Y W P =
      ∫⁻ w, multiInfo (condDistrib (fun ω i ↦ Y i ω) W P w) ∂(P.map W) := by
  rfl

/-- Conditional mutual information vanishes when the first variable takes values in a
`Subsingleton` type. -/
theorem condMutualInfoRV_of_subsingleton_left [Subsingleton α] (U : Ω → α) (V : Ω → β)
    (W : Ω → γ) (P : Measure Ω) [IsProbabilityMeasure P] :
    condMutualInfoRV U V W P = 0 := by
  rw [condMutualInfoRV_def]
  dsimp only
  have _ : IsFiniteMeasure (P.map fun ω ↦ (W ω, (U ω, V ω))) := Measure.isFiniteMeasure_map _ _
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards with w
  simp only [Pi.zero_apply]
  rw [mutualInfo_eq_zero_iff]
  set ρ := (P.map fun ω ↦ (W ω, (U ω, V ω))).condKernel w
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [Subsingleton.eq_univ_of_nonempty hne, Measure.prod_prod,
      Measure.fst_apply MeasurableSet.univ, Set.preimage_univ, measure_univ, one_mul,
      Measure.snd_apply ht]
    congr 1
    ext ⟨x, y⟩
    simp

/-- Conditional mutual information is invariant under measurable equivalences on the first
variable. -/
theorem condMutualInfoRV_comp_equiv_left' {α' : Type*} [MeasurableSpace α']
    [StandardBorelSpace α'] [Nonempty α'] (e : α ≃ᵐ α')
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRV (e ∘ U) V W P = condMutualInfoRV U V W P :=
  condMutualInfoRV_comp_equiv e (MeasurableEquiv.refl β) hU hV hW

/-- Conditional mutual information is invariant under measurable equivalences on the second
variable. -/
theorem condMutualInfoRV_comp_equiv_right' {β' : Type*} [MeasurableSpace β']
    [StandardBorelSpace β'] [Nonempty β'] (e : β ≃ᵐ β')
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRV U (e ∘ V) W P = condMutualInfoRV U V W P :=
  condMutualInfoRV_comp_equiv (MeasurableEquiv.refl α) e hU hV hW

/-- Conditional mutual information is invariant under measurable equivalences on the conditioning
variable. -/
theorem condMutualInfoRV_comp_equiv_cond {γ' : Type*} [MeasurableSpace γ']
    (e : γ ≃ᵐ γ')
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRV U V (e ∘ W) P = condMutualInfoRV U V W P :=
  condMutualInfoRV_comp_cond_equiv e hU hV hW

/-- Conditional multi-information is invariant under measurable equivalences on the conditioning
variable. -/
theorem condMultiInfoRV_comp_equiv_cond {ι : Type*} [Fintype ι] {δ : ι → Type*}
    [∀ i, MeasurableSpace (δ i)] [∀ i, StandardBorelSpace (δ i)] [∀ i, Nonempty (δ i)]
    {γ' : Type*} [MeasurableSpace γ'] (e : γ ≃ᵐ γ')
    {Y : Π i, Ω → δ i} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ i, AEMeasurable (Y i) P) (hW : AEMeasurable W P) :
    condMultiInfoRV Y (e ∘ W) P = condMultiInfoRV Y W P :=
  lintegral_condDistrib_comp_equiv e (AEMeasurable.of_eval hY) hW (measurable_multiInfo_kernel _)

/-- Conditional mutual information vanishes when the first variable is a measurable function of the
conditioning variable. -/
@[simp]
theorem condMutualInfoRV_comp_self_left [StandardBorelSpace Ω]
    {f : γ → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hf : Measurable f) (hV : Measurable V) (hW : Measurable W) :
    condMutualInfoRV (f ∘ W) V W P = 0 :=
  (condMutualInfoRV_eq_zero_iff_condIndepFun (hf.comp hW) hV hW).2
    ((condIndepFun_self_left hV hW).comp hf measurable_id)

/-- Conditional mutual information vanishes when the second variable is a measurable function of
the conditioning variable. -/
@[simp]
theorem condMutualInfoRV_comp_self_right [StandardBorelSpace Ω]
    {U : Ω → α} {g : γ → β} {W : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : Measurable U) (hg : Measurable g) (hW : Measurable W) :
    condMutualInfoRV U (g ∘ W) W P = 0 :=
  (condMutualInfoRV_eq_zero_iff_condIndepFun hU (hg.comp hW) hW).2
    ((condIndepFun_self_right hU hW).comp measurable_id hg)

/-- Conditional multi-information $I_{\mathrm{tot}, P}(Y \mid W)$ vanishes if and only if the
joint conditional law of $(Y_i)_{i \in \iota}$ given $W$ agrees almost everywhere with the
product of the individual conditional laws. -/
theorem condMultiInfoRV_eq_zero_iff_condDistrib {ι : Type*} [Fintype ι] {δ : ι → Type*}
    [∀ i, MeasurableSpace (δ i)] [∀ i, StandardBorelSpace (δ i)] [∀ i, Nonempty (δ i)]
    {Y : Π i, Ω → δ i} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ i, AEMeasurable (Y i) P) (hW : AEMeasurable W P) :
    condMultiInfoRV Y W P = 0 ↔
      condDistrib (fun ω i ↦ Y i ω) W P =ᵐ[P.map W] kernelPi' (fun i ↦ condDistrib (Y i) W P) := by
  rw [condMultiInfoRV_def, lintegral_eq_zero_iff (measurable_multiInfo_kernel _)]
  have heval : ∀ i : ι, (condDistrib (fun ω j ↦ Y j ω) W P).map (Function.eval i) =ᵐ[P.map W]
      condDistrib (Y i) W P := fun i ↦ by
    have hcomp : Y i = Function.eval i ∘ fun ω j ↦ Y j ω := rfl
    conv_rhs => rw [hcomp]
    exact (condDistrib_comp hW (AEMeasurable.of_eval hY) (measurable_pi_apply i)).symm
  have hall : ∀ᵐ w ∂(P.map W), ∀ i : ι,
      (condDistrib (fun ω j ↦ Y j ω) W P w).map (Function.eval i) = condDistrib (Y i) W P w := by
    rw [ae_all_iff]
    intro i
    filter_upwards [heval i] with w hw
    rw [← Kernel.map_apply _ (measurable_pi_apply i), hw]
  constructor
  · intro h
    filter_upwards [h, hall] with w hw hwi
    simp only [Pi.zero_apply] at hw
    rw [multiInfo_eq_zero_iff] at hw
    rw [hw, kernelPi_apply']
    exact congr_arg Measure.pi (funext hwi)
  · intro h
    filter_upwards [h, hall] with w hw hwi
    simp only [Pi.zero_apply]
    rw [multiInfo_eq_zero_iff]
    conv_lhs => rw [hw, kernelPi_apply']
    exact congr_arg Measure.pi (funext fun i ↦ (hwi i).symm)

/-- Conditional multi-information $I_{\mathrm{tot}, P}(Y \mid W)$ vanishes if and only if the
family $(Y_i)_{i \in \iota}$ is conditionally mutually independent given $W$. -/
theorem condMultiInfoRV_eq_zero_iff_iCondIndepFun [StandardBorelSpace Ω]
    {ι : Type*} [Fintype ι] {δ : ι → Type*}
    [∀ i, MeasurableSpace (δ i)] [∀ i, StandardBorelSpace (δ i)] [∀ i, Nonempty (δ i)]
    {Y : Π i, Ω → δ i} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ i, Measurable (Y i)) (hW : Measurable W) :
    condMultiInfoRV Y W P = 0 ↔
      iCondIndepFun (MeasurableSpace.comap W inferInstance) hW.comap_le Y P := by
  classical
  let Yall : Ω → Π i, δ i := fun ω i ↦ Y i ω
  have hYall : Measurable Yall := measurable_pi_iff.2 hY
  rw [condMultiInfoRV_eq_zero_iff_condDistrib (fun i ↦ (hY i).aemeasurable) hW.aemeasurable,
    condDistrib_ae_eq_iff_measure_eq_compProd hW.aemeasurable hYall.aemeasurable]
  change P.map (fun ω ↦ (W ω, Yall ω)) = P.map W ⊗ₘ kernelPi' (fun i ↦ condDistrib (Y i) W P) ↔
    Kernel.iIndepFun Y (condExpKernel P (MeasurableSpace.comap W inferInstance))
      (P.trim hW.comap_le)
  rw [ProbabilityTheory.Kernel.iIndepFun_iff_measure_inter_preimage_eq_mul
    (fun i ↦ inferInstance) Y]
  have hrect : ∀ (T : Set γ) (A : ∀ i, Set (δ i)), MeasurableSet T → (∀ i, MeasurableSet (A i)) →
      (P.map W ⊗ₘ kernelPi' (fun i ↦ condDistrib (Y i) W P)) (T ×ˢ Set.univ.pi A) =
        ∫⁻ ω in W ⁻¹' T, (∏ i : ι, condExpKernel P (MeasurableSpace.comap W inferInstance) ω
          (Y i ⁻¹' A i)) ∂P := by
    intro T A hT hA
    rw [Measure.compProd_apply (hT.prod (MeasurableSet.pi countable_univ fun i _ ↦ hA i)),
      lintegral_map (Kernel.measurable_kernel_prodMk_left
        (hT.prod (MeasurableSet.pi countable_univ fun i _ ↦ hA i))) hW,
      ← lintegral_indicator (hW hT)]
    refine lintegral_congr_ae ?_
    have hae : ∀ᵐ ω ∂P, ∀ i : ι,
        condDistrib (Y i) W P (W ω) (A i) =
          condExpKernel P (MeasurableSpace.comap W inferInstance) ω (Y i ⁻¹' A i) := by
      rw [ae_all_iff]
      intro i
      filter_upwards [condDistrib_apply_ae_eq_condExpKernel_map (hY i) hW (hA i)] with ω hω
      rw [hω, Kernel.map_apply' _ (hY i) _ (hA i)]
    filter_upwards [hae] with ω hω
    by_cases hmem : ω ∈ W ⁻¹' T
    · have hpre : Prod.mk (W ω) ⁻¹' (T ×ˢ Set.univ.pi A) = Set.univ.pi A := by
        ext x; simp [Set.mem_preimage.mp hmem]
      rw [Set.indicator_of_mem hmem, hpre, kernelPi_apply', Measure.pi_pi]
      exact Finset.prod_congr rfl fun i _ ↦ hω i
    · have hWT : W ω ∉ T := fun h ↦ hmem h
      have hpre : Prod.mk (W ω) ⁻¹' (T ×ˢ Set.univ.pi A) = ∅ := by
        ext x; simp [hWT]
      rw [Set.indicator_of_notMem hmem, hpre, measure_empty]
  constructor
  · intro hmap S sets hsets
    let A : ∀ i, Set (δ i) := fun i ↦ if _hi : i ∈ S then sets i else Set.univ
    have hA : ∀ i, MeasurableSet (A i) := fun i ↦ by
      dsimp only [A]; split_ifs with hi
      · exact hsets i hi
      · exact MeasurableSet.univ
    have hpre : (⋂ i ∈ S, Y i ⁻¹' sets i) = Yall ⁻¹' (Set.univ.pi A) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        Yall, A]
      constructor
      · intro h i
        split_ifs with hi
        · exact h i hi
        · trivial
      · intro h i hi
        have := h i
        rwa [dite_eq_left hi] at this
    have hprod : ∀ ω : Ω,
        (∏ i : ι, condExpKernel P (MeasurableSpace.comap W inferInstance) ω (Y i ⁻¹' A i)) =
          ∏ i ∈ S, condExpKernel P (MeasurableSpace.comap W inferInstance) ω (Y i ⁻¹' sets i) := by
      intro ω
      rw [← Finset.prod_subset (Finset.subset_univ S)]
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        dsimp only [A]
        rw [dite_eq_left hi]
      · intro i _ hi
        have h1 : Y i ⁻¹' A i = Set.univ := by
          dsimp only [A]
          rw [dite_eq_right hi]
          rfl
        rw [h1, measure_univ]
    have hm1 : Measurable[MeasurableSpace.comap W inferInstance] fun ω ↦
        condExpKernel P (MeasurableSpace.comap W inferInstance) ω (⋂ i ∈ S, Y i ⁻¹' sets i) :=
      measurable_condExpKernel (MeasurableSet.biInter (Finset.countable_toSet S)
        fun i hi ↦ hY i (hsets i hi))
    have hm2 : Measurable[MeasurableSpace.comap W inferInstance] fun ω ↦
        ∏ i ∈ S, condExpKernel P (MeasurableSpace.comap W inferInstance) ω (Y i ⁻¹' sets i) :=
      Finset.measurable_prod S fun i hi ↦ measurable_condExpKernel (hY i (hsets i hi))
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (μ := P.trim hW.comap_le)
      hm1 hm2 ?_
    rintro _ ⟨T, hT, rfl⟩ _
    rw [setLIntegral_trim hW.comap_le hm1 ⟨T, hT, rfl⟩,
      setLIntegral_trim hW.comap_le hm2 ⟨T, hT, rfl⟩]
    simp_rw [← hprod]
    have hpre_prod : (fun ω ↦ (W ω, Yall ω)) ⁻¹' (T ×ˢ Set.univ.pi A) =
        W ⁻¹' T ∩ Yall ⁻¹' Set.univ.pi A := rfl
    rw [← hrect T A hT hA, ← hmap, Measure.map_apply (hW.prodMk hYall)
      (hT.prod (MeasurableSet.pi countable_univ fun i _ ↦ hA i)), hpre_prod, ← hpre]
    have hae_eq : ∀ᵐ ω ∂P,
        condExpKernel P (MeasurableSpace.comap W inferInstance) ω (Yall ⁻¹' Set.univ.pi A) =
          condDistrib Yall W P (W ω) (Set.univ.pi A) := by
      filter_upwards [condDistrib_apply_ae_eq_condExpKernel_map hYall hW
        (MeasurableSet.pi countable_univ fun i _ ↦ hA i)] with ω hω
      rw [hω, Kernel.map_apply' _ hYall _ (MeasurableSet.pi countable_univ fun i _ ↦ hA i)]
    have hae_rest : ∀ᵐ ω ∂P.restrict (W ⁻¹' T),
        condExpKernel P (MeasurableSpace.comap W inferInstance) ω (Yall ⁻¹' Set.univ.pi A) =
          condDistrib Yall W P (W ω) (Set.univ.pi A) :=
      ae_restrict_of_ae hae_eq
    simp_rw [hpre]
    rw [lintegral_congr_ae hae_rest,
      setLIntegral_preimage_condDistrib hW hYall.aemeasurable
        (MeasurableSet.pi countable_univ fun i _ ↦ hA i) hT]
  · intro hind
    let Cγ : Set (Set γ) := {T : Set γ | MeasurableSet T}
    let Cδ : Set (Set (Π i, δ i)) :=
      Set.univ.pi '' Set.univ.pi fun _ ↦ {s | MeasurableSet s}
    have hspan : (P.map (fun ω ↦ (W ω, Yall ω))).FiniteSpanningSetsIn (image2 (· ×ˢ ·) Cγ Cδ) := by
      refine ⟨fun _ ↦ Set.univ, fun _ ↦ ⟨Set.univ, MeasurableSet.univ, Set.univ, ?_,
        Set.univ_prod_univ⟩, fun _ ↦ measure_lt_top _ _, iUnion_const _⟩
      exact ⟨fun _ ↦ Set.univ, fun _ _ ↦ MeasurableSet.univ, by ext x; simp⟩
    refine hspan.ext
      (generateFrom_eq_prod MeasurableSpace.generateFrom_measurableSet generateFrom_pi
        ⟨fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ, iUnion_const _⟩
        ⟨fun _ ↦ Set.univ, fun _ ↦ ⟨fun _ ↦ Set.univ, fun _ _ ↦ MeasurableSet.univ,
          by ext x; simp⟩, iUnion_const _⟩).symm
      (MeasurableSpace.isPiSystem_measurableSet.prod isPiSystem_pi) ?_
    rintro _ ⟨T, hT, _, ⟨A, hA_mem, rfl⟩, rfl⟩
    have hA : ∀ i, MeasurableSet (A i) := fun i ↦ hA_mem i trivial
    have hpre_prod : (fun ω ↦ (W ω, Yall ω)) ⁻¹' (T ×ˢ Set.univ.pi A) =
        W ⁻¹' T ∩ Yall ⁻¹' Set.univ.pi A := rfl
    rw [hrect T A hT hA, Measure.map_apply (hW.prodMk hYall)
      (hT.prod (MeasurableSet.pi countable_univ fun i _ ↦ hA i)), hpre_prod]
    have hae_ind := ae_of_ae_trim hW.comap_le (hind Finset.univ (sets := A) fun i _ ↦ hA i)
    have hae_eval : ∀ᵐ ω ∂P,
        condExpKernel P (MeasurableSpace.comap W inferInstance) ω (Yall ⁻¹' Set.univ.pi A) =
          condDistrib Yall W P (W ω) (Set.univ.pi A) := by
      filter_upwards [condDistrib_apply_ae_eq_condExpKernel_map hYall hW
        (MeasurableSet.pi countable_univ fun i _ ↦ hA i)] with ω hω
      rw [hω, Kernel.map_apply' _ hYall _ (MeasurableSet.pi countable_univ fun i _ ↦ hA i)]
    have hpre : (⋂ i ∈ (Finset.univ : Finset ι), Y i ⁻¹' A i) = Yall ⁻¹' Set.univ.pi A := by
      ext ω; simp [Yall]
    rw [← setLIntegral_preimage_condDistrib hW hYall.aemeasurable
      (MeasurableSet.pi countable_univ fun i _ ↦ hA i) hT]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hae_ind, hae_eval] with ω h1 h2
    rw [← h2, ← hpre, h1]

end Definitions

section ChainRuleAndDPI

variable {Ω α β γ δ : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ]
  [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]

/-- Representation of mutual information $I_P(W; V)$ as expected conditional-to-marginal
relative entropy $\mathbb{E}_{w \sim P_W}[D(P_{V \mid W=w} \Vert P_V)]$. -/
theorem mutualInfoRV_eq_lintegral_klDiv_condDistrib' {V : Ω → β} {W : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    mutualInfoRV W V P = ∫⁻ w, klDiv (condDistrib V W P w) (P.map V) ∂(P.map W) := by
  have h1 : P.map (fun ω ↦ (W ω, V ω)) = P.map W ⊗ₘ condDistrib V W P :=
    (compProd_map_condDistrib hW hV).symm
  have h2 : (P.map W).prod (P.map V) = P.map W ⊗ₘ Kernel.const γ (P.map V) :=
    Measure.compProd_const.symm
  rw [mutualInfoRV_def, mutualInfo_def, Measure.fst_map_prodMk₀ hW hV,
    Measure.snd_map_prodMk₀ hW hV, h1, h2, TauCeti.klDiv_compProd_right]
  simp_rw [Kernel.const_apply]

/-- **Unconditional chain rule for mutual information** in $\mathbb{R}_{\ge 0}^\infty$:
$I_P((U, W); V) = I_P(W; V) + I_P(U; V \mid W)$ without any finiteness hypotheses. -/
theorem mutualInfoRV_prod_left {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    mutualInfoRV (fun ω ↦ (U ω, W ω)) V P =
      mutualInfoRV W V P + condMutualInfoRV U V W P :=
  mutualInfoRV_prod_left_eq_add hU hV hW

/-- Symmetric unconditional chain rule conditioning on `W` in the second argument. -/
theorem mutualInfoRV_prod_right {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    mutualInfoRV U (fun ω ↦ (V ω, W ω)) P =
      mutualInfoRV U W P + condMutualInfoRV U V W P :=
  mutualInfoRV_prod_right_eq_add hU hV hW

/-- Conditional mutual information never exceeds joint unconditional mutual information:
$I_P(U; V \mid W) \le I_P((U, W); V)$. -/
theorem condMutualInfoRV_le_mutualInfoRV_prod {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    condMutualInfoRV U V W P ≤ mutualInfoRV (fun ω ↦ (U ω, W ω)) V P := by
  rw [mutualInfoRV_prod_left hU hV hW]
  exact le_add_self

/-- Disintegration of the joint conditional distribution `condDistrib (fun ω ↦ (Z ω, A ω)) W P`
into `condDistrib Z W P` composed with `condDistrib A (fun ω ↦ (W ω, Z ω)) P`. -/
lemma condDistrib_prod_ae_eq_compProd {A : Ω → α} {Z : Ω → δ} {W : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hA : AEMeasurable A P) (hZ : AEMeasurable Z P)
    (hW : AEMeasurable W P) :
    condDistrib (fun ω ↦ (Z ω, A ω)) W P =ᵐ[P.map W]
      condDistrib Z W P ⊗ₖ condDistrib A (fun ω ↦ (W ω, Z ω)) P := by
  refine condDistrib_ae_eq_of_measure_eq_compProd hW (hZ.prodMk hA) ?_
  have hassoc := Measure.compProd_assoc (μ := P.map W) (κ := condDistrib Z W P)
    (η := condDistrib A (fun ω ↦ (W ω, Z ω)) P)
  rw [compProd_map_condDistrib hW hZ, compProd_map_condDistrib (hW.prodMk hZ) hA] at hassoc
  have hmap := congrArg (Measure.map MeasurableEquiv.prodAssoc) hassoc
  rw [MeasurableEquiv.map_map_symm] at hmap
  rw [hmap, AEMeasurable.map_map_of_aemeasurable MeasurableEquiv.prodAssoc.measurable.aemeasurable
    ((hW.prodMk hZ).prodMk hA)]
  rfl

/-- Symmetric conditional chain rule conditioning on `Z` in the second argument. -/
theorem condMutualInfoRV_prod_right' {U : Ω → α} {V : Ω → β} {Z : Ω → δ} {W : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hZ : AEMeasurable Z P)
    (hW : AEMeasurable W P) :
    condMutualInfoRV U (fun ω ↦ (V ω, Z ω)) W P =
      condMutualInfoRV U Z W P + condMutualInfoRV U V (fun ω ↦ (Z ω, W ω)) P := by
  have hswap : (fun ω ↦ (V ω, Z ω)) = MeasurableEquiv.prodComm ∘ (fun ω ↦ (Z ω, V ω)) := rfl
  rw [hswap, condMutualInfoRV_comp_equiv_right' MeasurableEquiv.prodComm hU (hZ.prodMk hV) hW]
  exact condMutualInfoRV_prod_right_eq_add hU hZ hV hW

/-- **Conditional chain rule for mutual information** in $\mathbb{R}_{\ge 0}^\infty$:
$I_P((U, Z); V \mid W) = I_P(Z; V \mid W) + I_P(U; V \mid (Z, W))$ without any finiteness
hypotheses. -/
theorem condMutualInfoRV_prod_left' {U : Ω → α} {Z : Ω → δ} {V : Ω → β} {W : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hZ : AEMeasurable Z P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    condMutualInfoRV (fun ω ↦ (U ω, Z ω)) V W P =
      condMutualInfoRV Z V W P + condMutualInfoRV U V (fun ω ↦ (Z ω, W ω)) P := by
  rw [condMutualInfoRV_comm (hU.prodMk hZ) hV hW, condMutualInfoRV_prod_right' hV hU hZ hW,
    condMutualInfoRV_comm hV hZ hW, condMutualInfoRV_comm hV hU (hZ.prodMk hW)]

omit [StandardBorelSpace δ] [Nonempty δ] in
/-- Approximate Markov subadditivity for mutual information:
$I_P(U; V) \le I_P(U; Z) + I_P(U; V \mid Z)$. -/
theorem mutualInfoRV_le_add_condMutualInfoRV {U : Ω → α} {V : Ω → β} {Z : Ω → δ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hZ : AEMeasurable Z P) :
    mutualInfoRV U V P ≤ mutualInfoRV U Z P + condMutualInfoRV U V Z P := by
  rw [← mutualInfoRV_prod_right hU hV hZ]
  have hcomp : V = Prod.fst ∘ fun ω ↦ (V ω, Z ω) := rfl
  have hid : U = id ∘ U := rfl
  conv_lhs => rw [hid, hcomp]
  exact mutualInfoRV_comp_le hU (hV.prodMk hZ) measurable_id measurable_fst

omit [StandardBorelSpace δ] [Nonempty δ] in
/-- **Data processing inequality from conditional independence** (Markov chain $U - Z - V$):
if $U \perp V \mid Z$, then $I_P(U; V) \le I_P(U; Z)$. -/
theorem mutualInfoRV_le_of_condIndepFun' [StandardBorelSpace Ω] {U : Ω → α} {V : Ω → β}
    {Z : Ω → δ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hV : Measurable V) (hZ : Measurable Z)
    (hind : U ⟂ᵢ[Z, hZ; P] V) :
    mutualInfoRV U V P ≤ mutualInfoRV U Z P := by
  have h0 : condMutualInfoRV U V Z P = 0 :=
    (condMutualInfoRV_eq_zero_iff_condIndepFun hU hV hZ).2 hind
  simpa [h0] using mutualInfoRV_le_add_condMutualInfoRV (P := P) hU.aemeasurable hV.aemeasurable
    hZ.aemeasurable

/-- Conditional approximate Markov subadditivity:
$I_P(U; V \mid W) \le I_P(U; Z \mid W) + I_P(U; V \mid (Z, W))$. -/
theorem condMutualInfoRV_le_add_condMutualInfoRV {U : Ω → α} {V : Ω → β} {Z : Ω → δ} {W : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hZ : AEMeasurable Z P)
    (hW : AEMeasurable W P) :
    condMutualInfoRV U V W P ≤
      condMutualInfoRV U Z W P + condMutualInfoRV U V (fun ω ↦ (Z ω, W ω)) P := by
  rw [← condMutualInfoRV_prod_right' hU hV hZ hW]
  have hcomp : V = Prod.fst ∘ fun ω ↦ (V ω, Z ω) := rfl
  have hid : U = id ∘ U := rfl
  conv_lhs => rw [hid, hcomp]
  exact condMutualInfoRV_comp_le hU (hV.prodMk hZ) hW measurable_id measurable_fst

/-- **Conditional data processing inequality from conditional independence** (conditional
Markov chain $U - Z - V \mid W$): if $U \perp V \mid (Z, W)$, then
$I_P(U; V \mid W) \le I_P(U; Z \mid W)$. -/
theorem condMutualInfoRV_le_of_condIndepFun [StandardBorelSpace Ω] {U : Ω → α} {V : Ω → β}
    {Z : Ω → δ} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hV : Measurable V) (hZ : Measurable Z) (hW : Measurable W)
    (hind : U ⟂ᵢ[fun ω ↦ (Z ω, W ω), hZ.prodMk hW; P] V) :
    condMutualInfoRV U V W P ≤ condMutualInfoRV U Z W P := by
  have h0 : condMutualInfoRV U V (fun ω ↦ (Z ω, W ω)) P = 0 :=
    (condMutualInfoRV_eq_zero_iff_condIndepFun hU hV (hZ.prodMk hW)).2 hind
  simpa [h0] using condMutualInfoRV_le_add_condMutualInfoRV (P := P) hU.aemeasurable hV.aemeasurable
    hZ.aemeasurable hW.aemeasurable

end ChainRuleAndDPI

section CapacityRedundancyAndGrouping

variable {Ω α γ : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace γ]

/-- **General measure-theoretic Capacity–Redundancy identity** in $\mathbb{R}_{\ge 0}^\infty$:
for any random variable $Z$ and finite family $(Y_i)_{i \in \iota}$,
$$\sum_{i \in \iota} I_P(Z; Y_i) + I_{\mathrm{tot}, P}(Y \mid Z) =
  I_P(Z; Y) + I_{\mathrm{tot}, P}(Y).$$ -/
theorem sum_mutualInfoRV_add_condMultiInfoRV {ι : Type*} [Fintype ι] {δ : ι → Type*}
    [∀ i, MeasurableSpace (δ i)] [∀ i, StandardBorelSpace (δ i)] [∀ i, Nonempty (δ i)]
    {Z : Ω → γ} {Y : Π i, Ω → δ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : ∀ i, AEMeasurable (Y i) P) :
    (∑ i : ι, mutualInfoRV Z (Y i) P) + condMultiInfoRV Y Z P =
      mutualInfoRV Z (fun ω i ↦ Y i ω) P + multiInfo (P.map fun ω i ↦ Y i ω) := by
  let Yall : Ω → Π i, δ i := fun ω i ↦ Y i ω
  have hYall : AEMeasurable Yall P := AEMeasurable.of_eval hY
  let ρ : Measure (γ × Π i, δ i) := P.map (fun ω ↦ (Z ω, Yall ω))
  let ν : Π i : ι, Measure (δ i) := fun i ↦ P.map (Y i)
  have hρ_fst : ρ.fst = P.map Z := Measure.fst_map_prodMk₀ hZ hYall
  have hρ_snd : ρ.snd = P.map Yall := Measure.snd_map_prodMk₀ hZ hYall
  have hYall_eval : ∀ i : ι, (P.map Yall).map (Function.eval i) = ν i := fun i ↦ by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hYall]
    rfl
  have hway1 : klDiv ρ ((P.map Z).prod (Measure.pi ν)) =
      mutualInfoRV Z Yall P + multiInfo (P.map Yall) := by
    rw [← hρ_fst, klDiv_fst_prod_eq_mutualInfo_add ρ (Measure.pi ν), hρ_snd,
      ← mutualInfoRV_def, multiInfo_def]
    simp_rw [hYall_eval]
  have hρ_comp : ρ = P.map Z ⊗ₘ condDistrib Yall Z P :=
    (compProd_map_condDistrib hZ hYall).symm
  have hprod_comp : (P.map Z).prod (Measure.pi ν) =
      P.map Z ⊗ₘ Kernel.const γ (Measure.pi ν) :=
    Measure.compProd_const.symm
  have : ∀ i : ι, IsMarkovKernel ((condDistrib Yall Z P).map (Function.eval i)) :=
    fun i ↦ Kernel.IsMarkovKernel.map _ (measurable_pi_apply i)
  have hm_eval : ∀ i : ι,
      Measurable fun z ↦ klDiv ((condDistrib Yall Z P z).map (Function.eval i)) (ν i) :=
    fun i ↦ by
      have heq : (fun z ↦ klDiv ((condDistrib Yall Z P z).map (Function.eval i)) (ν i)) =
          fun z ↦ klDiv (((condDistrib Yall Z P).map (Function.eval i)) z)
            (Kernel.const γ (ν i) z) := by
        funext z
        rw [Kernel.map_apply _ (measurable_pi_apply i), Kernel.const_apply]
      rw [heq]
      exact ProbabilityTheory.Kernel.measurable_klDiv _ _
  have hterm_i : ∀ i : ι,
      (∫⁻ z, klDiv ((condDistrib Yall Z P z).map (Function.eval i)) (ν i) ∂(P.map Z)) =
        mutualInfoRV Z (Y i) P := fun i ↦ by
    rw [mutualInfoRV_eq_lintegral_klDiv_condDistrib' (hY i) hZ]
    refine lintegral_congr_ae ?_
    have hcomp : Y i = Function.eval i ∘ Yall := rfl
    have hae : (condDistrib Yall Z P).map (Function.eval i) =ᵐ[P.map Z]
        condDistrib (Y i) Z P := by
      conv_rhs => rw [hcomp]
      exact (condDistrib_comp hZ hYall (measurable_pi_apply i)).symm
    filter_upwards [hae] with z hz
    rw [← hz, Kernel.map_apply _ (measurable_pi_apply i)]
  have hway2 : klDiv ρ ((P.map Z).prod (Measure.pi ν)) =
      (∑ i : ι, mutualInfoRV Z (Y i) P) + condMultiInfoRV Y Z P := by
    rw [hρ_comp, hprod_comp, TauCeti.klDiv_compProd_right]
    simp_rw [Kernel.const_apply]
    have hinner : ∀ z : γ,
        klDiv (condDistrib Yall Z P z) (Measure.pi ν) =
          multiInfo (condDistrib Yall Z P z) +
            ∑ i : ι, klDiv ((condDistrib Yall Z P z).map (Function.eval i)) (ν i) :=
      fun z ↦ klDiv_pi_eq_multiInfo_add_sum (condDistrib Yall Z P z) ν
    simp_rw [hinner]
    rw [lintegral_add_left (measurable_multiInfo_kernel _),
      lintegral_finsetSum Finset.univ (fun i _ ↦ hm_eval i), add_comm]
    simp_rw [hterm_i]
    rfl
  exact hway2.symm.trans hway1

/-- **Conditional Capacity–Redundancy identity** in $\mathbb{R}_{\ge 0}^\infty$:
for any random variables $Z, W$ and finite family $(Y_i)_{i \in \iota}$,
$$\sum_{i \in \iota} I_P(Z; Y_i \mid W) + I_{\mathrm{tot}, P}(Y \mid (Z, W)) =
  I_P(Z; Y \mid W) + I_{\mathrm{tot}, P}(Y \mid W).$$ -/
theorem sum_condMutualInfoRV_add_condMultiInfoRV {ι : Type*} [Fintype ι] {δ : ι → Type*}
    [∀ i, MeasurableSpace (δ i)] [∀ i, StandardBorelSpace (δ i)] [∀ i, Nonempty (δ i)]
    {Z : Ω → α} {Y : Π i, Ω → δ i} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : ∀ i, AEMeasurable (Y i) P) (hW : AEMeasurable W P) :
    (∑ i : ι, condMutualInfoRV Z (Y i) W P) + condMultiInfoRV Y (fun ω ↦ (Z ω, W ω)) P =
      condMutualInfoRV Z (fun ω i ↦ Y i ω) W P + condMultiInfoRV Y W P := by
  let Yall : Ω → Π i, δ i := fun ω i ↦ Y i ω
  have hYall : AEMeasurable Yall P := AEMeasurable.of_eval hY
  let κ := condDistrib (fun ω ↦ (Z ω, Yall ω)) W P
  let η := condDistrib Yall (fun ω ↦ (W ω, Z ω)) P
  let ηw : γ → Kernel α (Π i, δ i) := fun w ↦ η.comap (Prod.mk w) (by fun_prop)
  have hcomp_w : ∀ w : γ, (condDistrib Z W P ⊗ₖ η) w = (condDistrib Z W P w) ⊗ₘ ηw w :=
    fun w ↦ by
      ext s hs
      rw [Kernel.compProd_apply hs, Measure.compProd_apply hs]
      rfl
  have hdis := condDistrib_prod_ae_eq_compProd hYall hZ hW
  have hsnd_ae : κ.map Prod.snd =ᵐ[P.map W] condDistrib Yall W P := by
    have hcomp : Yall = Prod.snd ∘ fun ω ↦ (Z ω, Yall ω) := rfl
    conv_rhs => rw [hcomp]
    exact (condDistrib_comp hW (hZ.prodMk hYall) measurable_snd).symm
  have hproj_ae : ∀ i : ι,
      κ.map (fun x : α × (Π j, δ j) ↦ (x.1, x.2 i)) =ᵐ[P.map W]
        condDistrib (fun ω ↦ (Z ω, Y i ω)) W P := fun i ↦ by
    have hcomp : (fun ω ↦ (Z ω, Y i ω)) =
        (fun x : α × (Π j, δ j) ↦ (x.1, x.2 i)) ∘ fun ω ↦ (Z ω, Yall ω) := rfl
    conv_rhs => rw [hcomp]
    exact (condDistrib_comp hW (hZ.prodMk hYall) (by fun_prop)).symm
  have hall_proj : ∀ᵐ w ∂(P.map W), ∀ i : ι,
      (κ w).map (fun x : α × (Π j, δ j) ↦ (x.1, x.2 i)) =
        condDistrib (fun ω ↦ (Z ω, Y i ω)) W P w := by
    rw [ae_all_iff]
    intro i
    filter_upwards [hproj_ae i] with w hw
    rw [← Kernel.map_apply _ (by fun_prop), hw]
  have hfiber : ∀ᵐ w ∂(P.map W),
      (∑ i : ι, mutualInfo (condDistrib (fun ω ↦ (Z ω, Y i ω)) W P w)) +
          (∫⁻ z, multiInfo (η (w, z)) ∂(condDistrib Z W P w)) =
        mutualInfo (κ w) + multiInfo (condDistrib Yall W P w) := by
    filter_upwards [hdis, hsnd_ae, hall_proj] with w hw_dis hw_snd hw_proj
    have hcr := sum_mutualInfoRV_add_condMultiInfoRV (P := κ w)
      (Z := Prod.fst) (Y := fun i (x : α × Π j, δ j) ↦ x.2 i)
      measurable_fst.aemeasurable (fun i ↦ (measurable_pi_apply i).comp measurable_snd
        |>.aemeasurable)
    have hterm_i : ∀ i : ι,
        mutualInfoRV Prod.fst (fun x : α × Π j, δ j ↦ x.2 i) (κ w) =
          mutualInfo (condDistrib (fun ω ↦ (Z ω, Y i ω)) W P w) := fun i ↦ by
      rw [mutualInfoRV_def]
      exact congrArg mutualInfo (hw_proj i)
    have hterm_cmi : condMultiInfoRV (fun i (x : α × Π j, δ j) ↦ x.2 i) Prod.fst (κ w) =
        ∫⁻ z, multiInfo (η (w, z)) ∂(condDistrib Z W P w) := by
      have hκw : κ w = (condDistrib Z W P w) ⊗ₘ ηw w := by
        rw [← hcomp_w w]
        exact hw_dis
      have hfst_eq : (κ w).map Prod.fst = condDistrib Z W P w := by
        rw [hκw]
        exact Measure.fst_compProd (condDistrib Z W P w) (ηw w)
      have hcd_eq : condDistrib Prod.snd Prod.fst (κ w) =ᵐ[condDistrib Z W P w] ηw w := by
        rw [← hfst_eq]
        refine condDistrib_ae_eq_of_measure_eq_compProd measurable_fst.aemeasurable
          measurable_snd.aemeasurable ?_
        have hid : (fun x : α × (Π i, δ i) ↦ (x.1, x.2)) = id := rfl
        rw [hfst_eq, hid, Measure.map_id, hκw]
      rw [condMultiInfoRV_def]
      change ∫⁻ z, multiInfo (condDistrib Prod.snd Prod.fst (κ w) z) ∂((κ w).map Prod.fst) = _
      rw [hfst_eq]
      refine lintegral_congr_ae ?_
      filter_upwards [hcd_eq] with z hz
      rw [hz, Kernel.comap_apply]
    have hterm_mi : mutualInfoRV Prod.fst (fun (x : α × Π j, δ j) (i : ι) ↦ x.2 i) (κ w) =
        mutualInfo (κ w) := by
      rw [mutualInfoRV_def]
      change mutualInfo ((κ w).map id) = _
      rw [Measure.map_id]
    have hterm_tc : multiInfo ((κ w).map fun (x : α × Π j, δ j) (i : ι) ↦ x.2 i) =
        multiInfo (condDistrib Yall W P w) := by
      change multiInfo ((κ w).map Prod.snd) = _
      rw [← Kernel.map_apply _ measurable_snd, hw_snd]
    simp_rw [hterm_i] at hcr
    rw [hterm_cmi, hterm_mi, hterm_tc] at hcr
    exact hcr
  have hm_mi : ∀ i : ι,
      Measurable fun w ↦ mutualInfo (condDistrib (fun ω ↦ (Z ω, Y i ω)) W P w) :=
    fun i ↦ measurable_mutualInfo_kernel _
  have hm_int : Measurable fun w ↦ ∫⁻ z, multiInfo (η (w, z)) ∂(condDistrib Z W P w) :=
    Measurable.lintegral_kernel_prod_right (measurable_multiInfo_kernel η)
  have hcond_tc : condMultiInfoRV Y (fun ω ↦ (Z ω, W ω)) P =
      ∫⁻ w, ∫⁻ z, multiInfo (η (w, z)) ∂(condDistrib Z W P w) ∂(P.map W) := by
    have hcomp : (fun ω ↦ (Z ω, W ω)) = MeasurableEquiv.prodComm ∘ fun ω ↦ (W ω, Z ω) := rfl
    rw [hcomp, condMultiInfoRV_comp_equiv_cond MeasurableEquiv.prodComm hY (hW.prodMk hZ),
      condMultiInfoRV_def, ← compProd_map_condDistrib hW hZ,
      Measure.lintegral_compProd (measurable_multiInfo_kernel η)]
  have hsum_cmi : (∑ i : ι, condMutualInfoRV Z (Y i) W P) =
      ∑ i : ι, ∫⁻ w, mutualInfo (condDistrib (fun ω ↦ (Z ω, Y i ω)) W P w) ∂(P.map W) :=
    Finset.sum_congr rfl fun i _ ↦ condMutualInfoRV_eq_lintegral_condDistrib hZ (hY i) hW
  rw [hsum_cmi, hcond_tc, condMultiInfoRV_def,
    condMutualInfoRV_eq_lintegral_condDistrib hZ hYall hW,
    ← lintegral_finsetSum Finset.univ (fun i _ ↦ hm_mi i), ← lintegral_add_right _ hm_int,
    ← lintegral_add_left (measurable_mutualInfo_kernel _)]
  exact lintegral_congr_ae hfiber

/-- **Capacity–Redundancy upper bound**: the sum of task-specific mutual informations never
exceeds the representation mutual information plus the total correlation of the tasks. -/
theorem sum_mutualInfoRV_le_add_multiInfo {ι : Type*} [Fintype ι] {δ : ι → Type*}
    [∀ i, MeasurableSpace (δ i)] [∀ i, StandardBorelSpace (δ i)] [∀ i, Nonempty (δ i)]
    {Z : Ω → γ} {Y : Π i, Ω → δ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : ∀ i, AEMeasurable (Y i) P) :
    (∑ i : ι, mutualInfoRV Z (Y i) P) ≤
      mutualInfoRV Z (fun ω i ↦ Y i ω) P + multiInfo (P.map fun ω i ↦ Y i ω) := by
  rw [← sum_mutualInfoRV_add_condMultiInfoRV hZ hY]
  exact le_self_add

/-- **Subadditivity of mutual information under conditional mutual independence**: if
$I_{\mathrm{tot}, P}(Y \mid Z) = 0$ (equivalently, $(Y_i)_{i \in \iota}$ are conditionally
mutually independent given $Z$), then $I_P(Z; Y) \le \sum_{i \in \iota} I_P(Z; Y_i)$. -/
theorem mutualInfoRV_pi_le_sum_of_condMultiInfoRV_eq_zero {ι : Type*} [Fintype ι]
    {δ : ι → Type*} [∀ i, MeasurableSpace (δ i)] [∀ i, StandardBorelSpace (δ i)]
    [∀ i, Nonempty (δ i)] {Z : Ω → γ} {Y : Π i, Ω → δ i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hZ : AEMeasurable Z P) (hY : ∀ i, AEMeasurable (Y i) P)
    (h0 : condMultiInfoRV Y Z P = 0) :
    mutualInfoRV Z (fun ω i ↦ Y i ω) P ≤ ∑ i : ι, mutualInfoRV Z (Y i) P := by
  have hcr := sum_mutualInfoRV_add_condMultiInfoRV hZ hY
  rw [h0, add_zero] at hcr
  rw [hcr]
  exact le_self_add

/-- **Subadditivity of mutual information under `iCondIndepFun`**. -/
theorem mutualInfoRV_pi_le_sum_of_iCondIndepFun [StandardBorelSpace Ω] {ι : Type*} [Fintype ι]
    {δ : ι → Type*} [∀ i, MeasurableSpace (δ i)] [∀ i, StandardBorelSpace (δ i)]
    [∀ i, Nonempty (δ i)] {Z : Ω → γ} {Y : Π i, Ω → δ i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hZ : Measurable Z) (hY : ∀ i, Measurable (Y i))
    (hind : iCondIndepFun (MeasurableSpace.comap Z inferInstance) hZ.comap_le Y P) :
    mutualInfoRV Z (fun ω i ↦ Y i ω) P ≤ ∑ i : ι, mutualInfoRV Z (Y i) P :=
  mutualInfoRV_pi_le_sum_of_condMultiInfoRV_eq_zero hZ.aemeasurable
    (fun i ↦ (hY i).aemeasurable)
    ((condMultiInfoRV_eq_zero_iff_iCondIndepFun hY hZ).2 hind)

/-- **Conditional Capacity–Redundancy upper bound**:
$\sum_i I_P(Z; Y_i \mid W) \le I_P(Z; Y \mid W) + I_{\mathrm{tot}, P}(Y \mid W)$. -/
theorem sum_condMutualInfoRV_le_add_condMultiInfoRV {ι : Type*} [Fintype ι] {δ : ι → Type*}
    [∀ i, MeasurableSpace (δ i)] [∀ i, StandardBorelSpace (δ i)] [∀ i, Nonempty (δ i)]
    {Z : Ω → α} {Y : Π i, Ω → δ i} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : ∀ i, AEMeasurable (Y i) P) (hW : AEMeasurable W P) :
    (∑ i : ι, condMutualInfoRV Z (Y i) W P) ≤
      condMutualInfoRV Z (fun ω i ↦ Y i ω) W P + condMultiInfoRV Y W P := by
  rw [← sum_condMutualInfoRV_add_condMultiInfoRV hZ hY hW]
  exact le_self_add

/-- **Conditional subadditivity of mutual information** under vanishing conditional
multi-information $I_{\mathrm{tot}, P}(Y \mid (Z, W)) = 0$. -/
theorem condMutualInfoRV_pi_le_sum_of_condMultiInfoRV_eq_zero {ι : Type*} [Fintype ι]
    {δ : ι → Type*} [∀ i, MeasurableSpace (δ i)] [∀ i, StandardBorelSpace (δ i)]
    [∀ i, Nonempty (δ i)] {Z : Ω → α} {Y : Π i, Ω → δ i} {W : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hZ : AEMeasurable Z P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hW : AEMeasurable W P) (h0 : condMultiInfoRV Y (fun ω ↦ (Z ω, W ω)) P = 0) :
    condMutualInfoRV Z (fun ω i ↦ Y i ω) W P ≤ ∑ i : ι, condMutualInfoRV Z (Y i) W P := by
  have hcr := sum_condMutualInfoRV_add_condMultiInfoRV hZ hY hW
  rw [h0, add_zero] at hcr
  rw [hcr]
  exact le_self_add

/-- **Conditional subadditivity of mutual information under `iCondIndepFun`**. -/
theorem condMutualInfoRV_pi_le_sum_of_iCondIndepFun [StandardBorelSpace Ω] {ι : Type*}
    [Fintype ι] {δ : ι → Type*} [∀ i, MeasurableSpace (δ i)] [∀ i, StandardBorelSpace (δ i)]
    [∀ i, Nonempty (δ i)] {Z : Ω → α} {Y : Π i, Ω → δ i} {W : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hZ : Measurable Z) (hY : ∀ i, Measurable (Y i))
    (hW : Measurable W)
    (hind : iCondIndepFun (MeasurableSpace.comap (fun ω ↦ (Z ω, W ω)) inferInstance)
      (hZ.prodMk hW).comap_le Y P) :
    condMutualInfoRV Z (fun ω i ↦ Y i ω) W P ≤ ∑ i : ι, condMutualInfoRV Z (Y i) W P :=
  condMutualInfoRV_pi_le_sum_of_condMultiInfoRV_eq_zero hZ.aemeasurable
    (fun i ↦ (hY i).aemeasurable) hW.aemeasurable
    ((condMultiInfoRV_eq_zero_iff_iCondIndepFun hY (hZ.prodMk hW)).2 hind)

/-- Measurable equivalence splitting a dependent product $\prod_{i \in \iota} \alpha_i$ into a
two-level product $\prod_{k \in \kappa} \prod_{j : \{i // c\,i = k\}} \alpha_j$ along the fibers
of $c : \iota \to \kappa$. -/
def piFiberEquiv {ι κ : Type*} (c : ι → κ) (α : ι → Type*) [∀ i, MeasurableSpace (α i)] :
    (Π i : ι, α i) ≃ᵐ (Π k : κ, Π j : {i : ι // c i = k}, α j.1) where
  toFun x k j := x j.1
  invFun y i := y (c i) (⟨i, rfl⟩ : {i' : ι // c i' = c i})
  left_inv _ := rfl
  right_inv y := by
    funext k j
    rcases j with ⟨i, rfl⟩
    rfl
  measurable_toFun := by
    rw [measurable_pi_iff]
    intro k
    rw [measurable_pi_iff]
    intro j
    exact measurable_pi_apply j.1
  measurable_invFun := by
    rw [measurable_pi_iff]
    intro i
    exact (measurable_pi_apply (⟨i, rfl⟩ : {i' : ι // c i' = c i})).comp
      (measurable_pi_apply (c i))

@[simp, grind =]
theorem piFiberEquiv_apply {ι κ : Type*} (c : ι → κ) (α : ι → Type*)
    [∀ i, MeasurableSpace (α i)] (x : Π i : ι, α i) (k : κ) (j : {i : ι // c i = k}) :
    piFiberEquiv c α x k j = x j.1 := by
  rfl

@[simp, grind =]
theorem piFiberEquiv_symm_apply {ι κ : Type*} (c : ι → κ) (α : ι → Type*)
    [∀ i, MeasurableSpace (α i)] (y : Π k : κ, Π j : {i : ι // c i = k}, α j.1) (i : ι) :
    (piFiberEquiv c α).symm y i = y (c i) (⟨i, rfl⟩ : {i' : ι // c i' = c i}) := by
  rfl

/-- Pushing a product measure forward along `piFiberEquiv c α` yields the product of the fiber
product measures. -/
theorem pi_map_piFiberEquiv {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (c : ι → κ)
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (ν : Π i : ι, Measure (α i))
    [∀ i, SigmaFinite (ν i)] :
    (Measure.pi ν).map (piFiberEquiv c α) =
      Measure.pi fun k : κ ↦ Measure.pi fun j : {i : ι // c i = k} ↦ ν j.1 := by
  let C : ∀ k : κ, Set (Set (Π j : {i : ι // c i = k}, α j.1)) := fun _ ↦
    Set.univ.pi '' Set.univ.pi fun _ ↦ {s | MeasurableSet s}
  refine (Measure.pi_eq_generateFrom (C := C) (fun _ ↦ generateFrom_pi)
    (fun _ ↦ isPiSystem_pi)
    (fun k ↦ Measure.FiniteSpanningSetsIn.pi fun j ↦ (ν j.1).toFiniteSpanningSetsIn)
    fun s hs ↦ ?_).symm
  choose f _hf hsf using fun k ↦ hs k
  have hpre : piFiberEquiv c α ⁻¹' (Set.univ.pi s) =
      Set.univ.pi fun i : ι ↦ f (c i) ⟨i, rfl⟩ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h i
      have hi := h (c i)
      rw [← hsf (c i), Set.mem_pi] at hi
      exact hi ⟨i, rfl⟩ trivial
    · intro h k
      rw [← hsf k, Set.mem_pi]
      rintro ⟨i, rfl⟩ _
      exact h i
  rw [(piFiberEquiv c α).map_apply (Set.univ.pi s), hpre, Measure.pi_pi]
  simp_rw [← hsf, Measure.pi_pi]
  rw [← Fintype.prod_fiberwise c fun i ↦ ν i (f (c i) ⟨i, rfl⟩)]
  refine Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
  subst hi
  rfl

/-- **Partition grouping identity for total correlation** in $\mathbb{R}_{\ge 0}^\infty$: for any
map $c : \iota \to \kappa$ partitioning $\iota$ into fibers $\{i \in \iota \mid c(i) = k\}$,
$$I_{\mathrm{tot}}(\mu) = I_{\mathrm{tot}}(\mu_{\mathrm{grp}}) +
  \sum_{k \in \kappa} I_{\mathrm{tot}}(\mu_k),$$
where $\mu_{\mathrm{grp}}$ is the law of the grouped blocks and $\mu_k$ is the $k$-th fiber
marginal. -/
theorem multiInfo_eq_multiInfo_grouping_add_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (c : ι → κ) {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : Measure (Π i : ι, α i)) [IsProbabilityMeasure μ] :
    multiInfo μ =
      multiInfo (μ.map (piFiberEquiv c α)) +
        ∑ k : κ, multiInfo (μ.map fun x (j : {i : ι // c i = k}) ↦ x j.1) := by
  let e := piFiberEquiv c α
  let ν : Π i : ι, Measure (α i) := fun i ↦ μ.map (Function.eval i)
  let π : Π k : κ, Measure (Π j : {i : ι // c i = k}, α j.1) :=
    fun k ↦ Measure.pi fun j : {i : ι // c i = k} ↦ ν j.1
  have heval_k : ∀ k : κ,
      (μ.map e).map (Function.eval k) = μ.map fun x (j : {i : ι // c i = k}) ↦ x j.1 :=
    fun k ↦ by
      rw [Measure.map_map (measurable_pi_apply k) e.measurable]
      rfl
  have heval_kj : ∀ (k : κ) (j : {i : ι // c i = k}),
      (μ.map fun x (j : {i : ι // c i = k}) ↦ x j.1).map (Function.eval j) = ν j.1 :=
    fun k j ↦ by
      rw [Measure.map_map (measurable_pi_apply j) (by fun_prop)]
      rfl
  have hkl_k : ∀ k : κ,
      klDiv ((μ.map e).map (Function.eval k)) (π k) =
        multiInfo (μ.map fun x (j : {i : ι // c i = k}) ↦ x j.1) := fun k ↦ by
    rw [heval_k k, multiInfo_def]
    congr 1
    exact congr_arg Measure.pi (funext fun j ↦ (heval_kj k j).symm)
  rw [multiInfo_def, ← klDiv_map_measurableEquiv' μ (Measure.pi ν) e,
    pi_map_piFiberEquiv c ν, klDiv_pi_eq_multiInfo_add_sum (μ.map e) π]
  simp_rw [hkl_k]
  dsimp only [e]

/-- **Conditional partition grouping identity for total correlation** in
$\mathbb{R}_{\ge 0}^\infty$:
$$I_{\mathrm{tot}, P}(Y \mid W) = I_{\mathrm{tot}, P}(Y_{\mathrm{grp}} \mid W) +
  \sum_{k \in \kappa} I_{\mathrm{tot}, P}(Y_{C_k} \mid W).$$ -/
theorem condMultiInfoRV_eq_condMultiInfoRV_grouping_add_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (c : ι → κ) {δ : ι → Type*}
    [∀ i, MeasurableSpace (δ i)] [∀ i, StandardBorelSpace (δ i)] [∀ i, Nonempty (δ i)]
    {Y : Π i, Ω → δ i} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ i, AEMeasurable (Y i) P) (hW : AEMeasurable W P) :
    condMultiInfoRV Y W P =
      condMultiInfoRV (fun k ω (j : {i : ι // c i = k}) ↦ Y j.1 ω) W P +
        ∑ k : κ, condMultiInfoRV (fun (j : {i : ι // c i = k}) ↦ Y j.1) W P := by
  let Yall : Ω → Π i, δ i := fun ω i ↦ Y i ω
  have hYall : AEMeasurable Yall P := AEMeasurable.of_eval hY
  let e := piFiberEquiv c δ
  have hgrp : condDistrib (fun ω k (j : {i : ι // c i = k}) ↦ Y j.1 ω) W P =ᵐ[P.map W]
      (condDistrib Yall W P).map e := by
    have hcomp : (fun ω k (j : {i : ι // c i = k}) ↦ Y j.1 ω) = e ∘ Yall := by
      dsimp only [e]; rfl
    rw [hcomp]
    exact condDistrib_comp hW hYall e.measurable
  have hfib : ∀ k : κ,
      condDistrib (fun ω (j : {i : ι // c i = k}) ↦ Y j.1 ω) W P =ᵐ[P.map W]
        (condDistrib Yall W P).map (fun x (j : {i : ι // c i = k}) ↦ x j.1) := fun k ↦ by
    have hcomp : (fun ω (j : {i : ι // c i = k}) ↦ Y j.1 ω) =
        (fun x (j : {i : ι // c i = k}) ↦ x j.1) ∘ Yall := rfl
    rw [hcomp]
    exact condDistrib_comp hW hYall (by fun_prop)
  have hall_fib : ∀ᵐ w ∂(P.map W), ∀ k : κ,
      condDistrib (fun ω (j : {i : ι // c i = k}) ↦ Y j.1 ω) W P w =
        (condDistrib Yall W P w).map (fun x (j : {i : ι // c i = k}) ↦ x j.1) := by
    rw [ae_all_iff]
    intro k
    filter_upwards [hfib k] with w hw
    rw [hw, Kernel.map_apply _ (by fun_prop)]
  have hm_grp : Measurable fun w ↦
      multiInfo (condDistrib (fun ω k (j : {i : ι // c i = k}) ↦ Y j.1 ω) W P w) :=
    measurable_multiInfo_kernel _
  have hm_fib : ∀ k : κ, Measurable fun w ↦
      multiInfo (condDistrib (fun ω (j : {i : ι // c i = k}) ↦ Y j.1 ω) W P w) :=
    fun k ↦ measurable_multiInfo_kernel _
  rw [condMultiInfoRV_def, condMultiInfoRV_def]
  simp_rw [condMultiInfoRV_def]
  rw [← lintegral_finsetSum Finset.univ (fun k _ ↦ hm_fib k), ← lintegral_add_left hm_grp]
  refine lintegral_congr_ae ?_
  filter_upwards [hgrp, hall_fib] with w hw_grp hw_fib
  rw [hw_grp, Kernel.map_apply _ e.measurable]
  simp_rw [hw_fib]
  exact multiInfo_eq_multiInfo_grouping_add_sum c (condDistrib Yall W P w)

end CapacityRedundancyAndGrouping

private lemma lintegral_condDistrib_const_unit {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P] (hY : AEMeasurable Y P)
    (f : Measure β → ℝ≥0∞) :
    ∫⁻ w, f (condDistrib Y (fun _ : Ω ↦ ()) P w) ∂(P.map (fun _ : Ω ↦ ())) = f (P.map Y) := by
  have hcd : condDistrib Y (fun _ : Ω ↦ ()) P =ᵐ[P.map (fun _ : Ω ↦ ())]
      Kernel.const Unit (P.map Y) := by
    refine condDistrib_ae_eq_of_measure_eq_compProd (by fun_prop) hY ?_
    have hmap : P.map (fun _ : Ω ↦ ()) = Measure.dirac () := by
      rw [Measure.map_const, measure_univ, one_smul]
    rw [hmap, Measure.dirac_unit_compProd_const,
      AEMeasurable.map_map_of_aemeasurable measurable_prodMk_left.aemeasurable hY]
    rfl
  have hae : ∀ᵐ w ∂(P.map (fun _ : Ω ↦ ())),
      f (condDistrib Y (fun _ : Ω ↦ ()) P w) = f (P.map Y) := by
    filter_upwards [hcd] with w hw
    rw [hw, Kernel.const_apply]
  rw [lintegral_congr_ae hae, lintegral_const,
    Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one]

/-- Conditioning on a trivial `Unit`-valued random variable reduces conditional mutual information
to unconditional mutual information. -/
@[grind =]
theorem condMutualInfoRV_const_unit {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condMutualInfoRV U V (fun _ : Ω ↦ ()) P = mutualInfoRV U V P :=
  condMutualInfoRV_const_cond () hU hV

/-- Conditioning on a trivial `Unit`-valued random variable reduces conditional multi-information
to unconditional multi-information. -/
@[simp, grind =]
theorem condMultiInfoRV_const_unit {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    {δ : ι → Type*} [∀ i, MeasurableSpace (δ i)] [∀ i, StandardBorelSpace (δ i)]
    [∀ i, Nonempty (δ i)] {Y : Π i, Ω → δ i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ i, AEMeasurable (Y i) P) :
    condMultiInfoRV Y (fun _ : Ω ↦ ()) P = multiInfo (P.map fun ω i ↦ Y i ω) := by
  rw [condMultiInfoRV_def]
  exact lintegral_condDistrib_const_unit (AEMeasurable.of_eval hY) multiInfo

section Witnesses

open MeasureTheory

/-- Non-vacuity witness for `condMutualInfoRV`: on `Bool × Bool` with `diagonalBoolMeasure`,
conditioning on a constant gives strictly positive finite conditional mutual information
$\log 2$, while conditioning on the first coordinate gives $0$. -/
theorem exists_condMutualInfoRV_pos_and_zero :
    (∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P)
        (U V : Bool × Bool → Bool) (W : Bool × Bool → Unit),
        0 < condMutualInfoRV U V W P ∧ condMutualInfoRV U V W P ≠ ∞) ∧
      ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P)
        (U V W : Bool × Bool → Bool),
        condMutualInfoRV U V W P = 0 := by
  have hval : condMutualInfoRV Prod.fst Prod.snd (fun _ : Bool × Bool ↦ ())
      diagonalBoolMeasure = ENNReal.ofReal (Real.log 2) := by
    have hid : (fun ω : Bool × Bool ↦ (ω.1, ω.2)) = id := rfl
    rw [condMutualInfoRV_const_unit measurable_fst.aemeasurable measurable_snd.aemeasurable,
      mutualInfoRV_def, hid, Measure.map_id]
    exact mutualInfo_diagonalBoolMeasure
  refine ⟨⟨diagonalBoolMeasure, inferInstance, Prod.fst, Prod.snd, fun _ ↦ (), ?_, ?_⟩,
    ⟨diagonalBoolMeasure, inferInstance, Prod.fst, Prod.snd, Prod.fst, ?_⟩⟩
  · rw [hval, ENNReal.ofReal_pos]
    exact Real.log_pos one_lt_two
  · rw [hval]
    exact ENNReal.ofReal_ne_top
  · exact condMutualInfoRV_comp_self_left measurable_id measurable_snd measurable_fst

/-- Non-vacuity witness for `condMultiInfoRV` and the Capacity–Redundancy identity on
`Bool` with `uniformBoolMeasure`: the replicated triple `Y i b = b` has
conditional multi-information $2 \log 2$ given `Unit` and $0$ given `Z = id`. -/
theorem exists_condMultiInfoRV_pos_and_zero :
    (∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
        (Y : Fin 3 → Bool → Bool) (W : Bool → Unit),
        0 < condMultiInfoRV Y W P ∧ condMultiInfoRV Y W P ≠ ∞) ∧
      ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
        (Y : Fin 3 → Bool → Bool) (Z : Bool → Bool),
        condMultiInfoRV Y Z P = 0 := by
  let Y : Fin 3 → Bool → Bool := fun _ b ↦ b
  have hval : condMultiInfoRV Y (fun _ : Bool ↦ ()) uniformBoolMeasure =
      ENNReal.ofReal (2 * Real.log 2) := by
    rw [condMultiInfoRV_const_unit (fun _ ↦ by fun_prop), ← diagonalTripleBoolMeasure_def]
    exact multiInfo_diagonalTripleBoolMeasure
  refine ⟨⟨uniformBoolMeasure, inferInstance, Y, fun _ ↦ (), ?_, ?_⟩,
    ⟨uniformBoolMeasure, inferInstance, Y, id, ?_⟩⟩
  · rw [hval, ENNReal.ofReal_pos]
    exact mul_pos zero_lt_two (Real.log_pos one_lt_two)
  · rw [hval]
    exact ENNReal.ofReal_ne_top
  · have hcomp : (fun b (_ : Fin 3) ↦ b) = (fun b (_ : Fin 3) ↦ b) ∘ (id : Bool → Bool) := rfl
    rw [condMultiInfoRV_def, lintegral_eq_zero_iff (measurable_multiInfo_kernel _)]
    have hcd : condDistrib (fun b (_ : Fin 3) ↦ b) (id : Bool → Bool) uniformBoolMeasure
        =ᵐ[uniformBoolMeasure.map id]
          Kernel.deterministic (fun b (_ : Fin 3) ↦ b) (by fun_prop) := by
      conv_lhs => rw [hcomp]
      exact condDistrib_comp_self measurable_id.aemeasurable (by fun_prop)
    filter_upwards [hcd] with b hb
    simp only [Pi.zero_apply]
    rw [hb, Kernel.deterministic_apply]
    have hdir : Measure.dirac (fun (_ : Fin 3) ↦ b) =
        Measure.pi fun _ : Fin 3 ↦ Measure.dirac b := by
      refine (Measure.pi_eq (μ := fun _ : Fin 3 ↦ Measure.dirac b) fun s _ ↦ ?_).symm
      simp_rw [Measure.dirac_apply]
      by_cases hb : ∀ i : Fin 3, b ∈ s i
      · have hmem : (fun _ : Fin 3 ↦ b) ∈ Set.univ.pi s := fun i _ ↦ hb i
        rw [Set.indicator_of_mem hmem, Pi.one_apply]
        symm
        refine Finset.prod_eq_one fun i _ ↦ ?_
        rw [Set.indicator_of_mem (hb i), Pi.one_apply]
      · push Not at hb
        obtain ⟨i₀, hi₀⟩ := hb
        have hmem : (fun _ : Fin 3 ↦ b) ∉ Set.univ.pi s := fun h ↦ hi₀ (h i₀ trivial)
        rw [Set.indicator_of_notMem hmem]
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        rw [Set.indicator_of_notMem hi₀]
    rw [hdir, multiInfo_pi]

end Witnesses

end PaperLib.InformationTheory
