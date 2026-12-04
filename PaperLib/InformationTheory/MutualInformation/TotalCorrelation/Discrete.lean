module

public import PaperLib.InformationTheory.Entropy.TotalCorrelation
public import PaperLib.InformationTheory.MutualInformation.TotalCorrelation.Basic

import Mathlib.Data.Fintype.Pi
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete Total Correlation, Conditional Total Correlation, and Extended-Real Bridge

Specializations of real-valued discrete total correlation `InformationTheory.totalCorrelationReal`
and `InformationTheory.totalCorrelationRVReal` (from
`PaperLib.InformationTheory.Entropy.TotalCorrelation`) to full finite products (`Finset.univ`),
real-valued conditional total correlation `PaperLib.InformationTheory.condTotalCorrelationRVReal`,
finiteness and exact bridges to the extended-nonnegative functionals `InformationTheory.multiInfo`
and `PaperLib.InformationTheory.condMultiInfoRV`, independence characterizations, discrete
Capacity–Redundancy identities, and cluster-partition grouping formulas.

## Main declarations

* `PaperLib.InformationTheory.totalCorrelationReal_univ`,
  `PaperLib.InformationTheory.totalCorrelationRVReal_univ`,
  `PaperLib.InformationTheory.totalCorrelationRVReal_eq_totalCorrelationReal`: full-product
  specializations and pushforward identification of real-valued discrete total correlation.
* `PaperLib.InformationTheory.condTotalCorrelationRVReal`,
  `PaperLib.InformationTheory.condTotalCorrelationRVReal_def`,
  `PaperLib.InformationTheory.condTotalCorrelationRVReal_const_right`: real-valued discrete
  conditional total correlation of random variables.
* `PaperLib.InformationTheory.multiInfo_ne_top_of_fintype`,
  `PaperLib.InformationTheory.totalCorrelationReal_eq_zero_iff`,
  `PaperLib.InformationTheory.totalCorrelationRVReal_nonneg`,
  `PaperLib.InformationTheory.totalCorrelationRVReal_eq_zero_iff_iIndepFun`: finiteness and mutual
  independence characterization.
* `PaperLib.InformationTheory.condMutualInfoRV_ne_top_of_fintype`,
  `PaperLib.InformationTheory.toReal_condMutualInfoRV_eq_condMutualInfoRVReal'`,
  `PaperLib.InformationTheory.condMultiInfoRV_ne_top_of_fintype`,
  `PaperLib.InformationTheory.toReal_condMultiInfoRV_eq_condTotalCorrelationRVReal`: finiteness and
  exact real-value bridges for conditional mutual information and conditional total correlation.
* `PaperLib.InformationTheory.condTotalCorrelationRVReal_nonneg`,
  `PaperLib.InformationTheory.condTotalCorrelationRVReal_eq_zero_iff_iCondIndepFun`: nonnegativity
  and conditional mutual independence characterization.
* `PaperLib.InformationTheory.sum_toReal_mutualInfoRV_add_condTotalCorrelationRVReal`,
  `PaperLib.InformationTheory.sum_condMutualInfoRVReal_add_condTotalCorrelationRVReal`: discrete
  Capacity–Redundancy identities and upper bounds.
* `PaperLib.InformationTheory.totalCorrelationReal_eq_grouping_add_sum`,
  `PaperLib.InformationTheory.totalCorrelationRVReal_eq_grouping_add_sum`,
  `PaperLib.InformationTheory.condTotalCorrelationRVReal_eq_grouping_add_sum`: discrete partition
  grouping identities.
* `PaperLib.InformationTheory.exists_totalCorrelationReal_pos_and_zero`,
  `PaperLib.InformationTheory.exists_condTotalCorrelationRVReal_pos_and_zero`: explicit positive
  and zero examples for discrete total correlation and conditional total correlation.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace PaperLib.InformationTheory

section Definitions

variable {Ω ι κ γ : Type*} [MeasurableSpace Ω]
  {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
  [Fintype γ] [MeasurableSpace γ]

/-- Specialization of `totalCorrelationReal μ Finset.univ` on a finite product space to the
difference of marginal Shannon entropies minus joint Shannon entropy. -/
theorem totalCorrelationReal_univ [Fintype ι] [DecidableEq ι]
    [∀ i, MeasurableSingletonClass (α i)] (μ : Measure (Π i, α i)) :
    totalCorrelationReal μ Finset.univ =
      (∑ i : ι, shannonEntropyReal (μ.map (Function.eval i))) - shannonEntropyReal μ := by
  rw [totalCorrelationReal_def, subsetEntropyReal_univ]

/-- Real-valued discrete total correlation of the zero measure vanishes. -/
@[simp, grind =]
theorem totalCorrelationReal_zero (S : Finset ι) :
    totalCorrelationReal (0 : Measure (Π i, α i)) S = 0 := by
  classical
  simp [totalCorrelationReal_def, subsetEntropyReal_eq_shannonEntropyReal]

/-- Real-valued discrete total correlation of a Dirac point mass vanishes. -/
@[simp, grind =]
theorem totalCorrelationReal_dirac [∀ i, MeasurableSingletonClass (α i)] (x : Π i, α i)
    (S : Finset ι) :
    totalCorrelationReal (Measure.dirac x) S = 0 := by
  classical
  rw [totalCorrelationReal_def, subsetEntropyReal_eq_shannonEntropyReal,
    Measure.map_dirac' (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1) x,
    shannonEntropyReal_dirac]
  have hterm : ∀ i : ι, shannonEntropyReal ((Measure.dirac x).map (fun y ↦ y i)) = 0 :=
    fun i ↦ by rw [Measure.map_dirac' (measurable_pi_apply i) x, shannonEntropyReal_dirac]
  simp_rw [hterm]
  simp

/-- Real-valued discrete total correlation is invariant under reindexing coordinates along an
equivalence. -/
theorem totalCorrelationReal_map_piCongrLeft [Fintype ι] [Fintype κ]
    [∀ i, MeasurableSingletonClass (α i)] (μ : Measure (Π i, α i)) (e : κ ≃ ι) :
    totalCorrelationReal (μ.map (MeasurableEquiv.piCongrLeft α e).symm) Finset.univ =
      totalCorrelationReal μ Finset.univ := by
  classical
  have heval : ∀ k : κ,
      (μ.map (MeasurableEquiv.piCongrLeft α e).symm).map (Function.eval k) =
        μ.map (Function.eval (e k)) := fun k ↦ by
    rw [Measure.map_map (measurable_pi_apply k)
      (MeasurableEquiv.piCongrLeft α e).symm.measurable]
    congr 1
  rw [totalCorrelationReal_univ, totalCorrelationReal_univ,
    shannonEntropyReal_map_equiv (MeasurableEquiv.piCongrLeft α e).symm μ]
  simp_rw [heval]
  rw [e.sum_comp (fun i ↦ shannonEntropyReal (μ.map (Function.eval i)))]

/-- Specialization of `totalCorrelationRVReal Y P Finset.univ` to the difference of marginal
Shannon entropies minus joint Shannon entropy for a.e.-measurable coordinates. -/
theorem totalCorrelationRVReal_univ [Fintype ι] [DecidableEq ι]
    [∀ i, MeasurableSingletonClass (α i)]
    {Y : Π i, Ω → α i} {P : Measure Ω} (hY : ∀ i, AEMeasurable (Y i) P) :
    totalCorrelationRVReal Y P Finset.univ =
      (∑ i : ι, shannonEntropyRVReal (Y i) P) - shannonEntropyRVReal (fun ω i ↦ Y i ω) P := by
  rw [totalCorrelationRVReal_def, subsetEntropyRVReal_univ hY]

/-- `totalCorrelationRVReal Y P S` equals `totalCorrelationReal` of the joint pushforward law
for a.e.-measurable coordinates. -/
theorem totalCorrelationRVReal_eq_totalCorrelationReal [Finite ι] {Y : Π i, Ω → α i}
    {P : Measure Ω} (hY : ∀ i, AEMeasurable (Y i) P) (S : Finset ι) :
    totalCorrelationRVReal Y P S = totalCorrelationReal (P.map fun ω i ↦ Y i ω) S := by
  classical
  have hYall : AEMeasurable (fun ω i ↦ Y i ω) P := AEMeasurable.of_eval hY
  have hrest : (P.map fun ω i ↦ Y i ω).map S.restrict =
      P.map fun ω (j : ↥S) ↦ Y j.1 ω := by
    rw [AEMeasurable.map_map_of_aemeasurable
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1).aemeasurable hYall]
    rfl
  have hev : ∀ i : ι, (P.map fun ω j ↦ Y j ω).map (fun x ↦ x i) = P.map (Y i) := fun i ↦ by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hYall]
    rfl
  rw [totalCorrelationRVReal_def, totalCorrelationReal_def,
    subsetEntropyRVReal_eq_shannonEntropyRVReal, subsetEntropyReal_eq_shannonEntropyReal,
    shannonEntropyRVReal_def, hrest]
  simp_rw [shannonEntropyRVReal_def, hev]

/-- Real-valued discrete conditional total correlation of $(Y_i)_{i \in \iota}$ given $W$ under $P$:
$$\mathrm{TC}_{P,\mathbb{R}}(Y \mid W) = \sum_{i \in \iota} H_{P,\mathbb{R}}(Y_i \mid W) -
  H_{P,\mathbb{R}}(Y \mid W).$$ -/
def condTotalCorrelationRVReal [Fintype ι] [DecidableEq ι]
    (Y : Π i, Ω → α i) (W : Ω → γ) (P : Measure Ω) : ℝ :=
  (∑ i : ι, condEntropyRVReal (Y i) W P) - condEntropyRVReal (fun ω i ↦ Y i ω) W P

/-- Definitional unfolding of `condTotalCorrelationRVReal`. -/
lemma condTotalCorrelationRVReal_def [Fintype ι] [DecidableEq ι]
    (Y : Π i, Ω → α i) (W : Ω → γ) (P : Measure Ω) :
    condTotalCorrelationRVReal Y W P =
      (∑ i : ι, condEntropyRVReal (Y i) W P) - condEntropyRVReal (fun ω i ↦ Y i ω) W P := by
  rfl

/-- Conditioning on a constant random variable reduces `condTotalCorrelationRVReal` to
`totalCorrelationRVReal Y P Finset.univ`. -/
@[simp]
theorem condTotalCorrelationRVReal_const_right [Fintype ι] [DecidableEq ι]
    [∀ i, MeasurableSingletonClass (α i)]
    [MeasurableSingletonClass γ] {Y : Π i, Ω → α i} (c : γ) {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : ∀ i, AEMeasurable (Y i) P) :
    condTotalCorrelationRVReal Y (fun _ : Ω ↦ c) P = totalCorrelationRVReal Y P Finset.univ := by
  rw [condTotalCorrelationRVReal_def, totalCorrelationRVReal_univ hY]
  simp_rw [condEntropyRVReal_const_right c (hY _)]
  rw [condEntropyRVReal_const_right c (AEMeasurable.of_eval hY)]

end Definitions

section ExtendedRealBridge

/-- On finite measurable singleton spaces, `multiInfo μ` is finite for any probability measure. -/
theorem multiInfo_ne_top_of_fintype {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (μ : Measure (Π i, α i)) [IsProbabilityMeasure μ] :
    multiInfo μ ≠ ∞ := by
  let _ := fun i ↦ Fintype.ofFinite (α i)
  rw [← ofReal_totalCorrelationReal_eq_multiInfo μ]
  exact ENNReal.ofReal_ne_top

/-- Discrete total correlation vanishes if and only if $\mu$ is the product of its coordinate
marginals. -/
theorem totalCorrelationReal_eq_zero_iff {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (μ : Measure (Π i, α i)) [IsProbabilityMeasure μ] :
    totalCorrelationReal μ Finset.univ = 0 ↔ μ = Measure.pi fun i ↦ μ.map (Function.eval i) := by
  rw [← toReal_multiInfo_eq_totalCorrelationReal μ, ENNReal.toReal_eq_zero_iff,
    or_iff_left (multiInfo_ne_top_of_fintype μ), multiInfo_eq_zero_iff]

/-- Discrete total correlation of a finite family of random variables is nonnegative. -/
theorem totalCorrelationRVReal_nonneg {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] {Y : Π i, Ω → α i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : ∀ i, AEMeasurable (Y i) P) :
    0 ≤ totalCorrelationRVReal Y P Finset.univ := by
  have _ : IsProbabilityMeasure (P.map fun ω i ↦ Y i ω) :=
    (Measure.isProbabilityMeasure_map_iff (AEMeasurable.of_eval hY)).2 inferInstance
  rw [totalCorrelationRVReal_eq_totalCorrelationReal hY Finset.univ]
  exact totalCorrelationReal_nonneg _ Finset.univ

/-- Discrete total correlation of random variables vanishes if and only if they are mutually
independent (`ProbabilityTheory.iIndepFun`). -/
theorem totalCorrelationRVReal_eq_zero_iff_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)] {Y : Π i, Ω → α i}
    {P : Measure Ω} [IsProbabilityMeasure P] (hY : ∀ i, AEMeasurable (Y i) P) :
    totalCorrelationRVReal Y P Finset.univ = 0 ↔ iIndepFun Y P := by
  have _ : IsProbabilityMeasure (P.map fun ω i ↦ Y i ω) :=
    (Measure.isProbabilityMeasure_map_iff (AEMeasurable.of_eval hY)).2 inferInstance
  rw [totalCorrelationRVReal_eq_totalCorrelationReal hY Finset.univ,
    ← toReal_multiInfo_eq_totalCorrelationReal _, ENNReal.toReal_eq_zero_iff,
    or_iff_left (multiInfo_ne_top_of_fintype _), multiInfo_map_eq_zero_iff_iIndepFun hY]

end ExtendedRealBridge

section ConditionalBridge

private lemma measurable_of_fintype_singleton {γ X : Type*} [Finite γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] [MeasurableSpace X] (f : γ → X) :
    Measurable f := fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private lemma measure_eq_of_singleton_eq {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ ν : Measure X)
    (h : ∀ x : X, μ {x} = ν {x}) : μ = ν := by
  ext s _
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun x _ ↦ h x

private lemma snd_apply_singleton_eq_sum' {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) (y : Y) :
    ρ.snd {y} = ∑ x : X, ρ {(x, y)} := by
  rw [Measure.snd_apply (measurableSet_singleton y), show Prod.snd ⁻¹' ({y} : Set Y) =
      ((Finset.univ ×ˢ ({y} : Finset Y) : Finset (X × Y)) : Set (X × Y)) by
    ext ⟨x', y'⟩; simp [eq_comm], ← sum_measure_singleton, Finset.sum_product_right,
    Finset.sum_singleton]

private lemma singleton_eq_zero_of_snd_eq_zero {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {ρ : Measure (X × Y)} {y : Y} (hy : ρ.snd {y} = 0) (x : X) :
    ρ {(x, y)} = 0 := by
  let _ := Fintype.ofFinite X
  have hle : ρ {(x, y)} ≤ ρ.snd {y} := by
    rw [snd_apply_singleton_eq_sum']
    exact Finset.single_le_sum (fun x' _ ↦ (zero_le : 0 ≤ ρ {(x', y)})) (Finset.mem_univ x)
  exact le_antisymm (hle.trans_eq hy) (zero_le : 0 ≤ ρ {(x, y)})

private lemma sum_mul_log_div_eq_mul_sum_negMulLog' {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    (f : ι → ℝ) :
    (∑ i : ι, f i * Real.log (c / f i)) = c * ∑ i : ι, Real.negMulLog (f i / c) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hfi : f i = 0
  · simp [hfi]
  · rw [Real.negMulLog, Real.log_div hfi hc.ne', Real.log_div hc.ne' hfi]
    have := hc.ne'
    field_simp
    ring

private noncomputable def fiberPMF {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (w : Y) (hw : ρ.snd {w} ≠ 0) : PMF X :=
  PMF.ofFintype (fun x ↦ ρ {(x, w)} * (ρ.snd {w})⁻¹) (by
    rw [← Finset.sum_mul, ← snd_apply_singleton_eq_sum' ρ w,
      ENNReal.mul_inv_cancel hw (measure_ne_top _ _)])

private lemma fiberPMF_toMeasure_apply_singleton {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (w : Y) (hw : ρ.snd {w} ≠ 0) (x : X) :
    (fiberPMF ρ w hw).toMeasure {x} = ρ {(x, w)} * (ρ.snd {w})⁻¹ := by
  rw [(fiberPMF ρ w hw).toMeasure_apply_singleton x (measurableSet_singleton x),
    fiberPMF, PMF.ofFintype_apply]

private lemma fiberPMF_toMeasure_real_singleton {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (w : Y) (hw : ρ.snd {w} ≠ 0) (x : X) :
    (fiberPMF ρ w hw).toMeasure.real {x} = ρ.real {(x, w)} / ρ.snd.real {w} := by
  rw [Measure.real, fiberPMF_toMeasure_apply_singleton, ENNReal.toReal_mul, ENNReal.toReal_inv,
    Measure.real, Measure.real, div_eq_mul_inv]

private lemma condEntropyReal_eq_sum_fiberPMF {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    condEntropyReal ρ = ∑ w : Y, if hw : ρ.snd {w} ≠ 0 then
      ρ.snd.real {w} * shannonEntropyReal (fiberPMF ρ w hw).toMeasure else 0 := by
  rw [condEntropyReal_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : ρ.snd {w} = 0
  · simp only [hw, ne_eq, not_true_eq_false, ↓reduceDIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp [Measure.real, singleton_eq_zero_of_snd_eq_zero hw x]
  · rw [dite_eq_left hw]
    have hw_pos : 0 < ρ.snd.real {w} := ENNReal.toReal_pos hw (measure_ne_top _ _)
    rw [sum_mul_log_div_eq_mul_sum_negMulLog' hw_pos (fun x ↦ ρ.real {(x, w)}),
      shannonEntropyReal_def]
    simp_rw [fiberPMF_toMeasure_real_singleton ρ w hw]

private noncomputable def fiberKernel {X Y : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] : Kernel Y X where
  toFun w := if hw : ρ.snd {w} ≠ 0 then (fiberPMF ρ w hw).toMeasure
    else Measure.dirac (Classical.arbitrary X)
  measurable' := measurable_of_fintype_singleton _

private lemma fiberKernel_apply {X Y : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (w : Y) :
    fiberKernel ρ w = if hw : ρ.snd {w} ≠ 0 then (fiberPMF ρ w hw).toMeasure
      else Measure.dirac (Classical.arbitrary X) :=
  rfl

private instance instIsMarkovKernelFiberKernel {X Y : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    IsMarkovKernel (fiberKernel ρ) :=
  ⟨fun w ↦ by
    rw [fiberKernel_apply]
    split_ifs <;> infer_instance⟩

private lemma condDistrib_ae_eq_fiberKernel {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X]
    [Nonempty X] [MeasurableSpace X] [StandardBorelSpace X] [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {U : Ω → X} {W : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hW : AEMeasurable W P) :
    condDistrib U W P =ᵐ[P.map W] fiberKernel (P.map fun ω ↦ (U ω, W ω)) := by
  let ρ := P.map fun ω ↦ (U ω, W ω)
  have hρ_snd : ρ.snd = P.map W := Measure.snd_map_prodMk₀ hU hW
  refine condDistrib_ae_eq_of_measure_eq_compProd hW hU ?_
  refine measure_eq_of_singleton_eq _ _ fun ⟨w, x⟩ ↦ ?_
  rw [Measure.compProd_apply (measurableSet_singleton ((w, x) : Y × X))]
  have hind : (fun w' : Y ↦ fiberKernel ρ w' (Prod.mk w' ⁻¹' ({(w, x)} : Set (Y × X)))) =
      ({w} : Set Y).indicator (fun _ ↦ fiberKernel ρ w {x}) := by
    funext w'
    by_cases hw' : w' = w
    · rw [hw']
      have hpre : Prod.mk w ⁻¹' ({(w, x)} : Set (Y × X)) = {x} := by
        ext x'
        simp
      rw [hpre, Set.indicator_of_mem (Set.mem_singleton w)]
    · have hpre : Prod.mk w' ⁻¹' ({(w, x)} : Set (Y × X)) = ∅ := by
        ext x'
        simp [hw']
      rw [hpre, measure_empty, Set.indicator_of_notMem (by simp [hw'])]
  rw [hind, lintegral_indicator_const (measurableSet_singleton w), ← hρ_snd, fiberKernel_apply]
  by_cases hw : ρ.snd {w} = 0
  · rw [dite_eq_right (fun h ↦ h hw), hw, mul_zero,
      Measure.map_apply_of_aemeasurable (hW.prodMk hU) (measurableSet_singleton ((w, x) : Y × X))]
    have hpre_eq : (fun ω ↦ (W ω, U ω)) ⁻¹' ({(w, x)} : Set (Y × X)) =
        (fun ω ↦ (U ω, W ω)) ⁻¹' {(x, w)} := by
      ext ω
      simp [and_comm]
    rw [hpre_eq,
      ← Measure.map_apply_of_aemeasurable (hU.prodMk hW) (measurableSet_singleton ((x, w) : X × Y))]
    exact singleton_eq_zero_of_snd_eq_zero hw x
  · rw [dite_eq_left hw, fiberPMF_toMeasure_apply_singleton ρ w hw x, mul_assoc,
      ENNReal.inv_mul_cancel hw (measure_ne_top _ _), mul_one,
      Measure.map_apply_of_aemeasurable (hW.prodMk hU) (measurableSet_singleton ((w, x) : Y × X)),
      Measure.map_apply_of_aemeasurable (hU.prodMk hW) (measurableSet_singleton ((x, w) : X × Y))]
    congr 1
    ext ω
    simp [and_comm]

/-- Conditional mutual information of random variables into finite spaces is finite. -/
theorem condMutualInfoRV_ne_top_of_fintype {Ω X Y Z : Type*} [MeasurableSpace Ω] [Finite X]
    [Nonempty X] [MeasurableSpace X] [StandardBorelSpace X] [Finite Y] [Nonempty Y]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Finite Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    condMutualInfoRV U V W P ≠ ∞ := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let _ := Fintype.ofFinite Z
  rw [condMutualInfoRV_eq_lintegral_condDistrib hU hV hW, lintegral_congr_ae (by
    filter_upwards [condDistrib_ae_eq_fiberKernel (hU.prodMk hV) hW] with w hw
    rw [hw]), lintegral_fintype]
  refine ne_of_lt (ENNReal.sum_lt_top.2 fun w _ ↦ ENNReal.mul_lt_top ?_ ?_)
  · rw [fiberKernel_apply]
    split_ifs with hw
    · exact (mutualInfo_ne_top_of_fintype _).lt_top
    · have h0 : mutualInfo (Measure.dirac (Classical.arbitrary (X × Y))) = 0 := by
        rw [mutualInfo_def, Measure.fst, Measure.snd,
          Measure.map_dirac' measurable_fst _, Measure.map_dirac' measurable_snd _,
          Measure.dirac_prod_dirac, klDiv_self]
      rw [h0]
      exact ENNReal.zero_lt_top
  · exact measure_lt_top _ _

/-- Exact bridge between extended-nonnegative `condMutualInfoRV` and real-valued
`condMutualInfoRVReal` on finite spaces. -/
theorem toReal_condMutualInfoRV_eq_condMutualInfoRVReal' {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [Nonempty X] [MeasurableSpace X] [StandardBorelSpace X] [Fintype Y] [Nonempty Y]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    (condMutualInfoRV U V W P).toReal = condMutualInfoRVReal U V W P := by
  let ρ := P.map fun ω ↦ ((U ω, V ω), W ω)
  have hρ_snd : ρ.snd = P.map W := Measure.snd_map_prodMk₀ (hU.prodMk hV) hW
  have hsum : condMutualInfoRV U V W P =
      ∑ w : Z, mutualInfo (fiberKernel ρ w) * ρ.snd {w} := by
    rw [condMutualInfoRV_eq_lintegral_condDistrib hU hV hW, lintegral_congr_ae (by
      filter_upwards [condDistrib_ae_eq_fiberKernel (hU.prodMk hV) hW] with w hw
      rw [hw]), lintegral_fintype, hρ_snd]
  have hterm_ne : ∀ w : Z, mutualInfo (fiberKernel ρ w) * ρ.snd {w} ≠ ∞ := fun w ↦ by
    refine ENNReal.mul_ne_top ?_ (measure_ne_top _ _)
    rw [fiberKernel_apply]
    split_ifs with hw
    · exact mutualInfo_ne_top_of_fintype _
    · have h0 : mutualInfo (Measure.dirac (Classical.arbitrary (X × Y))) = 0 := by
        rw [mutualInfo_def, Measure.fst, Measure.snd,
          Measure.map_dirac' measurable_fst _, Measure.map_dirac' measurable_snd _,
          Measure.dirac_prod_dirac, klDiv_self]
      rw [h0]
      exact ENNReal.zero_ne_top
  rw [hsum, ENNReal.toReal_sum fun w _ ↦ hterm_ne w, condMutualInfoRVReal_def,
    condEntropyRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def,
    condEntropyReal_eq_sum_fiberPMF (P.map fun ω ↦ (U ω, W ω)),
    condEntropyReal_eq_sum_fiberPMF (P.map fun ω ↦ (V ω, W ω)),
    condEntropyReal_eq_sum_fiberPMF ρ, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hUW_snd : (P.map fun ω ↦ (U ω, W ω)).snd = ρ.snd := by
    rw [Measure.snd_map_prodMk₀ hU hW, hρ_snd]
  have hVW_snd : (P.map fun ω ↦ (V ω, W ω)).snd = ρ.snd := by
    rw [Measure.snd_map_prodMk₀ hV hW, hρ_snd]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : ρ.snd {w} = 0
  · have hw1 : (P.map fun ω ↦ (U ω, W ω)).snd {w} = 0 := by rwa [hUW_snd]
    have hw2 : (P.map fun ω ↦ (V ω, W ω)).snd {w} = 0 := by rwa [hVW_snd]
    simp [hw, hw1, hw2]
  · have hw1 : (P.map fun ω ↦ (U ω, W ω)).snd {w} ≠ 0 := by rwa [hUW_snd]
    have hw2 : (P.map fun ω ↦ (V ω, W ω)).snd {w} ≠ 0 := by rwa [hVW_snd]
    rw [dite_eq_left hw1, dite_eq_left hw2, dite_eq_left hw, ENNReal.toReal_mul, fiberKernel_apply,
      dite_eq_left hw, toReal_mutualInfo_eq, ← Measure.real, hUW_snd, hVW_snd]
    set q := (fiberPMF ρ w hw).toMeasure
    have hq_fst : q.fst = (fiberPMF (P.map fun ω ↦ (U ω, W ω)) w hw1).toMeasure := by
      refine measure_eq_of_singleton_eq _ _ fun x ↦ ?_
      rw [Measure.fst_apply (measurableSet_singleton x),
        show Prod.fst ⁻¹' ({x} : Set X) =
          ((({x} : Finset X) ×ˢ (Finset.univ : Finset Y) : Finset (X × Y)) : Set (X × Y)) by
          ext ⟨a, b⟩; simp [eq_comm],
        ← sum_measure_singleton, Finset.sum_product, Finset.sum_singleton]
      rw [fiberPMF_toMeasure_apply_singleton (P.map fun ω ↦ (U ω, W ω)) w hw1 x, hUW_snd]
      dsimp only [q]
      simp_rw [fiberPMF_toMeasure_apply_singleton ρ w hw]
      rw [← Finset.sum_mul]
      congr 1
      have hmap_u : P.map (fun ω ↦ (U ω, W ω)) =
          ρ.map (Prod.map Prod.fst id) := by
        rw [AEMeasurable.map_map_of_aemeasurable
          (measurable_fst.prodMap measurable_id).aemeasurable ((hU.prodMk hV).prodMk hW)]
        rfl
      rw [hmap_u, Measure.map_apply (measurable_fst.prodMap measurable_id)
        (measurableSet_singleton (x, w)),
        show Prod.map Prod.fst id ⁻¹' ({(x, w)} : Set (X × Z)) =
          (((({x} : Finset X) ×ˢ (Finset.univ : Finset Y)) ×ˢ ({w} : Finset Z) :
            Finset ((X × Y) × Z)) : Set ((X × Y) × Z)) by
          ext ⟨⟨a, b⟩, c⟩
          simp [eq_comm],
        ← sum_measure_singleton, Finset.sum_product_right, Finset.sum_singleton,
        Finset.sum_product, Finset.sum_singleton]
    have hq_snd : q.snd = (fiberPMF (P.map fun ω ↦ (V ω, W ω)) w hw2).toMeasure := by
      refine measure_eq_of_singleton_eq _ _ fun y ↦ ?_
      rw [Measure.snd_apply (measurableSet_singleton y),
        show Prod.snd ⁻¹' ({y} : Set Y) =
          (((Finset.univ : Finset X) ×ˢ ({y} : Finset Y) : Finset (X × Y)) : Set (X × Y)) by
          ext ⟨a, b⟩; simp [eq_comm],
        ← sum_measure_singleton, Finset.sum_product_right, Finset.sum_singleton]
      rw [fiberPMF_toMeasure_apply_singleton (P.map fun ω ↦ (V ω, W ω)) w hw2 y, hVW_snd]
      dsimp only [q]
      simp_rw [fiberPMF_toMeasure_apply_singleton ρ w hw]
      rw [← Finset.sum_mul]
      congr 1
      have hmap_v : P.map (fun ω ↦ (V ω, W ω)) =
          ρ.map (Prod.map Prod.snd id) := by
        rw [AEMeasurable.map_map_of_aemeasurable
          (measurable_snd.prodMap measurable_id).aemeasurable ((hU.prodMk hV).prodMk hW)]
        rfl
      rw [hmap_v, Measure.map_apply (measurable_snd.prodMap measurable_id)
        (measurableSet_singleton (y, w)),
        show Prod.map Prod.snd id ⁻¹' ({(y, w)} : Set (Y × Z)) =
          ((((Finset.univ : Finset X) ×ˢ ({y} : Finset Y)) ×ˢ ({w} : Finset Z) :
            Finset ((X × Y) × Z)) : Set ((X × Y) × Z)) by
          ext ⟨⟨a, b⟩, c⟩
          simp [eq_comm],
        ← sum_measure_singleton, Finset.sum_product_right, Finset.sum_singleton,
        Finset.sum_product_right, Finset.sum_singleton]
    rw [hq_fst, hq_snd]
    ring

/-- Conditional multi-information of random variables into finite spaces is finite. -/
theorem condMultiInfoRV_ne_top_of_fintype {Ω ι γ : Type*} [MeasurableSpace Ω] [Fintype ι]
    {α : ι → Type*} [∀ i, Finite (α i)] [∀ i, Nonempty (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, StandardBorelSpace (α i)] [Finite γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {Y : Π i, Ω → α i} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ i, AEMeasurable (Y i) P) (hW : AEMeasurable W P) :
    condMultiInfoRV Y W P ≠ ∞ := by
  let _ := fun i ↦ Fintype.ofFinite (α i)
  let _ := Fintype.ofFinite γ
  classical
  let Yall : Ω → Π i, α i := fun ω i ↦ Y i ω
  have hYall : AEMeasurable Yall P := AEMeasurable.of_eval hY
  rw [condMultiInfoRV_def, lintegral_congr_ae (by
    filter_upwards [condDistrib_ae_eq_fiberKernel hYall hW] with w hw
    rw [hw]), lintegral_fintype]
  refine ne_of_lt (ENNReal.sum_lt_top.2 fun w _ ↦ ENNReal.mul_lt_top ?_ (measure_lt_top _ _))
  rw [fiberKernel_apply]
  split_ifs with hw
  · exact (multiInfo_ne_top_of_fintype _).lt_top
  · have hdir : Measure.dirac (Classical.arbitrary (Π i, α i)) =
        Measure.pi fun i : ι ↦ Measure.dirac (Classical.arbitrary (Π j, α j) i) := by
      refine (Measure.pi_eq fun s _ ↦ ?_).symm
      simp_rw [Measure.dirac_apply]
      by_cases hmem : ∀ i : ι, Classical.arbitrary (Π j, α j) i ∈ s i
      · rw [Set.indicator_of_mem (fun i _ ↦ hmem i), Pi.one_apply]
        symm
        exact Finset.prod_eq_one fun i _ ↦ by rw [Set.indicator_of_mem (hmem i), Pi.one_apply]
      · push Not at hmem
        obtain ⟨i₀, hi₀⟩ := hmem
        rw [Set.indicator_of_notMem (fun h ↦ hi₀ (Set.mem_pi.1 h i₀ trivial))]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ 1)
    rw [hdir, multiInfo_pi]
    exact ENNReal.zero_lt_top

private lemma condEntropyReal_coord_eq_sum_fiberPMF {Ω ι γ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {Y : Π i, Ω → α i} {W : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : ∀ i, AEMeasurable (Y i) P) (hW : AEMeasurable W P) (i : ι) :
    let ρ := P.map fun ω ↦ ((fun ω j ↦ Y j ω) ω, W ω)
    condEntropyReal (P.map fun ω ↦ (Y i ω, W ω)) =
      ∑ w : γ, if hw : ρ.snd {w} ≠ 0 then
        ρ.snd.real {w} * shannonEntropyReal ((fiberPMF ρ w hw).toMeasure.map (Function.eval i))
      else 0 := by
  dsimp only
  have hYall : AEMeasurable (fun ω j ↦ Y j ω) P := AEMeasurable.of_eval hY
  set ρ := P.map fun ω ↦ ((fun ω j ↦ Y j ω) ω, W ω)
  have hi_snd : (P.map fun ω ↦ (Y i ω, W ω)).snd = ρ.snd := by
    rw [Measure.snd_map_prodMk₀ (hY i) hW, Measure.snd_map_prodMk₀ hYall hW]
  rw [condEntropyReal_eq_sum_fiberPMF]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : ρ.snd {w} = 0
  · have hwi : (P.map fun ω ↦ (Y i ω, W ω)).snd {w} = 0 := by rwa [hi_snd]
    rw [dite_eq_right (fun h ↦ h hwi), dite_eq_right (fun h ↦ h hw)]
  · have hwi : (P.map fun ω ↦ (Y i ω, W ω)).snd {w} ≠ 0 := by rwa [hi_snd]
    rw [dite_eq_left hwi, dite_eq_left hw, hi_snd]
    refine congrArg (ρ.snd.real {w} * shannonEntropyReal ·) ?_
    refine measure_eq_of_singleton_eq _ _ fun x ↦ ?_
    rw [Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton x),
      fiberPMF_toMeasure_apply_singleton (P.map fun ω ↦ (Y i ω, W ω)) w hwi x, hi_snd]
    let S : Finset (Π j, α j) := @Finset.filter _ (fun y : Π j, α j ↦ y i = x)
      (Classical.decPred _) Finset.univ
    have hset : (Function.eval i ⁻¹' ({x} : Set (α i)) : Set (Π j, α j)) =
        (S : Set (Π j, α j)) := by
      ext y
      simp [S]
    rw [hset, ← sum_measure_singleton,
      Finset.sum_congr rfl fun y _ ↦ fiberPMF_toMeasure_apply_singleton ρ w hw y]
    rw [← Finset.sum_mul]
    congr 1
    have hmap_i : P.map (fun ω ↦ (Y i ω, W ω)) =
        ρ.map (Prod.map (Function.eval i) id) := by
      rw [AEMeasurable.map_map_of_aemeasurable
        ((measurable_pi_apply i).prodMap measurable_id).aemeasurable (hYall.prodMk hW)]
      rfl
    rw [hmap_i, Measure.map_apply ((measurable_pi_apply i).prodMap measurable_id)
      (measurableSet_singleton (x, w)),
      show Prod.map (Function.eval i) id ⁻¹' ({(x, w)} : Set (α i × γ)) =
        ((S ×ˢ ({w} : Finset γ) : Finset ((Π j, α j) × γ)) : Set ((Π j, α j) × γ)) by
        ext ⟨y, w'⟩
        simp [S, eq_comm],
      ← sum_measure_singleton, Finset.sum_product_right, Finset.sum_singleton]

/-- Exact bridge between extended-nonnegative `condMultiInfoRV` and real-valued
`condTotalCorrelationRVReal` on finite spaces. -/
theorem toReal_condMultiInfoRV_eq_condTotalCorrelationRVReal {Ω ι γ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {Y : Π i, Ω → α i} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ i, AEMeasurable (Y i) P) (hW : AEMeasurable W P) :
    (condMultiInfoRV Y W P).toReal = condTotalCorrelationRVReal Y W P := by
  let Yall : Ω → Π i, α i := fun ω i ↦ Y i ω
  have hYall : AEMeasurable Yall P := AEMeasurable.of_eval hY
  let ρ := P.map fun ω ↦ (Yall ω, W ω)
  have hρ_snd : ρ.snd = P.map W := Measure.snd_map_prodMk₀ hYall hW
  have hsum : condMultiInfoRV Y W P =
      ∑ w : γ, multiInfo (fiberKernel ρ w) * ρ.snd {w} := by
    rw [condMultiInfoRV_def, lintegral_congr_ae (by
      filter_upwards [condDistrib_ae_eq_fiberKernel hYall hW] with w hw
      rw [hw]), lintegral_fintype, hρ_snd]
  have hterm_ne : ∀ w : γ, multiInfo (fiberKernel ρ w) * ρ.snd {w} ≠ ∞ := fun w ↦ by
    refine ENNReal.mul_ne_top ?_ (measure_ne_top _ _)
    rw [fiberKernel_apply]
    split_ifs with hw
    · exact multiInfo_ne_top_of_fintype _
    · have hdir : Measure.dirac (Classical.arbitrary (Π i, α i)) =
          Measure.pi fun i : ι ↦ Measure.dirac (Classical.arbitrary (Π j, α j) i) := by
        refine (Measure.pi_eq fun s _ ↦ ?_).symm
        simp_rw [Measure.dirac_apply]
        by_cases hmem : ∀ i : ι, Classical.arbitrary (Π j, α j) i ∈ s i
        · rw [Set.indicator_of_mem (fun i _ ↦ hmem i), Pi.one_apply]
          symm
          exact Finset.prod_eq_one fun i _ ↦ by rw [Set.indicator_of_mem (hmem i), Pi.one_apply]
        · push Not at hmem
          obtain ⟨i₀, hi₀⟩ := hmem
          rw [Set.indicator_of_notMem (fun h ↦ hi₀ (Set.mem_pi.1 h i₀ trivial))]
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ 1)
      rw [hdir, multiInfo_pi]
      exact ENNReal.zero_ne_top
  rw [hsum, ENNReal.toReal_sum fun w _ ↦ hterm_ne w, condTotalCorrelationRVReal_def]
  simp_rw [condEntropyRVReal_def]
  rw [condEntropyReal_eq_sum_fiberPMF ρ]
  have hterm_i : ∀ i : ι,
      condEntropyReal (P.map fun ω ↦ (Y i ω, W ω)) =
        ∑ w : γ, if hw : ρ.snd {w} ≠ 0 then
          ρ.snd.real {w} * shannonEntropyReal ((fiberPMF ρ w hw).toMeasure.map (Function.eval i))
        else 0 := fun i ↦ condEntropyReal_coord_eq_sum_fiberPMF hY hW i
  simp_rw [hterm_i]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : ρ.snd {w} = 0
  · simp [hw]
  · simp_rw [dite_eq_left hw]
    rw [ENNReal.toReal_mul, fiberKernel_apply,
      dite_eq_left hw, toReal_multiInfo_eq_totalCorrelationReal, totalCorrelationReal_univ,
      ← Measure.real, ← Finset.mul_sum, ← mul_sub, mul_comm]

/-- Discrete conditional total correlation is nonnegative. -/
theorem condTotalCorrelationRVReal_nonneg {Ω ι γ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {Y : Π i, Ω → α i} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ i, AEMeasurable (Y i) P) (hW : AEMeasurable W P) :
    0 ≤ condTotalCorrelationRVReal Y W P := by
  rw [← toReal_condMultiInfoRV_eq_condTotalCorrelationRVReal hY hW]
  exact ENNReal.toReal_nonneg

/-- Discrete conditional total correlation vanishes if and only if $(Y_i)_{i \in \iota}$ are
mutually conditionally independent given $W$ (`ProbabilityTheory.iCondIndepFun`). -/
theorem condTotalCorrelationRVReal_eq_zero_iff_iCondIndepFun {Ω ι γ : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, Nonempty (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {Y : Π i, Ω → α i} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ i, Measurable (Y i)) (hW : Measurable W) :
    condTotalCorrelationRVReal Y W P = 0 ↔
      iCondIndepFun (MeasurableSpace.comap W inferInstance) hW.comap_le Y P := by
  rw [← toReal_condMultiInfoRV_eq_condTotalCorrelationRVReal
      (fun i ↦ (hY i).aemeasurable) hW.aemeasurable,
    ENNReal.toReal_eq_zero_iff,
    or_iff_left (condMultiInfoRV_ne_top_of_fintype (fun i ↦ (hY i).aemeasurable) hW.aemeasurable),
    condMultiInfoRV_eq_zero_iff_iCondIndepFun hY hW]

end ConditionalBridge

private lemma condTotalCorrelationRVReal_nonneg_of_singleton {Ω ι γ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {Y : Π i, Ω → α i} {W : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : ∀ i, AEMeasurable (Y i) P) (hW : AEMeasurable W P) :
    0 ≤ condTotalCorrelationRVReal Y W P := by
  rw [condTotalCorrelationRVReal_def]
  simp_rw [condEntropyRVReal_def]
  let ρ := P.map fun ω ↦ ((fun ω i ↦ Y i ω) ω, W ω)
  rw [condEntropyReal_eq_sum_fiberPMF ρ]
  have hterm_i : ∀ i : ι,
      condEntropyReal (P.map fun ω ↦ (Y i ω, W ω)) =
        ∑ w : γ, if hw : ρ.snd {w} ≠ 0 then
          ρ.snd.real {w} * shannonEntropyReal ((fiberPMF ρ w hw).toMeasure.map (Function.eval i))
        else 0 := fun i ↦ condEntropyReal_coord_eq_sum_fiberPMF hY hW i
  simp_rw [hterm_i]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun w _ ↦ ?_
  by_cases hw : ρ.snd {w} = 0
  · simp [hw]
  · simp_rw [dite_eq_left hw]
    rw [← Finset.mul_sum, ← mul_sub, ← totalCorrelationReal_univ]
    exact mul_nonneg measureReal_nonneg (totalCorrelationReal_nonneg _ Finset.univ)

section CapacityRedundancyAndGrouping

variable {Ω ι κ β γ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
  [∀ i, MeasurableSingletonClass (α i)]
  [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
  [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]

/-- **Discrete Capacity–Redundancy identity**:
$$\sum_{i \in \iota} I_{P,\mathbb{R}}(Z; Y_i) + \mathrm{TC}_{P,\mathbb{R}}(Y \mid Z) =
  I_{P,\mathbb{R}}(Z; Y) + \mathrm{TC}_{P,\mathbb{R}}(Y).$$ -/
theorem sum_toReal_mutualInfoRV_add_condTotalCorrelationRVReal {Z : Ω → β} {Y : Π i, Ω → α i}
    {P : Measure Ω} [IsProbabilityMeasure P] (hZ : AEMeasurable Z P)
    (hY : ∀ i, AEMeasurable (Y i) P) :
    (∑ i : ι, (mutualInfoRV Z (Y i) P).toReal) + condTotalCorrelationRVReal Y Z P =
      (mutualInfoRV Z (fun ω i ↦ Y i ω) P).toReal + totalCorrelationRVReal Y P Finset.univ := by
  let Yall : Ω → Π i, α i := fun ω i ↦ Y i ω
  have hYall : AEMeasurable Yall P := AEMeasurable.of_eval hY
  have hterm : ∀ i : ι,
      (mutualInfoRV Z (Y i) P).toReal =
        shannonEntropyRVReal (Y i) P - condEntropyRVReal (Y i) Z P := fun i ↦ by
    rw [mutualInfoRV_comm hZ (hY i), toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hY i) hZ]
  have hall : (mutualInfoRV Z Yall P).toReal =
      shannonEntropyRVReal Yall P - condEntropyRVReal Yall Z P := by
    rw [mutualInfoRV_comm hZ hYall, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hYall hZ]
  simp_rw [hterm]
  rw [hall, Finset.sum_sub_distrib, condTotalCorrelationRVReal_def, totalCorrelationRVReal_univ hY]
  change (∑ i, shannonEntropyRVReal (Y i) P) - (∑ i, condEntropyRVReal (Y i) Z P) +
    ((∑ i, condEntropyRVReal (Y i) Z P) - condEntropyRVReal Yall Z P) = _
  ring

/-- **Discrete Conditional Capacity–Redundancy identity**:
$$\sum_{i \in \iota} I_{P,\mathbb{R}}(Z; Y_i \mid W) +
  \mathrm{TC}_{P,\mathbb{R}}(Y \mid (Z, W)) =
  I_{P,\mathbb{R}}(Z; Y \mid W) + \mathrm{TC}_{P,\mathbb{R}}(Y \mid W).$$ -/
theorem sum_condMutualInfoRVReal_add_condTotalCorrelationRVReal {Z : Ω → β} {Y : Π i, Ω → α i}
    {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P] (hZ : AEMeasurable Z P)
    (hY : ∀ i, AEMeasurable (Y i) P) (hW : AEMeasurable W P) :
    (∑ i : ι, condMutualInfoRVReal Z (Y i) W P) +
        condTotalCorrelationRVReal Y (fun ω ↦ (Z ω, W ω)) P =
      condMutualInfoRVReal Z (fun ω i ↦ Y i ω) W P + condTotalCorrelationRVReal Y W P := by
  let Yall : Ω → Π i, α i := fun ω i ↦ Y i ω
  have hYall : AEMeasurable Yall P := AEMeasurable.of_eval hY
  have hterm : ∀ i : ι,
      condMutualInfoRVReal Z (Y i) W P =
        condEntropyRVReal (Y i) W P - condEntropyRVReal (Y i) (fun ω ↦ (Z ω, W ω)) P :=
    fun i ↦ by
      rw [condMutualInfoRVReal_comm hZ (hY i) hW,
        condMutualInfoRVReal_eq_cond_sub (hY i) hZ hW]
  have hall : condMutualInfoRVReal Z Yall W P =
      condEntropyRVReal Yall W P - condEntropyRVReal Yall (fun ω ↦ (Z ω, W ω)) P := by
    rw [condMutualInfoRVReal_comm hZ hYall hW,
      condMutualInfoRVReal_eq_cond_sub hYall hZ hW]
  simp_rw [hterm]
  rw [hall, Finset.sum_sub_distrib, condTotalCorrelationRVReal_def, condTotalCorrelationRVReal_def]
  change (∑ i, condEntropyRVReal (Y i) W P) -
    (∑ i, condEntropyRVReal (Y i) (fun ω ↦ (Z ω, W ω)) P) +
    ((∑ i, condEntropyRVReal (Y i) (fun ω ↦ (Z ω, W ω)) P) -
      condEntropyRVReal Yall (fun ω ↦ (Z ω, W ω)) P) = _
  ring

/-- **Discrete Conditional Capacity–Redundancy upper bound**:
$$\sum_{i \in \iota} I_{P,\mathbb{R}}(Z; Y_i \mid W) \le
  I_{P,\mathbb{R}}(Z; Y \mid W) + \mathrm{TC}_{P,\mathbb{R}}(Y \mid W).$$ -/
theorem sum_condMutualInfoRVReal_le_add_condTotalCorrelationRVReal {Z : Ω → β} {Y : Π i, Ω → α i}
    {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P] (hZ : AEMeasurable Z P)
    (hY : ∀ i, AEMeasurable (Y i) P) (hW : AEMeasurable W P) :
    (∑ i : ι, condMutualInfoRVReal Z (Y i) W P) ≤
      condMutualInfoRVReal Z (fun ω i ↦ Y i ω) W P + condTotalCorrelationRVReal Y W P :=
  by linarith [sum_condMutualInfoRVReal_add_condTotalCorrelationRVReal hZ hY hW,
    condTotalCorrelationRVReal_nonneg_of_singleton hY (hZ.prodMk hW)]

/-- **Discrete partition grouping identity** for `totalCorrelationReal`:
$$\mathrm{TC}_{\mathbb{R}}(\mu) = \mathrm{TC}_{\mathbb{R}}(\mu_{\mathrm{grp}}) +
  \sum_{k \in \kappa} \mathrm{TC}_{\mathbb{R}}(\mu_k).$$ -/
theorem totalCorrelationReal_eq_grouping_add_sum (c : ι → κ) (μ : Measure (Π i, α i)) :
    totalCorrelationReal μ Finset.univ =
      totalCorrelationReal (μ.map (piFiberEquiv c α)) Finset.univ +
        ∑ k : κ,
          totalCorrelationReal (μ.map fun x (j : {i : ι // c i = k}) ↦ x j.1) Finset.univ := by
  classical
  have heval_k : ∀ k : κ,
      (μ.map (piFiberEquiv c α)).map (Function.eval k) =
        μ.map fun x (j : {i : ι // c i = k}) ↦ x j.1 :=
    fun k ↦ by
      rw [Measure.map_map (measurable_pi_apply k) (piFiberEquiv c α).measurable]
      congr 1
      funext x j
      exact piFiberEquiv_apply c α x k j
  have heval_kj : ∀ (k : κ) (j : {i : ι // c i = k}),
      (μ.map fun x (j : {i : ι // c i = k}) ↦ x j.1).map (Function.eval j) =
        μ.map (Function.eval j.1) := fun k j ↦ by
    rw [Measure.map_map (measurable_pi_apply j) (by fun_prop)]
    rfl
  rw [totalCorrelationReal_univ, totalCorrelationReal_univ,
    shannonEntropyReal_map_equiv (piFiberEquiv c α) μ]
  simp_rw [heval_k, totalCorrelationReal_univ, heval_kj]
  rw [Finset.sum_sub_distrib, sub_add_sub_cancel',
    ← Fintype.sum_fiberwise c (fun i ↦ shannonEntropyReal (μ.map (Function.eval i)))]

/-- **Discrete partition grouping identity** for random variables `totalCorrelationRVReal`. -/
theorem totalCorrelationRVReal_eq_grouping_add_sum (c : ι → κ) {Y : Π i, Ω → α i}
    {P : Measure Ω} (hY : ∀ i, AEMeasurable (Y i) P) :
    totalCorrelationRVReal Y P Finset.univ =
      totalCorrelationRVReal (fun k ω (j : {i : ι // c i = k}) ↦ Y j.1 ω) P Finset.univ +
        ∑ k : κ,
          totalCorrelationRVReal (fun (j : {i : ι // c i = k}) ↦ Y j.1) P Finset.univ := by
  classical
  have hYall : AEMeasurable (fun ω i ↦ Y i ω) P := AEMeasurable.of_eval hY
  have hgrp : (P.map fun ω i ↦ Y i ω).map (piFiberEquiv c α) =
      P.map fun ω k (j : {i : ι // c i = k}) ↦ Y j.1 ω := by
    rw [AEMeasurable.map_map_of_aemeasurable (piFiberEquiv c α).measurable.aemeasurable hYall]
    congr 1
    funext ω k j
    exact piFiberEquiv_apply c α (fun i ↦ Y i ω) k j
  have hfib : ∀ k : κ,
      ((P.map fun ω i ↦ Y i ω).map fun x (j : {i : ι // c i = k}) ↦ x j.1) =
        P.map fun ω (j : {i : ι // c i = k}) ↦ Y j.1 ω := fun k ↦ by
    rw [AEMeasurable.map_map_of_aemeasurable
      (Measurable.of_eval fun j ↦ measurable_pi_apply j.1).aemeasurable hYall]
    rfl
  have hfib_tc : ∀ k : κ,
      totalCorrelationRVReal (fun (j : {i : ι // c i = k}) ↦ Y j.1) P Finset.univ =
        totalCorrelationReal (P.map fun ω (j : {i : ι // c i = k}) ↦ Y j.1 ω) Finset.univ :=
    fun k ↦ totalCorrelationRVReal_eq_totalCorrelationReal (fun j ↦ hY j.1) Finset.univ
  rw [totalCorrelationRVReal_eq_totalCorrelationReal hY Finset.univ,
    totalCorrelationRVReal_eq_totalCorrelationReal
      (fun k ↦ AEMeasurable.of_eval fun (j : {i : ι // c i = k}) ↦ hY j.1) Finset.univ,
    totalCorrelationReal_eq_grouping_add_sum c (P.map fun ω i ↦ Y i ω), hgrp]
  simp_rw [hfib_tc, hfib]

/-- **Discrete conditional partition grouping identity** for `condTotalCorrelationRVReal`. -/
theorem condTotalCorrelationRVReal_eq_grouping_add_sum (c : ι → κ) {Y : Π i, Ω → α i}
    {W : Ω → γ} {P : Measure Ω} (hY : ∀ i, AEMeasurable (Y i) P)
    (hW : AEMeasurable W P) :
    condTotalCorrelationRVReal Y W P =
      condTotalCorrelationRVReal (fun k ω (j : {i : ι // c i = k}) ↦ Y j.1 ω) W P +
        ∑ k : κ, condTotalCorrelationRVReal (fun (j : {i : ι // c i = k}) ↦ Y j.1) W P := by
  have hfun : (fun ω k (j : {i : ι // c i = k}) ↦ Y j.1 ω) =
      (piFiberEquiv c α) ∘ fun ω i ↦ Y i ω := by
    funext ω k j
    exact (piFiberEquiv_apply c α (fun i ↦ Y i ω) k j).symm
  rw [condTotalCorrelationRVReal_def, condTotalCorrelationRVReal_def]
  simp_rw [condTotalCorrelationRVReal_def]
  rw [Finset.sum_sub_distrib, sub_add_sub_cancel',
    ← Fintype.sum_fiberwise c (fun i ↦ condEntropyRVReal (Y i) W P)]
  congr 1
  rw [hfun]
  exact (condEntropyRVReal_comp_equiv_left (piFiberEquiv c α) (AEMeasurable.of_eval hY) hW).symm

end CapacityRedundancyAndGrouping

/-- **Discrete Capacity–Redundancy upper bound**:
$$\sum_{i \in \iota} I_{P,\mathbb{R}}(Z; Y_i) \le
  I_{P,\mathbb{R}}(Z; Y) + \mathrm{TC}_{P,\mathbb{R}}(Y).$$ -/
theorem sum_toReal_mutualInfoRV_le_add_totalCorrelationRVReal {Ω ι β : Type*} [MeasurableSpace Ω]
    [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {Z : Ω → β} {Y : Π i, Ω → α i}
    {P : Measure Ω} [IsProbabilityMeasure P] (hZ : AEMeasurable Z P)
    (hY : ∀ i, AEMeasurable (Y i) P) :
    (∑ i : ι, (mutualInfoRV Z (Y i) P).toReal) ≤
      (mutualInfoRV Z (fun ω i ↦ Y i ω) P).toReal + totalCorrelationRVReal Y P Finset.univ := by
  classical
  let _ := Fintype.ofFinite β
  linarith [sum_toReal_mutualInfoRV_add_condTotalCorrelationRVReal hZ hY,
    condTotalCorrelationRVReal_nonneg_of_singleton hY hZ]

section Witnesses

/-- Non-vacuity witness for discrete total correlation: on `Fin 3 → Bool`,
`diagonalTripleBoolMeasure` has `totalCorrelationReal _ Finset.univ = 2 * Real.log 2 > 0`, while
the product of uniform `Bool` measures has `totalCorrelationReal _ Finset.univ = 0`. -/
theorem exists_totalCorrelationReal_pos_and_zero :
    (∃ μ : Measure (Fin 3 → Bool), IsProbabilityMeasure μ ∧
        0 < totalCorrelationReal μ Finset.univ ∧
        totalCorrelationReal μ Finset.univ = 2 * Real.log 2) ∧
      (∃ μ : Measure (Fin 3 → Bool), IsProbabilityMeasure μ ∧
        totalCorrelationReal μ Finset.univ = 0) := by
  refine ⟨⟨diagonalTripleBoolMeasure, inferInstance, ?_, ?_⟩,
    ⟨Measure.pi fun _ : Fin 3 ↦ uniformBoolMeasure, inferInstance, ?_⟩⟩
  · rw [← toReal_multiInfo_eq_totalCorrelationReal, multiInfo_diagonalTripleBoolMeasure,
      ENNReal.toReal_ofReal (mul_nonneg zero_le_two (Real.log_nonneg one_le_two))]
    exact mul_pos zero_lt_two (Real.log_pos one_lt_two)
  · rw [← toReal_multiInfo_eq_totalCorrelationReal, multiInfo_diagonalTripleBoolMeasure,
      ENNReal.toReal_ofReal (mul_nonneg zero_le_two (Real.log_nonneg one_le_two))]
  · rw [← toReal_multiInfo_eq_totalCorrelationReal, multiInfo_pi, ENNReal.toReal_zero]

/-- Non-vacuity witness for discrete conditional total correlation on `Bool` with
`uniformBoolMeasure`: conditioning the replicated triple `Y i b = b` on `Unit` gives
`2 * Real.log 2 > 0`, while conditioning on `id : Bool → Bool` gives `0`. -/
theorem exists_condTotalCorrelationRVReal_pos_and_zero :
    (∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
        (Y : Fin 3 → Bool → Bool) (W : Bool → Unit),
        0 < condTotalCorrelationRVReal Y W P ∧
        condTotalCorrelationRVReal Y W P = 2 * Real.log 2) ∧
      (∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
        (Y : Fin 3 → Bool → Bool) (Z : Bool → Bool),
        condTotalCorrelationRVReal Y Z P = 0) := by
  let Y : Fin 3 → Bool → Bool := fun _ b ↦ b
  have h1 : condTotalCorrelationRVReal Y (fun _ : Bool ↦ ()) uniformBoolMeasure =
      2 * Real.log 2 := by
    rw [← toReal_condMultiInfoRV_eq_condTotalCorrelationRVReal (fun _ ↦ by fun_prop) (by fun_prop),
      condMultiInfoRV_const_unit (fun _ ↦ by fun_prop), ← diagonalTripleBoolMeasure_def,
      multiInfo_diagonalTripleBoolMeasure,
      ENNReal.toReal_ofReal (mul_nonneg zero_le_two (Real.log_nonneg one_le_two))]
  have h2 : condTotalCorrelationRVReal Y id uniformBoolMeasure = 0 := by
    rw [← toReal_condMultiInfoRV_eq_condTotalCorrelationRVReal (fun _ ↦ by fun_prop) (by fun_prop)]
    have hcomp : (fun b (_ : Fin 3) ↦ b) = (fun b (_ : Fin 3) ↦ b) ∘ (id : Bool → Bool) := rfl
    have hcd : condDistrib (fun b (_ : Fin 3) ↦ b) (id : Bool → Bool) uniformBoolMeasure
        =ᵐ[uniformBoolMeasure.map id]
          Kernel.deterministic (fun b (_ : Fin 3) ↦ b) (by fun_prop) := by
      conv_lhs => rw [hcomp]
      exact condDistrib_comp_self measurable_id.aemeasurable (by fun_prop)
    have hcd_i : ∀ i : Fin 3,
        condDistrib (Y i) (id : Bool → Bool) uniformBoolMeasure =ᵐ[uniformBoolMeasure.map id]
          Kernel.deterministic id measurable_id := fun i ↦ by
      have hi : Y i = id ∘ (id : Bool → Bool) := rfl
      conv_lhs => rw [hi]
      exact condDistrib_comp_self measurable_id.aemeasurable measurable_id
    have hall_i : ∀ᵐ b ∂(uniformBoolMeasure.map id), ∀ i : Fin 3,
        condDistrib (Y i) (id : Bool → Bool) uniformBoolMeasure b = Measure.dirac b := by
      rw [ae_all_iff]
      intro i
      filter_upwards [hcd_i i] with b hb
      rw [hb, Kernel.deterministic_apply, id_eq]
    have h0 : condMultiInfoRV Y id uniformBoolMeasure = 0 := by
      rw [condMultiInfoRV_eq_zero_iff_condDistrib (fun _ ↦ by fun_prop) (by fun_prop)]
      filter_upwards [hcd, hall_i] with b hb hbi
      rw [hb, Kernel.deterministic_apply, kernelPi_apply']
      simp_rw [hbi]
      refine (Measure.pi_eq fun s _ ↦ ?_).symm
      simp_rw [Measure.dirac_apply]
      by_cases hmem : ∀ i : Fin 3, b ∈ s i
      · rw [Set.indicator_of_mem (fun i _ ↦ hmem i), Pi.one_apply]
        symm
        exact Finset.prod_eq_one fun i _ ↦ by rw [Set.indicator_of_mem (hmem i), Pi.one_apply]
      · push Not at hmem
        obtain ⟨i₀, hi₀⟩ := hmem
        rw [Set.indicator_of_notMem (fun h ↦ hi₀ (Set.mem_pi.1 h i₀ trivial))]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ 1)
    rw [h0, ENNReal.toReal_zero]
  exact ⟨⟨uniformBoolMeasure, inferInstance, Y, fun _ ↦ (), by linarith [Real.log_pos one_lt_two],
    h1⟩, ⟨uniformBoolMeasure, inferInstance, Y, id, h2⟩⟩

end Witnesses

end PaperLib.InformationTheory
