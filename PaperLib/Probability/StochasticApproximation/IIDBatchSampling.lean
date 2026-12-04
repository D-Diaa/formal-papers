module

public import PaperLib.Probability.StochasticApproximation.BatchSampling
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.UniformOn

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Independent and Identically Distributed Without-Replacement Mini-Batch Sequences

This module constructs the canonical infinite product probability measure modeling an
independent and identically distributed (i.i.d.) sequence of uniform without-replacement
`b`-element mini-batches drawn from a finite population `S : Finset α`:

1. **Product measure definition and probability-measure API**:
   `ProbabilityTheory.iidPowersetCardMeasure` is defined on `ℕ → Finset α` via
   `MeasureTheory.Measure.infinitePi` with marginal
   `uniformOn (S.powersetCard b : Set (Finset α))` at every step `k : ℕ`, with definitional
   lemma `ProbabilityTheory.iidPowersetCardMeasure_def`, probability-measure theorem
   `ProbabilityTheory.isProbabilityMeasure_iidPowersetCardMeasure` (`b ≤ #S`), coordinate
   independence `ProbabilityTheory.iIndepFun_eval_iidPowersetCardMeasure`, measure-preserving
   evaluation `ProbabilityTheory.measurePreserving_eval_iidPowersetCardMeasure`, marginal
   pushforward identity `ProbabilityTheory.map_eval_iidPowersetCardMeasure`, and almost-sure
   support in `S.powersetCard b` (`ProbabilityTheory.ae_mem_powersetCard_iidPowersetCardMeasure`).
2. **Coordinate integrability, $L^p$ membership, and moment identities**:
   for every `k : ℕ` and any function `f : Finset α → E`, `fun ω ↦ f (ω k)` lies in $L^p$ for
   all `p : ℝ≥0∞` (`ProbabilityTheory.memLp_eval_iidPowersetCardMeasure`) and is Bochner
   integrable (`ProbabilityTheory.integrable_eval_iidPowersetCardMeasure`), with exact integral
   `ProbabilityTheory.integral_eval_iidPowersetCardMeasure`. Specializing to
   `ProbabilityTheory.miniBatchAvg` yields unbiasedness
   (`ProbabilityTheory.integral_miniBatchAvg_iidPowersetCardMeasure`), exact variance
   (`ProbabilityTheory.integral_norm_miniBatchAvg_sub_sq_iidPowersetCardMeasure` for `2 ≤ #S`),
   and the universal variance upper bound
   `ProbabilityTheory.integral_norm_miniBatchAvg_sub_sq_iidPowersetCardMeasure_le` (`1 ≤ b ≤ #S`).
3. **Nontrivial witness**: `ProbabilityTheory.exists_nontrivial_iidPowersetCardMeasure_strict_sub`
   exhibits a non-degenerate concrete instance on `Fin 3` with `S = Finset.univ` and `b = 2`
   (`1 ≤ b < #S`), showing positive variance `1 / 6` and non-constancy of every coordinate `ω k`.

All results in this module are proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.iidPowersetCardMeasure`, `ProbabilityTheory.iidPowersetCardMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_iidPowersetCardMeasure`,
  `ProbabilityTheory.iIndepFun_eval_iidPowersetCardMeasure`,
  `ProbabilityTheory.measurePreserving_eval_iidPowersetCardMeasure`,
  `ProbabilityTheory.map_eval_iidPowersetCardMeasure`,
  `ProbabilityTheory.ae_mem_powersetCard_iidPowersetCardMeasure`.
* `ProbabilityTheory.memLp_eval_iidPowersetCardMeasure`,
  `ProbabilityTheory.integrable_eval_iidPowersetCardMeasure`,
  `ProbabilityTheory.integral_eval_iidPowersetCardMeasure`,
  `ProbabilityTheory.integral_miniBatchAvg_iidPowersetCardMeasure`,
  `ProbabilityTheory.integral_norm_miniBatchAvg_sub_sq_iidPowersetCardMeasure`,
  `ProbabilityTheory.integral_norm_miniBatchAvg_sub_sq_iidPowersetCardMeasure_le`.
* `ProbabilityTheory.exists_nontrivial_iidPowersetCardMeasure_strict_sub`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

section IIDMeasureDefs

variable {α : Type*} [MeasurableSpace (Finset α)]

/-- The infinite product measure on `ℕ → Finset α` whose coordinates are independent and uniformly
distributed over the `b`-element subsets `S.powersetCard b` of a finite population `S : Finset α`.
-/
def iidPowersetCardMeasure (S : Finset α) (b : ℕ) : Measure (ℕ → Finset α) :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformOn (S.powersetCard b : Set (Finset α)))

/-- Definitional expansion of `ProbabilityTheory.iidPowersetCardMeasure` as an infinite product
measure. -/
theorem iidPowersetCardMeasure_def (S : Finset α) (b : ℕ) :
    iidPowersetCardMeasure S b =
      Measure.infinitePi (fun _ : ℕ ↦ uniformOn (S.powersetCard b : Set (Finset α))) := by
  rfl

end IIDMeasureDefs

section IIDMeasureProperties

private lemma uniformOn_finset_eq_smul_sum_dirac {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (A : Finset Ω) :
    uniformOn (A : Set Ω) = (#A : ℝ≥0∞)⁻¹ • ∑ x ∈ A, Measure.dirac x := by
  classical
  ext s hs
  have hsum_dirac : (∑ x ∈ A, Measure.dirac x) s = ∑ x ∈ A, Measure.dirac x s := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert a B ha ih => simp [Finset.sum_insert ha, ih]
  rw [uniformOn, cond_apply A.measurableSet, Measure.count_apply_finset,
    smul_apply, hsum_dirac, smul_eq_mul]
  congr 1
  have hf : ((A.filter (· ∈ s) : Finset Ω) : Set Ω) = (A : Set Ω) ∩ s := by ext x; simp
  rw [← hf, Measure.count_apply_finset, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    by_cases hx : x ∈ s <;> simp [Measure.dirac_apply' _ hs, hx]

private lemma integrable_uniformOn_finset {Ω F : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [NormedAddCommGroup F] {A : Finset Ω} (hA : A.Nonempty)
    (f : Ω → F) :
    Integrable f (uniformOn (A : Set Ω)) := by
  rw [uniformOn_finset_eq_smul_sum_dirac]
  have hsum : Integrable f (∑ x ∈ A, Measure.dirac x) :=
    integrable_finsetSum_measure.mpr (fun x _ ↦ integrable_dirac (by simp))
  have hinv : (#A : ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hA.card_pos.ne')
  exact hsum.smul_measure hinv

variable {α : Type*} [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]

/-- For `b ≤ #S`, `ProbabilityTheory.iidPowersetCardMeasure S b` is a probability measure on
`ℕ → Finset α`. -/
theorem isProbabilityMeasure_iidPowersetCardMeasure {S : Finset α} {b : ℕ} (hbS : b ≤ #S) :
    IsProbabilityMeasure (iidPowersetCardMeasure S b) := by
  let _ : IsProbabilityMeasure (uniformOn (S.powersetCard b : Set (Finset α))) :=
    isProbabilityMeasure_uniformOn_finset (Finset.powersetCard_nonempty.mpr hbS)
  rw [iidPowersetCardMeasure_def]
  infer_instance

/-- **Coordinate independence**: under `ProbabilityTheory.iidPowersetCardMeasure S b` (`b ≤ #S`),
the coordinate mini-batch evaluations `k ↦ (ω ↦ ω k)` form an independent family of random
subsets. -/
theorem iIndepFun_eval_iidPowersetCardMeasure {S : Finset α} {b : ℕ} (hbS : b ≤ #S) :
    iIndepFun (fun (k : ℕ) (ω : ℕ → Finset α) ↦ ω k) (iidPowersetCardMeasure S b) := by
  let _ : IsProbabilityMeasure (uniformOn (S.powersetCard b : Set (Finset α))) :=
    isProbabilityMeasure_uniformOn_finset (Finset.powersetCard_nonempty.mpr hbS)
  rw [iidPowersetCardMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ (B : Finset α) ↦ B) (fun _ ↦ measurable_id)

/-- For every `k : ℕ` and `b ≤ #S`, coordinate evaluation `ω ↦ ω k` is measure-preserving from
`ProbabilityTheory.iidPowersetCardMeasure S b` to `uniformOn (S.powersetCard b : Set (Finset α))`.
-/
theorem measurePreserving_eval_iidPowersetCardMeasure {S : Finset α} {b : ℕ} (hbS : b ≤ #S)
    (k : ℕ) :
    MeasurePreserving (fun ω : ℕ → Finset α ↦ ω k) (iidPowersetCardMeasure S b)
      (uniformOn (S.powersetCard b : Set (Finset α))) := by
  let _ : IsProbabilityMeasure (uniformOn (S.powersetCard b : Set (Finset α))) :=
    isProbabilityMeasure_uniformOn_finset (Finset.powersetCard_nonempty.mpr hbS)
  rw [iidPowersetCardMeasure_def]
  exact measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ uniformOn (S.powersetCard b : Set (Finset α))) k

/-- **Coordinate marginal law**: for every `k : ℕ` and `b ≤ #S`, pushing
`ProbabilityTheory.iidPowersetCardMeasure S b` forward by `ω ↦ ω k` recovers
`uniformOn (S.powersetCard b : Set (Finset α))`. -/
theorem map_eval_iidPowersetCardMeasure {S : Finset α} {b : ℕ} (hbS : b ≤ #S) (k : ℕ) :
    (iidPowersetCardMeasure S b).map (fun ω ↦ ω k) =
      uniformOn (S.powersetCard b : Set (Finset α)) :=
  (measurePreserving_eval_iidPowersetCardMeasure hbS k).map_eq

/-- **Almost-sure support**: under `ProbabilityTheory.iidPowersetCardMeasure S b` (`b ≤ #S`),
every coordinate `ω k` lies in `S.powersetCard b` almost surely simultaneously for all `k : ℕ`.
-/
theorem ae_mem_powersetCard_iidPowersetCardMeasure {S : Finset α} {b : ℕ} (hbS : b ≤ #S) :
    ∀ᵐ ω ∂(iidPowersetCardMeasure S b), ∀ k : ℕ, ω k ∈ S.powersetCard b := by
  rw [ae_all_iff]
  intro k
  rw [ae_iff]
  have hmeas : MeasurableSet ((S.powersetCard b : Set (Finset α))ᶜ) :=
    (S.powersetCard b).finite_toSet.measurableSet.compl
  change (iidPowersetCardMeasure S b)
    ((fun ω : ℕ → Finset α ↦ ω k) ⁻¹' (S.powersetCard b : Set (Finset α))ᶜ) = 0
  rw [← Measure.map_apply (measurable_pi_apply k) hmeas, map_eval_iidPowersetCardMeasure hbS k,
    uniformOn_eq_zero_iff (S.powersetCard b).finite_toSet, Set.inter_compl_self]

end IIDMeasureProperties

section IIDMeasureIntegrals

variable {α E : Type*} [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]

/-- For any `b ≤ #S`, `k : ℕ`, `p : ℝ≥0∞`, and `f : Finset α → E`, the coordinate composite
`ω ↦ f (ω k)` belongs to $L^p$ under `ProbabilityTheory.iidPowersetCardMeasure S b`. -/
theorem memLp_eval_iidPowersetCardMeasure [NormedAddCommGroup E] {S : Finset α} {b : ℕ}
    (hbS : b ≤ #S) (k : ℕ) (f : Finset α → E) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ f (ω k)) p (iidPowersetCardMeasure S b) := by
  let _ : IsProbabilityMeasure (iidPowersetCardMeasure S b) :=
    isProbabilityMeasure_iidPowersetCardMeasure hbS
  have hA : (S.powersetCard b).Nonempty := Finset.powersetCard_nonempty.mpr hbS
  have hf_aesm : AEStronglyMeasurable f ((iidPowersetCardMeasure S b).map (fun ω ↦ ω k)) := by
    rw [map_eval_iidPowersetCardMeasure hbS k]
    exact (integrable_uniformOn_finset hA f).aestronglyMeasurable
  have hcomp_aesm : AEStronglyMeasurable (fun ω ↦ f (ω k)) (iidPowersetCardMeasure S b) :=
    hf_aesm.comp_aemeasurable (measurable_pi_apply k).aemeasurable
  let M : ℝ := (S.powersetCard b).sup' hA (fun B ↦ ‖f B‖)
  refine MemLp.of_bound hcomp_aesm M ?_
  filter_upwards [ae_mem_powersetCard_iidPowersetCardMeasure hbS] with ω hω
  exact Finset.le_sup' (fun B ↦ ‖f B‖) (hω k)

/-- For any `b ≤ #S`, `k : ℕ`, and `f : Finset α → E`, the coordinate composite `ω ↦ f (ω k)` is
Bochner integrable under `ProbabilityTheory.iidPowersetCardMeasure S b`. -/
theorem integrable_eval_iidPowersetCardMeasure [NormedAddCommGroup E] {S : Finset α} {b : ℕ}
    (hbS : b ≤ #S) (k : ℕ) (f : Finset α → E) :
    Integrable (fun ω ↦ f (ω k)) (iidPowersetCardMeasure S b) :=
  memLp_one_iff_integrable.mp (memLp_eval_iidPowersetCardMeasure hbS k f 1)

/-- **Marginal Bochner expectation**: for any `b ≤ #S`, `k : ℕ`, and `f : Finset α → E`, the
expectation of `ω ↦ f (ω k)` under `ProbabilityTheory.iidPowersetCardMeasure S b` equals the
uniform average `(Nat.choose #S b : ℝ)⁻¹ • ∑ B ∈ S.powersetCard b, f B`. -/
theorem integral_eval_iidPowersetCardMeasure [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {S : Finset α} {b : ℕ} (hbS : b ≤ #S) (k : ℕ) (f : Finset α → E) :
    ∫ ω, f (ω k) ∂(iidPowersetCardMeasure S b) =
      (Nat.choose #S b : ℝ)⁻¹ • ∑ B ∈ S.powersetCard b, f B := by
  have hA : (S.powersetCard b).Nonempty := Finset.powersetCard_nonempty.mpr hbS
  have hf_aesm : AEStronglyMeasurable f ((iidPowersetCardMeasure S b).map (fun ω ↦ ω k)) := by
    rw [map_eval_iidPowersetCardMeasure hbS k]
    exact (integrable_uniformOn_finset hA f).aestronglyMeasurable
  rw [← integral_map (measurable_pi_apply k).aemeasurable hf_aesm,
    map_eval_iidPowersetCardMeasure hbS k, integral_uniformOn_finset hA f,
    Finset.card_powersetCard]

/-- **Coordinate unbiasedness of `miniBatchAvg`**: for `1 ≤ b ≤ #S`, `v : α → E`, and `k : ℕ`,
the expectation of `ω ↦ miniBatchAvg v (ω k)` under
`ProbabilityTheory.iidPowersetCardMeasure S b` equals the population mean `miniBatchAvg v S`. -/
theorem integral_miniBatchAvg_iidPowersetCardMeasure [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {S : Finset α} {b : ℕ} (hb1 : 1 ≤ b) (hbS : b ≤ #S) (v : α → E) (k : ℕ) :
    ∫ ω, miniBatchAvg v (ω k) ∂(iidPowersetCardMeasure S b) = miniBatchAvg v S := by
  rw [integral_eval_iidPowersetCardMeasure hbS k (miniBatchAvg v)]
  exact miniBatchAvg_powersetCard_eq hb1 hbS v

/-- **Exact coordinate without-replacement variance**: for `1 ≤ b ≤ #S`, `2 ≤ #S`, `v : α → E` in
a real inner product space, and `k : ℕ`, the second-moment variance of `miniBatchAvg v (ω k)`
under `ProbabilityTheory.iidPowersetCardMeasure S b` equals the population variance scaled by the
finite-population correction `(#S - b) / ((#S - 1) * b)`. -/
theorem integral_norm_miniBatchAvg_sub_sq_iidPowersetCardMeasure [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Finset α} {b : ℕ} (hb1 : 1 ≤ b) (hbS : b ≤ #S) (hS2 : 2 ≤ #S)
    (v : α → E) (k : ℕ) :
    ∫ ω, ‖miniBatchAvg v (ω k) - miniBatchAvg v S‖ ^ 2 ∂(iidPowersetCardMeasure S b) =
      ((#S - b : ℝ) / ((#S - 1 : ℝ) * b)) *
        ((#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2) := by
  rw [integral_eval_iidPowersetCardMeasure hbS k
    (fun B ↦ ‖miniBatchAvg v B - miniBatchAvg v S‖ ^ 2), smul_eq_mul]
  exact inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq hb1 hbS hS2 v

/-- **Universal coordinate without-replacement variance upper bound**: for `1 ≤ b ≤ #S`,
`v : α → E` in a real inner product space, and `k : ℕ`, the variance of `miniBatchAvg v (ω k)`
under `ProbabilityTheory.iidPowersetCardMeasure S b` is at most
`((#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2) / b`. -/
theorem integral_norm_miniBatchAvg_sub_sq_iidPowersetCardMeasure_le [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Finset α} {b : ℕ} (hb1 : 1 ≤ b) (hbS : b ≤ #S) (v : α → E)
    (k : ℕ) :
    ∫ ω, ‖miniBatchAvg v (ω k) - miniBatchAvg v S‖ ^ 2 ∂(iidPowersetCardMeasure S b) ≤
      ((#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2) / (b : ℝ) := by
  rw [integral_eval_iidPowersetCardMeasure hbS k
    (fun B ↦ ‖miniBatchAvg v B - miniBatchAvg v S‖ ^ 2), smul_eq_mul]
  exact inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_le hb1 hbS v

end IIDMeasureIntegrals

section Witness

/-- **Nontrivial witness for i.i.d. without-replacement mini-batch sampling**: on `Fin 3` with
`S = Finset.univ`, `b = 2` (`1 ≤ b < #S`), and `v i = (i : ℝ)`,
`ProbabilityTheory.iidPowersetCardMeasure S b` is a probability measure with independent
coordinates `ω ↦ ω k`, each coordinate mini-batch average is unbiased for `miniBatchAvg v S` with
strictly positive variance `1 / 6`, and no coordinate is almost surely constant. -/
theorem exists_nontrivial_iidPowersetCardMeasure_strict_sub :
    ∃ (v : Fin 3 → ℝ),
      let S : Finset (Fin 3) := Finset.univ
      let b : ℕ := 2
      let μ : Measure (ℕ → Finset (Fin 3)) := iidPowersetCardMeasure S b
      1 ≤ b ∧ b < #S ∧
      IsProbabilityMeasure μ ∧
      iIndepFun (fun (k : ℕ) (ω : ℕ → Finset (Fin 3)) ↦ ω k) μ ∧
      (∀ k : ℕ, ∫ ω, miniBatchAvg v (ω k) ∂μ = miniBatchAvg v S) ∧
      (∀ k : ℕ, ∫ ω, ‖miniBatchAvg v (ω k) - miniBatchAvg v S‖ ^ 2 ∂μ = 1 / 6) ∧
      (∀ k : ℕ, ¬ ∃ B₀ : Finset (Fin 3), ∀ᵐ ω ∂μ, ω k = B₀) := by
  let S : Finset (Fin 3) := Finset.univ
  let b : ℕ := 2
  let μ : Measure (ℕ → Finset (Fin 3)) := iidPowersetCardMeasure S b
  let v : Fin 3 → ℝ := fun i ↦ (i : ℝ)
  have hS_card : #S = 3 := by decide
  have hbS : b ≤ #S := by omega
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_iidPowersetCardMeasure hbS
  have hindep : iIndepFun (fun (k : ℕ) (ω : ℕ → Finset (Fin 3)) ↦ ω k) μ :=
    iIndepFun_eval_iidPowersetCardMeasure hbS
  have havg : miniBatchAvg v S = 1 := by
    rw [miniBatchAvg_def, hS_card, Fin.sum_univ_three]
    norm_num [v, smul_eq_mul]
  have hpop : (#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2 = 2 / 3 := by
    rw [hS_card, havg, Fin.sum_univ_three]
    norm_num [v]
  have hmean : ∀ k : ℕ, ∫ ω, miniBatchAvg v (ω k) ∂μ = miniBatchAvg v S := fun k ↦
    integral_miniBatchAvg_iidPowersetCardMeasure (by omega) hbS v k
  have hvar : ∀ k : ℕ, ∫ ω, ‖miniBatchAvg v (ω k) - miniBatchAvg v S‖ ^ 2 ∂μ = 1 / 6 := by
    intro k
    rw [integral_norm_miniBatchAvg_sub_sq_iidPowersetCardMeasure (by omega) hbS (by omega) v k,
      hpop, hS_card]
    norm_num
  have hnondeg : ∀ k : ℕ, ¬ ∃ B₀ : Finset (Fin 3), ∀ᵐ ω ∂μ, ω k = B₀ := by
    intro k ⟨B₀, hB₀⟩
    have hfull : μ {ω : ℕ → Finset (Fin 3) | ω k = B₀} = 1 := by
      rw [← prob_compl_eq_zero_iff (measurableSet_eq_fun (measurable_pi_apply k) measurable_const)]
      simpa [ae_iff, Set.compl_ofPred] using hB₀
    have hmap : μ {ω : ℕ → Finset (Fin 3) | ω k = B₀} =
        uniformOn (S.powersetCard b : Set (Finset (Fin 3))) ({B₀} : Set (Finset (Fin 3))) := by
      have hpre : {ω : ℕ → Finset (Fin 3) | ω k = B₀} =
          (fun ω : ℕ → Finset (Fin 3) ↦ ω k) ⁻¹' ({B₀} : Set (Finset (Fin 3))) := rfl
      rw [hpre, ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton B₀),
        map_eval_iidPowersetCardMeasure hbS k]
    have hle :
        uniformOn (S.powersetCard b : Set (Finset (Fin 3))) ({B₀} : Set (Finset (Fin 3))) ≤
          (3 : ℝ≥0∞)⁻¹ := by
      classical
      rw [show ({B₀} : Set (Finset (Fin 3))) = (({B₀} : Finset (Finset (Fin 3))) :
          Set (Finset (Fin 3))) by simp, uniformOn_apply_finset,
        Finset.card_powersetCard, hS_card]
      have hcard_inter : #((S.powersetCard b) ∩ ({B₀} : Finset (Finset (Fin 3)))) ≤ 1 := by
        simpa using Finset.card_le_card (Finset.inter_subset_right :
          (S.powersetCard b) ∩ {B₀} ⊆ {B₀})
      have hnum : (#((S.powersetCard b) ∩ ({B₀} : Finset (Finset (Fin 3)))) : ℝ≥0∞) ≤ 1 := by
        exact_mod_cast hcard_inter
      have hden : (Nat.choose 3 2 : ℝ≥0∞) = 3 := by norm_num
      rw [hden, ENNReal.div_eq_inv_mul]
      simpa using mul_le_mul_right hnum (3 : ℝ≥0∞)⁻¹
    rw [← hmap, hfull] at hle
    have hlt : (3 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
    exact (not_le_of_gt hlt) hle
  exact ⟨v, by omega, by rw [hS_card]; omega, hprob, hindep, hmean, hvar, hnondeg⟩

end Witness

end ProbabilityTheory
