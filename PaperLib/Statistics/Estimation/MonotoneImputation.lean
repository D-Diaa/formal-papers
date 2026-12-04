/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Estimation.ImputationModel
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.Prod

import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Monotone Missing-Data Patterns and Sequential Imputation Models

Order-theoretic infrastructure for monotone (dropout) missing-data response patterns on `Fin d`,
sequential coordinate-filling Markov kernel composition, nearest-case missing-value (NCMV) and
available-case missing-value (ACMV) marginal consistency classes, and the sequential NCMV and ACMV
imputation models under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.Statistics.monotonePattern`, `PaperLib.Statistics.IsMonotoneMissingPattern`,
  `PaperLib.Statistics.IsMonotoneMissing`, `PaperLib.Statistics.dropoutTime`: monotone prefix
  patterns $\{j : \mathrm{Fin}\,d \mid j < t\}$, downward-closure characterization, dropout
  times $T = |R|$, and event identifications $\{T = t\}$ and $\{T \ge t\}$.
- `PaperLib.Statistics.ImputationModel.sequentialStepKernel`,
  `PaperLib.Statistics.ImputationModel.sequentialPrefixKernel`,
  `PaperLib.Statistics.ImputationModel.ofSequentialKernels`,
  `PaperLib.Statistics.ImputationModel.marginalKernel_ofSequentialKernels_monotone`,
  `PaperLib.Statistics.ImputationModel.marginalKernel_ofSequentialKernels_obsProjection`: inductive
  sequential Markov kernel builder updating missing coordinates in increasing order and its exact
  single-step marginal extraction identity on monotone prefix observations.
- `PaperLib.Statistics.HasNCMVMarginals`, `PaperLib.Statistics.HasACMVMarginals`,
  `PaperLib.Statistics.hasNCMVMarginals_iff_of_isFiniteMeasure`,
  `PaperLib.Statistics.hasACMVMarginals_iff_of_isFiniteMeasure`: NCMV and ACMV marginal consistency
  classes guarded against zero and infinite stratum measures, together with finite-measure
  specializations.
- `PaperLib.Statistics.ncmvImputationModel`, `PaperLib.Statistics.acmvImputationModel`,
  `PaperLib.Statistics.hasNCMVMarginals_ncmvImputationModel`,
  `PaperLib.Statistics.hasACMVMarginals_acmvImputationModel`: sequential nearest-case
  missing-value ($q_{\mathrm{NCMV}}$) and available-case missing-value ($q_{\mathrm{ACMV}}$)
  imputation models built from `condDistrib` and their marginal consistency theorems.

## References

- R. J. A. Little and D. B. Rubin, *Statistical Analysis with Missing Data*, 2nd ed., Wiley, 2002,
  `doi:10.1002/9781119013563`.
- D. B. Rubin, *Inference and missing data*, Biometrika 63 (1976), no. 3, 581–592,
  `doi:10.1093/biomet/63.3.581`.
-/

public section

open MeasureTheory ProbabilityTheory
open _root_.Statistics (ImputationModel obsProjection measurable_obsProjection)
open _root_.Statistics.ImputationModel (marginalKernel marginalKernel_apply)

namespace PaperLib.Statistics

/-! ### Monotone Missing-Data Patterns and Dropout Time -/

section MonotonePattern

/-- Monotone prefix response pattern `{j : Fin d | (j : ℕ) < t}`, representing observation of
the first `t` ordered variables. -/
def monotonePattern (d t : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < t

/-- Definitional unfolding of `PaperLib.Statistics.monotonePattern`. -/
lemma monotonePattern_def (d t : ℕ) :
    monotonePattern d t = Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < t := by rfl

@[simp]
lemma mem_monotonePattern_iff {d t : ℕ} {j : Fin d} :
    j ∈ monotonePattern d t ↔ (j : ℕ) < t := by
  simp [monotonePattern_def]

@[simp]
lemma monotonePattern_zero (d : ℕ) : monotonePattern d 0 = ∅ := by
  ext j
  simp

@[simp]
lemma monotonePattern_self (d : ℕ) : monotonePattern d d = Finset.univ := by
  ext j
  simp [j.isLt]

lemma card_monotonePattern_of_le {d t : ℕ} (ht : t ≤ d) :
    (monotonePattern d t).card = t := by
  have heq : monotonePattern d t = Finset.univ.image (Fin.castLE ht) := by
    ext j
    simp only [mem_monotonePattern_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hj
      exact ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
    · rintro ⟨k, rfl⟩
      exact k.isLt
  rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective ht), Finset.card_fin]

lemma monotonePattern_succ_eq_insert {d t : ℕ} (ht : t < d) :
    monotonePattern d (t + 1) = insert ⟨t, ht⟩ (monotonePattern d t) := by
  ext j
  simp only [mem_monotonePattern_iff, Finset.mem_insert, Fin.ext_iff, Nat.lt_succ_iff_lt_or_eq]
  tauto

lemma notMem_monotonePattern (d t : ℕ) (ht : t < d) :
    (⟨t, ht⟩ : Fin d) ∉ monotonePattern d t := by
  simp

lemma erase_monotonePattern_succ {d t : ℕ} (ht : t < d) :
    (monotonePattern d (t + 1)).erase ⟨t, ht⟩ = monotonePattern d t := by
  rw [monotonePattern_succ_eq_insert ht, Finset.erase_insert (notMem_monotonePattern d t ht)]

lemma monotonePattern_subset_iff {d t₁ t₂ : ℕ} (ht₁ : t₁ ≤ d) :
    monotonePattern d t₁ ⊆ monotonePattern d t₂ ↔ t₁ ≤ t₂ := by
  constructor
  · intro hsub
    by_contra hlt
    have hgt : t₂ < t₁ := Nat.lt_of_not_ge hlt
    have hk : t₂ < d := lt_of_lt_of_le hgt ht₁
    have hmem : (⟨t₂, hk⟩ : Fin d) ∈ monotonePattern d t₁ := by simp [hgt]
    have hmem2 := hsub hmem
    simp at hmem2
  · intro hle j hj
    rw [mem_monotonePattern_iff] at hj ⊢
    exact lt_of_lt_of_le hj hle

/-- A response pattern `r : Finset (Fin d)` is monotone if observing variable `j` entails
observing every preceding variable `i ≤ j`. -/
def IsMonotoneMissingPattern (d : ℕ) (r : Finset (Fin d)) : Prop :=
  ∀ ⦃i j : Fin d⦄, i ≤ j → j ∈ r → i ∈ r

/-- Definitional unfolding of `PaperLib.Statistics.IsMonotoneMissingPattern`. -/
lemma isMonotoneMissingPattern_def (d : ℕ) (r : Finset (Fin d)) :
    IsMonotoneMissingPattern d r = ∀ ⦃i j : Fin d⦄, i ≤ j → j ∈ r → i ∈ r := by rfl

lemma isMonotoneMissingPattern_monotonePattern (d t : ℕ) :
    IsMonotoneMissingPattern d (monotonePattern d t) := by
  intro i j hij hj
  rw [mem_monotonePattern_iff] at hj ⊢
  exact lt_of_le_of_lt hij hj

lemma monotonePattern_card_eq_of_isMonotoneMissingPattern {d : ℕ} {r : Finset (Fin d)}
    (hr : IsMonotoneMissingPattern d r) :
    monotonePattern d r.card = r := by
  have hle_d : r.card ≤ d := (Finset.card_le_univ r).trans_eq (Fintype.card_fin d)
  suffices hsub : monotonePattern d r.card ⊆ r by
    have hcard : (monotonePattern d r.card).card = r.card := card_monotonePattern_of_le hle_d
    exact Finset.eq_of_subset_of_card_le hsub hcard.ge
  intro i hi
  rw [mem_monotonePattern_iff] at hi
  by_contra hni
  have hle : r ⊆ monotonePattern d i.1 := by
    intro j hj
    rw [mem_monotonePattern_iff]
    by_contra hge
    exact hni (hr (Nat.le_of_not_lt hge) hj)
  have hcard_le := Finset.card_le_card hle
  rw [card_monotonePattern_of_le i.isLt.le] at hcard_le
  exact Nat.not_lt_of_ge hcard_le hi

theorem isMonotoneMissingPattern_iff_exists {d : ℕ} {r : Finset (Fin d)} :
    IsMonotoneMissingPattern d r ↔ ∃ t ≤ d, r = monotonePattern d t := by
  constructor
  · intro hr
    exact ⟨r.card, (Finset.card_le_univ r).trans_eq (Fintype.card_fin d),
      (monotonePattern_card_eq_of_isMonotoneMissingPattern hr).symm⟩
  · rintro ⟨t, _, rfl⟩
    exact isMonotoneMissingPattern_monotonePattern d t

lemma subset_monotonePattern_iff_card_le {d s : ℕ} {r : Finset (Fin d)}
    (hr : IsMonotoneMissingPattern d r) (hs : s ≤ d) :
    monotonePattern d s ⊆ r ↔ s ≤ r.card := by
  nth_rw 1 [← monotonePattern_card_eq_of_isMonotoneMissingPattern hr]
  exact monotonePattern_subset_iff hs

/-- A random response pattern `R : Ω → Finset (Fin d)` exhibits monotone missingness if every
realized pattern `R ω` is monotone. -/
def IsMonotoneMissing {Ω : Type*} {d : ℕ} (R : Ω → Finset (Fin d)) : Prop :=
  ∀ ω, IsMonotoneMissingPattern d (R ω)

/-- Definitional unfolding of `PaperLib.Statistics.IsMonotoneMissing`. -/
lemma isMonotoneMissing_def {Ω : Type*} {d : ℕ} (R : Ω → Finset (Fin d)) :
    IsMonotoneMissing R = ∀ ω, IsMonotoneMissingPattern d (R ω) := by rfl

/-- Total number of observed variables $T = |R|$ under monotone missingness. -/
def dropoutTime {Ω ι : Type*} (R : Ω → Finset ι) (ω : Ω) : ℕ :=
  (R ω).card

/-- Definitional unfolding of `PaperLib.Statistics.dropoutTime`. -/
lemma dropoutTime_def {Ω ι : Type*} (R : Ω → Finset ι) :
    dropoutTime R = fun ω ↦ (R ω).card := by rfl

@[simp]
lemma dropoutTime_apply {Ω ι : Type*} (R : Ω → Finset ι) (ω : Ω) :
    dropoutTime R ω = (R ω).card := by rfl

lemma preimage_monotonePattern_eq_dropoutTime {Ω : Type*} {d : ℕ} {R : Ω → Finset (Fin d)}
    (hR : IsMonotoneMissing R) {t : ℕ} (ht : t ≤ d) :
    R ⁻¹' {monotonePattern d t} = {ω | dropoutTime R ω = t} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, dropoutTime_apply]
  constructor
  · intro heq
    rw [heq, card_monotonePattern_of_le ht]
  · intro heq
    rw [← monotonePattern_card_eq_of_isMonotoneMissingPattern (hR ω), heq]

lemma subset_monotonePattern_event_eq_le_dropoutTime {Ω : Type*} {d : ℕ}
    {R : Ω → Finset (Fin d)} (hR : IsMonotoneMissing R) {t : ℕ} (ht : t ≤ d) :
    {ω | monotonePattern d t ⊆ R ω} = {ω | t ≤ dropoutTime R ω} := by
  ext ω
  exact subset_monotonePattern_iff_card_le (hR ω) ht

end MonotonePattern

/-! ### Sequential Imputation Model Construction -/

section SequentialKernel

variable {d : ℕ} {α : Fin d → Type*}

namespace ImputationModel

/-- Deterministic coordinate-filling map updating entry `τ` of optional record `p.1` with
`some p.2` if `p.1 τ = none` and leaving all observed entries unchanged. -/
def fillMissingCoord (τ : Fin d) (p : ((i : Fin d) → Option (α i)) × α τ)
    (i : Fin d) : Option (α i) :=
  if h : i = τ then if p.1 τ = none then some (h ▸ p.2) else p.1 i else p.1 i

/-- Definitional unfolding of `PaperLib.Statistics.ImputationModel.fillMissingCoord`. -/
lemma fillMissingCoord_def (τ : Fin d) (p : ((i : Fin d) → Option (α i)) × α τ) :
    fillMissingCoord τ p =
      fun i ↦ if h : i = τ then if p.1 τ = none then some (h ▸ p.2) else p.1 i else p.1 i := by
  rfl

private lemma fillMissingCoord_eq_self_of_isSome (τ : Fin d)
    {u : (i : Fin d) → Option (α i)} (h : (u τ).isSome) (z : α τ) :
    fillMissingCoord τ (u, z) = u := by
  ext i
  by_cases hi : i = τ
  · subst hi
    have hne : u i ≠ none := Option.isSome_iff_ne_none.mp h
    simp [fillMissingCoord_def, hne]
  · simp [fillMissingCoord_def, hi]

private lemma fillMissingCoord_self_of_none (τ : Fin d)
    {u : (i : Fin d) → Option (α i)} (h : u τ = none) (z : α τ) :
    fillMissingCoord τ (u, z) τ = some z := by
  simp [fillMissingCoord_def, h]

private lemma fillMissingCoord_of_ne (τ : Fin d) {i : Fin d} (hi : i ≠ τ)
    (u : (i : Fin d) → Option (α i)) (z : α τ) :
    fillMissingCoord τ (u, z) i = u i := by
  simp [fillMissingCoord_def, hi]

/-- Extract complete vector from an optional tuple using `Classical.arbitrary` fallback for `none`.
-/
noncomputable def unpackOptionRecord [∀ i, Nonempty (α i)]
    (w : (i : Fin d) → Option (α i)) (i : Fin d) : α i :=
  (w i).elim (Classical.arbitrary (α i)) id

/-- Definitional unfolding of `PaperLib.Statistics.ImputationModel.unpackOptionRecord`. -/
lemma unpackOptionRecord_def [∀ i, Nonempty (α i)] (w : (i : Fin d) → Option (α i)) :
    unpackOptionRecord w = fun i ↦ (w i).elim (Classical.arbitrary (α i)) id := by rfl

section SequentialMarkov

variable [∀ i, MeasurableSpace (α i)]

lemma measurable_fillMissingCoord (τ : Fin d) :
    Measurable (fillMissingCoord (α := α) τ) := by
  rw [measurable_pi_iff]
  intro i
  by_cases hi : i = τ
  · subst hi
    have hnone : MeasurableSet {p : ((j : Fin d) → Option (α j)) × α i | p.1 i = none} :=
      Option.measurableSet_none.preimage ((measurable_pi_apply i).comp measurable_fst)
    have hfn :
        (fun p : ((j : Fin d) → Option (α j)) × α i ↦ fillMissingCoord i p i) =
          fun p ↦ if p.1 i = none then some p.2 else p.1 i := by
      ext p
      simp [fillMissingCoord_def]
    rw [hfn]
    exact Measurable.ite hnone (Option.measurable_some.comp measurable_snd)
      ((measurable_pi_apply i).comp measurable_fst)
  · have hfn :
        (fun p : ((j : Fin d) → Option (α j)) × α τ ↦ fillMissingCoord τ p i) =
          fun p ↦ p.1 i := by
      ext p
      simp [fillMissingCoord_def, hi]
    rw [hfn]
    exact (measurable_pi_apply i).comp measurable_fst

/-- One-step sequential Markov kernel filling coordinate `τ` from `κ τ` when missing and leaving
the partial record unchanged when coordinate `τ` is already observed. -/
noncomputable def sequentialStepKernel
    (κ : ∀ τ : Fin d, Kernel ((i : Fin d) → Option (α i)) (α τ)) (τ : Fin d) :
    Kernel ((i : Fin d) → Option (α i)) ((i : Fin d) → Option (α i)) :=
  ((Kernel.id).prod (κ τ)).map (fillMissingCoord τ)

/-- Definitional unfolding of `PaperLib.Statistics.ImputationModel.sequentialStepKernel`. -/
lemma sequentialStepKernel_def
    (κ : ∀ τ : Fin d, Kernel ((i : Fin d) → Option (α i)) (α τ)) (τ : Fin d) :
    sequentialStepKernel κ τ = ((Kernel.id).prod (κ τ)).map (fillMissingCoord τ) := by rfl

instance instIsMarkovKernelSequentialStep
    (κ : ∀ τ : Fin d, Kernel ((i : Fin d) → Option (α i)) (α τ))
    [∀ τ, IsMarkovKernel (κ τ)] (τ : Fin d) :
    IsMarkovKernel (sequentialStepKernel κ τ) :=
  Kernel.IsMarkovKernel.map ((Kernel.id).prod (κ τ)) (measurable_fillMissingCoord τ)

private lemma sequentialStepKernel_apply_of_isSome
    (κ : ∀ τ : Fin d, Kernel ((i : Fin d) → Option (α i)) (α τ))
    [∀ τ, IsMarkovKernel (κ τ)] (τ : Fin d) {u : (i : Fin d) → Option (α i)}
    (hu : (u τ).isSome) :
    sequentialStepKernel κ τ u = Measure.dirac u := by
  classical
  rw [sequentialStepKernel_def, Kernel.map_apply _ (measurable_fillMissingCoord τ)]
  ext s hs
  rw [Measure.map_apply (measurable_fillMissingCoord τ) hs,
    Kernel.id_prod_apply' _ u ((measurable_fillMissingCoord τ) hs),
    Measure.dirac_apply' _ hs]
  have hpre :
      Prod.mk u ⁻¹' (fillMissingCoord τ ⁻¹' s) = if u ∈ s then Set.univ else ∅ := by
    by_cases hus : u ∈ s <;> ext z <;> simp [hus, fillMissingCoord_eq_self_of_isSome τ hu z]
  rw [hpre]
  by_cases hus : u ∈ s <;> simp [hus, measure_univ]

private lemma map_eval_sequentialStepKernel_of_none
    (κ : ∀ τ : Fin d, Kernel ((i : Fin d) → Option (α i)) (α τ))
    [∀ τ, IsMarkovKernel (κ τ)] (τ : Fin d) {u : (i : Fin d) → Option (α i)}
    (hu : u τ = none) :
    (sequentialStepKernel κ τ u).map (fun w ↦ w τ) = (κ τ u).map some := by
  rw [sequentialStepKernel_def, Kernel.map_apply _ (measurable_fillMissingCoord τ),
    Measure.map_map (measurable_pi_apply τ) (measurable_fillMissingCoord τ)]
  ext s hs
  rw [Measure.map_apply ((measurable_pi_apply τ).comp (measurable_fillMissingCoord τ)) hs,
    Measure.map_apply Option.measurable_some hs,
    Kernel.id_prod_apply' _ u
      (((measurable_pi_apply τ).comp (measurable_fillMissingCoord τ)) hs)]
  congr 1
  ext z
  simp [fillMissingCoord_self_of_none τ hu z]

private lemma map_eval_sequentialStepKernel_of_ne
    (κ : ∀ τ : Fin d, Kernel ((i : Fin d) → Option (α i)) (α τ))
    [∀ τ, IsMarkovKernel (κ τ)] {τ j : Fin d} (hj : j ≠ τ)
    (w : (i : Fin d) → Option (α i)) :
    (sequentialStepKernel κ τ w).map (fun y ↦ y j) = Measure.dirac (w j) := by
  classical
  rw [sequentialStepKernel_def, Kernel.map_apply _ (measurable_fillMissingCoord τ),
    Measure.map_map (measurable_pi_apply j) (measurable_fillMissingCoord τ)]
  ext s hs
  rw [Measure.map_apply ((measurable_pi_apply j).comp (measurable_fillMissingCoord τ)) hs,
    Kernel.id_prod_apply' _ w
      (((measurable_pi_apply j).comp (measurable_fillMissingCoord τ)) hs),
    Measure.dirac_apply' _ hs]
  have hpre :
      Prod.mk w ⁻¹' ((fun y ↦ y j) ∘ fillMissingCoord τ ⁻¹' s) =
        if w j ∈ s then Set.univ else ∅ := by
    by_cases hws : w j ∈ s <;> ext z <;> simp [hws, fillMissingCoord_of_ne τ hj w z]
  rw [hpre]
  by_cases hws : w j ∈ s <;> simp [hws, measure_univ]

/-- Sequential prefix Markov kernel applying coordinate steps `0, ..., k - 1` (clamped at `d`). -/
noncomputable def sequentialPrefixKernel
    (κ : ∀ τ : Fin d, Kernel ((i : Fin d) → Option (α i)) (α τ)) :
    ℕ → Kernel ((i : Fin d) → Option (α i)) ((i : Fin d) → Option (α i))
  | 0 => Kernel.id
  | k + 1 =>
    if hk : k < d then (sequentialStepKernel κ ⟨k, hk⟩).comp (sequentialPrefixKernel κ k)
    else sequentialPrefixKernel κ k

/-- Base unfolding of `PaperLib.Statistics.ImputationModel.sequentialPrefixKernel` at `0`. -/
lemma sequentialPrefixKernel_zero
    (κ : ∀ τ : Fin d, Kernel ((i : Fin d) → Option (α i)) (α τ)) :
    sequentialPrefixKernel κ 0 = Kernel.id := by rfl

/-- Step unfolding of `PaperLib.Statistics.ImputationModel.sequentialPrefixKernel` for `k < d`. -/
lemma sequentialPrefixKernel_succ_lt
    (κ : ∀ τ : Fin d, Kernel ((i : Fin d) → Option (α i)) (α τ)) {k : ℕ} (hk : k < d) :
    sequentialPrefixKernel κ (k + 1) =
      (sequentialStepKernel κ ⟨k, hk⟩).comp (sequentialPrefixKernel κ k) := by
  simp only [sequentialPrefixKernel, hk, ↓reduceDIte]

/-- Step unfolding of `PaperLib.Statistics.ImputationModel.sequentialPrefixKernel` for `d ≤ k`. -/
lemma sequentialPrefixKernel_succ_ge
    (κ : ∀ τ : Fin d, Kernel ((i : Fin d) → Option (α i)) (α τ)) {k : ℕ} (hk : d ≤ k) :
    sequentialPrefixKernel κ (k + 1) = sequentialPrefixKernel κ k := by
  have hnot : ¬ k < d := Nat.not_lt.mpr hk
  simp only [sequentialPrefixKernel, hnot, ↓reduceDIte]

instance instIsMarkovKernelSequentialPrefix
    (κ : ∀ τ : Fin d, Kernel ((i : Fin d) → Option (α i)) (α τ))
    [∀ τ, IsMarkovKernel (κ τ)] (k : ℕ) :
    IsMarkovKernel (sequentialPrefixKernel κ k) := by
  induction k with
  | zero =>
    rw [sequentialPrefixKernel_zero]
    exact inferInstance
  | succ k ih =>
    by_cases hk : k < d
    · rw [sequentialPrefixKernel_succ_lt κ hk]
      exact Kernel.IsMarkovKernel.comp (sequentialStepKernel κ ⟨k, hk⟩) (sequentialPrefixKernel κ k)
    · rw [sequentialPrefixKernel_succ_ge κ (Nat.le_of_not_lt hk)]
      exact ih

private lemma sequentialPrefixKernel_apply_eq_dirac
    (κ : ∀ τ : Fin d, Kernel ((i : Fin d) → Option (α i)) (α τ))
    [∀ τ, IsMarkovKernel (κ τ)] {u : (i : Fin d) → Option (α i)}
    (k : ℕ) (hkd : k ≤ d) (hu : ∀ i : Fin d, (i : ℕ) < k → (u i).isSome) :
    sequentialPrefixKernel κ k u = Measure.dirac u := by
  induction k with
  | zero =>
    rw [sequentialPrefixKernel_zero, Kernel.id_apply]
  | succ k ih =>
    have hk : k < d := hkd
    have ihk := ih hk.le fun i hi ↦ hu i (Nat.lt_succ_of_lt hi)
    rw [sequentialPrefixKernel_succ_lt κ hk, Kernel.comp_apply, ihk,
      Measure.dirac_bind (Kernel.measurable _),
      sequentialStepKernel_apply_of_isSome κ ⟨k, hk⟩ (hu ⟨k, hk⟩ (Nat.lt_succ_self k))]

private lemma sequentialPrefixKernel_succ_eval_self
    (κ : ∀ τ : Fin d, Kernel ((i : Fin d) → Option (α i)) (α τ))
    [∀ τ, IsMarkovKernel (κ τ)] {t : ℕ} (ht : t < d)
    {u : (i : Fin d) → Option (α i)}
    (hu_pref : ∀ i : Fin d, (i : ℕ) < t → (u i).isSome)
    (hu_none : u ⟨t, ht⟩ = none) :
    (sequentialPrefixKernel κ (t + 1) u).map (fun w ↦ w ⟨t, ht⟩) = (κ ⟨t, ht⟩ u).map some := by
  rw [sequentialPrefixKernel_succ_lt κ ht, Kernel.comp_apply,
    sequentialPrefixKernel_apply_eq_dirac κ t ht.le hu_pref,
    Measure.dirac_bind (Kernel.measurable _),
    map_eval_sequentialStepKernel_of_none κ ⟨t, ht⟩ hu_none]

private lemma map_eval_sequentialPrefixKernel_of_lt
    (κ : ∀ τ : Fin d, Kernel ((i : Fin d) → Option (α i)) (α τ))
    [∀ τ, IsMarkovKernel (κ τ)] {t : ℕ} (ht : t < d) (s : ℕ) (hts : t < s) (hsd : s ≤ d)
    {u : (i : Fin d) → Option (α i)}
    (hu_pref : ∀ i : Fin d, (i : ℕ) < t → (u i).isSome)
    (hu_none : u ⟨t, ht⟩ = none) :
    (sequentialPrefixKernel κ s u).map (fun w ↦ w ⟨t, ht⟩) = (κ ⟨t, ht⟩ u).map some := by
  induction s with
  | zero => exact absurd hts (Nat.not_lt_zero t)
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hts with htk | rfl
    · have hk : k < d := hsd
      have hne : (⟨t, ht⟩ : Fin d) ≠ ⟨k, hk⟩ := by
        intro h
        exact htk.ne (congrArg Fin.val h)
      ext A hA
      have hproj : Measurable (fun w : (i : Fin d) → Option (α i) ↦ w ⟨t, ht⟩) :=
        measurable_pi_apply (⟨t, ht⟩ : Fin d)
      rw [sequentialPrefixKernel_succ_lt κ hk, Measure.map_apply hproj hA,
        Kernel.comp_apply' _ _ _ (hproj hA)]
      have hconst :
          ∀ w : (i : Fin d) → Option (α i),
            sequentialStepKernel κ ⟨k, hk⟩ w ((fun y ↦ y ⟨t, ht⟩) ⁻¹' A) =
              ((fun y : (i : Fin d) → Option (α i) ↦ y ⟨t, ht⟩) ⁻¹' A).indicator
                (fun _ ↦ (1 : ENNReal)) w := by
        intro w
        rw [← Measure.map_apply hproj hA, map_eval_sequentialStepKernel_of_ne κ hne w,
          Measure.dirac_apply' _ hA]
        rfl
      simp_rw [hconst]
      rw [lintegral_indicator (hproj hA), setLIntegral_const, one_mul,
        ← Measure.map_apply hproj hA, ih htk hk.le]
    · exact sequentialPrefixKernel_succ_eval_self κ ht hu_pref hu_none

lemma measurable_unpackOptionRecord [∀ i, Nonempty (α i)] :
    Measurable (unpackOptionRecord (α := α)) := by
  rw [measurable_pi_iff]
  intro i
  exact (Option.measurable_elim (Classical.arbitrary (α i)) measurable_id).comp
    (measurable_pi_apply i)

/-- Sequential monotone imputation model built from coordinate Markov kernels
`κ τ : Kernel ((i : Fin d) → Option (α i)) (α τ)` evaluated in coordinate order
`τ = 0, ..., d - 1`. Observed entries are preserved and missing entries are filled sequentially.
-/
noncomputable def ofSequentialKernels [∀ i, Nonempty (α i)]
    (κ : ∀ τ : Fin d, Kernel ((i : Fin d) → Option (α i)) (α τ)) :
    ImputationModel (Fin d) α :=
  fun _ ↦ (sequentialPrefixKernel κ d).map unpackOptionRecord

/-- Definitional unfolding of `PaperLib.Statistics.ImputationModel.ofSequentialKernels`. -/
lemma kernel_ofSequentialKernels [∀ i, Nonempty (α i)]
    (κ : ∀ τ : Fin d, Kernel ((i : Fin d) → Option (α i)) (α τ)) (r : Finset (Fin d)) :
    ofSequentialKernels κ r = (sequentialPrefixKernel κ d).map unpackOptionRecord := by
  rfl

instance instIsMarkovKernelOfSequentialKernels [∀ i, Nonempty (α i)]
    (κ : ∀ τ : Fin d, Kernel ((i : Fin d) → Option (α i)) (α τ))
    [∀ τ, IsMarkovKernel (κ τ)] (r : Finset (Fin d)) :
    IsMarkovKernel (ofSequentialKernels κ r) := by
  rw [kernel_ofSequentialKernels]
  exact Kernel.IsMarkovKernel.map (sequentialPrefixKernel κ d) measurable_unpackOptionRecord

/-- Marginal distribution extraction for sequential monotone imputation models: when all
coordinates before `t` are observed and coordinate `t` is missing in `u`, the `t`-th marginal
kernel equals `κ ⟨t, ht⟩ u`. -/
theorem marginalKernel_ofSequentialKernels_monotone [∀ i, Nonempty (α i)]
    (κ : ∀ τ : Fin d, Kernel ((i : Fin d) → Option (α i)) (α τ))
    [∀ τ, IsMarkovKernel (κ τ)] (r : Finset (Fin d)) {t : ℕ} (ht : t < d)
    {u : (i : Fin d) → Option (α i)}
    (hu_pref : ∀ i : Fin d, (i : ℕ) < t → (u i).isSome)
    (hu_none : u ⟨t, ht⟩ = none) :
    marginalKernel (ofSequentialKernels κ) r ⟨t, ht⟩ u = κ ⟨t, ht⟩ u := by
  let idx : Fin d := ⟨t, ht⟩
  have hm_elim :
      Measurable (fun opt : Option (α idx) ↦ opt.elim (Classical.arbitrary (α idx)) id) :=
    Option.measurable_elim (Classical.arbitrary (α idx)) measurable_id
  rw [marginalKernel_apply, kernel_ofSequentialKernels,
    Kernel.map_apply _ measurable_unpackOptionRecord,
    Measure.map_map (measurable_pi_apply idx) measurable_unpackOptionRecord]
  have hcomp :
      ((fun x : ∀ i, α i ↦ x idx) ∘ unpackOptionRecord) =
        (fun opt : Option (α idx) ↦ opt.elim (Classical.arbitrary (α idx)) id) ∘
          (fun w : (i : Fin d) → Option (α i) ↦ w idx) := by
    rfl
  rw [hcomp, ← Measure.map_map hm_elim (measurable_pi_apply idx),
    map_eval_sequentialPrefixKernel_of_lt κ ht d ht le_rfl hu_pref hu_none,
    Measure.map_map hm_elim Option.measurable_some]
  simp [Function.comp_def]

/-- Marginal distribution extraction for sequential monotone imputation models evaluated at the
monotone prefix projection `obsProjection (monotonePattern d t) x`. -/
@[simp]
theorem marginalKernel_ofSequentialKernels_obsProjection [∀ i, Nonempty (α i)]
    (κ : ∀ τ : Fin d, Kernel ((i : Fin d) → Option (α i)) (α τ))
    [∀ τ, IsMarkovKernel (κ τ)] (r : Finset (Fin d)) {t : ℕ} (ht : t < d)
    (x : ∀ i : Fin d, α i) :
    marginalKernel (ofSequentialKernels κ) r ⟨t, ht⟩ (obsProjection (monotonePattern d t) x) =
      κ ⟨t, ht⟩ (obsProjection (monotonePattern d t) x) := by
  refine marginalKernel_ofSequentialKernels_monotone κ r ht ?_ ?_
  · intro i hi
    simp [hi]
  · simp

end SequentialMarkov

end ImputationModel

end SequentialKernel

/-! ### Monotone Marginal Consistency, NCMV, and ACMV Models -/

section MonotoneMarginalConsistency

variable {Ω : Type*} {d : ℕ} {α : Fin d → Type*}
  [MeasurableSpace Ω] [∀ i, MeasurableSpace (α i)]

/-- Nearest-case missing-value (NCMV) marginal consistency predicate: every pattern kernel
`q r` is Markov, and for every prefix length `t < d` whose exact-dropout stratum
`R ⁻¹' {monotonePattern d (t + 1)}` has positive finite `P`-measure (`≠ 0` and `≠ ⊤`), the
`t`-th marginal kernel given `x_{< t}` is a regular conditional distribution of `X_t` given
`obsProjection (monotonePattern d t) X` under `P[|R ⁻¹' {monotonePattern d (t + 1)}]`. -/
def HasNCMVMarginals (P : Measure Ω) (R : Ω → Finset (Fin d)) (X : Ω → ∀ i : Fin d, α i)
    (q : ImputationModel (Fin d) α) : Prop :=
  (∀ r, IsMarkovKernel (q r)) ∧
    ∀ (t : ℕ) (ht : t < d),
      P (R ⁻¹' {monotonePattern d (t + 1)}) ≠ 0 →
      P (R ⁻¹' {monotonePattern d (t + 1)}) ≠ ⊤ →
        HasCondDistrib (fun ω ↦ X ω ⟨t, ht⟩)
          (fun ω ↦ obsProjection (monotonePattern d t) (X ω))
          (marginalKernel q (monotonePattern d t) ⟨t, ht⟩)
          (P[|R ⁻¹' {monotonePattern d (t + 1)}])

/-- Definitional unfolding of `PaperLib.Statistics.HasNCMVMarginals`. -/
lemma hasNCMVMarginals_def (P : Measure Ω) (R : Ω → Finset (Fin d))
    (X : Ω → ∀ i : Fin d, α i) (q : ImputationModel (Fin d) α) :
    HasNCMVMarginals P R X q =
      ((∀ r, IsMarkovKernel (q r)) ∧
        ∀ (t : ℕ) (ht : t < d),
          P (R ⁻¹' {monotonePattern d (t + 1)}) ≠ 0 →
          P (R ⁻¹' {monotonePattern d (t + 1)}) ≠ ⊤ →
            HasCondDistrib (fun ω ↦ X ω ⟨t, ht⟩)
              (fun ω ↦ obsProjection (monotonePattern d t) (X ω))
              (marginalKernel q (monotonePattern d t) ⟨t, ht⟩)
              (P[|R ⁻¹' {monotonePattern d (t + 1)}])) := by rfl

/-- When `P` is a finite measure, `PaperLib.Statistics.HasNCMVMarginals` specializes to checking
only non-null exact-dropout strata `P (R ⁻¹' {monotonePattern d (t + 1)}) ≠ 0`. -/
lemma hasNCMVMarginals_iff_of_isFiniteMeasure (P : Measure Ω) [IsFiniteMeasure P]
    (R : Ω → Finset (Fin d)) (X : Ω → ∀ i : Fin d, α i)
    (q : ImputationModel (Fin d) α) :
    HasNCMVMarginals P R X q ↔
      (∀ r, IsMarkovKernel (q r)) ∧
        ∀ (t : ℕ) (ht : t < d), P (R ⁻¹' {monotonePattern d (t + 1)}) ≠ 0 →
          HasCondDistrib (fun ω ↦ X ω ⟨t, ht⟩)
            (fun ω ↦ obsProjection (monotonePattern d t) (X ω))
            (marginalKernel q (monotonePattern d t) ⟨t, ht⟩)
            (P[|R ⁻¹' {monotonePattern d (t + 1)}]) := by
  rw [hasNCMVMarginals_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  constructor
  · intro h hne
    exact h hne (measure_ne_top P _)
  · intro h hne _
    exact h hne

/-- Available-case missing-value (ACMV) marginal consistency predicate: every pattern kernel
`q r` is Markov, and for every prefix length `t < d` whose available-case stratum
`{ω | monotonePattern d (t + 1) ⊆ R ω}` has positive finite `P`-measure (`≠ 0` and `≠ ⊤`),
the `t`-th marginal kernel given `x_{< t}` is a regular conditional distribution of `X_t` given
`obsProjection (monotonePattern d t) X` under `P[|{ω | monotonePattern d (t + 1) ⊆ R ω}]`. -/
def HasACMVMarginals (P : Measure Ω) (R : Ω → Finset (Fin d)) (X : Ω → ∀ i : Fin d, α i)
    (q : ImputationModel (Fin d) α) : Prop :=
  (∀ r, IsMarkovKernel (q r)) ∧
    ∀ (t : ℕ) (ht : t < d),
      P {ω | monotonePattern d (t + 1) ⊆ R ω} ≠ 0 →
      P {ω | monotonePattern d (t + 1) ⊆ R ω} ≠ ⊤ →
        HasCondDistrib (fun ω ↦ X ω ⟨t, ht⟩)
          (fun ω ↦ obsProjection (monotonePattern d t) (X ω))
          (marginalKernel q (monotonePattern d t) ⟨t, ht⟩)
          (P[|{ω | monotonePattern d (t + 1) ⊆ R ω}])

/-- Definitional unfolding of `PaperLib.Statistics.HasACMVMarginals`. -/
lemma hasACMVMarginals_def (P : Measure Ω) (R : Ω → Finset (Fin d))
    (X : Ω → ∀ i : Fin d, α i) (q : ImputationModel (Fin d) α) :
    HasACMVMarginals P R X q =
      ((∀ r, IsMarkovKernel (q r)) ∧
        ∀ (t : ℕ) (ht : t < d),
          P {ω | monotonePattern d (t + 1) ⊆ R ω} ≠ 0 →
          P {ω | monotonePattern d (t + 1) ⊆ R ω} ≠ ⊤ →
            HasCondDistrib (fun ω ↦ X ω ⟨t, ht⟩)
              (fun ω ↦ obsProjection (monotonePattern d t) (X ω))
              (marginalKernel q (monotonePattern d t) ⟨t, ht⟩)
              (P[|{ω | monotonePattern d (t + 1) ⊆ R ω}])) := by rfl

/-- When `P` is a finite measure, `PaperLib.Statistics.HasACMVMarginals` specializes to checking
only non-null available-case strata `P {ω | monotonePattern d (t + 1) ⊆ R ω} ≠ 0`. -/
lemma hasACMVMarginals_iff_of_isFiniteMeasure (P : Measure Ω) [IsFiniteMeasure P]
    (R : Ω → Finset (Fin d)) (X : Ω → ∀ i : Fin d, α i)
    (q : ImputationModel (Fin d) α) :
    HasACMVMarginals P R X q ↔
      (∀ r, IsMarkovKernel (q r)) ∧
        ∀ (t : ℕ) (ht : t < d), P {ω | monotonePattern d (t + 1) ⊆ R ω} ≠ 0 →
          HasCondDistrib (fun ω ↦ X ω ⟨t, ht⟩)
            (fun ω ↦ obsProjection (monotonePattern d t) (X ω))
            (marginalKernel q (monotonePattern d t) ⟨t, ht⟩)
            (P[|{ω | monotonePattern d (t + 1) ⊆ R ω}]) := by
  rw [hasACMVMarginals_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  constructor
  · intro h hne
    exact h hne (measure_ne_top P _)
  · intro h hne _
    exact h hne

/-- Nearest-case missing-value (NCMV) sequential imputation model $q_{\mathrm{NCMV}}$, drawing
each missing step `τ` from the conditional distribution of `X τ` given the prefix
`obsProjection (monotonePattern d τ.1) X` on cases with `R = monotonePattern d (τ.1 + 1)`. -/
noncomputable def ncmvImputationModel
    [∀ i, StandardBorelSpace (α i)] [∀ i, Nonempty (α i)]
    (P : Measure Ω) (R : Ω → Finset (Fin d)) (X : Ω → ∀ i : Fin d, α i) :
    ImputationModel (Fin d) α :=
  ImputationModel.ofSequentialKernels fun τ ↦
    condDistrib (fun ω ↦ X ω τ) (fun ω ↦ obsProjection (monotonePattern d τ.1) (X ω))
      (P[|R ⁻¹' {monotonePattern d (τ.1 + 1)}])

/-- Definitional unfolding of `PaperLib.Statistics.ncmvImputationModel`. -/
lemma ncmvImputationModel_def
    [∀ i, StandardBorelSpace (α i)] [∀ i, Nonempty (α i)]
    (P : Measure Ω) (R : Ω → Finset (Fin d)) (X : Ω → ∀ i : Fin d, α i) :
    ncmvImputationModel P R X =
      ImputationModel.ofSequentialKernels fun τ ↦
        condDistrib (fun ω ↦ X ω τ) (fun ω ↦ obsProjection (monotonePattern d τ.1) (X ω))
          (P[|R ⁻¹' {monotonePattern d (τ.1 + 1)}]) := by rfl

instance instIsMarkovKernelNcmvImputationModel
    [∀ i, StandardBorelSpace (α i)] [∀ i, Nonempty (α i)]
    (P : Measure Ω) (R : Ω → Finset (Fin d)) (X : Ω → ∀ i : Fin d, α i) (r : Finset (Fin d)) :
    IsMarkovKernel (ncmvImputationModel P R X r) := by
  rw [ncmvImputationModel_def]
  infer_instance

@[simp]
lemma marginalKernel_ncmvImputationModel_obsProjection
    [∀ i, StandardBorelSpace (α i)] [∀ i, Nonempty (α i)]
    (P : Measure Ω) (R : Ω → Finset (Fin d)) (X : Ω → ∀ i : Fin d, α i)
    (r : Finset (Fin d)) {t : ℕ} (ht : t < d) (x : ∀ i : Fin d, α i) :
    marginalKernel (ncmvImputationModel P R X) r ⟨t, ht⟩
        (obsProjection (monotonePattern d t) x) =
      condDistrib (fun ω ↦ X ω ⟨t, ht⟩)
        (fun ω ↦ obsProjection (monotonePattern d t) (X ω))
        (P[|R ⁻¹' {monotonePattern d (t + 1)}])
        (obsProjection (monotonePattern d t) x) := by
  rw [ncmvImputationModel_def, ImputationModel.marginalKernel_ofSequentialKernels_obsProjection]

/-- Available-case missing-value (ACMV) sequential imputation model $q_{\mathrm{ACMV}}$, drawing
each missing step `τ` from the conditional distribution of `X τ` given the prefix
`obsProjection (monotonePattern d τ.1) X` on all cases observing at least the first `τ.1 + 1`
variables. -/
noncomputable def acmvImputationModel
    [∀ i, StandardBorelSpace (α i)] [∀ i, Nonempty (α i)]
    (P : Measure Ω) (R : Ω → Finset (Fin d)) (X : Ω → ∀ i : Fin d, α i) :
    ImputationModel (Fin d) α :=
  ImputationModel.ofSequentialKernels fun τ ↦
    condDistrib (fun ω ↦ X ω τ) (fun ω ↦ obsProjection (monotonePattern d τ.1) (X ω))
      (P[|{ω | monotonePattern d (τ.1 + 1) ⊆ R ω}])

/-- Definitional unfolding of `PaperLib.Statistics.acmvImputationModel`. -/
lemma acmvImputationModel_def
    [∀ i, StandardBorelSpace (α i)] [∀ i, Nonempty (α i)]
    (P : Measure Ω) (R : Ω → Finset (Fin d)) (X : Ω → ∀ i : Fin d, α i) :
    acmvImputationModel P R X =
      ImputationModel.ofSequentialKernels fun τ ↦
        condDistrib (fun ω ↦ X ω τ) (fun ω ↦ obsProjection (monotonePattern d τ.1) (X ω))
          (P[|{ω | monotonePattern d (τ.1 + 1) ⊆ R ω}]) := by rfl

instance instIsMarkovKernelAcmvImputationModel
    [∀ i, StandardBorelSpace (α i)] [∀ i, Nonempty (α i)]
    (P : Measure Ω) (R : Ω → Finset (Fin d)) (X : Ω → ∀ i : Fin d, α i) (r : Finset (Fin d)) :
    IsMarkovKernel (acmvImputationModel P R X r) := by
  rw [acmvImputationModel_def]
  infer_instance

@[simp]
lemma marginalKernel_acmvImputationModel_obsProjection
    [∀ i, StandardBorelSpace (α i)] [∀ i, Nonempty (α i)]
    (P : Measure Ω) (R : Ω → Finset (Fin d)) (X : Ω → ∀ i : Fin d, α i)
    (r : Finset (Fin d)) {t : ℕ} (ht : t < d) (x : ∀ i : Fin d, α i) :
    marginalKernel (acmvImputationModel P R X) r ⟨t, ht⟩
        (obsProjection (monotonePattern d t) x) =
      condDistrib (fun ω ↦ X ω ⟨t, ht⟩)
        (fun ω ↦ obsProjection (monotonePattern d t) (X ω))
        (P[|{ω | monotonePattern d (t + 1) ⊆ R ω}])
        (obsProjection (monotonePattern d t) x) := by
  rw [acmvImputationModel_def, ImputationModel.marginalKernel_ofSequentialKernels_obsProjection]

private lemma hasCondDistrib_of_eq_condDistrib
    {β : Type*} [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {γ : Type*} [MeasurableSpace γ]
    (Q : Measure Ω) [IsFiniteMeasure Q]
    (obs : Ω → γ) (hobs : Measurable obs)
    (Y : Ω → β) (hY : Measurable Y)
    (η : Kernel γ β) [IsMarkovKernel η]
    (hpt : ∀ ω, η (obs ω) = condDistrib Y obs Q (obs ω)) :
    HasCondDistrib Y obs η Q := by
  refine { aemeasurable := (hobs.prodMk hY).aemeasurable, map_eq := ?_ }
  rw [← compProd_map_condDistrib hobs.aemeasurable hY.aemeasurable]
  ext s hs
  rw [Measure.compProd_apply hs, Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hobs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hobs]
  refine lintegral_congr fun ω ↦ ?_
  rw [hpt ω]

/-- The sequential NCMV imputation model `ncmvImputationModel P R X` satisfies NCMV marginal
consistency for every measurable study vector `X` on nonempty standard Borel coordinate spaces,
under standard Lean axioms. -/
theorem hasNCMVMarginals_ncmvImputationModel
    [∀ i, StandardBorelSpace (α i)] [∀ i, Nonempty (α i)]
    (P : Measure Ω) (R : Ω → Finset (Fin d)) {X : Ω → ∀ i : Fin d, α i}
    (hX : Measurable X) :
    HasNCMVMarginals P R X (ncmvImputationModel P R X) := by
  refine ⟨fun r ↦ inferInstance, fun t ht _ _ ↦ ?_⟩
  refine hasCondDistrib_of_eq_condDistrib
    (P[|R ⁻¹' {monotonePattern d (t + 1)}])
    (fun ω ↦ obsProjection (monotonePattern d t) (X ω))
    ((measurable_obsProjection (monotonePattern d t)).comp hX)
    (fun ω ↦ X ω ⟨t, ht⟩)
    ((measurable_pi_apply (⟨t, ht⟩ : Fin d)).comp hX)
    (marginalKernel (ncmvImputationModel P R X) (monotonePattern d t) ⟨t, ht⟩)
    fun ω ↦ marginalKernel_ncmvImputationModel_obsProjection P R X (monotonePattern d t) ht (X ω)

/-- The sequential ACMV imputation model `acmvImputationModel P R X` satisfies ACMV marginal
consistency for every measurable study vector `X` on nonempty standard Borel coordinate spaces,
under standard Lean axioms. -/
theorem hasACMVMarginals_acmvImputationModel
    [∀ i, StandardBorelSpace (α i)] [∀ i, Nonempty (α i)]
    (P : Measure Ω) (R : Ω → Finset (Fin d)) {X : Ω → ∀ i : Fin d, α i}
    (hX : Measurable X) :
    HasACMVMarginals P R X (acmvImputationModel P R X) := by
  refine ⟨fun r ↦ inferInstance, fun t ht _ _ ↦ ?_⟩
  refine hasCondDistrib_of_eq_condDistrib
    (P[|{ω | monotonePattern d (t + 1) ⊆ R ω}])
    (fun ω ↦ obsProjection (monotonePattern d t) (X ω))
    ((measurable_obsProjection (monotonePattern d t)).comp hX)
    (fun ω ↦ X ω ⟨t, ht⟩)
    ((measurable_pi_apply (⟨t, ht⟩ : Fin d)).comp hX)
    (marginalKernel (acmvImputationModel P R X) (monotonePattern d t) ⟨t, ht⟩)
    fun ω ↦ marginalKernel_acmvImputationModel_obsProjection P R X (monotonePattern d t) ht (X ω)

example :
    let P : Measure (Fin 2) := Measure.dirac (0 : Fin 2) + Measure.dirac (1 : Fin 2)
    let R : Fin 2 → Finset (Fin 2) := fun ω ↦
      if ω = 0 then monotonePattern 2 1 else monotonePattern 2 2
    let X : Fin 2 → ∀ _ : Fin 2, Bool := fun _ _ ↦ true
    (∀ (t : ℕ) (_ : t < 2),
      P (R ⁻¹' {monotonePattern 2 (t + 1)}) ≠ 0 ∧
      P (R ⁻¹' {monotonePattern 2 (t + 1)}) ≠ ⊤ ∧
      P {ω | monotonePattern 2 (t + 1) ⊆ R ω} ≠ 0 ∧
      P {ω | monotonePattern 2 (t + 1) ⊆ R ω} ≠ ⊤) ∧
    HasNCMVMarginals P R X (ncmvImputationModel P R X) ∧
    HasACMVMarginals P R X (acmvImputationModel P R X) := by
  intro P R X
  have hP_ne_top : P Set.univ ≠ ⊤ := by simp [P]
  have hpos : ∀ s : Set (Fin 2), ((0 : Fin 2) ∈ s ∨ (1 : Fin 2) ∈ s) → P s ≠ 0 := by
    intro s hs hz
    rcases hs with h0 | h1
    · have hle : (1 : ENNReal) ≤ P s := by
        calc (1 : ENNReal) = Measure.dirac (0 : Fin 2) s := by simp [h0]
          _ ≤ P s := by simp [P]
      rw [hz] at hle
      exact absurd hle (by norm_num)
    · have hle : (1 : ENNReal) ≤ P s := by
        calc (1 : ENNReal) = Measure.dirac (1 : Fin 2) s := by simp [h1]
          _ ≤ P s := by simp [P]
      rw [hz] at hle
      exact absurd hle (by norm_num)
  have hR0_mem : (0 : Fin 2) ∈ R ⁻¹' {monotonePattern 2 1} := by simp [R]
  have hR1_mem : (1 : Fin 2) ∈ R ⁻¹' {monotonePattern 2 2} := by simp [R]
  have hsub0_mem : (0 : Fin 2) ∈ {ω | monotonePattern 2 1 ⊆ R ω} := by simp [R]
  have hsub1_mem : (1 : Fin 2) ∈ {ω | monotonePattern 2 2 ⊆ R ω} := by simp [R]
  refine ⟨fun t ht ↦ ?_,
    hasNCMVMarginals_ncmvImputationModel P R measurable_const,
    hasACMVMarginals_acmvImputationModel P R measurable_const⟩
  interval_cases t
  · exact ⟨hpos _ (Or.inl hR0_mem),
      ne_top_of_le_ne_top hP_ne_top (measure_mono (Set.subset_univ _)),
      hpos _ (Or.inl hsub0_mem),
      ne_top_of_le_ne_top hP_ne_top (measure_mono (Set.subset_univ _))⟩
  · exact ⟨hpos _ (Or.inr hR1_mem),
      ne_top_of_le_ne_top hP_ne_top (measure_mono (Set.subset_univ _)),
      hpos _ (Or.inr hsub1_mem),
      ne_top_of_le_ne_top hP_ne_top (measure_mono (Set.subset_univ _))⟩

end MonotoneMarginalConsistency

end PaperLib.Statistics
