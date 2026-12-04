/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Partition.Pairing
public import PaperLib.Probability.Distributions.WickComplex
public import PaperLib.Probability.Moments.ProperComplexUnshifted
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Complex Isserlis (Bipartite Opposite-Sign Wick) Theorem

This module develops the bipartite opposite-sign Complex Isserlis (Wick) theorem for standard
circularly symmetric complex Gaussian vectors
(`TauCeti.Probability.properComplexGaussianMeasure 0 1`)
and arbitrary (possibly infinite) independent standard circular complex Gaussian families.

## Main declarations

- **Signed conjugation helper**: `ProbabilityTheory.conjIf`, `ProbabilityTheory.conjIf_def`,
  `ProbabilityTheory.conjIf_true`, `ProbabilityTheory.conjIf_false`, `ProbabilityTheory.conjIf_not`,
  `ProbabilityTheory.norm_conjIf`, `ProbabilityTheory.conjIf_mul`, `ProbabilityTheory.conjIf_add`,
  `ProbabilityTheory.conjIf_zero`, `ProbabilityTheory.conjIf_one`,
  `ProbabilityTheory.conjIf_ofReal`, `ProbabilityTheory.starRingEnd_conjIf`,
  `ProbabilityTheory.continuous_conjIf`, `ProbabilityTheory.measurable_conjIf`.
- **Opposite-sign pairings & permutation bijection**: `ProbabilityTheory.IsOppositeSignPairing`,
  `ProbabilityTheory.isOppositeSignPairing_def`, `ProbabilityTheory.isOppositeSignPairing_iff`,
  `ProbabilityTheory.instDecidablePredIsOppositeSignPairing`,
  `ProbabilityTheory.isOppositeSignPairing_iff_cross`,
  `ProbabilityTheory.IsOppositeSignPairing.existsUnique_partner`,
  `ProbabilityTheory.filter_isOppositeSignPairing_eq_empty_of_card_ne`,
  `ProbabilityTheory.oppositeSignPairingEquivPerm`,
  `ProbabilityTheory.oppositeSignPairingEquivPerm_def`,
  `ProbabilityTheory.oppositeSignPairingEquivPerm_symm_parts`,
  `ProbabilityTheory.pair_mem_parts_oppositeSignPairingEquivPerm`,
  `ProbabilityTheory.oppositeSignPairingEquivPerm_apply_eq_iff`,
  `ProbabilityTheory.card_filter_isOppositeSignPairing_of_card_eq`,
  `ProbabilityTheory.card_filter_isOppositeSignPairing`,
  `ProbabilityTheory.card_subtype_isOppositeSignPairing`.
- **Real-to-complex Gaussian bridge**: `ProbabilityTheory.stdComplexFromRealPi`,
  `ProbabilityTheory.stdComplexFromRealPi_def`, `ProbabilityTheory.stdComplexFromRealPi_apply`,
  `ProbabilityTheory.continuous_stdComplexFromRealPi`,
  `ProbabilityTheory.measurable_stdComplexFromRealPi`,
  `ProbabilityTheory.map_stdComplexFromRealPi_pi_gaussianReal`,
  `ProbabilityTheory.hasLaw_stdComplexFromRealPi`,
  `ProbabilityTheory.map_stdComplexFromRealPi_stdRealGaussianPi`,
  `ProbabilityTheory.properComplexGaussianMeasure_one_eq_pi`.
- **Complex Isserlis theorem & arbitrary-index families**:
  `ProbabilityTheory.memLp_prod_conjIf_properComplexGaussianMeasure`,
  `ProbabilityTheory.integrable_prod_conjIf_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_prod_conjIf_properComplexGaussianMeasure`,
  `ProbabilityTheory.HasLaw.memLp_prod_conjIf_stdComplexGaussian`,
  `ProbabilityTheory.HasLaw.integrable_prod_conjIf_stdComplexGaussian`,
  `ProbabilityTheory.HasLaw.integral_prod_conjIf_stdComplexGaussian`,
  `ProbabilityTheory.IsStdCircularComplexGaussianFamily`,
  `ProbabilityTheory.isStdCircularComplexGaussianFamily_def`,
  `ProbabilityTheory.isStdCircularComplexGaussianFamily_iff`,
  `ProbabilityTheory.IsStdCircularComplexGaussianFamily.isProbabilityMeasure`,
  `ProbabilityTheory.IsStdCircularComplexGaussianFamily.measurable`,
  `ProbabilityTheory.IsStdCircularComplexGaussianFamily.hasLaw_finset`,
  `ProbabilityTheory.IsStdCircularComplexGaussianFamily.hasLaw_unit`,
  `ProbabilityTheory.IsStdCircularComplexGaussianFamily.iIndepFun`,
  `ProbabilityTheory.isStdCircularComplexGaussianFamily_of_iIndepFun`,
  `ProbabilityTheory.isStdCircularComplexGaussianFamily_iff_iIndepFun`,
  `ProbabilityTheory.instIsStdCircularComplexGaussianFamily_infinitePi`,
  `ProbabilityTheory.IsStdCircularComplexGaussianFamily.memLp_prod_conjIf`,
  `ProbabilityTheory.IsStdCircularComplexGaussianFamily.memLp_prod`,
  `ProbabilityTheory.IsStdCircularComplexGaussianFamily.integrable_prod_conjIf`,
  `ProbabilityTheory.IsStdCircularComplexGaussianFamily.integral_prod_conjIf`,
  `ProbabilityTheory.IsStdCircularComplexGaussianFamily.integrable_prod_norm_sq`,
  `ProbabilityTheory.IsStdCircularComplexGaussianFamily.integral_prod_norm_sq_le`,
  `ProbabilityTheory.IsStdCircularComplexGaussianFamily.integral_prod_norm_le`,
  `ProbabilityTheory.IsStdCircularComplexGaussianFamily.integral_prod_norm_even_pow_le`.
- **Concrete witnesses**: `ProbabilityTheory.integral_mul_conj_stdProperComplexGaussian_finOne`,
  `ProbabilityTheory.integral_mul_mul_conj_mul_conj_stdProperComplexGaussian_finOne`,
  `ProbabilityTheory.integral_mul_self_stdProperComplexGaussian_finOne`,
  `ProbabilityTheory.integral_triple_stdProperComplexGaussian_finOne`,
  `ProbabilityTheory.exists_isStdCircularComplexGaussianFamily_fin_arrow_int`,
  `ProbabilityTheory.not_isStdCircularComplexGaussianFamily_const_one`.
-/

public section

open Finset MeasureTheory Matrix
open scoped BigOperators ComplexOrder ENNReal Nat Real

namespace ProbabilityTheory

open TauCeti TauCeti.Probability

/-! ### 1. Signed Conjugation Helper -/

section ConjIf

/-- Conditional complex conjugation controlled by a boolean flag: returns `z` when `s = true` and
`starRingEnd ℂ z` when `s = false`. -/
def conjIf (s : Bool) (z : ℂ) : ℂ :=
  if s then z else starRingEnd ℂ z

/-- Definitional formula for `conjIf`. -/
theorem conjIf_def (s : Bool) (z : ℂ) :
    conjIf s z = if s then z else starRingEnd ℂ z := by rfl

/-- Evaluation of `conjIf` at `true`. -/
@[simp]
theorem conjIf_true (z : ℂ) : conjIf true z = z := by rfl

/-- Evaluation of `conjIf` at `false`. -/
@[simp]
theorem conjIf_false (z : ℂ) : conjIf false z = starRingEnd ℂ z := by rfl

/-- Negating the boolean flag conjugates `conjIf`. -/
@[simp]
theorem conjIf_not (s : Bool) (z : ℂ) :
    conjIf (!s) z = starRingEnd ℂ (conjIf s z) := by cases s <;> simp

/-- `conjIf` preserves the complex norm. -/
@[simp]
theorem norm_conjIf (s : Bool) (z : ℂ) : ‖conjIf s z‖ = ‖z‖ := by cases s <;> simp

/-- `conjIf` distributes over multiplication. -/
@[simp]
theorem conjIf_mul (s : Bool) (z w : ℂ) :
    conjIf s (z * w) = conjIf s z * conjIf s w := by cases s <;> simp

/-- `conjIf` distributes over addition. -/
@[simp]
theorem conjIf_add (s : Bool) (z w : ℂ) :
    conjIf s (z + w) = conjIf s z + conjIf s w := by cases s <;> simp

/-- `conjIf` maps `0` to `0`. -/
@[simp]
theorem conjIf_zero (s : Bool) : conjIf s 0 = 0 := by cases s <;> simp

/-- `conjIf` maps `1` to `1`. -/
@[simp]
theorem conjIf_one (s : Bool) : conjIf s 1 = 1 := by cases s <;> simp

/-- `conjIf` fixes real scalars embedded in `ℂ`. -/
@[simp]
theorem conjIf_ofReal (s : Bool) (x : ℝ) : conjIf s (x : ℂ) = (x : ℂ) := by cases s <;> simp

/-- Conjugating `conjIf s z` flips the sign flag `s` to `!s`. -/
theorem starRingEnd_conjIf (s : Bool) (z : ℂ) :
    starRingEnd ℂ (conjIf s z) = conjIf (!s) z :=
  (conjIf_not s z).symm

/-- Continuity of `conjIf s`. -/
@[simp, fun_prop]
theorem continuous_conjIf (s : Bool) : Continuous (conjIf s) := by
  cases s
  · rw [show conjIf false = ⇑(starRingEnd ℂ) from funext conjIf_false]
    exact Complex.continuous_conj
  · rw [show conjIf true = id from funext conjIf_true]
    exact continuous_id

/-- Measurability of `conjIf s`. -/
@[simp, fun_prop]
theorem measurable_conjIf (s : Bool) : Measurable (conjIf s) :=
  (continuous_conjIf s).measurable

end ConjIf

/-! ### 2. Opposite-Sign Pairings and Bijection with Permutations -/

section OppositeSignPairing

/-- Predicate on a finite partition `P : Finpartition S` asserting that `P` is a pairing and every
pair `{u, v} ∈ P.parts` carries opposite boolean signs (`sgn v = !sgn u`). -/
def IsOppositeSignPairing {α : Type*} [DecidableEq α] {S : Finset α}
    (sgn : α → Bool) (P : Finpartition S) : Prop :=
  P.IsPairing ∧ ∀ B ∈ P.parts, ∀ u ∈ B, ∀ v ∈ B, u ≠ v → sgn v = !sgn u

/-- Definitional formula for `IsOppositeSignPairing`. -/
theorem isOppositeSignPairing_def {α : Type*} [DecidableEq α] {S : Finset α}
    (sgn : α → Bool) (P : Finpartition S) :
    IsOppositeSignPairing sgn P =
      (P.IsPairing ∧ ∀ B ∈ P.parts, ∀ u ∈ B, ∀ v ∈ B, u ≠ v → sgn v = !sgn u) := by rfl

/-- Characterization of `IsOppositeSignPairing`. -/
@[simp]
theorem isOppositeSignPairing_iff {α : Type*} [DecidableEq α] {S : Finset α}
    (sgn : α → Bool) (P : Finpartition S) :
    IsOppositeSignPairing sgn P ↔
      P.IsPairing ∧ ∀ B ∈ P.parts, ∀ u ∈ B, ∀ v ∈ B, u ≠ v → sgn v = !sgn u := Iff.rfl

/-- Decidability of `IsOppositeSignPairing` on finite partitions of `S`. -/
instance instDecidablePredIsOppositeSignPairing {α : Type*} [DecidableEq α] {S : Finset α}
    (sgn : α → Bool) : DecidablePred (IsOppositeSignPairing (S := S) sgn) := fun P ↦
  decidable_of_iff _ (isOppositeSignPairing_iff sgn P).symm

/-- A finite partition `P` of `S` is an opposite-sign pairing for `sgn` if and only if every block
`B ∈ P.parts` has the form `{i, j}` with `i ∈ S.filter (fun u ↦ sgn u = true)` and
`j ∈ S.filter (fun u ↦ sgn u = false)`. -/
theorem isOppositeSignPairing_iff_cross {α : Type*} [DecidableEq α] {S : Finset α}
    (sgn : α → Bool) (P : Finpartition S) :
    IsOppositeSignPairing sgn P ↔
      ∀ B ∈ P.parts, ∃ i ∈ S.filter (fun u ↦ sgn u = true),
        ∃ j ∈ S.filter (fun u ↦ sgn u = false), B = {i, j} := by
  refine ⟨fun hP B hB ↦ ?_, fun hcross ↦ ?_⟩
  · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finpartition.isPairing_iff.mp hP.1 B hB)
    have huS : u ∈ S := P.le hB (mem_insert_self u {v})
    have hvS : v ∈ S := P.le hB (mem_insert_of_mem (mem_singleton_self v))
    have hsgn : sgn v = !sgn u :=
      hP.2 _ hB u (mem_insert_self u {v}) v (mem_insert_of_mem (mem_singleton_self v)) huv
    cases hsu : sgn u
    · exact ⟨v, mem_filter.mpr ⟨hvS, by simp [hsgn, hsu]⟩,
        u, mem_filter.mpr ⟨huS, hsu⟩, Finset.pair_comm u v⟩
    · exact ⟨u, mem_filter.mpr ⟨huS, hsu⟩, v, mem_filter.mpr ⟨hvS, by simp [hsgn, hsu]⟩, rfl⟩
  · refine (isOppositeSignPairing_iff sgn P).mpr ⟨Finpartition.isPairing_iff.mpr fun B hB ↦ ?_, ?_⟩
    · obtain ⟨i, hi, j, hj, rfl⟩ := hcross B hB
      refine Finset.card_pair fun hEq ↦ Bool.false_ne_true ?_
      have h1 : sgn i = true := (mem_filter.mp hi).2
      rwa [hEq, (mem_filter.mp hj).2] at h1
    · intro B hB u hu v hv huv
      obtain ⟨i, hi, j, hj, rfl⟩ := hcross B hB
      have hsi : sgn i = true := (mem_filter.mp hi).2
      have hsj : sgn j = false := (mem_filter.mp hj).2
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · simp [hsi, hsj]
      · simp [hsi, hsj]
      · exact (huv rfl).elim

/-- In an opposite-sign pairing `P` of `S`, every positive-sign element `i` has a unique
negative-sign partner `j` such that `{i, j} ∈ P.parts`. -/
theorem IsOppositeSignPairing.existsUnique_partner {α : Type*} [DecidableEq α] {S : Finset α}
    {sgn : α → Bool} {P : Finpartition S} (hP : IsOppositeSignPairing sgn P)
    (i : S.filter (fun u ↦ sgn u = true)) :
    ∃! j : S.filter (fun u ↦ sgn u = false), ({i.1, j.1} : Finset α) ∈ P.parts := by
  obtain ⟨B, hB, hiB⟩ := P.exists_mem (mem_filter.mp i.2).1
  obtain ⟨i', _, j, hj, rfl⟩ := (isOppositeSignPairing_iff_cross sgn P).mp hP B hB
  have hii' : i.1 = i' := by
    simp only [mem_insert, mem_singleton] at hiB
    refine hiB.resolve_right fun hEq ↦ Bool.false_ne_true ?_
    have h1 : sgn i.1 = true := (mem_filter.mp i.2).2
    rwa [hEq, (mem_filter.mp hj).2] at h1
  subst hii'
  refine ⟨⟨j, hj⟩, hB, fun k hk ↦ Subtype.ext ?_⟩
  have heq := P.eq_of_mem_parts hk hB (mem_insert_self i.1 {k.1}) (mem_insert_self i.1 {j})
  have hk_mem : k.1 ∈ ({i.1, j} : Finset α) := heq ▸ mem_insert_of_mem (mem_singleton_self k.1)
  simp only [mem_insert, mem_singleton] at hk_mem
  refine hk_mem.resolve_left fun hki ↦ Bool.false_ne_true ?_
  have h2 : sgn k.1 = false := (mem_filter.mp k.2).2
  rw [hki, (mem_filter.mp i.2).2] at h2; exact h2.symm

private lemma oppositeSignPairing_bijective {α : Type*} [DecidableEq α] {S : Finset α}
    {sgn : α → Bool} {P : Finpartition S} (hP : IsOppositeSignPairing sgn P) :
    Function.Bijective (fun i : S.filter (fun u ↦ sgn u = true) ↦
      (hP.existsUnique_partner i).choose) := by
  refine ⟨fun i₁ i₂ hEq ↦ Subtype.ext ?_, fun j ↦ ?_⟩
  · let f := fun i : S.filter (fun u ↦ sgn u = true) ↦ (hP.existsUnique_partner i).choose
    change f i₁ = f i₂ at hEq
    have h1 : ({i₁.1, (f i₁).1} : Finset α) ∈ P.parts :=
      (hP.existsUnique_partner i₁).choose_spec.1
    have h2 : ({i₂.1, (f i₂).1} : Finset α) ∈ P.parts :=
      (hP.existsUnique_partner i₂).choose_spec.1
    rw [← hEq] at h2
    have heq := P.eq_of_mem_parts h1 h2 (a := (f i₁).1)
      (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
    have hi1 : i₁.1 ∈ ({i₂.1, (f i₁).1} : Finset α) := heq ▸ mem_insert_self i₁.1 _
    simp only [mem_insert, mem_singleton] at hi1
    refine hi1.resolve_right fun h ↦ Bool.false_ne_true ?_
    have hs1 : sgn i₁.1 = true := (mem_filter.mp i₁.2).2
    rwa [h, (mem_filter.mp (f i₁).2).2] at hs1
  · obtain ⟨B, hB, hjB⟩ := P.exists_mem (mem_filter.mp j.2).1
    obtain ⟨i, hi, j', _, rfl⟩ := (isOppositeSignPairing_iff_cross sgn P).mp hP B hB
    have hjj' : j.1 = j' := by
      simp only [mem_insert, mem_singleton] at hjB
      refine hjB.resolve_left fun hEq ↦ Bool.false_ne_true ?_
      have hs1 : sgn j.1 = false := (mem_filter.mp j.2).2
      rw [hEq, (mem_filter.mp hi).2] at hs1; exact hs1.symm
    subst hjj'
    exact ⟨⟨i, hi⟩, ((hP.existsUnique_partner ⟨i, hi⟩).choose_spec.2 j hB).symm⟩

/-- If the positive-sign and negative-sign subsets of `S` have unequal cardinalities, there are no
opposite-sign pairings of `S`. -/
theorem filter_isOppositeSignPairing_eq_empty_of_card_ne {α : Type*} [DecidableEq α]
    (S : Finset α) (sgn : α → Bool)
    (hcard : #(S.filter fun i ↦ sgn i = true) ≠ #(S.filter fun i ↦ sgn i = false)) :
    (Finset.univ.filter fun P : Finpartition S ↦ IsOppositeSignPairing sgn P) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  exact fun _ _ hP ↦ hcard (by
    simpa only [Fintype.card_coe] using
      Fintype.card_of_bijective (oppositeSignPairing_bijective hP))

private noncomputable def finpartitionOfPerm {α : Type*} [DecidableEq α] {S : Finset α}
    (sgn : α → Bool)
    (e : (S.filter fun i ↦ sgn i = true) ≃ (S.filter fun i ↦ sgn i = false))
    (σ : Equiv.Perm (S.filter fun i ↦ sgn i = true)) : Finpartition S where
  parts := Finset.univ.image fun i : S.filter (fun u ↦ sgn u = true) ↦
    ({i.1, (e (σ i)).1} : Finset α)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hB₂
    have hi : i₁ ≠ i₂ := fun h ↦ hne (by subst h; rfl)
    change Disjoint ({i₁.1, (e (σ i₁)).1} : Finset α) ({i₂.1, (e (σ i₂)).1} : Finset α)
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [mem_insert, mem_singleton] at hz₁ hz₂
    have hsi₁ : sgn i₁.1 = true := (mem_filter.mp i₁.2).2
    have hsi₂ : sgn i₂.1 = true := (mem_filter.mp i₂.2).2
    have hsj₁ : sgn (e (σ i₁)).1 = false := (mem_filter.mp (e (σ i₁)).2).2
    have hsj₂ : sgn (e (σ i₂)).1 = false := (mem_filter.mp (e (σ i₂)).2).2
    rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h
    · exact hi (Subtype.ext h)
    · rw [h, hsj₂] at hsi₁; exact Bool.false_ne_true hsi₁
    · rw [h, hsi₂] at hsj₁; exact Bool.false_ne_true hsj₁.symm
    · exact hi (σ.injective (e.injective (Subtype.ext h)))
  sup_parts := by
    ext z
    simp only [mem_sup, mem_image, mem_univ, true_and, id_eq]
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨_, ⟨i, rfl⟩, hz⟩
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (mem_filter.mp i.2).1
      · exact (mem_filter.mp (e (σ i)).2).1
    · cases hsz : sgn z
      · exact ⟨_, ⟨σ.symm (e.symm ⟨z, mem_filter.mpr ⟨hz, hsz⟩⟩), rfl⟩, by simp⟩
      · exact ⟨_, ⟨⟨z, mem_filter.mpr ⟨hz, hsz⟩⟩, rfl⟩, by simp⟩
  bot_notMem := by simp [Finset.bot_eq_empty]

private lemma finpartitionOfPerm_isOppositeSignPairing {α : Type*} [DecidableEq α]
    {S : Finset α} (sgn : α → Bool)
    (e : (S.filter fun i ↦ sgn i = true) ≃ (S.filter fun i ↦ sgn i = false))
    (σ : Equiv.Perm (S.filter fun i ↦ sgn i = true)) :
    IsOppositeSignPairing sgn (finpartitionOfPerm sgn e σ) := by
  rw [isOppositeSignPairing_iff_cross]
  intro B hB
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
  exact ⟨i.1, i.2, (e (σ i)).1, (e (σ i)).2, rfl⟩

/-- Explicit equivalence between opposite-sign pairings of `S` and permutations of the positive-sign
subset `S.filter (fun i ↦ sgn i = true)`, given any bijection `e` between the positive-sign and
negative-sign subsets. -/
noncomputable def oppositeSignPairingEquivPerm {α : Type*} [DecidableEq α]
    {S : Finset α} (sgn : α → Bool)
    (e : (S.filter fun i ↦ sgn i = true) ≃ (S.filter fun i ↦ sgn i = false)) :
    {P : Finpartition S // IsOppositeSignPairing sgn P} ≃
      Equiv.Perm (S.filter fun i ↦ sgn i = true) where
  toFun P := Equiv.ofBijective (fun i ↦ e.symm (P.2.existsUnique_partner i).choose)
    (e.symm.bijective.comp (oppositeSignPairing_bijective P.2))
  invFun σ := ⟨finpartitionOfPerm sgn e σ, finpartitionOfPerm_isOppositeSignPairing sgn e σ⟩
  left_inv P := by
    refine Subtype.ext (Finpartition.ext (Finset.ext fun B ↦ ?_))
    simp only [finpartitionOfPerm, mem_image, mem_univ, true_and, Equiv.ofBijective_apply,
      Equiv.apply_symm_apply]
    refine ⟨?_, fun hB ↦ ?_⟩
    · rintro ⟨i, rfl⟩
      exact (P.2.existsUnique_partner i).choose_spec.1
    · obtain ⟨i, hi, j, hj, rfl⟩ := (isOppositeSignPairing_iff_cross sgn P.1).mp P.2 B hB
      exact ⟨⟨i, hi⟩, congrArg (fun k : S.filter (fun u ↦ sgn u = false) ↦ ({i, k.1} : Finset α))
        ((P.2.existsUnique_partner ⟨i, hi⟩).choose_spec.2 ⟨j, hj⟩ hB).symm⟩
  right_inv σ := by
    ext i
    simp only [Equiv.ofBijective_apply]
    have hmem : ({i.1, (e (σ i)).1} : Finset α) ∈ (finpartitionOfPerm sgn e σ).parts :=
      mem_image.mpr ⟨i, mem_univ i, rfl⟩
    have huniq := ((finpartitionOfPerm_isOppositeSignPairing sgn e σ).existsUnique_partner
      i).choose_spec.2 ⟨(e (σ i)).1, (e (σ i)).2⟩ hmem
    change (e.symm ((finpartitionOfPerm_isOppositeSignPairing sgn e σ).existsUnique_partner
      i).choose).1 = (σ i).1
    rw [← huniq, Equiv.symm_apply_apply]

/-- Definitional characterization of `oppositeSignPairingEquivPerm` on an opposite-sign pairing. -/
theorem oppositeSignPairingEquivPerm_def {α : Type*} [DecidableEq α]
    {S : Finset α} (sgn : α → Bool)
    (e : (S.filter fun i ↦ sgn i = true) ≃ (S.filter fun i ↦ sgn i = false))
    (P : {P : Finpartition S // IsOppositeSignPairing sgn P}) :
    ⇑(oppositeSignPairingEquivPerm sgn e P) =
      fun i ↦ e.symm (P.2.existsUnique_partner i).choose := by rfl

/-- Parts of the opposite-sign pairing induced by a permutation `σ`. -/
@[simp]
theorem oppositeSignPairingEquivPerm_symm_parts {α : Type*} [DecidableEq α]
    {S : Finset α} (sgn : α → Bool)
    (e : (S.filter fun i ↦ sgn i = true) ≃ (S.filter fun i ↦ sgn i = false))
    (σ : Equiv.Perm (S.filter fun i ↦ sgn i = true)) :
    ((oppositeSignPairingEquivPerm sgn e).symm σ).1.parts =
      Finset.univ.image fun i : S.filter (fun u ↦ sgn u = true) ↦
        ({i.1, (e (σ i)).1} : Finset α) := by rfl

/-- Each positive-sign element `i` is paired with `e (oppositeSignPairingEquivPerm sgn e P i)` in
`P`. -/
theorem pair_mem_parts_oppositeSignPairingEquivPerm {α : Type*} [DecidableEq α]
    {S : Finset α} (sgn : α → Bool)
    (e : (S.filter fun i ↦ sgn i = true) ≃ (S.filter fun i ↦ sgn i = false))
    (P : {P : Finpartition S // IsOppositeSignPairing sgn P})
    (i : S.filter fun u ↦ sgn u = true) :
    ({i.1, (e (oppositeSignPairingEquivPerm sgn e P i)).1} : Finset α) ∈ P.1.parts := by
  have h : ({i.1, (e (oppositeSignPairingEquivPerm sgn e P i)).1} : Finset α) ∈
      ((oppositeSignPairingEquivPerm sgn e).symm (oppositeSignPairingEquivPerm sgn e P)).1.parts :=
    by rw [oppositeSignPairingEquivPerm_symm_parts]; exact mem_image.mpr ⟨i, mem_univ i, rfl⟩
  rwa [Equiv.symm_apply_apply] at h

/-- Characterization of the permutation value `oppositeSignPairingEquivPerm sgn e P i = k` by
block membership in `P.parts`. -/
@[simp]
theorem oppositeSignPairingEquivPerm_apply_eq_iff {α : Type*} [DecidableEq α]
    {S : Finset α} (sgn : α → Bool)
    (e : (S.filter fun i ↦ sgn i = true) ≃ (S.filter fun i ↦ sgn i = false))
    (P : {P : Finpartition S // IsOppositeSignPairing sgn P})
    (i k : S.filter fun u ↦ sgn u = true) :
    oppositeSignPairingEquivPerm sgn e P i = k ↔ ({i.1, (e k).1} : Finset α) ∈ P.1.parts := by
  refine ⟨fun hk ↦ hk ▸ pair_mem_parts_oppositeSignPairingEquivPerm sgn e P i, fun hmem ↦ ?_⟩
  have h1 := ((P.2.existsUnique_partner i).choose_spec.2 (e k) hmem).symm
  have h2 := ((P.2.existsUnique_partner i).choose_spec.2
    (e (oppositeSignPairingEquivPerm sgn e P i))
    (pair_mem_parts_oppositeSignPairingEquivPerm sgn e P i)).symm
  exact e.injective (h2.symm.trans h1)

/-- When the positive-sign and negative-sign subsets have equal cardinality, the number of
opposite-sign pairings of `S` equals `(#(S.filter fun i ↦ sgn i = true))!`. -/
theorem card_filter_isOppositeSignPairing_of_card_eq {α : Type*} [DecidableEq α]
    (S : Finset α) (sgn : α → Bool)
    (hcard : #(S.filter fun i ↦ sgn i = true) = #(S.filter fun i ↦ sgn i = false)) :
    #(Finset.univ.filter fun P : Finpartition S ↦ IsOppositeSignPairing sgn P) =
      (#(S.filter fun i ↦ sgn i = true))! := by
  rw [← Fintype.card_subtype,
    Fintype.card_congr (oppositeSignPairingEquivPerm sgn (Finset.equivOfCardEq hcard)),
    Fintype.card_perm, Fintype.card_coe]

/-- Exact enumeration of opposite-sign pairings of `S` for `sgn`: `(#I)!` when `#I = #J` and `0`
otherwise, where `I` and `J` are the `true` and `false` fibers of `sgn` in `S`. -/
theorem card_filter_isOppositeSignPairing {α : Type*} [DecidableEq α]
    (S : Finset α) (sgn : α → Bool) :
    #(Finset.univ.filter fun P : Finpartition S ↦ IsOppositeSignPairing sgn P) =
      if #(S.filter fun i ↦ sgn i = true) = #(S.filter fun i ↦ sgn i = false) then
        (#(S.filter fun i ↦ sgn i = true))!
      else 0 := by
  split_ifs with hcard
  · exact card_filter_isOppositeSignPairing_of_card_eq S sgn hcard
  · rw [filter_isOppositeSignPairing_eq_empty_of_card_ne S sgn hcard, Finset.card_empty]

/-- Subtype cardinality form of `card_filter_isOppositeSignPairing`. -/
theorem card_subtype_isOppositeSignPairing {α : Type*} [DecidableEq α]
    (S : Finset α) (sgn : α → Bool) :
    Fintype.card {P : Finpartition S // IsOppositeSignPairing sgn P} =
      if #(S.filter fun i ↦ sgn i = true) = #(S.filter fun i ↦ sgn i = false) then
        (#(S.filter fun i ↦ sgn i = true))!
      else 0 := by
  rw [Fintype.card_subtype, card_filter_isOppositeSignPairing]

end OppositeSignPairing

/-! ### 3. Standard Circular Complex Gaussian Bridge to Real Product Gaussians -/

section RealToComplexBridge

/-- Assemble a complex vector `ι → ℂ` from independent real coordinates `g : ι × Fin 2 → ℝ`
via `z i = (1 / √2) * (g (i, 0) + I * g (i, 1))`. -/
noncomputable def stdComplexFromRealPi {ι : Type*} (g : ι × Fin 2 → ℝ) : ι → ℂ :=
  fun i ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((g (i, 0) : ℂ) + Complex.I * (g (i, 1) : ℂ))

/-- Unapplied definitional formula for `stdComplexFromRealPi`. -/
theorem stdComplexFromRealPi_def (ι : Type*) :
    (stdComplexFromRealPi : (ι × Fin 2 → ℝ) → ι → ℂ) =
      fun g i ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((g (i, 0) : ℂ) + Complex.I * (g (i, 1) : ℂ)) := by
  rfl

/-- Evaluation formula for `stdComplexFromRealPi`. -/
@[simp, grind =]
theorem stdComplexFromRealPi_apply {ι : Type*} (g : ι × Fin 2 → ℝ) (i : ι) :
    stdComplexFromRealPi g i =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((g (i, 0) : ℂ) + Complex.I * (g (i, 1) : ℂ)) := by rfl

/-- Continuity of `stdComplexFromRealPi`. -/
@[fun_prop]
theorem continuous_stdComplexFromRealPi {ι : Type*} :
    Continuous (stdComplexFromRealPi : (ι × Fin 2 → ℝ) → ι → ℂ) := by
  refine continuous_pi fun i ↦ ?_
  simp only [stdComplexFromRealPi_apply]; fun_prop

/-- Measurability of `stdComplexFromRealPi`. -/
@[fun_prop]
theorem measurable_stdComplexFromRealPi {ι : Type*} :
    Measurable (stdComplexFromRealPi : (ι × Fin 2 → ℝ) → ι → ℂ) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp only [stdComplexFromRealPi_apply]; fun_prop

private def sumEquivProdFinTwo (ι : Type*) : (ι ⊕ ι) ≃ (ι × Fin 2) where
  toFun := Sum.elim (fun i ↦ (i, 0)) (fun i ↦ (i, 1))
  invFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv k := by cases k <;> simp
  right_inv p := by rcases p with ⟨i, b⟩; fin_cases b <;> simp

private lemma complexGaussianRealCovariance_one (ι : Type*) [DecidableEq ι] :
    complexGaussianRealCovariance (1 : Matrix ι ι ℂ) =
      (1 / Real.sqrt 2) ^ 2 • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
  have hhalf : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  ext a b; rw [hhalf]
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      by_cases hij : i = j <;> simp [complexGaussianRealCovariance_inl_inl, hij, div_eq_mul_inv]
    | inr j =>
      by_cases hij : i = j <;> simp [complexGaussianRealCovariance_inl_inr, hij]
  | inr i =>
    cases b with
    | inl j =>
      by_cases hij : i = j <;> simp [complexGaussianRealCovariance_inr_inl, hij]
    | inr j =>
      by_cases hij : i = j <;> simp [complexGaussianRealCovariance_inr_inr, hij, div_eq_mul_inv]

/-- Pushing forward the product of i.i.d. standard real Gaussians `Measure.pi (fun _ : ι × Fin 2
↦ gaussianReal 0 1)` along `stdComplexFromRealPi` produces the standard circularly symmetric
proper complex Gaussian measure `properComplexGaussianMeasure 0 1`. -/
theorem map_stdComplexFromRealPi_pi_gaussianReal (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (Measure.pi fun _ : ι × Fin 2 ↦ gaussianReal 0 1).map stdComplexFromRealPi =
      properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) := by
  let μpi : Measure (ι × Fin 2 → ℝ) := Measure.pi fun _ : ι × Fin 2 ↦ gaussianReal 0 1
  let e := sumEquivProdFinTwo ι
  let L₁ : (ι × Fin 2 → ℝ) → (ι ⊕ ι → ℝ) := fun g k ↦ g (e k)
  let L₂ : (ι ⊕ ι → ℝ) → EuclideanSpace ℝ (ι ⊕ ι) := WithLp.toLp 2
  let L₃ : EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι) :=
    fun x ↦ (0 : EuclideanSpace ℝ (ι ⊕ ι)) + (1 / Real.sqrt 2 : ℝ) • x
  have hcomp : complexToRealEuclidean ι ∘ stdComplexFromRealPi = L₃ ∘ L₂ ∘ L₁ := by
    ext g k
    cases k with
    | inl i =>
      simp only [Function.comp_apply, complexToRealEuclidean_apply, Sum.elim_inl,
        stdComplexFromRealPi_apply, L₃, L₂, L₁, e, sumEquivProdFinTwo, Equiv.coe_fn_mk,
        zero_add, PiLp.smul_apply, smul_eq_mul, Complex.mul_re, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, zero_mul, add_zero]
    | inr i =>
      simp only [Function.comp_apply, complexToRealEuclidean_apply, Sum.elim_inr,
        stdComplexFromRealPi_apply, L₃, L₂, L₁, e, sumEquivProdFinTwo, Equiv.coe_fn_mk,
        zero_add, PiLp.smul_apply, smul_eq_mul, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, add_zero, one_mul]
  have hmap₁ : μpi.map L₁ = Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1 := by
    have hfn : L₁ = ⇑(MeasurableEquiv.piCongrLeft (fun _ : ι ⊕ ι ↦ ℝ) e.symm) := by
      ext g k; simp [L₁, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    rw [hfn]; exact Measure.pi_map_piCongrLeft e.symm (fun _ : ι ⊕ ι ↦ gaussianReal 0 1)
  have hmap₂ : (Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1).map L₂ =
      multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι)) (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
    simpa [L₂] using (multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (ι ⊕ ι))).symm
  have hmap₃ : (multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
        (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).map L₃ =
      multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
        (complexGaussianRealCovariance (1 : Matrix ι ι ℂ)) := by
    simpa [L₃, complexGaussianRealCovariance_one] using
      map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
        (Matrix.PosSemidef.one : (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).PosSemidef)
        (0 : EuclideanSpace ℝ (ι ⊕ ι)) (1 / Real.sqrt 2 : ℝ)
  have hreal : (μpi.map stdComplexFromRealPi).map (complexToRealEuclidean ι) =
      multivariateGaussian (complexToRealEuclidean ι 0)
        (complexGaussianRealCovariance (1 : Matrix ι ι ℂ)) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop), hcomp,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop), hmap₁, hmap₂, hmap₃]
    simp
  have hid : (complexToRealEuclidean ι).symm ∘ complexToRealEuclidean ι = id := by
    ext z i; simp
  have hback : ((μpi.map stdComplexFromRealPi).map (complexToRealEuclidean ι)).map
      (complexToRealEuclidean ι).symm = μpi.map stdComplexFromRealPi := by
    rw [Measure.map_map (by fun_prop) (by fun_prop), hid, Measure.map_id]
  rw [← hback, hreal, properComplexGaussianMeasure_def]

/-- If `g : Ω → ι × Fin 2 → ℝ` has law `Measure.pi fun _ ↦ gaussianReal 0 1`, then
`fun ω ↦ stdComplexFromRealPi (g ω)` has law `properComplexGaussianMeasure 0 1`. -/
theorem hasLaw_stdComplexFromRealPi {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {g : Ω → ι × Fin 2 → ℝ}
    (hg : HasLaw g (Measure.pi fun _ : ι × Fin 2 ↦ gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ stdComplexFromRealPi (g ω))
      (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) P :=
  (HasLaw.mk measurable_stdComplexFromRealPi.aemeasurable
    (map_stdComplexFromRealPi_pi_gaussianReal ι)).comp hg

/-- Pushforward realization of `properComplexGaussianMeasure 0 1` from `stdRealGaussianPi
(2 * Fintype.card ι)` via any coordinate equivalence `e : ι × Fin 2 ≃ Fin (2 * Fintype.card ι)`. -/
theorem map_stdComplexFromRealPi_stdRealGaussianPi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι × Fin 2 ≃ Fin (2 * Fintype.card ι)) :
    (stdRealGaussianPi (2 * Fintype.card ι)).map
        (fun g ↦ stdComplexFromRealPi (fun p ↦ g (e p))) =
      properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) := by
  have hpi : (stdRealGaussianPi (2 * Fintype.card ι)).map (fun g p ↦ g (e p)) =
      Measure.pi fun _ : ι × Fin 2 ↦ gaussianReal 0 1 := by
    have hfn : (fun (g : Fin (2 * Fintype.card ι) → ℝ) p ↦ g (e p)) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : ι × Fin 2 ↦ ℝ) e.symm) := by
      ext g p; simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    rw [stdRealGaussianPi_def, hfn]
    exact Measure.pi_map_piCongrLeft e.symm (fun _ : ι × Fin 2 ↦ gaussianReal 0 1)
  have hcomp : (fun g : Fin (2 * Fintype.card ι) → ℝ ↦ stdComplexFromRealPi (fun p ↦ g (e p))) =
      stdComplexFromRealPi ∘ (fun g p ↦ g (e p)) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hpi,
    map_stdComplexFromRealPi_pi_gaussianReal]

private noncomputable def stdPairToComplex (h : Fin 2 → ℝ) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((h 0 : ℂ) + Complex.I * (h 1 : ℂ))

private lemma measurable_stdPairToComplex : Measurable stdPairToComplex := by
  have h : stdPairToComplex = fun h : Fin 2 → ℝ ↦
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((h 0 : ℂ) + Complex.I * (h 1 : ℂ)) := by rfl
  rw [h]; fun_prop

private lemma properComplexGaussianMeasure_one_eq_pi_aux (κ : Type*) [Fintype κ] [DecidableEq κ] :
    properComplexGaussianMeasure 0 (1 : Matrix κ κ ℂ) =
      Measure.pi fun _ : κ ↦
        (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map stdPairToComplex := by
  let μ₂ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  have huncurry : (Measure.pi fun _ : κ ↦ μ₂).map Function.uncurry =
      Measure.pi fun _ : κ × Fin 2 ↦ gaussianReal 0 1 := by
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi ht)]
    have hpre : Function.uncurry ⁻¹' (Set.univ.pi t) =
        Set.univ.pi (fun i : κ ↦ Set.univ.pi fun b : Fin 2 ↦ t (i, b)) := by ext f; simp
    rw [hpre, Measure.pi_pi, Finset.prod_congr rfl fun i _ ↦
      Measure.pi_pi (fun _ : Fin 2 ↦ gaussianReal 0 1) (fun b ↦ t (i, b)), Fintype.prod_prod_type]
  have hcomp : stdComplexFromRealPi ∘ (Function.uncurry : (κ → Fin 2 → ℝ) → κ × Fin 2 → ℝ) =
      fun x k ↦ stdPairToComplex (x k) := by
    ext x k; simp [stdPairToComplex, stdComplexFromRealPi_apply]
  rw [← map_stdComplexFromRealPi_pi_gaussianReal κ, ← huncurry,
    Measure.map_map (by fun_prop) (by fun_prop), hcomp,
    Measure.pi_map_pi fun _ ↦ measurable_stdPairToComplex.aemeasurable]

/-- The standard circularly symmetric proper complex Gaussian measure on `ι → ℂ` is the product
measure of i.i.d. 1D standard circular complex Gaussians. -/
theorem properComplexGaussianMeasure_one_eq_pi (ι : Type*) [Fintype ι] [DecidableEq ι] :
    properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) =
      Measure.pi fun _ : ι ↦
        (properComplexGaussianMeasure 0 (1 : Matrix Unit Unit ℂ)).map (fun z ↦ z ()) := by
  have hunit : (properComplexGaussianMeasure 0 (1 : Matrix Unit Unit ℂ)).map (fun z ↦ z ()) =
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map stdPairToComplex := by
    rw [properComplexGaussianMeasure_one_eq_pi_aux Unit]
    have heval := (measurePreserving_eval (fun _ : Unit ↦
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map stdPairToComplex) ()).map_eq
    simpa [Function.eval] using heval
  rw [properComplexGaussianMeasure_one_eq_pi_aux ι, hunit]

end RealToComplexBridge

/-! ### 4. Complex Isserlis Theorem and Arbitrary-Index Families -/

section ComplexIsserlisMeasure

/-- Every finite product of optionally conjugated coordinates of a standard circular complex
Gaussian vector belongs to `L^p` for every finite `p : ℝ≥0∞`. -/
theorem memLp_prod_conjIf_properComplexGaussianMeasure {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset α) (idx : α → ι) (sgn : α → Bool) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun z : ι → ℂ ↦ ∏ j ∈ S, conjIf (sgn j) (z (idx j)))
      p (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) := by
  classical
  let μ := properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)
  change MemLp (fun z : ι → ℂ ↦ ∏ j ∈ S, conjIf (sgn j) (z (idx j))) p μ
  induction S using Finset.induction generalizing p with
  | empty =>
    simpa using (memLp_const (1 : ℂ) : MemLp (fun _ : ι → ℂ ↦ (1 : ℂ)) p μ)
  | @insert a s ha ih =>
    have hexp : (fun z : ι → ℂ ↦ ∏ j ∈ insert a s, conjIf (sgn j) (z (idx j))) =
        fun z ↦ conjIf (sgn a) (z (idx a)) * ∏ j ∈ s, conjIf (sgn j) (z (idx j)) := by
      ext z; exact Finset.prod_insert ha
    rw [hexp]
    rcases eq_or_ne p 0 with rfl | _
    · exact memLp_zero_iff_aestronglyMeasurable.mpr (by fun_prop)
    · have h2p : 2 * p ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hp
      have h_holder : ENNReal.HolderTriple (2 * p) (2 * p) p := by
        refine ⟨?_⟩
        rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← two_mul, ← mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      have ha_base : MemLp (fun z : ι → ℂ ↦ z (idx a)) (2 * p) μ :=
        memLp_apply_properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) (idx a) (2 * p) h2p
      have ha_conj : MemLp (fun z : ι → ℂ ↦ conjIf (sgn a) (z (idx a))) (2 * p) μ := by
        cases h : sgn a
        · have hst : (fun z : ι → ℂ ↦ conjIf false (z (idx a))) = star (fun z ↦ z (idx a)) := by
            ext z; simp
          rw [hst]; exact ha_base.star
        · simpa only [conjIf_true] using ha_base
      exact ha_conj.fun_mul (ih h2p)

/-- Integrability of any finite product of optionally conjugated coordinates under
`properComplexGaussianMeasure 0 1`. -/
theorem integrable_prod_conjIf_properComplexGaussianMeasure {α ι : Type*}
    [Fintype ι] [DecidableEq ι] (S : Finset α) (idx : α → ι) (sgn : α → Bool) :
    Integrable (fun z : ι → ℂ ↦ ∏ j ∈ S, conjIf (sgn j) (z (idx j)))
      (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) :=
  memLp_one_iff_integrable.mp
    (memLp_prod_conjIf_properComplexGaussianMeasure S idx sgn (p := 1) (by simp))

private noncomputable def stdComplexCoeff {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι × Fin 2 ≃ Fin (2 * Fintype.card ι)) (idx : α → ι) (pos : Bool)
    (j : α) (a : Fin (2 * Fintype.card ι)) : ℂ :=
  if (e.symm a).1 = idx j then
    if (e.symm a).2 = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ)
    else (if pos then Complex.I else -Complex.I) * ((1 / Real.sqrt 2 : ℝ) : ℂ)
  else 0

private lemma stdComplexCoeff_sum_eq {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι × Fin 2 ≃ Fin (2 * Fintype.card ι)) (idx : α → ι) (pos : Bool) (j : α)
    (g : Fin (2 * Fintype.card ι) → ℝ) :
    (∑ a : Fin (2 * Fintype.card ι), stdComplexCoeff e idx pos j a * (g a : ℂ)) =
      conjIf pos (stdComplexFromRealPi (fun p ↦ g (e p)) (idx j)) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [← Fintype.sum_equiv e (fun p : ι × Fin 2 ↦ stdComplexCoeff e idx pos j (e p) * (g (e p) : ℂ))
      (fun a ↦ stdComplexCoeff e idx pos j a * (g a : ℂ)) (fun _ ↦ rfl),
    Fintype.sum_prod_type, Finset.sum_eq_single (idx j)]
  · rw [Fin.sum_univ_two]
    cases pos <;> simp only [stdComplexCoeff, Equiv.symm_apply_apply, ↓reduceIte,
      Fin.isValue, h10, Bool.false_eq_true, conjIf_false, conjIf_true,
      stdComplexFromRealPi_apply, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I] <;> ring
  · intro i _ hi; rw [Fin.sum_univ_two]; simp [stdComplexCoeff, hi]
  · intro hmem; exact (hmem (mem_univ (idx j))).elim

private lemma stdComplexCoeff_cov {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι × Fin 2 ≃ Fin (2 * Fintype.card ι)) (idx : α → ι) (p₁ p₂ : Bool) (u v : α) :
    (∑ a : Fin (2 * Fintype.card ι),
        stdComplexCoeff e idx p₁ u a * stdComplexCoeff e idx p₂ v a) =
      if p₁ = p₂ then 0 else if idx u = idx v then 1 else 0 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [← Fintype.sum_equiv e
      (fun p : ι × Fin 2 ↦ stdComplexCoeff e idx p₁ u (e p) * stdComplexCoeff e idx p₂ v (e p))
      (fun a ↦ stdComplexCoeff e idx p₁ u a * stdComplexCoeff e idx p₂ v a) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  have hs2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; push_cast; rfl
  by_cases huv : idx u = idx v
  · rw [Finset.sum_eq_single (idx u)]
    · rw [Fin.sum_univ_two]
      cases p₁ <;> cases p₂ <;>
        simp only [stdComplexCoeff, Equiv.symm_apply_apply, huv, ↓reduceIte,
          Fin.isValue, h10, Bool.false_eq_true, Bool.true_eq_false]
      · linear_combination (1 + Complex.I ^ 2) * hs2 + (1 / 2 : ℂ) * Complex.I_sq
      · linear_combination (1 - Complex.I ^ 2) * hs2 - (1 / 2 : ℂ) * Complex.I_sq
      · linear_combination (1 - Complex.I ^ 2) * hs2 - (1 / 2 : ℂ) * Complex.I_sq
      · linear_combination (1 + Complex.I ^ 2) * hs2 + (1 / 2 : ℂ) * Complex.I_sq
    · intro i _ hi; rw [Fin.sum_univ_two]; simp [stdComplexCoeff, hi]
    · intro hmem; exact (hmem (mem_univ (idx u))).elim
  · rw [Finset.sum_eq_zero]
    · simp [huv]
    · intro i _; rw [Fin.sum_univ_two]
      by_cases hi : i = idx u <;> simp [stdComplexCoeff, hi, huv]

/-- **Complex Isserlis Theorem (Bipartite Opposite-Sign Wick Formula)** on the standard circular
complex Gaussian measure `properComplexGaussianMeasure 0 1`. -/
theorem integral_prod_conjIf_properComplexGaussianMeasure {α ι : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (S : Finset α) (idx : α → ι) (sgn : α → Bool) :
    ∫ z : ι → ℂ, (∏ j ∈ S, conjIf (sgn j) (z (idx j)))
        ∂(properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition S ↦ IsOppositeSignPairing sgn P),
        ∏ B ∈ P.parts, if ∀ u ∈ B, ∀ v ∈ B, idx u = idx v then (1 : ℂ) else 0 := by
  let e : ι × Fin 2 ≃ Fin (2 * Fintype.card ι) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod, mul_comm])
  let I : Finset α := S.filter fun j ↦ sgn j = true
  let J : Finset α := S.filter fun j ↦ sgn j = false
  let cX := stdComplexCoeff e idx true
  let cY := stdComplexCoeff e idx false
  have hXX : ∀ u v, ∑ a : Fin (2 * Fintype.card ι), cX u a * cX v a = 0 := fun u v ↦ by
    simpa [cX] using stdComplexCoeff_cov e idx true true u v
  have hYY : ∀ u v, ∑ a : Fin (2 * Fintype.card ι), cY u a * cY v a = 0 := fun u v ↦ by
    simpa [cY] using stdComplexCoeff_cov e idx false false u v
  have hXY : ∀ u v, ∑ a : Fin (2 * Fintype.card ι), cX u a * cY v a =
      if idx u = idx v then (1 : ℂ) else 0 := fun u v ↦ by
    simpa [cX, cY] using stdComplexCoeff_cov e idx true false u v
  have hpush : ∫ z : ι → ℂ, (∏ j ∈ S, conjIf (sgn j) (z (idx j)))
        ∂(properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) =
      ∫ g : Fin (2 * Fintype.card ι) → ℝ,
        (∏ i ∈ I, ∑ a : Fin (2 * Fintype.card ι), cX i a * (g a : ℂ)) *
        (∏ j ∈ J, ∑ a : Fin (2 * Fintype.card ι), cY j a * (g a : ℂ))
          ∂(stdRealGaussianPi (2 * Fintype.card ι)) := by
    have hm₁ : Measurable (fun g : Fin (2 * Fintype.card ι) → ℝ ↦
        stdComplexFromRealPi (fun p ↦ g (e p))) :=
      measurable_stdComplexFromRealPi.comp (measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (e p))
    have hm₂ : Measurable (fun z : ι → ℂ ↦ ∏ j ∈ S, conjIf (sgn j) (z (idx j))) :=
      Finset.measurable_prod S fun j _ ↦ (measurable_conjIf (sgn j)).comp (measurable_pi_apply _)
    rw [← map_stdComplexFromRealPi_stdRealGaussianPi e,
      integral_map hm₁.aemeasurable hm₂.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    dsimp only
    have hsplit : (∏ j ∈ S, conjIf (sgn j) (stdComplexFromRealPi (fun p ↦ g (e p)) (idx j))) =
        (∏ i ∈ I, conjIf (sgn i) (stdComplexFromRealPi (fun p ↦ g (e p)) (idx i))) *
        (∏ j ∈ J, conjIf (sgn j) (stdComplexFromRealPi (fun p ↦ g (e p)) (idx j))) := by
      have hJ : S.filter (fun j ↦ ¬ sgn j = true) = J := by ext j; simp [J, Bool.not_eq_true]
      rw [← hJ]
      exact (Finset.prod_filter_mul_prod_filter_not S (fun j ↦ sgn j = true)
        (fun j ↦ conjIf (sgn j) (stdComplexFromRealPi (fun p ↦ g (e p)) (idx j)))).symm
    rw [hsplit]
    congr 1
    · exact Finset.prod_congr rfl fun i hi ↦ by
        rw [(mem_filter.mp hi).2, ← stdComplexCoeff_sum_eq e idx true i g]
    · exact Finset.prod_congr rfl fun j hj ↦ by
        rw [(mem_filter.mp hj).2, ← stdComplexCoeff_sum_eq e idx false j g]
  rw [hpush]
  by_cases hcard : #I = #J
  · let eIJ : I ≃ J := Finset.equivOfCardEq hcard
    let Bmat : Matrix α α ℂ := Matrix.of fun u v ↦ if idx u = idx v then (1 : ℂ) else 0
    have hB : ∀ u v, Bmat u v = ∑ a : Fin (2 * Fintype.card ι), cX u a * cY v a := fun u v ↦ by
      simp [Bmat, hXY u v]
    rw [integral_mul_prod_linForm_eq_permanent cX cY hXX hYY Bmat hB I J eIJ,
      ← Matrix.permanent_transpose, Matrix.permanent]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    have hsub : (∑ σ : Equiv.Perm I, ∏ i : I, Bmat i.1 (eIJ (σ i)).1) =
        ∑ P : {P : Finpartition S // IsOppositeSignPairing sgn P},
          ∏ B ∈ P.1.parts, if ∀ u ∈ B, ∀ v ∈ B, idx u = idx v then (1 : ℂ) else 0 := by
      refine Fintype.sum_equiv (oppositeSignPairingEquivPerm sgn eIJ).symm _ _ fun σ ↦ ?_
      have hinj : Set.InjOn (fun i : I ↦ ({i.1, (eIJ (σ i)).1} : Finset α))
          (Finset.univ : Finset I) := by
        intro i₁ _ i₂ _ hEq
        dsimp only at hEq
        have hi₁ : i₁.1 ∈ ({i₂.1, (eIJ (σ i₂)).1} : Finset α) := hEq ▸ mem_insert_self i₁.1 _
        simp only [mem_insert, mem_singleton] at hi₁
        refine hi₁.elim Subtype.ext fun h ↦ (Bool.false_ne_true ?_).elim
        have hs1 : sgn i₁.1 = true := (mem_filter.mp i₁.2).2
        rwa [h, (mem_filter.mp (eIJ (σ i₂)).2).2] at hs1
      rw [oppositeSignPairingEquivPerm_symm_parts, Finset.prod_image hinj]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hiff : (∀ u ∈ ({i.1, (eIJ (σ i)).1} : Finset α),
          ∀ v ∈ ({i.1, (eIJ (σ i)).1} : Finset α), idx u = idx v) ↔
          idx i.1 = idx (eIJ (σ i)).1 := by
        refine ⟨fun h ↦ h i.1 (mem_insert_self _ _) _ (mem_insert_of_mem (mem_singleton_self _)),
          fun h u hu v hv ↦ ?_⟩
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
          first | rfl | exact h | exact h.symm
      by_cases h₁ : idx i.1 = idx (eIJ (σ i)).1
      · simp [Bmat, h₁]
      · rw [ite_eq_right_iff.mpr fun h ↦ (h₁ (hiff.mp h)).elim]
        simp [Bmat, h₁]
    rw [hsub]
    exact (Finset.sum_subtype
      (Finset.univ.filter fun P : Finpartition S ↦ IsOppositeSignPairing sgn P)
      (p := IsOppositeSignPairing sgn)
      (fun P ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun P ↦ ∏ B ∈ P.parts, if ∀ u ∈ B, ∀ v ∈ B, idx u = idx v then (1 : ℂ) else 0)).symm
  · rw [integral_mul_prod_linForm_eq_zero_of_card_ne cX cY hXX hYY I J hcard,
      filter_isOppositeSignPairing_eq_empty_of_card_ne S sgn hcard, Finset.sum_empty]

section HasLawComplexIsserlis

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  {P : Measure Ω} {Z : Ω → ι → ℂ}

/-- `L^p` membership of finite products of optionally conjugated coordinates for a random vector
with law `properComplexGaussianMeasure 0 1`. -/
theorem HasLaw.memLp_prod_conjIf_stdComplexGaussian {α : Type*}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) P)
    (S : Finset α) (idx : α → ι) (sgn : α → Bool) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ ∏ j ∈ S, conjIf (sgn j) (Z ω (idx j))) p P :=
  hZ.memLp_fun_comp (memLp_prod_conjIf_properComplexGaussianMeasure S idx sgn hp)

/-- Integrability of finite products of optionally conjugated coordinates for a random vector with
law `properComplexGaussianMeasure 0 1`. -/
theorem HasLaw.integrable_prod_conjIf_stdComplexGaussian {α : Type*}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) P)
    (S : Finset α) (idx : α → ι) (sgn : α → Bool) :
    Integrable (fun ω ↦ ∏ j ∈ S, conjIf (sgn j) (Z ω (idx j))) P :=
  hZ.integrable_fun_comp (integrable_prod_conjIf_properComplexGaussianMeasure S idx sgn)

/-- **Complex Isserlis Theorem (`HasLaw` form)** for a random vector with law
`properComplexGaussianMeasure 0 1`. -/
theorem HasLaw.integral_prod_conjIf_stdComplexGaussian {α : Type*} [DecidableEq α]
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) P)
    (S : Finset α) (idx : α → ι) (sgn : α → Bool) :
    ∫ ω, (∏ j ∈ S, conjIf (sgn j) (Z ω (idx j))) ∂P =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition S ↦ IsOppositeSignPairing sgn P),
        ∏ B ∈ P.parts, if ∀ u ∈ B, ∀ v ∈ B, idx u = idx v then (1 : ℂ) else 0 :=
  (hZ.integral_comp (integrable_prod_conjIf_properComplexGaussianMeasure S idx
    sgn).aestronglyMeasurable).trans
    (integral_prod_conjIf_properComplexGaussianMeasure S idx sgn)

end HasLawComplexIsserlis

end ComplexIsserlisMeasure

/-! ### 5. Arbitrary-Index Standard Circular Complex Gaussian Families -/

section ArbitraryIndexFamily

/-- A family of complex random variables `Z : κ → Ω → ℂ` on a measurable space `Ω` is a
**standard circularly symmetric complex Gaussian family** under `P` if `P` is a probability measure,
each `Z k` is measurable, and every finite subfamily has law `properComplexGaussianMeasure 0 1`. -/
def IsStdCircularComplexGaussianFamily {Ω κ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : κ → Ω → ℂ) : Prop :=
  IsProbabilityMeasure P ∧ (∀ k, Measurable (Z k)) ∧
    ∀ (s : Finset κ) [DecidableEq s], HasLaw (fun ω (k : s) ↦ Z k.1 ω)
      (properComplexGaussianMeasure 0 (1 : Matrix s s ℂ)) P

/-- Definitional formula for `IsStdCircularComplexGaussianFamily`. -/
theorem isStdCircularComplexGaussianFamily_def {Ω κ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : κ → Ω → ℂ) :
    IsStdCircularComplexGaussianFamily P Z =
      (IsProbabilityMeasure P ∧ (∀ k, Measurable (Z k)) ∧
        ∀ (s : Finset κ) [DecidableEq s], HasLaw (fun ω (k : s) ↦ Z k.1 ω)
          (properComplexGaussianMeasure 0 (1 : Matrix s s ℂ)) P) := by rfl

/-- Characterization of `IsStdCircularComplexGaussianFamily`. -/
@[simp]
theorem isStdCircularComplexGaussianFamily_iff {Ω κ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : κ → Ω → ℂ) :
    IsStdCircularComplexGaussianFamily P Z ↔
      IsProbabilityMeasure P ∧ (∀ k, Measurable (Z k)) ∧
        ∀ (s : Finset κ) [DecidableEq s], HasLaw (fun ω (k : s) ↦ Z k.1 ω)
          (properComplexGaussianMeasure 0 (1 : Matrix s s ℂ)) P := Iff.rfl

/-- A standard circular complex Gaussian family is defined on a probability measure. -/
theorem IsStdCircularComplexGaussianFamily.isProbabilityMeasure {Ω κ : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z : κ → Ω → ℂ}
    (hZ : IsStdCircularComplexGaussianFamily P Z) : IsProbabilityMeasure P := hZ.1

/-- Every member of a standard circular complex Gaussian family is measurable. -/
theorem IsStdCircularComplexGaussianFamily.measurable {Ω κ : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z : κ → Ω → ℂ}
    (hZ : IsStdCircularComplexGaussianFamily P Z) (k : κ) : Measurable (Z k) := hZ.2.1 k

/-- Every finite subfamily of a standard circular complex Gaussian family has law
`properComplexGaussianMeasure 0 1`. -/
theorem IsStdCircularComplexGaussianFamily.hasLaw_finset {Ω κ : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z : κ → Ω → ℂ}
    (hZ : IsStdCircularComplexGaussianFamily P Z) (s : Finset κ) [DecidableEq s] :
    HasLaw (fun ω (k : s) ↦ Z k.1 ω)
      (properComplexGaussianMeasure 0 (1 : Matrix s s ℂ)) P := hZ.2.2 s

/-- Every single coordinate `Z k` of a standard circular complex Gaussian family has the
1-dimensional law `properComplexGaussianMeasure 0 1` on `Unit → ℂ`. -/
theorem IsStdCircularComplexGaussianFamily.hasLaw_unit {Ω κ : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z : κ → Ω → ℂ}
    (hZ : IsStdCircularComplexGaussianFamily P Z) (k : κ) :
    HasLaw (fun ω (_ : Unit) ↦ Z k ω)
      (properComplexGaussianMeasure 0 (1 : Matrix Unit Unit ℂ)) P := by
  classical
  let f : Unit → ({k} : Finset κ) := fun _ ↦ ⟨k, mem_singleton_self k⟩
  have hsub : (1 : Matrix ({k} : Finset κ) ({k} : Finset κ) ℂ).submatrix f f = 1 := by
    ext u v; rw [Subsingleton.elim u v]; simp
  have hcomp :=
    HasLaw.comp_properComplexGaussianMeasure (hZ.hasLaw_finset {k}) Matrix.PosSemidef.one f
  have hmean : (0 : ({k} : Finset κ) → ℂ) ∘ f = 0 := rfl
  rwa [hmean, hsub] at hcomp

/-- A standard circular complex Gaussian family is mutually independent (`iIndepFun`). -/
theorem IsStdCircularComplexGaussianFamily.iIndepFun {Ω κ : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z : κ → Ω → ℂ}
    (hZ : IsStdCircularComplexGaussianFamily P Z) : iIndepFun Z P := by
  classical
  have := hZ.isProbabilityMeasure
  rw [iIndepFun_iff_finset]
  intro s
  have hX : ∀ k : s, HasLaw (s.restrict Z k)
      ((properComplexGaussianMeasure 0 (1 : Matrix Unit Unit ℂ)).map (fun z ↦ z ())) P :=
    fun k ↦ (HasLaw.mk (X := fun z : Unit → ℂ ↦ z ())
      (measurable_pi_apply ()).aemeasurable rfl).comp (hZ.hasLaw_unit k.1)
  rw [iIndepFun_iff_hasLaw_pi_pi hX, ← properComplexGaussianMeasure_one_eq_pi s]
  exact hZ.hasLaw_finset s

/-- **Bridge from `iIndepFun` and 1D standard marginals**: an independent family of measurable
complex random variables whose 1D marginals are `properComplexGaussianMeasure 0 1` forms a
standard circular complex Gaussian family. -/
theorem isStdCircularComplexGaussianFamily_of_iIndepFun {Ω κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : κ → Ω → ℂ}
    (hMeas : ∀ k, Measurable (Z k)) (hIndep : iIndepFun Z P)
    (h1D : ∀ k, HasLaw (fun ω (_ : Unit) ↦ Z k ω)
      (properComplexGaussianMeasure 0 (1 : Matrix Unit Unit ℂ)) P) :
    IsStdCircularComplexGaussianFamily P Z := by
  refine ⟨inferInstance, hMeas, fun s _ ↦ ?_⟩
  have hZ1D : ∀ k : κ, HasLaw (Z k)
      ((properComplexGaussianMeasure 0 (1 : Matrix Unit Unit ℂ)).map (fun z ↦ z ())) P :=
    fun k ↦ (HasLaw.mk (X := fun z : Unit → ℂ ↦ z ())
      (measurable_pi_apply ()).aemeasurable rfl).comp (h1D k)
  have hpi := (hIndep.precomp Subtype.val_injective).hasLaw_pi (fun k : s ↦ hZ1D k.1)
  rwa [← properComplexGaussianMeasure_one_eq_pi s] at hpi

/-- Equivalence between `IsStdCircularComplexGaussianFamily` and mutual independence with 1D
standard circular complex Gaussian marginals (for measurable families on probability spaces). -/
theorem isStdCircularComplexGaussianFamily_iff_iIndepFun {Ω κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : κ → Ω → ℂ}
    (hMeas : ∀ k, Measurable (Z k)) :
    IsStdCircularComplexGaussianFamily P Z ↔
      iIndepFun Z P ∧ ∀ k, HasLaw (fun ω (_ : Unit) ↦ Z k ω)
        (properComplexGaussianMeasure 0 (1 : Matrix Unit Unit ℂ)) P :=
  ⟨fun hZ ↦ ⟨hZ.iIndepFun, hZ.hasLaw_unit⟩,
    fun ⟨hIndep, h1D⟩ ↦ isStdCircularComplexGaussianFamily_of_iIndepFun hMeas hIndep h1D⟩

/-- **Canonical Infinite-Product Witness**: on any index type `κ : Type*`, the coordinate
evaluation family `Z k ω = ω k ()` on `κ → Unit → ℂ` equipped with `Measure.infinitePi (fun _ : κ
↦ properComplexGaussianMeasure 0 (1 : Matrix Unit Unit ℂ))` is a standard circular complex
Gaussian family. -/
theorem instIsStdCircularComplexGaussianFamily_infinitePi (κ : Type*) :
    IsStdCircularComplexGaussianFamily
      (Measure.infinitePi fun _ : κ ↦ properComplexGaussianMeasure 0 (1 : Matrix Unit Unit ℂ))
      (fun k (ω : κ → Unit → ℂ) ↦ ω k ()) := by
  let μ₁ := properComplexGaussianMeasure (0 : Unit → ℂ) (1 : Matrix Unit Unit ℂ)
  refine isStdCircularComplexGaussianFamily_of_iIndepFun
    (P := Measure.infinitePi fun _ : κ ↦ μ₁)
    (fun k ↦ (measurable_pi_apply ()).comp (measurable_pi_apply k))
    (iIndepFun_infinitePi (X := fun (_ : κ) (u : Unit → ℂ) ↦ u ())
      fun _ ↦ measurable_pi_apply ()) fun k ↦ ?_
  have heval : (fun (ω : κ → Unit → ℂ) (_ : Unit) ↦ ω k ()) = Function.eval k := by
    ext ω u; rw [Subsingleton.elim u ()]
  rw [heval]
  exact (measurePreserving_eval_infinitePi (fun _ : κ ↦ μ₁) k).hasLaw

section FamilyMoments

variable {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : κ → Ω → ℂ}

private lemma memLp_prod_conjIf_helper
    (hZ : IsStdCircularComplexGaussianFamily P Z) {α : Type*}
    (S : Finset α) (idx : α → κ) (sgn : α → Bool) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ ∏ j ∈ S, conjIf (sgn j) (Z (idx j) ω)) p P := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
  · have := hZ.isProbabilityMeasure
    simpa using (memLp_const (1 : ℂ) : MemLp (fun _ : Ω ↦ (1 : ℂ)) p P)
  · let s : Finset κ := S.image idx
    let idx' : α → s := fun j ↦ if hj : j ∈ S then ⟨idx j, mem_image_of_mem idx hj⟩
      else ⟨idx j₀, mem_image_of_mem idx hj₀⟩
    have heq : (fun ω ↦ ∏ j ∈ S, conjIf (sgn j) (Z (idx j) ω)) =
        fun ω ↦ ∏ j ∈ S, conjIf (sgn j) ((fun ω (k : s) ↦ Z k.1 ω) ω (idx' j)) := by
      ext ω; exact Finset.prod_congr rfl fun j hj ↦ by simp [idx', hj]
    rw [heq]
    exact (hZ.hasLaw_finset s).memLp_prod_conjIf_stdComplexGaussian S idx' sgn hp

/-- `L^p` membership of finite products of optionally conjugated variables from a standard circular
complex Gaussian family for every finite `p : ℝ≥0∞`. -/
theorem IsStdCircularComplexGaussianFamily.memLp_prod_conjIf
    (hZ : IsStdCircularComplexGaussianFamily P Z) {α : Type*}
    (S : Finset α) (idx : α → κ) (sgn : α → Bool) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ ∏ j ∈ S, conjIf (sgn j) (Z (idx j) ω)) p P :=
  memLp_prod_conjIf_helper hZ S idx sgn hp

/-- `L^p` membership of finite products of variables from a standard circular complex Gaussian
family for every finite `p : ℝ≥0∞`. -/
theorem IsStdCircularComplexGaussianFamily.memLp_prod
    (hZ : IsStdCircularComplexGaussianFamily P Z) {α : Type*}
    (S : Finset α) (idx : α → κ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ ∏ j ∈ S, Z (idx j) ω) p P := by
  simpa only [conjIf_true] using hZ.memLp_prod_conjIf S idx (fun _ ↦ true) hp

/-- Integrability of finite products of optionally conjugated variables from a standard circular
complex Gaussian family. -/
theorem IsStdCircularComplexGaussianFamily.integrable_prod_conjIf
    (hZ : IsStdCircularComplexGaussianFamily P Z) {α : Type*}
    (S : Finset α) (idx : α → κ) (sgn : α → Bool) :
    Integrable (fun ω ↦ ∏ j ∈ S, conjIf (sgn j) (Z (idx j) ω)) P :=
  memLp_one_iff_integrable.mp (hZ.memLp_prod_conjIf S idx sgn (p := 1) (by simp))

/-- **Arbitrary-Index Complex Isserlis Theorem**: for any standard circular complex Gaussian family
`Z : κ → Ω → ℂ` and any finite multiset of signed factors `(S, idx, sgn)`, the expectation of
`∏ j ∈ S, conjIf (sgn j) (Z (idx j) ω)` equals the sum over opposite-sign pairings of `S` of the
product of block-constancy indicators. -/
theorem IsStdCircularComplexGaussianFamily.integral_prod_conjIf
    (hZ : IsStdCircularComplexGaussianFamily P Z) {α : Type*} [DecidableEq κ] [DecidableEq α]
    (S : Finset α) (idx : α → κ) (sgn : α → Bool) :
    ∫ ω, (∏ j ∈ S, conjIf (sgn j) (Z (idx j) ω)) ∂P =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition S ↦ IsOppositeSignPairing sgn P),
        ∏ B ∈ P.parts, if ∀ u ∈ B, ∀ v ∈ B, idx u = idx v then (1 : ℂ) else 0 := by
  have := hZ.isProbabilityMeasure
  rcases S.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
  · have huniq : (Finset.univ.filter fun Q : Finpartition (∅ : Finset α) ↦
        IsOppositeSignPairing sgn Q) = {Finpartition.empty (Finset α)} := by
      ext Q; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      have hQ : Q = Finpartition.empty (Finset α) := by
        ext B; simp [Finpartition.parts_eq_empty_iff.mpr rfl]
      subst hQ; simp [isOppositeSignPairing_iff, Finpartition.isPairing_iff]
    rw [huniq, Finset.sum_singleton, Finpartition.empty_parts, Finset.prod_empty]
    simp only [Finset.prod_empty, integral_const, probReal_univ, one_smul]
  · let s : Finset κ := S.image idx
    let idx' : α → s := fun j ↦ if hj : j ∈ S then ⟨idx j, mem_image_of_mem idx hj⟩
      else ⟨idx j₀, mem_image_of_mem idx hj₀⟩
    have heq : (fun ω ↦ ∏ j ∈ S, conjIf (sgn j) (Z (idx j) ω)) =
        fun ω ↦ ∏ j ∈ S, conjIf (sgn j) ((fun ω (k : s) ↦ Z k.1 ω) ω (idx' j)) := by
      ext ω; exact Finset.prod_congr rfl fun j hj ↦ by simp [idx', hj]
    rw [heq, (hZ.hasLaw_finset s).integral_prod_conjIf_stdComplexGaussian S idx' sgn]
    refine Finset.sum_congr rfl fun Q _ ↦ Finset.prod_congr rfl fun B hB ↦ ?_
    have hiff : (∀ u ∈ B, ∀ v ∈ B, idx' u = idx' v) ↔ ∀ u ∈ B, ∀ v ∈ B, idx u = idx v :=
      ⟨fun h u hu v hv ↦ by
        simpa [idx', Q.le hB hu, Q.le hB hv] using congrArg Subtype.val (h u hu v hv),
       fun h u hu v hv ↦ Subtype.ext (by
        simpa [idx', Q.le hB hu, Q.le hB hv] using h u hu v hv)⟩
    simp [hiff]

/-- Integrability of the squared-modulus product `ω ↦ ∏ j ∈ S, ‖Z (idx j) ω‖ ^ 2`. -/
theorem IsStdCircularComplexGaussianFamily.integrable_prod_norm_sq
    (hZ : IsStdCircularComplexGaussianFamily P Z) {α : Type*}
    (S : Finset α) (idx : α → κ) :
    Integrable (fun ω ↦ ∏ j ∈ S, ‖Z (idx j) ω‖ ^ 2) P := by
  have heq : (fun ω ↦ ∏ j ∈ S, ‖Z (idx j) ω‖ ^ 2) = fun ω ↦ ‖∏ j ∈ S, Z (idx j) ω‖ ^ 2 := by
    ext ω; rw [norm_prod, Finset.prod_pow]
  rw [heq]
  exact (hZ.memLp_prod S idx (p := 2) (by simp)).integrable_norm_pow (by norm_num)

/-- Second-moment factorial bound for finite products of a standard circular complex Gaussian
family: `∫ ω, ∏ j ∈ S, ‖Z (idx j) ω‖ ^ 2 ∂P ≤ (#S)!`. -/
theorem IsStdCircularComplexGaussianFamily.integral_prod_norm_sq_le
    (hZ : IsStdCircularComplexGaussianFamily P Z) {α : Type*}
    (S : Finset α) (idx : α → κ) :
    ∫ ω, (∏ j ∈ S, ‖Z (idx j) ω‖ ^ 2) ∂P ≤ ((#S)! : ℝ) := by
  classical
  let idx₂ : α ⊕ α → κ := Sum.elim idx idx
  let sgn₂ : α ⊕ α → Bool := Sum.elim (fun _ ↦ true) (fun _ ↦ false)
  let S₂ : Finset (α ⊕ α) := S.disjSum S
  have hprod : (fun ω ↦ ∏ j ∈ S, ‖Z (idx j) ω‖ ^ 2) =
      fun ω ↦ (∏ p ∈ S₂, conjIf (sgn₂ p) (Z (idx₂ p) ω)).re := by
    ext ω
    have hc : (∏ p ∈ S₂, conjIf (sgn₂ p) (Z (idx₂ p) ω)) =
        ∏ j ∈ S, ((‖Z (idx j) ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.prod_disjSum]
      simp only [idx₂, sgn₂, Sum.elim_inl, Sum.elim_inr, conjIf_true, conjIf_false,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hc, ← Complex.ofReal_prod, Complex.ofReal_re]
  have hre : ∫ ω, (∏ p ∈ S₂, conjIf (sgn₂ p) (Z (idx₂ p) ω)).re ∂P =
      (∫ ω, (∏ p ∈ S₂, conjIf (sgn₂ p) (Z (idx₂ p) ω)) ∂P).re := by
    simpa only [RCLike.re_eq_complex_re] using integral_re (hZ.integrable_prod_conjIf S₂ idx₂ sgn₂)
  rw [hprod, hre, hZ.integral_prod_conjIf S₂ idx₂ sgn₂, Complex.re_sum]
  have hterm : ∀ Q : Finpartition S₂,
      (∏ B ∈ Q.parts, if ∀ u ∈ B, ∀ v ∈ B, idx₂ u = idx₂ v then (1 : ℂ) else 0).re ≤ 1 := by
    intro Q
    have hprod_re : (∏ B ∈ Q.parts,
        if ∀ u ∈ B, ∀ v ∈ B, idx₂ u = idx₂ v then (1 : ℂ) else 0) =
        ((∏ B ∈ Q.parts, if ∀ u ∈ B, ∀ v ∈ B, idx₂ u = idx₂ v then (1 : ℝ) else 0 : ℝ) :
          ℂ) := by
      push_cast; exact Finset.prod_congr rfl fun B _ ↦ by split_ifs <;> simp
    rw [hprod_re, Complex.ofReal_re]
    exact Finset.prod_le_one₀ (fun _ _ ↦ by split_ifs <;> norm_num)
      fun _ _ ↦ by split_ifs <;> norm_num
  have hI : S₂.filter (fun p ↦ sgn₂ p = true) = S.map Function.Embedding.inl := by
    ext p; cases p <;> simp [S₂, sgn₂, Finset.mem_disjSum]
  have hJ : S₂.filter (fun p ↦ sgn₂ p = false) = S.map Function.Embedding.inr := by
    ext p; cases p <;> simp [S₂, sgn₂, Finset.mem_disjSum]
  have hcard : #(Finset.univ.filter fun Q : Finpartition S₂ ↦ IsOppositeSignPairing sgn₂ Q) =
      (#S)! := by
    rw [card_filter_isOppositeSignPairing_of_card_eq, hI, Finset.card_map]
    rw [hI, hJ, Finset.card_map, Finset.card_map]
  calc ∑ Q ∈ Finset.univ.filter (fun Q : Finpartition S₂ ↦ IsOppositeSignPairing sgn₂ Q),
        (∏ B ∈ Q.parts, if ∀ u ∈ B, ∀ v ∈ B, idx₂ u = idx₂ v then (1 : ℂ) else 0).re
      ≤ ∑ _Q ∈ Finset.univ.filter (fun Q : Finpartition S₂ ↦ IsOppositeSignPairing sgn₂ Q),
          (1 : ℝ) := Finset.sum_le_sum fun Q _ ↦ hterm Q
    _ = ((#S)! : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]

/-- `L^1` moment bound for finite products of optionally conjugated variables from a standard
circular complex Gaussian family: `∫ ω, ‖∏ j ∈ S, conjIf (sgn j) (Z (idx j) ω)‖ ∂P ≤ √(#S)!`. -/
theorem IsStdCircularComplexGaussianFamily.integral_prod_norm_le
    (hZ : IsStdCircularComplexGaussianFamily P Z) {α : Type*}
    (S : Finset α) (idx : α → κ) (sgn : α → Bool) :
    ∫ ω, ‖∏ j ∈ S, conjIf (sgn j) (Z (idx j) ω)‖ ∂P ≤ Real.sqrt ((#S)! : ℝ) := by
  have := hZ.isProbabilityMeasure
  let f : Ω → ℝ := fun ω ↦ ‖∏ j ∈ S, conjIf (sgn j) (Z (idx j) ω)‖
  let m : ℝ := ∫ ω, f ω ∂P
  have hf_int : Integrable f P := (hZ.integrable_prod_conjIf S idx sgn).norm
  have hsq_eq : (fun ω ↦ f ω ^ 2) = fun ω ↦ ∏ j ∈ S, ‖Z (idx j) ω‖ ^ 2 := by
    ext ω; simp [f, norm_prod, Finset.prod_pow]
  have hf2_int : Integrable (fun ω ↦ f ω ^ 2) P := hsq_eq ▸ hZ.integrable_prod_norm_sq S idx
  have hmul_int : Integrable (fun ω ↦ 2 * m * f ω) P := by
    simpa only [mul_assoc] using hf_int.const_mul (2 * m)
  have hsub1 : Integrable (fun ω ↦ f ω ^ 2 - 2 * m * f ω) P := hf2_int.sub hmul_int
  have hvar_nn : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg (f ω - m)
  have hvar_eq : ∫ ω, (f ω - m) ^ 2 ∂P = (∫ ω, f ω ^ 2 ∂P) - m ^ 2 := by
    have hexp : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ f ω ^ 2 - 2 * m * f ω + m ^ 2 := by
      ext ω; ring
    rw [hexp, integral_add hsub1 (integrable_const (m ^ 2)),
      integral_sub hf2_int hmul_int, integral_const_mul,
      integral_const, probReal_univ, one_smul]
    change (∫ ω, f ω ^ 2 ∂P) - 2 * m * m + m ^ 2 = (∫ ω, f ω ^ 2 ∂P) - m ^ 2
    ring
  rw [hvar_eq] at hvar_nn
  have hm_sq : m ^ 2 ≤ ((#S)! : ℝ) := by
    have hle := hZ.integral_prod_norm_sq_le S idx
    rw [← hsq_eq] at hle
    linarith
  exact Real.le_sqrt_of_sq_le hm_sq

/-- Even-order `L^{2m}` moment bound for finite products of a standard circular complex Gaussian
family: `∫ ω, (∏ j ∈ S, ‖Z (idx j) ω‖) ^ (2 * m) ∂P ≤ (m * #S)!`. -/
theorem IsStdCircularComplexGaussianFamily.integral_prod_norm_even_pow_le
    (hZ : IsStdCircularComplexGaussianFamily P Z) {α : Type*}
    (S : Finset α) (idx : α → κ) (m : ℕ) :
    ∫ ω, (∏ j ∈ S, ‖Z (idx j) ω‖) ^ (2 * m) ∂P ≤ ((m * #S)! : ℝ) := by
  have heq : (fun ω ↦ (∏ j ∈ S, ‖Z (idx j) ω‖) ^ (2 * m)) =
      fun ω ↦ ∏ p ∈ S ×ˢ (Finset.univ : Finset (Fin m)), ‖Z (idx p.1) ω‖ ^ 2 := by
    ext ω; rw [Finset.prod_product]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ ↦ by ring
  rw [heq]
  simpa [Finset.card_product, mul_comm] using
    hZ.integral_prod_norm_sq_le (S ×ˢ (Finset.univ : Finset (Fin m))) (fun p ↦ idx p.1)

end FamilyMoments

end ArbitraryIndexFamily

/-! ### 6. Concrete Positive and Negative Witnesses -/

section Witnesses

private lemma sum_oppositeSignPairing_const_one {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (S : Finset α) (sgn : α → Bool) (idx : α → ι) (hidx : ∀ u v, idx u = idx v) :
    (∑ P ∈ Finset.univ.filter (fun P : Finpartition S ↦ IsOppositeSignPairing sgn P),
      ∏ B ∈ P.parts, if ∀ u ∈ B, ∀ v ∈ B, idx u = idx v then (1 : ℂ) else 0) =
      if #(S.filter fun i ↦ sgn i = true) = #(S.filter fun i ↦ sgn i = false) then
        ((#(S.filter fun i ↦ sgn i = true))! : ℂ) else 0 := by
  have h : ∀ P ∈ Finset.univ.filter (fun P : Finpartition S ↦ IsOppositeSignPairing sgn P),
      (∏ B ∈ P.parts, if ∀ u ∈ B, ∀ v ∈ B, idx u = idx v then (1 : ℂ) else 0) = 1 :=
    fun _ _ ↦ Finset.prod_eq_one fun _ _ ↦
      ite_eq_left_iff.mpr fun hnot ↦ (hnot fun _ _ _ _ ↦ hidx _ _).elim
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_filter_isOppositeSignPairing]
  split_ifs <;> first | rfl | simp

/-- Positive 2-factor witness on `Fin 1`: `∫ z, z 0 * starRingEnd ℂ (z 0) = 1`. -/
theorem integral_mul_conj_stdProperComplexGaussian_finOne :
    ∫ z : Fin 1 → ℂ, z 0 * starRingEnd ℂ (z 0)
        ∂(properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 1 := by
  let sgn : Fin 2 → Bool := ![true, false]
  have hlhs : (fun z : Fin 1 → ℂ ↦ z 0 * starRingEnd ℂ (z 0)) =
      fun z ↦ ∏ j ∈ (Finset.univ : Finset (Fin 2)), conjIf (sgn j) (z 0) := by
    ext z; simp [sgn, Fin.prod_univ_two]
  rw [hlhs, integral_prod_conjIf_properComplexGaussianMeasure Finset.univ (fun _ ↦ (0 : Fin 1)) sgn,
    sum_oppositeSignPairing_const_one Finset.univ sgn (fun _ ↦ (0 : Fin 1)) (fun _ _ ↦ rfl)]
  have hI : #(Finset.univ.filter fun i : Fin 2 ↦ sgn i = true) = 1 := by decide
  have hJ : #(Finset.univ.filter fun i : Fin 2 ↦ sgn i = false) = 1 := by decide
  simp [hI, hJ]

/-- Positive 4-factor witness on `Fin 1`:
`∫ z, z 0 * z 0 * starRingEnd ℂ (z 0) * starRingEnd ℂ (z 0) = 2`. -/
theorem integral_mul_mul_conj_mul_conj_stdProperComplexGaussian_finOne :
    ∫ z : Fin 1 → ℂ, z 0 * z 0 * starRingEnd ℂ (z 0) * starRingEnd ℂ (z 0)
        ∂(properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 2 := by
  let sgn : Fin 4 → Bool := ![true, true, false, false]
  have hlhs : (fun z : Fin 1 → ℂ ↦ z 0 * z 0 * starRingEnd ℂ (z 0) * starRingEnd ℂ (z 0)) =
      fun z ↦ ∏ j ∈ (Finset.univ : Finset (Fin 4)), conjIf (sgn j) (z 0) := by
    ext z; simp [sgn, Fin.prod_univ_four, mul_assoc]
  rw [hlhs, integral_prod_conjIf_properComplexGaussianMeasure Finset.univ (fun _ ↦ (0 : Fin 1)) sgn,
    sum_oppositeSignPairing_const_one Finset.univ sgn (fun _ ↦ (0 : Fin 1)) (fun _ _ ↦ rfl)]
  have hI : #(Finset.univ.filter fun i : Fin 4 ↦ sgn i = true) = 2 := by decide
  have hJ : #(Finset.univ.filter fun i : Fin 4 ↦ sgn i = false) = 2 := by decide
  simp [hI, hJ]

/-- Negative 2-factor witness on `Fin 1`: `∫ z, z 0 * z 0 = 0` (no opposite-sign pairings). -/
theorem integral_mul_self_stdProperComplexGaussian_finOne :
    ∫ z : Fin 1 → ℂ, z 0 * z 0
        ∂(properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 0 := by
  let sgn : Fin 2 → Bool := fun _ ↦ true
  have hlhs : (fun z : Fin 1 → ℂ ↦ z 0 * z 0) =
      fun z ↦ ∏ j ∈ (Finset.univ : Finset (Fin 2)), conjIf (sgn j) (z 0) := by
    ext z; simp only [sgn, Fin.prod_univ_two, conjIf_true]
  rw [hlhs, integral_prod_conjIf_properComplexGaussianMeasure Finset.univ (fun _ ↦ (0 : Fin 1)) sgn,
    filter_isOppositeSignPairing_eq_empty_of_card_ne _ _ (by decide), Finset.sum_empty]

/-- Negative 3-factor witness on `Fin 1`: `∫ z, z 0 * starRingEnd ℂ (z 0) * z 0 = 0`. -/
theorem integral_triple_stdProperComplexGaussian_finOne :
    ∫ z : Fin 1 → ℂ, z 0 * starRingEnd ℂ (z 0) * z 0
        ∂(properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 0 := by
  let sgn : Fin 3 → Bool := ![true, false, true]
  have hlhs : (fun z : Fin 1 → ℂ ↦ z 0 * starRingEnd ℂ (z 0) * z 0) =
      fun z ↦ ∏ j ∈ (Finset.univ : Finset (Fin 3)), conjIf (sgn j) (z 0) := by
    ext z; simp [sgn, Fin.prod_univ_three, mul_assoc]
  rw [hlhs, integral_prod_conjIf_properComplexGaussianMeasure Finset.univ (fun _ ↦ (0 : Fin 1)) sgn,
    filter_isOppositeSignPairing_eq_empty_of_card_ne _ _ (by decide), Finset.sum_empty]

/-- Infinite countable-index non-vacuity witness for `κ = Fin d → ℤ`: constructs a genuine
standard circular complex Gaussian family on `κ` and checks diagonal covariance `1` and
off-diagonal covariance `0`. -/
theorem exists_isStdCircularComplexGaussianFamily_fin_arrow_int (d : ℕ) (k₁ k₂ : Fin d → ℤ)
    (hk : k₁ ≠ k₂) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : (Fin d → ℤ) → Ω → ℂ),
      IsStdCircularComplexGaussianFamily P Z ∧
      ∫ ω, Z k₁ ω * starRingEnd ℂ (Z k₁ ω) ∂P = 1 ∧
      ∫ ω, Z k₁ ω * starRingEnd ℂ (Z k₂ ω) ∂P = 0 := by
  let P : Measure ((Fin d → ℤ) → Unit → ℂ) :=
    Measure.infinitePi fun _ ↦ properComplexGaussianMeasure 0 (1 : Matrix Unit Unit ℂ)
  let Z : (Fin d → ℤ) → ((Fin d → ℤ) → Unit → ℂ) → ℂ := fun k ω ↦ ω k ()
  have hZ := instIsStdCircularComplexGaussianFamily_infinitePi (Fin d → ℤ)
  refine ⟨_, inferInstance, P, Z, hZ, ?_, ?_⟩
  · let sgn : Fin 2 → Bool := ![true, false]
    have heq : (fun ω ↦ Z k₁ ω * starRingEnd ℂ (Z k₁ ω)) =
        fun ω ↦ ∏ j ∈ (Finset.univ : Finset (Fin 2)), conjIf (sgn j) (Z k₁ ω) := by
      ext ω; simp [sgn, Fin.prod_univ_two]
    rw [heq, hZ.integral_prod_conjIf Finset.univ (fun _ ↦ k₁) sgn,
      sum_oppositeSignPairing_const_one Finset.univ sgn (fun _ ↦ k₁) (fun _ _ ↦ rfl)]
    have hI : #(Finset.univ.filter fun i : Fin 2 ↦ sgn i = true) = 1 := by decide
    have hJ : #(Finset.univ.filter fun i : Fin 2 ↦ sgn i = false) = 1 := by decide
    simp [hI, hJ]
  · let sgn : Fin 2 → Bool := ![true, false]
    let idx : Fin 2 → (Fin d → ℤ) := ![k₁, k₂]
    have heq : (fun ω ↦ Z k₁ ω * starRingEnd ℂ (Z k₂ ω)) =
        fun ω ↦ ∏ j ∈ (Finset.univ : Finset (Fin 2)), conjIf (sgn j) (Z (idx j) ω) := by
      ext ω; simp [sgn, idx, Fin.prod_univ_two]
    rw [heq, hZ.integral_prod_conjIf Finset.univ idx sgn]
    refine Finset.sum_eq_zero fun Q hQ ↦ ?_
    have hpart : Q.part 0 ∈ Q.parts := Q.part_mem.mpr (mem_univ 0)
    obtain ⟨i, hi, j, hj, hB⟩ :=
      (isOppositeSignPairing_iff_cross sgn Q).mp (mem_filter.mp hQ).2 (Q.part 0) hpart
    have hi_eq : i = 0 := by have := (mem_filter.mp hi).2; fin_cases i <;> simp_all [sgn]
    have hj_eq : j = 1 := by have := (mem_filter.mp hj).2; fin_cases j <;> simp_all [sgn]
    subst hi_eq hj_eq
    refine Finset.prod_eq_zero hpart ?_
    rw [hB]; split_ifs with hall
    · exact (hk (hall 0 (by simp) 1 (by simp))).elim
    · rfl

/-- Negative witness: the constant unit family `Z _ _ = 1` does not form a standard circular
complex Gaussian family. -/
theorem not_isStdCircularComplexGaussianFamily_const_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) :
    ¬ IsStdCircularComplexGaussianFamily P (fun (_ : ℤ) (_ : Ω) ↦ (1 : ℂ)) := by
  intro hZ
  have := hZ.isProbabilityMeasure
  let sgn : Fin 2 → Bool := fun _ ↦ true
  have h := hZ.integral_prod_conjIf (Finset.univ : Finset (Fin 2)) (fun _ ↦ (0 : ℤ)) sgn
  have hlhs : (fun ω : Ω ↦ ∏ j ∈ (Finset.univ : Finset (Fin 2)),
      conjIf (sgn j) ((fun (_ : ℤ) (_ : Ω) ↦ (1 : ℂ)) 0 ω)) = fun _ ↦ (1 : ℂ) := by
    ext ω; simp [sgn]
  rw [hlhs, integral_const, probReal_univ, one_smul,
    filter_isOppositeSignPairing_eq_empty_of_card_ne _ _ (by decide), Finset.sum_empty] at h
  exact one_ne_zero h

end Witnesses

end ProbabilityTheory
