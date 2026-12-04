/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Count

/-!
# Type A Gelfand–Tsetlin Interlacing, Dominance, and Branching Multiplicities

This module extends the Gelfand–Tsetlin interlacing relation `TauCeti.Interlaces`, the interlacing
interval `TauCeti.interlacingFinset`, and the dominant-weight branching set
`TauCeti.interlacingWeights` under standard Lean axioms with decidability, left-dominance
necessity, contragredient weight duality, combinatorial Type A branching multiplicities,
integer-cast interval product identities, and nontrivial separation examples.

## Main definitions

* `PaperLib.RepresentationTheory.ClassicalGroups.instDecidableInterlaces`: scoped decidability
  instance for `TauCeti.Interlaces`.
* `PaperLib.RepresentationTheory.ClassicalGroups.dualWeight`: contragredient dual
  `i ↦ -lam i.rev` of an integer weight tuple.
* `PaperLib.RepresentationTheory.ClassicalGroups.glBranchingMultiplicity`: combinatorial
  $\mathfrak{gl}_{n+1} \downarrow \mathfrak{gl}_n$ branching multiplicity (`1` when
  `TauCeti.Interlaces lam μ` and `0` otherwise).

## Main results

* `PaperLib.RepresentationTheory.ClassicalGroups.Interlaces.antitone_left`: any sequence
  interlacing `lam` forces `Antitone lam`.
* `PaperLib.RepresentationTheory.ClassicalGroups.interlacingFinset_nonempty_iff`:
  `TauCeti.interlacingFinset lam` is nonempty iff `Antitone lam`.
* `PaperLib.RepresentationTheory.ClassicalGroups.interlaces_add_const_iff` and
  `PaperLib.RepresentationTheory.ClassicalGroups.interlaces_dualWeight_iff`: invariance of
  interlacing under uniform integer shifts and contragredient duality.
* `PaperLib.RepresentationTheory.ClassicalGroups.natCast_card_interlacingFinset_of_antitone` and
  `PaperLib.RepresentationTheory.ClassicalGroups.natCast_card_interlacingWeights`: product formula
  over `ℤ` for the number of interlacing weights of a dominant weight.
* `PaperLib.RepresentationTheory.ClassicalGroups.sum_glBranchingMultiplicity_eq_card_of_subset`
  and `PaperLib.RepresentationTheory.ClassicalGroups.natCast_sum_glBranchingMultiplicity_eq_prod`:
  summation of Type A branching multiplicities over interlacing sets.

## References

* I. M. Gelfand and M. L. Tsetlin, *Finite-dimensional representations of the group of unimodular
  matrices*, Dokl. Akad. Nauk SSSR **71** (1950), 825–828.
* A. I. Molev, *Gelfand–Tsetlin Bases for Classical Lie Algebras*, in *Handbook of Algebra*,
  Vol. 4, Elsevier, 2006, pp. 109–170, doi:10.1016/s1570-7954(06)80006-9.
* A. I. Molev, *Yangians and Classical Lie Algebras*, Mathematical Surveys and Monographs,
  Vol. 143, American Mathematical Society, 2007, doi:10.1090/surv/143.
* R. Goodman and N. R. Wallach, *Symmetry, Representations, and Invariants*, Graduate Texts in
  Mathematics, Vol. 255, Springer, 2009, doi:10.1007/978-0-387-79852-3.
* D. P. Želobenko, *Compact Lie Groups and Their Representations*, Translations of Mathematical
  Monographs, Vol. 40, American Mathematical Society, 1973, doi:10.1090/mmono/040.

## Tags

gelfand-tsetlin, type A, general linear group, interlacing, branching multiplicity, dominant weight
-/

public section

namespace PaperLib.RepresentationTheory.ClassicalGroups

namespace Interlaces

/-- If `μ : Fin n → ℤ` interlaces `lam : Fin (n + 1) → ℤ`, then `lam` is weakly decreasing. -/
theorem antitone_left {n : ℕ} {lam : Fin (n + 1) → ℤ} {μ : Fin n → ℤ}
    (h : TauCeti.Interlaces lam μ) : Antitone lam :=
  Fin.antitone_iff_succ_le.mpr fun i ↦ (h.succ_le i).trans (h.le_castSucc i)

end Interlaces

section Definitions

/-- Interlacing between integer weight tuples `lam : Fin (n + 1) → ℤ` and `μ : Fin n → ℤ` is
decidable. -/
scoped instance instDecidableInterlaces {n : ℕ} (lam : Fin (n + 1) → ℤ) (μ : Fin n → ℤ) :
    Decidable (TauCeti.Interlaces lam μ) :=
  decidable_of_iff (∀ i : Fin n, μ i ≤ lam i.castSucc ∧ lam i.succ ≤ μ i)
    TauCeti.interlaces_iff.symm

/-- The contragredient dual of an integer weight tuple `lam : Fin k → ℤ`, reversing coordinates and
negating entries via `i ↦ -lam i.rev`. -/
@[expose]
def dualWeight {k : ℕ} (lam : Fin k → ℤ) : Fin k → ℤ :=
  fun i ↦ -lam i.rev

/-- Evaluation of `PaperLib.RepresentationTheory.ClassicalGroups.dualWeight` at index `i`. -/
@[simp, grind =]
theorem dualWeight_apply {k : ℕ} (lam : Fin k → ℤ) (i : Fin k) :
    dualWeight lam i = -lam i.rev :=
  rfl

/-- Applying `PaperLib.RepresentationTheory.ClassicalGroups.dualWeight` twice recovers the original
weight tuple. -/
@[simp, grind =]
theorem dualWeight_dualWeight {k : ℕ} (lam : Fin k → ℤ) :
    dualWeight (dualWeight lam) = lam := by
  funext i
  rw [dualWeight_apply, dualWeight_apply, Fin.rev_rev, neg_neg]

/-- Contragredient duality on `Fin k → ℤ` is an involution. -/
theorem dualWeight_involutive {k : ℕ} : Function.Involutive (@dualWeight k) :=
  dualWeight_dualWeight

private theorem antitone_dualWeight {k : ℕ} {lam : Fin k → ℤ} (h : Antitone lam) :
    Antitone (dualWeight lam) := fun i j hij ↦ by
  rw [dualWeight_apply, dualWeight_apply]
  exact Int.neg_le_neg (h (Fin.rev_anti hij))

/-- Contragredient duality preserves weak decrease (`Antitone`) on `Fin k → ℤ`. -/
@[simp, grind =]
theorem antitone_dualWeight_iff {k : ℕ} {lam : Fin k → ℤ} :
    Antitone (dualWeight lam) ↔ Antitone lam :=
  ⟨fun h ↦ by
      have h' := antitone_dualWeight h
      rwa [dualWeight_dualWeight] at h',
    antitone_dualWeight⟩

/-- Combinatorial Type A branching multiplicity from `Fin (n + 1) → ℤ` to `Fin n → ℤ`, equal to `1`
when `μ` interlaces `lam` and `0` otherwise. -/
@[expose]
def glBranchingMultiplicity {n : ℕ} (lam : Fin (n + 1) → ℤ) (μ : Fin n → ℤ) : ℕ :=
  if TauCeti.Interlaces lam μ then 1 else 0

/-- The Type A branching multiplicity equals `1` if and only if `μ` interlaces `lam`. -/
@[simp, grind =]
theorem glBranchingMultiplicity_eq_one_iff {n : ℕ} {lam : Fin (n + 1) → ℤ} {μ : Fin n → ℤ} :
    glBranchingMultiplicity lam μ = 1 ↔ TauCeti.Interlaces lam μ := by
  rw [glBranchingMultiplicity]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false not_false h

/-- The Type A branching multiplicity equals `0` if and only if `μ` does not interlace `lam`. -/
@[simp, grind =]
theorem glBranchingMultiplicity_eq_zero_iff {n : ℕ} {lam : Fin (n + 1) → ℤ} {μ : Fin n → ℤ} :
    glBranchingMultiplicity lam μ = 0 ↔ ¬ TauCeti.Interlaces lam μ := by
  rw [glBranchingMultiplicity]
  split_ifs with h
  · exact iff_of_false not_false (not_not.mpr h)
  · exact iff_of_true rfl h

/-- Every Type A branching multiplicity `glBranchingMultiplicity lam μ` is at most `1`. -/
theorem glBranchingMultiplicity_le_one {n : ℕ} (lam : Fin (n + 1) → ℤ) (μ : Fin n → ℤ) :
    glBranchingMultiplicity lam μ ≤ 1 := by
  rw [glBranchingMultiplicity]
  split_ifs <;> omega

/-- Every Type A branching multiplicity `glBranchingMultiplicity lam μ` is either `0` or `1`. -/
theorem glBranchingMultiplicity_eq_zero_or_one {n : ℕ} (lam : Fin (n + 1) → ℤ)
    (μ : Fin n → ℤ) :
    glBranchingMultiplicity lam μ = 0 ∨ glBranchingMultiplicity lam μ = 1 := by
  rw [glBranchingMultiplicity]
  split_ifs <;> omega

end Definitions

section DominanceAndSymmetries

/-- The upper boundary tuple `i ↦ lam i.castSucc` interlaces any weakly decreasing `lam`. -/
theorem interlaces_castSucc_of_antitone {n : ℕ} {lam : Fin (n + 1) → ℤ} (hlam : Antitone lam) :
    TauCeti.Interlaces lam (fun i ↦ lam i.castSucc) :=
  TauCeti.interlaces_iff.mpr fun i ↦ ⟨le_rfl, hlam i.castSucc_le_succ⟩

/-- The lower boundary tuple `i ↦ lam i.succ` interlaces any weakly decreasing `lam`. -/
theorem interlaces_succ_of_antitone {n : ℕ} {lam : Fin (n + 1) → ℤ} (hlam : Antitone lam) :
    TauCeti.Interlaces lam (fun i ↦ lam i.succ) :=
  TauCeti.interlaces_iff.mpr fun i ↦ ⟨hlam i.castSucc_le_succ, le_rfl⟩

/-- The finite set `TauCeti.interlacingFinset lam` is nonempty if and only if `lam` is weakly
decreasing. -/
theorem interlacingFinset_nonempty_iff {n : ℕ} {lam : Fin (n + 1) → ℤ} :
    (TauCeti.interlacingFinset lam).Nonempty ↔ Antitone lam :=
  ⟨fun ⟨_, hμ⟩ ↦ Interlaces.antitone_left (TauCeti.mem_interlacingFinset.mp hμ),
    fun hlam ↦ ⟨fun i ↦ lam i.castSucc,
      TauCeti.mem_interlacingFinset.mpr (interlaces_castSucc_of_antitone hlam)⟩⟩

/-- The finite set `TauCeti.interlacingFinset lam` is empty if and only if `lam` is not weakly
decreasing. -/
theorem interlacingFinset_eq_empty_iff {n : ℕ} {lam : Fin (n + 1) → ℤ} :
    TauCeti.interlacingFinset lam = ∅ ↔ ¬ Antitone lam :=
  Finset.not_nonempty_iff_eq_empty.symm.trans (not_congr interlacingFinset_nonempty_iff)

/-- The cardinality of `TauCeti.interlacingFinset lam` is positive if and only if `lam` is weakly
decreasing. -/
theorem card_interlacingFinset_pos_iff {n : ℕ} {lam : Fin (n + 1) → ℤ} :
    0 < (TauCeti.interlacingFinset lam).card ↔ Antitone lam :=
  Finset.card_pos.trans interlacingFinset_nonempty_iff

/-- The cardinality of `TauCeti.interlacingFinset lam` is zero if and only if `lam` is not weakly
decreasing. -/
theorem card_interlacingFinset_eq_zero_iff {n : ℕ} {lam : Fin (n + 1) → ℤ} :
    (TauCeti.interlacingFinset lam).card = 0 ↔ ¬ Antitone lam :=
  Finset.card_eq_zero.trans interlacingFinset_eq_empty_iff

/-- Every dominant weight `lam` of rank `n + 1` admits at least one interlacing dominant weight of
rank `n`. -/
theorem interlacingWeights_nonempty {n : ℕ} (lam : TauCeti.DominantWeight (n + 1)) :
    (TauCeti.interlacingWeights lam).Nonempty := by
  have h : TauCeti.Interlaces lam.val (fun i ↦ lam.val i.castSucc) :=
    interlaces_castSucc_of_antitone lam.antitone
  exact ⟨⟨fun i ↦ lam.val i.castSucc, h.antitone⟩, TauCeti.mem_interlacingWeights.mpr h⟩

/-- Translating every entry of `lam` and `μ` by a common integer `c` preserves interlacing.
This is not `@[simp]` because `TauCeti.interlaces_iff` already simplifies `TauCeti.Interlaces`. -/
theorem interlaces_add_const_iff {n : ℕ} {lam : Fin (n + 1) → ℤ} {μ : Fin n → ℤ} (c : ℤ) :
    TauCeti.Interlaces (fun i ↦ lam i + c) (fun i ↦ μ i + c) ↔ TauCeti.Interlaces lam μ := by
  rw [TauCeti.interlaces_iff, TauCeti.interlaces_iff]
  exact forall_congr' fun _ ↦ by omega

private theorem interlaces_dualWeight {n : ℕ} {lam : Fin (n + 1) → ℤ} {μ : Fin n → ℤ}
    (h : TauCeti.Interlaces lam μ) :
    TauCeti.Interlaces (dualWeight lam) (dualWeight μ) :=
  TauCeti.interlaces_iff.mpr fun i ↦ by
    simp only [dualWeight_apply, Fin.rev_castSucc, Fin.rev_succ]
    exact ⟨Int.neg_le_neg (h.succ_le i.rev), Int.neg_le_neg (h.le_castSucc i.rev)⟩

/-- Contragredient duality preserves the interlacing relation.
This is not `@[simp]` because `TauCeti.interlaces_iff` already simplifies `TauCeti.Interlaces`. -/
@[grind =]
theorem interlaces_dualWeight_iff {n : ℕ} {lam : Fin (n + 1) → ℤ} {μ : Fin n → ℤ} :
    TauCeti.Interlaces (dualWeight lam) (dualWeight μ) ↔ TauCeti.Interlaces lam μ :=
  ⟨fun h ↦ by
      have h' := interlaces_dualWeight h
      rwa [dualWeight_dualWeight, dualWeight_dualWeight] at h',
    interlaces_dualWeight⟩

/-- Translating every entry of `lam` and `μ` by a common integer `c` preserves the Type A branching
multiplicity. -/
@[simp]
theorem glBranchingMultiplicity_add_const {n : ℕ} (lam : Fin (n + 1) → ℤ) (μ : Fin n → ℤ)
    (c : ℤ) :
    glBranchingMultiplicity (fun i ↦ lam i + c) (fun i ↦ μ i + c) =
      glBranchingMultiplicity lam μ := by
  simp only [glBranchingMultiplicity, interlaces_add_const_iff]

/-- Contragredient duality preserves the Type A branching multiplicity. -/
@[simp, grind =]
theorem glBranchingMultiplicity_dualWeight {n : ℕ} (lam : Fin (n + 1) → ℤ) (μ : Fin n → ℤ) :
    glBranchingMultiplicity (dualWeight lam) (dualWeight μ) =
      glBranchingMultiplicity lam μ := by
  simp only [glBranchingMultiplicity, interlaces_dualWeight_iff]

end DominanceAndSymmetries

section CardinalityAndSums

/-- For a weakly decreasing sequence `lam : Fin (n + 1) → ℤ`, the integer-cast cardinality of
`TauCeti.interlacingFinset lam` equals `∏ i : Fin n, (lam i.castSucc - lam i.succ + 1)`. -/
theorem natCast_card_interlacingFinset_of_antitone {n : ℕ} {lam : Fin (n + 1) → ℤ}
    (hlam : Antitone lam) :
    ((TauCeti.interlacingFinset lam).card : ℤ) =
      ∏ i : Fin n, (lam i.castSucc - lam i.succ + 1) := by
  rw [TauCeti.card_interlacingFinset, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi : lam i.succ ≤ lam i.castSucc := hlam i.castSucc_le_succ
  omega

/-- Forgetting dominance on `TauCeti.interlacingWeights lam` bijects onto
`TauCeti.interlacingFinset lam.val`. -/
theorem image_val_interlacingWeights {n : ℕ} (lam : TauCeti.DominantWeight (n + 1)) :
    (TauCeti.interlacingWeights lam).image Subtype.val = TauCeti.interlacingFinset lam.val := by
  ext μ
  rw [Finset.mem_image, TauCeti.mem_interlacingFinset]
  refine ⟨?_, fun hμ ↦ ⟨⟨μ, hμ.antitone⟩, TauCeti.mem_interlacingWeights.mpr hμ, rfl⟩⟩
  rintro ⟨ν, hν, rfl⟩
  exact TauCeti.mem_interlacingWeights.mp hν

/-- The number of interlacing dominant weights `TauCeti.interlacingWeights lam` equals the
cardinality of `TauCeti.interlacingFinset lam.val`. -/
theorem card_interlacingWeights {n : ℕ} (lam : TauCeti.DominantWeight (n + 1)) :
    (TauCeti.interlacingWeights lam).card = (TauCeti.interlacingFinset lam.val).card := by
  rw [← image_val_interlacingWeights lam,
    Finset.card_image_of_injective _ Subtype.val_injective]

/-- Over `ℤ`, the number of interlacing dominant weights of `lam` factors as the product of the
interval lengths `lam.val i.castSucc - lam.val i.succ + 1`. -/
theorem natCast_card_interlacingWeights {n : ℕ} (lam : TauCeti.DominantWeight (n + 1)) :
    ((TauCeti.interlacingWeights lam).card : ℤ) =
      ∏ i : Fin n, (lam.val i.castSucc - lam.val i.succ + 1) := by
  rw [card_interlacingWeights, natCast_card_interlacingFinset_of_antitone lam.antitone]

/-- Summing `glBranchingMultiplicity lam` over any finite set `s` containing
`TauCeti.interlacingFinset lam` yields `(TauCeti.interlacingFinset lam).card`. -/
theorem sum_glBranchingMultiplicity_eq_card_of_subset {n : ℕ} {lam : Fin (n + 1) → ℤ}
    {s : Finset (Fin n → ℤ)} (hs : TauCeti.interlacingFinset lam ⊆ s) :
    ∑ μ ∈ s, glBranchingMultiplicity lam μ = (TauCeti.interlacingFinset lam).card := by
  rw [← Finset.sum_subset hs fun μ _ hμ ↦
      glBranchingMultiplicity_eq_zero_iff.mpr (mt TauCeti.mem_interlacingFinset.mpr hμ),
    Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun μ hμ ↦
    glBranchingMultiplicity_eq_one_iff.mpr (TauCeti.mem_interlacingFinset.mp hμ)

/-- Summing `glBranchingMultiplicity lam` over `TauCeti.interlacingFinset lam` recovers its
cardinality. -/
@[simp]
theorem sum_glBranchingMultiplicity_interlacingFinset {n : ℕ} (lam : Fin (n + 1) → ℤ) :
    ∑ μ ∈ TauCeti.interlacingFinset lam, glBranchingMultiplicity lam μ =
      (TauCeti.interlacingFinset lam).card :=
  sum_glBranchingMultiplicity_eq_card_of_subset Finset.Subset.rfl

/-- For a weakly decreasing sequence `lam : Fin (n + 1) → ℤ`, the sum of integer-cast Type A
branching multiplicities over `TauCeti.interlacingFinset lam` equals the product of the interval
lengths `lam i.castSucc - lam i.succ + 1`. -/
theorem natCast_sum_glBranchingMultiplicity_eq_prod {n : ℕ} {lam : Fin (n + 1) → ℤ}
    (hlam : Antitone lam) :
    (∑ μ ∈ TauCeti.interlacingFinset lam, (glBranchingMultiplicity lam μ : ℤ)) =
      ∏ i : Fin n, (lam i.castSucc - lam i.succ + 1) := by
  rw [← Nat.cast_sum, sum_glBranchingMultiplicity_interlacingFinset,
    natCast_card_interlacingFinset_of_antitone hlam]

end CardinalityAndSums

section Examples

/- Positive non-vacuity example: there exist weight tuples `lam : Fin 3 → ℤ` and `μ : Fin 2 → ℤ`
such that `μ` interlaces `lam`. -/
example : ∃ (lam : Fin 3 → ℤ) (μ : Fin 2 → ℤ), TauCeti.Interlaces lam μ := by
  refine ⟨![3, 1, 0], ![2, 1], ?_⟩
  rw [TauCeti.interlaces_iff]
  decide

/- Negative non-vacuity example: there exist dominant weight tuples `lam : Fin 3 → ℤ` and
`μ : Fin 2 → ℤ` such that `μ` does not interlace `lam`. -/
example :
    ∃ (lam : Fin 3 → ℤ) (μ : Fin 2 → ℤ),
      Antitone lam ∧ Antitone μ ∧ ¬ TauCeti.Interlaces lam μ := by
  refine ⟨![3, 1, 0], ![4, 1], Fin.antitone_iff_succ_le.mpr (by decide),
    Fin.antitone_iff_succ_le.mpr (by decide), ?_⟩
  rw [TauCeti.interlaces_iff]
  decide

/- Positive non-vacuity example for `glBranchingMultiplicity` attaining `1`. -/
example : ∃ (lam : Fin 3 → ℤ) (μ : Fin 2 → ℤ), glBranchingMultiplicity lam μ = 1 := by
  refine ⟨![3, 1, 0], ![2, 1], glBranchingMultiplicity_eq_one_iff.mpr ?_⟩
  rw [TauCeti.interlaces_iff]
  decide

/- Negative non-vacuity example for `glBranchingMultiplicity` attaining `0` on dominant weights. -/
example :
    ∃ (lam : Fin 3 → ℤ) (μ : Fin 2 → ℤ),
      Antitone lam ∧ Antitone μ ∧ glBranchingMultiplicity lam μ = 0 := by
  refine ⟨![3, 1, 0], ![4, 1], Fin.antitone_iff_succ_le.mpr (by decide),
    Fin.antitone_iff_succ_le.mpr (by decide), glBranchingMultiplicity_eq_zero_iff.mpr ?_⟩
  rw [TauCeti.interlaces_iff]
  decide

end Examples

end PaperLib.RepresentationTheory.ClassicalGroups
