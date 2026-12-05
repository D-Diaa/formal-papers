module

public import PaperLib.KnotTheory.TristramLevine.ClosedBraid.Basic

import PaperLib.KnotTheory.BraidWord.SeifertEquivalence
import PaperLib.KnotTheory.Burau.AlexanderDuality.Basic
import PaperLib.KnotTheory.Slice.FoxMilnor
import PaperLib.KnotTheory.TristramLevine.ClosedBraid.LoopSymmetry
import PaperLib.KnotTheory.TristramLevine.Jump

/-!
# Closed-Braid Symmetries, Connected-Sum and Disjoint-Union Laws, and Loop-Rank Bounds

This module develops word-evaluation formulas for one-sided limits and jumps, discrete braid
symmetries (strand reversal, orientation reversal, group inversion, mirror reflection, and
amphicheirality), connected-sum and disjoint-union laws for signature, nullity (with the `+ 1`
shift for disjoint unions away from `ω = 1`), and, under nonzero Alexander polynomial hypotheses,
one-sided limits, jumps, and averaged signature, Murasugi--Tristram loop-rank and word-length
bounds, and the semigroup homomorphism `MarkovQuotient.tristramLevineSignatureMulHom`.

## Main declarations

* `TauCeti.MarkovBraid.tristramLevineLeftLim_eq_of_toBraid_eq`,
  `TauCeti.MarkovBraid.tristramLevineRightLim_eq_of_toBraid_eq`,
  `TauCeti.MarkovBraid.tristramLevineJump_eq_of_toBraid_eq`: word evaluations of one-sided limits
  and signature jumps.
* `TauCeti.MarkovBraid.tristramLevineSignature_strandRev`,
  `TauCeti.MarkovBraid.tristramLevineNullity_strandRev`,
  `TauCeti.MarkovBraid.tristramLevineSignature_reverse`,
  `TauCeti.MarkovBraid.tristramLevineNullity_reverse`,
  `TauCeti.MarkovBraid.tristramLevineSignature_inv`,
  `TauCeti.MarkovBraid.tristramLevineNullity_inv`,
  `TauCeti.MarkovBraid.tristramLevineSignature_mirror`,
  `TauCeti.MarkovBraid.tristramLevineNullity_mirror`,
  `TauCeti.MarkovBraid.tristramLevineJump_mirror`,
  `TauCeti.MarkovBraid.averagedTristramLevineSignature_mirror`,
  `TauCeti.MarkovBraid.IsAmphicheiral.tristramLevineSignature_eq_zero`,
  `TauCeti.MarkovBraid.IsAmphicheiral.tristramLevineJump_eq_zero`,
  `TauCeti.MarkovBraid.IsAmphicheiral.averagedTristramLevineSignature_eq_zero`: discrete braid
  symmetries and amphicheirality vanishing theorems.
* `TauCeti.MarkovBraid.tristramLevineSignature_connectedSum`,
  `TauCeti.MarkovBraid.tristramLevineNullity_connectedSum`,
  `TauCeti.MarkovBraid.tristramLevineSignature_disjointUnion`,
  `TauCeti.MarkovBraid.tristramLevineNullity_disjointUnion_of_ne_one`,
  `TauCeti.MarkovBraid.tristramLevineLeftLim_connectedSum_of_alexander_ne_zero`,
  `TauCeti.MarkovBraid.tristramLevineRightLim_connectedSum_of_alexander_ne_zero`,
  `TauCeti.MarkovBraid.tristramLevineJump_connectedSum_of_alexander_ne_zero`,
  `TauCeti.MarkovBraid.averagedTristramLevineSignature_connectedSum_of_alexander_ne_zero`,
  `TauCeti.MarkovBraid.tristramLevineLeftLim_disjointUnion_of_alexander_ne_zero`,
  `TauCeti.MarkovBraid.tristramLevineRightLim_disjointUnion_of_alexander_ne_zero`,
  `TauCeti.MarkovBraid.tristramLevineJump_disjointUnion_of_alexander_ne_zero`,
  `TauCeti.MarkovBraid.averagedTristramLevineSignature_disjointUnion_of_alexander_ne_zero`:
  connected-sum and disjoint-union laws.
* `TauCeti.MarkovBraid.abs_tristramLevineSignature_add_nullity_seifertMatrix_le`,
  `TauCeti.MarkovBraid.abs_tristramLevineSignature_add_tristramLevineNullity_le`,
  `TauCeti.MarkovBraid.abs_tristramLevineSignature_add_tristramLevineNullity_le_of_usesAllLevels`:
  Murasugi--Tristram loop-rank and word-length bounds.
* `TauCeti.MarkovQuotient.tristramLevineSignatureMulHom`: semigroup homomorphism from
  `MarkovQuotient` to `Multiplicative ℤ`.
-/

@[expose] public section

open scoped Finset
namespace TauCeti

open PaperLib

namespace MarkovBraid
open BraidGroup BraidWord KnotTheory
open PaperLib.MarkovBraid (strandRev strandRev_mk markovEquiv_strandRev)

private lemma card_usedLevels_connectedSum {n m : ℕ} (w₁ : BraidWord (n + 1))
    (w₂ : BraidWord (m + 1)) :
    #(w₁.connectedSum w₂).usedLevels = #w₁.usedLevels + #w₂.usedLevels := by
  have hmem : (w₁.connectedSum w₂).usedLevels =
      w₁.usedLevels.image (Fin.castAdd m) ∪ w₂.usedLevels.image (Fin.natAdd n) := by
    ext i
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image, mem_usedLevels,
      BraidWord.connectedSum_def]
    simp only [List.mem_append, List.mem_map]
    constructor
    · rintro ⟨x, (⟨⟨a, b⟩, hab, rfl⟩ | ⟨⟨a, b⟩, hab, rfl⟩), rfl⟩
      · exact Or.inl ⟨a, mem_usedLevels.mpr ⟨(a, b), hab, rfl⟩, rfl⟩
      · exact Or.inr ⟨a, mem_usedLevels.mpr ⟨(a, b), hab, rfl⟩, rfl⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · obtain ⟨⟨a', b⟩, hab, rfl⟩ := mem_usedLevels.mp ha
        exact ⟨(Fin.castAdd m a', b), Or.inl ⟨(a', b), hab, rfl⟩, rfl⟩
      · obtain ⟨⟨a', b⟩, hab, rfl⟩ := mem_usedLevels.mp ha
        exact ⟨(Fin.natAdd n a', b), Or.inr ⟨(a', b), hab, rfl⟩, rfl⟩
  have hdisj : Disjoint (w₁.usedLevels.image (Fin.castAdd m))
      (w₂.usedLevels.image (Fin.natAdd n)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨b, -, hab⟩ := Finset.mem_image.mp hx2
    have hval := congrArg Fin.val hab; simp at hval; have := a.isLt; omega
  rw [hmem, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (Fin.castAdd_injective _ _),
    Finset.card_image_of_injective _ (Fin.natAdd_injective _ _)]

private lemma card_usedLevels_disjointUnion {n m : ℕ} (w₁ : BraidWord (n + 1))
    (w₂ : BraidWord (m + 1)) :
    #(w₁.disjointUnion w₂).usedLevels = #w₁.usedLevels + #w₂.usedLevels := by
  rw [BraidWord.disjointUnion_def, card_usedLevels_connectedSum, usedLevels_strandIncl,
    Finset.card_image_of_injective _ (Fin.castSucc_injective _)]

/-- Word evaluation for `tristramLevineLeftLim`. -/
theorem tristramLevineLeftLim_eq_of_toBraid_eq {β : MarkovBraid}
    {w : BraidWord (β.predStrands + 1)} (hw : w.toBraid = β.braid) (z : Circle) :
    β.tristramLevineLeftLim z =
      KnotTheory.tristramLevineLeftLim (w.seifertMatrix.map ((↑) : ℤ → ℝ)) z := by
  simp only [tristramLevineLeftLim_def, KnotTheory.tristramLevineLeftLim_def,
    tristramLevineSignature_eq_of_toBraid_eq hw]

/-- Word evaluation for `tristramLevineRightLim`. -/
theorem tristramLevineRightLim_eq_of_toBraid_eq {β : MarkovBraid}
    {w : BraidWord (β.predStrands + 1)} (hw : w.toBraid = β.braid) (z : Circle) :
    β.tristramLevineRightLim z =
      KnotTheory.tristramLevineRightLim (w.seifertMatrix.map ((↑) : ℤ → ℝ)) z := by
  simp only [tristramLevineRightLim_def, KnotTheory.tristramLevineRightLim_def,
    tristramLevineSignature_eq_of_toBraid_eq hw]

/-- Word evaluation for `tristramLevineJump`. -/
theorem tristramLevineJump_eq_of_toBraid_eq {β : MarkovBraid}
    {w : BraidWord (β.predStrands + 1)} (hw : w.toBraid = β.braid) (z : Circle) :
    β.tristramLevineJump z =
      KnotTheory.tristramLevineJump (w.seifertMatrix.map ((↑) : ℤ → ℝ)) z := by
  rw [tristramLevineJump_def, KnotTheory.tristramLevineJump_def,
    tristramLevineRightLim_eq_of_toBraid_eq hw, tristramLevineLeftLim_eq_of_toBraid_eq hw]

/-- Strand reversal preserves `tristramLevineSignature`. -/
@[simp, grind =] theorem tristramLevineSignature_strandRev (β : MarkovBraid) (ω : ℂ) :
    (strandRev β).tristramLevineSignature ω = β.tristramLevineSignature ω :=
  (markovEquiv_strandRev β).tristramLevineSignature_eq ω

/-- Strand reversal preserves `tristramLevineNullity`. -/
@[simp, grind =] theorem tristramLevineNullity_strandRev (β : MarkovBraid) (ω : ℂ) :
    (strandRev β).tristramLevineNullity ω = β.tristramLevineNullity ω :=
  (markovEquiv_strandRev β).tristramLevineNullity_eq ω

/-- Strand reversal preserves `tristramLevineLeftLim`. -/
@[simp, grind =] theorem tristramLevineLeftLim_strandRev (β : MarkovBraid) (z : Circle) :
    (strandRev β).tristramLevineLeftLim z = β.tristramLevineLeftLim z :=
  (markovEquiv_strandRev β).tristramLevineLeftLim_eq z

/-- Strand reversal preserves `tristramLevineRightLim`. -/
@[simp, grind =] theorem tristramLevineRightLim_strandRev (β : MarkovBraid) (z : Circle) :
    (strandRev β).tristramLevineRightLim z = β.tristramLevineRightLim z :=
  (markovEquiv_strandRev β).tristramLevineRightLim_eq z

/-- Strand reversal preserves `tristramLevineJump`. -/
@[simp, grind =] theorem tristramLevineJump_strandRev (β : MarkovBraid) (z : Circle) :
    (strandRev β).tristramLevineJump z = β.tristramLevineJump z :=
  (markovEquiv_strandRev β).tristramLevineJump_eq z

/-- Strand reversal preserves `averagedTristramLevineSignature`. -/
@[simp, grind =] theorem averagedTristramLevineSignature_strandRev (β : MarkovBraid) (z : Circle) :
    (strandRev β).averagedTristramLevineSignature z = β.averagedTristramLevineSignature z :=
  (markovEquiv_strandRev β).averagedTristramLevineSignature_eq z

/-- Orientation reversal preserves `tristramLevineSignature`. -/
@[simp, grind =] theorem tristramLevineSignature_reverse (β : MarkovBraid) (ω : ℂ) :
    β.reverse.tristramLevineSignature ω = β.tristramLevineSignature ω := by
  rcases β with ⟨n, b⟩
  obtain ⟨w, rfl⟩ := toBraid_surjective b
  rw [← tristramLevineSignature_strandRev, reverse_mk, strandRev_mk, ← MulEquiv.coe_toMonoidHom,
    ← DFunLike.congr_fun (BraidGroup.flip_eq_strandRev (n + 1)), ← toBraid_reverse, ← toBraid_flip,
    tristramLevineSignature_mk, tristramLevineSignature_mk,
    ← KnotTheory.tristramLevineSignature_submatrix_equiv_self
      (seifertLoopsReverseFlipEquiv w).symm, Equiv.symm_symm, Matrix.submatrix_map,
    submatrix_seifertMatrix_reverse_flip, Matrix.transpose_map,
    KnotTheory.tristramLevineSignature_transpose]

/-- Orientation reversal preserves `tristramLevineNullity`. -/
@[simp, grind =] theorem tristramLevineNullity_reverse (β : MarkovBraid) (ω : ℂ) :
    β.reverse.tristramLevineNullity ω = β.tristramLevineNullity ω := by
  by_cases hω : ω = 1
  · subst hω; simp
  · rcases β with ⟨n, b⟩
    obtain ⟨w, rfl⟩ := toBraid_surjective b
    have hcard : #(BraidWord.flip w.reverse).usedLevels = #w.usedLevels := by
      rw [usedLevels_flip, Finset.card_image_of_injective _ Fin.rev_injective, usedLevels_reverse]
    rw [← tristramLevineNullity_strandRev, reverse_mk, strandRev_mk, ← MulEquiv.coe_toMonoidHom,
      ← DFunLike.congr_fun (BraidGroup.flip_eq_strandRev (n + 1)), ← toBraid_reverse,
      ← toBraid_flip, tristramLevineNullity_mk _ hω, tristramLevineNullity_mk _ hω, hcard,
      ← KnotTheory.tristramLevineNullity_submatrix_equiv_self
        (seifertLoopsReverseFlipEquiv w).symm, Equiv.symm_symm, Matrix.submatrix_map,
      submatrix_seifertMatrix_reverse_flip, Matrix.transpose_map,
      KnotTheory.tristramLevineNullity_transpose]

/-- Orientation reversal preserves `tristramLevineLeftLim`. -/
@[simp, grind =] theorem tristramLevineLeftLim_reverse (β : MarkovBraid) (z : Circle) :
    β.reverse.tristramLevineLeftLim z = β.tristramLevineLeftLim z := by
  simp only [tristramLevineLeftLim_def, tristramLevineSignature_reverse]

/-- Orientation reversal preserves `tristramLevineRightLim`. -/
@[simp, grind =] theorem tristramLevineRightLim_reverse (β : MarkovBraid) (z : Circle) :
    β.reverse.tristramLevineRightLim z = β.tristramLevineRightLim z := by
  simp only [tristramLevineRightLim_def, tristramLevineSignature_reverse]

/-- Orientation reversal preserves `tristramLevineJump`. -/
@[simp, grind =] theorem tristramLevineJump_reverse (β : MarkovBraid) (z : Circle) :
    β.reverse.tristramLevineJump z = β.tristramLevineJump z := by
  simp only [tristramLevineJump_def, tristramLevineRightLim_reverse, tristramLevineLeftLim_reverse]

/-- Orientation reversal preserves `averagedTristramLevineSignature`. -/
@[simp, grind =] theorem averagedTristramLevineSignature_reverse (β : MarkovBraid) (z : Circle) :
    β.reverse.averagedTristramLevineSignature z = β.averagedTristramLevineSignature z := by
  simp only [averagedTristramLevineSignature_def, tristramLevineLeftLim_reverse,
    tristramLevineRightLim_reverse]

private lemma toBraid_mirror_reverse {s : ℕ} (w : BraidWord s) :
    (BraidWord.mirror w.reverse).toBraid = w.toBraid⁻¹ := by
  simpa [BraidWord.mirror_def] using toBraid_reverse_map_neg w

/-- Group inversion `(n, b⁻¹)` negates `tristramLevineSignature`. -/
@[simp, grind =] theorem tristramLevineSignature_inv {n : ℕ} (b : BraidGroup (n + 1)) (ω : ℂ) :
    tristramLevineSignature ⟨n, b⁻¹⟩ ω = -tristramLevineSignature ⟨n, b⟩ ω := by
  obtain ⟨w, rfl⟩ := toBraid_surjective b
  rw [← toBraid_mirror_reverse, tristramLevineSignature_mk, tristramLevineSignature_mk,
    ← KnotTheory.tristramLevineSignature_submatrix_equiv_self
      (seifertLoopsReverseMirrorEquiv w).symm, Equiv.symm_symm, Matrix.submatrix_map,
    submatrix_seifertMatrix_reverse_mirror, Matrix.map_neg _ Int.cast_neg,
    KnotTheory.tristramLevineSignature_neg]

/-- Group inversion `(n, b⁻¹)` preserves `tristramLevineNullity`. -/
@[simp, grind =] theorem tristramLevineNullity_inv {n : ℕ} (b : BraidGroup (n + 1)) (ω : ℂ) :
    tristramLevineNullity ⟨n, b⁻¹⟩ ω = tristramLevineNullity ⟨n, b⟩ ω := by
  by_cases hω : ω = 1
  · subst hω; simp
  · obtain ⟨w, rfl⟩ := toBraid_surjective b
    rw [← toBraid_mirror_reverse, tristramLevineNullity_mk _ hω, tristramLevineNullity_mk _ hω,
      usedLevels_mirror, usedLevels_reverse,
      ← KnotTheory.tristramLevineNullity_submatrix_equiv_self
        (seifertLoopsReverseMirrorEquiv w).symm, Equiv.symm_symm, Matrix.submatrix_map,
      submatrix_seifertMatrix_reverse_mirror, Matrix.map_neg _ Int.cast_neg,
      KnotTheory.tristramLevineNullity_neg]

private lemma braid_mirror_eq_reverse_inv {s : ℕ} (b : BraidGroup s) :
    BraidGroup.mirror b = BraidGroup.reverse b⁻¹ := by
  induction b using BraidGroup.sigma_induction_on with
  | sigma => simp
  | one => simp
  | mul x y hx hy => rw [map_mul, _root_.mul_inv_rev, BraidGroup.reverse_mul, hx, hy]
  | inv x hx => rw [map_inv, inv_inv, hx, BraidGroup.reverse_inv, inv_inv]

/-- Mirror reflection negates `tristramLevineSignature`. -/
@[simp, grind =] theorem tristramLevineSignature_mirror (β : MarkovBraid) (ω : ℂ) :
    β.mirror.tristramLevineSignature ω = -β.tristramLevineSignature ω := by
  rcases β with ⟨n, b⟩
  rw [mirror_mk, braid_mirror_eq_reverse_inv, ← reverse_mk, tristramLevineSignature_reverse,
    tristramLevineSignature_inv]

/-- Mirror reflection preserves `tristramLevineNullity`. -/
@[simp, grind =] theorem tristramLevineNullity_mirror (β : MarkovBraid) (ω : ℂ) :
    β.mirror.tristramLevineNullity ω = β.tristramLevineNullity ω := by
  rcases β with ⟨n, b⟩
  rw [mirror_mk, braid_mirror_eq_reverse_inv, ← reverse_mk, tristramLevineNullity_reverse,
    tristramLevineNullity_inv]

/-- Mirror reflection negates `tristramLevineLeftLim`. -/
@[simp, grind =] theorem tristramLevineLeftLim_mirror (β : MarkovBraid) (z : Circle) :
    β.mirror.tristramLevineLeftLim z = -β.tristramLevineLeftLim z := by
  simp only [tristramLevineLeftLim_def, tristramLevineSignature_mirror]
  exact (Homeomorph.neg ℤ).leftLim_comp _ 0

/-- Mirror reflection negates `tristramLevineRightLim`. -/
@[simp, grind =] theorem tristramLevineRightLim_mirror (β : MarkovBraid) (z : Circle) :
    β.mirror.tristramLevineRightLim z = -β.tristramLevineRightLim z := by
  simp only [tristramLevineRightLim_def, tristramLevineSignature_mirror]
  exact (Homeomorph.neg ℤ).rightLim_comp _ 0

/-- Mirror reflection negates `tristramLevineJump`. -/
@[simp, grind =] theorem tristramLevineJump_mirror (β : MarkovBraid) (z : Circle) :
    β.mirror.tristramLevineJump z = -β.tristramLevineJump z := by
  rw [tristramLevineJump_def, tristramLevineRightLim_mirror, tristramLevineLeftLim_mirror,
    tristramLevineJump_def]; ring

/-- Mirror reflection negates `averagedTristramLevineSignature`. -/
@[simp, grind =] theorem averagedTristramLevineSignature_mirror (β : MarkovBraid) (z : Circle) :
    β.mirror.averagedTristramLevineSignature z = -β.averagedTristramLevineSignature z := by
  rw [averagedTristramLevineSignature_def, tristramLevineLeftLim_mirror,
    tristramLevineRightLim_mirror, averagedTristramLevineSignature_def]; push_cast; ring

/-- An amphicheiral closed braid has vanishing `tristramLevineSignature` everywhere. -/
theorem IsAmphicheiral.tristramLevineSignature_eq_zero {β : MarkovBraid} (h : β.IsAmphicheiral)
    (ω : ℂ) : β.tristramLevineSignature ω = 0 := by
  have hm := MarkovEquiv.tristramLevineSignature_eq ((isAmphicheiral_iff β).mp h) ω
  rw [tristramLevineSignature_mirror] at hm; omega

/-- An amphicheiral closed braid has vanishing `tristramLevineJump` everywhere on `Circle`. -/
theorem IsAmphicheiral.tristramLevineJump_eq_zero {β : MarkovBraid} (h : β.IsAmphicheiral)
    (z : Circle) : β.tristramLevineJump z = 0 := by
  have hm := MarkovEquiv.tristramLevineJump_eq ((isAmphicheiral_iff β).mp h) z
  rw [tristramLevineJump_mirror] at hm; omega

/-- An amphicheiral closed braid has vanishing `averagedTristramLevineSignature` everywhere. -/
theorem IsAmphicheiral.averagedTristramLevineSignature_eq_zero {β : MarkovBraid}
    (h : β.IsAmphicheiral) (z : Circle) : β.averagedTristramLevineSignature z = 0 := by
  have hm := MarkovEquiv.averagedTristramLevineSignature_eq ((isAmphicheiral_iff β).mp h) z
  rw [averagedTristramLevineSignature_mirror] at hm; linarith

/-- **Additivity of `tristramLevineSignature` under connected sum.** -/
@[simp, grind =] theorem tristramLevineSignature_connectedSum (β γ : MarkovBraid) (ω : ℂ) :
    (β.connectedSum γ).tristramLevineSignature ω =
      β.tristramLevineSignature ω + γ.tristramLevineSignature ω := by
  rcases β with ⟨n, b₁⟩; rcases γ with ⟨m, b₂⟩
  rw [connectedSum_mk, tristramLevineSignature_mk_castAdd_mul_natAdd]

/-- **Additivity of `tristramLevineNullity` under connected sum.** -/
@[simp, grind =] theorem tristramLevineNullity_connectedSum (β γ : MarkovBraid) (ω : ℂ) :
    (β.connectedSum γ).tristramLevineNullity ω =
      β.tristramLevineNullity ω + γ.tristramLevineNullity ω := by
  by_cases hω : ω = 1
  · subst hω; simp
  · rcases β with ⟨n, b₁⟩; rcases γ with ⟨m, b₂⟩
    obtain ⟨w₁, rfl⟩ := toBraid_surjective b₁
    obtain ⟨w₂, rfl⟩ := toBraid_surjective b₂
    have hu₁ := Finset.card_le_univ w₁.usedLevels
    have hu₂ := Finset.card_le_univ w₂.usedLevels
    rw [Fintype.card_fin] at hu₁ hu₂
    rw [connectedSum_mk, ← toBraid_connectedSum, tristramLevineNullity_mk _ hω,
      tristramLevineNullity_mk _ hω, tristramLevineNullity_mk _ hω,
      card_usedLevels_connectedSum,
      ← KnotTheory.tristramLevineNullity_submatrix_equiv_self
        (seifertLoopsConnectedSumEquiv w₁ w₂).symm, Equiv.symm_symm, Matrix.submatrix_map,
      submatrix_seifertMatrix_connectedSum, Matrix.fromBlocks_map,
      Matrix.map_zero _ Int.cast_zero, Matrix.map_zero _ Int.cast_zero,
      KnotTheory.tristramLevineNullity_fromBlocks_zero]
    omega

/-- **Additivity of `tristramLevineSignature` under disjoint union.** -/
@[simp, grind =] theorem tristramLevineSignature_disjointUnion (β γ : MarkovBraid) (ω : ℂ) :
    (β.disjointUnion γ).tristramLevineSignature ω =
      β.tristramLevineSignature ω + γ.tristramLevineSignature ω := by
  rcases β with ⟨n, b₁⟩; rcases γ with ⟨m, b₂⟩
  obtain ⟨w₁, rfl⟩ := toBraid_surjective b₁
  obtain ⟨w₂, rfl⟩ := toBraid_surjective b₂
  rw [disjointUnion_mk, ← toBraid_disjointUnion, tristramLevineSignature_mk,
    tristramLevineSignature_mk, tristramLevineSignature_mk,
    ← KnotTheory.tristramLevineSignature_submatrix_equiv_self
      (seifertLoopsDisjointUnionEquiv w₁ w₂).symm, Equiv.symm_symm, Matrix.submatrix_map,
    submatrix_seifertMatrix_disjointUnion, Matrix.fromBlocks_map,
    Matrix.map_zero _ Int.cast_zero, Matrix.map_zero _ Int.cast_zero,
    KnotTheory.tristramLevineSignature_fromBlocks_zero]

/-- **Disjoint-union formula for `tristramLevineNullity` away from `ω = 1`**:
`η_ω(β ⊔ γ) = η_ω(β) + η_ω(γ) + 1`. -/
theorem tristramLevineNullity_disjointUnion_of_ne_one (β γ : MarkovBraid) {ω : ℂ} (hω : ω ≠ 1) :
    (β.disjointUnion γ).tristramLevineNullity ω =
      β.tristramLevineNullity ω + γ.tristramLevineNullity ω + 1 := by
  rcases β with ⟨n, b₁⟩; rcases γ with ⟨m, b₂⟩
  obtain ⟨w₁, rfl⟩ := toBraid_surjective b₁
  obtain ⟨w₂, rfl⟩ := toBraid_surjective b₂
  have hu₁ := Finset.card_le_univ w₁.usedLevels
  have hu₂ := Finset.card_le_univ w₂.usedLevels
  rw [Fintype.card_fin] at hu₁ hu₂
  rw [disjointUnion_mk, ← toBraid_disjointUnion, tristramLevineNullity_mk _ hω,
    tristramLevineNullity_mk _ hω, tristramLevineNullity_mk _ hω,
    card_usedLevels_disjointUnion,
    ← KnotTheory.tristramLevineNullity_submatrix_equiv_self
      (seifertLoopsDisjointUnionEquiv w₁ w₂).symm, Equiv.symm_symm, Matrix.submatrix_map,
    submatrix_seifertMatrix_disjointUnion, Matrix.fromBlocks_map,
    Matrix.map_zero _ Int.cast_zero, Matrix.map_zero _ Int.cast_zero,
    KnotTheory.tristramLevineNullity_fromBlocks_zero]
  omega

/-- Connected-sum additivity of `tristramLevineLeftLim` when representing words have nonzero
Alexander polynomials. -/
theorem tristramLevineLeftLim_connectedSum_of_alexander_ne_zero {β γ : MarkovBraid}
    {w₁ : BraidWord (β.predStrands + 1)} {w₂ : BraidWord (γ.predStrands + 1)}
    (hw₁ : w₁.toBraid = β.braid) (hw₂ : w₂.toBraid = γ.braid)
    (hΔ₁ : alexander w₁.seifertMatrix ≠ 0) (hΔ₂ : alexander w₂.seifertMatrix ≠ 0) (z : Circle) :
    (β.connectedSum γ).tristramLevineLeftLim z =
      β.tristramLevineLeftLim z + γ.tristramLevineLeftLim z := by
  rcases β with ⟨n, b₁⟩; rcases γ with ⟨m, b₂⟩
  dsimp only at w₁ w₂ hw₁ hw₂; subst hw₁ hw₂
  rw [connectedSum_mk, ← toBraid_connectedSum, tristramLevineLeftLim_eq_of_toBraid_eq rfl,
    tristramLevineLeftLim_eq_of_toBraid_eq rfl, tristramLevineLeftLim_eq_of_toBraid_eq rfl,
    ← KnotTheory.tristramLevineLeftLim_submatrix_equiv_self
      (seifertLoopsConnectedSumEquiv w₁ w₂).symm, Equiv.symm_symm, Matrix.submatrix_map,
    submatrix_seifertMatrix_connectedSum, Matrix.fromBlocks_map,
    Matrix.map_zero _ Int.cast_zero, Matrix.map_zero _ Int.cast_zero]
  exact KnotTheory.tristramLevineLeftLim_fromBlocks_zero
    (eventually_det_tristramLevineForm_ne_zero
      (mt (alexander_map_intCast_eq_zero_iff _).mp hΔ₁) z)
    (eventually_det_tristramLevineForm_ne_zero
      (mt (alexander_map_intCast_eq_zero_iff _).mp hΔ₂) z)

/-- Connected-sum additivity of `tristramLevineRightLim` when representing words have nonzero
Alexander polynomials. -/
theorem tristramLevineRightLim_connectedSum_of_alexander_ne_zero {β γ : MarkovBraid}
    {w₁ : BraidWord (β.predStrands + 1)} {w₂ : BraidWord (γ.predStrands + 1)}
    (hw₁ : w₁.toBraid = β.braid) (hw₂ : w₂.toBraid = γ.braid)
    (hΔ₁ : alexander w₁.seifertMatrix ≠ 0) (hΔ₂ : alexander w₂.seifertMatrix ≠ 0) (z : Circle) :
    (β.connectedSum γ).tristramLevineRightLim z =
      β.tristramLevineRightLim z + γ.tristramLevineRightLim z := by
  simpa using tristramLevineLeftLim_connectedSum_of_alexander_ne_zero hw₁ hw₂ hΔ₁ hΔ₂ z⁻¹

/-- Connected-sum additivity of `tristramLevineJump` when representing words have nonzero
Alexander polynomials. -/
theorem tristramLevineJump_connectedSum_of_alexander_ne_zero {β γ : MarkovBraid}
    {w₁ : BraidWord (β.predStrands + 1)} {w₂ : BraidWord (γ.predStrands + 1)}
    (hw₁ : w₁.toBraid = β.braid) (hw₂ : w₂.toBraid = γ.braid)
    (hΔ₁ : alexander w₁.seifertMatrix ≠ 0) (hΔ₂ : alexander w₂.seifertMatrix ≠ 0) (z : Circle) :
    (β.connectedSum γ).tristramLevineJump z =
      β.tristramLevineJump z + γ.tristramLevineJump z := by
  rw [tristramLevineJump_def,
    tristramLevineRightLim_connectedSum_of_alexander_ne_zero hw₁ hw₂ hΔ₁ hΔ₂,
    tristramLevineLeftLim_connectedSum_of_alexander_ne_zero hw₁ hw₂ hΔ₁ hΔ₂,
    tristramLevineJump_def, tristramLevineJump_def]; ring

/-- Connected-sum additivity of `averagedTristramLevineSignature` when representing words have
nonzero Alexander polynomials. -/
theorem averagedTristramLevineSignature_connectedSum_of_alexander_ne_zero {β γ : MarkovBraid}
    {w₁ : BraidWord (β.predStrands + 1)} {w₂ : BraidWord (γ.predStrands + 1)}
    (hw₁ : w₁.toBraid = β.braid) (hw₂ : w₂.toBraid = γ.braid)
    (hΔ₁ : alexander w₁.seifertMatrix ≠ 0) (hΔ₂ : alexander w₂.seifertMatrix ≠ 0) (z : Circle) :
    (β.connectedSum γ).averagedTristramLevineSignature z =
      β.averagedTristramLevineSignature z + γ.averagedTristramLevineSignature z := by
  rw [averagedTristramLevineSignature_def,
    tristramLevineLeftLim_connectedSum_of_alexander_ne_zero hw₁ hw₂ hΔ₁ hΔ₂,
    tristramLevineRightLim_connectedSum_of_alexander_ne_zero hw₁ hw₂ hΔ₁ hΔ₂,
    averagedTristramLevineSignature_def, averagedTristramLevineSignature_def]; push_cast; ring

/-- Disjoint-union additivity of `tristramLevineLeftLim` when representing words have nonzero
Alexander polynomials. -/
theorem tristramLevineLeftLim_disjointUnion_of_alexander_ne_zero {β γ : MarkovBraid}
    {w₁ : BraidWord (β.predStrands + 1)} {w₂ : BraidWord (γ.predStrands + 1)}
    (hw₁ : w₁.toBraid = β.braid) (hw₂ : w₂.toBraid = γ.braid)
    (hΔ₁ : alexander w₁.seifertMatrix ≠ 0) (hΔ₂ : alexander w₂.seifertMatrix ≠ 0) (z : Circle) :
    (β.disjointUnion γ).tristramLevineLeftLim z =
      β.tristramLevineLeftLim z + γ.tristramLevineLeftLim z := by
  rcases β with ⟨n, b₁⟩; rcases γ with ⟨m, b₂⟩
  dsimp only at w₁ w₂ hw₁ hw₂; subst hw₁ hw₂
  rw [disjointUnion_mk, ← toBraid_disjointUnion, tristramLevineLeftLim_eq_of_toBraid_eq rfl,
    tristramLevineLeftLim_eq_of_toBraid_eq rfl, tristramLevineLeftLim_eq_of_toBraid_eq rfl,
    ← KnotTheory.tristramLevineLeftLim_submatrix_equiv_self
      (seifertLoopsDisjointUnionEquiv w₁ w₂).symm, Equiv.symm_symm, Matrix.submatrix_map,
    submatrix_seifertMatrix_disjointUnion, Matrix.fromBlocks_map,
    Matrix.map_zero _ Int.cast_zero, Matrix.map_zero _ Int.cast_zero]
  exact KnotTheory.tristramLevineLeftLim_fromBlocks_zero
    (eventually_det_tristramLevineForm_ne_zero
      (mt (alexander_map_intCast_eq_zero_iff _).mp hΔ₁) z)
    (eventually_det_tristramLevineForm_ne_zero
      (mt (alexander_map_intCast_eq_zero_iff _).mp hΔ₂) z)

/-- Disjoint-union additivity of `tristramLevineRightLim` when representing words have nonzero
Alexander polynomials. -/
theorem tristramLevineRightLim_disjointUnion_of_alexander_ne_zero {β γ : MarkovBraid}
    {w₁ : BraidWord (β.predStrands + 1)} {w₂ : BraidWord (γ.predStrands + 1)}
    (hw₁ : w₁.toBraid = β.braid) (hw₂ : w₂.toBraid = γ.braid)
    (hΔ₁ : alexander w₁.seifertMatrix ≠ 0) (hΔ₂ : alexander w₂.seifertMatrix ≠ 0) (z : Circle) :
    (β.disjointUnion γ).tristramLevineRightLim z =
      β.tristramLevineRightLim z + γ.tristramLevineRightLim z := by
  simpa using tristramLevineLeftLim_disjointUnion_of_alexander_ne_zero hw₁ hw₂ hΔ₁ hΔ₂ z⁻¹

/-- Disjoint-union additivity of `tristramLevineJump` when representing words have nonzero
Alexander polynomials. -/
theorem tristramLevineJump_disjointUnion_of_alexander_ne_zero {β γ : MarkovBraid}
    {w₁ : BraidWord (β.predStrands + 1)} {w₂ : BraidWord (γ.predStrands + 1)}
    (hw₁ : w₁.toBraid = β.braid) (hw₂ : w₂.toBraid = γ.braid)
    (hΔ₁ : alexander w₁.seifertMatrix ≠ 0) (hΔ₂ : alexander w₂.seifertMatrix ≠ 0) (z : Circle) :
    (β.disjointUnion γ).tristramLevineJump z =
      β.tristramLevineJump z + γ.tristramLevineJump z := by
  rw [tristramLevineJump_def,
    tristramLevineRightLim_disjointUnion_of_alexander_ne_zero hw₁ hw₂ hΔ₁ hΔ₂,
    tristramLevineLeftLim_disjointUnion_of_alexander_ne_zero hw₁ hw₂ hΔ₁ hΔ₂,
    tristramLevineJump_def, tristramLevineJump_def]; ring

/-- Disjoint-union additivity of `averagedTristramLevineSignature` when representing words have
nonzero Alexander polynomials. -/
theorem averagedTristramLevineSignature_disjointUnion_of_alexander_ne_zero {β γ : MarkovBraid}
    {w₁ : BraidWord (β.predStrands + 1)} {w₂ : BraidWord (γ.predStrands + 1)}
    (hw₁ : w₁.toBraid = β.braid) (hw₂ : w₂.toBraid = γ.braid)
    (hΔ₁ : alexander w₁.seifertMatrix ≠ 0) (hΔ₂ : alexander w₂.seifertMatrix ≠ 0) (z : Circle) :
    (β.disjointUnion γ).averagedTristramLevineSignature z =
      β.averagedTristramLevineSignature z + γ.averagedTristramLevineSignature z := by
  rw [averagedTristramLevineSignature_def,
    tristramLevineLeftLim_disjointUnion_of_alexander_ne_zero hw₁ hw₂ hΔ₁ hΔ₂,
    tristramLevineRightLim_disjointUnion_of_alexander_ne_zero hw₁ hw₂ hΔ₁ hΔ₂,
    averagedTristramLevineSignature_def, averagedTristramLevineSignature_def]; push_cast; ring

/-- **Murasugi--Tristram loop-rank inequality** on the canonical Seifert matrix of any word `w`
representing `β`: `|σ_ω(β)| + η_ω(V(w)) ≤ #w.seifertLoops = w.length - #w.usedLevels`. -/
theorem abs_tristramLevineSignature_add_nullity_seifertMatrix_le {β : MarkovBraid}
    {w : BraidWord (β.predStrands + 1)} (hw : w.toBraid = β.braid) (ω : ℂ) :
    |β.tristramLevineSignature ω| +
      (KnotTheory.tristramLevineNullity (w.seifertMatrix.map ((↑) : ℤ → ℝ)) ω : ℤ) ≤
      ((w.length - #w.usedLevels : ℕ) : ℤ) := by
  have hbnd := KnotTheory.abs_tristramLevineSignature_add_nullity_le_card
    (w.seifertMatrix.map ((↑) : ℤ → ℝ)) ω
  have hcard := card_seifertLoops_add_card_usedLevels w
  rw [Fintype.card_coe, ← tristramLevineSignature_eq_of_toBraid_eq hw] at hbnd
  omega

/-- **Murasugi--Tristram word-length inequality** for closed-braid nullity away from `ω = 1`:
`|σ_ω(β)| + η_ω(β) ≤ w.length + n - 2 * #w.usedLevels`. -/
theorem abs_tristramLevineSignature_add_tristramLevineNullity_le {β : MarkovBraid}
    {w : BraidWord (β.predStrands + 1)} (hw : w.toBraid = β.braid) {ω : ℂ} (hω : ω ≠ 1) :
    |β.tristramLevineSignature ω| + (β.tristramLevineNullity ω : ℤ) ≤
      (w.length : ℤ) + β.predStrands - 2 * (#w.usedLevels : ℤ) := by
  have hbnd := abs_tristramLevineSignature_add_nullity_seifertMatrix_le hw ω
  have hcard := card_seifertLoops_add_card_usedLevels w
  have hu := Finset.card_le_univ w.usedLevels
  rw [Fintype.card_fin] at hu
  rw [tristramLevineNullity_eq_of_toBraid_eq hw hω]
  omega

/-- **Murasugi--Tristram inequality on all-level words** away from `ω = 1`:
`|σ_ω(β)| + η_ω(β) ≤ w.length - n`. -/
theorem abs_tristramLevineSignature_add_tristramLevineNullity_le_of_usesAllLevels {β : MarkovBraid}
    {w : BraidWord (β.predStrands + 1)} (hw : w.toBraid = β.braid) (hall : w.UsesAllLevels)
    {ω : ℂ} (hω : ω ≠ 1) :
    |β.tristramLevineSignature ω| + (β.tristramLevineNullity ω : ℤ) ≤
      ((w.length - β.predStrands : ℕ) : ℤ) := by
  have hbnd := abs_tristramLevineSignature_add_tristramLevineNullity_le hw hω
  have hall_eq : w.usedLevels = Finset.univ := (usesAllLevels_def w) ▸ hall
  have hle := hall.le_length
  rw [hall_eq, Finset.card_univ, Fintype.card_fin] at hbnd
  omega

end MarkovBraid

namespace MarkovQuotient

open PaperLib.MarkovQuotient
open PaperLib.MarkovBraid (toMarkovQuotient)

/-- Semigroup homomorphism from `(MarkovQuotient, *)` to `Multiplicative ℤ` induced by
`tristramLevineSignature`. -/
noncomputable def tristramLevineSignatureMulHom (ω : ℂ) :
    MarkovQuotient →ₙ* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (tristramLevineSignature x ω)
  map_mul' x y := Quotient.inductionOn₂ x y fun β γ ↦ by
    change Multiplicative.ofAdd
        (tristramLevineSignature (toMarkovQuotient β * toMarkovQuotient γ) ω) =
      Multiplicative.ofAdd (tristramLevineSignature (toMarkovQuotient β) ω) *
        Multiplicative.ofAdd (tristramLevineSignature (toMarkovQuotient γ) ω)
    simp [MarkovBraid.tristramLevineSignature_disjointUnion, ofAdd_add]

/-- Underlying integer value of `MarkovQuotient.tristramLevineSignatureMulHom`. -/
@[simp, grind =] theorem toAdd_tristramLevineSignatureMulHom (ω : ℂ) (x : MarkovQuotient) :
    Multiplicative.toAdd (tristramLevineSignatureMulHom ω x) = tristramLevineSignature x ω := rfl

end MarkovQuotient
end TauCeti
