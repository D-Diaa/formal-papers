/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Braid.KrammerBurauSquare.LinearEquiv
public import PaperLib.RepresentationTheory.Braid.LawrenceKrammer.Representation
public import PaperLib.RepresentationTheory.Braid.SquierForm
public import PaperLib.RepresentationTheory.Tensor.BinarySquare

import PaperLib.RepresentationTheory.Braid.KrammerBurauSquare.RowPairing
import PaperLib.RepresentationTheory.Braid.LawrenceKrammer.Specialization

/-!
# Braid-Group Equivariance and Divided-Power Symmetric Square Equivalence

This module proves unconditionally under standard Lean axioms that the characteristic-free
`R`-linear equivalence `TauCeti.BraidGroup.krammerSymmetricTensorsLinearEquiv` from
`StrandPair n → R` to `TauCeti.symmetricTensors R (Fin (n - 1) → R)` is
`TauCeti.BraidGroup n`-equivariant between the `t = 1` Lawrence–Krammer–Bigelow representation
`TauCeti.BraidGroup.krammerModuleRep n q 1` and the divided-power symmetric square
`(reducedBurauColRep n q).symmetricTensorsSubrep` over every commutative ring `R`, assembling the
resulting representation equivalence `PaperLib.BraidGroup.krammerSymmetricTensorsEquiv` together
with a characteristic-`2` `[Nontrivial]` witness over `ZMod 2`.

## Main definitions

* `PaperLib.BraidGroup.krammerSymmetricTensorsEquiv`: characteristic-free `TauCeti.BraidGroup n`
  representation equivalence
  `(krammerModuleRep n q 1).Equiv (reducedBurauColRep n q).symmetricTensorsSubrep.toRepresentation`
  over any commutative ring `R`.

## Main results

* `PaperLib.BraidGroup.krammerToSymmetricTensors_sigma`: generator equivariance of
  `krammerToSymmetricTensors n q` on every elementary braid generator `sigma i` and basis vector
  `Pi.single p 1`.
* `PaperLib.BraidGroup.krammerToSymmetricTensors_equivariant`: global `TauCeti.BraidGroup n`-
  equivariance of `krammerToSymmetricTensors n q` at `t = 1` over any commutative ring `R`.
* `PaperLib.BraidGroup.krammerSymmetricTensorsEquiv_toLinearEquiv`,
  `PaperLib.BraidGroup.krammerSymmetricTensorsEquiv_apply`,
  `PaperLib.BraidGroup.krammerSymmetricTensorsEquiv_symm_apply`: underlying linear equivalence and
  forward/inverse evaluation formulas for `krammerSymmetricTensorsEquiv`.
* `PaperLib.BraidGroup.krammerSymmetricTensorsEquiv_zmod_two_bijective`: characteristic-`2`
  `[Nontrivial]` witness over `ZMod 2` on `3` strands.

## References

* S. J. Bigelow, *Braid groups are linear*, J. Amer. Math. Soc. 14 (2001), 471--486.
* J. S. Birman, *Braids, Links, and Mapping Class Groups*, Annals of Mathematics Studies 82,
  Princeton University Press (1974), Chapter 3.
* [N. Bourbaki, *Algebra. I. Chapters 1-3*][bourbaki1989] (1998), Elements of Mathematics, Chapter
  III, Sections 5-6, ISBN 3-540-64243-9, Zbl 0904.00001.
* W. Burau, *Über Zopfgruppen und gleichsinnig verdrillte Verkettungen*, Abh. Math. Sem. Univ.
  Hamburg 11 (1935), 179--186.
* [C. Kassel, *Quantum groups*][Kassel1995] (1995), Graduate Texts in Mathematics 155, Chapter X,
  Section X.6, doi:10.1007/978-1-4612-0783-2, ISBN 0-387-94370-6, MR1321145.
* D. Krammer, *Braid groups are linear*, Ann. of Math. (2) 155 (2002), 131--182.

## Tags

braid group, Lawrence-Krammer-Bigelow representation, reduced Burau representation,
divided-power symmetric square
-/

public section

open scoped TensorProduct
open Matrix BraidGroup TauCeti TauCeti.BraidGroup TauCeti.KnotTheory

namespace PaperLib.BraidGroup

section KrammerBurauSquare

variable {R : Type*} [CommRing R]

/-! ### Coordinate Helpers and Generator Equivariance across the Seven Cases -/

private theorem mul_inv_pow_pred (q : Rˣ) {i : ℕ} (hi : 1 ≤ i) :
    (q : R) * ((q⁻¹ : Rˣ) : R) ^ i = ((q⁻¹ : Rˣ) : R) ^ (i - 1) := by
  conv_lhs => rhs; rw [show i = (i - 1) + 1 by omega]
  rw [pow_succ', ← mul_assoc, Units.mul_inv, one_mul]

private theorem tensorCoord_krammerVec_adjPair {n : ℕ} (q : Rˣ) (i r s : Fin (n - 1)) :
    tensorCoordLinearMap r s (krammerToSymmetricTensorsVec q (adjPair i)).1 =
      if r = i ∧ s = i then ((q⁻¹ : Rˣ) : R) ^ (i : ℕ) else 0 := by
  rw [tensorCoord_coe_krammerToSymmetricTensorsVec]
  simp only [adjPair_fst, adjPair_snd, val_strand, val_strandSucc, Fin.ext_iff]
  by_cases hri : (r : ℕ) = i <;> by_cases hsi : (s : ℕ) = i
  · rw [ite_eq_left ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ite_eq_left ⟨hri, hsi⟩,
      hri, hsi, max_self]
  · rw [ite_eq_right (by omega), ite_eq_right (fun h ↦ hsi h.2)]
  · rw [ite_eq_right (by omega), ite_eq_right (fun h ↦ hri h.1)]
  · rw [ite_eq_right (by omega), ite_eq_right (fun h ↦ hri h.1)]

private theorem krammerToSymmetricTensors_sigma_of_disjoint {n : ℕ} (q : Rˣ) (i : Fin (n - 1))
    {p : StrandPair n} (h : p.1.2 < strand i ∨ strandSucc i < p.1.1) :
    krammerToSymmetricTensors n q
        (krammerModuleRep n q 1 (sigma i) (Pi.single p 1)) =
      (reducedBurauColRep n q).symmetricTensorsSubrep.toRepresentation (sigma i)
        (krammerToSymmetricTensors n q (Pi.single p 1)) := by
  apply Subtype.ext
  apply tensor_eq_of_forall_coord
  intro r s
  rw [krammerToSymmetricTensors_single, one_smul, tensorCoord_subrep_sigma_krammerVec,
    krammerModuleRep_apply, coe_krammerRep_sigma, Units.val_one, krammerMatrix_mulVec_single,
    krammerVec_of_disjoint (q : R) 1 i h, krammerToSymmetricTensors_single, one_smul,
    rowPairVec_of_disjoint q i h, rowPairVec_of_disjoint q i h, rowPairDiag_of_disjoint q i h]
  simp

private theorem krammerToSymmetricTensors_sigma_of_lt_eq_strand {n : ℕ} (q : Rˣ)
    (i : Fin (n - 1)) {p : StrandPair n} (hj : p.1.1 < strand i) (hk : p.1.2 = strand i) :
    krammerToSymmetricTensors n q
        (krammerModuleRep n q 1 (sigma i) (Pi.single p 1)) =
      (reducedBurauColRep n q).symmetricTensorsSubrep.toRepresentation (sigma i)
        (krammerToSymmetricTensors n q (Pi.single p 1)) := by
  have hj_val : (p.1.1 : ℕ) < i := by rwa [Fin.lt_def, val_strand] at hj
  have hk_val : (p.1.2 : ℕ) = i := (congrArg Fin.val hk).trans (val_strand i)
  have hq_pred : (q : R) * ((q⁻¹ : Rˣ) : R) ^ (i : ℕ) = ((q⁻¹ : Rˣ) : R) ^ ((i : ℕ) - 1) :=
    mul_inv_pow_pred q (by omega)
  apply Subtype.ext
  apply tensor_eq_of_forall_coord
  intro r s
  -- Step 1: expand both sides in the `(r, s)` pure-tensor coordinate.
  rw [krammerToSymmetricTensors_single, one_smul, tensorCoord_subrep_sigma_krammerVec,
    krammerModuleRep_apply, coe_krammerRep_sigma, Units.val_one, krammerMatrix_mulVec_single,
    krammerVec_of_lt_eq_strand (q : R) 1 i hk, map_add, map_smul, map_smul,
    krammerToSymmetricTensors_single, krammerToSymmetricTensors_single, one_smul, one_smul,
    rowPairVec_of_lt_eq_strand q i hk, rowPairVec_of_lt_eq_strand q i hk,
    rowPairDiag_of_lt_eq_strand q i hk]
  simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, smul_eq_mul,
    tensorCoord_coe_krammerToSymmetricTensorsVec, StrandPair.mk'_fst, StrandPair.mk'_snd,
    val_strandSucc, hk_val]
  -- Step 2: match coordinates according to whether `r = i` or `s = i`.
  by_cases hri : r = i <;> by_cases hsi : s = i
  · rw [hri, hsi] at *
    rw [ite_eq_right (by omega : ¬ (((p.1.1 : ℕ) ≤ i ∧ (i : ℕ) < i) ∧ _)),
      ite_eq_left ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, max_self, hq_pred,
      ite_eq_right (by omega : ¬ ((p.1.1 : ℕ) ≤ i ∧ (i : ℕ) < i))]
    simp
  · rw [hri] at *
    have hs_ne : (s : ℕ) ≠ i := Fin.val_ne_of_ne hsi
    rw [ite_eq_right (by omega : ¬ (((p.1.1 : ℕ) ≤ i ∧ (i : ℕ) < i) ∧ _))]
    by_cases hs : (p.1.1 : ℕ) ≤ s ∧ (s : ℕ) < i
    · rw [ite_eq_left ⟨⟨by omega, by omega⟩, ⟨hs.1, by omega⟩⟩,
        show max (i : ℕ) (s : ℕ) = i by omega, hq_pred, ite_eq_left hs]
      simp [hsi]
    · rw [ite_eq_right (by omega : ¬ (((p.1.1 : ℕ) ≤ i ∧ (i : ℕ) < (i : ℕ) + 1) ∧
          ((p.1.1 : ℕ) ≤ s ∧ (s : ℕ) < (i : ℕ) + 1))), ite_eq_right hs]
      simp [hsi]
  · rw [hsi] at *
    have hr_ne : (r : ℕ) ≠ i := Fin.val_ne_of_ne hri
    rw [ite_eq_right (by omega : ¬ (_ ∧ ((p.1.1 : ℕ) ≤ i ∧ (i : ℕ) < i)))]
    by_cases hr : (p.1.1 : ℕ) ≤ r ∧ (r : ℕ) < i
    · rw [ite_eq_left ⟨⟨hr.1, by omega⟩, ⟨by omega, by omega⟩⟩,
        show max (r : ℕ) (i : ℕ) = i by omega, hq_pred, ite_eq_left hr]
      simp [hri]
    · rw [ite_eq_right (by omega : ¬ (((p.1.1 : ℕ) ≤ r ∧ (r : ℕ) < (i : ℕ) + 1) ∧
          ((p.1.1 : ℕ) ≤ i ∧ (i : ℕ) < (i : ℕ) + 1))), ite_eq_right hr]
      simp [hri]
  · have hr_ne : (r : ℕ) ≠ i := Fin.val_ne_of_ne hri
    have hs_ne : (s : ℕ) ≠ i := Fin.val_ne_of_ne hsi
    simp only [hri, hsi, and_false, ↓reduceIte, sub_zero, add_zero]
    have heqv : (((p.1.1 : ℕ) ≤ r ∧ (r : ℕ) < (i : ℕ) + 1) ∧
        ((p.1.1 : ℕ) ≤ s ∧ (s : ℕ) < (i : ℕ) + 1)) ↔
        (((p.1.1 : ℕ) ≤ r ∧ (r : ℕ) < i) ∧ ((p.1.1 : ℕ) ≤ s ∧ (s : ℕ) < i)) := by omega
    rw [if_congr heqv rfl rfl]
    split_ifs <;> ring

private theorem krammerToSymmetricTensors_sigma_of_lt_eq_strandSucc {n : ℕ} (q : Rˣ)
    (i : Fin (n - 1)) {p : StrandPair n} (hj : p.1.1 < strand i)
    (hk : p.1.2 = strandSucc i) :
    krammerToSymmetricTensors n q
        (krammerModuleRep n q 1 (sigma i) (Pi.single p 1)) =
      (reducedBurauColRep n q).symmetricTensorsSubrep.toRepresentation (sigma i)
        (krammerToSymmetricTensors n q (Pi.single p 1)) := by
  have hj_val : (p.1.1 : ℕ) < i := by rwa [Fin.lt_def, val_strand] at hj
  have hk_val : (p.1.2 : ℕ) = (i : ℕ) + 1 := (congrArg Fin.val hk).trans (val_strandSucc i)
  apply Subtype.ext
  apply tensor_eq_of_forall_coord
  intro r s
  -- Step 1: expand the `(r, s)` coordinate and evaluate the `adjPair i` correction term.
  rw [krammerToSymmetricTensors_single, one_smul, tensorCoord_subrep_sigma_krammerVec,
    krammerModuleRep_apply, coe_krammerRep_sigma, Units.val_one, krammerMatrix_mulVec_single,
    krammerVec_of_lt_eq_strandSucc (q : R) 1 i hj hk, map_add, map_smul,
    krammerToSymmetricTensors_single, krammerToSymmetricTensors_single, one_smul, one_smul,
    Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, smul_eq_mul,
    rowPairVec_of_lt_eq_strandSucc q i hj hk, rowPairVec_of_lt_eq_strandSucc q i hj hk,
    rowPairDiag_of_lt_eq_strandSucc q i hj hk, tensorCoord_krammerVec_adjPair]
  simp only [tensorCoord_coe_krammerToSymmetricTensorsVec, StrandPair.mk'_fst, StrandPair.mk'_snd,
    val_strand, hk_val, one_mul]
  -- Step 2: match coordinates according to whether `r = i` or `s = i`.
  by_cases hri : r = i <;> by_cases hsi : s = i
  · rw [hri, hsi] at *
    rw [ite_eq_right (by omega : ¬ (((p.1.1 : ℕ) ≤ i ∧ (i : ℕ) < i) ∧ _)),
      ite_eq_right (by omega : ¬ ((p.1.1 : ℕ) ≤ i ∧ (i : ℕ) < i)),
      ite_eq_left (⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ :
        ((p.1.1 : ℕ) ≤ i ∧ (i : ℕ) < (i : ℕ) + 1) ∧ _)]
    simp only [and_self, ↓reduceIte, max_self]
    ring
  · rw [hri] at *
    have hs_ne : (s : ℕ) ≠ i := Fin.val_ne_of_ne hsi
    rw [ite_eq_right (by omega : ¬ (((p.1.1 : ℕ) ≤ i ∧ (i : ℕ) < i) ∧ _))]
    simp only [hsi, and_false, ↓reduceIte, mul_zero, add_zero, sub_zero]
    by_cases hs : (p.1.1 : ℕ) ≤ s ∧ (s : ℕ) < i
    · rw [ite_eq_left hs, ite_eq_left ⟨⟨by omega, by omega⟩, ⟨hs.1, by omega⟩⟩,
        show max (i : ℕ) (s : ℕ) = i by omega]
      ring
    · rw [ite_eq_right hs, ite_eq_right (by omega : ¬ (((p.1.1 : ℕ) ≤ i ∧ (i : ℕ) < (i : ℕ) + 1)
          ∧ ((p.1.1 : ℕ) ≤ s ∧ (s : ℕ) < (i : ℕ) + 1)))]
      ring
  · rw [hsi] at *
    have hr_ne : (r : ℕ) ≠ i := Fin.val_ne_of_ne hri
    rw [ite_eq_right (by omega : ¬ (_ ∧ ((p.1.1 : ℕ) ≤ i ∧ (i : ℕ) < i)))]
    simp only [hri, false_and, ↓reduceIte, mul_zero, add_zero, sub_zero]
    by_cases hr : (p.1.1 : ℕ) ≤ r ∧ (r : ℕ) < i
    · rw [ite_eq_left hr, ite_eq_left ⟨⟨hr.1, by omega⟩, ⟨by omega, by omega⟩⟩,
        show max (r : ℕ) (i : ℕ) = i by omega]
      ring
    · rw [ite_eq_right hr, ite_eq_right (by omega : ¬ (((p.1.1 : ℕ) ≤ r ∧ (r : ℕ) < (i : ℕ) + 1)
          ∧ ((p.1.1 : ℕ) ≤ i ∧ (i : ℕ) < (i : ℕ) + 1)))]
      ring
  · have hr_ne : (r : ℕ) ≠ i := Fin.val_ne_of_ne hri
    have hs_ne : (s : ℕ) ≠ i := Fin.val_ne_of_ne hsi
    simp only [hri, hsi, false_and, ↓reduceIte, mul_zero, add_zero, sub_zero]
    have heqv : (((p.1.1 : ℕ) ≤ r ∧ (r : ℕ) < i) ∧ ((p.1.1 : ℕ) ≤ s ∧ (s : ℕ) < i)) ↔
        (((p.1.1 : ℕ) ≤ r ∧ (r : ℕ) < (i : ℕ) + 1) ∧
          ((p.1.1 : ℕ) ≤ s ∧ (s : ℕ) < (i : ℕ) + 1)) := by omega
    rw [if_congr heqv rfl rfl]

private theorem krammerToSymmetricTensors_sigma_of_straddle {n : ℕ} (q : Rˣ) (i : Fin (n - 1))
    {p : StrandPair n} (hj : p.1.1 < strand i) (hk : strandSucc i < p.1.2) :
    krammerToSymmetricTensors n q
        (krammerModuleRep n q 1 (sigma i) (Pi.single p 1)) =
      (reducedBurauColRep n q).symmetricTensorsSubrep.toRepresentation (sigma i)
        (krammerToSymmetricTensors n q (Pi.single p 1)) := by
  apply Subtype.ext
  apply tensor_eq_of_forall_coord
  intro r s
  rw [krammerToSymmetricTensors_single, one_smul, tensorCoord_subrep_sigma_krammerVec,
    krammerModuleRep_apply, coe_krammerRep_sigma, Units.val_one, krammerMatrix_mulVec_single,
    krammerVec_of_straddle (q : R) 1 i hj hk, map_add, map_smul,
    krammerToSymmetricTensors_single, krammerToSymmetricTensors_single, one_smul, one_smul,
    Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, smul_eq_mul,
    rowPairVec_of_straddle q i hj hk, rowPairVec_of_straddle q i hj hk,
    rowPairDiag_of_straddle q i hj hk, tensorCoord_krammerVec_adjPair]
  by_cases hri : r = i <;> by_cases hsi : s = i
  · simp [hri, hsi]; ring
  · simp [hri, hsi]
  · simp [hri, hsi]
  · simp [hri, hsi]

private theorem krammerToSymmetricTensors_sigma_adjPair {n : ℕ} (q : Rˣ) (i : Fin (n - 1)) :
    krammerToSymmetricTensors n q
        (krammerModuleRep n q 1 (sigma i) (Pi.single (adjPair i) 1)) =
      (reducedBurauColRep n q).symmetricTensorsSubrep.toRepresentation (sigma i)
        (krammerToSymmetricTensors n q (Pi.single (adjPair i) 1)) := by
  apply Subtype.ext
  apply tensor_eq_of_forall_coord
  intro r s
  rw [krammerToSymmetricTensors_single, one_smul, tensorCoord_subrep_sigma_krammerVec,
    krammerModuleRep_apply, coe_krammerRep_sigma, Units.val_one, krammerMatrix_mulVec_single,
    krammerVec_adjPair, map_smul, krammerToSymmetricTensors_single, one_smul,
    Submodule.coe_smul, map_smul, smul_eq_mul, rowPairVec_adjPair, rowPairVec_adjPair,
    rowPairDiag_adjPair, tensorCoord_krammerVec_adjPair]
  by_cases hri : r = i <;> by_cases hsi : s = i
  · simp [hri, hsi]; ring
  · simp [hri, hsi]
  · simp [hri, hsi]
  · simp [hri, hsi]

private theorem krammerToSymmetricTensors_sigma_of_eq_strand_lt {n : ℕ} (q : Rˣ)
    (i : Fin (n - 1)) {p : StrandPair n} (hj : p.1.1 = strand i)
    (hk : strandSucc i < p.1.2) :
    krammerToSymmetricTensors n q
        (krammerModuleRep n q 1 (sigma i) (Pi.single p 1)) =
      (reducedBurauColRep n q).symmetricTensorsSubrep.toRepresentation (sigma i)
        (krammerToSymmetricTensors n q (Pi.single p 1)) := by
  have hj_val : (p.1.1 : ℕ) = i := (congrArg Fin.val hj).trans (val_strand i)
  have hk_val : (i : ℕ) + 1 < p.1.2 := by rwa [Fin.lt_def, val_strandSucc] at hk
  apply Subtype.ext
  apply tensor_eq_of_forall_coord
  intro r s
  -- Step 1: expand the `(r, s)` coordinate and evaluate the `adjPair i` correction term.
  rw [krammerToSymmetricTensors_single, one_smul, tensorCoord_subrep_sigma_krammerVec,
    krammerModuleRep_apply, coe_krammerRep_sigma, Units.val_one, krammerMatrix_mulVec_single,
    krammerVec_of_eq_strand_lt (q : R) 1 i hj hk, map_add, map_smul,
    krammerToSymmetricTensors_single, krammerToSymmetricTensors_single, one_smul, one_smul,
    Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, smul_eq_mul,
    rowPairVec_of_eq_strand_lt q i hj hk, rowPairVec_of_eq_strand_lt q i hj hk,
    rowPairDiag_of_eq_strand_lt q i hj hk, tensorCoord_krammerVec_adjPair]
  simp only [tensorCoord_coe_krammerToSymmetricTensorsVec, StrandPair.mk'_fst, StrandPair.mk'_snd,
    val_strandSucc, hj_val, one_mul]
  -- Step 2: match coordinates according to whether `r = i` or `s = i`.
  by_cases hri : r = i <;> by_cases hsi : s = i
  · rw [hri, hsi] at *
    rw [ite_eq_right (by omega : ¬ (((i : ℕ) + 1 ≤ i ∧ _) ∧ _)),
      ite_eq_left (⟨⟨le_rfl, by omega⟩, ⟨le_rfl, by omega⟩⟩ :
        ((i : ℕ) ≤ i ∧ (i : ℕ) < p.1.2) ∧ _)]
    simp only [and_self, ↓reduceIte, max_self]
    ring
  · rw [hri] at *
    have hs_ne : (s : ℕ) ≠ i := Fin.val_ne_of_ne hsi
    rw [ite_eq_right (by omega : ¬ (((i : ℕ) + 1 ≤ i ∧ _) ∧ _))]
    simp only [hsi, and_false, ↓reduceIte, mul_zero, add_zero, sub_zero]
    by_cases hs : (i : ℕ) + 1 ≤ s ∧ (s : ℕ) < p.1.2
    · rw [ite_eq_left hs, ite_eq_left ⟨⟨le_rfl, by omega⟩, ⟨by omega, hs.2⟩⟩,
        show max (i : ℕ) (s : ℕ) = s by omega]
      ring
    · rw [ite_eq_right hs, ite_eq_right (by omega : ¬ (((i : ℕ) ≤ i ∧ (i : ℕ) < p.1.2) ∧
          ((i : ℕ) ≤ s ∧ (s : ℕ) < p.1.2)))]
      ring
  · rw [hsi] at *
    have hr_ne : (r : ℕ) ≠ i := Fin.val_ne_of_ne hri
    rw [ite_eq_right (by omega : ¬ (_ ∧ ((i : ℕ) + 1 ≤ i ∧ _)))]
    simp only [hri, false_and, ↓reduceIte, mul_zero, add_zero, sub_zero]
    by_cases hr : (i : ℕ) + 1 ≤ r ∧ (r : ℕ) < p.1.2
    · rw [ite_eq_left hr, ite_eq_left ⟨⟨by omega, hr.2⟩, ⟨le_rfl, by omega⟩⟩,
        show max (r : ℕ) (i : ℕ) = r by omega]
      ring
    · rw [ite_eq_right hr, ite_eq_right (by omega : ¬ (((i : ℕ) ≤ r ∧ (r : ℕ) < p.1.2) ∧
          ((i : ℕ) ≤ i ∧ (i : ℕ) < p.1.2)))]
      ring
  · have hr_ne : (r : ℕ) ≠ i := Fin.val_ne_of_ne hri
    have hs_ne : (s : ℕ) ≠ i := Fin.val_ne_of_ne hsi
    simp only [hri, hsi, false_and, ↓reduceIte, mul_zero, add_zero, sub_zero]
    have heqv : (((i : ℕ) + 1 ≤ r ∧ (r : ℕ) < p.1.2) ∧
        ((i : ℕ) + 1 ≤ s ∧ (s : ℕ) < p.1.2)) ↔
        (((i : ℕ) ≤ r ∧ (r : ℕ) < p.1.2) ∧ ((i : ℕ) ≤ s ∧ (s : ℕ) < p.1.2)) := by omega
    rw [if_congr heqv rfl rfl]

private theorem krammerToSymmetricTensors_sigma_of_eq_strandSucc_lt {n : ℕ} (q : Rˣ)
    (i : Fin (n - 1)) {p : StrandPair n} (hj : p.1.1 = strandSucc i) :
    krammerToSymmetricTensors n q
        (krammerModuleRep n q 1 (sigma i) (Pi.single p 1)) =
      (reducedBurauColRep n q).symmetricTensorsSubrep.toRepresentation (sigma i)
        (krammerToSymmetricTensors n q (Pi.single p 1)) := by
  have hj_val : (p.1.1 : ℕ) = (i : ℕ) + 1 := (congrArg Fin.val hj).trans (val_strandSucc i)
  have hk_val : (i : ℕ) + 1 < p.1.2 := by have : (p.1.1 : ℕ) < p.1.2 := p.2; omega
  apply Subtype.ext
  apply tensor_eq_of_forall_coord
  intro r s
  -- Step 1: expand both sides in the `(r, s)` pure-tensor coordinate.
  rw [krammerToSymmetricTensors_single, one_smul, tensorCoord_subrep_sigma_krammerVec,
    krammerModuleRep_apply, coe_krammerRep_sigma, Units.val_one, krammerMatrix_mulVec_single,
    krammerVec_of_eq_strandSucc_lt (q : R) 1 i hj, map_add, map_smul, map_smul,
    krammerToSymmetricTensors_single, krammerToSymmetricTensors_single, one_smul, one_smul,
    rowPairVec_of_eq_strandSucc_lt q i hj, rowPairVec_of_eq_strandSucc_lt q i hj,
    rowPairDiag_of_eq_strandSucc_lt q i hj]
  simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, smul_eq_mul,
    tensorCoord_coe_krammerToSymmetricTensorsVec, StrandPair.mk'_fst, StrandPair.mk'_snd,
    val_strand, hj_val]
  -- Step 2: match coordinates according to whether `r = i` or `s = i`.
  by_cases hri : r = i <;> by_cases hsi : s = i
  · rw [hri, hsi] at *
    rw [ite_eq_left ⟨⟨le_rfl, by omega⟩, ⟨le_rfl, by omega⟩⟩,
      ite_eq_right (by omega : ¬ (((i : ℕ) + 1 ≤ i ∧ _) ∧ _)), max_self,
      ite_eq_right (by omega : ¬ ((i : ℕ) + 1 ≤ i ∧ _))]
    simp only [and_self, ↓reduceIte]
    ring
  · rw [hri] at *
    have hs_ne : (s : ℕ) ≠ i := Fin.val_ne_of_ne hsi
    rw [ite_eq_right (by omega : ¬ (((i : ℕ) + 1 ≤ i ∧ _) ∧ _))]
    simp only [hsi, and_false, ↓reduceIte, mul_zero, add_zero, sub_zero]
    by_cases hs : (i : ℕ) + 1 ≤ s ∧ (s : ℕ) < p.1.2
    · rw [ite_eq_left hs, ite_eq_left ⟨⟨le_rfl, by omega⟩, ⟨by omega, hs.2⟩⟩,
        show max (i : ℕ) (s : ℕ) = s by omega]
      ring
    · rw [ite_eq_right hs, ite_eq_right (by omega : ¬ (((i : ℕ) ≤ i ∧ (i : ℕ) < p.1.2) ∧
          ((i : ℕ) ≤ s ∧ (s : ℕ) < p.1.2)))]
      ring
  · rw [hsi] at *
    have hr_ne : (r : ℕ) ≠ i := Fin.val_ne_of_ne hri
    rw [ite_eq_right (by omega : ¬ (_ ∧ ((i : ℕ) + 1 ≤ i ∧ _)))]
    simp only [hri, false_and, ↓reduceIte, mul_zero, add_zero, sub_zero]
    by_cases hr : (i : ℕ) + 1 ≤ r ∧ (r : ℕ) < p.1.2
    · rw [ite_eq_left hr, ite_eq_left ⟨⟨by omega, hr.2⟩, ⟨le_rfl, by omega⟩⟩,
        show max (r : ℕ) (i : ℕ) = r by omega]
      ring
    · rw [ite_eq_right hr, ite_eq_right (by omega : ¬ (((i : ℕ) ≤ r ∧ (r : ℕ) < p.1.2) ∧
          ((i : ℕ) ≤ i ∧ (i : ℕ) < p.1.2)))]
      ring
  · have hr_ne : (r : ℕ) ≠ i := Fin.val_ne_of_ne hri
    have hs_ne : (s : ℕ) ≠ i := Fin.val_ne_of_ne hsi
    simp only [hri, hsi, and_false, ↓reduceIte, sub_zero, add_zero]
    have heqv : (((i : ℕ) ≤ r ∧ (r : ℕ) < p.1.2) ∧ ((i : ℕ) ≤ s ∧ (s : ℕ) < p.1.2)) ↔
        (((i : ℕ) + 1 ≤ r ∧ (r : ℕ) < p.1.2) ∧
          ((i : ℕ) + 1 ≤ s ∧ (s : ℕ) < p.1.2)) := by omega
    rw [if_congr heqv rfl rfl]
    split_ifs <;> ring

/-! ### Generator Equivariance, Global Equivariance, and Representation Equivalence -/

/-- Elementary generator equivariance: `krammerToSymmetricTensors n q` intertwines
`krammerModuleRep n q 1 (sigma i)` with `(reducedBurauColRep n q).symmetricTensorsSubrep` on every
elementary braid generator `sigma i` over any commutative ring `R`. -/
theorem krammerToSymmetricTensors_sigma {n : ℕ} (q : Rˣ) (i : Fin (n - 1))
    (p : StrandPair n) :
    krammerToSymmetricTensors n q (krammerModuleRep n q 1 (sigma i) (Pi.single p 1)) =
      (reducedBurauColRep n q).symmetricTensorsSubrep.toRepresentation (sigma i)
        (krammerToSymmetricTensors n q (Pi.single p 1)) := by
  have hcases :
      (p.1.2 < strand i ∨ strandSucc i < p.1.1) ∨
        (p.1.1 < strand i ∧ p.1.2 = strand i) ∨
        (p.1.1 < strand i ∧ p.1.2 = strandSucc i) ∨
        (p.1.1 < strand i ∧ strandSucc i < p.1.2) ∨
        (p.1.1 = strand i ∧ p.1.2 = strandSucc i) ∨
        (p.1.1 = strand i ∧ strandSucc i < p.1.2) ∨
        p.1.1 = strandSucc i := by
    have hjk := p.2
    simp only [Fin.lt_def, Fin.ext_iff, val_strand, val_strandSucc] at hjk ⊢
    omega
  rcases hcases with h | ⟨hj, hk⟩ | ⟨hj, hk⟩ | ⟨hj, hk⟩ | ⟨hj, hk⟩ | ⟨hj, hk⟩ | hj
  · exact krammerToSymmetricTensors_sigma_of_disjoint q i h
  · exact krammerToSymmetricTensors_sigma_of_lt_eq_strand q i hj hk
  · exact krammerToSymmetricTensors_sigma_of_lt_eq_strandSucc q i hj hk
  · exact krammerToSymmetricTensors_sigma_of_straddle q i hj hk
  · have hadj : p = adjPair i := StrandPair.ext hj hk
    rw [hadj]
    exact krammerToSymmetricTensors_sigma_adjPair q i
  · exact krammerToSymmetricTensors_sigma_of_eq_strand_lt q i hj hk
  · exact krammerToSymmetricTensors_sigma_of_eq_strandSucc_lt q i hj

/-- Global `TauCeti.BraidGroup n`-equivariance of `krammerToSymmetricTensors n q` at `t = 1` over
any commutative ring `R`. -/
theorem krammerToSymmetricTensors_equivariant (n : ℕ) (q : Rˣ) (b : TauCeti.BraidGroup n)
    (v : StrandPair n → R) :
    krammerToSymmetricTensors n q (krammerModuleRep n q 1 b v) =
      (reducedBurauColRep n q).symmetricTensorsSubrep.toRepresentation b
        (krammerToSymmetricTensors n q v) := by
  let Φ : (StrandPair n → R) →ₗ[R] (reducedBurauColRep n q).symmetricTensorsSubrep.toSubmodule :=
    krammerToSymmetricTensors n q
  let ρ₁ := krammerModuleRep n q 1
  let ρ₂ := (reducedBurauColRep n q).symmetricTensorsSubrep.toRepresentation
  change Φ (ρ₁ b v) = ρ₂ b (Φ v)
  induction b using TauCeti.BraidGroup.sigma_induction_on generalizing v with
  | sigma i =>
    have hv : v = ∑ p : StrandPair n, v p • Pi.single p 1 := by ext r; simp [Pi.single_apply]
    rw [hv, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, map_smul, map_smul, map_smul]
    exact congrArg (v p • ·) (krammerToSymmetricTensors_sigma q i p)
  | one => rw [map_one, map_one]; rfl
  | mul b₁ b₂ hb₁ hb₂ =>
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hb₁, hb₂]
  | inv b hb =>
    have h := congrArg (ρ₂ b⁻¹) (hb (ρ₁ b⁻¹ v))
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self,
      ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h
    exact h.symm

/-- Characteristic-free `TauCeti.BraidGroup n`-representation equivalence between the `t = 1`
Lawrence–Krammer–Bigelow module `krammerModuleRep n q 1` and the divided-power symmetric square
`(reducedBurauColRep n q).symmetricTensorsSubrep.toRepresentation` over any commutative ring `R`. -/
noncomputable def krammerSymmetricTensorsEquiv (n : ℕ) (q : Rˣ) :
    (krammerModuleRep n q 1).Equiv
      (reducedBurauColRep n q).symmetricTensorsSubrep.toRepresentation :=
  Representation.Equiv.mk
    (krammerSymmetricTensorsLinearEquiv n q :
      (StrandPair n → R) ≃ₗ[R] (reducedBurauColRep n q).symmetricTensorsSubrep.toSubmodule)
    fun b ↦ LinearMap.ext fun v ↦ by
      change krammerSymmetricTensorsLinearEquiv n q (krammerModuleRep n q 1 b v) =
        (reducedBurauColRep n q).symmetricTensorsSubrep.toRepresentation b
          (krammerSymmetricTensorsLinearEquiv n q v)
      rw [krammerSymmetricTensorsLinearEquiv_apply, krammerSymmetricTensorsLinearEquiv_apply]
      exact krammerToSymmetricTensors_equivariant n q b v

/-- Underlying `R`-linear equivalence of `krammerSymmetricTensorsEquiv n q`. -/
@[simp, grind =]
theorem krammerSymmetricTensorsEquiv_toLinearEquiv (n : ℕ) (q : Rˣ) :
    (krammerSymmetricTensorsEquiv n q).toLinearEquiv = krammerSymmetricTensorsLinearEquiv n q :=
  (rfl)

/-- Forward evaluation of `krammerSymmetricTensorsEquiv n q`. -/
@[grind =]
theorem krammerSymmetricTensorsEquiv_apply (n : ℕ) (q : Rˣ) (v : StrandPair n → R) :
    krammerSymmetricTensorsEquiv n q v = krammerToSymmetricTensors n q v :=
  krammerSymmetricTensorsLinearEquiv_apply n q v

/-- Inverse evaluation of `krammerSymmetricTensorsEquiv n q`. -/
@[grind =]
theorem krammerSymmetricTensorsEquiv_symm_apply (n : ℕ) (q : Rˣ)
    (z : TauCeti.symmetricTensors R (Fin (n - 1) → R)) :
    (krammerSymmetricTensorsEquiv n q).symm z = symmetricTensorsToKrammer n q z :=
  krammerSymmetricTensorsLinearEquiv_symm_apply n q z

/-- Characteristic-`2` `[Nontrivial]` witness over `ZMod 2`: on `3` strands (`Nat.choose 3 2 = 3`),
`krammerSymmetricTensorsEquiv 3 (1 : (ZMod 2)ˣ)` is a bijective `TauCeti.BraidGroup 3`-equivariant
isomorphism onto `(reducedBurauColRep 3 1).symmetricTensorsSubrep` even though `(2 : ZMod 2) = 0`,
and sends `sigma 0` to a non-identity involution on `StrandPair 3 → ZMod 2`. -/
theorem krammerSymmetricTensorsEquiv_zmod_two_bijective :
    Function.Bijective (krammerSymmetricTensorsEquiv 3 (1 : (ZMod 2)ˣ)) ∧
      krammerRep 3 (1 : (ZMod 2)ˣ) (1 : (ZMod 2)ˣ) (sigma 0) ≠ 1 := by
  refine ⟨(krammerSymmetricTensorsEquiv 3 (1 : (ZMod 2)ˣ)).toLinearEquiv.bijective, fun h ↦ ?_⟩
  let p02 : StrandPair 3 := StrandPair.mk' 0 2 (by decide)
  let p12 : StrandPair 3 := StrandPair.mk' 1 2 (by decide)
  have hp := congrArg (fun g : GL (StrandPair 3) (ZMod 2) ↦
    (g : Matrix (StrandPair 3) (StrandPair 3) (ZMod 2)).col p02 p12) h
  have hact : StrandPair.permAct (transposition (n := 3) 0) p02 = p12 := by
    have hs0 : strand (n := 3) 0 = 0 := Fin.ext (by simp [val_strand])
    have hs1 : strandSucc (n := 3) 0 = 1 := Fin.ext (by simp [val_strandSucc])
    have hsw2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    exact StrandPair.ext (Fin.ext (by simp [p02, p12, transposition_eq_swap, hs0, hs1, hsw2]))
      (Fin.ext (by simp [p02, p12, transposition_eq_swap, hs0, hs1, hsw2]))
  have hne : p12 ≠ p02 := fun heq ↦ by
    have : (1 : ℕ) = 0 := congrArg (fun r : StrandPair 3 ↦ (r.1.1 : ℕ)) heq
    omega
  rw [col_krammerRep_one_one, permHom_sigma, hact, Pi.single_eq_same, Units.val_one,
    Matrix.col_apply, Matrix.one_apply_ne hne] at hp
  exact one_ne_zero hp

end KrammerBurauSquare

end PaperLib.BraidGroup
