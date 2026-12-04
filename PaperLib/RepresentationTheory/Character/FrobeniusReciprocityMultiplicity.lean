/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
public import TauCeti.RepresentationTheory.Induction.Character
public import TauCeti.RepresentationTheory.Induction.Restriction

import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity

/-!
# Frobenius Reciprocity Multiplicities and Cyclic Induction Linear Systems

This module develops the restriction--induction multiplicity matrix `Subgroup.indResMultiplicity`
relating the irreducible characters of a finite group `G` and a subgroup `H ≤ G`, together with
character orthogonality relations, uniqueness of character decompositions, degree identities for
induced characters, and solvability of the rational linear system expressing nontrivial simple
characters in terms of characters induced from cyclic subgroups.

All results are proved under standard Lean axioms.

## Main definitions

* `Representation.charMultiplicity`: normalized character inner product `⟨f, χ^i⟩_G` of a
  function `f : G → k` with the `i`-th irreducible character of `G`.
* `FDRep.irredMultiplicity`: multiplicity `dim_k Hom_G(V, ρ_i)` of the `i`-th irreducible
  representation in a finite-dimensional representation `V`.
* `Subgroup.indResMultiplicity`: multiplicity `r_{ν, i}` of the `ν`-th irreducible character of
  `H` in the restriction `Res_H^G χ^i` (equivalently, of `χ^i` in `Ind_H^G ψ_ν`).

## Main results

* `FDRep.character_eq_sum_irredMultiplicity` and
  `FDRep.irredMultiplicity_cast_eq_charMultiplicity`:
  decomposition of any finite-dimensional representation character into irreducible characters.
* `Representation.sum_irreducibleCharacter_mul_inv` and
  `Representation.sum_irreducibleCharacter_conjClass`: first and second orthogonality relations.
* `Subgroup.res_irreducibleCharacter_eq_sum`,
  `Subgroup.indResMultiplicity_eq_irredMultiplicity_ind`,
  and `Subgroup.indClassFun_irreducibleCharacter_eq_sum`: restriction and induction decompositions
  with equal nonnegative integer multiplicity matrix `r_{ν, i}` (Frobenius reciprocity).
* `Subgroup.sum_indResMultiplicity_mul_characterDegree`: degree identity
  `∑ ν, r_{j, ν} * f_ν = H.index * ψ_j(1)`.
* `Representation.eq_zero_of_cyclic_indResMultiplicity_mul_eq_zero` and
  `Representation.exists_rat_cyclic_indResMultiplicity_linear_comb`: Artin's cyclic-subgroup
  linear system showing every nontrivial irreducible character is a `ℚ`-linear combination of
  nontrivial characters induced from cyclic subgroups.

## References

* J.-P. Serre, *Linear Representations of Finite Groups* (1977), Graduate Texts in Mathematics 42,
  Springer-Verlag, New York, doi:10.1007/978-1-4684-9458-7, ISBN 978-0-387-90190-9.
* I. M. Isaacs, *Character Theory of Finite Groups* (1976),
  doi:10.1016/s0079-8169(08)x6037-4.
* C. W. Curtis and I. Reiner, *Methods of Representation Theory, Vol. I* (1981), Wiley,
  ISBN 0-471-18994-4, Zbl 0469.20001.
* E. Artin, *Die gruppentheoretische Struktur der Diskriminanten algebraischer Zahlkörper*,
  Journal für die reine und angewandte Mathematik (Crelles Journal) (1931),
  doi:10.1515/crll.1931.164.1.

## Tags

character theory, Frobenius reciprocity, multiplicity matrix, orthogonality relations,
Artin induction theorem, cyclic subgroups
-/

public noncomputable section

open scoped BigOperators
open TauCeti

section MultiplicityDefs

variable (k : Type*) {G : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [Finite G]

/-- Normalized character inner product `|G|⁻¹ ∑ g, f g * χ^i(g⁻¹)` against the `i`-th irreducible
character of `G`. -/
@[expose]
def Representation.charMultiplicity (f : G → k) (i : Fin (Nat.card (ConjClasses G))) : k :=
  (Nat.card G : k)⁻¹ * ∑ᶠ g : G, f g * irreducibleCharacter k i g⁻¹

/-- Unfolding equation for `Representation.charMultiplicity`. -/
theorem Representation.charMultiplicity_def (f : G → k)
    (i : Fin (Nat.card (ConjClasses G))) :
    Representation.charMultiplicity k f i =
      (Nat.card G : k)⁻¹ * ∑ᶠ g : G, f g * irreducibleCharacter k i g⁻¹ :=
  rfl

end MultiplicityDefs

section MultiplicityFintype

variable (k : Type*) {G : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [Fintype G]

/-- Finite-sum formula for `Representation.charMultiplicity` when `[Fintype G]` is in scope. -/
theorem Representation.charMultiplicity_eq_sum (f : G → k)
    (i : Fin (Nat.card (ConjClasses G))) :
    Representation.charMultiplicity k f i =
      (Nat.card G : k)⁻¹ * ∑ g : G, f g * irreducibleCharacter k i g⁻¹ := by
  rw [Representation.charMultiplicity_def, finsum_eq_sum_of_fintype]

/-- Finite-sum evaluation form of `Representation.charMultiplicity` over `G`. -/
theorem Representation.charMultiplicity_apply (f : G → k)
    (i : Fin (Nat.card (ConjClasses G))) :
    Representation.charMultiplicity k f i =
      (Nat.card G : k)⁻¹ * ∑ g : G, f g * irreducibleCharacter k i g⁻¹ :=
  Representation.charMultiplicity_eq_sum k f i

/-- For a class function `f`, `charMultiplicity` agrees with `ClassFunction.characterPairing`. -/
theorem Representation.charMultiplicity_eq_characterPairing (f : ClassFunction k G)
    (i : Fin (Nat.card (ConjClasses G))) :
    Representation.charMultiplicity k f.1 i =
      ClassFunction.characterPairing f
        (ClassFunction.ofCharacter (irreducibleRepresentation k i)) := by
  rw [Representation.charMultiplicity_eq_sum, ClassFunction.characterPairing_apply]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [ClassFunction.ofCharacter_apply, character_irreducibleRepresentation]

end MultiplicityFintype

section RepresentationDecomp

variable {k G : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [Finite G]

/-- Multiplicity of the `i`-th irreducible representation of `G` in a finite-dimensional
representation `V`. -/
@[expose]
def FDRep.irredMultiplicity (V : FDRep k G) (i : Fin (Nat.card (ConjClasses G))) : ℕ :=
  Module.finrank k (Representation.IntertwiningMap V.ρ (irreducibleRepresentation k i))

/-- Unfolding equation for `FDRep.irredMultiplicity`. -/
theorem FDRep.irredMultiplicity_def (V : FDRep k G) (i : Fin (Nat.card (ConjClasses G))) :
    FDRep.irredMultiplicity V i =
      Module.finrank k (Representation.IntertwiningMap V.ρ (irreducibleRepresentation k i)) :=
  rfl

/-- Decomposition of a finite-dimensional representation character into a nonnegative integer
linear combination of simple characters. -/
theorem FDRep.character_eq_sum_irredMultiplicity (V : FDRep k G) :
    V.character = ∑ i : Fin (Nat.card (ConjClasses G)),
      FDRep.irredMultiplicity V i • irreducibleCharacter k i :=
  character_eq_sum_nsmul_irreducibleCharacter V

/-- Evaluation form of `FDRep.character_eq_sum_irredMultiplicity`. -/
theorem FDRep.character_apply_eq_sum_irredMultiplicity (V : FDRep k G) (g : G) :
    V.character g = ∑ i : Fin (Nat.card (ConjClasses G)),
      (FDRep.irredMultiplicity V i : k) * irreducibleCharacter k i g := by
  rw [FDRep.character_eq_sum_irredMultiplicity V]
  simp [Finset.sum_apply]

/-- Uniqueness of field-scalar coefficients in a linear combination of simple characters. -/
theorem Representation.unique_field_decomposition_irreducibleCharacter
    {c d : Fin (Nat.card (ConjClasses G)) → k}
    (h : ∑ i, c i • irreducibleCharacter k i = ∑ i, d i • irreducibleCharacter k i)
    (i : Fin (Nat.card (ConjClasses G))) :
    c i = d i := by
  let _ : Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hsub : ∑ j, (c j - d j) • irreducibleCharacter k j = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
    exact h
  have hlin := linearIndependent_irreducibleCharacter (k := k) (G := G)
  exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hlin) (fun j ↦ c j - d j) hsub i)

/-- Uniqueness of nonnegative integer coefficients in a character decomposition. -/
theorem Representation.unique_nat_decomposition_irreducibleCharacter
    {r s : Fin (Nat.card (ConjClasses G)) → ℕ}
    (h : ∑ i, r i • irreducibleCharacter k i = ∑ i, s i • irreducibleCharacter k i)
    (i : Fin (Nat.card (ConjClasses G))) :
    r i = s i := by
  have h' : ∑ j, (r j : k) • irreducibleCharacter k j =
      ∑ j, (s j : k) • irreducibleCharacter k j := by
    simpa [Nat.cast_smul_eq_nsmul] using h
  exact Nat.cast_injective (Representation.unique_field_decomposition_irreducibleCharacter h' i)

end RepresentationDecomp

section Orthogonality

variable (k : Type*) {G : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [Fintype G]

/-- First orthogonality relation for simple characters: `∑_g χ^i(g) χ^j(g⁻¹) = |G| δ_{ij}`. -/
theorem Representation.sum_irreducibleCharacter_mul_inv
    (i j : Fin (Nat.card (ConjClasses G))) :
    ∑ g : G, irreducibleCharacter k i g * irreducibleCharacter k j g⁻¹ =
      if i = j then (Nat.card G : k) else 0 := by
  have h := card_inv_mul_sum_characterTable_mul_characterTable_inv (k := k) (G := G) i j
  simp only [characterTable_apply] at h
  have hG : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [inv_mul_eq_iff_eq_mul₀ hG] at h
  split_ifs at h ⊢ with hij
  · simpa [mul_comm] using h
  · simpa using h

end Orthogonality

section SecondOrthogonality

variable {k G : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [Finite G]

/-- Second orthogonality relation for simple characters across conjugacy classes. -/
theorem Representation.sum_irreducibleCharacter_conjClass (g h : G) :
    ∑ i : Fin (Nat.card (ConjClasses G)),
      irreducibleCharacter k i g * irreducibleCharacter k i h⁻¹ =
      let _ := Classical.propDecidable (IsConj g h)
      if IsConj g h then (Nat.card G : k) / Nat.card (ConjClasses.mk g).carrier else 0 := by
  simpa [characterTable_apply] using sum_characterTable_mul_characterTable_inv (k := k) (G := G) g h

/-- Second orthogonality relation when `g` and `h` lie in different conjugacy classes. -/
theorem Representation.sum_irreducibleCharacter_conjClass_of_not_isConj {g h : G}
    (hgh : ¬ IsConj g h) :
    ∑ i : Fin (Nat.card (ConjClasses G)),
      irreducibleCharacter k i g * irreducibleCharacter k i h⁻¹ = 0 := by
  rw [Representation.sum_irreducibleCharacter_conjClass]
  exact ite_eq_right (fun h ↦ absurd h hgh)

/-- The multiplicity `FDRep.irredMultiplicity V i` cast to `k` equals
`Representation.charMultiplicity k V.character i`. -/
theorem FDRep.irredMultiplicity_cast_eq_charMultiplicity
    (V : FDRep k G) (i : Fin (Nat.card (ConjClasses G))) :
    (FDRep.irredMultiplicity V i : k) = Representation.charMultiplicity k V.character i := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [Representation.charMultiplicity_eq_sum]
  simp_rw [FDRep.character_apply_eq_sum_irredMultiplicity, Finset.sum_mul]
  rw [Finset.sum_comm]
  have horth : ∀ j : Fin (Nat.card (ConjClasses G)),
      ∑ g : G, (FDRep.irredMultiplicity V j : k) *
        irreducibleCharacter k j g * irreducibleCharacter k i g⁻¹ =
      (FDRep.irredMultiplicity V j : k) * if j = i then (Nat.card G : k) else 0 := by
    intro j
    simp_rw [mul_assoc, ← Finset.mul_sum, Representation.sum_irreducibleCharacter_mul_inv]
  simp_rw [horth, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
  have hG : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp only [↓reduceIte]
  rw [mul_comm, mul_inv_cancel_right₀ hG]

end SecondOrthogonality

section FrobeniusReciprocityMatrix

variable (k : Type*) {G : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [Finite G]

/-- Restriction--induction multiplicity `r_{ν, i}` of the `ν`-th simple character of `H` in the
restriction of the `i`-th simple character of `G` (and, by Frobenius reciprocity, of the `i`-th
simple character of `G` in the induction of the `ν`-th simple character of `H`). -/
@[expose]
def Subgroup.indResMultiplicity (H : Subgroup G)
    (ν : Fin (Nat.card (ConjClasses H))) (i : Fin (Nat.card (ConjClasses G))) : ℕ :=
  FDRep.irredMultiplicity (Subgroup.resFDRep H (FDRep.of (irreducibleRepresentation k i))) ν

/-- Unfolding equation for `Subgroup.indResMultiplicity`. -/
theorem Subgroup.indResMultiplicity_def (H : Subgroup G)
    (ν : Fin (Nat.card (ConjClasses H))) (i : Fin (Nat.card (ConjClasses G))) :
    Subgroup.indResMultiplicity k H ν i =
      FDRep.irredMultiplicity (Subgroup.resFDRep H (FDRep.of (irreducibleRepresentation k i))) ν :=
  rfl

/-- Character inner-product formula for `Subgroup.indResMultiplicity`. -/
theorem Subgroup.indResMultiplicity_cast_eq_charMultiplicity (H : Subgroup G)
    (ν : Fin (Nat.card (ConjClasses H))) (i : Fin (Nat.card (ConjClasses G))) :
    (Subgroup.indResMultiplicity k H ν i : k) =
      Representation.charMultiplicity k
        (fun τ : H ↦ irreducibleCharacter (G := G) k i τ) ν := by
  let _ : Fintype H := Fintype.ofFinite H
  rw [Subgroup.indResMultiplicity_def, FDRep.irredMultiplicity_cast_eq_charMultiplicity]
  congr 1
  ext τ
  simp [character_irreducibleRepresentation]

/-- Restriction of the `i`-th simple character of `G` to `H` as a nonnegative integer combination
of the simple characters of `H`. -/
theorem Subgroup.res_irreducibleCharacter_eq_sum (H : Subgroup G)
    (i : Fin (Nat.card (ConjClasses G))) (τ : H) :
    irreducibleCharacter (G := G) k i τ =
      ∑ ν : Fin (Nat.card (ConjClasses H)),
        Subgroup.indResMultiplicity k H ν i • irreducibleCharacter (G := H) k ν τ := by
  have hchar := FDRep.character_eq_sum_irredMultiplicity
    (Subgroup.resFDRep H (FDRep.of (irreducibleRepresentation k i)))
  have hτ := congrFun hchar τ
  simpa [Subgroup.indResMultiplicity_def, character_irreducibleRepresentation] using hτ

/-- Frobenius reciprocity equality between restriction multiplicity and induction multiplicity:
the multiplicity of `ψ_ν` in `Res_H^G χ^i` equals the multiplicity of `χ^i` in `Ind_H^G ψ_ν`. -/
theorem Subgroup.indResMultiplicity_eq_irredMultiplicity_ind (H : Subgroup G)
    (ν : Fin (Nat.card (ConjClasses H))) (i : Fin (Nat.card (ConjClasses G))) :
    Subgroup.indResMultiplicity k H ν i =
      FDRep.irredMultiplicity
        (indFDRep (FDRep.of (irreducibleRepresentation (G := H) k ν))) i := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hG : IsUnit (Nat.card G : k) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let A : FDRep k H := FDRep.of (irreducibleRepresentation (G := H) k ν)
  let B : FDRep k G := FDRep.of (irreducibleRepresentation (G := G) k i)
  have hrec := frobenius_reciprocity_resFDRep (k := k) (G := G) (S := H) hG A B
  have hB : B.character = irreducibleCharacter (G := G) k i :=
    character_irreducibleRepresentation k i
  have hA : A.character = irreducibleCharacter (G := H) k ν :=
    character_irreducibleRepresentation k ν
  have h1 : (Nat.card G : k)⁻¹ * ∑ g : G, B.character g * (indFDRep A).character g⁻¹ =
      (FDRep.irredMultiplicity (indFDRep A) i : k) := by
    rw [FDRep.irredMultiplicity_cast_eq_charMultiplicity, Representation.charMultiplicity_eq_sum]
    congr 1
    refine Fintype.sum_equiv (_root_.Equiv.inv G) _ _ fun g ↦ ?_
    rw [Equiv.inv_apply, inv_inv, hB]
    exact mul_comm _ _
  have h2 : (Nat.card H : k)⁻¹ * ∑ s : H, B.character (s : G) * A.character s⁻¹ =
      (Subgroup.indResMultiplicity k H ν i : k) := by
    rw [Subgroup.indResMultiplicity_cast_eq_charMultiplicity,
      Representation.charMultiplicity_eq_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hA, hB]
  exact Nat.cast_injective (h2.symm.trans (hrec.trans h1))

/-- Induction of the `ν`-th simple character of `H` to `G` decomposed into simple characters of
`G` with the exact same multiplicity matrix `Subgroup.indResMultiplicity k H ν i`. -/
theorem Subgroup.indFDRep_irreducibleRepresentation_character (H : Subgroup G)
    (ν : Fin (Nat.card (ConjClasses H))) :
    (indFDRep (FDRep.of (irreducibleRepresentation (G := H) k ν))).character =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        Subgroup.indResMultiplicity k H ν i • irreducibleCharacter (G := G) k i := by
  rw [FDRep.character_eq_sum_irredMultiplicity]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Subgroup.indResMultiplicity_eq_irredMultiplicity_ind]

/-- Class-function form of Frobenius reciprocity: the induced character `indClassFun H ψ_ν` is the
nonnegative integer combination `∑ i, indResMultiplicity k H ν i • χ^i`. -/
theorem Subgroup.indClassFun_irreducibleCharacter_eq_sum (H : Subgroup G)
    (ν : Fin (Nat.card (ConjClasses H))) :
    Subgroup.indClassFun H (irreducibleCharacter (G := H) k ν) =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        Subgroup.indResMultiplicity k H ν i • irreducibleCharacter (G := G) k i := by
  let A : FDRep k H := FDRep.of (irreducibleRepresentation (G := H) k ν)
  have hind := Subgroup.indClassFun_ofFDRep_character H A
  have hAchar : A.character = irreducibleCharacter (G := H) k ν :=
    character_irreducibleRepresentation k ν
  rw [hAchar] at hind
  rw [hind, Subgroup.indFDRep_irreducibleRepresentation_character]

/-- Evaluation form of `Subgroup.indClassFun_irreducibleCharacter_eq_sum`. -/
theorem Subgroup.indClassFun_irreducibleCharacter_apply (H : Subgroup G)
    (ν : Fin (Nat.card (ConjClasses H))) (g : G) :
    Subgroup.indClassFun H (irreducibleCharacter (G := H) k ν) g =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        (Subgroup.indResMultiplicity k H ν i : k) * irreducibleCharacter (G := G) k i g := by
  rw [Subgroup.indClassFun_irreducibleCharacter_eq_sum]
  simp [Finset.sum_apply]

/-- Decomposition of the permutation character induced by the trivial character of `H`. -/
theorem Subgroup.indClassFun_one_eq_sum (H : Subgroup G)
    {ν₀ : Fin (Nat.card (ConjClasses H))} (hν₀ : irreducibleCharacter (G := H) k ν₀ = fun _ ↦ 1) :
    Subgroup.indClassFun H (fun _ : H ↦ (1 : k)) =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        Subgroup.indResMultiplicity k H ν₀ i • irreducibleCharacter (G := G) k i := by
  rw [← hν₀, Subgroup.indClassFun_irreducibleCharacter_eq_sum]

/-- Degree identity for induced irreducible characters:
`∑ ν, r_{j, ν} * f_ν = H.index * ψ_j(1)`. -/
theorem Subgroup.sum_indResMultiplicity_mul_characterDegree (H : Subgroup G)
    (j : Fin (Nat.card (ConjClasses H))) :
    ∑ ν : Fin (Nat.card (ConjClasses G)),
      Subgroup.indResMultiplicity k H j ν * characterDegree k ν =
      H.index * characterDegree (G := H) k j := by
  let A : FDRep k H := FDRep.of (irreducibleRepresentation (G := H) k j)
  have h1 := congrFun (Subgroup.indFDRep_irreducibleRepresentation_character k H j) 1
  have hchar1 : (indFDRep A).character 1 = (Module.finrank k (indFDRep A) : k) := by
    simp [FDRep.character]
  rw [hchar1, finrank_indFDRep] at h1
  have hAdeg : Module.finrank k A = characterDegree (G := H) k j :=
    Module.finrank_fin_fun k
  rw [hAdeg] at h1
  rw [Finset.sum_apply] at h1
  have hterm : ∀ ν : Fin (Nat.card (ConjClasses G)),
      (Subgroup.indResMultiplicity k H j ν • irreducibleCharacter (G := G) k ν) 1 =
      (Subgroup.indResMultiplicity k H j ν : k) * (characterDegree k ν : k) := by
    intro ν
    rw [Pi.smul_apply, nsmul_eq_mul, irreducibleCharacter_one]
  simp_rw [hterm] at h1
  have hnat : ((H.index * characterDegree (G := H) k j : ℕ) : k) =
      ((∑ ν : Fin (Nat.card (ConjClasses G)),
        Subgroup.indResMultiplicity k H j ν * characterDegree k ν : ℕ) : k) := by
    simpa [Nat.cast_sum, Nat.cast_mul] using h1
  exact (Nat.cast_injective hnat).symm

end FrobeniusReciprocityMatrix

section CyclicInductionLinearSystem

variable {k G : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [Finite G]

/-- Auxiliary homogeneous uniqueness for the cyclic-induction multiplicity matrix:
if `y : Fin (Nat.card (ConjClasses G)) → k` vanishes at the trivial character `i₀` and pairs to
`0` with every column `ν ↦ r_{j, ν}^{(σ)}` (`j ≠ j₀`) over all `σ : G`, then `y = 0`. -/
theorem Representation.eq_zero_of_cyclic_indResMultiplicity_mul_eq_zero
    {i₀ : Fin (Nat.card (ConjClasses G))} (hi₀ : irreducibleCharacter k i₀ = fun _ ↦ 1)
    (y : Fin (Nat.card (ConjClasses G)) → k) (hy₀ : y i₀ = 0)
    (hy : ∀ (σ : G) (j₀ j : Fin (Nat.card (ConjClasses (Subgroup.zpowers σ)))),
      irreducibleCharacter (G := Subgroup.zpowers σ) k j₀ = (fun _ ↦ 1) →
      j ≠ j₀ →
      ∑ ν : Fin (Nat.card (ConjClasses G)),
        (Subgroup.indResMultiplicity k (Subgroup.zpowers σ) j ν : k) * y ν = 0) :
    ∀ ν : Fin (Nat.card (ConjClasses G)), y ν = 0 := by
  -- Step 1: On each cyclic subgroup `⟨σ⟩`, vanishing for `j ≠ j₀` forces `∑ ν, χ^ν(x) * y ν`
  -- to be constant on `⟨σ⟩`, hence globally constant on `G`.
  have hsum_eq : ∀ (σ : G) (τ : Subgroup.zpowers σ),
      ∑ ν : Fin (Nat.card (ConjClasses G)),
        irreducibleCharacter (G := G) k ν τ * y ν =
      ∑ ν : Fin (Nat.card (ConjClasses G)),
        irreducibleCharacter (G := G) k ν 1 * y ν := by
    intro σ τ
    obtain ⟨j₀, hj₀⟩ := exists_irreducibleCharacter_eq_one (k := k) (G := Subgroup.zpowers σ)
    have hsplit : ∀ x : Subgroup.zpowers σ,
        ∑ ν : Fin (Nat.card (ConjClasses G)),
          irreducibleCharacter (G := G) k ν x * y ν =
        ∑ ν : Fin (Nat.card (ConjClasses G)),
          (Subgroup.indResMultiplicity k (Subgroup.zpowers σ) j₀ ν : k) * y ν := by
      intro x
      simp_rw [Subgroup.res_irreducibleCharacter_eq_sum k (Subgroup.zpowers σ) _ x,
        nsmul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      calc ∑ j : Fin (Nat.card (ConjClasses (Subgroup.zpowers σ))),
              ∑ ν : Fin (Nat.card (ConjClasses G)),
                (Subgroup.indResMultiplicity k (Subgroup.zpowers σ) j ν : k) *
                  irreducibleCharacter (G := Subgroup.zpowers σ) k j x * y ν
          = ∑ ν : Fin (Nat.card (ConjClasses G)),
              (Subgroup.indResMultiplicity k (Subgroup.zpowers σ) j₀ ν : k) *
                irreducibleCharacter (G := Subgroup.zpowers σ) k j₀ x * y ν := by
              refine Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_)
                (fun h ↦ absurd (Finset.mem_univ j₀) h)
              simp_rw [mul_right_comm _ (irreducibleCharacter (G := Subgroup.zpowers σ) k j x) _,
                ← Finset.sum_mul, hy σ j₀ j hj₀ hj, zero_mul]
        _ = ∑ ν : Fin (Nat.card (ConjClasses G)),
              (Subgroup.indResMultiplicity k (Subgroup.zpowers σ) j₀ ν : k) * y ν := by
              simp [hj₀]
    exact (hsplit τ).trans (hsplit 1).symm
  have hconst : ∀ g : G,
      ∑ ν : Fin (Nat.card (ConjClasses G)), irreducibleCharacter k ν g * y ν =
      ∑ ν : Fin (Nat.card (ConjClasses G)), irreducibleCharacter k ν 1 * y ν :=
    fun g ↦ hsum_eq g ⟨g, Subgroup.mem_zpowers g⟩
  -- Step 2: Pair the constant function `g ↦ ∑ ν, χ^ν(g) * y ν` against `χ^i(g⁻¹)` via
  -- first orthogonality to isolate `|G| * y i`.
  let _ : Fintype G := Fintype.ofFinite G
  have horth : ∀ i : Fin (Nat.card (ConjClasses G)),
      ∑ g : G, (∑ ν : Fin (Nat.card (ConjClasses G)), irreducibleCharacter k ν g * y ν) *
        irreducibleCharacter k i g⁻¹ =
      (Nat.card G : k) * y i := by
    intro i
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ ν : Fin (Nat.card (ConjClasses G)),
        ∑ g : G, irreducibleCharacter k ν g * y ν * irreducibleCharacter k i g⁻¹ =
        (if ν = i then (Nat.card G : k) else 0) * y ν := by
      intro ν
      calc ∑ g : G, irreducibleCharacter k ν g * y ν * irreducibleCharacter k i g⁻¹
          = (∑ g : G, irreducibleCharacter k ν g * irreducibleCharacter k i g⁻¹) * y ν := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun g _ ↦ by ring
        _ = (if ν = i then (Nat.card G : k) else 0) * y ν := by
            rw [Representation.sum_irreducibleCharacter_mul_inv]
    simp_rw [hterm, ite_mul, zero_mul, Finset.sum_ite_eq']
    simp
  -- Step 3: Specialize to `i₀` (where `y i₀ = 0`) to force the constant to `0`, then get `y = 0`.
  have h1 : (Nat.card G : k) * y i₀ =
      (∑ ν : Fin (Nat.card (ConjClasses G)), irreducibleCharacter k ν 1 * y ν) *
        ∑ g : G, irreducibleCharacter k i₀ g⁻¹ := by
    rw [← horth i₀]
    simp_rw [hconst, ← Finset.mul_sum]
  have hsum_triv : ∑ g : G, irreducibleCharacter k i₀ g⁻¹ = (Nat.card G : k) := by
    simp [hi₀, Finset.card_univ, ← Nat.card_eq_fintype_card]
  have hG : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [hy₀, mul_zero, hsum_triv] at h1
  have hsum1 : ∑ ν : Fin (Nat.card (ConjClasses G)), irreducibleCharacter k ν 1 * y ν = 0 :=
    (mul_eq_zero.mp h1.symm).resolve_right hG
  intro i
  have hi := horth i
  simp_rw [hconst, hsum1, zero_mul, Finset.sum_const_zero] at hi
  exact (mul_eq_zero.mp hi.symm).resolve_left hG

end CyclicInductionLinearSystem

section CyclicInductionSolvability

variable (G : Type*) [Group G] [Finite G]

omit [Finite G] in
private lemma eq_of_conjClasses_zpowers_one
    (j j₀ : Fin (Nat.card (ConjClasses (Subgroup.zpowers (1 : G))))) : j = j₀ := by
  have hsub : Subsingleton (ConjClasses (Subgroup.zpowers (1 : G))) :=
    ⟨fun a b ↦ by
      obtain ⟨⟨x, hx⟩, rfl⟩ := ConjClasses.mk_surjective a
      obtain ⟨⟨z, hz⟩, rfl⟩ := ConjClasses.mk_surjective b
      rw [Subgroup.mem_zpowers_iff] at hx hz
      rcases hx with ⟨m, rfl⟩; rcases hz with ⟨n, rfl⟩
      simp⟩
  have hcard1 : Nat.card (ConjClasses (Subgroup.zpowers (1 : G))) = 1 := Nat.card_unique
  exact Fin.ext (by omega)

private lemma indResMultiplicity_trivial_eq_zero {k : Type*} [Field k] [CharZero k]
    [IsAlgClosed k] (H : Subgroup G)
    {i₀ : Fin (Nat.card (ConjClasses G))} (hi₀ : irreducibleCharacter k i₀ = fun _ ↦ 1)
    {j₀ j : Fin (Nat.card (ConjClasses H))}
    (hj₀ : irreducibleCharacter (G := H) k j₀ = fun _ ↦ 1) (hj : j ≠ j₀) :
    Subgroup.indResMultiplicity k H j i₀ = 0 := by
  let _ : Fintype H := Fintype.ofFinite H
  have hcast : (Subgroup.indResMultiplicity k H j i₀ : k) = 0 := by
    rw [Subgroup.indResMultiplicity_cast_eq_charMultiplicity,
      Representation.charMultiplicity_eq_sum]
    have hsum : ∑ τ : H, irreducibleCharacter (G := G) k i₀ τ *
        irreducibleCharacter (G := H) k j τ⁻¹ =
        ∑ τ : H, irreducibleCharacter (G := H) k j₀ τ *
          irreducibleCharacter (G := H) k j τ⁻¹ := by
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [hi₀, hj₀]
    rw [hsum, Representation.sum_irreducibleCharacter_mul_inv,
      ite_eq_right (fun h ↦ absurd h.symm hj), mul_zero]
  exact Nat.cast_eq_zero.mp hcast

/-- Solvability over `ℚ` of Artin's cyclic-subgroup linear system: for any group `G`, any choice
of trivial simple character index `j₀(σ)` for each `σ : G`, and any nontrivial simple character
`χ^κ` (`κ ≠ i₀`), there exist rational weights `x_{σ, j} ∈ ℚ` (supported on `σ ≠ 1`, `j ≠ j₀(σ)`)
such that `∑_{σ ≠ 1} ∑_{j ≠ j₀(σ)} r_{j, ν}^{(σ)} x_{σ, j} = δ_{κ, ν}` for all `ν`. -/
theorem Representation.exists_rat_cyclic_indResMultiplicity_linear_comb
    {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {i₀ : Fin (Nat.card (ConjClasses G))} (hi₀ : irreducibleCharacter k i₀ = fun _ ↦ 1)
    (j₀ : ∀ σ : G, Fin (Nat.card (ConjClasses (Subgroup.zpowers σ))))
    (hj₀ : ∀ σ : G, irreducibleCharacter (G := Subgroup.zpowers σ) k (j₀ σ) = fun _ ↦ 1)
    {κ : Fin (Nat.card (ConjClasses G))} (hκ : κ ≠ i₀) :
    ∃ x : (Σ σ : {σ : G // σ ≠ 1},
        {j : Fin (Nat.card (ConjClasses (Subgroup.zpowers σ.1))) // j ≠ j₀ σ.1}) → ℚ,
      ∀ ν : Fin (Nat.card (ConjClasses G)),
        ∑ᶠ p, x p * (Subgroup.indResMultiplicity k (Subgroup.zpowers p.1.1) p.2.1 ν : ℚ) =
          if ν = κ then 1 else 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let P := Σ σ : {σ : G // σ ≠ 1},
    {j : Fin (Nat.card (ConjClasses (Subgroup.zpowers σ.1))) // j ≠ j₀ σ.1}
  let _ : Fintype P := inferInstance
  -- Step 1: Assemble the `ℚ`-linear map `φ` encoding the nontrivial rows (`ν ≠ i₀`).
  let φ : (P → ℚ) →ₗ[ℚ] ({ν : Fin (Nat.card (ConjClasses G)) // ν ≠ i₀} → ℚ) :=
    { toFun := fun x ν ↦ ∑ p : P, x p *
        (Subgroup.indResMultiplicity k (Subgroup.zpowers p.1.1) p.2.1 ν.1 : ℚ)
      map_add' := fun x y ↦ by
        ext ν
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext ν
        simp [mul_assoc, Finset.mul_sum] }
  -- Step 2: Show `φ` is surjective by duality and homogeneous uniqueness over `k`.
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, Submodule.eq_top_iff']
    intro v
    by_contra hv
    obtain ⟨g, hg_range, hgv⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv
      (Module.Projective.of_free)
    let y : Fin (Nat.card (ConjClasses G)) → ℚ := fun ν ↦
      if h : ν = i₀ then 0 else g (Pi.single ⟨ν, h⟩ 1)
    have hy₀ : (y i₀ : k) = 0 := by simp [y]
    have hy_all : ∀ (σ : G) (j₀' j : Fin (Nat.card (ConjClasses (Subgroup.zpowers σ)))),
        irreducibleCharacter (G := Subgroup.zpowers σ) k j₀' = (fun _ ↦ 1) →
        j ≠ j₀' →
        ∑ ν : Fin (Nat.card (ConjClasses G)),
          (Subgroup.indResMultiplicity k (Subgroup.zpowers σ) j ν : k) * (y ν : k) = 0 := by
      intro σ j₀' j hj₀' hj
      by_cases hσ : σ = 1
      · subst hσ
        exact absurd (eq_of_conjClasses_zpowers_one G j j₀') hj
      · have hj₀_eq : j₀' = j₀ σ :=
          irreducibleCharacter_injective k (hj₀'.trans (hj₀ σ).symm)
        have hj' : j ≠ j₀ σ := hj₀_eq ▸ hj
        let p : P := ⟨⟨σ, hσ⟩, ⟨j, hj'⟩⟩
        have hgp : g (φ (Pi.single p 1)) = 0 := by
          rw [← Submodule.mem_bot (R := ℚ), ← hgv]
          exact Submodule.mem_map_of_mem (LinearMap.mem_range_self φ _)
        have hsum_q : ∑ ν : Fin (Nat.card (ConjClasses G)),
            (Subgroup.indResMultiplicity k (Subgroup.zpowers σ) j ν : ℚ) * y ν = 0 := by
          have hdecomp : φ (Pi.single p 1) = ∑ ν : {ν : Fin (Nat.card (ConjClasses G)) // ν ≠ i₀},
              (Subgroup.indResMultiplicity k (Subgroup.zpowers σ) j ν.1 : ℚ) •
                Pi.single ν (1 : ℚ) := by
            ext ν
            simp [φ, p, Pi.single_apply, Finset.sum_apply]
          rw [hdecomp, map_sum] at hgp
          simp_rw [map_smul, smul_eq_mul] at hgp
          rw [← hgp]
          have hsplit : ∑ ν : Fin (Nat.card (ConjClasses G)),
              (Subgroup.indResMultiplicity k (Subgroup.zpowers σ) j ν : ℚ) * y ν =
              ∑ ν : {ν : Fin (Nat.card (ConjClasses G)) // ν ≠ i₀},
                (Subgroup.indResMultiplicity k (Subgroup.zpowers σ) j ν.1 : ℚ) * y ν.1 := by
            refine Finset.sum_bij_ne_zero
              (fun ν _ hnz ↦ ⟨ν, fun h ↦ hnz (by simp [h, y])⟩)
              (fun _ _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun ν _ hnz ↦ ⟨ν.1, Finset.mem_univ _, hnz, rfl⟩)
              (fun _ _ _ ↦ rfl)
          rw [hsplit]
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          simp [y, ν.2]
        exact_mod_cast hsum_q
    have hy_zero := Representation.eq_zero_of_cyclic_indResMultiplicity_mul_eq_zero
      hi₀ (fun ν ↦ (y ν : k)) hy₀ hy_all
    have hg_zero : g = 0 := by
      refine LinearMap.ext fun w ↦ ?_
      have hw : w = ∑ ν : {ν : Fin (Nat.card (ConjClasses G)) // ν ≠ i₀},
          w ν • Pi.single ν (1 : ℚ) := by
        ext μ
        simp [Pi.single_apply]
      conv_lhs => rw [hw, map_sum]
      rw [LinearMap.zero_apply]
      refine Finset.sum_eq_zero fun ν _ ↦ ?_
      rw [map_smul]
      have hyν : y ν.1 = 0 := by simpa using hy_zero ν.1
      have hgν : g (Pi.single ν (1 : ℚ)) = 0 := by simpa [y, ν.2] using hyν
      simp [hgν]
    exact hg_range (by simp [hg_zero])
  -- Step 3: Pick a preimage of the basis vector `e_κ`; the `ν = i₀` row vanishes automatically.
  obtain ⟨x, hx⟩ := hsurj (fun ν ↦ if ν.1 = κ then 1 else 0)
  refine ⟨x, fun ν ↦ ?_⟩
  rw [finsum_eq_sum_of_fintype]
  by_cases hν : ν = i₀
  · rw [hν, ite_eq_right (fun h ↦ absurd h.symm hκ)]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [indResMultiplicity_trivial_eq_zero G (Subgroup.zpowers p.1.1) hi₀ (hj₀ p.1.1) p.2.2]
    simp
  · exact congrFun hx ⟨ν, hν⟩

end CyclicInductionSolvability
