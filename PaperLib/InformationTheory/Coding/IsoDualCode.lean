/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.InformationTheory.Coding.CyclicCode
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

import TauCeti.InformationTheory.Coding.Duality

/-!
# Iso-Dual Codes, Dual-Containing Codes, Monomial Matrices, and Code Reversal

Algebraic and matrix-theoretic foundations for iso-dual and dual-containing linear codes over
commutative semirings and fields, building on `Submodule.euclideanDual`,
`TauCeti.IsMonomialEquivalent`, `TauCeti.LinearCode.IsGeneratorMatrix`,
`TauCeti.LinearCode.IsParityCheckMatrix`, and `TauCeti.cyclicCodeOfGenPoly`:

1. **Iso-dual and dual-containing submodules**: `Submodule.IsIsoDual` (codes monomially
   equivalent to their Euclidean dual), `Submodule.IsDualContaining` (codes containing their
   Euclidean dual), lattice characterizations, field dimension/cardinality laws, and invariance
   under monomial and permutation equivalences.
2. **Monomial matrices and systematic conjugation**: `Matrix.monomialMatrix`, multiplicative and
   inverse identities, right action on row spaces (`Matrix.generatedBy_mul_monomialMatrix`), the
   generator/parity-check iso-duality criterion
   `TauCeti.LinearCode.isIsoDual_of_mul_monomialMatrix`, and the systematic form criterion
   `TauCeti.LinearCode.isIsoDual_of_systematic_conj` for `[I | A]` when `Q * A = (-Aᵀ) * Q`.
3. **Polynomial reversal and reversed cyclic codes**: double reversal identities with
   trailing-degree factors, degree and involutivity criteria (`p.eval 0 ≠ 0`), divisibility under
   reversal, coordinate reversal `Coding.reverseCode`, polynomial reflection identity
   `Coding.codewordToPoly_comp_rev`, and generator polynomial reversal
   `Coding.reverseCode_cyclicCodeOfGenPoly`.
4. **Concrete `[Nontrivial]` witnesses over `ZMod 2`**: strictly iso-dual (non-self-dual) binary
   codes (including a length-4 systematic witness via
   `TauCeti.LinearCode.isIsoDual_of_systematic_conj`), odd-length and half-dimension non-iso-dual
   binary codes, strictly dual-containing and non-dual-containing binary parity-check codes, and
   binary code reversal witnesses.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Submodule.IsIsoDual`: linear codes `C ≤ (ι → R)` monomially equivalent to `euclideanDual C`.
* `Submodule.IsDualContaining`: linear codes `C ≤ (ι → R)` satisfying `euclideanDual C ≤ C`.
* `Matrix.monomialMatrix`: the `ι × κ` monomial matrix attached to `u : ι → Rˣ` and `e : ι ≃ κ`.
* `Coding.reverseCode`: the coordinate-reversed linear code along `Fin.revPerm`.

## Main results

* `Submodule.IsSelfDual.isIsoDual`, `Submodule.IsIsoDual.two_mul_finrank_eq_card`,
  `Submodule.IsIsoDual.natCard_eq`, `TauCeti.IsMonomialEquivalent.isIsoDual_iff`,
  `TauCeti.IsPermutationEquivalent.isIsoDual_iff`, `Submodule.isSelfDual_map_monomialEquiv`,
  `Submodule.isSelfDual_map_signedEquiv`: iso-duality laws, half-rate dimension and cardinality
  identities, and equivalence invariance.
* `Submodule.isDualContaining_iff_euclideanDual_isSelfOrthogonal`,
  `Submodule.IsDualContaining.card_le_two_mul_finrank`,
  `Submodule.isSelfDual_iff_isDualContaining_and_two_mul_finrank_eq`,
  `TauCeti.IsPermutationEquivalent.isDualContaining_iff`: duality with self-orthogonality,
  dimension bounds, and permutation invariance of dual-containment.
* `Matrix.monomialMatrix_mul_monomialMatrix_inv`, `Matrix.vecMul_monomialMatrix`,
  `Matrix.generatedBy_mul_monomialMatrix`, `TauCeti.LinearCode.isIsoDual_of_mul_monomialMatrix`,
  `TauCeti.LinearCode.isIsoDual_of_systematic_conj`: monomial-matrix algebra and matrix criteria
  for iso-duality.
* `Polynomial.reverse_reverse_mul_X_pow_natTrailingDegree`, `Polynomial.natDegree_reverse_eq_iff`,
  `Polynomial.reverse_reverse_eq_iff_eval_zero_ne_zero`, `Polynomial.reverse_mul_eq_iff`,
  `Polynomial.reverse_dvd_iff_of_eval_zero_ne_zero`, `Polynomial.dvd_reverse_of_dvd`: polynomial
  reversal identities and divisibility equivalences.
* `Coding.codewordToPoly_comp_rev`, `Coding.reverseCode_cyclicCodeOfGenPoly`,
  `Coding.reverseCode_cyclicCodeOfGenPoly'`, `Coding.isIsoDual_cyclicCodeOfGenPoly_of_mul_eq`:
  coordinate reversal of cyclic codes and reciprocal iso-duality criterion.

## References

* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, Cambridge, 2003, ISBN 978-0-521-78280-7.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, `doi:10.1016/s0924-6509(08)x7030-8`.

## Tags

coding theory, iso-dual code, dual-containing code, monomial matrix, cyclic code
-/

public section

open Polynomial
open scoped Matrix

/-! ### Iso-dual and dual-containing submodules -/

namespace Submodule

section CommSemiring

variable {R ι : Type*} [CommSemiring R] [Fintype ι]

/-- A linear code `C ≤ (ι → R)` is **iso-dual** when it is monomially equivalent to its
Euclidean dual `euclideanDual C`. -/
@[expose]
def IsIsoDual (C : Submodule R (ι → R)) : Prop :=
  TauCeti.IsMonomialEquivalent C (euclideanDual C)

/-- Definitional characterization of `Submodule.IsIsoDual`. -/
theorem isIsoDual_def (C : Submodule R (ι → R)) :
    IsIsoDual C ↔ TauCeti.IsMonomialEquivalent C (euclideanDual C) := Iff.rfl

/-- Unfolding `Submodule.IsIsoDual` to the existence of a monomial transformation mapping `C` onto
`euclideanDual C`. -/
theorem isIsoDual_iff (C : Submodule R (ι → R)) :
    IsIsoDual C ↔ ∃ (u : ι → Rˣ) (e : Equiv.Perm ι),
      C.map (TauCeti.monomialEquiv u e : (ι → R) →ₗ[R] (ι → R)) = euclideanDual C :=
  TauCeti.isMonomialEquivalent_iff

/-- Every self-dual code is iso-dual. -/
theorem IsSelfDual.isIsoDual {C : Submodule R (ι → R)} (hC : IsSelfDual C) : IsIsoDual C := by
  rw [isIsoDual_def, hC.euclideanDual_eq]

/-- When `1` is the only unit of `R`, iso-duality coincides with permutation equivalence to the
Euclidean dual. -/
theorem isIsoDual_iff_isPermutationEquivalent [Subsingleton Rˣ] (C : Submodule R (ι → R)) :
    IsIsoDual C ↔ TauCeti.IsPermutationEquivalent C (euclideanDual C) :=
  TauCeti.isMonomialEquivalent_iff_isPermutationEquivalent

/-- A linear code `C ≤ (ι → R)` is **dual-containing** when it contains its Euclidean dual
`euclideanDual C ≤ C`. -/
@[expose]
def IsDualContaining (C : Submodule R (ι → R)) : Prop :=
  euclideanDual C ≤ C

/-- Definitional characterization of `Submodule.IsDualContaining`. -/
theorem isDualContaining_def (C : Submodule R (ι → R)) :
    IsDualContaining C ↔ euclideanDual C ≤ C := Iff.rfl

/-- Pointwise characterization of `Submodule.IsDualContaining`: every word orthogonal to `C`
belongs to `C`. -/
theorem isDualContaining_iff (C : Submodule R (ι → R)) :
    IsDualContaining C ↔ ∀ y : ι → R, (∀ x ∈ C, x ⬝ᵥ y = 0) → y ∈ C := by
  rw [isDualContaining_def, IsConcreteLE.le_iff]
  simp only [mem_euclideanDual]

/-- Every self-dual code is dual-containing. -/
theorem IsSelfDual.isDualContaining {C : Submodule R (ι → R)} (hC : IsSelfDual C) :
    IsDualContaining C :=
  (isSelfDual_iff.mp hC).ge

/-- A code is self-dual if and only if it is both self-orthogonal and dual-containing. -/
theorem isSelfDual_iff_isSelfOrthogonal_and_isDualContaining (C : Submodule R (ι → R)) :
    IsSelfDual C ↔ IsSelfOrthogonal C ∧ IsDualContaining C := by
  rw [isSelfDual_iff, isSelfOrthogonal_iff_le, isDualContaining_def, le_antisymm_iff]

/-- Dual-containment passes to supercodes. -/
theorem IsDualContaining.mono {C D : Submodule R (ι → R)} (hC : IsDualContaining C)
    (hCD : C ≤ D) : IsDualContaining D := by
  rw [isDualContaining_def] at hC ⊢
  exact (euclideanDual_antitone hCD).trans (hC.trans hCD)

/-- The full word space `⊤` is dual-containing. -/
@[simp]
theorem isDualContaining_top : IsDualContaining (⊤ : Submodule R (ι → R)) := le_top

/-- Over an empty coordinate index type, the zero code `⊥` is dual-containing. -/
theorem isDualContaining_bot_of_isEmpty [IsEmpty ι] :
    IsDualContaining (⊥ : Submodule R (ι → R)) := by
  rw [isDualContaining_def, euclideanDual_bot_eq_top, top_le_iff]
  exact Subsingleton.elim _ _

/-- Over a nontrivial commutative semiring, the zero code `⊥` is dual-containing if and only if
the coordinate index type is empty. -/
@[simp]
theorem isDualContaining_bot_iff [Nontrivial R] :
    IsDualContaining (⊥ : Submodule R (ι → R)) ↔ IsEmpty ι := by
  rw [isDualContaining_def, euclideanDual_bot_eq_top, top_le_iff]
  constructor
  · intro htop
    by_contra hne
    rw [not_isEmpty_iff] at hne
    obtain ⟨i⟩ := hne
    have h1 : (fun _ : ι ↦ (1 : R)) ∈ (⊥ : Submodule R (ι → R)) := htop ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at h1
    exact one_ne_zero (congrFun h1 i)
  · intro _
    exact Subsingleton.elim _ _

end CommSemiring

section Field

variable {K ι : Type*} [Field K] [Fintype ι]

/-- Over a field, the Euclidean dual of `C` is iso-dual if and only if `C` is iso-dual. -/
theorem isIsoDual_euclideanDual_iff {C : Submodule K (ι → K)} :
    IsIsoDual (euclideanDual C) ↔ IsIsoDual C := by
  rw [isIsoDual_def, isIsoDual_def, euclideanDual_euclideanDual]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- Over a field, the Euclidean dual of an iso-dual code is iso-dual. -/
theorem IsIsoDual.euclideanDual {C : Submodule K (ι → K)} (hC : IsIsoDual C) :
    IsIsoDual (euclideanDual C) :=
  isIsoDual_euclideanDual_iff.mpr hC

/-- Over a field, an iso-dual code has dimension equal to half its length. -/
theorem IsIsoDual.two_mul_finrank_eq_card {C : Submodule K (ι → K)} (hC : IsIsoDual C) :
    2 * Module.finrank K C = Fintype.card ι := by
  have hdim := finrank_add_finrank_euclideanDual C
  rw [← hC.finrank_eq] at hdim
  omega

/-- Over a finite field, an iso-dual code of length `n` has `q^(n/2)` codewords. -/
theorem IsIsoDual.natCard_eq {C : Submodule K (ι → K)} (hC : IsIsoDual C) :
    Nat.card C = Nat.card K ^ (Fintype.card ι / 2) := by
  rw [Module.natCard_eq_pow_finrank (K := K), ← hC.two_mul_finrank_eq_card,
    Nat.mul_div_cancel_left _ two_pos]

/-- Over a field, `C` is dual-containing if and only if `euclideanDual C` is self-orthogonal. -/
theorem isDualContaining_iff_euclideanDual_isSelfOrthogonal (C : Submodule K (ι → K)) :
    IsDualContaining C ↔ (euclideanDual C).IsSelfOrthogonal := by
  rw [isDualContaining_def, isSelfOrthogonal_iff_le, euclideanDual_euclideanDual]

/-- Over a field, `C` is self-orthogonal if and only if `euclideanDual C` is dual-containing. -/
theorem isSelfOrthogonal_iff_euclideanDual_isDualContaining (C : Submodule K (ι → K)) :
    IsSelfOrthogonal C ↔ IsDualContaining (euclideanDual C) := by
  rw [isDualContaining_def, isSelfOrthogonal_iff_le, euclideanDual_euclideanDual]

/-- Over a field, a dual-containing code has dimension at least half the ambient length. -/
theorem IsDualContaining.card_le_two_mul_finrank {C : Submodule K (ι → K)}
    (hC : IsDualContaining C) : Fintype.card ι ≤ 2 * Module.finrank K C := by
  have hso :=
    ((isDualContaining_iff_euclideanDual_isSelfOrthogonal C).mp hC).two_mul_finrank_le_card
  have hsum := finrank_add_finrank_euclideanDual C
  omega

/-- Over a field, a dual-containing code of half the ambient dimension is self-dual. -/
theorem IsDualContaining.isSelfDual_of_two_mul_finrank_le {C : Submodule K (ι → K)}
    (hC : IsDualContaining C) (hdim : 2 * Module.finrank K C ≤ Fintype.card ι) :
    IsSelfDual C := by
  rw [isDualContaining_def] at hC
  rw [isSelfDual_iff]
  have hsum := finrank_add_finrank_euclideanDual C
  exact (Submodule.eq_of_le_of_finrank_le hC (by omega)).symm

/-- Over a field, a code is self-dual if and only if it is dual-containing and has half the
ambient dimension. -/
theorem isSelfDual_iff_isDualContaining_and_two_mul_finrank_eq {C : Submodule K (ι → K)} :
    IsSelfDual C ↔ IsDualContaining C ∧ 2 * Module.finrank K C = Fintype.card ι :=
  ⟨fun hC ↦ ⟨hC.isDualContaining, hC.two_mul_finrank_eq_card⟩,
   fun ⟨hC, hdim⟩ ↦ hC.isSelfDual_of_two_mul_finrank_le hdim.le⟩

end Field

end Submodule

/-! ### Monomial equivalence invariance of iso-duality and dual-containment -/

namespace TauCeti.IsMonomialEquivalent

/-- Monomially equivalent codes are simultaneously iso-dual or not iso-dual. -/
theorem isIsoDual_iff {R ι κ : Type*} [CommSemiring R] [Fintype ι] [Fintype κ]
    {C : Submodule R (ι → R)} {D : Submodule R (κ → R)}
    (h : TauCeti.IsMonomialEquivalent C D) : C.IsIsoDual ↔ D.IsIsoDual :=
  ⟨fun hC ↦ (h.symm.trans hC).trans h.euclideanDual,
   fun hD ↦ (h.trans hD).trans h.symm.euclideanDual⟩

end TauCeti.IsMonomialEquivalent

namespace TauCeti.IsPermutationEquivalent

variable {R ι κ : Type*} [CommSemiring R] [Fintype ι] [Fintype κ]

/-- Permutation-equivalent codes are simultaneously iso-dual or not iso-dual. -/
theorem isIsoDual_iff {C : Submodule R (ι → R)} {D : Submodule R (κ → R)}
    (h : TauCeti.IsPermutationEquivalent C D) : C.IsIsoDual ↔ D.IsIsoDual :=
  h.isMonomialEquivalent.isIsoDual_iff

/-- Permutation equivalence preserves dual-containment. -/
theorem isDualContaining_iff {C : Submodule R (ι → R)} {D : Submodule R (κ → R)}
    (h : TauCeti.IsPermutationEquivalent C D) : C.IsDualContaining ↔ D.IsDualContaining := by
  obtain ⟨e, rfl⟩ := TauCeti.isPermutationEquivalent_iff.mp h
  have hdual := TauCeti.euclideanDual_map_monomialEquiv (1 : ι → Rˣ) e C
  rw [inv_one, TauCeti.monomialEquiv_one] at hdual
  rw [Submodule.isDualContaining_def, Submodule.isDualContaining_def, hdual,
    Submodule.map_le_map_iff_of_injective (LinearEquiv.funCongrLeft R R e.symm).injective]

end TauCeti.IsPermutationEquivalent

namespace Submodule

section DotProductPreservingSelfDual

/-- A monomial transformation whose coordinate units square to `1` preserves self-duality. -/
theorem isSelfDual_map_monomialEquiv {R ι κ : Type*} [CommSemiring R] [Fintype ι] [Fintype κ]
    {C : Submodule R (ι → R)} (u : ι → Rˣ) (e : ι ≃ κ) (hu : ∀ i, (u i : R) ^ 2 = 1) :
    (C.map (TauCeti.monomialEquiv u e : (ι → R) →ₗ[R] (κ → R))).IsSelfDual ↔ C.IsSelfDual := by
  have huinv : u⁻¹ = u := by
    funext i
    rw [Pi.inv_apply, inv_eq_iff_mul_eq_one]
    exact Units.ext (by simp [← sq, hu i])
  have hdual := TauCeti.euclideanDual_map_monomialEquiv u e C
  rw [huinv] at hdual
  rw [Submodule.isSelfDual_iff, Submodule.isSelfDual_iff, hdual,
    (Submodule.map_injective_of_injective (TauCeti.monomialEquiv u e).injective).eq_iff]

/-- Signed coordinate transformations preserve self-duality over any commutative ring. -/
theorem isSelfDual_map_signedEquiv {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]
    {C : Submodule R (ι → R)} (u : ι → ℤˣ) (e : ι ≃ κ) :
    (C.map (TauCeti.signedEquiv (R := R) u e : (ι → R) →ₗ[R] (κ → R))).IsSelfDual ↔
      C.IsSelfDual := by
  have hsg : TauCeti.signedEquiv (R := R) u e =
      TauCeti.monomialEquiv (fun i ↦ Units.map (Int.castRingHom R) (u i)) e :=
    (TauCeti.monomialEquiv_eq_signedEquiv_of_intUnits _ e u fun _ ↦ rfl).symm
  rw [hsg]
  refine isSelfDual_map_monomialEquiv _ e fun i ↦ ?_
  obtain h | h := Int.units_eq_one_or (u i) <;> simp [h]

end DotProductPreservingSelfDual

end Submodule

/-! ### Monomial matrices and matrix criteria for iso-duality -/

namespace Matrix

section MonomialMatrix

/-- The `ι × κ` monomial matrix attached to units `u : ι → Rˣ` and an equivalence `e : ι ≃ κ`,
having entry `u i` at `(i, e i)` and `0` elsewhere. -/
@[expose]
def monomialMatrix {R ι κ : Type*} [MonoidWithZero R] [DecidableEq κ]
    (u : ι → Rˣ) (e : ι ≃ κ) : Matrix ι κ R :=
  Matrix.of fun i j ↦ if e i = j then (u i : R) else 0

/-- Definitional unfolding of `Matrix.monomialMatrix`. -/
theorem monomialMatrix_def {R ι κ : Type*} [MonoidWithZero R] [DecidableEq κ]
    (u : ι → Rˣ) (e : ι ≃ κ) :
    monomialMatrix u e = Matrix.of fun i j ↦ if e i = j then (u i : R) else 0 := rfl

/-- Entrywise evaluation of `Matrix.monomialMatrix`. -/
@[simp, grind =]
theorem monomialMatrix_apply {R ι κ : Type*} [MonoidWithZero R] [DecidableEq κ]
    (u : ι → Rˣ) (e : ι ≃ κ) (i : ι) (j : κ) :
    monomialMatrix u e i j = if e i = j then (u i : R) else 0 := rfl

/-- The monomial matrix of trivial units and the identity equivalence is the identity matrix. -/
@[simp]
theorem monomialMatrix_one_refl {R ι : Type*} [MonoidWithZero R] [DecidableEq ι] :
    monomialMatrix (fun _ : ι ↦ (1 : Rˣ)) (Equiv.refl ι) = (1 : Matrix ι ι R) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- Multiplication of monomial matrices corresponds to composition of monomial maps. -/
@[simp]
theorem monomialMatrix_mul_monomialMatrix {R ι κ μ : Type*} [Semiring R] [Fintype κ]
    [DecidableEq κ] [DecidableEq μ]
    (u : ι → Rˣ) (e : ι ≃ κ) (v : κ → Rˣ) (f : κ ≃ μ) :
    monomialMatrix u e * monomialMatrix v f =
      monomialMatrix (fun i ↦ u i * v (e i)) (e.trans f) := by
  ext i k
  rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
  · by_cases hik : f (e i) = k <;> simp [hik]
  · intro j _ hj; simp [Ne.symm hj]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Right inverse identity for `Matrix.monomialMatrix`. -/
theorem monomialMatrix_mul_monomialMatrix_inv {R ι κ : Type*} [Semiring R] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (u : ι → Rˣ) (e : ι ≃ κ) :
    monomialMatrix u e * monomialMatrix (fun j ↦ (u (e.symm j))⁻¹) e.symm = 1 := by
  rw [monomialMatrix_mul_monomialMatrix]
  have hu : (fun i ↦ u i * (u (e.symm (e i)))⁻¹) = fun _ ↦ 1 := by ext i; simp
  rw [hu, e.self_trans_symm, monomialMatrix_one_refl]

/-- Left inverse identity for `Matrix.monomialMatrix`. -/
theorem monomialMatrix_inv_mul_monomialMatrix {R ι κ : Type*} [Semiring R] [Fintype ι]
    [DecidableEq ι] [DecidableEq κ] (u : ι → Rˣ) (e : ι ≃ κ) :
    monomialMatrix (fun j ↦ (u (e.symm j))⁻¹) e.symm * monomialMatrix u e = 1 := by
  rw [monomialMatrix_mul_monomialMatrix]
  have hu : (fun j ↦ (u (e.symm j))⁻¹ * u (e.symm j)) = fun _ ↦ 1 := by ext j; simp
  rw [hu, e.symm_trans_self, monomialMatrix_one_refl]

/-- Every square monomial matrix is a unit in the matrix ring. -/
theorem isUnit_monomialMatrix {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
    (u : ι → Rˣ) (e : Equiv.Perm ι) :
    IsUnit (monomialMatrix u e) :=
  ⟨⟨monomialMatrix u e, monomialMatrix (fun j ↦ (u (e.symm j))⁻¹) e.symm,
    monomialMatrix_mul_monomialMatrix_inv u e,
    monomialMatrix_inv_mul_monomialMatrix u e⟩, rfl⟩

/-- Entrywise action of right multiplication by `monomialMatrix u e` on a row vector. -/
theorem vecMul_monomialMatrix_apply {R ι κ : Type*} [Semiring R] [Fintype ι] [DecidableEq κ]
    (u : ι → Rˣ) (e : ι ≃ κ) (v : ι → R) (j : κ) :
    (v ᵥ* monomialMatrix u e) j = v (e.symm j) * (u (e.symm j) : R) := by
  rw [Matrix.vecMul_eq_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monomialMatrix_apply]
  rw [Finset.sum_eq_single (e.symm j)]
  · simp
  · intro i _ hi
    have hne : e i ≠ j := fun h ↦ hi (e.injective (h.trans (e.apply_symm_apply j).symm))
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Over a commutative semiring, right multiplication by `monomialMatrix u e` equals
`TauCeti.monomialEquiv u e`. -/
@[simp]
theorem vecMul_monomialMatrix {R ι κ : Type*} [CommSemiring R] [Fintype ι] [DecidableEq κ]
    (u : ι → Rˣ) (e : ι ≃ κ) (v : ι → R) :
    v ᵥ* monomialMatrix u e = TauCeti.monomialEquiv u e v := by
  ext j
  rw [vecMul_monomialMatrix_apply, TauCeti.monomialEquiv_apply, mul_comm]

/-- Right multiplication of a generator matrix `G` by `monomialMatrix u e` maps `G.generatedBy`
along `TauCeti.monomialEquiv u e`. -/
@[simp]
theorem generatedBy_mul_monomialMatrix {F ι κ ρ : Type*} [Field F] [Fintype ρ] [Fintype ι]
    [DecidableEq κ] (G : Matrix ρ ι F) (u : ι → Fˣ) (e : ι ≃ κ) :
    (G * monomialMatrix u e).generatedBy =
      G.generatedBy.map (TauCeti.monomialEquiv u e : (ι → F) →ₗ[F] (κ → F)) := by
  ext x
  rw [Submodule.mem_map_equiv, mem_generatedBy_iff, mem_generatedBy_iff]
  refine exists_congr fun a ↦ ?_
  rw [← Matrix.vecMul_vecMul, vecMul_monomialMatrix]
  exact (LinearEquiv.eq_symm_apply (TauCeti.monomialEquiv u e)).symm

end MonomialMatrix

end Matrix

namespace TauCeti.LinearCode

section MatrixCriteria

/-- **Generator/parity-check iso-duality criterion**: if `G` is a generator matrix and `H` is a
parity-check matrix for `C`, `S` is invertible, and `S * (G * monomialMatrix u e) = H`, then `C`
is iso-dual. -/
theorem isIsoDual_of_mul_monomialMatrix {F ι ρ : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    [Fintype ρ] [DecidableEq ρ] {C : TauCeti.LinearCode F ι} {G H : Matrix ρ ι F}
    (hG : C.IsGeneratorMatrix G) (hH : C.IsParityCheckMatrix H)
    {S : Matrix ρ ρ F} (hS : IsUnit S) {u : ι → Fˣ} {e : Equiv.Perm ι}
    (hEq : S * (G * Matrix.monomialMatrix u e) = H) :
    C.IsIsoDual := by
  rw [Submodule.isIsoDual_def, TauCeti.isMonomialEquivalent_iff]
  refine ⟨u, e, ?_⟩
  have hG' : G.generatedBy = C := (isGeneratorMatrix_def C G).mp hG
  have hH' : H.generatedBy = C.euclideanDual :=
    (isGeneratorMatrix_def C.euclideanDual H).mp
      (isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual.mp hH)
  nth_rw 1 [← hG']
  rw [← Matrix.generatedBy_mul_monomialMatrix G u e,
    ← Matrix.generatedBy_mul_eq_of_isUnit S (G * Matrix.monomialMatrix u e) hS, hEq, hH']

private lemma monomialMatrix_submatrix_equiv {R ι κ : Type*} [MonoidWithZero R] [DecidableEq ι]
    [DecidableEq κ] (u₀ : κ → Rˣ) (π₀ : Equiv.Perm κ) (e : ι ≃ κ) :
    (Matrix.monomialMatrix u₀ π₀).submatrix e e =
      Matrix.monomialMatrix (u₀ ∘ e) (e.trans (π₀.trans e.symm)) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.monomialMatrix_apply, Function.comp_apply,
    Equiv.trans_apply]
  congr 1
  exact propext (e.symm_apply_eq).symm

private lemma submatrix_id_mul_submatrix_equiv {R ρ ι κ : Type*} [Semiring R] [Fintype ι]
    [Fintype κ] (G₀ : Matrix ρ κ R) (M₀ : Matrix κ κ R) (e : ι ≃ κ) :
    (G₀.submatrix id e) * (M₀.submatrix e e) = (G₀ * M₀).submatrix id e := by
  ext r j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  exact e.sum_comp fun k ↦ G₀ r k * M₀ k (e j)

/-- **Systematic conjugation criterion for iso-duality**: if `C : LinearCode F (Fin (m + m))` has
systematic generator matrix `G = (Matrix.fromCols 1 A).submatrix id finSumFinEquiv.symm` and
`Q = Matrix.monomialMatrix u π` satisfies `Q * A = (-Aᵀ) * Q`, then `C` is iso-dual. -/
theorem isIsoDual_of_systematic_conj {F : Type*} [Field F] {m : ℕ}
    {C : TauCeti.LinearCode F (Fin (m + m))} {A : Matrix (Fin m) (Fin m) F}
    (hG : C.IsGeneratorMatrix
      ((Matrix.fromCols (1 : Matrix (Fin m) (Fin m) F) A).submatrix id finSumFinEquiv.symm))
    {u : Fin m → Fˣ} {π : Equiv.Perm (Fin m)}
    (hQ : Matrix.monomialMatrix u π * A = (-Aᵀ) * Matrix.monomialMatrix u π) :
    C.IsIsoDual := by
  let e : Fin (m + m) ≃ Fin m ⊕ Fin m := finSumFinEquiv.symm
  let G₀ : Matrix (Fin m) (Fin m ⊕ Fin m) F :=
    Matrix.fromCols (1 : Matrix (Fin m) (Fin m) F) A
  let H₀ : Matrix (Fin m) (Fin m ⊕ Fin m) F :=
    Matrix.fromCols (-Aᵀ) (1 : Matrix (Fin m) (Fin m) F)
  let G : Matrix (Fin m) (Fin (m + m)) F := G₀.submatrix id e
  let H : Matrix (Fin m) (Fin (m + m)) F := H₀.submatrix id e
  have hH : C.IsParityCheckMatrix H := by
    rw [isParityCheckMatrix_def,
      ← Matrix.generatedBy_one_fromCols_eq_checkedBy_fromCols_neg_transpose_one_submatrix A e]
    exact (isGeneratorMatrix_def C G).mp hG
  let Q : Matrix (Fin m) (Fin m) F := Matrix.monomialMatrix u π
  let uInv : Fin m → Fˣ := fun j ↦ (u (π.symm j))⁻¹
  let QInv : Matrix (Fin m) (Fin m) F := Matrix.monomialMatrix uInv π.symm
  have hQQInv : Q * QInv = 1 := Matrix.monomialMatrix_mul_monomialMatrix_inv u π
  let uSum : Fin m ⊕ Fin m → Fˣ := Sum.elim uInv uInv
  let πSum : Equiv.Perm (Fin m ⊕ Fin m) :=
    { toFun := Sum.elim (fun a ↦ Sum.inr (π.symm a)) (fun a ↦ Sum.inl (π.symm a))
      invFun := Sum.elim (fun b ↦ Sum.inr (π b)) (fun b ↦ Sum.inl (π b))
      left_inv := fun x ↦ by rcases x with a | a <;> simp
      right_inv := fun y ↦ by rcases y with b | b <;> simp }
  let M₀ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F := Matrix.monomialMatrix uSum πSum
  have hBlock : Q * (G₀ * M₀) = H₀ := by
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Fintype.sum_sum_type]
    rcases j with b | b
    · simp_rw [show ∀ r, (∑ a : Fin m, G₀ r (Sum.inl a) * M₀ (Sum.inl a) (Sum.inl b)) +
          (∑ a : Fin m, G₀ r (Sum.inr a) * M₀ (Sum.inr a) (Sum.inl b)) = (A * QInv) r b from
        fun r ↦ by simp [M₀, πSum, uSum, QInv, G₀, Matrix.mul_apply]]
      change (Q * (A * QInv)) i b = (-Aᵀ) i b
      rw [← Matrix.mul_assoc, hQ, Matrix.mul_assoc, hQQInv, Matrix.mul_one]
    · simp_rw [show ∀ r, (∑ a : Fin m, G₀ r (Sum.inl a) * M₀ (Sum.inl a) (Sum.inr b)) +
          (∑ a : Fin m, G₀ r (Sum.inr a) * M₀ (Sum.inr a) (Sum.inr b)) =
          ((1 : Matrix (Fin m) (Fin m) F) * QInv) r b from
        fun r ↦ by simp [M₀, πSum, uSum, QInv, G₀, Matrix.mul_apply]]
      change (Q * ((1 : Matrix (Fin m) (Fin m) F) * QInv)) i b =
        (1 : Matrix (Fin m) (Fin m) F) i b
      rw [Matrix.one_mul, hQQInv]
  have hEq : Q * (G * Matrix.monomialMatrix (uSum ∘ e) (e.trans (πSum.trans e.symm))) = H := by
    rw [← monomialMatrix_submatrix_equiv uSum πSum e, submatrix_id_mul_submatrix_equiv G₀ M₀ e]
    ext i j
    have h1 : (Q * ((G₀ * M₀).submatrix id e)) i j = (Q * (G₀ * M₀)) i (e j) := by
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    rw [h1, hBlock]; rfl
  exact isIsoDual_of_mul_monomialMatrix hG hH (Matrix.isUnit_monomialMatrix u π) hEq

end MatrixCriteria

end TauCeti.LinearCode

/-! ### Polynomial reversal divisibility and identity lemmas -/

namespace Polynomial

section ReversalIdentities

/-- For any polynomial `p : R[X]` over a semiring `R`,
`p.reverse.reverse * X ^ p.natTrailingDegree = p`. -/
@[simp]
theorem reverse_reverse_mul_X_pow_natTrailingDegree {R : Type*} [Semiring R] (p : R[X]) :
    p.reverse.reverse * X ^ p.natTrailingDegree = p := by
  by_cases hp0 : p = 0
  · simp [hp0]
  have hk_le : p.natTrailingDegree ≤ p.natDegree := p.natTrailingDegree_le_natDegree
  ext m
  rw [coeff_mul_X_pow']
  split_ifs with hkm
  · rw [coeff_reverse, coeff_reverse, reverse_natDegree]
    by_cases hm_deg : m ≤ p.natDegree
    · rw [revAt_le (Nat.sub_le_sub_right hm_deg _),
        show p.natDegree - p.natTrailingDegree - (m - p.natTrailingDegree) =
          p.natDegree - m by omega,
        revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hm_deg]
    · have hm_gt : p.natDegree < m := Nat.lt_of_not_ge hm_deg
      have hmk_gt : p.natDegree - p.natTrailingDegree < m - p.natTrailingDegree := by omega
      rw [revAt_eq_self_of_lt hmk_gt, coeff_eq_zero_of_natDegree_lt hm_gt]
      by_cases hmk_deg : m - p.natTrailingDegree ≤ p.natDegree
      · rw [revAt_le hmk_deg]
        exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)
      · rw [revAt_eq_self_of_lt (Nat.lt_of_not_ge hmk_deg)]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
  · exact (coeff_eq_zero_of_lt_natTrailingDegree (Nat.lt_of_not_ge hkm)).symm

/-- Triple reversal of any polynomial equals its single reversal. -/
@[simp]
theorem reverse_reverse_reverse {R : Type*} [Semiring R] (p : R[X]) :
    p.reverse.reverse.reverse = p.reverse := by
  simpa [natTrailingDegree_reverse] using
    reverse_reverse_mul_X_pow_natTrailingDegree p.reverse

/-- For a nonzero polynomial `p : R[X]`, `p.reverse.natDegree = p.natDegree` if and only if
`p.eval 0 ≠ 0`. -/
theorem natDegree_reverse_eq_iff {R : Type*} [Semiring R] {p : R[X]} (hp : p ≠ 0) :
    p.reverse.natDegree = p.natDegree ↔ p.eval 0 ≠ 0 := by
  rw [reverse_natDegree, ← coeff_zero_eq_eval_zero]
  have hk_le : p.natTrailingDegree ≤ p.natDegree := p.natTrailingDegree_le_natDegree
  constructor
  · intro hdeg
    exact (natTrailingDegree_eq_zero.mp (by omega)).resolve_left hp
  · intro hc0
    rw [natTrailingDegree_eq_zero.mpr (Or.inr hc0), Nat.sub_zero]

/-- For a nonzero polynomial `p : R[X]`, `p.reverse.reverse = p` if and only if `p.eval 0 ≠ 0`. -/
theorem reverse_reverse_eq_iff_eval_zero_ne_zero {R : Type*} [Semiring R] {p : R[X]}
    (hp : p ≠ 0) :
    p.reverse.reverse = p ↔ p.eval 0 ≠ 0 := by
  constructor
  · intro hrev
    have hev : p.eval 0 = p.reverse.leadingCoeff := by
      rw [← coeff_zero_eq_eval_zero]
      nth_rw 1 [← hrev]
      rw [coeff_zero_reverse]
    rw [hev]
    exact leadingCoeff_ne_zero.mpr (reverse_eq_zero.not.mpr hp)
  · intro hp0
    have hc0 : p.coeff 0 ≠ 0 := by rwa [coeff_zero_eq_eval_zero]
    have hid := reverse_reverse_mul_X_pow_natTrailingDegree p
    rwa [natTrailingDegree_eq_zero.mpr (Or.inr hc0), pow_zero, mul_one] at hid

/-- If `p.eval 0 ≠ 0`, then `p.reverse.reverse = p`. -/
theorem reverse_reverse_of_eval_zero_ne_zero {R : Type*} [Semiring R] {p : R[X]}
    (hp : p.eval 0 ≠ 0) : p.reverse.reverse = p :=
  (reverse_reverse_eq_iff_eval_zero_ne_zero fun h0 ↦ hp (by simp [h0])).mpr hp

/-- Over a domain, if `f.eval 0 ≠ 0` and `g.eval 0 ≠ 0`, then
`f * g = h.reverse.reverse ↔ f.reverse * g.reverse = h.reverse`. -/
theorem reverse_mul_eq_iff_reverse_reverse {R : Type*} [Semiring R] [NoZeroDivisors R]
    {f g h : R[X]} (hf : f.eval 0 ≠ 0) (hg : g.eval 0 ≠ 0) :
    f * g = h.reverse.reverse ↔ f.reverse * g.reverse = h.reverse := by
  constructor
  · intro hfg
    calc
      f.reverse * g.reverse = (f * g).reverse := (reverse_mul_of_domain f g).symm
      _ = h.reverse.reverse.reverse := by rw [hfg]
      _ = h.reverse := reverse_reverse_reverse h
  · intro hrev
    calc
      f * g = f.reverse.reverse * g.reverse.reverse := by
        rw [reverse_reverse_of_eval_zero_ne_zero hf, reverse_reverse_of_eval_zero_ne_zero hg]
      _ = (f.reverse * g.reverse).reverse := (reverse_mul_of_domain f.reverse g.reverse).symm
      _ = h.reverse.reverse := by rw [hrev]

/-- Over a domain, if `f.eval 0 ≠ 0`, `g.eval 0 ≠ 0`, and `h.eval 0 ≠ 0`, then
`f * g = h ↔ f.reverse * g.reverse = h.reverse`. -/
theorem reverse_mul_eq_iff {R : Type*} [Semiring R] [NoZeroDivisors R]
    {f g h : R[X]} (hf : f.eval 0 ≠ 0) (hg : g.eval 0 ≠ 0) (hh : h.eval 0 ≠ 0) :
    f * g = h ↔ f.reverse * g.reverse = h.reverse := by
  have hrev := reverse_mul_eq_iff_reverse_reverse (h := h) hf hg
  rwa [reverse_reverse_of_eval_zero_ne_zero hh] at hrev

/-- Over a domain, reversal preserves divisibility: `g ∣ h → g.reverse ∣ h.reverse`. -/
theorem reverse_dvd_of_dvd {R : Type*} [Semiring R] [NoZeroDivisors R] {g h : R[X]}
    (hgh : g ∣ h) : g.reverse ∣ h.reverse := by
  obtain ⟨k, rfl⟩ := hgh
  exact ⟨k.reverse, reverse_mul_of_domain g k⟩

/-- Over a domain, if `g.eval 0 ≠ 0` and `h.eval 0 ≠ 0`, then `g ∣ h ↔ g.reverse ∣ h.reverse`. -/
theorem reverse_dvd_iff_of_eval_zero_ne_zero {R : Type*} [Semiring R] [NoZeroDivisors R]
    {g h : R[X]} (hg : g.eval 0 ≠ 0) (hh : h.eval 0 ≠ 0) :
    g ∣ h ↔ g.reverse ∣ h.reverse := by
  refine ⟨reverse_dvd_of_dvd, fun hrev ↦ ?_⟩
  have hrev2 := reverse_dvd_of_dvd hrev
  rwa [reverse_reverse_of_eval_zero_ne_zero hg, reverse_reverse_of_eval_zero_ne_zero hh] at hrev2

/-- Over a commutative domain, if `h.eval 0 ≠ 0`, then
`g ∣ h ↔ g.eval 0 ≠ 0 ∧ g.reverse ∣ h.reverse`. -/
theorem reverse_dvd_iff_of_eval_zero_ne_zero' {R : Type*} [CommSemiring R] [NoZeroDivisors R]
    {g h : R[X]} (hh : h.eval 0 ≠ 0) :
    g ∣ h ↔ g.eval 0 ≠ 0 ∧ g.reverse ∣ h.reverse := by
  constructor
  · intro hgh
    have hg : g.eval 0 ≠ 0 := by obtain ⟨k, rfl⟩ := hgh; exact fun hg0 ↦ hh (by simp [hg0])
    exact ⟨hg, reverse_dvd_of_dvd hgh⟩
  · rintro ⟨hg, hrev⟩
    exact (reverse_dvd_iff_of_eval_zero_ne_zero hg hh).mpr hrev

/-- Over a field, if `h.eval 0 ≠ 0` and `g ∣ h`, then `g.reverse` divides the normalized
reciprocal polynomial `C (h.eval 0)⁻¹ * h.reverse`. -/
theorem dvd_reverse_of_dvd {F : Type*} [Field F] {g h : F[X]} (hh : h.eval 0 ≠ 0)
    (hgh : g ∣ h) :
    g.reverse ∣ C (h.eval 0)⁻¹ * h.reverse :=
  (IsUnit.dvd_mul_left (isUnit_C.mpr (inv_ne_zero hh).isUnit)).mpr (reverse_dvd_of_dvd hgh)

end ReversalIdentities

end Polynomial

/-! ### Reversed linear codes and cyclic generator polynomial reversal -/

namespace Coding

open TauCeti

section ReverseCode

variable {R : Type*} [Semiring R]

/-- The **reversed linear code** `reverseCode C ≤ (Fin n → R)` obtained by reversing coordinate
order along `Fin.revPerm`. -/
@[expose]
def reverseCode {n : ℕ} (C : LinearCode R (Fin n)) : LinearCode R (Fin n) :=
  C.map (LinearEquiv.funCongrLeft R R Fin.revPerm).toLinearMap

/-- Definitional unfolding of `Coding.reverseCode`. -/
theorem reverseCode_def {n : ℕ} (C : LinearCode R (Fin n)) :
    reverseCode C = C.map (LinearEquiv.funCongrLeft R R Fin.revPerm).toLinearMap := rfl

/-- A word belongs to `reverseCode C` if and only if its coordinate reversal `v ∘ Fin.rev` belongs
to `C`. -/
@[simp, grind =]
theorem mem_reverseCode {n : ℕ} {C : LinearCode R (Fin n)} {v : Fin n → R} :
    v ∈ reverseCode C ↔ v ∘ Fin.rev ∈ C := by
  rw [reverseCode_def, Submodule.mem_map_equiv]
  rfl

/-- Coordinate reversal of a linear code is an involution. -/
@[simp]
theorem reverseCode_reverseCode {n : ℕ} (C : LinearCode R (Fin n)) :
    reverseCode (reverseCode C) = C := by
  ext v
  rw [mem_reverseCode, mem_reverseCode,
    show (v ∘ Fin.rev) ∘ Fin.rev = v from funext fun i ↦ congrArg v (Fin.rev_rev i)]

/-- Every linear code is permutation-equivalent to its reversed code. -/
theorem isPermutationEquivalent_reverseCode {n : ℕ} (C : LinearCode R (Fin n)) :
    IsPermutationEquivalent C (reverseCode C) :=
  isPermutationEquivalent_iff.mpr ⟨Fin.revPerm, by rw [Fin.revPerm_symm, reverseCode_def]⟩

/-- Reversing the coordinates of a word `v : Fin n → R` reflects `codewordToPoly v` at `n - 1`.
-/
theorem codewordToPoly_comp_rev {n : ℕ} (v : Fin n → R) :
    codewordToPoly (v ∘ Fin.rev) = Polynomial.reflect (n - 1) (codewordToPoly v) := by
  ext k
  rw [Polynomial.coeff_reflect]
  by_cases hk : k < n
  · have hk_le : k ≤ n - 1 := Nat.le_sub_one_of_lt hk
    have hrev_lt : n - 1 - k < n := by omega
    rw [Polynomial.revAt_le hk_le, coeff_codewordToPoly (v ∘ Fin.rev) ⟨k, hk⟩,
      coeff_codewordToPoly v ⟨n - 1 - k, hrev_lt⟩, Function.comp_apply]
    exact congrArg v (Fin.ext (by simp; omega))
  · have hnk : n ≤ k := Nat.not_lt.mp hk
    rw [coeff_codewordToPoly_of_ge (v ∘ Fin.rev) hnk]
    cases n with
    | zero =>
      have h0 : codewordToPoly v = 0 := by
        ext m; rw [coeff_codewordToPoly_of_ge v (Nat.zero_le m), Polynomial.coeff_zero]
      simp [h0]
    | succ m =>
      rw [Nat.succ_sub_one, Polynomial.revAt_eq_self_of_lt (by omega),
        coeff_codewordToPoly_of_ge v hnk]

/-- Whenever `p.natDegree ≤ N`, `Polynomial.reflect N p = p.reverse * X ^ (N - p.natDegree)`. -/
theorem reflect_eq_reverse_mul_X_pow {N : ℕ} {p : R[X]} (hp : p.natDegree ≤ N) :
    Polynomial.reflect N p = p.reverse * X ^ (N - p.natDegree) := by
  ext m
  rw [Polynomial.coeff_reflect, Polynomial.coeff_mul_X_pow']
  split_ifs with hm
  · rw [Polynomial.coeff_reverse]
    by_cases hmN : m ≤ N
    · rw [Polynomial.revAt_le hmN, Polynomial.revAt_le (by omega)]; congr 1; omega
    · rw [Polynomial.revAt_eq_self_of_lt (Nat.lt_of_not_ge hmN),
        Polynomial.revAt_eq_self_of_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [Polynomial.revAt_le (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-- For `n ≠ 0`, `codewordToPoly (v ∘ Fin.rev)` equals
`(codewordToPoly v).reverse * X ^ (n - 1 - (codewordToPoly v).natDegree)`. -/
theorem codewordToPoly_comp_rev_eq_reverse_mul_X_pow {n : ℕ} [NeZero n] (v : Fin n → R) :
    codewordToPoly (v ∘ Fin.rev) =
      (codewordToPoly v).reverse * X ^ (n - 1 - (codewordToPoly v).natDegree) := by
  rw [codewordToPoly_comp_rev,
    reflect_eq_reverse_mul_X_pow (Nat.le_sub_one_of_lt (natDegree_codewordToPoly_lt v))]

end ReverseCode

section ReverseCodeCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Over a commutative semiring, every linear code is monomially equivalent to its reversed code.
-/
theorem isMonomialEquivalent_reverseCode {n : ℕ} (C : LinearCode R (Fin n)) :
    IsMonomialEquivalent C (reverseCode C) :=
  (isPermutationEquivalent_reverseCode C).isMonomialEquivalent

/-- Euclidean duality commutes with coordinate reversal of linear codes. -/
theorem euclideanDual_reverseCode {n : ℕ} (C : LinearCode R (Fin n)) :
    Submodule.euclideanDual (reverseCode C) = reverseCode (Submodule.euclideanDual C) := by
  have h := euclideanDual_map_monomialEquiv (1 : Fin n → Rˣ) Fin.revPerm C
  rwa [inv_one, monomialEquiv_one] at h

/-- A code is iso-dual if and only if its reversed code is iso-dual. -/
theorem isIsoDual_reverseCode_iff {n : ℕ} (C : LinearCode R (Fin n)) :
    (reverseCode C).IsIsoDual ↔ C.IsIsoDual :=
  (isMonomialEquivalent_reverseCode C).symm.isIsoDual_iff

end ReverseCodeCommSemiring

section CyclicReverse

private lemma dvd_of_dvd_mul_X {F : Type*} [Field F] {g r : F[X]} (hg : g.eval 0 ≠ 0)
    (h : g ∣ r * X) : g ∣ r := by
  obtain ⟨s, hs⟩ := h
  have hs0 : s.eval 0 = 0 := by
    have hev := congrArg (Polynomial.eval 0) hs
    simp only [Polynomial.eval_mul, Polynomial.eval_X, mul_zero, zero_eq_mul] at hev
    exact hev.resolve_left hg
  obtain ⟨s', rfl⟩ : X ∣ s := by
    simpa only [map_zero, sub_zero] using Polynomial.dvd_iff_isRoot.mpr hs0
  exact ⟨s', mul_right_cancel₀ Polynomial.X_ne_zero (by rw [hs]; ring)⟩

private lemma dvd_of_dvd_mul_X_pow {F : Type*} [Field F] {g q : F[X]} (hg : g.eval 0 ≠ 0)
    (k : ℕ) (h : g ∣ q * X ^ k) : g ∣ q := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [pow_succ, ← mul_assoc] at h; exact ih (dvd_of_dvd_mul_X hg h)

/-- Over a field `F` (`n ≠ 0`), if `g : F[X]` satisfies `g.eval 0 ≠ 0`, then reversing
`cyclicCodeOfGenPoly n g` yields `cyclicCodeOfGenPoly n g.reverse`. -/
theorem reverseCode_cyclicCodeOfGenPoly {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {g : F[X]} (hg : g.eval 0 ≠ 0) :
    reverseCode (cyclicCodeOfGenPoly n g) = cyclicCodeOfGenPoly n g.reverse := by
  ext v
  rw [mem_reverseCode, mem_cyclicCodeOfGenPoly, mem_cyclicCodeOfGenPoly,
    codewordToPoly_comp_rev_eq_reverse_mul_X_pow]
  set p := codewordToPoly v
  constructor
  · intro h1
    have h3 : g.reverse ∣ p.reverse.reverse :=
      Polynomial.reverse_dvd_of_dvd (dvd_of_dvd_mul_X_pow hg _ h1)
    have h4 := dvd_mul_of_dvd_left h3 (X ^ p.natTrailingDegree)
    rwa [Polynomial.reverse_reverse_mul_X_pow_natTrailingDegree] at h4
  · intro h1
    have h2 : g.reverse.reverse ∣ p.reverse := Polynomial.reverse_dvd_of_dvd h1
    rw [Polynomial.reverse_reverse_of_eval_zero_ne_zero hg] at h2
    exact dvd_mul_of_dvd_left h2 _

/-- Over a field `F` (`n ≠ 0`), if `g : F[X]` satisfies `g.eval 0 ≠ 0`, then reversing
`cyclicCodeOfGenPoly n g` yields `cyclicCodeOfGenPoly n (C (g.eval 0)⁻¹ * g.reverse)`. -/
theorem reverseCode_cyclicCodeOfGenPoly' {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {g : F[X]} (hg : g.eval 0 ≠ 0) :
    reverseCode (cyclicCodeOfGenPoly n g) =
      cyclicCodeOfGenPoly n (C (g.eval 0)⁻¹ * g.reverse) := by
  rw [reverseCode_cyclicCodeOfGenPoly hg]
  exact (cyclicCodeOfGenPoly_C_mul_unit n (Units.mk0 (g.eval 0)⁻¹ (inv_ne_zero hg))
    g.reverse).symm

/-- If `f * g = X ^ n - 1` (`n ≠ 0`) and `f.reverse = C (u : F) * g.reverse` for some unit
`u : Fˣ`, then `cyclicCodeOfGenPoly n g` is iso-dual (with Euclidean dual equal to its reversed
code). -/
theorem isIsoDual_cyclicCodeOfGenPoly_of_mul_eq {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {f g : F[X]} (hfg : f * g = X ^ n - 1) {u : Fˣ}
    (hrev : f.reverse = C (u : F) * g.reverse) :
    (cyclicCodeOfGenPoly n g).IsIsoDual := by
  have hg_dvd : g ∣ X ^ n - 1 := ⟨f, by rw [← hfg, mul_comm]⟩
  have hg0 : g.eval 0 ≠ 0 := eval_zero_ne_zero_of_dvd_X_pow_sub_one hg_dvd
  rw [Submodule.isIsoDual_def, euclideanDual_cyclicCodeOfGenPoly_of_mul_eq hfg, hrev,
    cyclicCodeOfGenPoly_C_mul_unit, ← reverseCode_cyclicCodeOfGenPoly hg0]
  exact isMonomialEquivalent_reverseCode _

end CyclicReverse

/-! ### Concrete `[Nontrivial]` witnesses over `ZMod 2` -/

section ConcreteWitnesses

/-- Positive witness: `Submodule.span (ZMod 2) {![1, 0]}` on `Fin 2` is iso-dual. -/
theorem isIsoDual_span_single_zmod_two_fin_two :
    (Submodule.span (ZMod 2) ({(![1, 0] : Fin 2 → ZMod 2)} :
      Set (Fin 2 → ZMod 2))).IsIsoDual := by
  rw [Submodule.isIsoDual_iff]
  refine ⟨1, Equiv.swap 0 1, ?_⟩
  ext y
  rw [Submodule.mem_map_equiv, Submodule.mem_euclideanDual_span]
  simp only [Set.mem_singleton_iff, forall_eq, Submodule.mem_span_singleton]
  have h0 : ∀ z : Fin 2 → ZMod 2, (![1, 0] : Fin 2 → ZMod 2) ⬝ᵥ z = z 0 := by decide
  constructor
  · rintro ⟨a, ha⟩
    have hy0 : y 0 = 0 := by simpa using (congrFun ha 1).symm
    rw [h0, hy0]
  · intro hdot
    rw [h0] at hdot
    refine ⟨y 1, funext fun i ↦ ?_⟩
    fin_cases i <;> simp [hdot]

/-- Strictness witness: `Submodule.span (ZMod 2) {![1, 0]}` on `Fin 2` is not self-dual. -/
theorem not_isSelfDual_span_single_zmod_two_fin_two :
    ¬ (Submodule.span (ZMod 2) ({(![1, 0] : Fin 2 → ZMod 2)} :
      Set (Fin 2 → ZMod 2))).IsSelfDual := by
  intro hsd
  have hmem : (![1, 0] : Fin 2 → ZMod 2) ∈
      Submodule.span (ZMod 2) ({(![1, 0] : Fin 2 → ZMod 2)} : Set (Fin 2 → ZMod 2)) :=
    Submodule.subset_span (Set.mem_singleton _)
  have h0 := (Submodule.isSelfOrthogonal_iff.mp hsd.isSelfOrthogonal) _ hmem _ hmem
  revert h0; decide

/-- Positive systematic witness: the `[4, 2]` binary linear code with systematic generator matrix
`[I₂ | A]` where `A = Matrix.of ![![1, 1], ![0, 1]]` is iso-dual via
`TauCeti.LinearCode.isIsoDual_of_systematic_conj`. -/
theorem isIsoDual_systematic_zmod_two_fin_four :
    ((Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))
      (Matrix.of ![![1, 1], ![0, 1]])).submatrix id finSumFinEquiv.symm).generatedBy.IsIsoDual := by
  let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![1, 1], ![0, 1]]
  have hQ : Matrix.monomialMatrix (1 : Fin 2 → (ZMod 2)ˣ) (Equiv.swap 0 1) * A =
      (-(Aᵀ)) * Matrix.monomialMatrix (1 : Fin 2 → (ZMod 2)ˣ) (Equiv.swap 0 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  exact LinearCode.isIsoDual_of_systematic_conj (Matrix.isGeneratorMatrix_generatedBy _) hQ

/-- Strictness witness: the `[4, 2]` binary systematic code above is not self-dual. -/
theorem not_isSelfDual_systematic_zmod_two_fin_four :
    ¬ ((Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))
      (Matrix.of ![![1, 1], ![0, 1]])).submatrix id
      finSumFinEquiv.symm).generatedBy.IsSelfDual := by
  intro hsd
  have hgram := (Matrix.generatedBy_isSelfOrthogonal_iff_mul_transpose_eq_zero _).mp
    hsd.isSelfOrthogonal
  have h00 := congrFun (congrFun hgram 0) 0
  revert h00; decide

/-- Negative witness (odd length): `repetitionCode (ZMod 2) (Fin 3)` is not iso-dual. -/
theorem not_isIsoDual_repetitionCode_zmod_two_fin_three :
    ¬ (repetitionCode (ZMod 2) (Fin 3)).IsIsoDual := by
  intro hiso
  have hdim := hiso.two_mul_finrank_eq_card
  rw [Fintype.card_fin] at hdim
  omega

/-- Negative witness (half-dimension obstruction): the `[4, 2]` binary code spanned by
`![1, 1, 1, 1]` and `![1, 0, 0, 0]` has `2 * dim = 4`, yet is not iso-dual. -/
theorem not_isIsoDual_span_pair_zmod_two_fin_four :
    ¬ (Submodule.span (ZMod 2) ({![1, 1, 1, 1], ![1, 0, 0, 0]} :
      Set (Fin 4 → ZMod 2))).IsIsoDual := by
  intro hiso
  set C : Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
    Submodule.span (ZMod 2) ({![1, 1, 1, 1], ![1, 0, 0, 0]} : Set (Fin 4 → ZMod 2))
  have hmem : (![1, 0, 0, 0] : Fin 4 → ZMod 2) ∈ C := Submodule.subset_span (by simp)
  obtain ⟨y, hy, hnorm⟩ := ((Submodule.isIsoDual_def C).mp hiso).symm.exists_mem_hammingNorm_eq hmem
  have hy_dual := Submodule.mem_euclideanDual.mp hy
  have h1 : (![1, 1, 1, 1] : Fin 4 → ZMod 2) ⬝ᵥ y = 0 :=
    hy_dual _ (Submodule.subset_span (by simp))
  have h2 : (![1, 0, 0, 0] : Fin 4 → ZMod 2) ⬝ᵥ y = 0 :=
    hy_dual _ (Submodule.subset_span (by simp))
  have hdot1 : ∀ z : Fin 4 → ZMod 2,
      (![1, 1, 1, 1] : Fin 4 → ZMod 2) ⬝ᵥ z = z 0 + z 1 + z 2 + z 3 := by decide
  have hdot2 : ∀ z : Fin 4 → ZMod 2, (![1, 0, 0, 0] : Fin 4 → ZMod 2) ⬝ᵥ z = z 0 := by decide
  rw [hdot1] at h1; rw [hdot2] at h2
  have hnorm_one : hammingNorm y = 1 := by rw [hnorm]; decide
  clear C hiso hmem hy hnorm hy_dual hdot1 hdot2
  have hbad : ¬ (y 0 = 0 ∧ y 0 + y 1 + y 2 + y 3 = 0 ∧ hammingNorm y = 1) := by
    revert y; decide
  exact hbad ⟨h2, h1, hnorm_one⟩

/-- Positive dual-containing witness: `singleParityCheckCode (ZMod 2) (Fin 4)` is dual-containing.
-/
theorem isDualContaining_singleParityCheckCode_zmod_two_fin_four :
    (singleParityCheckCode (ZMod 2) (Fin 4)).IsDualContaining := by
  rw [Submodule.isDualContaining_def, euclideanDual_singleParityCheckCode]
  intro x hx
  obtain ⟨a, rfl⟩ := (mem_repetitionCode (ZMod 2) (Fin 4)).mp hx
  rw [mem_singleParityCheckCode, Fin.sum_univ_four]
  clear hx; revert a; decide

/-- Strictness witness: `singleParityCheckCode (ZMod 2) (Fin 4)` is not self-dual. -/
theorem not_isSelfDual_singleParityCheckCode_zmod_two_fin_four :
    ¬ (singleParityCheckCode (ZMod 2) (Fin 4)).IsSelfDual := by
  intro hsd
  have hcard1 := hsd.natCard_eq
  have hcard2 := natCard_singleParityCheckCode (ZMod 2) (Fin 4)
  rw [Fintype.card_fin, Nat.card_zmod] at hcard1 hcard2
  omega

/-- Negative dual-containing witness: `singleParityCheckCode (ZMod 2) (Fin 3)` is not
dual-containing. -/
theorem not_isDualContaining_singleParityCheckCode_zmod_two_fin_three :
    ¬ (singleParityCheckCode (ZMod 2) (Fin 3)).IsDualContaining := by
  rw [Submodule.isDualContaining_def, euclideanDual_singleParityCheckCode]
  intro hle
  have h2 := (mem_singleParityCheckCode (ZMod 2) (Fin 3)).mp
    (hle ((mem_repetitionCode (ZMod 2) (Fin 3)).mpr ⟨1, rfl⟩))
  revert h2; decide

/-- Positive reversal witness: over `ZMod 2`, `cyclicCodeOfGenPoly 3 (X ^ 2 + X + 1)` is fixed by
`reverseCode`. -/
theorem reverseCode_cyclicCodeOfGenPoly_zmod_two_fin_three :
    reverseCode (cyclicCodeOfGenPoly (R := ZMod 2) 3 (X ^ 2 + X + 1)) =
      cyclicCodeOfGenPoly 3 (X ^ 2 + X + 1) := by
  have hev : (X ^ 2 + X + 1 : (ZMod 2)[X]).eval 0 ≠ 0 := by simp
  rw [reverseCode_cyclicCodeOfGenPoly hev]
  congr 1
  have hdeg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
  ext k
  rw [Polynomial.coeff_reverse, hdeg]
  rcases lt_or_ge k 3 with hk | hk
  · interval_cases k <;> simp [Polynomial.coeff_X, Polynomial.coeff_one]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]

end ConcreteWitnesses

end Coding
