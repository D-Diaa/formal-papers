/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.KnotTheory.Burau.Reduced.Alexander
public import TauCeti.KnotTheory.Markov.Closure
public import TauCeti.KnotTheory.Markov.Components

import PaperLib.KnotTheory.JonesPolynomial.Basic

/-!
# Artin Braid Representations, Algebraic Writhe, and Markov Closure Cycles

This module establishes the interoperability bridge between the Artin braid group `B_n`,
its unreduced and reduced Burau matrix representations over the Laurent polynomial ring
`R[T;T⁻¹]`, the algebraic writhe homomorphism `B_n → ℤ`, and the combinatorial cycle
structure of closed braids under Markov equivalence. All definitions and theorems are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `KnotTheory.BraidMarkovInterop.unreducedBurauLaurentRep`: the unreduced Burau representation
  `B_n →* GL (Fin n) R[T;T⁻¹]` specialized at the generic Laurent unit `T`.
* `KnotTheory.BraidMarkovInterop.unreducedBurauMatrix`: the underlying `n × n` Laurent matrix
  of a braid under the unreduced Burau representation.
* `KnotTheory.BraidMarkovInterop.reducedBurauLaurentRep`: the reduced Burau representation
  `B_n →* GL (Fin (n - 1)) R[T;T⁻¹]` in the column basis of the augmentation submodule.
* `KnotTheory.BraidMarkovInterop.reducedBurauMatrix`: the underlying `(n - 1) × (n - 1)` Laurent
  matrix of a braid under the reduced Burau representation.
* `KnotTheory.BraidMarkovInterop.braidWrithe`: the additive algebraic writhe (exponent sum)
  homomorphism `B_n → ℤ`.
* `KnotTheory.BraidMarkovInterop.writheExponent`: the algebraic writhe of a `TauCeti.MarkovBraid`.
* Canonical low-strand braid models (`unknotBraid`, `stabilizedUnknotBraid`, `unlinkTwoBraid`,
  `hopfLinkBraid`, `negHopfLinkBraid`, `trefoilBraid`, `leftTrefoilBraid`, `figureEightBraid`).

## Main results

* `KnotTheory.BraidMarkovInterop.unreducedBurau_farComm_eq` and
  `KnotTheory.BraidMarkovInterop.unreducedBurau_braidRelation_eq`: Artin far-commutativity and
  braid-triple relations for the unreduced Burau Laurent matrices.
* `KnotTheory.BraidMarkovInterop.reducedBurau_farComm_eq`,
  `KnotTheory.BraidMarkovInterop.reducedBurau_braidRelation_eq`, and
  `KnotTheory.BraidMarkovInterop.reducedBurau_heckeQuadratic_eq`: Artin far-commutativity,
  braid-triple, and quadratic Hecke relations for the reduced Burau Laurent matrices.
* `KnotTheory.BraidMarkovInterop.eval₂_unreducedBurauMatrix` and
  `KnotTheory.BraidMarkovInterop.eval₂_reducedBurauMatrix`: base-change and unit-specialization
  compatibility recovering `TauCeti.KnotTheory.burau` and `TauCeti.KnotTheory.reducedBurauCol`.
* `KnotTheory.BraidMarkovInterop.det_unreducedBurauMatrix` and
  `KnotTheory.BraidMarkovInterop.det_reducedBurauMatrix`: exact determinant formulas
  `det = (-T)^w` governed by the algebraic writhe `w`.
* `KnotTheory.BraidMarkovInterop.writheExponent_conjugation_invariant` and
  `KnotTheory.BraidMarkovInterop.writheExponent_stabilization_shift`: conjugation invariance and
  exact `±1` shift of the algebraic writhe under Markov moves.
* `KnotTheory.BraidMarkovInterop.closure_componentCount_permCycles_eq` and
  `KnotTheory.BraidMarkovInterop.closure_componentCount_eq_cycleType_add_fixedPoints`: exact
  identities equating the closure component count of a Markov braid with the cycle count of its
  induced symmetric-group permutation.
* `KnotTheory.BraidMarkovInterop.writheExponent_add_predStrands_parity` and
  `KnotTheory.BraidMarkovInterop.neg_one_pow_componentCount_skein_flip`: parity laws linking
  writhe, strand count, permutation sign, and skein-triple component counts.

## References

* W. Burau, *Über Zopfgruppen und gleichsinnig verdrillte Verkettungen*, Abh. Math. Sem. Univ.
  Hamburg 11 (1935), 179–186, `doi:10.1007/bf02940722`.
* J. S. Birman, *Braids, Links, and Mapping Class Groups*, Annals of Mathematics Studies 82,
  Princeton University Press (1974), Chapters 1–3, `ISBN 0-691-08149-2`.
* C. Kassel and V. Turaev, *Braid Groups*, Graduate Texts in Mathematics 247, Springer (2008),
  Chapters 1 and 3, `doi:10.1007/978-0-387-68548-9`.
* W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics 175,
  Springer (1997), Chapters 1 and 6, `doi:10.1007/978-1-4612-0691-0`, `ISBN 0-387-98254-X`.
-/

public section

noncomputable section

open scoped LaurentPolynomial

open LaurentPolynomial Matrix TauCeti TauCeti.BraidGroup TauCeti.KnotTheory

namespace KnotTheory.BraidMarkovInterop

/-! ### Unreduced and reduced Burau Laurent-polynomial representations -/

section BurauRepresentations

/-- The unreduced Burau representation of the `n`-strand Artin braid group over the Laurent
polynomial ring `R[T;T⁻¹]`, specialized at the generic unit `T`. -/
def unreducedBurauLaurentRep (R : Type*) [CommRing R] (n : ℕ) :
    BraidGroup n →* GL (Fin n) R[T;T⁻¹] :=
  burau n (genericUnit R)

/-- Definitional unfolding of `unreducedBurauLaurentRep`. -/
theorem unreducedBurauLaurentRep_def (R : Type*) [CommRing R] (n : ℕ) :
    unreducedBurauLaurentRep R n = burau n (genericUnit R) := (rfl)

/-- The reduced Burau representation of the `n`-strand Artin braid group over `R[T;T⁻¹]`,
expressed in the canonical column basis of the augmentation submodule. -/
def reducedBurauLaurentRep (R : Type*) [CommRing R] (n : ℕ) :
    BraidGroup n →* GL (Fin (n - 1)) R[T;T⁻¹] :=
  reducedBurauCol n (genericUnit R)

/-- Definitional unfolding of `reducedBurauLaurentRep`. -/
theorem reducedBurauLaurentRep_def (R : Type*) [CommRing R] (n : ℕ) :
    reducedBurauLaurentRep R n = reducedBurauCol n (genericUnit R) := (rfl)

variable {R : Type*} [CommRing R]

/-- The `n × n` Laurent-polynomial matrix associated to a braid by the unreduced Burau
representation over `R[T;T⁻¹]`. -/
def unreducedBurauMatrix {n : ℕ} (b : BraidGroup n) : Matrix (Fin n) (Fin n) R[T;T⁻¹] :=
  (unreducedBurauLaurentRep R n b : Matrix (Fin n) (Fin n) R[T;T⁻¹])

/-- Definitional unfolding of `unreducedBurauMatrix`. -/
theorem unreducedBurauMatrix_def {n : ℕ} (b : BraidGroup n) :
    unreducedBurauMatrix (R := R) b =
      (burau n (genericUnit R) b : Matrix (Fin n) (Fin n) R[T;T⁻¹]) := (rfl)

/-- The `(n - 1) × (n - 1)` Laurent-polynomial matrix associated to a braid by the reduced Burau
representation over `R[T;T⁻¹]`. -/
def reducedBurauMatrix {n : ℕ} (b : BraidGroup n) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) R[T;T⁻¹] :=
  (reducedBurauLaurentRep R n b : Matrix (Fin (n - 1)) (Fin (n - 1)) R[T;T⁻¹])

/-- Definitional unfolding of `reducedBurauMatrix`. -/
theorem reducedBurauMatrix_def {n : ℕ} (b : BraidGroup n) :
    reducedBurauMatrix (R := R) b =
      (reducedBurauCol n (genericUnit R) b : Matrix (Fin (n - 1)) (Fin (n - 1)) R[T;T⁻¹]) := (rfl)

/-- The unreduced Burau Laurent matrix of the identity braid is the identity matrix. -/
@[simp]
theorem unreducedBurauMatrix_one (n : ℕ) :
    unreducedBurauMatrix (R := R) (1 : BraidGroup n) = 1 := by
  simp [unreducedBurauMatrix_def]

/-- The unreduced Burau Laurent matrix is multiplicative on `BraidGroup n`. -/
@[simp]
theorem unreducedBurauMatrix_mul {n : ℕ} (b c : BraidGroup n) :
    unreducedBurauMatrix (R := R) (b * c) =
      unreducedBurauMatrix (R := R) b * unreducedBurauMatrix (R := R) c := by
  simp [unreducedBurauMatrix_def]

/-- The unreduced Burau Laurent matrix sends inverses to matrix inverses. -/
@[simp]
theorem unreducedBurauMatrix_inv {n : ℕ} (b : BraidGroup n) :
    unreducedBurauMatrix (R := R) b⁻¹ = (unreducedBurauMatrix (R := R) b)⁻¹ := by
  simp [unreducedBurauMatrix_def]

/-- The unreduced Burau Laurent matrix commutes with natural-number powers. -/
@[simp]
theorem unreducedBurauMatrix_pow {n : ℕ} (b : BraidGroup n) (k : ℕ) :
    unreducedBurauMatrix (R := R) (b ^ k) = (unreducedBurauMatrix (R := R) b) ^ k := by
  simp [unreducedBurauMatrix_def]

/-- The unreduced Burau Laurent matrix of an Artin generator `sigma i` equals
`burauMatrix (T 1) i`. -/
@[simp]
theorem unreducedBurauMatrix_sigma {n : ℕ} (i : Fin (n - 1)) :
    unreducedBurauMatrix (R := R) (sigma i) = burauMatrix (T 1 : R[T;T⁻¹]) i := by
  simp [unreducedBurauMatrix_def, burau_sigma, coe_burauGL, genericUnit_val]

/-- The reduced Burau Laurent matrix of the identity braid is the identity matrix. -/
@[simp]
theorem reducedBurauMatrix_one (n : ℕ) :
    reducedBurauMatrix (R := R) (1 : BraidGroup n) = 1 := by
  simp [reducedBurauMatrix_def]

/-- The reduced Burau Laurent matrix is multiplicative on `BraidGroup n`. -/
@[simp]
theorem reducedBurauMatrix_mul {n : ℕ} (b c : BraidGroup n) :
    reducedBurauMatrix (R := R) (b * c) =
      reducedBurauMatrix (R := R) b * reducedBurauMatrix (R := R) c := by
  simp [reducedBurauMatrix_def]

/-- The reduced Burau Laurent matrix sends inverses to matrix inverses. -/
@[simp]
theorem reducedBurauMatrix_inv {n : ℕ} (b : BraidGroup n) :
    reducedBurauMatrix (R := R) b⁻¹ = (reducedBurauMatrix (R := R) b)⁻¹ := by
  simp [reducedBurauMatrix_def]

/-- The reduced Burau Laurent matrix commutes with natural-number powers. -/
@[simp]
theorem reducedBurauMatrix_pow {n : ℕ} (b : BraidGroup n) (k : ℕ) :
    reducedBurauMatrix (R := R) (b ^ k) = (reducedBurauMatrix (R := R) b) ^ k := by
  simp [reducedBurauMatrix_def]

/-- The reduced Burau Laurent matrix of an Artin generator `sigma i` equals
`reducedBurauColMatrix (T 1) i`. -/
@[simp]
theorem reducedBurauMatrix_sigma {n : ℕ} (i : Fin (n - 1)) :
    reducedBurauMatrix (R := R) (sigma i) = reducedBurauColMatrix (T 1 : R[T;T⁻¹]) i := by
  simp [reducedBurauMatrix_def, reducedBurauCol_sigma, coe_reducedBurauColGL, genericUnit_val]

/-- The unreduced Burau matrices of non-adjacent Artin generators commute. -/
theorem unreducedBurau_farComm_eq {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    unreducedBurauMatrix (R := R) (sigma i) * unreducedBurauMatrix (R := R) (sigma j) =
      unreducedBurauMatrix (R := R) (sigma j) * unreducedBurauMatrix (R := R) (sigma i) := by
  simp only [unreducedBurauMatrix_sigma]
  exact burauMatrix_mul_comm (T 1 : R[T;T⁻¹]) h

/-- The unreduced Burau matrices of adjacent Artin generators satisfy the Artin braid-triple
relation `B(σᵢ) B(σⱼ) B(σᵢ) = B(σⱼ) B(σᵢ) B(σⱼ)`. -/
theorem unreducedBurau_braidRelation_eq {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    unreducedBurauMatrix (R := R) (sigma i) * unreducedBurauMatrix (R := R) (sigma j) *
        unreducedBurauMatrix (R := R) (sigma i) =
      unreducedBurauMatrix (R := R) (sigma j) * unreducedBurauMatrix (R := R) (sigma i) *
        unreducedBurauMatrix (R := R) (sigma j) := by
  simp only [unreducedBurauMatrix_sigma]
  exact burauMatrix_braid (T 1 : R[T;T⁻¹]) h

/-- The reduced Burau matrices of non-adjacent Artin generators satisfy far-commutativity. -/
theorem reducedBurau_farComm_eq {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    reducedBurauMatrix (R := R) (sigma i) * reducedBurauMatrix (R := R) (sigma j) =
      reducedBurauMatrix (R := R) (sigma j) * reducedBurauMatrix (R := R) (sigma i) := by
  simp only [reducedBurauMatrix_sigma]
  exact reducedBurauColMatrix_mul_comm (T 1 : R[T;T⁻¹]) h

/-- The reduced Burau matrices of adjacent Artin generators satisfy the Artin braid-triple
relation `β(σᵢ) β(σⱼ) β(σᵢ) = β(σⱼ) β(σᵢ) β(σⱼ)` over `R[T;T⁻¹]`. -/
theorem reducedBurau_braidRelation_eq {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    reducedBurauMatrix (R := R) (sigma i) * reducedBurauMatrix (R := R) (sigma j) *
        reducedBurauMatrix (R := R) (sigma i) =
      reducedBurauMatrix (R := R) (sigma j) * reducedBurauMatrix (R := R) (sigma i) *
        reducedBurauMatrix (R := R) (sigma j) := by
  simp only [reducedBurauMatrix_sigma]
  exact reducedBurauColMatrix_braid (T 1 : R[T;T⁻¹]) h

/-- Every reduced Burau generator satisfies the quadratic Hecke relation
`β(σᵢ)² = (1 - T) β(σᵢ) + T I`. -/
theorem reducedBurau_heckeQuadratic_eq {n : ℕ} (i : Fin (n - 1)) :
    reducedBurauMatrix (R := R) (sigma i) * reducedBurauMatrix (R := R) (sigma i) =
      (1 - (T 1 : R[T;T⁻¹])) • reducedBurauMatrix (R := R) (sigma i) + (T 1 : R[T;T⁻¹]) • 1 := by
  simp only [reducedBurauMatrix_sigma]
  exact reducedBurauColMatrix_mul_self (T 1 : R[T;T⁻¹]) i

/-- The column basis matrix intertwines the unreduced and reduced Burau Laurent matrices
for every braid `b ∈ B_n`. -/
theorem unreducedBurauMatrix_mul_colMatrix {n : ℕ} (b : BraidGroup n) :
    unreducedBurauMatrix (R := R) b * burauColMatrix n (T 1 : R[T;T⁻¹]) =
      burauColMatrix n (T 1 : R[T;T⁻¹]) * reducedBurauMatrix (R := R) b := by
  simpa only [unreducedBurauMatrix_def, reducedBurauMatrix_def, genericUnit_val] using
    burau_mul_burauColMatrix (n := n) (t := genericUnit R) b

/-- The all-ones vector is fixed by the unreduced Burau matrix of every braid. -/
theorem unreducedBurauMatrix_mulVec_one {n : ℕ} (b : BraidGroup n) :
    unreducedBurauMatrix (R := R) b *ᵥ (1 : Fin n → R[T;T⁻¹]) = 1 := by
  simpa only [unreducedBurauMatrix_def] using burau_mulVec_one (genericUnit R) b

/-- The geometric row covector `(1, T, T², …, T^{n-1})` is fixed on the left by the unreduced
Burau matrix of every braid. -/
theorem vecMul_unreducedBurauMatrix_geom {n : ℕ} (b : BraidGroup n) :
    (fun k : Fin n ↦ (T 1 : R[T;T⁻¹]) ^ (k : ℕ)) ᵥ* unreducedBurauMatrix (R := R) b =
      fun k : Fin n ↦ (T 1 : R[T;T⁻¹]) ^ (k : ℕ) := by
  simpa only [unreducedBurauMatrix_def, genericUnit_val] using
    vecMul_burau_geom (genericUnit R) b

private theorem eval₂_ite_one_zero {S : Type*} [CommRing S] (f : R →+* S) (t : Sˣ)
    (p : Prop) [Decidable p] :
    LaurentPolynomial.eval₂ f t (if p then (1 : R[T;T⁻¹]) else 0) = if p then 1 else 0 := by
  split_ifs <;> simp

/-- Evaluating the entries of `burauMatrix (T 1) i` at a ring homomorphism `f : R →+* S` and a
unit `t : Sˣ` yields `burauMatrix (t : S) i`. -/
private theorem map_burauMatrix_eval₂ {S : Type*} [CommRing S] (f : R →+* S) (t : Sˣ)
    {n : ℕ} (i : Fin (n - 1)) :
    (burauMatrix (T 1 : R[T;T⁻¹]) i).map (LaurentPolynomial.eval₂ f t) =
      burauMatrix (t : S) i := by
  ext a b
  simp only [Matrix.map_apply, burauMatrix_apply, burauCol_apply, burauRow_apply,
    map_sub, map_mul]
  have hT : LaurentPolynomial.eval₂ f t (if a = strand i then T 1 else 0) =
      if a = strand i then (t : S) else 0 := by
    split_ifs <;> simp
  rw [eval₂_ite_one_zero, hT, eval₂_ite_one_zero, eval₂_ite_one_zero, eval₂_ite_one_zero]

/-- Evaluating the entries of `reducedBurauColMatrix (T 1) i` at `f : R →+* S` and `t : Sˣ`
yields `reducedBurauColMatrix (t : S) i`. -/
private theorem map_reducedBurauColMatrix_eval₂ {S : Type*} [CommRing S] (f : R →+* S) (t : Sˣ)
    {n : ℕ} (i : Fin (n - 1)) :
    (reducedBurauColMatrix (T 1 : R[T;T⁻¹]) i).map (LaurentPolynomial.eval₂ f t) =
      reducedBurauColMatrix (t : S) i := by
  ext a b
  simp only [Matrix.map_apply, reducedBurauColMatrix_apply, map_sub, map_mul]
  have hrow : LaurentPolynomial.eval₂ f t (reducedBurauColRow (T 1 : R[T;T⁻¹]) i b) =
      reducedBurauColRow (t : S) i b := by
    by_cases h0 : b = i
    · subst h0
      simp [reducedBurauColRow_self]
    · by_cases h1' : (i : ℕ) + 1 = (b : ℕ)
      · simp [reducedBurauColRow_of_succ _ h1']
      · by_cases h2' : (b : ℕ) + 1 = (i : ℕ)
        · simp [reducedBurauColRow_of_succ_rev _ h2']
        · have hfar : (i : ℕ) + 2 ≤ (b : ℕ) ∨ (b : ℕ) + 2 ≤ (i : ℕ) := by
            have hne : (b : ℕ) ≠ (i : ℕ) := fun h ↦ h0 (Fin.ext h)
            omega
          simp [reducedBurauColRow_of_not_adjacent _ hfar]
  rw [eval₂_ite_one_zero, eval₂_ite_one_zero, hrow]

private theorem map_glRep_eq_of_sigma {S : Type*} [CommRing S] (f : R →+* S) (t : Sˣ)
    {n m : ℕ} (g : BraidGroup n →* GL (Fin m) R[T;T⁻¹]) (h : BraidGroup n →* GL (Fin m) S)
    (hsigma : ∀ i : Fin (n - 1),
      (g (sigma i) : Matrix (Fin m) (Fin m) R[T;T⁻¹]).map (LaurentPolynomial.eval₂ f t) =
        (h (sigma i) : Matrix (Fin m) (Fin m) S))
    (b : BraidGroup n) :
    (g b : Matrix (Fin m) (Fin m) R[T;T⁻¹]).map (LaurentPolynomial.eval₂ f t) =
      (h b : Matrix (Fin m) (Fin m) S) := by
  let φ : Matrix (Fin m) (Fin m) R[T;T⁻¹] →+* Matrix (Fin m) (Fin m) S :=
    (LaurentPolynomial.eval₂ f t).mapMatrix
  change φ (g b : Matrix (Fin m) (Fin m) R[T;T⁻¹]) = (h b : Matrix (Fin m) (Fin m) S)
  refine BraidGroup.sigma_induction_on
    (p := fun b ↦ φ (g b : Matrix (Fin m) (Fin m) R[T;T⁻¹]) = (h b : Matrix (Fin m) (Fin m) S))
    b hsigma ?_ (fun b₁ b₂ ih₁ ih₂ ↦ ?_) (fun b₁ ih ↦ ?_)
  · simp [φ]
  · simp only [map_mul, Matrix.GeneralLinearGroup.coe_mul, ih₁, ih₂]
  · have hmul : φ (g b₁⁻¹ : Matrix (Fin m) (Fin m) R[T;T⁻¹]) *
        (h b₁ : Matrix (Fin m) (Fin m) S) = 1 := by
      rw [← ih, ← map_mul, ← Matrix.GeneralLinearGroup.coe_mul, ← map_mul, inv_mul_cancel,
        map_one, Units.val_one, map_one]
    have hmul' := congrArg (fun M ↦ M * (h b₁⁻¹ : Matrix (Fin m) (Fin m) S)) hmul
    simpa only [mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, ← map_mul, mul_inv_cancel,
      map_one, Units.val_one, mul_one, one_mul] using hmul'

/-- Specializing the Laurent-polynomial unreduced Burau representation at any ring homomorphism
`f : R →+* S` and unit `t : Sˣ` recovers `TauCeti.KnotTheory.burau n t`. -/
theorem eval₂_unreducedBurauMatrix {S : Type*} [CommRing S] (f : R →+* S) (t : Sˣ)
    {n : ℕ} (b : BraidGroup n) :
    (unreducedBurauMatrix (R := R) b).map (LaurentPolynomial.eval₂ f t) =
      (burau n t b : Matrix (Fin n) (Fin n) S) :=
  map_glRep_eq_of_sigma f t (unreducedBurauLaurentRep R n) (burau n t)
    (fun i ↦ by
      simpa only [unreducedBurauLaurentRep_def, burau_sigma, coe_burauGL, genericUnit_val] using
        map_burauMatrix_eval₂ f t i)
    b

/-- Specializing the Laurent-polynomial reduced Burau representation at any ring homomorphism
`f : R →+* S` and unit `t : Sˣ` recovers `TauCeti.KnotTheory.reducedBurauCol n t`. -/
theorem eval₂_reducedBurauMatrix {S : Type*} [CommRing S] (f : R →+* S) (t : Sˣ)
    {n : ℕ} (b : BraidGroup n) :
    (reducedBurauMatrix (R := R) b).map (LaurentPolynomial.eval₂ f t) =
      (reducedBurauCol n t b : Matrix (Fin (n - 1)) (Fin (n - 1)) S) :=
  map_glRep_eq_of_sigma f t (reducedBurauLaurentRep R n) (reducedBurauCol n t)
    (fun i ↦ by
      simpa only [reducedBurauLaurentRep_def, reducedBurauCol_sigma, coe_reducedBurauColGL,
        genericUnit_val] using map_reducedBurauColMatrix_eval₂ f t i)
    b

/-- Specializing the unreduced Burau Laurent matrix at `T = 1` recovers the permutation matrix
of the underlying strand permutation `BraidGroup.permHom n b`. -/
theorem eval₂_one_unreducedBurauMatrix_eq_permMatrix {n : ℕ} (b : BraidGroup n) :
    (unreducedBurauMatrix (R := R) b).map (LaurentPolynomial.eval₂ (RingHom.id R) 1) =
      Matrix.permMatrixHom (R := R) (permHom n b) := by
  rw [eval₂_unreducedBurauMatrix, coe_burau_one_eq_permMatrix]

/-- For an `(n + 1)`-strand braid `b`, the determinant of `reducedBurauMatrix b - 1` equals the
geometric sum `∑_{i=0}^n T^i` times `T^{-n}` times the unnormalized Burau Alexander invariant. -/
theorem det_reducedBurauMatrix_sub_one {n : ℕ} (b : BraidGroup (n + 1)) :
    (dsimp% only [Nat.add_one_sub_one]
      (reducedBurauMatrix (R := R) b - 1).det) =
      (∑ i : Fin (n + 1), (T (i : ℤ) : R[T;T⁻¹])) * (T (-(n : ℤ)) : R[T;T⁻¹]) *
        (MarkovBraid.mk n b).burauAlexander (genericUnit R) := by
  have h := det_reducedBurauCol_sub_one (R := R[T;T⁻¹]) b (genericUnit R)
  have hsum : (∑ i : Fin (n + 1), ((genericUnit R : R[T;T⁻¹]) ^ (i : ℕ))) =
      ∑ i : Fin (n + 1), (T (i : ℤ) : R[T;T⁻¹]) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [genericUnit_val, T_pow, mul_one]
  have hinv : (((genericUnit R)⁻¹ : R[T;T⁻¹]ˣ) : R[T;T⁻¹]) ^ n = (T (-(n : ℤ)) : R[T;T⁻¹]) := by
    rw [genericUnit_inv, T_pow, mul_neg_one]
  simpa only [reducedBurauMatrix_def, hsum, hinv] using h

end BurauRepresentations

/-! ### Algebraic writhe homomorphism and Markov move behavior -/

section WritheHomomorphism

/-- The additive algebraic writhe (exponent sum) of an `n`-strand braid `b ∈ B_n`. -/
def braidWrithe {n : ℕ} (b : BraidGroup n) : ℤ :=
  Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) b)

/-- Definitional unfolding of `braidWrithe`. -/
theorem braidWrithe_def {n : ℕ} (b : BraidGroup n) :
    braidWrithe b =
      Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) b) := (rfl)

/-- The algebraic writhe of a braid packaged as a `TauCeti.MarkovBraid`. -/
def writheExponent (β : MarkovBraid) : ℤ :=
  braidWrithe β.braid

/-- Definitional unfolding of `writheExponent`. -/
theorem writheExponent_def (β : MarkovBraid) :
    writheExponent β = braidWrithe β.braid := (rfl)

/-- The algebraic writhe of the identity braid is `0`. -/
@[simp]
theorem braidWrithe_one (n : ℕ) : braidWrithe (1 : BraidGroup n) = 0 := by
  simp [braidWrithe_def]

/-- The algebraic writhe is additive under braid multiplication. -/
@[simp]
theorem braidWrithe_mul {n : ℕ} (b c : BraidGroup n) :
    braidWrithe (b * c) = braidWrithe b + braidWrithe c := by
  simp [braidWrithe_def]

/-- The algebraic writhe negates under braid inversion. -/
@[simp]
theorem braidWrithe_inv {n : ℕ} (b : BraidGroup n) :
    braidWrithe b⁻¹ = -braidWrithe b := by
  simp [braidWrithe_def]

/-- Every positive Artin generator `sigma i` has algebraic writhe `1`. -/
@[simp]
theorem braidWrithe_sigma {n : ℕ} (i : Fin (n - 1)) :
    braidWrithe (sigma i) = 1 := by
  simp [braidWrithe_def, exponentSum_sigma]

/-- Natural-number powers scale the algebraic writhe linearly. -/
@[simp]
theorem braidWrithe_pow {n : ℕ} (b : BraidGroup n) (k : ℕ) :
    braidWrithe (b ^ k) = (k : ℤ) * braidWrithe b := by
  simp [braidWrithe_def]

/-- Integer powers scale the algebraic writhe linearly. -/
@[simp]
theorem braidWrithe_zpow {n : ℕ} (b : BraidGroup n) (k : ℤ) :
    braidWrithe (b ^ k) = k * braidWrithe b := by
  simp [braidWrithe_def]

/-- Adjoining an uncrossed top strand preserves the algebraic writhe. -/
@[simp]
theorem braidWrithe_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) :
    braidWrithe (strandIncl b) = braidWrithe b := by
  rw [braidWrithe_def, braidWrithe_def]
  exact congrArg Multiplicative.toAdd (exponentSum_strandIncl b)

/-- Conjugation preserves the algebraic writhe of a braid. -/
theorem braidWrithe_conj {n : ℕ} (b c : BraidGroup n) :
    braidWrithe (c * b * c⁻¹) = braidWrithe b := by
  simp only [braidWrithe_mul, braidWrithe_inv]
  ring

/-- The algebraic writhe of the braid represented by a braid word equals the sum of its crossing
signs. -/
theorem braidWrithe_toBraid {n : ℕ} (w : BraidWord n) :
    braidWrithe w.toBraid = (w.map fun x ↦ (x.2 : ℤ)).sum := by
  induction w with
  | nil =>
    simp [BraidWord.toBraid_nil]
  | cons x xs ih =>
    rw [BraidWord.toBraid_cons, braidWrithe_mul, braidWrithe_zpow, braidWrithe_sigma,
      mul_one, List.map_cons, List.sum_cons, ih]

/-- **Markov move I (conjugation) preserves the algebraic writhe exponent.** -/
@[simp]
theorem writheExponent_conjugation_invariant {n : ℕ} (b c : BraidGroup (n + 1)) :
    writheExponent ⟨n, c * b * c⁻¹⟩ = writheExponent ⟨n, b⟩ :=
  braidWrithe_conj b c

/-- Positive stabilization increases the algebraic writhe exponent by `1`. -/
@[simp]
theorem writheExponent_stabilize {n : ℕ} (b : BraidGroup (n + 1)) :
    writheExponent ⟨n + 1, strandIncl b * sigma (Fin.last n)⟩ = writheExponent ⟨n, b⟩ + 1 := by
  simp [writheExponent_def]

/-- Negative stabilization decreases the algebraic writhe exponent by `1`. -/
@[simp]
theorem writheExponent_stabilizeInv {n : ℕ} (b : BraidGroup (n + 1)) :
    writheExponent ⟨n + 1, strandIncl b * (sigma (Fin.last n))⁻¹⟩ =
      writheExponent ⟨n, b⟩ - 1 := by
  simp [writheExponent_def, sub_eq_add_neg]

/-- **Markov move II (signed stabilization) shifts the algebraic writhe exponent by the crossing
sign `ε ∈ {±1}`.** -/
theorem writheExponent_stabilization_shift {n : ℕ} (b : BraidGroup (n + 1)) (ε : ℤˣ) :
    writheExponent ⟨n + 1, strandIncl b * sigma (Fin.last n) ^ (ε : ℤ)⟩ =
      writheExponent ⟨n, b⟩ + (ε : ℤ) := by
  simp [writheExponent_def]

/-- Under any single generating Markov move `IsMarkovMove β γ`, the algebraic writhe changes by
`0` (conjugation), `+1` (positive stabilization), or `-1` (negative stabilization). -/
theorem writheExponent_isMarkovMove_cases {β γ : MarkovBraid} (h : IsMarkovMove β γ) :
    writheExponent β = writheExponent γ ∨
      writheExponent β = writheExponent γ + 1 ∨
      writheExponent β = writheExponent γ - 1 := by
  cases h with
  | conj b c => left; exact writheExponent_conjugation_invariant b c
  | stabilize b => right; left; exact writheExponent_stabilize b
  | stabilizeInv b => right; right; exact writheExponent_stabilizeInv b

/-- The determinant of the reduced Burau representation at any unit `t : Rˣ` equals
`(-t)^(braidWrithe b)`. -/
theorem det_reducedBurauCol {R : Type*} [CommRing R] {n : ℕ} (t : Rˣ) (b : BraidGroup n) :
    Matrix.GeneralLinearGroup.det (reducedBurauCol n t b : GL (Fin (n - 1)) R) =
      (-t) ^ braidWrithe b := by
  refine BraidGroup.sigma_induction_on
    (p := fun b ↦ Matrix.GeneralLinearGroup.det (reducedBurauCol n t b : GL (Fin (n - 1)) R) =
      (-t) ^ braidWrithe b)
    b (fun i ↦ ?_) ?_ (fun b₁ b₂ ih₁ ih₂ ↦ ?_) (fun b₁ ih ↦ ?_)
  · ext
    simp [Matrix.GeneralLinearGroup.det, reducedBurauCol_sigma, coe_reducedBurauColGL,
      det_reducedBurauColMatrix]
  · simp
  · rw [map_mul, map_mul, ih₁, ih₂, braidWrithe_mul, _root_.zpow_add]
  · rw [map_inv, map_inv, ih, braidWrithe_inv, _root_.zpow_neg]

/-- The determinant of the unreduced Burau Laurent matrix of `b` is `(-T)^(braidWrithe b)`. -/
theorem det_unreducedBurauMatrix {R : Type*} [CommRing R] {n : ℕ} (b : BraidGroup n) :
    (unreducedBurauMatrix (R := R) b).det =
      ((((-genericUnit R) ^ braidWrithe b : R[T;T⁻¹]ˣ)) : R[T;T⁻¹]) := by
  have h := congrArg Units.val (det_burau (genericUnit R) b)
  simpa only [unreducedBurauMatrix_def, Matrix.GeneralLinearGroup.val_det_apply,
    braidWrithe_def] using h

/-- The determinant of the reduced Burau Laurent matrix of `b` is `(-T)^(braidWrithe b)`. -/
theorem det_reducedBurauMatrix {R : Type*} [CommRing R] {n : ℕ} (b : BraidGroup n) :
    (reducedBurauMatrix (R := R) b).det =
      ((((-genericUnit R) ^ braidWrithe b : R[T;T⁻¹]ˣ)) : R[T;T⁻¹]) := by
  have h := congrArg Units.val (det_reducedBurauCol (genericUnit R) b)
  simpa only [reducedBurauMatrix_def, Matrix.GeneralLinearGroup.val_det_apply] using h

/-- The sign of the induced strand permutation of a braid equals `(-1)^(braidWrithe b)`. -/
theorem sign_permHom_eq_neg_one_zpow_braidWrithe {n : ℕ} (b : BraidGroup n) :
    Equiv.Perm.sign (permHom n b) = (-1 : ℤˣ) ^ braidWrithe b := by
  refine BraidGroup.sigma_induction_on
    (p := fun b ↦ Equiv.Perm.sign (permHom n b) = (-1 : ℤˣ) ^ braidWrithe b)
    b (fun i ↦ ?_) ?_ (fun b₁ b₂ ih₁ ih₂ ↦ ?_) (fun b₁ ih ↦ ?_)
  · rw [permHom_sigma, transposition_eq_swap,
      Equiv.Perm.sign_swap (strand_ne_strandSucc i), braidWrithe_sigma, zpow_one]
  · simp
  · rw [map_mul, map_mul, ih₁, ih₂, braidWrithe_mul, _root_.zpow_add]
  · rw [map_inv, map_inv, ih, braidWrithe_inv, _root_.zpow_neg]

/-- On any `MarkovBraid`, `(-1)^(writheExponent β)` equals the sign of its induced strand
permutation. -/
theorem neg_one_zpow_writheExponent_eq_sign_perm (β : MarkovBraid) :
    (-1 : ℤˣ) ^ writheExponent β = Equiv.Perm.sign (permHom (β.predStrands + 1) β.braid) :=
  (sign_permHom_eq_neg_one_zpow_braidWrithe β.braid).symm

end WritheHomomorphism

/-! ### Closure component count, symmetric-group cycles, and parity laws -/

section ClosureComponents

/-- **The closure component count of a Markov braid equals the number of cycles (including
fixed points) of its induced symmetric-group permutation.** -/
theorem closure_componentCount_permCycles_eq (β : MarkovBraid) :
    β.componentCount = (permHom (β.predStrands + 1) β.braid).partition.parts.card := by
  rw [MarkovBraid.componentCount_eq_orbitCount]
  exact Equiv.Perm.orbitCount_eq_card_parts_partition (permHom (β.predStrands + 1) β.braid)

/-- The closure component count equals the cardinality of the full cycle-type multiset of the
induced permutation. -/
theorem closure_componentCount_eq_card_fullCycleType (β : MarkovBraid) :
    β.componentCount = (permHom (β.predStrands + 1) β.braid).fullCycleType.card := by
  rw [closure_componentCount_permCycles_eq, Equiv.Perm.fullCycleType_def]

/-- The closure component count decomposes as the number of nontrivial cycles (`cycleType.card`)
plus the number of fixed strands of the induced permutation. -/
theorem closure_componentCount_eq_cycleType_add_fixedPoints (β : MarkovBraid) :
    β.componentCount =
      (permHom (β.predStrands + 1) β.braid).cycleType.card +
        Fintype.card
          {x : Fin (β.predStrands + 1) // permHom (β.predStrands + 1) β.braid x = x} := by
  rw [closure_componentCount_permCycles_eq, Equiv.Perm.card_parts_partition,
    Equiv.Perm.card_subtype_apply_eq]

/-- Explicit bijection between the closure components of a Markov braid and the disjoint union of
the nontrivial cycle factors and fixed strands of its induced permutation. -/
def closureComponentsEquivCycleFactorsSumFixedPoints (β : MarkovBraid) :
    β.Components ≃
      (permHom (β.predStrands + 1) β.braid).cycleFactorsFinset ⊕
        {x : Fin (β.predStrands + 1) // permHom (β.predStrands + 1) β.braid x = x} :=
  Equiv.Perm.orbitQuotientEquivCycleFactorsSumFixedPoints (permHom (β.predStrands + 1) β.braid)

/-- The closure component count equals `Nat.card β.Components`. -/
theorem closure_componentCount_eq_natCard_components (β : MarkovBraid) :
    β.componentCount = Nat.card β.Components := by
  rw [MarkovBraid.componentCount_eq_orbitCount]
  exact orbitCount_def (permHom (β.predStrands + 1) β.braid)

/-- Every braid closure has at least one component. -/
theorem closure_componentCount_pos (β : MarkovBraid) : 0 < β.componentCount := by
  rw [MarkovBraid.componentCount_eq_orbitCount]
  exact Equiv.Perm.orbitCount_pos (permHom (β.predStrands + 1) β.braid)

/-- The closure of a braid on `n + 1` strands has at most `n + 1` components. -/
theorem closure_componentCount_le_strands (β : MarkovBraid) :
    β.componentCount ≤ β.predStrands + 1 := by
  rw [MarkovBraid.componentCount_eq_orbitCount]
  have h := Equiv.Perm.orbitCount_le_card (permHom (β.predStrands + 1) β.braid)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using h

/-- A closed braid is a knot (has exactly one component) if and only if its induced permutation
acts transitively as a single cycle on all strands. -/
theorem closure_componentCount_eq_one_iff_sameCycle (β : MarkovBraid) :
    β.componentCount = 1 ↔
      ∀ x y : Fin (β.predStrands + 1), (permHom (β.predStrands + 1) β.braid).SameCycle x y := by
  have hpos := closure_componentCount_pos β
  rw [MarkovBraid.componentCount_eq_orbitCount] at hpos ⊢
  constructor
  · intro h
    exact (orbitCount_le_one_iff (σ := permHom (β.predStrands + 1) β.braid)).mp h.le
  · intro h
    have hle := (orbitCount_le_one_iff (σ := permHom (β.predStrands + 1) β.braid)).mpr h
    omega

/-- Adding an uncrossed strand increases the closure component count by `1`. -/
theorem componentCount_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) :
    MarkovBraid.componentCount ⟨n + 1, strandIncl b⟩ =
      MarkovBraid.componentCount ⟨n, b⟩ + 1 := by
  rw [MarkovBraid.componentCount_eq_orbitCount, MarkovBraid.componentCount_eq_orbitCount]
  exact (orbitCount_add_one_eq_of_semiconj
    (f := (Fin.castSucc : Fin (n + 1) → Fin (n + 2))) (p := Fin.last (n + 1))
    (σ := permHom (n + 1) b) (τ := permHom (n + 2) (strandIncl b))
    (Fin.castSucc_injective _) (fun i ↦ (Fin.castSucc_lt_last i).ne)
    (fun _ hy ↦ Fin.eq_castSucc_of_ne_last hy)
    (fun i ↦ (permHom_strandIncl_castSucc b i).symm)).symm

/-- Markov-equivalent braids have equal cycle counts and Reidemeister-equivalent oriented
closures for any representing braid words. -/
theorem markovEquiv_permCycles_and_reidemeisterEquiv {β γ : MarkovBraid} (h : MarkovEquiv β γ)
    {w : BraidWord (β.predStrands + 1)} {w' : BraidWord (γ.predStrands + 1)}
    (hw : w.toBraid = β.braid) (hw' : w'.toBraid = γ.braid) :
    (permHom (β.predStrands + 1) β.braid).partition.parts.card =
        (permHom (γ.predStrands + 1) γ.braid).partition.parts.card ∧
      OrientedPDCode.ReidemeisterEquiv w.closure w'.closure :=
  ⟨by rw [← closure_componentCount_permCycles_eq, ← closure_componentCount_permCycles_eq,
      h.componentCount_eq],
   h.reidemeisterEquiv_closure hw hw'⟩

/-- Every generating Markov move induces an explicit bijection on closure components, witnessing
invariance of the component count at the level of sets. -/
theorem exists_componentsEquiv_of_isMarkovMove {β γ : MarkovBraid} (h : IsMarkovMove β γ) :
    Nonempty (β.Components ≃ γ.Components) := by
  cases h with
  | conj b c => exact ⟨(MarkovBraid.conjComponentsEquiv b c).symm⟩
  | stabilize b => exact ⟨(MarkovBraid.stabilizeComponentsEquiv b).symm⟩
  | stabilizeInv b => exact ⟨(MarkovBraid.stabilizeInvComponentsEquiv b).symm⟩

/-- Every Markov equivalence induces a bijection between closure component sets. -/
theorem exists_componentsEquiv_of_markovEquiv {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    Nonempty (β.Components ≃ γ.Components) :=
  h.induction (fun hm ↦ exists_componentsEquiv_of_isMarkovMove hm)
    (fun _ ↦ ⟨Equiv.refl _⟩)
    (fun _ ⟨e⟩ ↦ ⟨e.symm⟩)
    (fun _ _ ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩)

/-- **Writhe–strand–component parity law**: for every braid closure `β`,
`(-1)^(w + p) = (-1)^(c - 1)`, where `w = writheExponent β`, `p = β.predStrands`, and
`c = β.componentCount`. -/
theorem writheExponent_add_predStrands_parity (β : MarkovBraid) :
    (-1 : ℤˣ) ^ (writheExponent β + (β.predStrands : ℤ)) =
      (-1 : ℤˣ) ^ (β.componentCount - 1) := by
  have hsign1 := neg_one_zpow_writheExponent_eq_sign_perm β
  have hsign2 := Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount
    (permHom (β.predStrands + 1) β.braid)
  simp only [Fintype.card_fin] at hsign2
  rw [← MarkovBraid.componentCount_eq_orbitCount] at hsign2
  have hpos : 1 ≤ β.componentCount := closure_componentCount_pos β
  have hle : β.componentCount ≤ β.predStrands + 1 := closure_componentCount_le_strands β
  have heq : (-1 : ℤˣ) ^ writheExponent β =
      (-1 : ℤˣ) ^ ((β.predStrands + 1 - β.componentCount : ℕ) : ℤ) := by
    rw [hsign1, hsign2, zpow_natCast]
  rw [_root_.zpow_add, heq, ← _root_.zpow_add]
  have hdiff : ((β.predStrands + 1 - β.componentCount : ℕ) : ℤ) + (β.predStrands : ℤ) =
      ((β.componentCount - 1 : ℕ) : ℤ) + 2 * ((β.predStrands + 1 - β.componentCount : ℕ) : ℤ) := by
    omega
  rw [hdiff, _root_.zpow_add, _root_.zpow_mul, zpow_two, neg_one_mul, neg_neg, _root_.one_zpow,
    mul_one, zpow_natCast]

/-- Changing the sign of a single crossing in a braid preserves the number of components of its
closure, since a transposition is its own inverse. -/
theorem componentCount_mul_sigma_eq_mul_sigma_inv {n : ℕ} (b c : BraidGroup (n + 1)) (i : Fin n) :
    MarkovBraid.componentCount ⟨n, b * sigma (n := n + 1) i * c⟩ =
      MarkovBraid.componentCount ⟨n, b * (sigma (n := n + 1) i)⁻¹ * c⟩ := by
  rw [MarkovBraid.componentCount_eq_orbitCount, MarkovBraid.componentCount_eq_orbitCount]
  have hinv :
      permHom (n + 1) (sigma (n := n + 1) i)⁻¹ = permHom (n + 1) (sigma (n := n + 1) i) := by
    rw [map_inv, permHom_sigma, transposition_eq_swap, Equiv.swap_inv]
  simp only [map_mul, hinv]

/-- Smoothing a crossing in a skein triple flips the parity of the closure component count:
`(-1)^(c₊ - 1) = -(-1)^(c₀ - 1)`. -/
theorem neg_one_pow_componentCount_skein_flip {n : ℕ} (b c : BraidGroup (n + 1)) (i : Fin n) :
    (-1 : ℤ) ^ (MarkovBraid.componentCount ⟨n, b * sigma (n := n + 1) i * c⟩ - 1) =
      -((-1 : ℤ) ^ (MarkovBraid.componentCount ⟨n, b * c⟩ - 1)) := by
  have h1 := writheExponent_add_predStrands_parity ⟨n, b * sigma (n := n + 1) i * c⟩
  have h2 := writheExponent_add_predStrands_parity ⟨n, b * c⟩
  have hw : writheExponent ⟨n, b * sigma (n := n + 1) i * c⟩ + (n : ℤ) =
      (writheExponent ⟨n, b * c⟩ + (n : ℤ)) + 1 := by
    simp only [writheExponent_def, braidWrithe_mul, braidWrithe_sigma]
    ring
  rw [hw, _root_.zpow_add, zpow_one, h2] at h1
  have hu := congrArg Units.val h1
  simpa only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_neg, Units.val_one,
    mul_neg_one] using hu.symm

end ClosureComponents

/-! ### Canonical low-strand braid models and non-vacuity witnesses -/

section CanonicalBraids

/-- The trivial `1`-strand braid, whose closure is the unknot. -/
def unknotBraid : MarkovBraid := ⟨0, (1 : BraidGroup 1)⟩

/-- Definitional unfolding of `unknotBraid`. -/
theorem unknotBraid_def : unknotBraid = ⟨0, (1 : BraidGroup 1)⟩ := (rfl)

/-- The positively stabilized `2`-strand unknot braid `σ₀ ∈ B_2`. -/
def stabilizedUnknotBraid : MarkovBraid := ⟨1, sigma (n := 2) 0⟩

/-- Definitional unfolding of `stabilizedUnknotBraid`. -/
theorem stabilizedUnknotBraid_def : stabilizedUnknotBraid = ⟨1, sigma (n := 2) 0⟩ := (rfl)

/-- The trivial `2`-strand braid, whose closure is the `2`-component unlink. -/
def unlinkTwoBraid : MarkovBraid := ⟨1, (1 : BraidGroup 2)⟩

/-- Definitional unfolding of `unlinkTwoBraid`. -/
theorem unlinkTwoBraid_def : unlinkTwoBraid = ⟨1, (1 : BraidGroup 2)⟩ := (rfl)

/-- The positive Hopf link braid `σ₀² ∈ B_2`. -/
def hopfLinkBraid : MarkovBraid := ⟨1, sigma (n := 2) 0 ^ 2⟩

/-- Definitional unfolding of `hopfLinkBraid`. -/
theorem hopfLinkBraid_def : hopfLinkBraid = ⟨1, sigma (n := 2) 0 ^ 2⟩ := (rfl)

/-- The negative Hopf link braid `σ₀⁻² ∈ B_2`. -/
def negHopfLinkBraid : MarkovBraid := ⟨1, (sigma (n := 2) 0)⁻¹ ^ 2⟩

/-- Definitional unfolding of `negHopfLinkBraid`. -/
theorem negHopfLinkBraid_def : negHopfLinkBraid = ⟨1, (sigma (n := 2) 0)⁻¹ ^ 2⟩ := (rfl)

/-- The right-handed trefoil braid `σ₀³ ∈ B_2`. -/
def trefoilBraid : MarkovBraid := ⟨1, sigma (n := 2) 0 ^ 3⟩

/-- Definitional unfolding of `trefoilBraid`. -/
theorem trefoilBraid_def : trefoilBraid = ⟨1, sigma (n := 2) 0 ^ 3⟩ := (rfl)

/-- The left-handed trefoil braid `σ₀⁻³ ∈ B_2`. -/
def leftTrefoilBraid : MarkovBraid := ⟨1, (sigma (n := 2) 0)⁻¹ ^ 3⟩

/-- Definitional unfolding of `leftTrefoilBraid`. -/
theorem leftTrefoilBraid_def : leftTrefoilBraid = ⟨1, (sigma (n := 2) 0)⁻¹ ^ 3⟩ := (rfl)

/-- The figure-eight knot braid `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹ ∈ B_3`. -/
def figureEightBraid : MarkovBraid :=
  ⟨2, sigma (n := 3) 0 * (sigma (n := 3) 1)⁻¹ * sigma (n := 3) 0 * (sigma (n := 3) 1)⁻¹⟩

/-- Definitional unfolding of `figureEightBraid`. -/
theorem figureEightBraid_def :
    figureEightBraid =
      ⟨2, sigma (n := 3) 0 * (sigma (n := 3) 1)⁻¹ * sigma (n := 3) 0 * (sigma (n := 3) 1)⁻¹⟩ :=
  (rfl)

/-- Explicit `1 × 1` reduced Burau Laurent matrix of `σ₀ ∈ B_2`. -/
theorem reducedBurauMatrix_two_sigma {R : Type*} [CommRing R] :
    reducedBurauMatrix (R := R) (sigma (n := 2) 0) = !![-(T 1 : R[T;T⁻¹])] := by
  rw [reducedBurauMatrix_sigma, reducedBurauColMatrix_two]

/-- Explicit `2 × 2` reduced Burau Laurent matrices of `σ₀, σ₁ ∈ B_3`. -/
theorem reducedBurauMatrix_three_sigma {R : Type*} [CommRing R] :
    reducedBurauMatrix (R := R) (sigma (n := 3) 0) = !![-(T 1 : R[T;T⁻¹]), T 1; 0, 1] ∧
      reducedBurauMatrix (R := R) (sigma (n := 3) 1) = !![1, 0; 1, -(T 1 : R[T;T⁻¹])] := by
  rw [reducedBurauMatrix_sigma, reducedBurauMatrix_sigma]
  exact ⟨reducedBurauColMatrix_three_zero (T 1), reducedBurauColMatrix_three_one (T 1)⟩

/-- Algebraic writhe exponent of `unknotBraid` (`0`). -/
@[simp]
theorem writheExponent_unknotBraid : writheExponent unknotBraid = 0 := by
  simp [unknotBraid, writheExponent_def]

/-- Algebraic writhe exponent of `stabilizedUnknotBraid` (`1`). -/
@[simp]
theorem writheExponent_stabilizedUnknotBraid : writheExponent stabilizedUnknotBraid = 1 := by
  simp [stabilizedUnknotBraid, writheExponent_def]

/-- Algebraic writhe exponent of `unlinkTwoBraid` (`0`). -/
@[simp]
theorem writheExponent_unlinkTwoBraid : writheExponent unlinkTwoBraid = 0 := by
  simp [unlinkTwoBraid, writheExponent_def]

/-- Algebraic writhe exponent of `hopfLinkBraid` (`2`). -/
@[simp]
theorem writheExponent_hopfLinkBraid : writheExponent hopfLinkBraid = 2 := by
  simp [hopfLinkBraid, writheExponent_def]

/-- Algebraic writhe exponent of `negHopfLinkBraid` (`-2`). -/
@[simp]
theorem writheExponent_negHopfLinkBraid : writheExponent negHopfLinkBraid = -2 := by
  simp [negHopfLinkBraid, writheExponent_def]

/-- Algebraic writhe exponent of `trefoilBraid` (`3`). -/
@[simp]
theorem writheExponent_trefoilBraid : writheExponent trefoilBraid = 3 := by
  simp [trefoilBraid, writheExponent_def]

/-- Algebraic writhe exponent of `leftTrefoilBraid` (`-3`). -/
@[simp]
theorem writheExponent_leftTrefoilBraid : writheExponent leftTrefoilBraid = -3 := by
  simp [leftTrefoilBraid, writheExponent_def]

/-- Algebraic writhe exponent of `figureEightBraid` (`0`). -/
@[simp]
theorem writheExponent_figureEightBraid : writheExponent figureEightBraid = 0 := by
  simp [figureEightBraid, writheExponent_def]

/-- Closure component count of `unknotBraid` (`1`). -/
@[simp]
theorem componentCount_unknotBraid : unknotBraid.componentCount = 1 := by
  simp [unknotBraid]

/-- Closure component count of `stabilizedUnknotBraid` (`1`). -/
@[simp]
theorem componentCount_stabilizedUnknotBraid : stabilizedUnknotBraid.componentCount = 1 := by
  have h : MarkovEquiv stabilizedUnknotBraid unknotBraid := markovEquiv_sigma_last_one_one
  rw [h.componentCount_eq, componentCount_unknotBraid]

/-- Closure component count of `unlinkTwoBraid` (`2`). -/
@[simp]
theorem componentCount_unlinkTwoBraid : unlinkTwoBraid.componentCount = 2 := by
  simp [unlinkTwoBraid]

/-- Closure component count of `hopfLinkBraid` (`2`). -/
@[simp]
theorem componentCount_hopfLinkBraid : hopfLinkBraid.componentCount = 2 := by
  have h : permHom 2 (sigma (n := 2) 0 ^ 2) = 1 := by
    rw [map_pow, permHom_sigma, sq, transposition_mul_self]
  rw [hopfLinkBraid_def, MarkovBraid.componentCount_eq_orbitCount, h, orbitCount_one,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Closure component count of `negHopfLinkBraid` (`2`). -/
@[simp]
theorem componentCount_negHopfLinkBraid : negHopfLinkBraid.componentCount = 2 := by
  have h : permHom 2 ((sigma (n := 2) 0)⁻¹ ^ 2) = 1 := by
    rw [map_pow, map_inv, permHom_sigma, transposition_eq_swap, Equiv.swap_inv, sq,
      Equiv.swap_mul_self]
  rw [negHopfLinkBraid_def, MarkovBraid.componentCount_eq_orbitCount, h, orbitCount_one,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Closure component count of `trefoilBraid` (`1`). -/
@[simp]
theorem componentCount_trefoilBraid : trefoilBraid.componentCount = 1 := by
  have h : permHom 2 (sigma (n := 2) 0 ^ 3) = permHom 2 (sigma (n := 2) 0) := by
    rw [map_pow, permHom_sigma, pow_succ, sq, transposition_mul_self, one_mul]
  have hc : trefoilBraid.componentCount = stabilizedUnknotBraid.componentCount := by
    rw [trefoilBraid_def, stabilizedUnknotBraid_def, MarkovBraid.componentCount_eq_orbitCount,
      MarkovBraid.componentCount_eq_orbitCount, h]
  rw [hc, componentCount_stabilizedUnknotBraid]

/-- Closure component count of `leftTrefoilBraid` (`1`). -/
@[simp]
theorem componentCount_leftTrefoilBraid : leftTrefoilBraid.componentCount = 1 := by
  have h : permHom 2 ((sigma (n := 2) 0)⁻¹ ^ 3) = permHom 2 (sigma (n := 2) 0) := by
    rw [map_pow, map_inv, permHom_sigma, transposition_eq_swap, Equiv.swap_inv, pow_succ, sq,
      Equiv.swap_mul_self, one_mul]
  have hc : leftTrefoilBraid.componentCount = stabilizedUnknotBraid.componentCount := by
    rw [leftTrefoilBraid_def, stabilizedUnknotBraid_def, MarkovBraid.componentCount_eq_orbitCount,
      MarkovBraid.componentCount_eq_orbitCount, h]
  rw [hc, componentCount_stabilizedUnknotBraid]

/-- Closure component count of `figureEightBraid` (`1`). -/
@[simp]
theorem componentCount_figureEightBraid : figureEightBraid.componentCount = 1 := by
  rw [closure_componentCount_eq_one_iff_sameCycle]
  let σ : Equiv.Perm (Fin 3) := permHom 3 figureEightBraid.braid
  have hσ : σ = Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 *
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 := by
    simp [σ, figureEightBraid, map_mul, map_inv, permHom_sigma,
      transposition_eq_swap_castSucc_succ, Fin.castSucc, Fin.succ]
  have h0 : σ 0 = 2 := by rw [hσ]; decide
  have h2 : σ 2 = 1 := by rw [hσ]; decide
  have h02 : σ.SameCycle 0 2 := ⟨1, by simpa using h0⟩
  have h21 : σ.SameCycle 2 1 := ⟨1, by simpa using h2⟩
  have h01 : σ.SameCycle 0 1 := h02.trans h21
  intro x y
  fin_cases x <;> fin_cases y
  · exact Equiv.Perm.SameCycle.refl σ 0
  · exact h01
  · exact h02
  · exact h01.symm
  · exact Equiv.Perm.SameCycle.refl σ 1
  · exact h21.symm
  · exact h02.symm
  · exact h21
  · exact Equiv.Perm.SameCycle.refl σ 2

/-- Non-vacuity witness: the positive Hopf link and the unknot are not Markov equivalent,
separated by their closure component counts (`2 ≠ 1`). -/
theorem not_markovEquiv_hopfLink_unknot : ¬ MarkovEquiv hopfLinkBraid unknotBraid := by
  intro h
  have hc := h.componentCount_eq
  simp only [componentCount_hopfLinkBraid, componentCount_unknotBraid] at hc
  omega

/-- Non-vacuity witness: the trefoil and the `2`-component unlink are not Markov equivalent,
separated by their closure component counts (`1 ≠ 2`). -/
theorem not_markovEquiv_trefoil_unlinkTwo : ¬ MarkovEquiv trefoilBraid unlinkTwoBraid := by
  intro h
  have hc := h.componentCount_eq
  simp only [componentCount_trefoilBraid, componentCount_unlinkTwoBraid] at hc
  omega

end CanonicalBraids

end KnotTheory.BraidMarkovInterop
