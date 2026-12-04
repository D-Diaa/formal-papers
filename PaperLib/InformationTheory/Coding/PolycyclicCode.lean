/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.CyclicCode
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Polycyclic Codes, Sequential Duality, and Annihilator Duals

Algebraic theory of polycyclic and sequential linear codes on `Fin n` over commutative rings and
fields, extending `PaperLib.InformationTheory.Coding.CyclicCode` and
`TauCeti.InformationTheory.Coding.EuclideanDual`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

1. **Right polycyclic shift & `IsPolycyclicCode`**: left `R`-linear endomorphism
   `PaperLib.InformationTheory.Coding.polycyclicShift` over an arbitrary semiring `R`, coordinate
   evaluations, specialization at `Pi.single 0 1` to `TauCeti.cyclicShift`, and
   `PaperLib.InformationTheory.Coding.IsPolycyclicCode`.
2. **Left sequential shift & López-Permouth Euclidean duality**: right-adjoint linear
   endomorphism `PaperLib.InformationTheory.Coding.sequentialShift`,
   `PaperLib.InformationTheory.Coding.IsSequentialCode`, dot-product adjointness
   `PaperLib.InformationTheory.Coding.dotProduct_polycyclicShift_eq_sequentialShift`, Euclidean
   duality transfer
   `PaperLib.InformationTheory.Coding.IsPolycyclicCode.euclideanDual_isSequentialCode`, and
   `PaperLib.InformationTheory.Coding.isPolycyclicCode_iff_euclideanDual_isSequentialCode`.
3. **Quotient ring characterization**: monic modulus polynomial
   `PaperLib.InformationTheory.Coding.polycyclicModPoly`,
   `PaperLib.InformationTheory.Coding.codewordToPoly_polycyclicShift`, `R`-linear isomorphism
   `PaperLib.InformationTheory.Coding.polycyclicQuotientEquiv` onto
   `R[X] ⧸ Ideal.span {polycyclicModPoly n a}`, and
   `PaperLib.InformationTheory.Coding.isPolycyclicCode_iff_exists_ideal`.
4. **Generator-polynomial polycyclic codes**:
   `PaperLib.InformationTheory.Coding.polycyclicCodeOfGenPoly`, remainder and divisibility
   membership criteria, antitonicity, principal-ideal generation over a field
   `PaperLib.InformationTheory.Coding.exists_monic_dvd_polycyclicCodeOfGenPoly_eq`, and
   `PaperLib.InformationTheory.Coding.finrank_polycyclicCodeOfGenPoly`.
5. **Annihilator inner product, Gram matrix & dual-containment**: symmetric bilinear form
   `PaperLib.InformationTheory.Coding.annihilatorInner`, nondegeneracy when `a 0` is a unit,
   `PaperLib.InformationTheory.Coding.annihilatorDual`, symmetric Gram matrix
   `PaperLib.InformationTheory.Coding.annihilatorGramMatrix`, involution over a field, and
   generator-polynomial criteria for duals, dual-containment, self-orthogonality, self-duality,
   and complementary (LCD) intersections.

## Main definitions

* `PaperLib.InformationTheory.Coding.polycyclicShift`,
  `PaperLib.InformationTheory.Coding.IsPolycyclicCode`: right `a`-polycyclic shift endomorphism
  and `a`-polycyclic linear codes over a semiring.
* `PaperLib.InformationTheory.Coding.sequentialShift`,
  `PaperLib.InformationTheory.Coding.IsSequentialCode`: left `b`-sequential shift endomorphism
  and `b`-sequential linear codes over a commutative semiring.
* `PaperLib.InformationTheory.Coding.polycyclicModPoly`,
  `PaperLib.InformationTheory.Coding.polycyclicQuotientEquiv`,
  `PaperLib.InformationTheory.Coding.polycyclicCodeOfGenPoly`: modulus polynomial `X ^ n - p(a)`,
  quotient-ring isomorphism, and generator-polynomial polycyclic codes.
* `PaperLib.InformationTheory.Coding.annihilatorInner`,
  `PaperLib.InformationTheory.Coding.annihilatorDual`,
  `PaperLib.InformationTheory.Coding.annihilatorGramMatrix`: symmetric annihilator bilinear form,
  annihilator dual code, and Gram matrix.

## Main results

* `PaperLib.InformationTheory.Coding.polycyclicShift_single_zero_one`,
  `PaperLib.InformationTheory.Coding.isPolycyclicCode_single_zero_one_iff`: specialization to
  ordinary cyclic shifts and cyclic codes.
* `PaperLib.InformationTheory.Coding.dotProduct_polycyclicShift_eq_sequentialShift`,
  `PaperLib.InformationTheory.Coding.IsPolycyclicCode.euclideanDual_isSequentialCode`,
  `PaperLib.InformationTheory.Coding.IsSequentialCode.euclideanDual_isPolycyclicCode`,
  `PaperLib.InformationTheory.Coding.isPolycyclicCode_iff_euclideanDual_isSequentialCode`:
  Euclidean dot-product adjointness and López-Permouth polycyclic–sequential duality.
* `PaperLib.InformationTheory.Coding.codewordToPoly_polycyclicShift`,
  `PaperLib.InformationTheory.Coding.polycyclicQuotientEquiv_polycyclicShift`,
  `PaperLib.InformationTheory.Coding.isPolycyclicCode_iff_exists_ideal`: quotient-ring ideal
  characterization of polycyclic codes.
* `PaperLib.InformationTheory.Coding.mem_polycyclicCodeOfGenPoly_iff_exists_modByMonic`,
  `PaperLib.InformationTheory.Coding.mem_polycyclicCodeOfGenPoly_iff_dvd`,
  `PaperLib.InformationTheory.Coding.exists_monic_dvd_polycyclicCodeOfGenPoly_eq`,
  `PaperLib.InformationTheory.Coding.finrank_polycyclicCodeOfGenPoly`: divisibility membership,
  monic generator existence over a field, and dimension formula `n - g.natDegree`.
* `PaperLib.InformationTheory.Coding.annihilatorInner_nondegenerate_of_isUnit`,
  `PaperLib.InformationTheory.Coding.isPolycyclicCode_annihilatorDual`,
  `PaperLib.InformationTheory.Coding.mem_annihilatorDual_iff_mul_eq_zero`,
  `PaperLib.InformationTheory.Coding.isUnit_annihilatorGramMatrix_of_isUnit`,
  `PaperLib.InformationTheory.Coding.annihilatorDual_annihilatorDual`,
  `PaperLib.InformationTheory.Coding.isPolycyclicCode_iff_annihilatorDual`: nondegeneracy, Gram
  invertibility, and involution of annihilator duality.
* `PaperLib.InformationTheory.Coding.annihilatorDual_polycyclicCodeOfGenPoly`,
  `PaperLib.InformationTheory.Coding.annihilatorDual_le_polycyclicCodeOfGenPoly_iff`,
  `PaperLib.InformationTheory.Coding.polycyclicCodeOfGenPoly_le_annihilatorDual_iff`,
  `PaperLib.InformationTheory.Coding.annihilatorDual_eq_polycyclicCodeOfGenPoly_iff`,
  `PaperLib.InformationTheory.Coding.disjoint_annihilatorDual_polycyclicCodeOfGenPoly_iff`:
  generator-polynomial criteria for annihilator duals, self-orthogonality, self-duality, and LCD
  intersections.

## References

* S. R. López-Permouth, B. R. Parra-Avila, and S. Szabo, "Dual generalizations of the concept of
  cyclicity of codes", *Adv. Math. Commun.* **3** (2009), no. 3, 227–234,
  doi:10.3934/amc.2009.3.227.
* S. R. López-Permouth, H. Özadam, F. Özbudak, and S. Szabo, "Polycyclic codes over Galois rings
  with applications to repeated-root constacyclic codes", *Finite Fields Appl.* **19** (2013),
  16–38, doi:10.1016/j.ffa.2012.10.002.
* A. N. Alahmadi, S. T. Dougherty, A. Leroy, and P. Solé, "On the duality and the direction of
  polycyclic codes", *Adv. Math. Commun.* **10** (2016), no. 4, 921–929,
  doi:10.3934/amc.2016049.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  2003, ISBN 978-0-521-78280-7.
* S. Lin and D. J. Costello, Jr., *Error Control Coding*, 2nd ed., Pearson Prentice Hall, 2004,
  ISBN 978-0-13-042672-7.

## Tags

coding theory, polycyclic codes, sequential codes, annihilator dual, generator polynomial, LCD codes
-/

public section

open Finset Matrix Polynomial

namespace PaperLib.InformationTheory.Coding

open _root_.TauCeti

/-! ### Right polycyclic shift and `IsPolycyclicCode` -/

section PolycyclicShift

variable {R : Type*} [Semiring R]

/-- The right `a`-polycyclic shift endomorphism on `Fin n → R` over a semiring `R`. -/
@[expose] def polycyclicShift : (n : ℕ) → (Fin n → R) → (Fin n → R) →ₗ[R] (Fin n → R)
  | 0, _ => LinearMap.id
  | m + 1, a =>
    { toFun := fun v i ↦
        (if (i : ℕ) = 0 then 0 else v ((cyclicShiftPerm (m + 1)).symm i)) +
          v (Fin.last m) * a i
      map_add' := fun u v ↦ funext fun i ↦ by
        simp only [Pi.add_apply]; split_ifs
        · simp only [zero_add, add_mul]
        · rw [add_mul, add_add_add_comm]
      map_smul' := fun r v ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs
        · rw [zero_add, zero_add, mul_assoc]
        · rw [mul_add, mul_assoc] }

@[simp]
theorem polycyclicShift_zero (a : Fin 0 → R) : polycyclicShift 0 a = LinearMap.id := (rfl)

theorem polycyclicShift_def (m : ℕ) (a : Fin (m + 1) → R) :
    polycyclicShift (m + 1) a =
      { toFun := fun v i ↦
          (if (i : ℕ) = 0 then 0 else v ((cyclicShiftPerm (m + 1)).symm i)) +
            v (Fin.last m) * a i
        map_add' := (polycyclicShift (m + 1) a).map_add'
        map_smul' := (polycyclicShift (m + 1) a).map_smul' } := (rfl)

@[simp, grind =]
theorem polycyclicShift_apply_zero {m : ℕ} (a : Fin (m + 1) → R) (v : Fin (m + 1) → R) :
    polycyclicShift (m + 1) a v 0 = v (Fin.last m) * a 0 := by
  rw [polycyclicShift_def]
  change (if (0 : ℕ) = 0 then 0 else _) + v (Fin.last m) * a 0 = _
  split_ifs with h
  · exact zero_add _
  · exact absurd rfl h

@[simp, grind =]
theorem polycyclicShift_apply_succ {m : ℕ} (a : Fin (m + 1) → R) (v : Fin (m + 1) → R)
    (i : Fin m) :
    polycyclicShift (m + 1) a v i.succ = v i.castSucc + v (Fin.last m) * a i.succ := by
  rw [polycyclicShift_def]
  change (if (i.succ : ℕ) = 0 then 0 else v ((cyclicShiftPerm (m + 1)).symm i.succ)) +
    v (Fin.last m) * a i.succ = _
  split_ifs with h
  · exact absurd h (Nat.succ_ne_zero _)
  · rw [cyclicShiftPerm_symm_succ]

/-- At `a = Pi.single 0 1`, `polycyclicShift n a` coincides with `cyclicShift R n`. -/
@[simp]
theorem polycyclicShift_single_zero_one {n : ℕ} [NeZero n] :
    polycyclicShift n (Pi.single 0 1) = cyclicShift R n := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    refine LinearMap.ext fun v ↦ funext fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
    · rw [polycyclicShift_apply_zero, cyclicShift_apply_zero, Pi.single_eq_same, mul_one]
    · rw [polycyclicShift_apply_succ, cyclicShift_apply_succ,
        Pi.single_eq_of_ne (Fin.succ_ne_zero j), mul_zero, add_zero]

/-- A linear code `C : LinearCode R (Fin n)` is **`a`-polycyclic** if it is closed under
`polycyclicShift n a`. -/
@[expose] def IsPolycyclicCode {n : ℕ} (a : Fin n → R) (C : LinearCode R (Fin n)) : Prop :=
  ∀ v ∈ C, polycyclicShift n a v ∈ C

theorem isPolycyclicCode_def {n : ℕ} (a : Fin n → R) (C : LinearCode R (Fin n)) :
    IsPolycyclicCode a C ↔ ∀ v ∈ C, polycyclicShift n a v ∈ C := Iff.rfl

@[grind =]
theorem isPolycyclicCode_iff {n : ℕ} {a : Fin n → R} {C : LinearCode R (Fin n)} :
    IsPolycyclicCode a C ↔ ∀ v ∈ C, polycyclicShift n a v ∈ C := Iff.rfl

/-- Membership closure projection for `IsPolycyclicCode`. -/
theorem IsPolycyclicCode.polycyclicShift_mem {n : ℕ} {a : Fin n → R} {C : LinearCode R (Fin n)}
    (hC : IsPolycyclicCode a C) {v : Fin n → R} (hv : v ∈ C) :
    polycyclicShift n a v ∈ C :=
  hC v hv

/-- A linear code is `a`-polycyclic if and only if `C.map (polycyclicShift n a) ≤ C`. -/
theorem isPolycyclicCode_iff_map_le {n : ℕ} {a : Fin n → R} {C : LinearCode R (Fin n)} :
    IsPolycyclicCode a C ↔ C.map (polycyclicShift n a) ≤ C := by
  rw [isPolycyclicCode_iff, Submodule.map_le_iff_le_comap]; rfl

/-- The zero code `⊥` is `a`-polycyclic for every `a`. -/
theorem isPolycyclicCode_bot {n : ℕ} (a : Fin n → R) :
    IsPolycyclicCode a (⊥ : LinearCode R (Fin n)) := by
  intro v hv; rw [Submodule.mem_bot] at hv ⊢; rw [hv, map_zero]

/-- The full word space `⊤` is `a`-polycyclic for every `a`. -/
theorem isPolycyclicCode_top {n : ℕ} (a : Fin n → R) :
    IsPolycyclicCode a (⊤ : LinearCode R (Fin n)) := fun _ _ ↦ Submodule.mem_top

/-- A linear code is `(Pi.single 0 1)`-polycyclic if and only if it is cyclic. -/
theorem isPolycyclicCode_single_zero_one_iff {n : ℕ} [NeZero n] {C : LinearCode R (Fin n)} :
    IsPolycyclicCode (Pi.single 0 1) C ↔ IsCyclicCode C := by
  rw [isPolycyclicCode_iff, isCyclicCode_iff, polycyclicShift_single_zero_one]

end PolycyclicShift

/-! ### Left sequential shift, `IsSequentialCode`, and López-Permouth duality -/

section SequentialShift

variable {R : Type*} [CommSemiring R]

/-- The left `b`-sequential shift endomorphism on `Fin n → R` over a commutative semiring `R`. -/
@[expose] def sequentialShift : (n : ℕ) → (Fin n → R) → (Fin n → R) →ₗ[R] (Fin n → R)
  | 0, _ => LinearMap.id
  | m + 1, b =>
    { toFun := fun v i ↦
        if h : (i : ℕ) < m then v ⟨(i : ℕ) + 1, Nat.succ_lt_succ h⟩ else v ⬝ᵥ b
      map_add' := fun u v ↦ funext fun i ↦ by
        simp only [Pi.add_apply]; split_ifs with h
        · rfl
        · exact add_dotProduct u v b
      map_smul' := fun r v ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs with h
        · rfl
        · exact smul_dotProduct r v b }

@[simp]
theorem sequentialShift_zero (b : Fin 0 → R) : sequentialShift 0 b = LinearMap.id := (rfl)

theorem sequentialShift_def (m : ℕ) (b : Fin (m + 1) → R) :
    sequentialShift (m + 1) b =
      { toFun := fun v i ↦
          if h : (i : ℕ) < m then v ⟨(i : ℕ) + 1, Nat.succ_lt_succ h⟩ else v ⬝ᵥ b
        map_add' := (sequentialShift (m + 1) b).map_add'
        map_smul' := (sequentialShift (m + 1) b).map_smul' } := (rfl)

@[simp, grind =]
theorem sequentialShift_apply_castSucc {m : ℕ} (b : Fin (m + 1) → R) (v : Fin (m + 1) → R)
    (i : Fin m) :
    sequentialShift (m + 1) b v i.castSucc = v i.succ := by
  rw [sequentialShift_def]
  change (if h : (i.castSucc : ℕ) < m then _ else _) = _
  split_ifs with h
  · rfl
  · exact absurd i.2 h

@[simp, grind =]
theorem sequentialShift_apply_last {m : ℕ} (b : Fin (m + 1) → R) (v : Fin (m + 1) → R) :
    sequentialShift (m + 1) b v (Fin.last m) = v ⬝ᵥ b := by
  rw [sequentialShift_def]
  change (if h : (Fin.last m : ℕ) < m then _ else _) = _
  split_ifs with h
  · exact absurd h (lt_irrefl m)
  · rfl

/-- A linear code `C : LinearCode R (Fin n)` is **`b`-sequential** if it is closed under
`sequentialShift n b`. -/
@[expose] def IsSequentialCode {n : ℕ} (b : Fin n → R) (C : LinearCode R (Fin n)) : Prop :=
  ∀ v ∈ C, sequentialShift n b v ∈ C

theorem isSequentialCode_def {n : ℕ} (b : Fin n → R) (C : LinearCode R (Fin n)) :
    IsSequentialCode b C ↔ ∀ v ∈ C, sequentialShift n b v ∈ C := Iff.rfl

@[grind =]
theorem isSequentialCode_iff {n : ℕ} {b : Fin n → R} {C : LinearCode R (Fin n)} :
    IsSequentialCode b C ↔ ∀ v ∈ C, sequentialShift n b v ∈ C := Iff.rfl

/-- Membership closure projection for `IsSequentialCode`. -/
theorem IsSequentialCode.sequentialShift_mem {n : ℕ} {b : Fin n → R} {C : LinearCode R (Fin n)}
    (hC : IsSequentialCode b C) {v : Fin n → R} (hv : v ∈ C) :
    sequentialShift n b v ∈ C :=
  hC v hv

/-- A linear code is `b`-sequential if and only if `C.map (sequentialShift n b) ≤ C`. -/
theorem isSequentialCode_iff_map_le {n : ℕ} {b : Fin n → R} {C : LinearCode R (Fin n)} :
    IsSequentialCode b C ↔ C.map (sequentialShift n b) ≤ C := by
  rw [isSequentialCode_iff, Submodule.map_le_iff_le_comap]; rfl

/-- The zero code `⊥` is `b`-sequential for every `b`. -/
theorem isSequentialCode_bot {n : ℕ} (b : Fin n → R) :
    IsSequentialCode b (⊥ : LinearCode R (Fin n)) := by
  intro v hv; rw [Submodule.mem_bot] at hv ⊢; rw [hv, map_zero]

/-- The full word space `⊤` is `b`-sequential for every `b`. -/
theorem isSequentialCode_top {n : ℕ} (b : Fin n → R) :
    IsSequentialCode b (⊤ : LinearCode R (Fin n)) := fun _ _ ↦ Submodule.mem_top

/-- Over any commutative semiring `R`, `sequentialShift n a` is the Euclidean dot-product adjoint
of `polycyclicShift n a`. -/
theorem dotProduct_polycyclicShift_eq_sequentialShift (n : ℕ) (a u v : Fin n → R) :
    polycyclicShift n a u ⬝ᵥ v = u ⬝ᵥ sequentialShift n a v := by
  cases n with
  | zero => simp
  | succ m =>
    rw [dotProduct, Fin.sum_univ_succ, dotProduct, Fin.sum_univ_castSucc]
    simp only [polycyclicShift_apply_zero, polycyclicShift_apply_succ,
      sequentialShift_apply_castSucc, sequentialShift_apply_last]
    have hsum : (∑ i : Fin m, (u i.castSucc + u (Fin.last m) * a i.succ) * v i.succ) =
        (∑ i : Fin m, u i.castSucc * v i.succ) +
          ∑ i : Fin m, u (Fin.last m) * (v i.succ * a i.succ) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, dotProduct, Fin.sum_univ_succ, mul_add, Finset.mul_sum]; ring

end SequentialShift

section SequentialDuality

/-- Over any commutative ring `R`, the Euclidean dual of an `a`-polycyclic code is `a`-sequential.
-/
theorem IsPolycyclicCode.euclideanDual_isSequentialCode {R : Type*} [CommRing R] {n : ℕ}
    {a : Fin n → R} {C : LinearCode R (Fin n)} (hC : IsPolycyclicCode a C) :
    IsSequentialCode a (Submodule.euclideanDual C) := by
  intro v hv; rw [Submodule.mem_euclideanDual] at hv ⊢
  intro u hu; rw [← dotProduct_polycyclicShift_eq_sequentialShift]; exact hv _ (hC u hu)

/-- Over any commutative ring `R`, the Euclidean dual of an `a`-sequential code is `a`-polycyclic.
-/
theorem IsSequentialCode.euclideanDual_isPolycyclicCode {R : Type*} [CommRing R]
    {n : ℕ} {a : Fin n → R} {C : LinearCode R (Fin n)} (hC : IsSequentialCode a C) :
    IsPolycyclicCode a (Submodule.euclideanDual C) := by
  intro u hu; rw [Submodule.mem_euclideanDual'] at hu ⊢
  intro v hv; rw [dotProduct_polycyclicShift_eq_sequentialShift]; exact hu _ (hC v hv)

/-- **López-Permouth duality**: over a field `F`, a linear code is `a`-polycyclic if and only if
its Euclidean dual is `a`-sequential. -/
theorem isPolycyclicCode_iff_euclideanDual_isSequentialCode {F : Type*} [Field F] {n : ℕ}
    {a : Fin n → F} {C : LinearCode F (Fin n)} :
    IsPolycyclicCode a C ↔ IsSequentialCode a (Submodule.euclideanDual C) := by
  refine ⟨IsPolycyclicCode.euclideanDual_isSequentialCode, fun h ↦ ?_⟩
  have h' := IsSequentialCode.euclideanDual_isPolycyclicCode h
  rwa [Submodule.euclideanDual_euclideanDual] at h'

end SequentialDuality

/-! ### Quotient ring characterization and generator-polynomial polycyclic codes -/

noncomputable section QuotientAndGenPoly

section CommRing

variable {R : Type*} [CommRing R]

/-- The modulus polynomial `X ^ n - codewordToPoly a` for `a`-polycyclic codes of length `n`. -/
@[expose] def polycyclicModPoly (n : ℕ) (a : Fin n → R) : R[X] :=
  Polynomial.X ^ n - codewordToPoly a

theorem polycyclicModPoly_def (n : ℕ) (a : Fin n → R) :
    polycyclicModPoly n a = Polynomial.X ^ n - codewordToPoly a := (rfl)

/-- `polycyclicModPoly n a` is monic. -/
theorem monic_polycyclicModPoly {n : ℕ} (a : Fin n → R) :
    (polycyclicModPoly n a).Monic := by
  nontriviality R; rw [polycyclicModPoly_def]
  exact (Polynomial.monic_X_pow n).sub_of_left
    (by rw [Polynomial.degree_X_pow]; exact degree_codewordToPoly_lt a)

/-- Over a nontrivial commutative ring, `polycyclicModPoly n a` has degree `n`. -/
theorem degree_polycyclicModPoly [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    (polycyclicModPoly n a).degree = (n : WithBot ℕ) := by
  rw [polycyclicModPoly_def, Polynomial.degree_sub_eq_left_of_degree_lt
    (by rw [Polynomial.degree_X_pow]; exact degree_codewordToPoly_lt a), Polynomial.degree_X_pow]

/-- Over a nontrivial commutative ring, `polycyclicModPoly n a` has `natDegree` `n`. -/
theorem natDegree_polycyclicModPoly [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    (polycyclicModPoly n a).natDegree = n :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_polycyclicModPoly a)

private lemma codewordToPoly_polyToCodeword_mod [Nontrivial R] {n : ℕ}
    (a : Fin n → R) (p : R[X]) :
    codewordToPoly (polyToCodeword n (p %ₘ polycyclicModPoly n a)) =
      p %ₘ polycyclicModPoly n a :=
  codewordToPoly_polyToCodeword_of_degree_lt
    (by rw [← degree_polycyclicModPoly a]
        exact Polynomial.degree_modByMonic_lt p (monic_polycyclicModPoly a))

/-- Polynomial shift identity: `codewordToPoly (polycyclicShift n a v)` equals
`X * codewordToPoly v - C (v ⟨n - 1, _⟩) * polycyclicModPoly n a`. -/
theorem codewordToPoly_polycyclicShift {n : ℕ} [NeZero n] (a v : Fin n → R) :
    codewordToPoly (polycyclicShift n a v) =
      Polynomial.X * codewordToPoly v -
        Polynomial.C (v ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) *
          polycyclicModPoly n a := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    set c : R := v (Fin.last m)
    have hlast : (⟨m + 1 - 1, Nat.sub_lt (NeZero.pos (m + 1)) Nat.one_pos⟩ : Fin (m + 1)) =
        Fin.last m := Fin.ext rfl
    have hpoly : codewordToPoly (polycyclicShift (m + 1) a v) =
        codewordToPoly (cyclicShift R (m + 1) v) - Polynomial.C c + c • codewordToPoly a := by
      ext k
      rw [Polynomial.coeff_add, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply,
        smul_eq_mul]
      cases k with
      | zero =>
        change (codewordToPoly (polycyclicShift (m + 1) a v)).coeff (0 : Fin (m + 1)) =
          (codewordToPoly (cyclicShift R (m + 1) v)).coeff (0 : Fin (m + 1)) -
            (Polynomial.C c).coeff 0 + c * (codewordToPoly a).coeff (0 : Fin (m + 1))
        rw [coeff_codewordToPoly, coeff_codewordToPoly, coeff_codewordToPoly,
          polycyclicShift_apply_zero, cyclicShift_apply_zero, Polynomial.coeff_C_zero, sub_self,
          zero_add]
      | succ j =>
        rw [Polynomial.coeff_C_succ, sub_zero]
        by_cases hj : j + 1 < m + 1
        · let idx : Fin m := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
          have hsucc_eq : (idx.succ : ℕ) = j + 1 := rfl
          rw [← hsucc_eq, coeff_codewordToPoly, coeff_codewordToPoly, coeff_codewordToPoly,
            polycyclicShift_apply_succ, cyclicShift_apply_succ]
        · have hge : m + 1 ≤ j + 1 := Nat.not_lt.mp hj
          rw [coeff_codewordToPoly_of_ge _ hge, coeff_codewordToPoly_of_ge _ hge,
            coeff_codewordToPoly_of_ge _ hge, mul_zero, add_zero]
    rw [hpoly, codewordToPoly_cyclicShift, hlast, Polynomial.smul_eq_C_mul, polycyclicModPoly_def]
    change Polynomial.X * codewordToPoly v - Polynomial.C c * (Polynomial.X ^ (m + 1) - 1) -
      Polynomial.C c + Polynomial.C c * codewordToPoly a = _
    ring

/-- The `R`-linear isomorphism `(Fin n → R) ≃ₗ[R] (R[X] ⧸ Ideal.span {polycyclicModPoly n a})`.
-/
@[expose] def polycyclicQuotientEquiv (n : ℕ) (a : Fin n → R) :
    (Fin n → R) ≃ₗ[R] (R[X] ⧸ Ideal.span {polycyclicModPoly n a}) where
  toFun v := Ideal.Quotient.mk (Ideal.span {polycyclicModPoly n a}) (codewordToPoly v)
  invFun q := polyToCodeword n
    (Quotient.liftOn' q (· %ₘ polycyclicModPoly n a) fun p₁ p₂ hrel ↦ by
      rw [Submodule.quotientRel_def] at hrel
      exact Polynomial.modByMonic_eq_of_dvd_sub (monic_polycyclicModPoly a)
        (Ideal.mem_span_singleton.mp hrel))
  map_add' u v := by rw [map_add, map_add]
  map_smul' r v := by
    rw [map_smul, RingHom.id_apply]
    exact map_smul (Ideal.Quotient.mkₐ R (Ideal.span {polycyclicModPoly n a})) r
      (codewordToPoly v)
  left_inv v := by
    nontriviality R
    change polyToCodeword n (codewordToPoly v %ₘ polycyclicModPoly n a) = v
    rw [(Polynomial.modByMonic_eq_self_iff (monic_polycyclicModPoly a)).mpr
        (by rw [degree_polycyclicModPoly]; exact degree_codewordToPoly_lt v),
      polyToCodeword_codewordToPoly]
  right_inv q := by
    nontriviality R; rcases q with ⟨p⟩
    change Ideal.Quotient.mk (Ideal.span {polycyclicModPoly n a})
        (codewordToPoly (polyToCodeword n (p %ₘ polycyclicModPoly n a))) =
      Ideal.Quotient.mk (Ideal.span {polycyclicModPoly n a}) p
    rw [codewordToPoly_polyToCodeword_mod, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact Polynomial.dvd_modByMonic_sub p (polycyclicModPoly n a)

@[simp]
theorem polycyclicQuotientEquiv_apply (n : ℕ) (a : Fin n → R) (v : Fin n → R) :
    polycyclicQuotientEquiv n a v =
      Ideal.Quotient.mk (Ideal.span {polycyclicModPoly n a}) (codewordToPoly v) := (rfl)

@[simp]
theorem polycyclicQuotientEquiv_symm_mk (n : ℕ) (a : Fin n → R) (p : R[X]) :
    (polycyclicQuotientEquiv n a).symm
        (Ideal.Quotient.mk (Ideal.span {polycyclicModPoly n a}) p) =
      polyToCodeword n (p %ₘ polycyclicModPoly n a) := (rfl)

/-- Under `polycyclicQuotientEquiv n a`, `polycyclicShift n a` corresponds to multiplication by the
residue class of `X`. -/
theorem polycyclicQuotientEquiv_polycyclicShift (n : ℕ) [NeZero n] (a v : Fin n → R) :
    polycyclicQuotientEquiv n a (polycyclicShift n a v) =
      Ideal.Quotient.mk (Ideal.span {polycyclicModPoly n a}) Polynomial.X *
        polycyclicQuotientEquiv n a v := by
  simp only [polycyclicQuotientEquiv_apply, codewordToPoly_polycyclicShift, map_sub, map_mul,
    Ideal.Quotient.mk_singleton_self, mul_zero, sub_zero]

private lemma submodule_mul_quotient_of_mul_X {J : Ideal R[X]} (M : Submodule R (R[X] ⧸ J))
    (hX : ∀ z ∈ M, Ideal.Quotient.mk J Polynomial.X * z ∈ M) :
    ∀ q : R[X] ⧸ J, ∀ z ∈ M, q * z ∈ M := by
  have hpow : ∀ k : ℕ, ∀ z ∈ M, (Ideal.Quotient.mk J Polynomial.X) ^ k * z ∈ M := by
    intro k; induction k with
    | zero => intro z hz; simpa using hz
    | succ k ih => intro z hz; rw [pow_succ', mul_assoc]; exact hX _ (ih z hz)
  intro q z hz
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, add_mul]; exact M.add_mem ih₁ ih₂
  | monomial k r =>
    rw [← Polynomial.smul_X_eq_monomial, Algebra.smul_def, map_mul, map_pow]
    change (algebraMap R (R[X] ⧸ J) r * (Ideal.Quotient.mk J Polynomial.X) ^ k) * z ∈ M
    rw [← Algebra.smul_def, smul_mul_assoc]; exact M.smul_mem r (hpow k z hz)

/-- **Ideal characterization of polycyclic codes**: `C` is `a`-polycyclic if and only if its image
under `polycyclicQuotientEquiv n a` is the `R`-restriction of an ideal of
`R[X] ⧸ Ideal.span {polycyclicModPoly n a}`. -/
theorem isPolycyclicCode_iff_exists_ideal {n : ℕ} [NeZero n] {a : Fin n → R}
    {C : LinearCode R (Fin n)} :
    IsPolycyclicCode a C ↔
      ∃ I : Ideal (R[X] ⧸ Ideal.span {polycyclicModPoly n a}),
        C.map (polycyclicQuotientEquiv n a).toLinearMap = I.restrictScalars R := by
  let e := polycyclicQuotientEquiv n a
  let J := Ideal.span {polycyclicModPoly n a}
  constructor
  · intro hC
    have hX : ∀ z ∈ C.map e.toLinearMap,
        Ideal.Quotient.mk J Polynomial.X * z ∈ C.map e.toLinearMap := by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨polycyclicShift n a v, hC v hv, polycyclicQuotientEquiv_polycyclicShift n a v⟩
    refine ⟨{
      carrier := C.map e.toLinearMap, zero_mem' := (C.map e.toLinearMap).zero_mem,
      add_mem' := (C.map e.toLinearMap).add_mem,
      smul_mem' := fun q {z} hz ↦ submodule_mul_quotient_of_mul_X _ hX q z hz
    }, rfl⟩
  · rintro ⟨I, hI⟩ v hv
    have hv' : e v ∈ I := by
      change e v ∈ I.restrictScalars R; rw [← hI]; exact Submodule.mem_map_of_mem hv
    have hshift : e (polycyclicShift n a v) ∈ C.map e.toLinearMap := by
      rw [hI, polycyclicQuotientEquiv_polycyclicShift]; exact I.mul_mem_left _ hv'
    obtain ⟨w, hw, hew⟩ := Submodule.mem_map.mp hshift
    exact e.injective hew ▸ hw

/-- The **generator-polynomial polycyclic code** `polycyclicCodeOfGenPoly n a g ≤ Fin n → R`. -/
@[expose] def polycyclicCodeOfGenPoly (n : ℕ) (a : Fin n → R) (g : R[X]) :
    LinearCode R (Fin n) :=
  ((Ideal.span {Ideal.Quotient.mk (Ideal.span {polycyclicModPoly n a}) g}).restrictScalars R).comap
    (polycyclicQuotientEquiv n a).toLinearMap

theorem polycyclicCodeOfGenPoly_def (n : ℕ) (a : Fin n → R) (g : R[X]) :
    polycyclicCodeOfGenPoly n a g =
      ((Ideal.span {Ideal.Quotient.mk (Ideal.span {polycyclicModPoly n a}) g}).restrictScalars
        R).comap (polycyclicQuotientEquiv n a).toLinearMap := (rfl)

/-- Every generator-polynomial code `polycyclicCodeOfGenPoly n a g` is `a`-polycyclic. -/
theorem isPolycyclicCode_polycyclicCodeOfGenPoly {n : ℕ} [NeZero n] (a : Fin n → R) (g : R[X]) :
    IsPolycyclicCode a (polycyclicCodeOfGenPoly n a g) := by
  intro v hv
  rw [polycyclicCodeOfGenPoly_def, Submodule.mem_comap, Submodule.restrictScalars_mem,
    LinearEquiv.coe_coe] at hv ⊢
  rw [polycyclicQuotientEquiv_polycyclicShift]; exact Ideal.mul_mem_left _ _ hv

/-- A word `v` lies in `polycyclicCodeOfGenPoly n a g` if and only if `codewordToPoly v` equals
`(q * g) %ₘ polycyclicModPoly n a` for some polynomial `q : R[X]`. -/
theorem mem_polycyclicCodeOfGenPoly_iff_exists_modByMonic {n : ℕ} {a : Fin n → R}
    {g : R[X]} {v : Fin n → R} :
    v ∈ polycyclicCodeOfGenPoly n a g ↔
      ∃ q : R[X], codewordToPoly v = (q * g) %ₘ polycyclicModPoly n a := by
  rw [polycyclicCodeOfGenPoly_def, Submodule.mem_comap, Submodule.restrictScalars_mem,
    LinearEquiv.coe_coe, polycyclicQuotientEquiv_apply, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨q', hq'⟩; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q'; refine ⟨q, ?_⟩
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hq'
    nontriviality R
    have hmod := Polynomial.modByMonic_eq_of_dvd_sub (monic_polycyclicModPoly a) hq'
    rwa [(Polynomial.modByMonic_eq_self_iff (monic_polycyclicModPoly a)).mpr
      (by rw [degree_polycyclicModPoly]; exact degree_codewordToPoly_lt v), mul_comm] at hmod
  · rintro ⟨q, hq⟩; refine ⟨Ideal.Quotient.mk _ q, ?_⟩
    rw [← map_mul, mul_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton, hq]
    exact Polynomial.dvd_modByMonic_sub (q * g) (polycyclicModPoly n a)

/-- When `g ∣ polycyclicModPoly n a`, membership in `polycyclicCodeOfGenPoly n a g` reduces to
`g ∣ codewordToPoly v`. -/
theorem mem_polycyclicCodeOfGenPoly_iff_dvd {n : ℕ} {a : Fin n → R} {g : R[X]}
    (hg : g ∣ polycyclicModPoly n a) {v : Fin n → R} :
    v ∈ polycyclicCodeOfGenPoly n a g ↔ g ∣ codewordToPoly v := by
  rw [mem_polycyclicCodeOfGenPoly_iff_exists_modByMonic]
  refine ⟨fun ⟨q, hq⟩ ↦ hq ▸ (dvd_iff_dvd_of_dvd_sub
    (dvd_trans hg (Polynomial.dvd_modByMonic_sub (q * g) (polycyclicModPoly n a)))).mpr
    (dvd_mul_left g q), fun ⟨q, hq⟩ ↦ ⟨q, ?_⟩⟩
  nontriviality R
  rw [mul_comm, ← hq, (Polynomial.modByMonic_eq_self_iff (monic_polycyclicModPoly a)).mpr
    (by rw [degree_polycyclicModPoly]; exact degree_codewordToPoly_lt v)]

/-- If `f` has `degree < n` and `g ∣ f`, then `polyToCodeword n f ∈ polycyclicCodeOfGenPoly n a g`.
-/
theorem polyToCodeword_mem_polycyclicCodeOfGenPoly_of_degree_lt {n : ℕ}
    {a : Fin n → R} {g f : R[X]} (hf : f.degree < (n : WithBot ℕ)) (hg : g ∣ f) :
    polyToCodeword n f ∈ polycyclicCodeOfGenPoly n a g := by
  rw [polycyclicCodeOfGenPoly_def, Submodule.mem_comap, Submodule.restrictScalars_mem,
    LinearEquiv.coe_coe, polycyclicQuotientEquiv_apply,
    codewordToPoly_polyToCodeword_of_degree_lt hf, Ideal.mem_span_singleton]
  exact _root_.map_dvd (Ideal.Quotient.mk _) hg

/-- `polycyclicCodeOfGenPoly` is antitone with respect to polynomial divisibility. -/
theorem polycyclicCodeOfGenPoly_antitone {n : ℕ} {a : Fin n → R} {g₁ g₂ : R[X]}
    (h : g₁ ∣ g₂) :
    polycyclicCodeOfGenPoly n a g₂ ≤ polycyclicCodeOfGenPoly n a g₁ := by
  intro v hv
  rw [polycyclicCodeOfGenPoly_def, Submodule.mem_comap, Submodule.restrictScalars_mem] at hv ⊢
  exact Ideal.span_singleton_le_span_singleton.mpr (_root_.map_dvd (Ideal.Quotient.mk _) h) hv

end CommRing

section FieldGenPoly

variable {F : Type*} [Field F]

/-- Over a field `F` (`n ≠ 0`), every `a`-polycyclic code equals `polycyclicCodeOfGenPoly n a g`
for some monic divisor `g` of `polycyclicModPoly n a`. -/
theorem exists_monic_dvd_polycyclicCodeOfGenPoly_eq {n : ℕ} [NeZero n] {a : Fin n → F}
    {C : LinearCode F (Fin n)} (hC : IsPolycyclicCode a C) :
    ∃ g : F[X], g.Monic ∧ g ∣ polycyclicModPoly n a ∧ polycyclicCodeOfGenPoly n a g = C := by
  let M := polycyclicModPoly n a
  let π := Ideal.Quotient.mk (Ideal.span {M})
  obtain ⟨I, hI⟩ := isPolycyclicCode_iff_exists_ideal.mp hC
  let I₀ : Ideal F[X] := I.comap π
  let g₀ : F[X] := Submodule.IsPrincipal.generator I₀
  have hI₀ : I₀ = Ideal.span {g₀} := (Submodule.IsPrincipal.span_singleton_generator I₀).symm
  have hM_mem : M ∈ I₀ := by
    change π M ∈ I; rw [Ideal.Quotient.mk_singleton_self M]; exact I.zero_mem
  have hg₀_dvd : g₀ ∣ M := Ideal.mem_span_singleton.mp (hI₀ ▸ hM_mem)
  have hg₀0 : g₀ ≠ 0 :=
    fun h0 ↦ (monic_polycyclicModPoly a).ne_zero (zero_dvd_iff.mp (h0 ▸ hg₀_dvd))
  let g : F[X] := Polynomial.C g₀.leadingCoeff⁻¹ * g₀
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg₀0)]
  have hg_assoc : Associated g₀ g :=
    ⟨(Units.mk0 g₀.leadingCoeff⁻¹ (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg₀0))).map
      (Polynomial.C : F →+* F[X]).toMonoidHom, mul_comm _ _⟩
  refine ⟨g, hg_monic, hg_assoc.dvd_iff_dvd_left.mp hg₀_dvd, ?_⟩
  have hI_eq : I = Ideal.span {π g} := by
    have hmap := Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective I
    change Ideal.map π I₀ = I at hmap
    rw [← hmap, ← (Ideal.span_singleton_eq_span_singleton.mpr hg_assoc.symm).trans hI₀.symm,
      Ideal.map_span, Set.image_singleton]
  rw [polycyclicCodeOfGenPoly_def, ← hI_eq, ← hI]
  exact Submodule.comap_map_eq_of_injective (polycyclicQuotientEquiv n a).injective C

/-- Over a field `F`, if `g ∣ polycyclicModPoly n a`, then
`Module.finrank F (polycyclicCodeOfGenPoly n a g) = n - g.natDegree`. -/
theorem finrank_polycyclicCodeOfGenPoly {n : ℕ} {a : Fin n → F} {g : F[X]}
    (hg : g ∣ polycyclicModPoly n a) :
    Module.finrank F (polycyclicCodeOfGenPoly n a g) = n - g.natDegree := by
  have hM0 : polycyclicModPoly n a ≠ 0 := (monic_polycyclicModPoly a).ne_zero
  have hg0 : g ≠ 0 := fun h0 ↦ hM0 (zero_dvd_iff.mp (h0 ▸ hg))
  have hgn : g.natDegree ≤ n :=
    (Polynomial.natDegree_le_of_dvd hg hM0).trans (natDegree_polycyclicModPoly a).le
  have hdeg_mul : ∀ q : Polynomial.degreeLT F (n - g.natDegree),
      (q.1 * g).degree < (n : WithBot ℕ) := fun q ↦ by
    by_cases hq0 : q.1 = 0
    · rw [hq0, zero_mul, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
    · have hq_nat :=
        (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr (Polynomial.mem_degreeLT.mp q.2)
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hq0 hg0), Polynomial.natDegree_mul hq0 hg0]
      exact Nat.cast_lt.mpr (by omega)
  let φ : Polynomial.degreeLT F (n - g.natDegree) →ₗ[F] polycyclicCodeOfGenPoly n a g :=
    { toFun := fun q ↦ ⟨polyToCodeword n (q.1 * g),
        polyToCodeword_mem_polycyclicCodeOfGenPoly_of_degree_lt (hdeg_mul q) (dvd_mul_left g q.1)⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [add_mul])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  have hbij : Function.Bijective φ := by
    refine ⟨fun q₁ q₂ hq ↦ Subtype.ext (mul_right_cancel₀ hg0 ?_), fun ⟨v, hv⟩ ↦ ?_⟩
    · rw [← codewordToPoly_polyToCodeword_of_degree_lt (hdeg_mul q₁),
        ← codewordToPoly_polyToCodeword_of_degree_lt (hdeg_mul q₂)]
      exact congrArg codewordToPoly (congrArg Subtype.val hq)
    · obtain ⟨q, hq⟩ := (mem_polycyclicCodeOfGenPoly_iff_dvd hg).mp hv
      have hq_mem : q ∈ Polynomial.degreeLT F (n - g.natDegree) := by
        rw [Polynomial.mem_degreeLT]
        by_cases hq0 : q = 0
        · rw [hq0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hvdeg := degree_codewordToPoly_lt v
          rw [hq, Polynomial.degree_eq_natDegree (mul_ne_zero hg0 hq0),
            Polynomial.natDegree_mul hg0 hq0, Nat.cast_lt] at hvdeg
          rw [Polynomial.degree_eq_natDegree hq0, Nat.cast_lt]; omega
      refine ⟨⟨q, hq_mem⟩, Subtype.ext ?_⟩
      change polyToCodeword n (q * g) = v; rw [mul_comm, ← hq, polyToCodeword_codewordToPoly]
  rw [← (LinearEquiv.ofBijective φ hbij).finrank_eq,
    (Polynomial.degreeLTEquiv F (n - g.natDegree)).finrank_eq, Module.finrank_fin_fun]

end FieldGenPoly

end QuotientAndGenPoly

/-! ### Annihilator inner product, Gram matrix, and dual-containment -/

noncomputable section AnnihilatorDual

section CommRing

variable {R : Type*} [CommRing R]

private lemma C_mul_modByMonic {M : R[X]} (hM : M.Monic) (r : R) (p : R[X]) :
    (Polynomial.C r * p) %ₘ M = Polynomial.C r * (p %ₘ M) := by
  nontriviality R
  have hdeg : (Polynomial.C r * (p %ₘ M)).degree < M.degree := by
    by_cases h0 : Polynomial.C r * (p %ₘ M) = 0
    · rw [h0, Polynomial.degree_zero]
      exact Ne.bot_lt fun h ↦ hM.ne_zero (Polynomial.degree_eq_bot.mp h)
    · have hp0 : p %ₘ M ≠ 0 := right_ne_zero_of_mul h0
      have hlt : (p %ₘ M).natDegree < M.natDegree := by
        rw [Polynomial.natDegree_lt_iff_degree_lt hp0, ← Polynomial.degree_eq_natDegree hM.ne_zero]
        exact Polynomial.degree_modByMonic_lt p hM
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hM.ne_zero,
        Nat.cast_lt]
      exact (Polynomial.natDegree_C_mul_le r (p %ₘ M)).trans_lt hlt
  refine (Polynomial.div_modByMonic_unique (Polynomial.C r * (p /ₘ M))
    (Polynomial.C r * (p %ₘ M)) hM ⟨?_, hdeg⟩).2
  calc
    Polynomial.C r * (p %ₘ M) + M * (Polynomial.C r * (p /ₘ M))
        = Polynomial.C r * (p %ₘ M + M * (p /ₘ M)) := by ring
    _ = Polynomial.C r * p := by rw [Polynomial.modByMonic_add_div]

/-- The **annihilator inner product** on `Fin n → R` associated with `a : Fin n → R`. -/
@[expose] def annihilatorInner (n : ℕ) (a : Fin n → R) :
    (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] R :=
  LinearMap.mk₂ R
    (fun u v ↦ ((codewordToPoly u * codewordToPoly v) %ₘ polycyclicModPoly n a).coeff 0)
    (fun u₁ u₂ v ↦ by rw [map_add, add_mul, Polynomial.add_modByMonic, Polynomial.coeff_add])
    (fun r u v ↦ by
      rw [map_smul, Polynomial.smul_eq_C_mul, mul_assoc,
        C_mul_modByMonic (monic_polycyclicModPoly a), Polynomial.coeff_C_mul, smul_eq_mul])
    (fun u v₁ v₂ ↦ by rw [map_add, mul_add, Polynomial.add_modByMonic, Polynomial.coeff_add])
    (fun r u v ↦ by
      rw [map_smul, Polynomial.smul_eq_C_mul, mul_left_comm,
        C_mul_modByMonic (monic_polycyclicModPoly a), Polynomial.coeff_C_mul, smul_eq_mul])

theorem annihilatorInner_def (n : ℕ) (a u v : Fin n → R) :
    annihilatorInner n a u v =
      ((codewordToPoly u * codewordToPoly v) %ₘ polycyclicModPoly n a).coeff 0 := (rfl)

/-- `annihilatorInner n a` is symmetric. -/
theorem annihilatorInner_comm (n : ℕ) (a u v : Fin n → R) :
    annihilatorInner n a u v = annihilatorInner n a v u := by
  rw [annihilatorInner_def, annihilatorInner_def, mul_comm]

/-- When `a ⟨0, NeZero.pos n⟩` is a unit in `R`, `annihilatorInner n a` is nondegenerate. -/
theorem annihilatorInner_nondegenerate_of_isUnit {n : ℕ} [NeZero n] {a : Fin n → R}
    (ha₀ : IsUnit (a ⟨0, NeZero.pos n⟩)) :
    ∀ v, (∀ u, annihilatorInner n a u v = 0) → v = 0 := by
  intro v hv; nontriviality R
  let M := polycyclicModPoly n a
  have hM := monic_polycyclicModPoly a
  set p := codewordToPoly v
  by_cases hp0 : p = 0
  · exact codewordToPoly_injective (hp0.trans (map_zero _).symm)
  · -- Step 1: Shift `p` up to degree `n - 1` as `w = polyToCodeword n (X ^ k * p)`.
    have hpos : 0 < n := NeZero.pos n
    let j : ℕ := p.natDegree
    have hj : j < n := natDegree_codewordToPoly_lt v
    let k : ℕ := n - 1 - j
    have hjk : j + k = n - 1 := by omega
    have hdeg_f : (Polynomial.X ^ k * p).degree < (n : WithBot ℕ) := by
      calc (Polynomial.X ^ k * p).degree ≤ (Polynomial.X ^ k).degree + p.degree :=
            Polynomial.degree_mul_le _ _
        _ = ((j + k : ℕ) : WithBot ℕ) := by
            rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hp0,
              ← Nat.cast_add, add_comm]
        _ < (n : WithBot ℕ) := by rw [hjk]; exact Nat.cast_lt.mpr (Nat.sub_lt hpos Nat.one_pos)
    let w : Fin n → R := polyToCodeword n (Polynomial.X ^ k * p)
    have hw_poly : codewordToPoly w = Polynomial.X ^ k * p :=
      codewordToPoly_polyToCodeword_of_degree_lt hdeg_f
    have hw_last : w ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩ = p.leadingCoeff := by
      change (Polynomial.X ^ k * p).coeff (n - 1) = p.coeff j
      rw [← hjk, Polynomial.coeff_X_pow_mul]
    -- Step 2: Test orthogonality against `u = polyToCodeword n (X ^ (k + 1) %ₘ M)`.
    let u : Fin n → R := polyToCodeword n (Polynomial.X ^ (k + 1) %ₘ M)
    have hdvd_diff : M ∣ codewordToPoly u * p - codewordToPoly (polycyclicShift n a w) := by
      let π := Ideal.Quotient.mk (Ideal.span {M})
      have hu_mk : π (codewordToPoly u) = π (Polynomial.X ^ (k + 1)) := by
        rw [codewordToPoly_polyToCodeword_mod, Ideal.Quotient.eq, Ideal.mem_span_singleton]
        exact Polynomial.dvd_modByMonic_sub _ M
      have hw_shift :
          π (codewordToPoly (polycyclicShift n a w)) = π (Polynomial.X * codewordToPoly w) := by
        dsimp only [π, M]
        rw [codewordToPoly_polycyclicShift a w, map_sub, map_mul, map_mul,
          Ideal.Quotient.mk_singleton_self, mul_zero, sub_zero]
      refine Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ?_)
      change π (codewordToPoly u * p) = π (codewordToPoly (polycyclicShift n a w))
      rw [map_mul, hu_mk, hw_shift, hw_poly, ← map_mul, pow_succ', mul_assoc]
    -- Step 3: Extract the constant term `p.leadingCoeff * a 0 = 0` and cancel unit `a 0`.
    have hrem : (codewordToPoly u * p) %ₘ M = codewordToPoly (polycyclicShift n a w) := by
      rw [Polynomial.modByMonic_eq_of_dvd_sub hM hdvd_diff,
        (Polynomial.modByMonic_eq_self_iff hM).mpr
          (by rw [degree_polycyclicModPoly]; exact degree_codewordToPoly_lt _)]
    have hcoeff0 : ((codewordToPoly u * p) %ₘ M).coeff 0 = 0 := hv u
    rw [hrem] at hcoeff0
    have hshift0 : polycyclicShift n a w ⟨0, hpos⟩ = p.leadingCoeff * a ⟨0, hpos⟩ := by
      cases n with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ m =>
        change polycyclicShift (m + 1) a w 0 = p.leadingCoeff * a 0
        rw [polycyclicShift_apply_zero, ← hw_last]; rfl
    rw [coeff_codewordToPoly _ ⟨0, hpos⟩, hshift0] at hcoeff0
    exact absurd (Polynomial.leadingCoeff_eq_zero.mp (ha₀.mul_left_eq_zero.mp hcoeff0)) hp0

/-- The **annihilator dual** `annihilatorDual a C` of a linear code `C : LinearCode R (Fin n)`. -/
@[expose] def annihilatorDual {n : ℕ} (a : Fin n → R) (C : LinearCode R (Fin n)) :
    LinearCode R (Fin n) :=
  LinearMap.BilinForm.orthogonal (annihilatorInner n a) C

theorem annihilatorDual_def {n : ℕ} (a : Fin n → R) (C : LinearCode R (Fin n)) :
    annihilatorDual a C = LinearMap.BilinForm.orthogonal (annihilatorInner n a) C := (rfl)

/-- Membership characterization of `annihilatorDual a C`. -/
theorem mem_annihilatorDual {n : ℕ} {a : Fin n → R} {C : LinearCode R (Fin n)}
    {v : Fin n → R} :
    v ∈ annihilatorDual a C ↔ ∀ u ∈ C, annihilatorInner n a u v = 0 := Iff.rfl

/-- `annihilatorDual a` reverses code inclusion. -/
theorem annihilatorDual_antitone {n : ℕ} (a : Fin n → R) :
    Antitone (annihilatorDual a) :=
  fun _ _ h ↦ LinearMap.BilinForm.orthogonal_le h

private lemma annihilatorInner_polycyclicShift_left_eq_right {n : ℕ} [NeZero n]
    (a u v : Fin n → R) :
    annihilatorInner n a (polycyclicShift n a u) v =
      annihilatorInner n a u (polycyclicShift n a v) := by
  have hdvd : polycyclicModPoly n a ∣
      codewordToPoly (polycyclicShift n a u) * codewordToPoly v -
        codewordToPoly u * codewordToPoly (polycyclicShift n a v) := by
    rw [codewordToPoly_polycyclicShift, codewordToPoly_polycyclicShift]
    refine ⟨Polynomial.C (v ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) * codewordToPoly u -
      Polynomial.C (u ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) * codewordToPoly v, ?_⟩
    ring
  rw [annihilatorInner_def, annihilatorInner_def,
    Polynomial.modByMonic_eq_of_dvd_sub (monic_polycyclicModPoly a) hdvd]

/-- For every `a : Fin n → R`, the annihilator dual of an `a`-polycyclic code is `a`-polycyclic.
-/
theorem isPolycyclicCode_annihilatorDual {n : ℕ} [NeZero n] {a : Fin n → R}
    {C : LinearCode R (Fin n)} (hC : IsPolycyclicCode a C) :
    IsPolycyclicCode a (annihilatorDual a C) := by
  intro v hv; rw [mem_annihilatorDual] at hv ⊢
  intro u hu; rw [← annihilatorInner_polycyclicShift_left_eq_right]; exact hv _ (hC u hu)

/-- When `a ⟨0, NeZero.pos n⟩` is a unit and `C` is `a`-polycyclic, `v ∈ annihilatorDual a C` if
and only if `codewordToPoly v * codewordToPoly u = 0` in `R[X] ⧸ Ideal.span {polycyclicModPoly n a}`
for every `u ∈ C`. -/
theorem mem_annihilatorDual_iff_mul_eq_zero {n : ℕ} [NeZero n] {a : Fin n → R}
    {C : LinearCode R (Fin n)} (ha₀ : IsUnit (a ⟨0, NeZero.pos n⟩))
    (hC : IsPolycyclicCode a C) {v : Fin n → R} :
    v ∈ annihilatorDual a C ↔
      ∀ u ∈ C,
        Ideal.Quotient.mk (Ideal.span {polycyclicModPoly n a})
          (codewordToPoly v * codewordToPoly u) = 0 := by
  let M := polycyclicModPoly n a
  let π := Ideal.Quotient.mk (Ideal.span {M})
  have hM := monic_polycyclicModPoly a
  constructor
  · intro hv u hu; nontriviality R
    -- Step 1: Represent `C` as an ideal `I` and form the remainder word `w` of `p(v) * p(u)`.
    obtain ⟨I, hI⟩ := isPolycyclicCode_iff_exists_ideal.mp hC
    let w : Fin n → R := polyToCodeword n ((codewordToPoly v * codewordToPoly u) %ₘ M)
    have hw_poly : codewordToPoly w = (codewordToPoly v * codewordToPoly u) %ₘ M :=
      codewordToPoly_polyToCodeword_mod a _
    have hw_mk : π (codewordToPoly w) = π (codewordToPoly v * codewordToPoly u) := by
      rw [hw_poly, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact Polynomial.dvd_modByMonic_sub _ M
    -- Step 2: Use nondegeneracy and ideal closure of `C` to prove `w = 0`.
    have hw0 : w = 0 := by
      refine annihilatorInner_nondegenerate_of_isUnit ha₀ w fun z ↦ ?_
      let u' : Fin n → R := polyToCodeword n ((codewordToPoly z * codewordToPoly u) %ₘ M)
      have hu'_mk : π (codewordToPoly u') = π (codewordToPoly z * codewordToPoly u) := by
        rw [codewordToPoly_polyToCodeword_mod, Ideal.Quotient.eq, Ideal.mem_span_singleton]
        exact Polynomial.dvd_modByMonic_sub _ M
      have hu'_mem : u' ∈ C := by
        have hu_mem : polycyclicQuotientEquiv n a u ∈ I := by
          change polycyclicQuotientEquiv n a u ∈ I.restrictScalars R
          rw [← hI]; exact Submodule.mem_map_of_mem hu
        have hu'_in_map : polycyclicQuotientEquiv n a u' ∈
            C.map (polycyclicQuotientEquiv n a).toLinearMap := by
          rw [hI]; change π (codewordToPoly u') ∈ I
          rw [hu'_mk, map_mul]; exact I.mul_mem_left _ hu_mem
        obtain ⟨u'', hu'', heq⟩ := Submodule.mem_map.mp hu'_in_map
        exact (polycyclicQuotientEquiv n a).injective heq ▸ hu''
      have hdvd : M ∣ codewordToPoly z * codewordToPoly w -
          codewordToPoly u' * codewordToPoly v := by
        refine Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ?_)
        change π (codewordToPoly z * codewordToPoly w) = π (codewordToPoly u' * codewordToPoly v)
        rw [map_mul, hw_mk, map_mul, map_mul, hu'_mk, map_mul]; ring
      rw [annihilatorInner_def, Polynomial.modByMonic_eq_of_dvd_sub hM hdvd,
        ← annihilatorInner_def]
      exact mem_annihilatorDual.mp hv u' hu'_mem
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      ← Polynomial.modByMonic_eq_zero_iff_dvd hM, ← hw_poly, hw0, map_zero]
  · intro h u hu
    rw [annihilatorInner_def, mul_comm, (Polynomial.modByMonic_eq_zero_iff_dvd hM).mpr
      (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (h u hu))),
      Polynomial.coeff_zero]

/-- The symmetric `n × n` Gram matrix of `annihilatorInner n a` in the standard basis. -/
@[expose] def annihilatorGramMatrix (n : ℕ) (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ annihilatorInner n a (Pi.single i 1) (Pi.single j 1)

theorem annihilatorGramMatrix_def (n : ℕ) (a : Fin n → R) :
    annihilatorGramMatrix n a =
      Matrix.of fun i j ↦ annihilatorInner n a (Pi.single i 1) (Pi.single j 1) := (rfl)

/-- `annihilatorGramMatrix n a` is symmetric. -/
theorem annihilatorGramMatrix_transpose (n : ℕ) (a : Fin n → R) :
    (annihilatorGramMatrix n a)ᵀ = annihilatorGramMatrix n a := by
  rw [annihilatorGramMatrix_def]; ext i j
  rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, annihilatorInner_comm]

/-- Gram-matrix formula for `annihilatorInner n a`. -/
theorem annihilatorInner_eq_dotProduct_mulVec (n : ℕ) (a u v : Fin n → R) :
    annihilatorInner n a u v = u ⬝ᵥ (annihilatorGramMatrix n a *ᵥ v) := by
  conv_lhs =>
    rw [pi_eq_sum_univ' u]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, annihilatorGramMatrix_def,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs =>
    rw [pi_eq_sum_univ' v]; simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- `annihilatorDual a C` is the preimage of `Submodule.euclideanDual C` under left multiplication
by `annihilatorGramMatrix n a`. -/
theorem annihilatorDual_eq_euclideanDual_comap {n : ℕ} (a : Fin n → R)
    (C : LinearCode R (Fin n)) :
    annihilatorDual a C =
      (Submodule.euclideanDual C).comap (Matrix.mulVecLin (annihilatorGramMatrix n a)) := by
  ext v
  simp only [mem_annihilatorDual, Submodule.mem_comap, Matrix.mulVecLin_apply,
    Submodule.mem_euclideanDual, annihilatorInner_eq_dotProduct_mulVec]

end CommRing

section FieldAnnihilator

variable {F : Type*} [Field F]

private lemma nondegenerate_annihilatorInner {n : ℕ} [NeZero n] {a : Fin n → F}
    (ha₀ : IsUnit (a ⟨0, NeZero.pos n⟩)) :
    (annihilatorInner n a).Nondegenerate :=
  ⟨fun u hu ↦ annihilatorInner_nondegenerate_of_isUnit ha₀ u
      fun v ↦ (annihilatorInner_comm n a v u).trans (hu v),
    annihilatorInner_nondegenerate_of_isUnit ha₀⟩

/-- Over a field `F`, when `a ⟨0, NeZero.pos n⟩` is a unit, `annihilatorGramMatrix n a` is a unit.
-/
theorem isUnit_annihilatorGramMatrix_of_isUnit {n : ℕ} [NeZero n] {a : Fin n → F}
    (ha₀ : IsUnit (a ⟨0, NeZero.pos n⟩)) :
    IsUnit (annihilatorGramMatrix n a) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v₁ v₂ h12; rw [← sub_eq_zero]
  refine annihilatorInner_nondegenerate_of_isUnit ha₀ (v₁ - v₂) fun u ↦ ?_
  rw [annihilatorInner_eq_dotProduct_mulVec, Matrix.mulVec_sub, h12, sub_self, dotProduct_zero]

/-- Over a field `F`, when `a ⟨0, NeZero.pos n⟩` is a unit, taking `annihilatorDual a` twice
recovers the original code. -/
theorem annihilatorDual_annihilatorDual {n : ℕ} [NeZero n] {a : Fin n → F}
    (ha₀ : IsUnit (a ⟨0, NeZero.pos n⟩)) (C : LinearCode F (Fin n)) :
    annihilatorDual a (annihilatorDual a C) = C := by
  have hrefl : (annihilatorInner n a).IsRefl :=
    fun u v h ↦ (annihilatorInner_comm n a v u).trans h
  rw [annihilatorDual_def, annihilatorDual_def]
  exact LinearMap.BilinForm.orthogonal_orthogonal (nondegenerate_annihilatorInner ha₀) hrefl C

/-- Over a field `F`, when `a ⟨0, NeZero.pos n⟩` is a unit, `C` is `a`-polycyclic if and only if
`annihilatorDual a C` is `a`-polycyclic. -/
theorem isPolycyclicCode_iff_annihilatorDual {n : ℕ} [NeZero n] {a : Fin n → F}
    {C : LinearCode F (Fin n)} (ha₀ : IsUnit (a ⟨0, NeZero.pos n⟩)) :
    IsPolycyclicCode a C ↔ IsPolycyclicCode a (annihilatorDual a C) := by
  refine ⟨isPolycyclicCode_annihilatorDual, fun h ↦ ?_⟩
  have h' := isPolycyclicCode_annihilatorDual h; rwa [annihilatorDual_annihilatorDual ha₀] at h'

private lemma polycyclicCodeOfGenPoly_le_iff_dvd {n : ℕ} {a : Fin n → F}
    {f₁ f₂ : F[X]} (hf₁ : f₁ ∣ polycyclicModPoly n a) (hf₂ : f₂ ∣ polycyclicModPoly n a) :
    polycyclicCodeOfGenPoly n a f₂ ≤ polycyclicCodeOfGenPoly n a f₁ ↔ f₁ ∣ f₂ := by
  refine ⟨fun hle ↦ ?_, polycyclicCodeOfGenPoly_antitone⟩
  have hM0 : polycyclicModPoly n a ≠ 0 := (monic_polycyclicModPoly a).ne_zero
  have hf₂0 : f₂ ≠ 0 := fun h0 ↦ hM0 (zero_dvd_iff.mp (h0 ▸ hf₂))
  by_cases hlt : f₂.natDegree < n
  · have hdeg : f₂.degree < (n : WithBot ℕ) :=
      (Polynomial.natDegree_lt_iff_degree_lt hf₂0).mp hlt
    have hmem := hle (polyToCodeword_mem_polycyclicCodeOfGenPoly_of_degree_lt hdeg dvd_rfl)
    rwa [mem_polycyclicCodeOfGenPoly_iff_dvd hf₁,
      codewordToPoly_polyToCodeword_of_degree_lt hdeg] at hmem
  · have hle_deg : (polycyclicModPoly n a).natDegree ≤ f₂.natDegree := by
      rw [natDegree_polycyclicModPoly a]; omega
    exact dvd_trans hf₁
      (Polynomial.associated_of_dvd_of_natDegree_le hf₂ hM0 hle_deg).dvd'

/-- Over a field `F` (`n ≠ 0`) with `a ⟨0, NeZero.pos n⟩ ≠ 0`, if `polycyclicModPoly n a = g * h`,
then `annihilatorDual a (polycyclicCodeOfGenPoly n a g) = polycyclicCodeOfGenPoly n a h`. -/
theorem annihilatorDual_polycyclicCodeOfGenPoly {n : ℕ} [NeZero n] {a : Fin n → F}
    (ha₀ : a ⟨0, NeZero.pos n⟩ ≠ 0) {g h : F[X]} (hgh : polycyclicModPoly n a = g * h) :
    annihilatorDual a (polycyclicCodeOfGenPoly n a g) = polycyclicCodeOfGenPoly n a h := by
  have hM0 : polycyclicModPoly n a ≠ 0 := (monic_polycyclicModPoly a).ne_zero
  have hg_dvd : g ∣ polycyclicModPoly n a := ⟨h, hgh⟩
  have hh_dvd : h ∣ polycyclicModPoly n a := ⟨g, hgh.trans (mul_comm g h)⟩
  have hg0 : g ≠ 0 := fun h0 ↦ hM0 (by rw [hgh, h0, zero_mul])
  have hh0 : h ≠ 0 := fun h0 ↦ hM0 (by rw [hgh, h0, mul_zero])
  have hle : polycyclicCodeOfGenPoly n a h ≤ annihilatorDual a (polycyclicCodeOfGenPoly n a g) := by
    intro v hv u hu
    obtain ⟨q₁, hq₁⟩ := (mem_polycyclicCodeOfGenPoly_iff_dvd hg_dvd).mp hu
    obtain ⟨q₂, hq₂⟩ := (mem_polycyclicCodeOfGenPoly_iff_dvd hh_dvd).mp hv
    rw [annihilatorInner_def,
      (Polynomial.modByMonic_eq_zero_iff_dvd (monic_polycyclicModPoly a)).mpr
        ⟨q₁ * q₂, by rw [hq₁, hq₂, hgh]; ring⟩,
      Polynomial.coeff_zero]
  have hdeg_sum : g.natDegree + h.natDegree = n := by
    rw [← Polynomial.natDegree_mul hg0 hh0, ← hgh, natDegree_polycyclicModPoly a]
  have hfin : Module.finrank F (polycyclicCodeOfGenPoly n a h) =
      Module.finrank F (annihilatorDual a (polycyclicCodeOfGenPoly n a g)) := by
    rw [annihilatorDual_def,
      LinearMap.BilinForm.finrank_orthogonal (nondegenerate_annihilatorInner ha₀.isUnit),
      Module.finrank_fin_fun, finrank_polycyclicCodeOfGenPoly hh_dvd,
      finrank_polycyclicCodeOfGenPoly hg_dvd]
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm

/-- Dual-containment criterion: if `polycyclicModPoly n a = h * g`, then
`annihilatorDual a (polycyclicCodeOfGenPoly n a g) ≤ polycyclicCodeOfGenPoly n a g ↔ g ∣ h`. -/
theorem annihilatorDual_le_polycyclicCodeOfGenPoly_iff {n : ℕ} [NeZero n] {a : Fin n → F}
    (ha₀ : a ⟨0, NeZero.pos n⟩ ≠ 0) {g h : F[X]} (hgh : polycyclicModPoly n a = h * g) :
    annihilatorDual a (polycyclicCodeOfGenPoly n a g) ≤ polycyclicCodeOfGenPoly n a g ↔ g ∣ h := by
  have hgh' : polycyclicModPoly n a = g * h := hgh.trans (mul_comm h g)
  rw [annihilatorDual_polycyclicCodeOfGenPoly ha₀ hgh']
  exact polycyclicCodeOfGenPoly_le_iff_dvd ⟨h, hgh'⟩ ⟨g, hgh⟩

/-- Self-orthogonality criterion: if `polycyclicModPoly n a = g * h`, then
`polycyclicCodeOfGenPoly n a g ≤ annihilatorDual a (polycyclicCodeOfGenPoly n a g) ↔ h ∣ g`. -/
theorem polycyclicCodeOfGenPoly_le_annihilatorDual_iff {n : ℕ} [NeZero n] {a : Fin n → F}
    (ha₀ : a ⟨0, NeZero.pos n⟩ ≠ 0) {g h : F[X]} (hgh : polycyclicModPoly n a = g * h) :
    polycyclicCodeOfGenPoly n a g ≤ annihilatorDual a (polycyclicCodeOfGenPoly n a g) ↔ h ∣ g := by
  rw [annihilatorDual_polycyclicCodeOfGenPoly ha₀ hgh]
  exact polycyclicCodeOfGenPoly_le_iff_dvd ⟨g, hgh.trans (mul_comm g h)⟩ ⟨h, hgh⟩

/-- Self-duality criterion: if `polycyclicModPoly n a = g * h`, then
`annihilatorDual a (polycyclicCodeOfGenPoly n a g) = polycyclicCodeOfGenPoly n a g ↔
Associated g h`. -/
theorem annihilatorDual_eq_polycyclicCodeOfGenPoly_iff {n : ℕ} [NeZero n] {a : Fin n → F}
    (ha₀ : a ⟨0, NeZero.pos n⟩ ≠ 0) {g h : F[X]} (hgh : polycyclicModPoly n a = g * h) :
    annihilatorDual a (polycyclicCodeOfGenPoly n a g) = polycyclicCodeOfGenPoly n a g ↔
      Associated g h := by
  rw [le_antisymm_iff,
    annihilatorDual_le_polycyclicCodeOfGenPoly_iff ha₀ (hgh.trans (mul_comm g h)),
    polycyclicCodeOfGenPoly_le_annihilatorDual_iff ha₀ hgh, dvd_dvd_iff_associated]

/-- Complementary (LCD) intersection criterion: if `polycyclicModPoly n a = g * h`, then
`Disjoint (polycyclicCodeOfGenPoly n a g) (annihilatorDual a (polycyclicCodeOfGenPoly n a g)) ↔
IsCoprime g h`. -/
theorem disjoint_annihilatorDual_polycyclicCodeOfGenPoly_iff {n : ℕ} [NeZero n] {a : Fin n → F}
    (ha₀ : a ⟨0, NeZero.pos n⟩ ≠ 0) {g h : F[X]} (hgh : polycyclicModPoly n a = g * h) :
    Disjoint (polycyclicCodeOfGenPoly n a g)
        (annihilatorDual a (polycyclicCodeOfGenPoly n a g)) ↔ IsCoprime g h := by
  rw [annihilatorDual_polycyclicCodeOfGenPoly ha₀ hgh]
  have hM0 : polycyclicModPoly n a ≠ 0 := (monic_polycyclicModPoly a).ne_zero
  have hg_dvd : g ∣ polycyclicModPoly n a := ⟨h, hgh⟩
  have hh_dvd : h ∣ polycyclicModPoly n a := ⟨g, hgh.trans (mul_comm g h)⟩
  have hg0 : g ≠ 0 := fun h0 ↦ hM0 (by rw [hgh, h0, zero_mul])
  constructor
  · -- Step 1: Forward direction — any non-unit common divisor yields a nonzero intersection word.
    intro hdisj
    refine EuclideanDomain.isCoprime_of_dvd (fun ⟨hg0', _⟩ ↦ hg0 hg0')
      fun z hz_unit hz0 hzg hzh ↦ ?_
    obtain ⟨q, hq⟩ := hzh
    have hmul : z * (g * q) = polycyclicModPoly n a := by rw [mul_left_comm z g q, ← hq, ← hgh]
    have hgq0 : g * q ≠ 0 := fun h0 ↦ hM0 (by rw [← hmul, h0, mul_zero])
    have hz_deg : 1 ≤ z.natDegree := by
      by_contra hlt
      have hz_nat : z.natDegree = 0 := by omega
      have hzc0 : z.coeff 0 ≠ 0 := fun hc ↦ hz0 (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hz_nat, hc, map_zero])
      exact hz_unit (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hz_nat]; exact Polynomial.isUnit_C.mpr hzc0.isUnit)
    have hdeg_sum : z.natDegree + (g * q).natDegree = n := by
      rw [← Polynomial.natDegree_mul hz0 hgq0, hmul, natDegree_polycyclicModPoly a]
    have hdeg_gq : (g * q).degree < (n : WithBot ℕ) :=
      (Polynomial.natDegree_lt_iff_degree_lt hgq0).mp (by omega)
    let v : Fin n → F := polyToCodeword n (g * q)
    have hv0 : v = 0 := Submodule.disjoint_def.mp hdisj v
      (polyToCodeword_mem_polycyclicCodeOfGenPoly_of_degree_lt hdeg_gq (dvd_mul_right g q))
      (polyToCodeword_mem_polycyclicCodeOfGenPoly_of_degree_lt hdeg_gq
        (by rw [hq]; exact mul_dvd_mul_right hzg q))
    exact hgq0 (by
      rw [← codewordToPoly_polyToCodeword_of_degree_lt hdeg_gq]
      change codewordToPoly v = 0; rw [hv0, map_zero])
  · -- Step 2: Converse — coprime divisors force `polycyclicModPoly n a ∣ codewordToPoly v`.
    intro hcop
    rw [Submodule.disjoint_def]
    intro v hv_g hv_h
    have hmul_dvd : g * h ∣ codewordToPoly v :=
      hcop.mul_dvd ((mem_polycyclicCodeOfGenPoly_iff_dvd hg_dvd).mp hv_g)
        ((mem_polycyclicCodeOfGenPoly_iff_dvd hh_dvd).mp hv_h)
    rw [← hgh] at hmul_dvd
    by_cases hv0 : codewordToPoly v = 0
    · exact codewordToPoly_injective (hv0.trans (map_zero _).symm)
    · have hle_deg := Polynomial.natDegree_le_of_dvd hmul_dvd hv0
      rw [natDegree_polycyclicModPoly a] at hle_deg
      exact absurd hle_deg (not_le_of_gt (natDegree_codewordToPoly_lt v))

end FieldAnnihilator

end AnnihilatorDual

/-! ### Concrete `[Nontrivial]` witnesses over `ZMod 2` and `ZMod 3` -/

section ConcreteWitnesses

private lemma codewordToPoly_fin_three {F : Type*} [Semiring F] (c₀ c₁ c₂ : F) :
    codewordToPoly (![c₀, c₁, c₂] : Fin 3 → F) =
      Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂ * Polynomial.X ^ 2 := by
  rw [codewordToPoly_def]
  change ∑ i : Fin 3, Polynomial.monomial (i : ℕ) ((![c₀, c₁, c₂] : Fin 3 → F) i) = _
  rw [Fin.sum_univ_three]; simp [← Polynomial.C_mul_X_pow_eq_monomial, add_assoc]

private lemma not_isCyclicCode_genPoly_X_sq_add_one {F : Type*} [Field F] {a : Fin 3 → F}
    (hdvd : Polynomial.X ^ 2 + 1 ∣ polycyclicModPoly 3 a) :
    ¬ IsCyclicCode (polycyclicCodeOfGenPoly 3 a (Polynomial.X ^ 2 + 1)) := by
  intro hcyc
  let v : Fin 3 → F := ![1, 0, 1]
  have hv_poly : codewordToPoly v = Polynomial.X ^ 2 + 1 := by
    rw [codewordToPoly_fin_three]; simp [add_comm]
  have hshift := hcyc v (by rw [mem_polycyclicCodeOfGenPoly_iff_dvd hdvd, hv_poly])
  rw [mem_polycyclicCodeOfGenPoly_iff_dvd hdvd] at hshift
  have hshift_eq : cyclicShift F 3 v = ![1, 1, 0] := by
    ext i; fin_cases i
    · simp [v]
    · simpa [v] using cyclicShift_apply_succ (R := F) v (0 : Fin 2)
    · simpa [v] using cyclicShift_apply_succ (R := F) v (1 : Fin 2)
  rw [hshift_eq, codewordToPoly_fin_three] at hshift
  simp only [map_one, map_zero, one_mul, zero_mul, add_zero] at hshift
  have h1X_ne : (1 + Polynomial.X : F[X]) ≠ 0 :=
    fun h0 ↦ absurd (congrArg (Polynomial.eval 0) h0) (by simp)
  have hdeg_le := Polynomial.natDegree_le_of_dvd hshift h1X_ne
  have hdeg_lhs : (Polynomial.X ^ 2 + 1 : F[X]).natDegree = 2 := by compute_degree!
  have hdeg_rhs : (1 + Polynomial.X : F[X]).natDegree ≤ 1 := by compute_degree!
  omega

private lemma not_isPolycyclicCode_span_e0 {F : Type*} [Field F] (a : Fin 3 → F) :
    ¬ IsPolycyclicCode a
      (Submodule.span F ({(![1, 0, 0] : Fin 3 → F)} : Set (Fin 3 → F))) := by
  intro hpoly
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (hpoly _ (Submodule.subset_span (Set.mem_singleton _)))
  have h1 := congrFun hc 1
  have hshift1 : polycyclicShift 3 a (![1, 0, 0] : Fin 3 → F) 1 = 1 := by
    simpa using polycyclicShift_apply_succ (R := F) a (![1, 0, 0] : Fin 3 → F) (0 : Fin 2)
  rw [hshift1, Pi.smul_apply] at h1; simp at h1

private def binaryPolyVec : Fin 3 → ZMod 2 := ![1, 1, 1]

private noncomputable def binaryWitnessCode : LinearCode (ZMod 2) (Fin 3) :=
  polycyclicCodeOfGenPoly 3 binaryPolyVec (Polynomial.X ^ 2 + 1)

private lemma polycyclicModPoly_binaryPolyVec :
    polycyclicModPoly 3 binaryPolyVec = (Polynomial.X ^ 2 + 1) * (Polynomial.X + 1) := by
  have htwo : (2 : (ZMod 2)[X]) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg Polynomial.C (by decide : (2 : ZMod 2) = 0)
  rw [polycyclicModPoly_def, binaryPolyVec, codewordToPoly_fin_three]
  simp only [map_one, one_mul]
  calc Polynomial.X ^ 3 - (1 + Polynomial.X + Polynomial.X ^ 2)
      = (Polynomial.X ^ 2 + 1) * (Polynomial.X + 1) -
          (2 : (ZMod 2)[X]) * (Polynomial.X ^ 2 + Polynomial.X + 1) := by ring
    _ = (Polynomial.X ^ 2 + 1) * (Polynomial.X + 1) := by rw [htwo, zero_mul, sub_zero]

private theorem isPolycyclicCode_binary_witness :
    IsPolycyclicCode binaryPolyVec binaryWitnessCode :=
  isPolycyclicCode_polycyclicCodeOfGenPoly binaryPolyVec (Polynomial.X ^ 2 + 1)

private theorem not_isCyclicCode_binary_witness : ¬ IsCyclicCode binaryWitnessCode := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact not_isCyclicCode_genPoly_X_sq_add_one ⟨Polynomial.X + 1, polycyclicModPoly_binaryPolyVec⟩

private theorem binary_witness_le_annihilatorDual :
    binaryWitnessCode ≤ annihilatorDual binaryPolyVec binaryWitnessCode := by
  have ha0 : binaryPolyVec ⟨0, by decide⟩ ≠ 0 := by decide
  have htwo : (2 : (ZMod 2)[X]) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg Polynomial.C (by decide : (2 : ZMod 2) = 0)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [binaryWitnessCode, polycyclicCodeOfGenPoly_le_annihilatorDual_iff ha0
    polycyclicModPoly_binaryPolyVec]
  refine ⟨Polynomial.X + 1, ?_⟩
  calc Polynomial.X ^ 2 + 1
      = (Polynomial.X + 1) * (Polynomial.X + 1) - (2 : (ZMod 2)[X]) * Polynomial.X := by ring
    _ = (Polynomial.X + 1) * (Polynomial.X + 1) := by rw [htwo, zero_mul, sub_zero]

private theorem not_isPolycyclicCode_binary_span :
    ¬ IsPolycyclicCode binaryPolyVec
      (Submodule.span (ZMod 2) ({(![1, 0, 0] : Fin 3 → ZMod 2)} : Set (Fin 3 → ZMod 2))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact not_isPolycyclicCode_span_e0 binaryPolyVec

private theorem isSequentialCode_euclideanDual_binary_witness :
    IsSequentialCode binaryPolyVec (Submodule.euclideanDual binaryWitnessCode) :=
  isPolycyclicCode_binary_witness.euclideanDual_isSequentialCode

private def ternaryPolyVec : Fin 3 → ZMod 3 := ![1, 2, 1]

private noncomputable def ternaryWitnessCode : LinearCode (ZMod 3) (Fin 3) :=
  polycyclicCodeOfGenPoly 3 ternaryPolyVec (Polynomial.X ^ 2 + 1)

private lemma polycyclicModPoly_ternaryPolyVec :
    polycyclicModPoly 3 ternaryPolyVec = (Polynomial.X ^ 2 + 1) * (Polynomial.X - 1) := by
  have hthree : (3 : (ZMod 3)[X]) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg Polynomial.C (by decide : (3 : ZMod 3) = 0)
  rw [polycyclicModPoly_def, ternaryPolyVec, codewordToPoly_fin_three]
  simp only [map_one, one_mul, Polynomial.C_ofNat]
  calc Polynomial.X ^ 3 - (1 + 2 * Polynomial.X + Polynomial.X ^ 2)
      = (Polynomial.X ^ 2 + 1) * (Polynomial.X - 1) - (3 : (ZMod 3)[X]) * Polynomial.X := by ring
    _ = (Polynomial.X ^ 2 + 1) * (Polynomial.X - 1) := by rw [hthree, zero_mul, sub_zero]

private theorem isPolycyclicCode_ternary_witness :
    IsPolycyclicCode ternaryPolyVec ternaryWitnessCode :=
  isPolycyclicCode_polycyclicCodeOfGenPoly ternaryPolyVec (Polynomial.X ^ 2 + 1)

private theorem not_isCyclicCode_ternary_witness : ¬ IsCyclicCode ternaryWitnessCode := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact not_isCyclicCode_genPoly_X_sq_add_one ⟨Polynomial.X - 1, polycyclicModPoly_ternaryPolyVec⟩

private theorem disjoint_annihilatorDual_ternary_witness :
    Disjoint ternaryWitnessCode (annihilatorDual ternaryPolyVec ternaryWitnessCode) := by
  have ha0 : ternaryPolyVec ⟨0, by decide⟩ ≠ 0 := by decide
  have hthree : (3 : (ZMod 3)[X]) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg Polynomial.C (by decide : (3 : ZMod 3) = 0)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [ternaryWitnessCode, disjoint_annihilatorDual_polycyclicCodeOfGenPoly_iff ha0
    polycyclicModPoly_ternaryPolyVec]
  refine ⟨2, Polynomial.X + 1, ?_⟩
  calc 2 * (Polynomial.X ^ 2 + 1) + (Polynomial.X + 1) * (Polynomial.X - 1)
      = (3 : (ZMod 3)[X]) * Polynomial.X ^ 2 + 1 := by ring
    _ = 1 := by rw [hthree, zero_mul, zero_add]

private theorem not_isPolycyclicCode_ternary_span :
    ¬ IsPolycyclicCode ternaryPolyVec
      (Submodule.span (ZMod 3) ({(![1, 0, 0] : Fin 3 → ZMod 3)} : Set (Fin 3 → ZMod 3))) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact not_isPolycyclicCode_span_e0 ternaryPolyVec

end ConcreteWitnesses

end PaperLib.InformationTheory.Coding

end
