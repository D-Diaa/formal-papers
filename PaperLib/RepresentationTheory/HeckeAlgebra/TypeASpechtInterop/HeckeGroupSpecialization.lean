/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Algebra.TypeAHeckeAlgebra.Basic
public import TauCeti.Algebra.MonoidAlgebra.Augmentation
public import TauCeti.Algebra.TypeAHeckeAlgebra.Tail
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter

import TauCeti.Algebra.TypeAHeckeAlgebra.Block
import TauCeti.Algebra.TypeAHeckeAlgebra.GroupAlgebra

/-!
# Type-A Hecke Algebra Specialization, Parabolic Tower, Reversal, and Characters

This module develops four foundational bridges for finite and infinite type-A Iwahori–Hecke
algebras over an arbitrary commutative ring `R` and unit parameter `q : Rˣ`, proved solely
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Symmetric-group algebra specialization at `q = ±1`:** Using `TauCeti.permCoxeterSystem n` on
   `Equiv.Perm (Fin n)` and `TauCeti.TypeAHeckeAlgebra.groupAlgebraEquiv`, we identify `H_n(1)`
   and `H_n(-1)` with `R[S_n]`, establish their action on generators, reduced-word basis elements
   `T_w`, braids, and coordinates, compute the free rank `n!`, and identify both `negEquiv` (at
   `q = 1 → -1`) and `complementEquiv` (at `q = 1`) with `TauCeti.signTwist R (Fin n)`.
2. **Parabolic tower and finite-to-infinite compatibility:** We construct the iterated parabolic
   inclusion `parabolicIncl : H_m(q) →ₐ[R] H_n(q)` for `m ≤ n`, prove functoriality, injectivity,
   and compatibility with `strandIncl`, `toInfinite`, `stageEquiv`, `castAdd`, `natAdd`,
   `tailIncl`, `blockIncl`, `CoxeterSystem.parabolicHom`, and symmetric-group domain extension at
   `q = 1`.
3. **Reversal tower and group-algebra inversion bridges:** Building on
   `PaperLib.TypeAHeckeAlgebra.reverse`, we prove tower compatibility across all parabolic, tail,
   and block inclusions, construct the canonical group-algebra inversion anti-involution
   `groupAlgInv : R[G] →ₗ[R] R[G]`, and show that specialization at `q = ±1` intertwines
   `reverse` with `groupAlgInv`.
4. **One-dimensional character classification and Iwahori–Matsumoto involution:** We establish
   parabolic and tail compatibility of `indexCharacter` and `signCharacter`, construct the
   Iwahori–Matsumoto involution `invNegEquiv : H_n(q) ≃ₐ[R] H_n(q⁻¹)` (`T_i ↦ -T_i`), classify
   all one-dimensional characters of finite and infinite type-A Hecke algebras over any
   commutative ring without zero divisors, and identify their `q = 1` specializations with
   `TauCeti.MonoidAlgebra.augmentation` and `symmGroupAlgSignChar`.

## Main definitions

* `PaperLib.RepresentationTheory.HeckeAlgebra.heckeToSymmetricGroupAlgEquivAtOne`: canonical
  `R`-algebra isomorphism `H_n(1) ≃ₐ[R] R[S_n]`.
* `PaperLib.RepresentationTheory.HeckeAlgebra.heckeToSymmetricGroupAlgEquivAtNegOne`: canonical
  `R`-algebra isomorphism `H_n(-1) ≃ₐ[R] R[S_n]`.
* `PaperLib.RepresentationTheory.HeckeAlgebra.parabolicIncl`: iterated parabolic inclusion
  `H_m(q) →ₐ[R] H_n(q)` for `m ≤ n`.
* `PaperLib.RepresentationTheory.HeckeAlgebra.finCastLESubtypeEquiv`: equivalence
  `Fin m ≃ {j : Fin n // j.val < m}` induced by `Fin.castLEOrderEmb`.
* `PaperLib.RepresentationTheory.HeckeAlgebra.groupAlgInvOp`,
  `PaperLib.RepresentationTheory.HeckeAlgebra.groupAlgInv`: canonical group-algebra inversion
  anti-homomorphism and anti-involution `single g r ↦ single g⁻¹ r`.
* `PaperLib.RepresentationTheory.HeckeAlgebra.invNegEquiv`: Iwahori–Matsumoto involution
  `H_n(q) ≃ₐ[R] H_n(q⁻¹)` sending `T_i ↦ -T_i`.
* `PaperLib.RepresentationTheory.HeckeAlgebra.symmGroupAlgSignChar`: sign character
  `R[S_n] →ₐ[R] R` sending `single w r ↦ r * sign(w)`.

## Main results

* `PaperLib.RepresentationTheory.HeckeAlgebra.finrank_typeAHeckeAlgebra`: free rank `n!` of
  `H_n(q)` over any nontrivial commutative ring `R`.
* `PaperLib.RepresentationTheory.HeckeAlgebra.heckeToSymmetricGroupAlgEquivAtNegOne_negEquiv`,
  `PaperLib.RepresentationTheory.HeckeAlgebra.heckeToSymmetricGroupAlgEquivAtOne_complementEquiv`:
  identification of `negEquiv` and `complementEquiv` at `q = 1` with `TauCeti.signTwist`.
* `PaperLib.RepresentationTheory.HeckeAlgebra.parabolicIncl_injective`,
  `PaperLib.RepresentationTheory.HeckeAlgebra.parabolicIncl_Tw`,
  `PaperLib.RepresentationTheory.HeckeAlgebra.finiteToInfiniteHecke_parabolicHom`,
  `PaperLib.RepresentationTheory.HeckeAlgebra.finiteBlockMap_injective`: injectivity and
  finite-to-infinite compatibility of the parabolic tower and disjoint-block maps.
* `PaperLib.RepresentationTheory.HeckeAlgebra.heckeToSymmetricGroupAlgEquivAtOne_reverse`,
  `PaperLib.RepresentationTheory.HeckeAlgebra.heckeToSymmetricGroupAlgEquivAtNegOne_reverse`:
  intertwining of `reverse` with `groupAlgInv` at `q = ±1`.
* `PaperLib.RepresentationTheory.HeckeAlgebra.heckeOneDimIndex_signCharacters`,
  `PaperLib.RepresentationTheory.HeckeAlgebra.infiniteHeckeOneDimIndex_signCharacters`: complete
  classification of one-dimensional characters of finite and infinite type-A Hecke algebras over
  any commutative ring without zero divisors.
* `PaperLib.RepresentationTheory.HeckeAlgebra.augmentation_heckeToSymmetricGroupAlgEquivAtOne` and
  `symmGroupAlgSignChar_heckeToSymmetricGroupAlgEquivAtOne`:
  specialization of `indexCharacter` and `signCharacter` at `q = 1`.

## References

* A. Mathas, *Iwahori–Hecke Algebras and Schur Algebras of the Symmetric Group* (1999),
  University Lecture Series 15, American Mathematical Society,
  DOI `10.1090/ulect/015`, ISBN `978-1-4704-2164-9`.
* R. Dipper and G. D. James, *Representations of Hecke algebras of general linear groups* (1986),
  Proc. London Math. Soc. (3) 52, 20–52, DOI `10.1112/plms/s3-52.1.20`.
* M. Geck and G. Pfeiffer, *Characters of Finite Coxeter Groups and Iwahori–Hecke Algebras*
  (2000), London Mathematical Society Monographs (New Series) 21, Oxford University Press,
  DOI `10.1093/oso/9780198502500.001.0001`, ISBN `978-0-19-850250-0`.
* G. D. James and A. Kerber, *The Representation Theory of the Symmetric Group* (1984),
  Encyclopedia of Mathematics and its Applications 16, Cambridge University Press,
  DOI `10.1017/cbo9781107340732`, ISBN `978-0-521-30236-4`.
-/

public section

namespace PaperLib.RepresentationTheory.HeckeAlgebra

open scoped TensorProduct
open MulOpposite TauCeti TauCeti.TypeAHeckeAlgebra PaperLib.TypeAHeckeAlgebra

section GroupAlgebraSpecialization

variable {R : Type*} [CommRing R]

variable (R) in
/-- The canonical `R`-algebra isomorphism identifying the type-A Hecke algebra at `q = 1`
with the group algebra `R[S_n]` of `Equiv.Perm (Fin n)`, sending `T i` to the adjacent
transposition `s_i` and `T_w` to `single w 1`. -/
noncomputable def heckeToSymmetricGroupAlgEquivAtOne (n : ℕ) :
    TypeAHeckeAlgebra R (1 : Rˣ) n ≃ₐ[R] MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  groupAlgebraEquiv (permCoxeterSystem n) inv_one.symm

private theorem heckeToSymmetricGroupAlgEquivAtOne_def (n : ℕ) :
    heckeToSymmetricGroupAlgEquivAtOne R n =
      groupAlgebraEquiv (permCoxeterSystem n) inv_one.symm := rfl

/-- At `q = 1`, the Hecke generator `T i` maps to the adjacent transposition `s_i`. -/
@[simp]
theorem heckeToSymmetricGroupAlgEquivAtOne_T (n : ℕ) (i : Fin (n - 1)) :
    heckeToSymmetricGroupAlgEquivAtOne R n (T (1 : Rˣ) i) =
      MonoidAlgebra.single (BraidGroup.transposition i) 1 := by
  rw [heckeToSymmetricGroupAlgEquivAtOne_def, groupAlgebraEquiv_T, permCoxeterSystem_simple]

/-- At `q = 1`, the basis element `T_w` maps to the group-algebra basis vector `single w 1`. -/
@[simp]
theorem heckeToSymmetricGroupAlgEquivAtOne_Tw (n : ℕ) (w : Equiv.Perm (Fin n)) :
    heckeToSymmetricGroupAlgEquivAtOne R n (Tw (1 : Rˣ) (permCoxeterSystem n) w) =
      MonoidAlgebra.single w 1 :=
  groupAlgebraEquiv_Tw (permCoxeterSystem n) inv_one.symm w

/-- The inverse of `heckeToSymmetricGroupAlgEquivAtOne` sends `single w r` to `r • T_w`. -/
@[simp]
theorem heckeToSymmetricGroupAlgEquivAtOne_symm_single (n : ℕ)
    (w : Equiv.Perm (Fin n)) (r : R) :
    (heckeToSymmetricGroupAlgEquivAtOne R n).symm (MonoidAlgebra.single w r) =
      r • Tw (1 : Rˣ) (permCoxeterSystem n) w :=
  groupAlgebraEquiv_symm_single (permCoxeterSystem n) inv_one.symm w r

/-- Under specialization at `q = 1`, the braid representation `braidHom` factors through
the canonical homomorphism `BraidGroup.permHom` from braids to permutations. -/
@[simp]
theorem heckeToSymmetricGroupAlgEquivAtOne_braidHom (n : ℕ) (b : BraidGroup n) :
    heckeToSymmetricGroupAlgEquivAtOne R n
        (braidHom R (1 : Rˣ) n b : TypeAHeckeAlgebra R (1 : Rˣ) n) =
      MonoidAlgebra.single (BraidGroup.permHom n b) 1 := by
  rw [heckeToSymmetricGroupAlgEquivAtOne_def, groupAlgebraEquiv_braidHom,
    ← BraidGroup.permHom_eq_toCoxeterGroup]

/-- At `q = 1`, coordinates in the `T_w`-basis match group-algebra coefficients. -/
theorem basisTw_repr_eq_coeff_heckeToSymmetricGroupAlgEquivAtOne (n : ℕ)
    (x : TypeAHeckeAlgebra R (1 : Rˣ) n) :
    (basisTw (1 : Rˣ) (permCoxeterSystem n)).repr x =
      (heckeToSymmetricGroupAlgEquivAtOne R n x).coeff :=
  CoxeterSystem.basisTw_repr_eq_coeff_groupAlgebraEquiv (permCoxeterSystem n) inv_one.symm x

/-- Over any nontrivial commutative ring `R`, the type-A Hecke algebra on `n` strands has
free rank `n!` for every unit parameter `q`. -/
theorem finrank_typeAHeckeAlgebra [Nontrivial R] (q : Rˣ) (n : ℕ) :
    Module.finrank R (TypeAHeckeAlgebra R q n) = n.factorial := by
  rw [finrank_eq_natCard (q := q) (permCoxeterSystem n), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

/-- Over any nontrivial commutative ring `R`, the specialized Hecke algebra at `q = 1` has
rank `n!`. -/
theorem finrank_typeAHeckeAlgebra_atOne [Nontrivial R] (n : ℕ) :
    Module.finrank R (TypeAHeckeAlgebra R (1 : Rˣ) n) = n.factorial :=
  finrank_typeAHeckeAlgebra (1 : Rˣ) n

variable (R) in
/-- The canonical `R`-algebra isomorphism identifying the type-A Hecke algebra at `q = -1`
with the group algebra `R[S_n]`, sending `T i` to the adjacent transposition `s_i`. -/
noncomputable def heckeToSymmetricGroupAlgEquivAtNegOne (n : ℕ) :
    TypeAHeckeAlgebra R (-1 : Rˣ) n ≃ₐ[R] MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  groupAlgebraEquiv (permCoxeterSystem n) (by simp)

private theorem heckeToSymmetricGroupAlgEquivAtNegOne_def (n : ℕ) :
    heckeToSymmetricGroupAlgEquivAtNegOne R n =
      groupAlgebraEquiv (permCoxeterSystem n) (by simp) := rfl

/-- At `q = -1`, the Hecke generator `T i` maps to the adjacent transposition `s_i`. -/
@[simp]
theorem heckeToSymmetricGroupAlgEquivAtNegOne_T (n : ℕ) (i : Fin (n - 1)) :
    heckeToSymmetricGroupAlgEquivAtNegOne R n (T (-1 : Rˣ) i) =
      MonoidAlgebra.single (BraidGroup.transposition i) 1 := by
  rw [heckeToSymmetricGroupAlgEquivAtNegOne_def, groupAlgebraEquiv_T, permCoxeterSystem_simple]

/-- At `q = -1`, the basis element `T_w` maps to `single w 1`. -/
@[simp]
theorem heckeToSymmetricGroupAlgEquivAtNegOne_Tw (n : ℕ) (w : Equiv.Perm (Fin n)) :
    heckeToSymmetricGroupAlgEquivAtNegOne R n (Tw (-1 : Rˣ) (permCoxeterSystem n) w) =
      MonoidAlgebra.single w 1 :=
  groupAlgebraEquiv_Tw (permCoxeterSystem n) (by simp) w

/-- The inverse of `heckeToSymmetricGroupAlgEquivAtNegOne` sends `single w r` to `r • T_w`. -/
@[simp]
theorem heckeToSymmetricGroupAlgEquivAtNegOne_symm_single (n : ℕ)
    (w : Equiv.Perm (Fin n)) (r : R) :
    (heckeToSymmetricGroupAlgEquivAtNegOne R n).symm (MonoidAlgebra.single w r) =
      r • Tw (-1 : Rˣ) (permCoxeterSystem n) w :=
  groupAlgebraEquiv_symm_single (permCoxeterSystem n) (by simp) w r

/-- Under specialization at `q = -1`, the braid representation `braidHom` factors through
`BraidGroup.permHom`. -/
@[simp]
theorem heckeToSymmetricGroupAlgEquivAtNegOne_braidHom (n : ℕ) (b : BraidGroup n) :
    heckeToSymmetricGroupAlgEquivAtNegOne R n
        (braidHom R (-1 : Rˣ) n b : TypeAHeckeAlgebra R (-1 : Rˣ) n) =
      MonoidAlgebra.single (BraidGroup.permHom n b) 1 := by
  rw [heckeToSymmetricGroupAlgEquivAtNegOne_def, groupAlgebraEquiv_braidHom,
    ← BraidGroup.permHom_eq_toCoxeterGroup]

private theorem map_Tw_of_map_T_eq_neg {q q' : Rˣ} {n : ℕ}
    (f : TypeAHeckeAlgebra R q n →ₐ[R] TypeAHeckeAlgebra R q' n)
    (hf : ∀ i : Fin (n - 1), f (T q i) = -T q' i)
    {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W) (w : W) :
    f (Tw q cs w) = (-1 : R) ^ cs.length w • Tw q' cs w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [Tw_wordProd cs hω, Tw_wordProd cs hω, hω, map_list_prod, List.map_map]
  have hprod : ∀ l : List (Fin (n - 1)),
      (l.map (f ∘ T q)).prod = (-1 : R) ^ l.length • (l.map (T q')).prod := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, Function.comp_apply, hf, ih,
        List.length_cons, pow_succ', neg_mul, mul_smul_comm, neg_smul, smul_neg, one_mul]
  exact hprod ω

/-- The parameter-negation equivalence `negEquiv` scales each basis element `T_w` by
`(-1)^(ℓ(w))`. -/
theorem negEquiv_Tw {q : Rˣ} {n : ℕ} {W : Type*} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W) (w : W) :
    negEquiv R q n (Tw q cs w) = (-1 : R) ^ cs.length w • Tw (-q) cs w :=
  map_Tw_of_map_T_eq_neg (negEquiv R q n).toAlgHom (fun i ↦ negEquiv_T (R := R) (q := q) i) cs w

private theorem sign_transposition_eq_neg_one {n : ℕ} (i : Fin (n - 1)) :
    Equiv.Perm.sign (BraidGroup.transposition i) = -1 := by
  rw [BraidGroup.transposition_eq_swap]
  exact Equiv.Perm.sign_swap (BraidGroup.strand_ne_strandSucc i)

/-- The permutation sign equals `(-1)^(ℓ(w))` in any commutative ring `R`. -/
theorem sign_permCoxeterSystem_eq_neg_one_pow (n : ℕ) (w : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign w : ℤ) : R) = (-1 : R) ^ (permCoxeterSystem n).length w := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  rw [hω, permCoxeterSystem_wordProd, map_list_prod, List.map_map]
  clear hω
  induction ω with
  | nil => simp
  | cons i ω ih =>
    simp only [List.map_cons, List.prod_cons, Function.comp_apply, sign_transposition_eq_neg_one,
      Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one,
      List.length_cons, pow_succ', ih]

/-- Under the specializations at `q = 1` and `q = -1`, the parameter-negation equivalence
`negEquiv` corresponds to the canonical sign-twist automorphism `TauCeti.signTwist` of
`R[S_n]`. -/
theorem heckeToSymmetricGroupAlgEquivAtNegOne_negEquiv (n : ℕ)
    (x : TypeAHeckeAlgebra R (1 : Rˣ) n) :
    heckeToSymmetricGroupAlgEquivAtNegOne R n (negEquiv R (1 : Rˣ) n x) =
      TauCeti.signTwist R (Fin n) (heckeToSymmetricGroupAlgEquivAtOne R n x) := by
  have h : (heckeToSymmetricGroupAlgEquivAtNegOne R n).toAlgHom.comp
        (negEquiv R (1 : Rˣ) n).toAlgHom =
      (TauCeti.signTwist R (Fin n)).toAlgHom.comp
        (heckeToSymmetricGroupAlgEquivAtOne R n).toAlgHom := by
    apply hom_ext
    intro i
    simp [TauCeti.signTwist_single, sign_transposition_eq_neg_one]
  exact AlgHom.congr_fun h x

/-- On reduced-word basis elements `T_w`, composing `negEquiv` with the specialization at
`q = -1` produces `single w (sign(w))`. -/
theorem heckeToSymmetricGroupAlgEquivAtNegOne_negEquiv_Tw (n : ℕ) (w : Equiv.Perm (Fin n)) :
    heckeToSymmetricGroupAlgEquivAtNegOne R n
        (negEquiv R (1 : Rˣ) n (Tw (1 : Rˣ) (permCoxeterSystem n) w)) =
      MonoidAlgebra.single w ((Equiv.Perm.sign w : ℤ) : R) := by
  rw [heckeToSymmetricGroupAlgEquivAtNegOne_negEquiv,
    heckeToSymmetricGroupAlgEquivAtOne_Tw, TauCeti.signTwist_single, mul_one]

/-- Under specialization at `q = 1`, the complement automorphism `complementEquiv` corresponds
to the canonical sign-twist automorphism `TauCeti.signTwist` of `R[S_n]`. -/
theorem heckeToSymmetricGroupAlgEquivAtOne_complementEquiv (n : ℕ)
    (x : TypeAHeckeAlgebra R (1 : Rˣ) n) :
    heckeToSymmetricGroupAlgEquivAtOne R n (complementEquiv (1 : Rˣ) n x) =
      TauCeti.signTwist R (Fin n) (heckeToSymmetricGroupAlgEquivAtOne R n x) := by
  have h : (heckeToSymmetricGroupAlgEquivAtOne R n).toAlgHom.comp
        (complementEquiv (1 : Rˣ) n).toAlgHom =
      (TauCeti.signTwist R (Fin n)).toAlgHom.comp
        (heckeToSymmetricGroupAlgEquivAtOne R n).toAlgHom := by
    apply hom_ext
    intro i
    simp [TauCeti.signTwist_single, sign_transposition_eq_neg_one]
  exact AlgHom.congr_fun h x

/-- On reduced-word basis elements `T_w`, specializing `complementEquiv` at `q = 1` produces
`single w (sign(w))`. -/
theorem heckeToSymmetricGroupAlgEquivAtOne_complementEquiv_Tw (n : ℕ)
    (w : Equiv.Perm (Fin n)) :
    heckeToSymmetricGroupAlgEquivAtOne R n
        (complementEquiv (1 : Rˣ) n (Tw (1 : Rˣ) (permCoxeterSystem n) w)) =
      MonoidAlgebra.single w ((Equiv.Perm.sign w : ℤ) : R) := by
  rw [heckeToSymmetricGroupAlgEquivAtOne_complementEquiv,
    heckeToSymmetricGroupAlgEquivAtOne_Tw, TauCeti.signTwist_single, mul_one]

/-- Under specialization to `R[S_n]`, applying `negEquiv` at `q = 1` followed by the `q = -1`
specialization equals applying `complementEquiv` followed by the `q = 1` specialization. -/
theorem heckeToSymmetricGroupAlgEquivAtNegOne_negEquiv_eq_complementEquiv (n : ℕ)
    (x : TypeAHeckeAlgebra R (1 : Rˣ) n) :
    heckeToSymmetricGroupAlgEquivAtNegOne R n (negEquiv R (1 : Rˣ) n x) =
      heckeToSymmetricGroupAlgEquivAtOne R n (complementEquiv (1 : Rˣ) n x) := by
  rw [heckeToSymmetricGroupAlgEquivAtNegOne_negEquiv,
    heckeToSymmetricGroupAlgEquivAtOne_complementEquiv]

end GroupAlgebraSpecialization

section ParabolicTower

variable {R : Type*} [CommRing R]

/-- The order-preserving inclusion `Fin (m - 1) → Fin (n - 1)` for `m ≤ n` preserves the
type-A Coxeter matrix entries. -/
theorem coxeterMatrixA_castLE {m n : ℕ} (h : m ≤ n) (i j : Fin (m - 1)) :
    CoxeterMatrix.A (m - 1) i j =
      CoxeterMatrix.A (n - 1) (Fin.castLE (Nat.sub_le_sub_right h 1) i)
        (Fin.castLE (Nat.sub_le_sub_right h 1) j) := by
  rw [coxeterMatrixA_eq_coxeterMatrixAInfty, coxeterMatrixA_eq_coxeterMatrixAInfty]
  rfl

variable (R) in
/-- The iterated parabolic inclusion `H_m(q) →ₐ[R] H_n(q)` for `m ≤ n`, sending each
generator `T i` to the generator with the same index in `Fin (n - 1)`. -/
def parabolicIncl (q : Rˣ) {m n : ℕ} (h : m ≤ n) :
    TypeAHeckeAlgebra R q m →ₐ[R] TypeAHeckeAlgebra R q n :=
  lift (fun i ↦ T q (Fin.castLE (Nat.sub_le_sub_right h 1) i))
    (fun _ ↦ T_mul_self (q := q) _)
    (fun {_ _} hij ↦ T_braid (q := q) (.inl hij))
    (fun {i j} hij ↦
      (commute_T (q := q) (i := Fin.castLE (Nat.sub_le_sub_right h 1) i)
        (j := Fin.castLE (Nat.sub_le_sub_right h 1) j) (.inl hij)).eq)

/-- `parabolicIncl` sends each generator `T i` to the corresponding generator in `H_n(q)`. -/
@[simp]
theorem parabolicIncl_T (q : Rˣ) {m n : ℕ} (h : m ≤ n) (i : Fin (m - 1)) :
    parabolicIncl R q h (T q i) = T q (Fin.castLE (Nat.sub_le_sub_right h 1) i) :=
  lift_T _ _ _ _ i

/-- The parabolic inclusion along `n ≤ n` is the identity algebra homomorphism. -/
@[simp]
theorem parabolicIncl_refl (q : Rˣ) (n : ℕ) :
    parabolicIncl R q (le_refl n) = AlgHom.id R _ := by
  apply hom_ext
  intro i
  simp

/-- Parabolic inclusions compose transitively along `k ≤ m ≤ n`. -/
theorem parabolicIncl_trans (q : Rˣ) {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    (parabolicIncl R q hmn).comp (parabolicIncl R q hkm) =
      parabolicIncl R q (hkm.trans hmn) := by
  apply hom_ext
  intro i
  simp

/-- Applied form of transitivity for `parabolicIncl`. -/
@[simp]
theorem parabolicIncl_parabolicIncl (q : Rˣ) {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    (x : TypeAHeckeAlgebra R q k) :
    parabolicIncl R q hmn (parabolicIncl R q hkm x) =
      parabolicIncl R q (hkm.trans hmn) x :=
  AlgHom.congr_fun (parabolicIncl_trans q hkm hmn) x

/-- One-step parabolic inclusion recovers `strandIncl`. -/
@[simp]
theorem parabolicIncl_succ (q : Rˣ) (n : ℕ) :
    parabolicIncl R q (Nat.le_succ n) = strandIncl R q n := by
  apply hom_ext
  intro i
  simp

/-- Parabolic inclusion along `a ≤ a + b` recovers `castAdd`. -/
theorem parabolicIncl_eq_castAdd (q : Rˣ) (a b : ℕ) :
    parabolicIncl R q (Nat.le_add_right a b) = castAdd R q a b := by
  apply hom_ext
  intro i
  simp

/-- Parabolic inclusions commute with the embeddings into the infinite type-A Hecke algebra. -/
@[simp]
theorem toInfinite_parabolicIncl (q : Rˣ) {m n : ℕ} (h : m ≤ n)
    (x : TypeAHeckeAlgebra R q m) :
    toInfinite R q n (parabolicIncl R q h x) = toInfinite R q m x := by
  have hcomp : (toInfinite R q n).comp (parabolicIncl R q h) = toInfinite R q m := by
    apply hom_ext
    intro i
    simp
  exact AlgHom.congr_fun hcomp x

/-- Every iterated parabolic inclusion `H_m(q) →ₐ[R] H_n(q)` is injective. -/
theorem parabolicIncl_injective (q : Rˣ) {m n : ℕ} (h : m ≤ n) :
    Function.Injective (parabolicIncl R q h) := by
  intro x y hxy
  apply toInfinite_injective R q m
  rw [← toInfinite_parabolicIncl q h x, ← toInfinite_parabolicIncl q h y, hxy]

/-- Under `stageEquiv`, `parabolicIncl` corresponds to the subalgebra inclusion between
stages of the infinite type-A Hecke algebra. -/
theorem stageEquiv_parabolicIncl (q : Rˣ) {m n : ℕ} (h : m ≤ n)
    (x : TypeAHeckeAlgebra R q m) :
    stageEquiv R q n (parabolicIncl R q h x) =
      Subalgebra.inclusion (InfiniteTypeAHeckeAlgebra.stage_mono h) (stageEquiv R q m x) := by
  apply Subtype.ext
  simp [coe_stageEquiv_apply]

/-- The parabolic inclusion `H_m(q) →ₐ[R] H_n(q)` intertwines the reduced-word basis `T_w`
with the Coxeter-group parabolic embedding `CoxeterSystem.parabolicHom`. -/
theorem parabolicIncl_Tw (q : Rˣ) {m n : ℕ} (h : m ≤ n)
    {Wₘ Wₙ : Type*} [Group Wₘ] [Group Wₙ]
    (csₘ : CoxeterSystem (CoxeterMatrix.A (m - 1)) Wₘ)
    (csₙ : CoxeterSystem (CoxeterMatrix.A (n - 1)) Wₙ) (w : Wₘ) :
    parabolicIncl R q h (Tw q csₘ w) =
      Tw q csₙ (csₘ.parabolicHom csₙ (coxeterMatrixA_castLE h) w) := by
  obtain ⟨ω, hω, rfl⟩ := csₘ.exists_isReduced w
  rw [Tw_wordProd csₘ hω, csₘ.parabolicHom_wordProd (coxeterMatrixA_castLE h) ω,
    Tw_wordProd csₙ ((csₘ.isReduced_map_iff (coxeterMatrixA_castLE h)).2 hω),
    map_list_prod, List.map_map, List.map_map]
  congr 1
  ext i
  simp [Function.comp_def]

/-- **Finite-to-infinite parabolic compatibility:** For any `m ≤ n` and any Coxeter systems
`csₘ`, `csₙ`, `csInf` of types `A_{m-1}`, `A_{n-1}`, and `A_∞`, the parabolic inclusion
`parabolicIncl`, the infinite embeddings `toInfinite`, the stage equivalences `stageEquiv`,
the basis elements `T_w`, the Coxeter parabolic homomorphisms `CoxeterSystem.parabolicHom`,
and the infinite regular representation `regularRep` form a commuting system. -/
theorem finiteToInfiniteHecke_parabolicHom (q : Rˣ) {m n : ℕ} (h : m ≤ n)
    {Wₘ Wₙ WInf : Type*} [Group Wₘ] [Group Wₙ] [Group WInf]
    (csₘ : CoxeterSystem (CoxeterMatrix.A (m - 1)) Wₘ)
    (csₙ : CoxeterSystem (CoxeterMatrix.A (n - 1)) Wₙ)
    (csInf : CoxeterSystem coxeterMatrixAInfty WInf) (w : Wₘ) :
    toInfinite R q n (Tw q csₙ (csₘ.parabolicHom csₙ (coxeterMatrixA_castLE h) w)) =
        toInfinite R q m (Tw q csₘ w) ∧
      Subalgebra.inclusion (InfiniteTypeAHeckeAlgebra.stage_mono h)
          (stageEquiv R q m (Tw q csₘ w)) =
        stageEquiv R q n (parabolicIncl R q h (Tw q csₘ w)) ∧
      InfiniteTypeAHeckeAlgebra.regularRep q csInf
          (toInfinite R q n (parabolicIncl R q h (Tw q csₘ w))) (Finsupp.single 1 1) =
        Finsupp.single (csₙ.parabolicHom csInf coxeterMatrixA_eq_coxeterMatrixAInfty
          (csₘ.parabolicHom csₙ (coxeterMatrixA_castLE h) w)) (1 : R) ∧
      csₙ.parabolicHom csInf coxeterMatrixA_eq_coxeterMatrixAInfty
          (csₘ.parabolicHom csₙ (coxeterMatrixA_castLE h) w) =
        csₘ.parabolicHom csInf coxeterMatrixA_eq_coxeterMatrixAInfty w := by
  have hcomp :
      (csₙ.parabolicHom csInf coxeterMatrixA_eq_coxeterMatrixAInfty).comp
          (csₘ.parabolicHom csₙ (coxeterMatrixA_castLE h)) =
        csₘ.parabolicHom csInf coxeterMatrixA_eq_coxeterMatrixAInfty :=
    csₘ.parabolicHom_comp (cs' := csₙ) (cs'' := csInf)
      (coxeterMatrixA_castLE h) coxeterMatrixA_eq_coxeterMatrixAInfty
      coxeterMatrixA_eq_coxeterMatrixAInfty
  have hw : csₙ.parabolicHom csInf coxeterMatrixA_eq_coxeterMatrixAInfty
      (csₘ.parabolicHom csₙ (coxeterMatrixA_castLE h) w) =
      csₘ.parabolicHom csInf coxeterMatrixA_eq_coxeterMatrixAInfty w :=
    DFunLike.congr_fun hcomp w
  refine ⟨?_, ?_, ?_, hw⟩
  · rw [← parabolicIncl_Tw q h csₘ csₙ w, toInfinite_parabolicIncl]
  · exact (stageEquiv_parabolicIncl q h (Tw q csₘ w)).symm
  · rw [parabolicIncl_Tw q h csₘ csₙ w, regularRep_toInfinite_Tw_apply_single_one]

/-- The shifted-tail inclusion commutes with iterated parabolic inclusions. -/
theorem tailIncl_parabolicIncl (q : Rˣ) {m n : ℕ} (h : m ≤ n)
    (x : TypeAHeckeAlgebra R q m) :
    tailIncl q n (parabolicIncl R q h x) =
      parabolicIncl R q (Nat.add_le_add_right h 1) (tailIncl q m x) := by
  have hcomp : (tailIncl q n).comp (parabolicIncl R q h) =
      (parabolicIncl R q (Nat.add_le_add_right h 1)).comp (tailIncl q m) := by
    apply hom_ext
    intro i
    simp only [AlgHom.comp_apply, parabolicIncl_T, tailIncl_T]
    congr 1
  exact AlgHom.congr_fun hcomp x

/-- Conjugation by `strandCycle q n` carries the iterated parabolic inclusion of `H_m(q)`
into the shifted-tail parabolic inclusion of `H_m(q)` inside `H_{n+1}(q)`. -/
theorem strandCycleConj_parabolicIncl_succ (q : Rˣ) {m n : ℕ} (h : m ≤ n)
    (x : TypeAHeckeAlgebra R q m) :
    strandCycleConj q n (parabolicIncl R q (h.trans (Nat.le_succ n)) x) =
      parabolicIncl R q (Nat.add_le_add_right h 1) (tailIncl q m x) := by
  rw [← parabolicIncl_parabolicIncl q h (Nat.le_succ n) x, parabolicIncl_succ,
    strandCycleConj_strandIncl, tailIncl_parabolicIncl]

/-- Under `stageEquiv`, the disjoint product `castAdd x * natAdd y` matches the infinite
stage block inclusion `InfiniteTypeAHeckeAlgebra.blockIncl`. -/
theorem stageEquiv_castAdd_mul_natAdd (q : Rˣ) (a b : ℕ)
    (x : TypeAHeckeAlgebra R q a) (y : TypeAHeckeAlgebra R q b) :
    stageEquiv R q (a + b) (castAdd R q a b x * natAdd R q a b y) =
      InfiniteTypeAHeckeAlgebra.blockIncl R q a b
        (stageEquiv R q a x ⊗ₜ[R] stageEquiv R q b y) := by
  apply Subtype.ext
  rw [coe_stageEquiv_apply, map_mul, toInfinite_castAdd, toInfinite_natAdd,
    InfiniteTypeAHeckeAlgebra.coe_blockIncl_tmul, coe_stageEquiv_apply, coe_stageEquiv_apply]

/-- The finite disjoint-block algebra map `H_a(q) ⊗[R] H_b(q) →ₐ[R] H_{a+b}(q)` induced by
`castAdd` and `natAdd` is injective for every commutative ring `R` and unit `q`. -/
theorem finiteBlockMap_injective (q : Rˣ) (a b : ℕ) :
    Function.Injective
      (Algebra.TensorProduct.lift (castAdd R q a b) (natAdd R q a b)
        (commute_castAdd_natAdd (R := R) (q := q) (a := a) (b := b))) := by
  let eTensor := Algebra.TensorProduct.congr (stageEquiv R q a) (stageEquiv R q b)
  have hcomp :
      (stageEquiv R q (a + b)).toAlgHom.comp
          (Algebra.TensorProduct.lift (castAdd R q a b) (natAdd R q a b)
            (commute_castAdd_natAdd (R := R) (q := q) (a := a) (b := b))) =
        (InfiniteTypeAHeckeAlgebra.blockIncl R q a b).comp eTensor.toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro x y
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.lift_tmul,
      eTensor, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    exact stageEquiv_castAdd_mul_natAdd q a b x y
  intro z₁ z₂ hz
  apply eTensor.injective
  apply InfiniteTypeAHeckeAlgebra.blockIncl_injective (R := R) (q := q) a b
  have h1 := AlgHom.congr_fun hcomp z₁
  have h2 := AlgHom.congr_fun hcomp z₂
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h1 h2
  rw [← h1, ← h2, hz]

/-- Equivalence between `Fin m` and `{j : Fin n // j.val < m}` induced by
`Fin.castLEOrderEmb h`. -/
def finCastLESubtypeEquiv {m n : ℕ} (h : m ≤ n) : Fin m ≃ {j : Fin n // j.val < m} where
  toFun i := ⟨Fin.castLEOrderEmb h i, i.isLt⟩
  invFun j := ⟨j.1.val, j.2⟩
  left_inv i := by ext; rfl
  right_inv j := by ext; rfl

/-- The Coxeter parabolic homomorphism between `permCoxeterSystem m` and
`permCoxeterSystem n` is permutation domain extension along `Fin.castLEOrderEmb h`. -/
theorem permCoxeterSystem_parabolicHom_eq_extendDomainHom {m n : ℕ} (h : m ≤ n) :
    (permCoxeterSystem m).parabolicHom (permCoxeterSystem n) (coxeterMatrixA_castLE h) =
      Equiv.Perm.extendDomainHom (finCastLESubtypeEquiv h) := by
  apply (permCoxeterSystem m).ext_simple
  intro i
  rw [CoxeterSystem.parabolicHom_simple, permCoxeterSystem_simple, permCoxeterSystem_simple]
  apply Equiv.Perm.ext
  intro k
  simp only [Equiv.Perm.extendDomainHom_apply]
  apply Fin.ext
  by_cases hk : k.val < m
  · rw [(BraidGroup.transposition i).extendDomain_apply_subtype (finCastLESubtypeEquiv h) hk]
    simp only [finCastLESubtypeEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      Fin.coe_castLEOrderEmb, Fin.val_castLE]
    rw [BraidGroup.val_transposition_apply, BraidGroup.val_transposition_apply]
    simp
  · rw [(BraidGroup.transposition i).extendDomain_apply_not_subtype (finCastLESubtypeEquiv h) hk,
      BraidGroup.val_transposition_apply]
    simp only [Fin.val_castLE]
    have hi : (i : ℕ) + 1 < m := by omega
    split_ifs <;> omega

/-- At `q = 1`, the parabolic inclusion `H_m(1) →ₐ[R] H_n(1)` intertwines with the
group-algebra map induced by symmetric-group domain extension along `Fin.castLEOrderEmb`. -/
theorem heckeToSymmetricGroupAlgEquivAtOne_parabolicIncl {m n : ℕ} (h : m ≤ n)
    (x : TypeAHeckeAlgebra R (1 : Rˣ) m) :
    heckeToSymmetricGroupAlgEquivAtOne R n (parabolicIncl R (1 : Rˣ) h x) =
      MonoidAlgebra.mapDomainAlgHom R R
        (Equiv.Perm.extendDomainHom (finCastLESubtypeEquiv h))
        (heckeToSymmetricGroupAlgEquivAtOne R m x) := by
  have hcomp :
      (heckeToSymmetricGroupAlgEquivAtOne R n).toAlgHom.comp (parabolicIncl R (1 : Rˣ) h) =
        (MonoidAlgebra.mapDomainAlgHom R R
          (Equiv.Perm.extendDomainHom (finCastLESubtypeEquiv h))).comp
          (heckeToSymmetricGroupAlgEquivAtOne R m).toAlgHom := by
    apply hom_ext
    intro i
    have hsimple :=
      DFunLike.congr_fun (permCoxeterSystem_parabolicHom_eq_extendDomainHom h)
        ((permCoxeterSystem m).simple i)
    rw [CoxeterSystem.parabolicHom_simple, permCoxeterSystem_simple, permCoxeterSystem_simple]
      at hsimple
    simp [hsimple]
  exact AlgHom.congr_fun hcomp x

end ParabolicTower

section ReversalBridges

variable {R : Type*} [CommRing R]

/-- `stageEquiv` intertwines `PaperLib.TypeAHeckeAlgebra.reverse` with
`InfiniteTypeAHeckeAlgebra.stageReverse`. -/
theorem stageEquiv_reverse (q : Rˣ) (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    stageEquiv R q n (reverse q n x) =
      InfiniteTypeAHeckeAlgebra.stageReverse q n (stageEquiv R q n x) := by
  apply Subtype.ext
  rw [coe_stageEquiv_apply, InfiniteTypeAHeckeAlgebra.coe_stageReverse,
    coe_stageEquiv_apply, toInfinite_reverse]

/-- `PaperLib.TypeAHeckeAlgebra.reverse` commutes with iterated parabolic inclusions. -/
theorem reverse_parabolicIncl (q : Rˣ) {m n : ℕ} (h : m ≤ n)
    (x : TypeAHeckeAlgebra R q m) :
    reverse q n (parabolicIncl R q h x) =
      parabolicIncl R q h (reverse q m x) := by
  apply toInfinite_injective R q n
  rw [toInfinite_reverse, toInfinite_parabolicIncl, toInfinite_parabolicIncl,
    toInfinite_reverse]

/-- `PaperLib.TypeAHeckeAlgebra.reverse` commutes with `strandIncl`. -/
theorem reverse_strandIncl (q : Rˣ) (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    reverse q (n + 1) (strandIncl R q n x) =
      strandIncl R q n (reverse q n x) := by
  rw [← parabolicIncl_succ, reverse_parabolicIncl]

/-- `PaperLib.TypeAHeckeAlgebra.reverse` commutes with `tailIncl`. -/
theorem reverse_tailIncl (q : Rˣ) (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    reverse q (n + 1) (tailIncl q n x) =
      tailIncl q n (reverse q n x) := by
  have h : (reverseOp q (n + 1)).comp (tailIncl q n) =
      (AlgHom.op (tailIncl q n)).comp (reverseOp q n) := by
    apply hom_ext
    intro i
    simp
  rw [reverse_def, reverse_def]
  exact congrArg unop (AlgHom.congr_fun h x)

/-- `PaperLib.TypeAHeckeAlgebra.reverse` commutes with `castAdd`. -/
theorem reverse_castAdd (q : Rˣ) (a b : ℕ) (x : TypeAHeckeAlgebra R q a) :
    reverse q (a + b) (castAdd R q a b x) =
      castAdd R q a b (reverse q a x) := by
  rw [← parabolicIncl_eq_castAdd, reverse_parabolicIncl]

/-- `PaperLib.TypeAHeckeAlgebra.reverse` commutes with `natAdd`. -/
theorem reverse_natAdd (q : Rˣ) (a b : ℕ) (y : TypeAHeckeAlgebra R q b) :
    reverse q (a + b) (natAdd R q a b y) =
      natAdd R q a b (reverse q b y) := by
  have h : (reverseOp q (a + b)).comp (natAdd R q a b) =
      (AlgHom.op (natAdd R q a b)).comp (reverseOp q b) := by
    apply hom_ext
    intro j
    simp
  rw [reverse_def, reverse_def]
  exact congrArg unop (AlgHom.congr_fun h y)

variable (R) in
/-- The canonical group-algebra inversion anti-homomorphism `R[G] →ₐ[R] R[G]ᵐᵒᵖ` sending
`single g 1` to `op (single g⁻¹ 1)`. -/
noncomputable def groupAlgInvOp (G : Type*) [Group G] :
    MonoidAlgebra R G →ₐ[R] (MonoidAlgebra R G)ᵐᵒᵖ :=
  MonoidAlgebra.lift R (MonoidAlgebra R G)ᵐᵒᵖ G
    { toFun := fun g ↦ op (MonoidAlgebra.single g⁻¹ 1)
      map_one' := by simp [MonoidAlgebra.one_def]
      map_mul' := fun x y ↦ unop_injective <| by
        simp [MonoidAlgebra.single_mul_single, mul_inv_rev] }

variable (R) in
/-- The canonical group-algebra inversion anti-involution `R[G] →ₗ[R] R[G]` sending
`single g r` to `single g⁻¹ r`. -/
noncomputable def groupAlgInv (G : Type*) [Group G] :
    MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G :=
  (opLinearEquiv R).symm.toLinearMap ∘ₗ (groupAlgInvOp R G).toLinearMap

/-- `groupAlgInv` sends a basis monomial `single g r` to `single g⁻¹ r`. -/
@[simp]
theorem groupAlgInv_single {G : Type*} [Group G] (g : G) (r : R) :
    groupAlgInv R G (MonoidAlgebra.single g r) = MonoidAlgebra.single g⁻¹ r := by
  change unop (groupAlgInvOp R G (MonoidAlgebra.single g r)) = _
  simp [groupAlgInvOp, MonoidAlgebra.lift_single, MonoidAlgebra.smul_single]

/-- `groupAlgInv` fixes the identity element `1`. -/
@[simp]
theorem groupAlgInv_one {G : Type*} [Group G] :
    groupAlgInv R G (1 : MonoidAlgebra R G) = 1 :=
  op_injective (map_one (groupAlgInvOp R G))

/-- `groupAlgInv` reverses multiplication in `R[G]`. -/
@[simp]
theorem groupAlgInv_mul {G : Type*} [Group G] (x y : MonoidAlgebra R G) :
    groupAlgInv R G (x * y) = groupAlgInv R G y * groupAlgInv R G x :=
  op_injective (map_mul (groupAlgInvOp R G) x y)

/-- `groupAlgInv` is an involution on `R[G]`. -/
@[simp]
theorem groupAlgInv_groupAlgInv {G : Type*} [Group G] (x : MonoidAlgebra R G) :
    groupAlgInv R G (groupAlgInv R G x) = x := by
  have h : (groupAlgInv R G).comp (groupAlgInv R G) = LinearMap.id := by
    apply MonoidAlgebra.lhom_ext'
    intro g
    ext
    simp
  exact LinearMap.congr_fun h x

/-- At `q = 1`, `heckeToSymmetricGroupAlgEquivAtOne` intertwines
`PaperLib.TypeAHeckeAlgebra.reverse` with the group-algebra inversion anti-involution
`single w r ↦ single w⁻¹ r`. -/
theorem heckeToSymmetricGroupAlgEquivAtOne_reverse (n : ℕ)
    (x : TypeAHeckeAlgebra R (1 : Rˣ) n) :
    heckeToSymmetricGroupAlgEquivAtOne R n (reverse (1 : Rˣ) n x) =
      groupAlgInv R (Equiv.Perm (Fin n)) (heckeToSymmetricGroupAlgEquivAtOne R n x) := by
  have h : (heckeToSymmetricGroupAlgEquivAtOne R n).toLinearMap.comp
        (reverse (1 : Rˣ) n) =
      (groupAlgInv R (Equiv.Perm (Fin n))).comp
        (heckeToSymmetricGroupAlgEquivAtOne R n).toLinearMap := by
    apply (basisTw (1 : Rˣ) (permCoxeterSystem n)).ext
    intro w
    simp [coe_basisTw]
  exact LinearMap.congr_fun h x

/-- At `q = -1`, `heckeToSymmetricGroupAlgEquivAtNegOne` intertwines
`PaperLib.TypeAHeckeAlgebra.reverse` with the group-algebra inversion anti-involution
`single w r ↦ single w⁻¹ r`. -/
theorem heckeToSymmetricGroupAlgEquivAtNegOne_reverse (n : ℕ)
    (x : TypeAHeckeAlgebra R (-1 : Rˣ) n) :
    heckeToSymmetricGroupAlgEquivAtNegOne R n (reverse (-1 : Rˣ) n x) =
      groupAlgInv R (Equiv.Perm (Fin n)) (heckeToSymmetricGroupAlgEquivAtNegOne R n x) := by
  have h : (heckeToSymmetricGroupAlgEquivAtNegOne R n).toLinearMap.comp
        (reverse (-1 : Rˣ) n) =
      (groupAlgInv R (Equiv.Perm (Fin n))).comp
        (heckeToSymmetricGroupAlgEquivAtNegOne R n).toLinearMap := by
    apply (basisTw (-1 : Rˣ) (permCoxeterSystem n)).ext
    intro w
    simp [coe_basisTw]
  exact LinearMap.congr_fun h x

end ReversalBridges

section OneDimensionalCharacters

variable {R : Type*} [CommRing R]

/-- `PaperLib.TypeAHeckeAlgebra.indexCharacter` is compatible with iterated parabolic
inclusions. -/
@[simp]
theorem indexCharacter_parabolicIncl (q : Rˣ) {m n : ℕ} (h : m ≤ n)
    (x : TypeAHeckeAlgebra R q m) :
    indexCharacter R q n (parabolicIncl R q h x) = indexCharacter R q m x := by
  rw [← indexCharacter_toInfinite_eq, toInfinite_parabolicIncl, indexCharacter_toInfinite_eq]

/-- `PaperLib.TypeAHeckeAlgebra.signCharacter` is compatible with iterated parabolic
inclusions. -/
@[simp]
theorem signCharacter_parabolicIncl (q : Rˣ) {m n : ℕ} (h : m ≤ n)
    (x : TypeAHeckeAlgebra R q m) :
    signCharacter R q n (parabolicIncl R q h x) = signCharacter R q m x := by
  rw [← signCharacter_toInfinite_eq, toInfinite_parabolicIncl, signCharacter_toInfinite_eq]

/-- `PaperLib.TypeAHeckeAlgebra.indexCharacter` is invariant under the shifted-tail inclusion. -/
theorem indexCharacter_tailIncl (q : Rˣ) (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    indexCharacter R q (n + 1) (tailIncl q n x) = indexCharacter R q n x := by
  have h : (indexCharacter R q (n + 1)).comp (tailIncl q n) = indexCharacter R q n :=
    hom_ext fun i ↦ by simp
  exact AlgHom.congr_fun h x

/-- `PaperLib.TypeAHeckeAlgebra.signCharacter` is invariant under the shifted-tail inclusion. -/
theorem signCharacter_tailIncl (q : Rˣ) (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    signCharacter R q (n + 1) (tailIncl q n x) = signCharacter R q n x := by
  have h : (signCharacter R q (n + 1)).comp (tailIncl q n) = signCharacter R q n :=
    hom_ext fun i ↦ by simp
  exact AlgHom.congr_fun h x

variable (R) in
/-- The Iwahori–Matsumoto involution `H_n(q) ≃ₐ[R] H_n(q⁻¹)` sending `T_i ↦ -T_i`, constructed
as the composition of parameter inversion `paramInvEquiv` with the complement automorphism
`complementEquiv`. -/
def invNegEquiv (q : Rˣ) (n : ℕ) :
    TypeAHeckeAlgebra R q n ≃ₐ[R] TypeAHeckeAlgebra R q⁻¹ n :=
  (paramInvEquiv q n).trans (complementEquiv q⁻¹ n)

variable (R) in
/-- `invNegEquiv` is the composition of `paramInvEquiv` followed by `complementEquiv`. -/
theorem invNegEquiv_def (q : Rˣ) (n : ℕ) :
    invNegEquiv R q n = (paramInvEquiv q n).trans (complementEquiv q⁻¹ n) := by rfl

/-- `invNegEquiv` also equals `complementEquiv` followed by `paramInvEquiv`. -/
theorem invNegEquiv_eq_complementEquiv_trans_paramInvEquiv (q : Rˣ) (n : ℕ) :
    invNegEquiv R q n = (complementEquiv q n).trans (paramInvEquiv q n) :=
  AlgEquiv.ext fun x ↦ complementEquiv_paramInvEquiv q n x

/-- The Iwahori–Matsumoto involution negates every generator `T i`. -/
@[simp]
theorem invNegEquiv_T (q : Rˣ) (n : ℕ) (i : Fin (n - 1)) :
    invNegEquiv R q n (T q i) = -T q⁻¹ i := by
  change complementEquiv q⁻¹ n (paramInvEquiv q n (T q i)) = -T q⁻¹ i
  rw [paramInvEquiv_T, map_add, complementEquiv_T, AlgEquiv.commutes, inv_inv, map_sub, map_sub]
  abel

/-- The inverse of `invNegEquiv` also negates every generator. -/
@[simp]
theorem invNegEquiv_symm_T (q : Rˣ) (n : ℕ) (i : Fin (n - 1)) :
    (invNegEquiv R q n).symm (T q⁻¹ i) = -T q i := by
  apply (invNegEquiv R q n).injective
  simp

/-- On reduced-word basis elements, `invNegEquiv` multiplies `T_w` by `(-1)^(ℓ(w))`. -/
@[simp]
theorem invNegEquiv_Tw (q : Rˣ) {n : ℕ} {W : Type*} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W) (w : W) :
    invNegEquiv R q n (Tw q cs w) = (-1 : R) ^ cs.length w • Tw q⁻¹ cs w :=
  map_Tw_of_map_T_eq_neg (invNegEquiv R q n).toAlgHom (invNegEquiv_T q n) cs w

/-- `invNegEquiv` commutes with `negEquiv` up to the parameter identification `(-q)⁻¹ = -q⁻¹`. -/
theorem negEquiv_invNegEquiv (q : Rˣ) (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    negEquiv R q⁻¹ n (invNegEquiv R q n x) =
      congrParam inv_neg (invNegEquiv R (-q) n (negEquiv R q n x)) := by
  have h : (negEquiv R q⁻¹ n).toAlgHom.comp (invNegEquiv R q n).toAlgHom =
      (congrParam (inv_neg (a := q))).toAlgHom.comp
        ((invNegEquiv R (-q) n).toAlgHom.comp (negEquiv R q n).toAlgHom) :=
    hom_ext fun i ↦ by
      change negEquiv R q⁻¹ n (invNegEquiv R q n (T q i)) =
        congrParam inv_neg (invNegEquiv R (-q) n (negEquiv R q n (T q i)))
      rw [invNegEquiv_T, map_neg, negEquiv_T, neg_neg, negEquiv_T, map_neg, invNegEquiv_T,
        neg_neg, congrParam_T]
  exact AlgHom.congr_fun h x

/-- The Iwahori–Matsumoto involution pulls `indexCharacter` back to `signCharacter`. -/
@[simp]
theorem indexCharacter_invNegEquiv (q : Rˣ) (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    indexCharacter R q⁻¹ n (invNegEquiv R q n x) = signCharacter R q n x := by
  change indexCharacter R q⁻¹ n (complementEquiv q⁻¹ n (paramInvEquiv q n x)) = _
  simp

/-- The Iwahori–Matsumoto involution pulls `signCharacter` back to `indexCharacter`. -/
@[simp]
theorem signCharacter_invNegEquiv (q : Rˣ) (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    signCharacter R q⁻¹ n (invNegEquiv R q n x) = indexCharacter R q n x := by
  change signCharacter R q⁻¹ n (complementEquiv q⁻¹ n (paramInvEquiv q n x)) = _
  simp

private theorem eq_of_braid_of_isUnit {a b : R} (ha : IsUnit a) (hb : IsUnit b)
    (h : a * b * a = b * a * b) : a = b := by
  have hmul : (a * b) * a = (a * b) * b := by
    calc
      (a * b) * a = b * a * b := h
      _ = (a * b) * b := by ring
  exact (ha.mul hb).mul_left_cancel hmul

/-- Every one-dimensional character `H_n(q) →ₐ[R] R` over any commutative ring `R` takes the
same value on all generators `T i`. -/
theorem algHom_T_eq_of_commRing (q : Rˣ) {n : ℕ} (φ : TypeAHeckeAlgebra R q n →ₐ[R] R)
    (i j : Fin (n - 1)) :
    φ (T q i) = φ (T q j) := by
  have hadj : ∀ {a b : Fin (n - 1)}, (a : ℕ) + 1 = b → φ (T q a) = φ (T q b) := by
    intro a b hab
    have hbraid := congrArg φ (T_braid (q := q) (.inl hab))
    simp only [map_mul] at hbraid
    exact eq_of_braid_of_isUnit ((isUnit_T (q := q) a).map φ) ((isUnit_T (q := q) b).map φ) hbraid
  have hzero : ∀ k : ℕ, (hk : k < n - 1) → φ (T q ⟨k, hk⟩) = φ (T q ⟨0, by omega⟩) := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      have hstep : φ (T q ⟨k, by omega⟩) = φ (T q ⟨k + 1, hk⟩) := hadj rfl
      rw [← hstep, ih (by omega)]
  rw [hzero i.val i.isLt, hzero j.val j.isLt]

/-- Every one-dimensional character of the infinite type-A Hecke algebra over any commutative
ring `R` takes the same value on all generators `T i`. -/
theorem infiniteAlgHom_T_eq_of_commRing (q : Rˣ) (φ : InfiniteTypeAHeckeAlgebra R q →ₐ[R] R)
    (i j : ℕ) :
    φ (InfiniteTypeAHeckeAlgebra.T q i) = φ (InfiniteTypeAHeckeAlgebra.T q j) := by
  have hadj : ∀ k : ℕ,
      φ (InfiniteTypeAHeckeAlgebra.T q k) = φ (InfiniteTypeAHeckeAlgebra.T q (k + 1)) := by
    intro k
    have hbraid := congrArg φ (InfiniteTypeAHeckeAlgebra.T_braid (q := q) k)
    simp only [map_mul] at hbraid
    exact eq_of_braid_of_isUnit
      ((InfiniteTypeAHeckeAlgebra.isUnit_T (q := q) k).map φ)
      ((InfiniteTypeAHeckeAlgebra.isUnit_T (q := q) (k + 1)).map φ) hbraid
  have hzero : ∀ k : ℕ,
      φ (InfiniteTypeAHeckeAlgebra.T q k) = φ (InfiniteTypeAHeckeAlgebra.T q 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [← hadj k, ih]
  rw [hzero i, hzero j]

/-- **Classification of one-dimensional representations of `H_n(q)`:** Over any commutative
ring `R` without zero divisors, every `R`-algebra character `φ : H_n(q) →ₐ[R] R` is either
`PaperLib.TypeAHeckeAlgebra.indexCharacter R q n` or
`PaperLib.TypeAHeckeAlgebra.signCharacter R q n`. -/
theorem heckeOneDimIndex_signCharacters [NoZeroDivisors R] (q : Rˣ) {n : ℕ}
    (φ : TypeAHeckeAlgebra R q n →ₐ[R] R) :
    φ = indexCharacter R q n ∨ φ = signCharacter R q n := by
  by_cases hn : 2 ≤ n
  · let i₀ : Fin (n - 1) := ⟨0, by omega⟩
    have hquad := congrArg φ (T_sub_algebraMap_mul_T_add_algebraMap_eq_zero (q := q) i₀)
    simp only [map_mul, map_sub, map_add, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, map_zero] at hquad
    rcases mul_eq_zero.mp hquad with h1 | h2
    · left
      apply hom_ext
      intro i
      rw [algHom_T_eq_of_commRing q φ i i₀, indexCharacter_T]
      exact sub_eq_zero.mp h1
    · right
      apply hom_ext
      intro i
      rw [algHom_T_eq_of_commRing q φ i i₀, signCharacter_T]
      exact eq_neg_of_add_eq_zero_left h2
  · left
    apply hom_ext
    intro i
    exact absurd i.isLt (by omega)

/-- **Classification of one-dimensional representations of `H_∞(q)`:** Over any commutative
ring `R` without zero divisors, every `R`-algebra character of the infinite type-A Hecke
algebra is either `indexCharacter` or `signCharacter`. -/
theorem infiniteHeckeOneDimIndex_signCharacters [NoZeroDivisors R] (q : Rˣ)
    (φ : InfiniteTypeAHeckeAlgebra R q →ₐ[R] R) :
    φ = InfiniteTypeAHeckeAlgebra.indexCharacter R q ∨
      φ = InfiniteTypeAHeckeAlgebra.signCharacter R q := by
  have hquad := congrArg φ
    (InfiniteTypeAHeckeAlgebra.T_sub_algebraMap_mul_T_add_algebraMap_eq_zero (q := q) 0)
  simp only [map_mul, map_sub, map_add, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply, map_zero] at hquad
  rcases mul_eq_zero.mp hquad with h1 | h2
  · left
    apply InfiniteTypeAHeckeAlgebra.hom_ext
    intro i
    rw [infiniteAlgHom_T_eq_of_commRing q φ i 0, InfiniteTypeAHeckeAlgebra.indexCharacter_T]
    exact sub_eq_zero.mp h1
  · right
    apply InfiniteTypeAHeckeAlgebra.hom_ext
    intro i
    rw [infiniteAlgHom_T_eq_of_commRing q φ i 0, InfiniteTypeAHeckeAlgebra.signCharacter_T]
    exact eq_neg_of_add_eq_zero_left h2

/-- When `2 ≤ n` and `q ≠ -q⁻¹` in `R`, the index and sign characters of `H_n(q)` are
distinct. -/
theorem indexCharacter_ne_signCharacter (q : Rˣ) {n : ℕ}
    (hn : 2 ≤ n) (hq : (q : R) ≠ -(↑q⁻¹ : R)) :
    indexCharacter R q n ≠ signCharacter R q n := by
  intro heq
  have h0 := AlgHom.congr_fun heq (T q ⟨0, by omega⟩)
  rw [indexCharacter_T, signCharacter_T] at h0
  exact hq h0

/-- For `2 ≤ n`, the index and sign characters of `H_n(q)` coincide if and only if
`q = -q⁻¹` in `R`. -/
theorem indexCharacter_eq_signCharacter_iff (q : Rˣ) {n : ℕ} (hn : 2 ≤ n) :
    indexCharacter R q n = signCharacter R q n ↔ (q : R) = -(↑q⁻¹ : R) := by
  constructor
  · intro heq
    have h0 := AlgHom.congr_fun heq (T q ⟨0, by omega⟩)
    rw [indexCharacter_T, signCharacter_T] at h0
    exact h0
  · intro hq
    apply hom_ext
    intro i
    simp [hq]

/-- When `q ≠ -q⁻¹` in `R`, the index and sign characters of `H_∞(q)` are distinct. -/
theorem infiniteIndexCharacter_ne_signCharacter (q : Rˣ) (hq : (q : R) ≠ -(↑q⁻¹ : R)) :
    InfiniteTypeAHeckeAlgebra.indexCharacter R q ≠ InfiniteTypeAHeckeAlgebra.signCharacter R q := by
  intro heq
  have h0 := AlgHom.congr_fun heq (InfiniteTypeAHeckeAlgebra.T q 0)
  rw [InfiniteTypeAHeckeAlgebra.indexCharacter_T, InfiniteTypeAHeckeAlgebra.signCharacter_T] at h0
  exact hq h0

/-- The index and sign characters of `H_∞(q)` coincide if and only if `q = -q⁻¹` in `R`. -/
theorem infiniteIndexCharacter_eq_signCharacter_iff (q : Rˣ) :
    InfiniteTypeAHeckeAlgebra.indexCharacter R q = InfiniteTypeAHeckeAlgebra.signCharacter R q ↔
      (q : R) = -(↑q⁻¹ : R) := by
  constructor
  · intro heq
    have h0 := AlgHom.congr_fun heq (InfiniteTypeAHeckeAlgebra.T q 0)
    rw [InfiniteTypeAHeckeAlgebra.indexCharacter_T, InfiniteTypeAHeckeAlgebra.signCharacter_T] at h0
    exact h0
  · intro hq
    apply InfiniteTypeAHeckeAlgebra.hom_ext
    intro i
    simp [hq]

/-- Under specialization at `q = 1`, `PaperLib.TypeAHeckeAlgebra.indexCharacter` corresponds to
the canonical augmentation homomorphism `TauCeti.MonoidAlgebra.augmentation` of `R[S_n]`. -/
theorem augmentation_heckeToSymmetricGroupAlgEquivAtOne (n : ℕ)
    (x : TypeAHeckeAlgebra R (1 : Rˣ) n) :
    MonoidAlgebra.augmentation R (Equiv.Perm (Fin n))
        (heckeToSymmetricGroupAlgEquivAtOne R n x) =
      indexCharacter R (1 : Rˣ) n x := by
  have h : (MonoidAlgebra.augmentationLinearMap R (Equiv.Perm (Fin n))).comp
        (heckeToSymmetricGroupAlgEquivAtOne R n).toLinearMap =
      (indexCharacter R (1 : Rˣ) n).toLinearMap := by
    apply (basisTw (1 : Rˣ) (permCoxeterSystem n)).ext
    intro w
    simp [coe_basisTw, MonoidAlgebra.augmentationLinearMap_apply,
      MonoidAlgebra.augmentation_single]
  simpa only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgHom.toLinearMap_apply,
    MonoidAlgebra.augmentationLinearMap_apply] using LinearMap.congr_fun h x

variable (R) in
/-- The sign character `R[S_n] →ₐ[R] R`, sending `single w r` to `r * sign(w)`. -/
noncomputable def symmGroupAlgSignChar (n : ℕ) :
    MonoidAlgebra R (Equiv.Perm (Fin n)) →ₐ[R] R :=
  MonoidAlgebra.lift R R (Equiv.Perm (Fin n))
    ((Units.coeHom R).comp (TauCeti.signLinearCharacter R (Fin n)))

/-- `symmGroupAlgSignChar` sends a basis monomial `single w r` to `r * sign(w)`. -/
@[simp]
theorem symmGroupAlgSignChar_single (n : ℕ) (w : Equiv.Perm (Fin n)) (r : R) :
    symmGroupAlgSignChar R n (MonoidAlgebra.single w r) =
      r * ((Equiv.Perm.sign w : ℤ) : R) := by
  simp [symmGroupAlgSignChar, MonoidAlgebra.lift_single, TauCeti.coe_signLinearCharacter_apply]

/-- The symmetric-group sign character equals augmentation composed with `TauCeti.signTwist`. -/
theorem symmGroupAlgSignChar_eq_augmentation_signTwist (n : ℕ)
    (x : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    symmGroupAlgSignChar R n x =
      MonoidAlgebra.augmentation R (Equiv.Perm (Fin n))
        (TauCeti.signTwist R (Fin n) x) := by
  have h : (symmGroupAlgSignChar R n).toLinearMap =
      (MonoidAlgebra.augmentationLinearMap R (Equiv.Perm (Fin n))).comp
        (TauCeti.signTwist R (Fin n)).toLinearMap := by
    apply MonoidAlgebra.lhom_ext'
    intro w
    ext
    simp [MonoidAlgebra.augmentationLinearMap_apply, TauCeti.signTwist_single,
      MonoidAlgebra.augmentation_single, mul_comm]
  simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply,
    MonoidAlgebra.augmentationLinearMap_apply] using LinearMap.congr_fun h x

/-- Under specialization at `q = 1`, `PaperLib.TypeAHeckeAlgebra.signCharacter` corresponds to
`symmGroupAlgSignChar`. -/
theorem symmGroupAlgSignChar_heckeToSymmetricGroupAlgEquivAtOne (n : ℕ)
    (x : TypeAHeckeAlgebra R (1 : Rˣ) n) :
    symmGroupAlgSignChar R n (heckeToSymmetricGroupAlgEquivAtOne R n x) =
      signCharacter R (1 : Rˣ) n x := by
  have h : (symmGroupAlgSignChar R n).comp (heckeToSymmetricGroupAlgEquivAtOne R n).toAlgHom =
      signCharacter R (1 : Rˣ) n := by
    apply hom_ext
    intro i
    simp [sign_transposition_eq_neg_one]
  exact AlgHom.congr_fun h x

/-- Under specialization at `q = 1`, `PaperLib.TypeAHeckeAlgebra.signCharacter` equals
`TauCeti.MonoidAlgebra.augmentation` composed with `TauCeti.signTwist`. -/
theorem augmentation_signTwist_heckeToSymmetricGroupAlgEquivAtOne (n : ℕ)
    (x : TypeAHeckeAlgebra R (1 : Rˣ) n) :
    MonoidAlgebra.augmentation R (Equiv.Perm (Fin n))
        (TauCeti.signTwist R (Fin n) (heckeToSymmetricGroupAlgEquivAtOne R n x)) =
      signCharacter R (1 : Rˣ) n x := by
  rw [← symmGroupAlgSignChar_eq_augmentation_signTwist,
    symmGroupAlgSignChar_heckeToSymmetricGroupAlgEquivAtOne]

/-- Rescaled quadratic relation: the rescaled generator `q • T_i` satisfies
`(q • T_i - q^2)(q • T_i + 1) = 0`, matching the classical convention with parameter `q^2`. -/
theorem rescaled_T_quadratic_eq_zero (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    ((q : R) • T q i - algebraMap R _ ((q : R) ^ 2)) * ((q : R) • T q i + 1) = 0 := by
  have h1 : (q : R) • T q i - algebraMap R _ ((q : R) ^ 2) =
      (q : R) • (T q i - algebraMap R _ (q : R)) := by
    rw [smul_sub, Algebra.smul_def, Algebra.smul_def, ← map_mul, sq]
  have h2 : (q : R) • T q i + 1 = (q : R) • (T q i + algebraMap R _ (↑q⁻¹ : R)) := by
    rw [smul_add, Algebra.smul_def, Algebra.smul_def, ← map_mul, Units.mul_inv, map_one]
  rw [h1, h2, smul_mul_smul_comm, T_sub_algebraMap_mul_T_add_algebraMap_eq_zero, smul_zero]

/-- The index character sends the rescaled generator `q • T_i` to `q^2`. -/
theorem indexCharacter_rescaled_T (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    indexCharacter R q n ((q : R) • T q i) = (q : R) ^ 2 := by
  rw [map_smul, indexCharacter_T, smul_eq_mul, sq]

/-- The sign character sends the rescaled generator `q • T_i` to `-1`. -/
theorem signCharacter_rescaled_T (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    signCharacter R q n ((q : R) • T q i) = -1 := by
  rw [map_smul, signCharacter_T, smul_eq_mul, mul_neg, Units.mul_inv]

end OneDimensionalCharacters

section ConcreteWitnesses

private theorem witness_finrank_S2_int :
    Module.finrank ℤ (TypeAHeckeAlgebra ℤ (1 : ℤˣ) 2) = 2 := by
  convert finrank_typeAHeckeAlgebra_atOne (R := ℤ) 2
  · exact Subsingleton.elim _ _
  · rfl

private theorem witness_finrank_S3_rat (q : ℚˣ) :
    Module.finrank ℚ (TypeAHeckeAlgebra ℚ q 3) = 6 := by
  rw [finrank_typeAHeckeAlgebra (R := ℚ) q 3]
  rfl

private theorem witness_distinct_characters_S2_int :
    indexCharacter ℤ (1 : ℤˣ) 2 ≠ signCharacter ℤ (1 : ℤˣ) 2 := by
  apply indexCharacter_ne_signCharacter (1 : ℤˣ) (by omega)
  norm_num

private theorem witness_distinct_characters_S3_rat :
    let q : ℚˣ := Units.mk0 2 (by norm_num)
    indexCharacter ℚ q 3 ≠ signCharacter ℚ q 3 ∧
      indexCharacter ℚ q 3 ((q : ℚ) • T q ⟨0, by omega⟩) = 4 ∧
      signCharacter ℚ q 3 ((q : ℚ) • T q ⟨0, by omega⟩) = -1 := by
  intro q
  refine ⟨?_, ?_, ?_⟩
  · apply indexCharacter_ne_signCharacter q (by omega)
    have hq : (q : ℚ) = 2 := rfl
    have hqinv : (↑q⁻¹ : ℚ) = 1 / 2 := by
      have hm : (q : ℚ) * (↑q⁻¹ : ℚ) = 1 := q.mul_inv
      rw [hq] at hm
      linarith
    rw [hq, hqinv]
    norm_num
  · rw [indexCharacter_rescaled_T]
    change (2 : ℚ) ^ 2 = 4
    norm_num
  · exact signCharacter_rescaled_T q ⟨0, by omega⟩

private theorem witness_reverse_threeCycle_S3 (q : ℚˣ) :
    let c : Equiv.Perm (Fin 3) :=
      BraidGroup.transposition ⟨0, by omega⟩ * BraidGroup.transposition ⟨1, by omega⟩
    c ≠ c⁻¹ ∧
      reverse q 3 (Tw q (permCoxeterSystem 3) c) = Tw q (permCoxeterSystem 3) c⁻¹ ∧
      reverse q 3 (Tw q (permCoxeterSystem 3) c) ≠ Tw q (permCoxeterSystem 3) c := by
  intro c
  have hc : c ≠ c⁻¹ := by
    intro h
    have h0 : (c ⟨0, by omega⟩ : ℕ) = (c⁻¹ ⟨0, by omega⟩ : ℕ) :=
      congrArg (fun σ : Equiv.Perm (Fin 3) ↦ (σ ⟨0, by omega⟩ : ℕ)) h
    have h1 : (c ⟨0, by omega⟩ : ℕ) = 1 := by
      change (BraidGroup.transposition ⟨0, by omega⟩
        (BraidGroup.transposition ⟨1, by omega⟩ ⟨0, by omega⟩) : ℕ) = 1
      rw [BraidGroup.val_transposition_apply, BraidGroup.val_transposition_apply]
      norm_num
    have h2 : (c⁻¹ ⟨0, by omega⟩ : ℕ) = 2 := by
      have hcinv : c⁻¹ =
          BraidGroup.transposition ⟨1, by omega⟩ * BraidGroup.transposition ⟨0, by omega⟩ := by
        simp [c, mul_inv_rev, BraidGroup.transposition_eq_swap]
      rw [hcinv]
      change (BraidGroup.transposition ⟨1, by omega⟩
        (BraidGroup.transposition ⟨0, by omega⟩ ⟨0, by omega⟩) : ℕ) = 2
      rw [BraidGroup.val_transposition_apply, BraidGroup.val_transposition_apply]
      norm_num
    rw [h1, h2] at h0
    omega
  refine ⟨hc, reverse_Tw q (permCoxeterSystem 3) c, ?_⟩
  rw [reverse_Tw]
  intro heq
  exact hc ((linearIndependent_Tw (q := q) (permCoxeterSystem 3)).injective heq).symm

end ConcreteWitnesses

end PaperLib.RepresentationTheory.HeckeAlgebra
