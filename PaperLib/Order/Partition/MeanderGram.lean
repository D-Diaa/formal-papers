/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Partition.Mobius
public import PaperLib.Order.Partition.TwoRowCategory
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevRescaled
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Combinatorics.NoncrossingPartition.Geodesic
public import TauCeti.Combinatorics.NoncrossingPartition.PerfectMatching

import PaperLib.Order.Partition.ColoredMeanderDeterminant
import PaperLib.Order.Partition.FussCatalanCounting
import PaperLib.Order.Partition.MeanderRootMultiplicity
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.Basic
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Partition Gram Determinants, Fattening Bijections, and the Meander Determinant

Linear-algebraic and combinatorial theory of full, noncrossing, and meander partition Gram
matrices:

1. **Zeta–Möbius inversion and Lindström's full partition Gram determinant**:
   `Finpartition.zetaMatrix` and `Finpartition.mobiusMatrix` are mutually inverse matrices of
   determinant `1`, factoring `Finpartition.partitionGramMatrix` via `Finpartition.lindstromMatrix`
   and giving `(partitionGramMatrix R ι x).det` in descending-factorial form, together with monicity
   and degree `∑ P, #P.parts` of `Finpartition.subGramMatrix`.
2. **Fattening–shrinking bijection `NC(k) ≃ NC_2(2k)` and Gram matrix conjugation**:
   `Finpartition.fatteningEquiv` relates `NC(k)` and `NC_2(2k)` with join block-count law
   `#(fatten π ⊔ fatten σ).parts + #π.parts + #σ.parts = k + 2 * #(π ⊔ σ).parts` and evaluates low
   base cases (`NC_2(0)`, `NC_2(2)`, `NC_2(4)`, `NC(3)`, `NC_2(6)`).
3. **Di Francesco's Chebyshev meander Gram determinant and noncrossing corollary**:
   `Finpartition.det_meanderGramMatrix_even_zpow` (Di Francesco 1998), parity extension
   `Finpartition.det_meanderGramMatrix_zpow`, Kreweras exponent sum
   `Finpartition.sum_two_mul_card_parts_sub_nc_eq_catalan`, and noncrossing Gram determinant
   `Finpartition.det_ncGramMatrix_sq_zpow`.

## Main declarations

* `Finpartition.zetaMatrix`, `Finpartition.mobiusMatrix`, `Finpartition.descFactorialPoly`,
  `Finpartition.lindstromMatrix`, `Finpartition.partitionGramMatrix`, `Finpartition.subGramMatrix`
* `Finpartition.det_partitionGramMatrix`, `Finpartition.det_partitionGramMatrix_eq_prod_pow`,
  `Finpartition.monic_det_subGramMatrix_X`, `Finpartition.natDegree_det_subGramMatrix_X`
* `Finpartition.doublePermMatching`, `Finpartition.shrinkPairing`, `Finpartition.fatteningEquiv`,
  `Finpartition.card_parts_sup_fatteningEquiv`, `Finpartition.meanderGramMatrix`,
  `Finpartition.ncGramMatrix`
* `PaperLib.Polynomial.Chebyshev.meanderChebyshev`, `Finpartition.meanderBallotF`,
  `Finpartition.meanderExpD`, `Finpartition.meanderExpFrac`,
  `Finpartition.det_meanderGramMatrix_even_zpow`,
  `Finpartition.det_meanderGramMatrix_zpow`,
  `Finpartition.sum_two_mul_card_parts_sub_nc_eq_catalan`,
  `Finpartition.det_ncGramMatrix_sq_zpow`
-/

public section

open Finset Matrix Polynomial PaperLib.Polynomial.Chebyshev
open PaperLib.Finpartition (gramEntry gramEntry_def gramEntry_eq_sum_descFactorial)

namespace Finpartition

/-! ### 1. Zeta–Möbius Matrices, Lindström Factorization, and Full Partition Gram Determinant -/

/-- Polynomial descending factorial `∏ j : Fin r, (x - j)` evaluated at `x : R`. -/
def descFactorialPoly {R : Type*} [CommRing R] (r : ℕ) (x : R) : R :=
  ∏ j : Fin r, (x - (j.1 : R))

/-- Definitional formula for `Finpartition.descFactorialPoly`. -/
theorem descFactorialPoly_def {R : Type*} [CommRing R] (r : ℕ) (x : R) :
    descFactorialPoly r x = ∏ j : Fin r, (x - (j.1 : R)) := by rfl

/-- On natural-number casts `(N : R)`, `descFactorialPoly r (N : R)` agrees with
`(N.descFactorial r : R)`. -/
theorem descFactorialPoly_natCast {R : Type*} [CommRing R] (r N : ℕ) :
    descFactorialPoly r (N : R) = (N.descFactorial r : R) := by
  induction r with
  | zero => simp [descFactorialPoly]
  | succ r ih =>
      rw [descFactorialPoly_def, Fin.prod_univ_castSucc, Nat.descFactorial_succ, Nat.cast_mul]
      simp only [Fin.val_castSucc, Fin.val_last]
      change descFactorialPoly r (N : R) * ((N : R) - (r : R)) =
        ((N - r : ℕ) : R) * (N.descFactorial r : R)
      rw [ih]
      by_cases hN : r ≤ N
      · rw [Nat.cast_sub hN, mul_comm]
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hN), Nat.cast_zero, zero_mul, mul_zero]

section LindstromGram

variable (R : Type*) [CommRing R] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- Refinement zeta matrix `A(P, Q) = [P ≤ Q]` on `Finpartition (univ : Finset ι)`. -/
def zetaMatrix : Matrix (Finpartition (univ : Finset ι)) (Finpartition (univ : Finset ι)) R :=
  Matrix.of fun P Q ↦ if P ≤ Q then 1 else 0

/-- Entry evaluation of `Finpartition.zetaMatrix`. -/
@[simp, grind =] theorem zetaMatrix_apply (P Q : Finpartition (univ : Finset ι)) :
    zetaMatrix R ι P Q = if P ≤ Q then 1 else 0 := by rfl

/-- Incidence-algebra Möbius matrix `M(P, Q) = μ(P, Q)` on `Finpartition (univ : Finset ι)`. -/
noncomputable def mobiusMatrix :
    Matrix (Finpartition (univ : Finset ι)) (Finpartition (univ : Finset ι)) R :=
  Matrix.of fun P Q ↦ IncidenceAlgebra.mu R P Q

/-- Entry evaluation of `Finpartition.mobiusMatrix`. -/
@[simp, grind =] theorem mobiusMatrix_apply (P Q : Finpartition (univ : Finset ι)) :
    mobiusMatrix R ι P Q = IncidenceAlgebra.mu R P Q := by rfl

/-- Lindström upper-triangular weighted matrix `diag(τ ↦ x^{\underline{#τ}}) * Aᵀ`. -/
def lindstromMatrix (x : R) :
    Matrix (Finpartition (univ : Finset ι)) (Finpartition (univ : Finset ι)) R :=
  Matrix.diagonal (fun τ : Finpartition (univ : Finset ι) ↦ descFactorialPoly #τ.parts x) *
    (zetaMatrix R ι).transpose

/-- Full partition Gram matrix `G_x(P, Q) = x ^ #(P ⊔ Q).parts` on
`Finpartition (univ : Finset ι)`. -/
noncomputable def partitionGramMatrix (x : R) :
    Matrix (Finpartition (univ : Finset ι)) (Finpartition (univ : Finset ι)) R :=
  Matrix.of fun P Q ↦ x ^ #(P ⊔ Q).parts

/-- Entry evaluation of `Finpartition.partitionGramMatrix`. -/
@[simp, grind =] theorem partitionGramMatrix_apply (x : R) (P Q : Finpartition (univ : Finset ι)) :
    partitionGramMatrix R ι x P Q = x ^ #(P ⊔ Q).parts := by rfl

/-- Right inverse identity `zetaMatrix * mobiusMatrix = 1`. -/
@[simp] theorem zetaMatrix_mul_mobiusMatrix : zetaMatrix R ι * mobiusMatrix R ι = 1 := by
  ext P Q; simp only [Matrix.mul_apply, zetaMatrix_apply, mobiusMatrix_apply, Matrix.one_apply]
  let zI : IncidenceAlgebra R (Finpartition (univ : Finset ι)) := IncidenceAlgebra.zeta R
  let mI : IncidenceAlgebra R (Finpartition (univ : Finset ι)) := IncidenceAlgebra.mu R
  have hprod : (zI * mI) P Q = if P = Q then (1 : R) else 0 := by
    rw [show zI * mI = 1 from IncidenceAlgebra.zeta_mul_mu, IncidenceAlgebra.one_apply]
  have hcongr : (∑ τ : Finpartition (univ : Finset ι),
      (if P ≤ τ then (1 : R) else 0) * IncidenceAlgebra.mu R τ Q) =
      ∑ τ : Finpartition (univ : Finset ι), zI P τ * mI τ Q :=
    sum_congr rfl fun τ _ ↦ by
      rw [show zI P τ = if P ≤ τ then 1 else 0 from IncidenceAlgebra.zeta_apply P τ]
  rw [hcongr, ← hprod, IncidenceAlgebra.mul_apply]; symm
  refine sum_subset (subset_univ _) fun τ _ hτ ↦ ?_
  rw [mem_Icc] at hτ; push Not at hτ
  by_cases hPτ : P ≤ τ
  · rw [IncidenceAlgebra.apply_eq_zero_of_not_le (hτ hPτ) mI, mul_zero]
  · rw [IncidenceAlgebra.apply_eq_zero_of_not_le hPτ zI, zero_mul]

/-- Left inverse identity `mobiusMatrix * zetaMatrix = 1`. -/
@[simp] theorem mobiusMatrix_mul_zetaMatrix : mobiusMatrix R ι * zetaMatrix R ι = 1 := by
  ext P Q; simp only [Matrix.mul_apply, zetaMatrix_apply, mobiusMatrix_apply, Matrix.one_apply]
  let zI : IncidenceAlgebra R (Finpartition (univ : Finset ι)) := IncidenceAlgebra.zeta R
  let mI : IncidenceAlgebra R (Finpartition (univ : Finset ι)) := IncidenceAlgebra.mu R
  have hprod : (mI * zI) P Q = if P = Q then (1 : R) else 0 := by
    rw [show mI * zI = 1 from IncidenceAlgebra.mu_mul_zeta R (Finpartition (univ : Finset ι)),
      IncidenceAlgebra.one_apply]
  have hcongr : (∑ τ : Finpartition (univ : Finset ι),
      IncidenceAlgebra.mu R P τ * (if τ ≤ Q then (1 : R) else 0)) =
      ∑ τ : Finpartition (univ : Finset ι), mI P τ * zI τ Q :=
    sum_congr rfl fun τ _ ↦ by
      rw [show zI τ Q = if τ ≤ Q then 1 else 0 from IncidenceAlgebra.zeta_apply τ Q]
  rw [hcongr, ← hprod, IncidenceAlgebra.mul_apply]; symm
  refine sum_subset (subset_univ _) fun τ _ hτ ↦ ?_
  rw [mem_Icc] at hτ; push Not at hτ
  by_cases hPτ : P ≤ τ
  · rw [IncidenceAlgebra.apply_eq_zero_of_not_le (hτ hPτ) zI, mul_zero]
  · rw [IncidenceAlgebra.apply_eq_zero_of_not_le hPτ mI, zero_mul]

/-- The refinement zeta matrix `zetaMatrix R ι` has determinant `1`. -/
@[simp] theorem det_zetaMatrix : (zetaMatrix R ι).det = 1 := by
  let M := Fintype.card (Finpartition (univ : Finset ι))
  let e₀ : Fin M ≃ Finpartition (univ : Finset ι) := (Fintype.equivFin _).symm
  let f : Fin M → OrderDual ℕ := fun i ↦ OrderDual.toDual #(e₀ i).parts
  let σ : Equiv.Perm (Fin M) := Tuple.sort f
  let e : Fin M ≃ Finpartition (univ : Finset ι) := σ.trans e₀
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have htri : (Matrix.reindex e.symm e.symm (zetaMatrix R ι)).IsUpperTriangular := by
    intro i j hij; change zetaMatrix R ι (e i) (e j) = 0
    rw [zetaMatrix_apply, ite_eq_right_iff]; intro hle
    have hlt := card_parts_lt_of_lt (lt_of_le_of_ne hle fun h ↦ hij.ne' (e.injective h))
    have hge : #(e i).parts ≤ #(e j).parts := hmono hij.le; omega
  rw [← Matrix.det_reindex_self e.symm (zetaMatrix R ι), Matrix.det_of_isUpperTriangular htri]
  exact prod_eq_one fun i _ ↦ by change zetaMatrix R ι (e i) (e i) = 1; simp

/-- Rota's Möbius matrix `mobiusMatrix R ι` has determinant `1`. -/
@[simp] theorem det_mobiusMatrix : (mobiusMatrix R ι).det = 1 := by
  have h := congrArg Matrix.det (zetaMatrix_mul_mobiusMatrix R ι)
  rwa [det_mul, det_zetaMatrix, one_mul, det_one] at h

/-- At natural-number casts `(N : R)`, `partitionGramMatrix R ι (N : R)` agrees with
`PaperLib.Finpartition.gramEntry R (N : R)`. -/
theorem partitionGramMatrix_natCast_apply (N : ℕ) (P Q : Finpartition (univ : Finset ι)) :
    partitionGramMatrix R ι (N : R) P Q = gramEntry R (N : R) P Q := by
  rw [partitionGramMatrix_apply, gramEntry_def]

/-- **Lindström factorization of the full partition Gram matrix** over any commutative ring `R` and
any parameter `x : R`: `partitionGramMatrix R ι x = zetaMatrix R ι * lindstromMatrix R ι x`. -/
theorem partitionGramMatrix_eq_zetaMatrix_mul_lindstromMatrix (x : R) :
    partitionGramMatrix R ι x = zetaMatrix R ι * lindstromMatrix R ι x := by
  ext P Q
  let lhsP : ℤ[X] := Polynomial.X ^ #(P ⊔ Q).parts
  let rhsP : ℤ[X] := ∑ τ : Finpartition (univ : Finset ι),
    (if P ≤ τ then (1 : ℤ[X]) else 0) *
      (∏ j : Fin #τ.parts, (Polynomial.X - Polynomial.C (j.1 : ℤ))) * (if Q ≤ τ then 1 else 0)
  have hpoly : lhsP = rhsP := by
    apply Polynomial.eq_of_infinite_eval_eq lhsP rhsP
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))).mono ?_
    rintro _ ⟨N, rfl⟩
    let evN : ℤ[X] →+* ℤ := Polynomial.evalRingHom (N : ℤ)
    change evN lhsP = evN rhsP
    simp only [lhsP, rhsP, map_pow, map_sum, map_mul, map_prod, map_sub]
    rw [show evN Polynomial.X = (N : ℤ) from Polynomial.eval_X]
    have hgram := gramEntry_eq_sum_descFactorial (R := ℤ) N P Q; rw [gramEntry_def] at hgram
    refine hgram.trans (sum_congr rfl fun τ _ ↦ ?_)
    have hP : evN (if P ≤ τ then (1 : ℤ[X]) else 0) = if P ≤ τ then (1 : ℤ) else 0 := by
      split_ifs <;> simp
    have hQ : evN (if Q ≤ τ then (1 : ℤ[X]) else 0) = if Q ≤ τ then (1 : ℤ) else 0 := by
      split_ifs <;> simp
    rw [hP, hQ, ← descFactorialPoly_natCast #τ.parts N, descFactorialPoly_def]; congr 2
    exact prod_congr rfl fun j _ ↦ by
      change (N : ℤ) - (j.1 : ℤ) = (N : ℤ) - Polynomial.eval (N : ℤ) (Polynomial.C (j.1 : ℤ))
      rw [Polynomial.eval_C]
  let φ : ℤ[X] →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) x
  have heval := congrArg φ hpoly
  simp only [lhsP, rhsP, map_pow, map_sum, map_mul, map_prod, map_sub] at heval
  rw [show φ Polynomial.X = x from Polynomial.eval₂_X (Int.castRingHom R) x] at heval
  have heval' : x ^ #(P ⊔ Q).parts = ∑ τ : Finpartition (univ : Finset ι),
      (if P ≤ τ then (1 : R) else 0) * descFactorialPoly #τ.parts x * (if Q ≤ τ then 1 else 0) :=
    heval.trans <| sum_congr rfl fun τ _ ↦ by
      have hP : φ (if P ≤ τ then (1 : ℤ[X]) else 0) = if P ≤ τ then (1 : R) else 0 := by
        split_ifs <;> simp
      have hQ : φ (if Q ≤ τ then (1 : ℤ[X]) else 0) = if Q ≤ τ then (1 : R) else 0 := by
        split_ifs <;> simp
      rw [hP, hQ, descFactorialPoly_def]; congr 2; refine prod_congr rfl fun j _ ↦ ?_
      change x - Polynomial.eval₂ (Int.castRingHom R) x (Polynomial.C (j.1 : ℤ)) = x - (j.1 : R)
      simp
  rw [partitionGramMatrix_apply, heval', lindstromMatrix, ← Matrix.mul_assoc, Matrix.mul_apply]
  exact sum_congr rfl fun τ _ ↦ by
    rw [Matrix.mul_diagonal, zetaMatrix_apply, Matrix.transpose_apply, zetaMatrix_apply]

/-- Determinant of `lindstromMatrix R ι x`. -/
theorem det_lindstromMatrix (x : R) :
    (lindstromMatrix R ι x).det =
      ∏ τ : Finpartition (univ : Finset ι), descFactorialPoly #τ.parts x := by
  rw [lindstromMatrix, det_mul, det_diagonal, det_transpose, det_zetaMatrix, mul_one]

/-- **Lindström's full partition Gram determinant**: for any commutative ring `R` and `x : R`,
`(partitionGramMatrix R ι x).det = ∏ τ, ∏ j < #τ.parts, (x - j)`. -/
theorem det_partitionGramMatrix (x : R) :
    (partitionGramMatrix R ι x).det =
      ∏ τ : Finpartition (univ : Finset ι), descFactorialPoly #τ.parts x := by
  rw [partitionGramMatrix_eq_zetaMatrix_mul_lindstromMatrix, det_mul, det_zetaMatrix, one_mul,
    det_lindstromMatrix]

private lemma card_parts_le_fintype_card {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Finpartition (univ : Finset α)) : #τ.parts ≤ Fintype.card α := by
  have hc := congrArg Finset.card
    (show τ.parts.biUnion id = (univ : Finset α) by rw [← sup_eq_biUnion]; exact τ.sup_parts)
  rw [card_biUnion (fun A hA B hB hne ↦ τ.disjoint hA hB hne), card_univ] at hc
  exact (by simp : #τ.parts = ∑ _B ∈ τ.parts, 1).trans_le
    ((sum_le_sum fun B hB ↦ (τ.nonempty_of_mem_parts hB).card_pos).trans_eq hc)

/-- Regrouped factor-power form of Lindström's partition Gram determinant. -/
theorem det_partitionGramMatrix_eq_prod_pow (x : R) :
    (partitionGramMatrix R ι x).det =
      ∏ j : Fin (Fintype.card ι), (x - (j.1 : R)) ^
        #(univ.filter fun τ : Finpartition (univ : Finset ι) ↦ j.1 < #τ.parts) := by
  rw [det_partitionGramMatrix]
  have hfac : ∀ τ : Finpartition (univ : Finset ι), descFactorialPoly #τ.parts x =
      ∏ j : Fin (Fintype.card ι), if j.1 < #τ.parts then x - (j.1 : R) else 1 := fun τ ↦ by
    rw [descFactorialPoly_def, ← prod_filter]
    exact prod_bij (fun (i : Fin #τ.parts) _ ↦ ⟨i.1, lt_of_lt_of_le i.2
        (card_parts_le_fintype_card τ)⟩)
      (fun i _ ↦ mem_filter.mpr ⟨mem_univ _, i.2⟩)
      (fun (i₁ : Fin #τ.parts) _ (i₂ : Fin #τ.parts) _ h ↦
        Fin.ext (congrArg (fun x : Fin (Fintype.card ι) ↦ x.1) h))
      (fun j hj ↦ ⟨⟨j.1, (mem_filter.mp hj).2⟩, mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  simp_rw [hfac]; rw [prod_comm]
  exact prod_congr rfl fun j _ ↦ by rw [prod_ite, prod_const_one, mul_one, prod_const]

end LindstromGram

/-- Subfamily partition Gram matrix restricted to `{P : Finpartition (univ : Finset ι) // p P}`. -/
noncomputable def subGramMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Type*) [CommRing R] (p : Finpartition (univ : Finset ι) → Prop) (x : R) :
    Matrix {P : Finpartition (univ : Finset ι) // p P}
      {P : Finpartition (univ : Finset ι) // p P} R :=
  Matrix.of fun P Q ↦ x ^ #(P.1 ⊔ Q.1).parts

/-- Entry evaluation of `Finpartition.subGramMatrix`. -/
@[simp, grind =] theorem subGramMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Type*) [CommRing R] (p : Finpartition (univ : Finset ι) → Prop) (x : R)
    (P Q : {P : Finpartition (univ : Finset ι) // p P}) :
    subGramMatrix R p x P Q = x ^ #(P.1 ⊔ Q.1).parts := by rfl

private theorem two_mul_card_parts_sup_lt_of_ne {α : Type*} [DecidableEq α] {s : Finset α}
    {P Q : Finpartition s} (hne : P ≠ Q) :
    2 * #(P ⊔ Q).parts < #P.parts + #Q.parts := by
  have hle_parts : ∀ {A B : Finpartition s}, A ≤ B → #B.parts ≤ #A.parts := fun {A B} hAB ↦
    (eq_or_lt_of_le hAB).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (card_parts_lt_of_lt hlt).le
  have hP : #(P ⊔ Q).parts ≤ #P.parts := hle_parts le_sup_left
  have hQ : #(P ⊔ Q).parts ≤ #Q.parts := hle_parts le_sup_right
  by_cases hPeq : P = P ⊔ Q
  · have := card_parts_lt_of_lt
      (lt_of_le_of_ne le_sup_right fun hQeq ↦ hne (hPeq.trans hQeq.symm)); omega
  · have := card_parts_lt_of_lt (lt_of_le_of_ne le_sup_left hPeq); omega

private lemma det_subGramMatrix_X_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] [Nontrivial R]
    (p : Finpartition (univ : Finset ι) → Prop) [DecidablePred p] :
    ∃ rest : R[X], (subGramMatrix R[X] p Polynomial.X).det =
      Polynomial.X ^ (∑ P : {P : Finpartition (univ : Finset ι) // p P}, #P.1.parts) + rest ∧
      rest.degree <
        (Polynomial.X ^ (∑ P : {P : Finpartition (univ : Finset ι) // p P}, #P.1.parts) :
          R[X]).degree := by
  let S := {P : Finpartition (univ : Finset ι) // p P}
  let D : ℕ := ∑ P : S, #P.1.parts
  refine ⟨∑ σ ∈ univ.erase (1 : Equiv.Perm S),
      Equiv.Perm.sign σ • ∏ P : S, subGramMatrix R[X] p Polynomial.X (σ P) P, ?_, ?_⟩
  · rw [det_apply, ← add_sum_erase _ _ (mem_univ (1 : Equiv.Perm S))]; congr 1
    simp only [Equiv.Perm.sign_one, one_smul]
    rw [show (∏ P : S, subGramMatrix R[X] p Polynomial.X ((1 : Equiv.Perm S) P) P) =
        ∏ P : S, (Polynomial.X : R[X]) ^ #P.1.parts from
      prod_congr rfl fun P _ ↦ by change subGramMatrix R[X] p Polynomial.X P P = _; simp,
      prod_pow_eq_pow_sum]
  · rw [degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (∑ P : S, #P.1.parts))).mpr fun σ hσ ↦ ?_
    have hσ1 : σ ≠ 1 := (mem_erase.mp hσ).1
    have hdeg_lt : ∑ P : S, #((σ P).1 ⊔ P.1).parts < D := by
      obtain ⟨P₀, hP₀⟩ : ∃ P₀ : S, σ P₀ ≠ P₀ := by
        by_contra hall; push Not at hall; exact hσ1 (Equiv.ext hall)
      have hsum2 :
          2 * ∑ P : S, #((σ P).1 ⊔ P.1).parts < ∑ P : S, (#(σ P).1.parts + #P.1.parts) := by
        rw [mul_sum]
        refine sum_lt_sum (fun P _ ↦ ?_) ⟨P₀, mem_univ P₀,
          two_mul_card_parts_sup_lt_of_ne (Subtype.coe_ne_coe.mpr hP₀)⟩
        by_cases hEq : (σ P).1 = P.1
        · rw [hEq, sup_idem]; omega
        · exact (two_mul_card_parts_sup_lt_of_ne hEq).le
      rw [sum_add_distrib, show ∑ P : S, #(σ P).1.parts = D from
        Equiv.sum_comp σ (fun P : S ↦ #P.1.parts)] at hsum2
      change 2 * _ < D + D at hsum2; omega
    rw [show (∏ P : S, subGramMatrix R[X] p Polynomial.X (σ P) P) =
        Polynomial.X ^ (∑ P : S, #((σ P).1 ⊔ P.1).parts) by
      simp only [subGramMatrix_apply, prod_pow_eq_pow_sum]]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · rw [hs, one_smul, degree_X_pow]; exact WithBot.coe_lt_coe.mpr hdeg_lt
    · rw [hs, Units.neg_smul, one_smul, degree_neg, degree_X_pow]
      exact WithBot.coe_lt_coe.mpr hdeg_lt

/-- For any subfamily predicate `p`, `(subGramMatrix R[X] p Polynomial.X).det` is monic. -/
theorem monic_det_subGramMatrix_X {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] (p : Finpartition (univ : Finset ι) → Prop) [DecidablePred p] :
    ((subGramMatrix R[X] p Polynomial.X).det).Monic := by
  by_cases hN : Nontrivial R
  · obtain ⟨rest, hEq, hdeg⟩ := det_subGramMatrix_X_split (R := R) p
    rw [hEq]; exact (monic_X_pow _).add_of_left hdeg
  · rw [not_nontrivial_iff_subsingleton] at hN; exact Subsingleton.elim _ _

/-- Exact `natDegree` of `(subGramMatrix R[X] p Polynomial.X).det` over any nontrivial commutative
ring `R`. -/
theorem natDegree_det_subGramMatrix_X {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] [Nontrivial R]
    (p : Finpartition (univ : Finset ι) → Prop) [DecidablePred p] :
    ((subGramMatrix R[X] p Polynomial.X).det).natDegree =
      ∑ P : {P : Finpartition (univ : Finset ι) // p P}, #P.1.parts := by
  obtain ⟨rest, hEq, hdeg⟩ := det_subGramMatrix_X_split (R := R) p
  rw [hEq, natDegree_add_eq_left_of_degree_lt hdeg, natDegree_X_pow]

/-! ### 2. Fattening–Shrinking Bijection `NC(k) ≃ NC_2(2k)` and Gram Matrix Relation -/

section Fattening

private def paritySplitEquiv (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) where
  toFun
    | Sum.inl i => ⟨2 * i.1 + 1, by omega⟩
    | Sum.inr i => ⟨2 * i.1, by omega⟩
  invFun x := if x.1 % 2 = 1 then Sum.inl ⟨x.1 / 2, by omega⟩ else Sum.inr ⟨x.1 / 2, by omega⟩
  left_inv
    | Sum.inl i => by
        simp only [show (2 * i.1 + 1) % 2 = 1 by omega, ↓reduceIte]
        exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    | Sum.inr i => by
        simp only [show (2 * i.1) % 2 ≠ 1 by omega, ↓reduceIte]
        exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  right_inv x := Fin.ext (by by_cases h1 : x.1 % 2 = 1 <;> simp only [h1, ↓reduceIte] <;> omega)

private def bipairPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k ⊕ Fin k) where
  toFun
    | Sum.inl i => Sum.inr (σ i)
    | Sum.inr j => Sum.inl (σ.symm j)
  invFun
    | Sum.inl i => Sum.inr (σ i)
    | Sum.inr j => Sum.inl (σ.symm j)
  left_inv
    | Sum.inl i => congrArg Sum.inl (σ.symm_apply_apply i)
    | Sum.inr j => congrArg Sum.inr (σ.apply_symm_apply j)
  right_inv
    | Sum.inl i => congrArg Sum.inl (σ.symm_apply_apply i)
    | Sum.inr j => congrArg Sum.inr (σ.apply_symm_apply j)

/-- Doubled perfect matching on `Fin (2 * k)` associated to `σ : Equiv.Perm (Fin k)`, pairing
each odd position `2 * i + 1` with the even position `2 * (σ i)`. -/
def doublePermMatching {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    TauCeti.PerfectMatching (Fin (2 * k)) :=
  TauCeti.PerfectMatching.mk ((paritySplitEquiv k).permCongr (bipairPerm σ))
    (fun x ↦ by
      obtain ⟨s, rfl⟩ := (paritySplitEquiv k).surjective x
      rw [Equiv.permCongr_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]
      rcases s with i | j <;> simp [bipairPerm])
    (fun x hx ↦ by
      obtain ⟨s, rfl⟩ := (paritySplitEquiv k).surjective x
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hx
      rcases s with i | j <;> nomatch (paritySplitEquiv k).injective hx)

private lemma doublePermMatching_inl {k : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    (doublePermMatching σ).val (paritySplitEquiv k (Sum.inl i)) =
      paritySplitEquiv k (Sum.inr (σ i)) := by
  rw [doublePermMatching, TauCeti.PerfectMatching.val_mk, Equiv.permCongr_apply,
    Equiv.symm_apply_apply]; rfl

private lemma doublePermMatching_inr {k : ℕ} (σ : Equiv.Perm (Fin k)) (j : Fin k) :
    (doublePermMatching σ).val (paritySplitEquiv k (Sum.inr j)) =
      paritySplitEquiv k (Sum.inl (σ.symm j)) := by
  rw [doublePermMatching, TauCeti.PerfectMatching.val_mk, Equiv.permCongr_apply,
    Equiv.symm_apply_apply]; rfl

private lemma sumCongr_zpow {α β : Type*} (τ₁ : Equiv.Perm α) (τ₂ : Equiv.Perm β) (n : ℤ) :
    (Equiv.Perm.sumCongr τ₁ τ₂) ^ n = Equiv.Perm.sumCongr (τ₁ ^ n) (τ₂ ^ n) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih => rw [zpow_add_one, zpow_add_one, zpow_add_one, ih, Equiv.Perm.sumCongr_mul]
  | pred m ih =>
      have hm : -(m : ℤ) - 1 = -(m : ℤ) + (-1) := rfl
      rw [hm, zpow_add, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one, zpow_neg_one, ih,
        Equiv.Perm.sumCongr_inv, Equiv.Perm.sumCongr_mul]

private lemma orbitCount_sumCongr {α β : Type*} [Finite α] [Finite β]
    (τ₁ : Equiv.Perm α) (τ₂ : Equiv.Perm β) :
    TauCeti.orbitCount (Equiv.Perm.sumCongr τ₁ τ₂) =
      TauCeti.orbitCount τ₁ + TauCeti.orbitCount τ₂ := by
  rw [TauCeti.orbitCount_def, TauCeti.orbitCount_def, TauCeti.orbitCount_def]
  let s₁ := Equiv.Perm.SameCycle.setoid τ₁
  let s₂ := Equiv.Perm.SameCycle.setoid τ₂
  let s₁₂ := Equiv.Perm.SameCycle.setoid (Equiv.Perm.sumCongr τ₁ τ₂)
  let eqSum : Quotient s₁₂ ≃ Quotient s₁ ⊕ Quotient s₂ :=
    { toFun := Quotient.lift
        (fun x ↦ match x with
          | Sum.inl a => Sum.inl (Quotient.mk s₁ a)
          | Sum.inr b => Sum.inr (Quotient.mk s₂ b))
        (by
          rintro (a₁ | b₁) (a₂ | b₂) hsc <;> obtain ⟨n, hn⟩ := hsc
          · rw [sumCongr_zpow, Equiv.Perm.sumCongr_apply, Sum.map_inl] at hn
            exact congrArg Sum.inl (Quotient.sound (Exists.intro n (Sum.inl.inj hn)))
          · rw [sumCongr_zpow, Equiv.Perm.sumCongr_apply, Sum.map_inl] at hn; nomatch hn
          · rw [sumCongr_zpow, Equiv.Perm.sumCongr_apply, Sum.map_inr] at hn; nomatch hn
          · rw [sumCongr_zpow, Equiv.Perm.sumCongr_apply, Sum.map_inr] at hn
            exact congrArg Sum.inr (Quotient.sound (Exists.intro n (Sum.inr.inj hn))))
      invFun := fun y ↦ match y with
        | Sum.inl q => Quotient.lift (fun a ↦ Quotient.mk s₁₂ (Sum.inl a))
            (fun a₁ a₂ hsc ↦ by
              obtain ⟨n, hn⟩ := hsc
              exact Quotient.sound (Exists.intro n
                (by rw [sumCongr_zpow, Equiv.Perm.sumCongr_apply, Sum.map_inl, hn]))) q
        | Sum.inr q => Quotient.lift (fun b ↦ Quotient.mk s₁₂ (Sum.inr b))
            (fun b₁ b₂ hsc ↦ by
              obtain ⟨n, hn⟩ := hsc
              exact Quotient.sound (Exists.intro n
                (by rw [sumCongr_zpow, Equiv.Perm.sumCongr_apply, Sum.map_inr, hn]))) q
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by rcases x with a | b <;> rfl
      right_inv := fun y ↦ by rcases y with q | q <;> exact Quotient.inductionOn q fun _ ↦ rfl }
  rw [Nat.card_congr eqSum, Nat.card_sum]

private lemma orbitCount_finRotate_mul_doublePermMatching {k : ℕ}
    (σ : Equiv.Perm (Fin k)) :
    TauCeti.orbitCount (finRotate (2 * k) * (doublePermMatching σ).val) =
      TauCeti.orbitCount σ + TauCeti.orbitCount (σ⁻¹ * finRotate k) := by
  have hconj :
      (paritySplitEquiv k).permCongr (Equiv.Perm.sumCongr σ (finRotate k * σ⁻¹)) =
        finRotate (2 * k) * (doublePermMatching σ).val := by
    ext x
    obtain ⟨s, rfl⟩ := (paritySplitEquiv k).surjective x
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rcases s with i | i
    · rw [Equiv.Perm.sumCongr_apply, Sum.map_inl]
      change 2 * (σ i).1 + 1 =
        (finRotate (2 * k) ((doublePermMatching σ).val (paritySplitEquiv k (Sum.inl i)))).1
      rw [doublePermMatching_inl]
      have hσi : (σ i).1 < k := (σ i).2
      change 2 * (σ i).1 + 1 = (finRotate (2 * k) ⟨2 * (σ i).1, by omega⟩).1
      rw [Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)]
    · rw [Equiv.Perm.sumCongr_apply, Sum.map_inr]
      change 2 * ((finRotate k * σ⁻¹) i).1 =
        (finRotate (2 * k) ((doublePermMatching σ).val (paritySplitEquiv k (Sum.inr i)))).1
      rw [doublePermMatching_inr, Equiv.Perm.mul_apply]
      have hj : (σ.symm i).1 < k := (σ.symm i).2
      change 2 * (finRotate k (σ.symm i)).1 =
        (finRotate (2 * k) ⟨2 * (σ.symm i).1 + 1, by omega⟩).1
      by_cases hlast : (σ.symm i).1 + 1 = k
      · rw [Fin.coe_finRotate_eq_ite, Fin.coe_finRotate_eq_ite]
        dsimp only; split_ifs <;> omega
      · rw [Fin.coe_finRotate_of_add_one_lt (by omega),
          Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)]
        dsimp; omega
  rw [← hconj, Equiv.orbitCount_permCongr, orbitCount_sumCongr, TauCeti.orbitCount_mul_comm]

/-- Consecutive-pair equivalence relation `{2 * i, 2 * i + 1}` on `Fin (2 * k)` (`x / 2 = y / 2`).
-/
def collapsePairSetoid (k : ℕ) : Setoid (Fin (2 * k)) :=
  Setoid.ker fun x : Fin (2 * k) ↦ x.1 / 2

/-- Shrinking operation collapsing consecutive pairs `{2 * i, 2 * i + 1} ↦ i` on a partition of
`Fin (2 * k)`. -/
noncomputable def shrinkPairing {k : ℕ}
    (P : Finpartition (univ : Finset (Fin (2 * k)))) :
    Finpartition (univ : Finset (Fin k)) :=
  let sJoint : Setoid (Fin (2 * k)) :=
    { r := P.SameBlock
      iseqv := ⟨fun x ↦ P.sameBlock_refl (mem_univ x), fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩ } ⊔
      collapsePairSetoid k
  Finpartition.ofSubtypeSetoid univ
    ((sJoint.comap (fun i : Fin k ↦ paritySplitEquiv k (Sum.inr i))).comap Subtype.val)

/-- Fattening map sending `π : TauCeti.NoncrossingPartition (univ : Finset (Fin k))` to a
noncrossing pair partition of `Fin (2 * k)`. -/
noncomputable def fattenNC {k : ℕ}
    (π : TauCeti.NoncrossingPartition (univ : Finset (Fin k))) :
    {P : Finpartition (univ : Finset (Fin (2 * k))) // P.IsNoncrossing ∧ P.IsPairing} :=
  ⟨(doublePermMatching π.1.formPerm).toFinpartition, by
    refine ⟨?_, (doublePermMatching π.1.formPerm).isPairing_toFinpartition⟩
    rw [TauCeti.PerfectMatching.isNoncrossing_toFinpartition_iff]
    rcases eq_or_ne k 0 with rfl | hk
    · rw [Equiv.Perm.isNoncrossingMatching_iff]
      intro a; exact Fin.elim0 a
    · have _ : NeZero k := ⟨hk⟩
      rw [← (doublePermMatching π.1.formPerm).prop.orbitCount_finRotate_mul_eq_iff,
        orbitCount_finRotate_mul_doublePermMatching]
      exact TauCeti.NoncrossingPartition.orbitCount_formPerm_add_orbitCount_inv_mul_finRotate hk π⟩

/-- Shrinking `fattenNC π` recovers the underlying partition `π.1`. -/
@[simp] theorem shrinkPairing_fattenNC {k : ℕ}
    (π : TauCeti.NoncrossingPartition (univ : Finset (Fin k))) :
    shrinkPairing (fattenNC π).1 = π.1 := by
  classical
  let σ := π.1.formPerm
  let m := doublePermMatching σ
  let sP : Setoid (Fin (2 * k)) :=
    { r := m.toFinpartition.SameBlock
      iseqv := ⟨fun x ↦ m.toFinpartition.sameBlock_refl (mem_univ x),
        fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩ }
  let sJ : Setoid (Fin (2 * k)) := sP ⊔ collapsePairSetoid k
  let halfIdx : Fin (2 * k) → Fin k := fun x ↦
    match (paritySplitEquiv k).symm x with
    | Sum.inl i => i
    | Sum.inr i => i
  have hhalf_val : ∀ x : Fin (2 * k), (halfIdx x).1 = x.1 / 2 := by
    intro x
    obtain ⟨s, rfl⟩ := (paritySplitEquiv k).surjective x
    dsimp only [halfIdx]
    rw [Equiv.symm_apply_apply]
    rcases s with i | i <;> dsimp [paritySplitEquiv] <;> omega
  have hhalf_inr : ∀ i : Fin k, halfIdx (paritySplitEquiv k (Sum.inr i)) = i := fun i ↦ by
    dsimp only [halfIdx]; rw [Equiv.symm_apply_apply]
  have hhalf_inl : ∀ i : Fin k, halfIdx (paritySplitEquiv k (Sum.inl i)) = i := fun i ↦ by
    dsimp only [halfIdx]; rw [Equiv.symm_apply_apply]
  have hm_same : ∀ x : Fin (2 * k), sP x (m.val x) := by
    intro x
    change m.toFinpartition.SameBlock x (m.val x)
    rw [TauCeti.PerfectMatching.toFinpartition_eq_ofSetoid, sameBlock_comm,
      sameBlock_iff_mem_part, mem_part_ofSetoid_iff_rel]
    exact ⟨1, by rw [zpow_one]⟩
  have hhalf_same : ∀ x y : Fin (2 * k),
      sJ x y ↔ σ.SameCycle (halfIdx x) (halfIdx y) := by
    let target : Setoid (Fin (2 * k)) := (Equiv.Perm.SameCycle.setoid σ).comap halfIdx
    refine fun x y ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hle : sJ ≤ target := by
        rw [sup_le_iff]
        refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
        · change m.toFinpartition.SameBlock a b at hab
          rw [TauCeti.PerfectMatching.toFinpartition_eq_ofSetoid, sameBlock_comm,
            sameBlock_iff_mem_part, mem_part_ofSetoid_iff_rel] at hab
          rcases (m.prop.involutive.sameCycle_iff a b).mp hab with rfl | rfl
          · exact Equiv.Perm.SameCycle.refl _ _
          · obtain ⟨s, rfl⟩ := (paritySplitEquiv k).surjective b
            change σ.SameCycle (halfIdx (m.val _)) (halfIdx _)
            rcases s with i | i
            · rw [doublePermMatching_inl, hhalf_inr, hhalf_inl]; exact ⟨-1, by simp⟩
            · rw [doublePermMatching_inr, hhalf_inl, hhalf_inr]; exact ⟨1, by simp⟩
        · have heq : halfIdx a = halfIdx b := Fin.ext (by rw [hhalf_val, hhalf_val]; exact hab)
          change σ.SameCycle (halfIdx a) (halfIdx b)
          rw [heq]
      exact hle h
    · obtain ⟨n, hn⟩ := h
      have hstep : ∀ i : Fin k,
          sJ (paritySplitEquiv k (Sum.inr i)) (paritySplitEquiv k (Sum.inr (σ i))) := fun i ↦ by
        have h1 : sJ (paritySplitEquiv k (Sum.inr i)) (paritySplitEquiv k (Sum.inl i)) := by
          refine Setoid.le_def.mp le_sup_right ?_
          change (2 * i.1) / 2 = (2 * i.1 + 1) / 2; omega
        have h2 : sJ (paritySplitEquiv k (Sum.inl i)) (paritySplitEquiv k (Sum.inr (σ i))) := by
          rw [← doublePermMatching_inl σ i]
          exact Setoid.le_def.mp le_sup_left (hm_same _)
        exact sJ.trans' h1 h2
      have hzpow : ∀ (z : ℤ) (i : Fin k),
          sJ (paritySplitEquiv k (Sum.inr i)) (paritySplitEquiv k (Sum.inr ((σ ^ z) i))) := by
        intro z
        induction z using Int.induction_on with
        | zero => intro i; rw [zpow_zero, Equiv.Perm.coe_one, id_eq]
        | succ z ih =>
            intro i
            have hz : σ ^ ((z : ℤ) + 1) = σ * σ ^ (z : ℤ) := by rw [add_comm, zpow_one_add]
            rw [hz, Equiv.Perm.mul_apply]
            exact sJ.trans' (ih i) (hstep ((σ ^ (z : ℤ)) i))
        | pred z ih =>
            intro i
            have hprev := hstep ((σ ^ (-(z : ℤ) - 1)) i)
            have hsimp : σ ((σ ^ (-(z : ℤ) - 1)) i) = (σ ^ (-(z : ℤ))) i := by
              rw [← Equiv.Perm.mul_apply, ← zpow_one_add]; congr 2; omega
            rw [hsimp] at hprev
            exact sJ.trans' (ih i) (sJ.symm' hprev)
      have hx : sJ x (paritySplitEquiv k (Sum.inr (halfIdx x))) := by
        refine Setoid.le_def.mp le_sup_right ?_
        change x.1 / 2 = (2 * (halfIdx x).1) / 2
        rw [hhalf_val]; omega
      have hy : sJ (paritySplitEquiv k (Sum.inr (halfIdx y))) y := by
        refine Setoid.le_def.mp le_sup_right ?_
        change (2 * (halfIdx y).1) / 2 = y.1 / 2
        rw [hhalf_val]; omega
      have hmid := hzpow n (halfIdx x)
      rw [hn] at hmid
      exact sJ.trans' hx (sJ.trans' hmid hy)
  apply Finpartition.toSetoid_injective
  ext u v
  rw [toSetoid_r_iff, toSetoid_r_iff]
  have hsub := congrArg (fun r : Setoid ↥(univ : Finset (Fin k)) ↦ r u v)
    (toSetoid_ofSubtypeSetoid (univ : Finset (Fin k))
      ((sJ.comap (fun i : Fin k ↦ paritySplitEquiv k (Sum.inr i))).comap Subtype.val))
  have hiff : (shrinkPairing (fattenNC π).1).SameBlock u.1 v.1 ↔
      sJ (paritySplitEquiv k (Sum.inr u.1)) (paritySplitEquiv k (Sum.inr v.1)) := by
    rw [← toSetoid_r_iff (P := shrinkPairing (fattenNC π).1) u v]
    exact Eq.to_iff hsub
  rw [hiff, hhalf_same, hhalf_inr, hhalf_inr, π.1.sameCycle_formPerm_iff (mem_univ u.1),
    ← sameBlock_iff_mem_part, sameBlock_comm]

/-- **Fattening–shrinking equivalence `NC(k) ≃ NC_2(2k)`**: bijection between noncrossing
partitions of `Fin k` and noncrossing pair partitions of `Fin (2 * k)`. -/
noncomputable def fatteningEquiv (k : ℕ) :
    TauCeti.NoncrossingPartition (univ : Finset (Fin k)) ≃
      {P : Finpartition (univ : Finset (Fin (2 * k))) // P.IsNoncrossing ∧ P.IsPairing} := by
  refine Equiv.ofBijective fattenNC ?_
  have hinj : Function.Injective (fattenNC (k := k)) := fun π₁ π₂ h ↦ by
    apply Subtype.ext
    rw [← shrinkPairing_fattenNC π₁, ← shrinkPairing_fattenNC π₂, h]
  refine (Fintype.bijective_iff_injective_and_card fattenNC).mpr ⟨hinj, ?_⟩
  have h1 := TauCeti.NoncrossingPartition.card_fin_eq_catalan k
  have h2 := TauCeti.NoncrossingPartition.card_isPairing_fin_eq_catalan k
  let eqSub :
      {P : TauCeti.NoncrossingPartition (univ : Finset (Fin (2 * k))) // P.1.IsPairing} ≃
        {P : Finpartition (univ : Finset (Fin (2 * k))) // P.IsNoncrossing ∧ P.IsPairing} :=
    Equiv.subtypeSubtypeEquivSubtypeInter
      (fun P : Finpartition (univ : Finset (Fin (2 * k))) ↦ P.IsNoncrossing)
      (fun P ↦ P.IsPairing)
  rw [h1, ← Fintype.card_congr eqSub, h2]

/-- Forward evaluation of `Finpartition.fatteningEquiv`. -/
@[simp, grind =]
theorem fatteningEquiv_apply (k : ℕ)
    (π : TauCeti.NoncrossingPartition (univ : Finset (Fin k))) :
    fatteningEquiv k π = fattenNC π := by
  rfl

/-- Shrinking `fatteningEquiv k π` recovers `π.1`. -/
theorem shrinkPairing_fatteningEquiv (k : ℕ)
    (π : TauCeti.NoncrossingPartition (univ : Finset (Fin k))) :
    shrinkPairing (fatteningEquiv k π).1 = π.1 :=
  shrinkPairing_fattenNC π

/-- Shrinking any noncrossing pair partition `D` of `Fin (2 * k)` yields a noncrossing partition of
`Fin k`. -/
theorem isNoncrossing_shrinkPairing {k : ℕ}
    (D : {P : Finpartition (univ : Finset (Fin (2 * k))) // P.IsNoncrossing ∧ P.IsPairing}) :
    (shrinkPairing D.1).IsNoncrossing := by
  rw [← (fatteningEquiv k).apply_symm_apply D, shrinkPairing_fatteningEquiv]
  exact ((fatteningEquiv k).symm D).2

/-- The inverse `(fatteningEquiv k).symm` coincides with `shrinkPairing`. -/
@[simp] theorem fatteningEquiv_symm_apply_coe (k : ℕ)
    (D : {P : Finpartition (univ : Finset (Fin (2 * k))) // P.IsNoncrossing ∧ P.IsPairing}) :
    ((fatteningEquiv k).symm D).1 = shrinkPairing D.1 := by
  conv_rhs => rw [← (fatteningEquiv k).apply_symm_apply D, shrinkPairing_fatteningEquiv]

private lemma card_parts_eq_natCard_orbitRelQuotient {α : Type*} [Fintype α] [DecidableEq α]
    (P Q : Finpartition (univ : Finset α)) {σ τ : Equiv.Perm α}
    (hP : ∀ x y, P.SameBlock x y ↔ σ.SameCycle x y)
    (hQ : ∀ x y, Q.SameBlock x y ↔ τ.SameCycle x y) :
    #(P ⊔ Q).parts =
      Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {σ, τ}) α) := by
  classical
  let H := Subgroup.closure ({σ, τ} : Set (Equiv.Perm α))
  let sSup : Setoid α :=
    { r := (P ⊔ Q).SameBlock
      iseqv := ⟨fun x ↦ (P ⊔ Q).sameBlock_refl (mem_univ x),
        fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩ }
  have hmem_all : ∀ {g : Equiv.Perm α}, g ∈ H → ∀ z : α, sSup (g z) z := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
        intro z
        rcases Set.mem_insert_iff.mp hg with rfl | hg'
        · exact SameBlock.mono le_sup_left ((hP _ z).mpr ⟨-1, by simp⟩)
        · rw [Set.mem_singleton_iff.mp hg']
          exact SameBlock.mono le_sup_right ((hQ _ z).mpr ⟨-1, by simp⟩)
    | one => intro z; exact sSup.refl' z
    | mul g₁ g₂ _ _ ih₁ ih₂ => intro z; exact sSup.trans' (ih₁ (g₂ z)) (ih₂ z)
    | inv g _ ih => intro z; simpa using sSup.symm' (ih (g⁻¹ z))
  have hle_orb : P ⊔ Q ≤ Finpartition.ofSetoid (MulAction.orbitRel H α) := by
    refine sup_le ?_ ?_
    · rw [le_iff_sameBlock]; intro x _ y _ hxy
      obtain ⟨n, rfl⟩ := (hP x y).mp hxy
      rw [sameBlock_comm, sameBlock_iff_mem_part, mem_part_ofSetoid_iff_rel,
        MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      exact ⟨⟨σ ^ (-n), zpow_mem (Subgroup.subset_closure (by simp)) (-n)⟩, by simp⟩
    · rw [le_iff_sameBlock]; intro x _ y _ hxy
      obtain ⟨n, rfl⟩ := (hQ x y).mp hxy
      rw [sameBlock_comm, sameBlock_iff_mem_part, mem_part_ofSetoid_iff_rel,
        MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      exact ⟨⟨τ ^ (-n), zpow_mem (Subgroup.subset_closure (by simp)) (-n)⟩, by simp⟩
  have hrel : MulAction.orbitRel H α = sSup := by
    apply le_antisymm
    · intro x y hxy
      obtain ⟨⟨g, hg⟩, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hxy)
      exact hmem_all hg y
    · intro x y hxy
      have h2 := SameBlock.mono hle_orb hxy
      rwa [sameBlock_comm, sameBlock_iff_mem_part, mem_part_ofSetoid_iff_rel] at h2
  change #(P ⊔ Q).parts = Nat.card (Quotient (MulAction.orbitRel H α))
  rw [hrel, Nat.card_eq_fintype_card, ← Fintype.card_coe]
  let eqP : ↥(P ⊔ Q).parts ≃ Quotient sSup :=
    { toFun := fun B ↦ Quotient.mk sSup ((P ⊔ Q).partRep B.2)
      invFun := Quotient.lift
        (fun x ↦ ⟨(P ⊔ Q).part x, (P ⊔ Q).part_mem.2 (mem_univ x)⟩)
        (fun x y hxy ↦ Subtype.ext <| by
          obtain ⟨B, hB, hx, hy⟩ := (sameBlock_iff _ x y).mp hxy
          exact ((P ⊔ Q).part_eq_of_mem hB hx).trans ((P ⊔ Q).part_eq_of_mem hB hy).symm)
      left_inv := fun B ↦ Subtype.ext ((P ⊔ Q).part_partRep B.2)
      right_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by
        apply Quotient.sound
        exact (sameBlock_iff _ _ _).mpr ⟨(P ⊔ Q).part x, (P ⊔ Q).part_mem.2 (mem_univ x),
          (P ⊔ Q).partRep_mem ((P ⊔ Q).part_mem.2 (mem_univ x)),
          (P ⊔ Q).mem_part_self.2 (mem_univ x)⟩ }
  exact Fintype.card_congr eqP

private lemma card_parts_sup_doublePermMatching {k : ℕ} (σ τ : Equiv.Perm (Fin k)) :
    #((doublePermMatching σ).toFinpartition ⊔ (doublePermMatching τ).toFinpartition).parts =
      TauCeti.orbitCount (σ⁻¹ * τ) := by
  classical
  let m₁ : Equiv.Perm (Fin (2 * k)) := (doublePermMatching σ).val
  let m₂ : Equiv.Perm (Fin (2 * k)) := (doublePermMatching τ).val
  have hm_same : ∀ (ρ : Equiv.Perm (Fin k)) (a b : Fin (2 * k)),
      (doublePermMatching ρ).toFinpartition.SameBlock a b ↔
        (doublePermMatching ρ).val.SameCycle a b := fun ρ a b ↦ by
    rw [TauCeti.PerfectMatching.toFinpartition_eq_ofSetoid, sameBlock_comm,
      sameBlock_iff_mem_part, mem_part_ofSetoid_iff_rel]; rfl
  rw [card_parts_eq_natCard_orbitRelQuotient _ _ (hm_same σ) (hm_same τ)]
  let H := Subgroup.closure ({m₁, m₂} : Set (Equiv.Perm (Fin (2 * k))))
  let rGen := Relation.EqvGen.setoid fun a b : Fin (2 * k) ↦ b = m₂ a ∨ b = m₁ a
  have hrH : MulAction.orbitRel H (Fin (2 * k)) = rGen := by
    apply le_antisymm
    · intro x y hxy
      obtain ⟨⟨g, hg⟩, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hxy)
      have hgen_all : ∀ {g : Equiv.Perm (Fin (2 * k))}, g ∈ H → ∀ z, rGen (g z) z := by
        intro g hg
        induction hg using Subgroup.closure_induction with
        | mem g hg =>
            intro z
            rcases Set.mem_insert_iff.mp hg with rfl | hg'
            · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
            · rw [Set.mem_singleton_iff.mp hg']
              exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
        | one => intro z; exact Relation.EqvGen.refl z
        | mul g₁ g₂ _ _ ih₁ ih₂ => intro z; exact Relation.EqvGen.trans _ _ _ (ih₁ (g₂ z)) (ih₂ z)
        | inv g _ ih =>
            intro z; have h := ih (g⁻¹ z)
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h
            exact Relation.EqvGen.symm _ _ h
      exact hgen_all hg y
    · intro x y hxy
      induction hxy with
      | rel u v huv =>
          rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
          rcases huv with rfl | rfl
          · exact ⟨⟨m₂, Subgroup.subset_closure (by simp)⟩, (doublePermMatching τ).apply_apply u⟩
          · exact ⟨⟨m₁, Subgroup.subset_closure (by simp)⟩, (doublePermMatching σ).apply_apply u⟩
      | refl u => exact (MulAction.orbitRel H _).refl' u
      | symm u v _ ih => exact (MulAction.orbitRel H _).symm' ih
      | trans u v w _ _ ih₁ ih₂ => exact (MulAction.orbitRel H _).trans' ih₁ ih₂
  have h2 := (doublePermMatching σ).prop.two_mul_card_quotient_eqvGen (doublePermMatching τ).prop
  have hconj :
      (paritySplitEquiv k).permCongr (Equiv.Perm.sumCongr (σ⁻¹ * τ) (σ * τ⁻¹)) = m₁ * m₂ := by
    ext x; obtain ⟨s, rfl⟩ := (paritySplitEquiv k).surjective x
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rcases s with i | j
    · rw [Equiv.Perm.sumCongr_apply, Sum.map_inl]
      change (paritySplitEquiv k (Sum.inl ((σ⁻¹ * τ) i))).1 =
        ((doublePermMatching σ).val ((doublePermMatching τ).val
          (paritySplitEquiv k (Sum.inl i)))).1
      rw [doublePermMatching_inl, doublePermMatching_inr, Equiv.Perm.mul_apply]; rfl
    · rw [Equiv.Perm.sumCongr_apply, Sum.map_inr]
      change (paritySplitEquiv k (Sum.inr ((σ * τ⁻¹) j))).1 =
        ((doublePermMatching σ).val ((doublePermMatching τ).val
          (paritySplitEquiv k (Sum.inr j)))).1
      rw [doublePermMatching_inr, doublePermMatching_inl, Equiv.Perm.mul_apply]; rfl
  have horb_prod : TauCeti.orbitCount (m₁ * m₂) = 2 * TauCeti.orbitCount (σ⁻¹ * τ) := by
    rw [← hconj, Equiv.orbitCount_permCongr, orbitCount_sumCongr, two_mul]
    congr 1
    rw [TauCeti.orbitCount_mul_comm σ τ⁻¹, ← Equiv.Perm.orbitCount_inv (τ⁻¹ * σ),
      _root_.mul_inv_rev, inv_inv]
  dsimp only [MulAction.orbitRel.Quotient]
  rw [hrH]
  change 2 * Nat.card (Quotient rGen) = TauCeti.orbitCount (m₁ * m₂) at h2
  omega

/-- **Join block-count law along `fatteningEquiv`**: for all `π, σ ∈ NC(k)`,
`#((fatteningEquiv k π).1 ⊔ (fatteningEquiv k σ).1).parts + #π.1.parts + #σ.1.parts =
k + 2 * #(π.1 ⊔ σ.1).parts`. -/
theorem card_parts_sup_fatteningEquiv {k : ℕ}
    (π σ : TauCeti.NoncrossingPartition (univ : Finset (Fin k))) :
    #((fatteningEquiv k π).1 ⊔ (fatteningEquiv k σ).1).parts + #π.1.parts + #σ.1.parts =
      k + 2 * #(π.1 ⊔ σ.1).parts := by
  change #((doublePermMatching π.1.formPerm).toFinpartition ⊔
      (doublePermMatching σ.1.formPerm).toFinpartition).parts + #π.1.parts + #σ.1.parts =
    k + 2 * #(π.1 ⊔ σ.1).parts
  rw [card_parts_sup_doublePermMatching]
  rcases eq_or_ne k 0 with rfl | hk
  · have horb0 : TauCeti.orbitCount (1 : Equiv.Perm (Fin 0)) = 0 := by
      rw [TauCeti.orbitCount_one]; simp
    have h0 : ∀ P : Finpartition (univ : Finset (Fin 0)), #P.parts = 0 := fun P ↦ by
      rw [← P.orbitCount_formPerm, Subsingleton.elim P.formPerm 1, horb0]
    rw [h0, h0, h0, Subsingleton.elim (π.1.formPerm⁻¹ * σ.1.formPerm) 1, horb0]
  · let pπ := π.1.formPerm
    let pσ := σ.1.formPerm
    let δ := pπ * (finRotate k)⁻¹
    obtain ⟨L, hswap, hprod, hlen⟩ :=
      δ.exists_isSwap_list_prod_eq_and_orbitCount_add_length_eq_card
    have horb_δ : TauCeti.orbitCount δ + TauCeti.orbitCount pπ = k + 1 := by
      have hinv : δ⁻¹ = finRotate k * pπ⁻¹ := by simp [δ, _root_.mul_inv_rev]
      rw [← Equiv.Perm.orbitCount_inv δ, hinv, TauCeti.orbitCount_mul_comm, add_comm]
      exact TauCeti.NoncrossingPartition.orbitCount_formPerm_add_orbitCount_inv_mul_finRotate hk π
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hlen
    have hL_len : L.length + 1 = TauCeti.orbitCount pπ := by omega
    have hL_prod : L.prod * finRotate k = pπ := by simp [hprod, δ]
    have hbase :
        TauCeti.orbitCount (finRotate k) + TauCeti.orbitCount pσ⁻¹ +
            TauCeti.orbitCount (pσ⁻¹ * finRotate k) =
          Nat.card (Fin k) + 2 * Nat.card
            (MulAction.orbitRel.Quotient (Subgroup.closure {finRotate k, pσ⁻¹}) (Fin k)) := by
      have hrot_orb : TauCeti.orbitCount (finRotate k) = 1 := by
        rw [TauCeti.orbitCount_finRotate]; simp [hk]
      have hcard_one :
          Nat.card (MulAction.orbitRel.Quotient
            (Subgroup.closure {finRotate k, pσ⁻¹}) (Fin k)) = 1 := by
        let i₀ : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
        let _ : Unique (MulAction.orbitRel.Quotient
            (Subgroup.closure {finRotate k, pσ⁻¹}) (Fin k)) :=
          { default := Quotient.mk _ i₀
            uniq := fun q ↦ Quotient.inductionOn q fun j ↦ by
              apply Quotient.sound
              change (MulAction.orbitRel (Subgroup.closure {finRotate k, pσ⁻¹}) (Fin k)) j i₀
              rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
              refine ⟨⟨(finRotate k) ^ j.1,
                pow_mem (Subgroup.subset_closure (by simp)) j.1⟩, ?_⟩
              have hwalk : ∀ m : ℕ, m < k → (((finRotate k) ^ m) i₀ : ℕ) = m := by
                intro m
                induction m with
                | zero => intro _; rfl
                | succ m ih =>
                    intro hm
                    rw [pow_succ', Equiv.Perm.mul_apply,
                      Fin.coe_finRotate_of_add_one_lt (by rw [ih (by omega)]; exact hm),
                      ih (by omega)]
              exact Fin.ext (hwalk j.1 j.2) }
        exact Nat.card_unique
      rw [hrot_orb, Equiv.Perm.orbitCount_inv pσ, hcard_one, Nat.card_eq_fintype_card,
        Fintype.card_fin]
      have hgeo :=
        TauCeti.NoncrossingPartition.orbitCount_formPerm_add_orbitCount_inv_mul_finRotate hk σ
      dsimp only [pσ]; omega
    have hbound_list : ∀ (M : List (Equiv.Perm (Fin k))),
        (∀ g ∈ M, g.IsSwap) → TauCeti.orbitCount (M.prod * finRotate k) ≤ M.length + 1 := by
      intro M
      induction M with
      | nil =>
          intro _
          simp only [List.prod_nil, one_mul, List.length_nil, zero_add]
          rw [TauCeti.orbitCount_finRotate]; simp [hk]
      | cons s M ih =>
          intro hM
          obtain ⟨u, v, huv, rfl⟩ := hM s List.mem_cons_self
          have ih' := ih fun g hg ↦ hM g (List.mem_cons_of_mem _ hg)
          simp only [List.prod_cons, mul_assoc, List.length_cons]
          by_cases hsc : (M.prod * finRotate k).SameCycle u v
          · rw [TauCeti.orbitCount_swap_mul_of_sameCycle huv hsc]; omega
          · have := TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hsc; omega
    have hstep_all : ∀ (M : List (Equiv.Perm (Fin k))),
        (∀ g ∈ M, g.IsSwap) →
        TauCeti.orbitCount (M.prod * finRotate k) = M.length + 1 →
        TauCeti.orbitCount (M.prod * finRotate k) + TauCeti.orbitCount pσ⁻¹ +
            TauCeti.orbitCount (pσ⁻¹ * (M.prod * finRotate k)) =
          Nat.card (Fin k) + 2 * Nat.card (MulAction.orbitRel.Quotient
            (Subgroup.closure {M.prod * finRotate k, pσ⁻¹}) (Fin k)) := by
      intro M
      induction M with
      | nil => intro _ _; simp only [List.prod_nil, one_mul]; exact hbase
      | cons g M ih =>
          intro hM hlenM
          obtain ⟨a, b, hab, rfl⟩ := hM g List.mem_cons_self
          have hM' : ∀ x ∈ M, x.IsSwap := fun x hx ↦ hM x (List.mem_cons_of_mem _ hx)
          let ρ' := M.prod * finRotate k
          have hmul_eq : (Equiv.swap a b :: M).prod * finRotate k = Equiv.swap a b * ρ' := by
            simp [ρ', mul_assoc]
          rw [List.length_cons] at hlenM
          rw [hmul_eq] at hlenM ⊢
          have hbound_M := hbound_list M hM'
          change TauCeti.orbitCount ρ' ≤ M.length + 1 at hbound_M
          have hsc : ρ'.SameCycle a b := by
            by_contra hnsc
            have := TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hnsc; omega
          have hlen_M' : TauCeti.orbitCount ρ' = M.length + 1 := by
            have := TauCeti.orbitCount_swap_mul_of_sameCycle hab hsc; omega
          exact TauCeti.orbitCount_swap_mul_add_orbitCount_add_orbitCount_mul_swap_mul_eq hsc
            (ih hM' hlen_M')
    have hmain := hstep_all L hswap (by rw [hL_prod]; omega)
    rw [hL_prod, Equiv.Perm.orbitCount_inv pσ, π.1.orbitCount_formPerm,
      σ.1.orbitCount_formPerm, Nat.card_eq_fintype_card, Fintype.card_fin] at hmain
    have horb_comm : TauCeti.orbitCount (pπ⁻¹ * pσ) = TauCeti.orbitCount (pσ⁻¹ * pπ) := by
      rw [← Equiv.Perm.orbitCount_inv (pπ⁻¹ * pσ), _root_.mul_inv_rev, inv_inv]
    have hparts_sup :
        #(π.1 ⊔ σ.1).parts =
          Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {pπ, pσ⁻¹}) (Fin k)) :=
      card_parts_eq_natCard_orbitRelQuotient π.1 σ.1
        (fun x y ↦ by rw [π.1.sameCycle_formPerm_iff (mem_univ x), ← sameBlock_iff_mem_part,
          sameBlock_comm])
        (fun x y ↦ by rw [Equiv.Perm.sameCycle_inv, σ.1.sameCycle_formPerm_iff (mem_univ x),
          ← sameBlock_iff_mem_part, sameBlock_comm])
    rw [horb_comm, hparts_sup]; omega

/-- Meander Gram matrix on noncrossing pair partitions `NC_2(n)` at loop parameter `x : R`. -/
noncomputable def meanderGramMatrix (R : Type*) [CommRing R] (n : ℕ) (x : R) :
    Matrix {P : Finpartition (univ : Finset (Fin n)) // P.IsNoncrossing ∧ P.IsPairing}
      {P : Finpartition (univ : Finset (Fin n)) // P.IsNoncrossing ∧ P.IsPairing} R :=
  subGramMatrix R (fun P : Finpartition (univ : Finset (Fin n)) ↦ P.IsNoncrossing ∧ P.IsPairing) x

/-- Noncrossing partition Gram matrix on `NC(k)` at loop parameter `x : R`. -/
noncomputable def ncGramMatrix (R : Type*) [CommRing R] (k : ℕ) (x : R) :
    Matrix (TauCeti.NoncrossingPartition (univ : Finset (Fin k)))
      (TauCeti.NoncrossingPartition (univ : Finset (Fin k))) R :=
  subGramMatrix R (fun P : Finpartition (univ : Finset (Fin k)) ↦ P.IsNoncrossing) x

/-- Entry evaluation of `Finpartition.ncGramMatrix`. -/
@[simp, grind =] theorem ncGramMatrix_apply {R : Type*} [CommRing R] (k : ℕ) (x : R)
    (π σ : TauCeti.NoncrossingPartition (univ : Finset (Fin k))) :
    ncGramMatrix R k x π σ = x ^ #(π.1 ⊔ σ.1).parts := by rfl

/-- Multiplicative Gram-entry identity between `meanderGramMatrix R (2 * k) x` and
`ncGramMatrix R k (x ^ 2)` over any commutative ring `R`. -/
theorem meanderGramMatrix_fatteningEquiv_mul {R : Type*} [CommRing R] {k : ℕ} (x : R)
    (π σ : TauCeti.NoncrossingPartition (univ : Finset (Fin k))) :
    x ^ (#π.1.parts + #σ.1.parts) *
        meanderGramMatrix R (2 * k) x (fatteningEquiv k π) (fatteningEquiv k σ) =
      x ^ k * ncGramMatrix R k (x ^ 2) π σ := by
  simp only [meanderGramMatrix, ncGramMatrix, subGramMatrix_apply, ← pow_add, ← pow_mul]
  congr 1; have h := card_parts_sup_fatteningEquiv π σ; omega

/-- Unit-conjugated Gram-entry identity `G_{2k, u}(fatten π, fatten σ) =
u ^ k * u ^ (-#π) * G_{k, u^2}(π, σ) * u ^ (-#σ)`. -/
theorem meanderGramMatrix_fatteningEquiv_unit {R : Type*} [CommRing R] {k : ℕ} (u : Rˣ)
    (π σ : TauCeti.NoncrossingPartition (univ : Finset (Fin k))) :
    meanderGramMatrix R (2 * k) (u : R) (fatteningEquiv k π) (fatteningEquiv k σ) =
      (u : R) ^ k * (((u ^ #π.1.parts)⁻¹ : Rˣ) : R) *
        ncGramMatrix R k ((u : R) ^ 2) π σ * (((u ^ #σ.1.parts)⁻¹ : Rˣ) : R) := by
  have h := meanderGramMatrix_fatteningEquiv_mul (u : R) π σ
  have hinv : ∀ m : ℕ, (u : R) ^ m * (((u ^ m)⁻¹ : Rˣ) : R) = 1 := fun m ↦ by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  refine (u ^ (#π.1.parts + #σ.1.parts)).isUnit.mul_left_cancel ?_
  rw [Units.val_pow_eq_pow_val, h, pow_add]
  calc (u : R) ^ k * ncGramMatrix R k ((u : R) ^ 2) π σ
      = ((u : R) ^ #π.1.parts * (((u ^ #π.1.parts)⁻¹ : Rˣ) : R)) *
          ((u : R) ^ #σ.1.parts * (((u ^ #σ.1.parts)⁻¹ : Rˣ) : R)) *
          ((u : R) ^ k * ncGramMatrix R k ((u : R) ^ 2) π σ) := by
        rw [hinv #π.1.parts, hinv #σ.1.parts]; ring
    _ = _ := by ring

end Fattening

/-! ### 3. Di Francesco Chebyshev Polynomials, Small Base Cases, and Meander Determinant -/

section MeanderDeterminant

private lemma meanderChebyshev_monic_and_degree (R : Type*) [CommRing R] [Nontrivial R] :
    ∀ r : ℕ, (meanderChebyshev R r).Monic ∧ (meanderChebyshev R r).natDegree = r
  | 0 => ⟨by rw [meanderChebyshev_zero]; exact monic_one,
      by rw [meanderChebyshev_zero]; exact natDegree_one⟩
  | 1 => ⟨by rw [meanderChebyshev_one]; exact monic_X,
      by rw [meanderChebyshev_one]; exact natDegree_X⟩
  | r + 2 => by
      obtain ⟨hm1, hd1⟩ := meanderChebyshev_monic_and_degree R (r + 1)
      obtain ⟨hm0, hd0⟩ := meanderChebyshev_monic_and_degree R r
      have hX_monic : (Polynomial.X * meanderChebyshev R (r + 1)).Monic := monic_X.mul hm1
      have hX_deg : (Polynomial.X * meanderChebyshev R (r + 1)).natDegree = r + 2 := by
        rw [monic_X.natDegree_mul hm1, natDegree_X, hd1]; omega
      have hlt_nat : (meanderChebyshev R r).natDegree <
          (Polynomial.X * meanderChebyshev R (r + 1)).natDegree := by omega
      have hlt : (meanderChebyshev R r).degree <
          (Polynomial.X * meanderChebyshev R (r + 1)).degree := by
        rw [Polynomial.degree_eq_natDegree hm0.ne_zero,
          Polynomial.degree_eq_natDegree hX_monic.ne_zero]
        exact WithBot.coe_lt_coe.mpr hlt_nat
      rw [meanderChebyshev_add_two]
      exact ⟨hX_monic.sub_of_left hlt,
        (natDegree_sub_eq_left_of_natDegree_lt hlt_nat).trans hX_deg⟩

/-- Every `meanderChebyshev R r` is monic. -/
theorem monic_meanderChebyshev {R : Type*} [CommRing R] (r : ℕ) :
    (meanderChebyshev R r).Monic := by
  by_cases hN : Nontrivial R
  · exact (meanderChebyshev_monic_and_degree R r).1
  · rw [not_nontrivial_iff_subsingleton] at hN; exact Subsingleton.elim _ _

/-- Over a nontrivial commutative ring `R`, `meanderChebyshev R r` has degree `r`. -/
@[simp] theorem natDegree_meanderChebyshev {R : Type*} [CommRing R] [Nontrivial R] (r : ℕ) :
    (meanderChebyshev R r).natDegree = r :=
  (meanderChebyshev_monic_and_degree R r).2

/-- Ballot difference `f_{k, r} = C(2k, k - r) - C(2k, k - r - 1)` for `r ≤ k`, and `0` for
`k < r`. -/
def meanderBallotF (k r : ℕ) : ℕ :=
  if r < k then (2 * k).choose (k - r) - (2 * k).choose (k - r - 1)
  else if r = k then 1 else 0

/-- Definitional formula for `Finpartition.meanderBallotF`. -/
theorem meanderBallotF_def (k r : ℕ) :
    meanderBallotF k r = if r < k then (2 * k).choose (k - r) - (2 * k).choose (k - r - 1)
      else if r = k then 1 else 0 := by rfl

/-- Signed meander Chebyshev exponent `d_{k, r} = f_{k, r} - f_{k, r + 1} : ℤ`. -/
def meanderExpD (k r : ℕ) : ℤ :=
  (meanderBallotF k r : ℤ) - (meanderBallotF k (r + 1) : ℤ)

/-- Definitional formula for `Finpartition.meanderExpD`. -/
theorem meanderExpD_def (k r : ℕ) :
    meanderExpD k r = (meanderBallotF k r : ℤ) - (meanderBallotF k (r + 1) : ℤ) := by rfl

/-- Parity-aware meander exponent `d^{\mathrm{frac}}_{n, r}` equal to `meanderExpD (n / 2) r` when
`Even n` and `0` when `Odd n`. -/
def meanderExpFrac (n r : ℕ) : ℤ :=
  if n % 2 = 0 then meanderExpD (n / 2) r else 0

/-- For odd `2 * m + 1`, `NC_2(2 * m + 1)` is empty and `(meanderGramMatrix R (2 * m + 1) x).det`
equals `1`. -/
@[simp] theorem det_meanderGramMatrix_of_odd {R : Type*} [CommRing R] (m : ℕ) (x : R) :
    (meanderGramMatrix R (2 * m + 1) x).det = 1 := by
  let _ : IsEmpty {P : Finpartition (univ : Finset (Fin (2 * m + 1))) //
      P.IsNoncrossing ∧ P.IsPairing} :=
    ⟨fun P ↦ not_isPairing_of_not_even (by simp) P.2.2⟩
  simp

/-- At `n = 0`, `(meanderGramMatrix R 0 x).det = 1`. -/
@[simp] theorem det_meanderGramMatrix_zero {R : Type*} [CommRing R] (x : R) :
    (meanderGramMatrix R 0 x).det = 1 := by
  let e := fatteningEquiv 0
  have hcard : Fintype.card {P : Finpartition (univ : Finset (Fin 0)) //
      P.IsNoncrossing ∧ P.IsPairing} = 1 := by
    rw [← Fintype.card_congr e, TauCeti.NoncrossingPartition.card_fin_eq_catalan, catalan_zero]
  let _ : Unique {P : Finpartition (univ : Finset (Fin 0)) // P.IsNoncrossing ∧ P.IsPairing} :=
    (Fintype.card_eq_one_iff_nonempty_unique.mp hcard).some
  rw [det_unique]
  let d0 : {P : Finpartition (univ : Finset (Fin 0)) // P.IsNoncrossing ∧ P.IsPairing} := default
  change x ^ #(d0.1 ⊔ d0.1).parts = 1
  rw [sup_idem]
  have hp : d0.1.parts = ∅ := by
    ext B
    exact ⟨fun hB ↦ Fin.elim0 (Finpartition.nonempty_of_mem_parts _ hB).choose,
      fun h ↦ False.elim (Finset.notMem_empty B h)⟩
  rw [hp, card_empty, pow_zero]

private def ncAllEquiv {k : ℕ} (hk : k ≤ 3) :
    TauCeti.NoncrossingPartition (univ : Finset (Fin k)) ≃ Finpartition (univ : Finset (Fin k)) :=
  ⟨Subtype.val, fun P ↦ ⟨P, by
    rw [isNoncrossing_iff]; intro _ _ _ _ _ _ _ _ _ _ d _ _ _ _; have := d.2; omega⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma card_finpartition_eq_catalan_of_le_three {k : ℕ} (hk : k ≤ 3) :
    Fintype.card (Finpartition (univ : Finset (Fin k))) = catalan k := by
  rw [← Fintype.card_congr (ncAllEquiv hk), TauCeti.NoncrossingPartition.card_fin_eq_catalan]

private lemma det_ncGramMatrix_eq_full_of_le_three {R : Type*} [CommRing R] {k : ℕ} (hk : k ≤ 3)
    (x : R) : (ncGramMatrix R k x).det = (partitionGramMatrix R (Fin k) x).det := by
  have hmat : Matrix.submatrix (partitionGramMatrix R (Fin k) x) (ncAllEquiv hk) (ncAllEquiv hk) =
      ncGramMatrix R k x := by ext P Q; rfl
  rw [← hmat, Matrix.det_submatrix_equiv_self]

private lemma card_parts_pos_of_nonempty {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (τ : Finpartition (univ : Finset α)) : 0 < #τ.parts := by
  by_contra h0; have hsup := τ.sup_parts
  have hp0 : τ.parts = ∅ := card_eq_zero.mp (by omega)
  rw [hp0, sup_empty, bot_eq_empty] at hsup
  exact univ_nonempty.ne_empty hsup.symm

private lemma card_parts_eq_one_iff_eq_top {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (τ : Finpartition (univ : Finset α)) : #τ.parts = 1 ↔ τ = ⊤ := by
  refine ⟨fun h1 ↦ ?_, fun h ↦ by subst h; simp [parts_top, univ_nonempty.ne_empty]⟩
  obtain ⟨B, hB⟩ := card_eq_one.mp h1
  have hsup := τ.sup_parts; rw [hB, sup_singleton, id_eq] at hsup; subst hsup
  ext C; simp [hB, parts_top, univ_nonempty.ne_empty]

private lemma card_parts_eq_card_iff_eq_bot {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Finpartition (univ : Finset α)) : #τ.parts = Fintype.card α ↔ τ = ⊥ := by
  refine ⟨fun hcard ↦ le_bot_iff.mp ?_, fun h ↦ by subst h; simp⟩
  have hc := congrArg Finset.card
    (show τ.parts.biUnion id = (univ : Finset α) by rw [← sup_eq_biUnion]; exact τ.sup_parts)
  rw [card_biUnion (fun A hA B hB hne ↦ τ.disjoint hA hB hne), card_univ, ← hcard] at hc
  have hsum : ∑ _B ∈ τ.parts, 1 = ∑ B ∈ τ.parts, #B := by simpa using hc.symm
  rw [le_iff_sameBlock]; intro x _ y _ hxy
  obtain ⟨B, hB, hx, hy⟩ := (sameBlock_iff τ x y).mp hxy
  obtain ⟨z, rfl⟩ := card_eq_one.mp
    (((sum_eq_sum_iff_of_le fun C hC ↦ (τ.nonempty_of_mem_parts hC).card_pos).mp hsum B hB).symm)
  rw [mem_singleton.mp hx, mem_singleton.mp hy]
  exact (⊥ : Finpartition (univ : Finset α)).sameBlock_refl (mem_univ z)

private lemma card_filter_zero_lt_parts {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    #(univ.filter fun τ : Finpartition (univ : Finset (Fin k)) ↦ 0 < #τ.parts) = catalan k := by
  have : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  rw [filter_true_of_mem (fun τ _ ↦ card_parts_pos_of_nonempty τ), card_univ,
    card_finpartition_eq_catalan_of_le_three hk3]

private lemma card_filter_one_lt_parts {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    #(univ.filter fun τ : Finpartition (univ : Finset (Fin k)) ↦ 1 < #τ.parts) =
      catalan k - 1 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  have hset : (univ.filter fun τ : Finpartition (univ : Finset (Fin k)) ↦ 1 < #τ.parts) =
      univ.erase ⊤ := by
    ext τ; simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, ne_eq,
      ← card_parts_eq_one_iff_eq_top]
    have := card_parts_pos_of_nonempty τ; omega
  rw [hset, card_erase_of_mem (mem_univ _), card_univ, card_finpartition_eq_catalan_of_le_three hk3]

private lemma card_filter_two_lt_parts_three :
    #(univ.filter fun τ : Finpartition (univ : Finset (Fin 3)) ↦ 2 < #τ.parts) = 1 := by
  have hset : (univ.filter fun τ : Finpartition (univ : Finset (Fin 3)) ↦ 2 < #τ.parts) = {⊥} := by
    ext τ; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun h ↦ (card_parts_eq_card_iff_eq_bot τ).mp ?_, fun h ↦ by rw [h, parts_bot]; simp⟩
    have hle := card_parts_le_fintype_card τ; rw [Fintype.card_fin] at hle ⊢; omega
  rw [hset, card_singleton]

private lemma sum_nc_parts_eq_sum_filter {k : ℕ} (hk : k ≤ 3) :
    (∑ π : TauCeti.NoncrossingPartition (univ : Finset (Fin k)), #π.1.parts) =
      ∑ j : Fin k,
        #(univ.filter fun τ : Finpartition (univ : Finset (Fin k)) ↦ j.1 < #τ.parts) := by
  refine ((ncAllEquiv hk).sum_comp fun P : Finpartition (univ : Finset (Fin k)) ↦ #P.parts).trans ?_
  have hτ : ∀ τ : Finpartition (univ : Finset (Fin k)),
      #τ.parts = ∑ j : Fin k, if j.1 < #τ.parts then 1 else 0 := fun τ ↦ by
    have hle : #τ.parts ≤ k := by simpa using card_parts_le_fintype_card τ
    rw [← card_filter, Finset.card_bij (s := univ.filter fun j : Fin k ↦ j.1 < #τ.parts)
      (t := Finset.range #τ.parts) (fun j _ ↦ j.1) (fun j hj ↦ mem_range.mpr (mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (mem_range.mp hm) hle⟩,
        mem_filter.mpr ⟨mem_univ _, mem_range.mp hm⟩, rfl⟩), card_range]
  rw [Finset.sum_congr rfl fun τ _ ↦ hτ τ, sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ (Finset.card_filter _ _).symm

private lemma prod_fin_card_eq {M : Type*} [CommMonoid M] {k : ℕ} (f : ℕ → M) :
    (∏ j : Fin (Fintype.card (Fin k)), f j.1) = ∏ j : Fin k, f j.1 :=
  Finset.prod_bij (fun (j : Fin (Fintype.card (Fin k))) _ ↦
      ⟨j.1, lt_of_lt_of_eq j.2 (Fintype.card_fin k)⟩)
    (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun x : Fin k ↦ x.1) h))
    (fun (j : Fin k) _ ↦ ⟨⟨j.1, lt_of_lt_of_eq j.2 (Fintype.card_fin k).symm⟩, mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma catalan_one_eq : catalan 1 = 1 := by
  rw [catalan_succ, Fin.sum_univ_one]; simp [catalan_zero]

private lemma catalan_two_eq : catalan 2 = 2 := by
  rw [catalan_succ, Fin.sum_univ_two]; simp [catalan_zero]

/-- Explicit `NC(3)` Gram determinant `(ncGramMatrix R 3 x).det = x ^ 5 * (x - 1) ^ 4 * (x - 2)`. -/
theorem det_ncGramMatrix_three {R : Type*} [CommRing R] (x : R) :
    (ncGramMatrix R 3 x).det = x ^ 5 * (x - 1) ^ 4 * (x - 2) := by
  rw [det_ncGramMatrix_eq_full_of_le_three (by decide), det_partitionGramMatrix_eq_prod_pow,
    prod_fin_card_eq (fun m ↦ (x - (m : R)) ^
      #(univ.filter fun τ : Finpartition (univ : Finset (Fin 3)) ↦ m < #τ.parts)),
    Fin.prod_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    card_filter_zero_lt_parts (k := 3) (by decide) (by decide),
    card_filter_one_lt_parts (k := 3) (by decide) (by decide),
    card_filter_two_lt_parts_three, catalan_three]
  push_cast; ring

private lemma det_meander_eq_of_pos_int_eval {R : Type*} [CommRing R] (n : ℕ) (P : ℤ[X])
    (h : ∀ m : ℕ, (meanderGramMatrix ℤ n (m + 1 : ℤ)).det = Polynomial.eval (m + 1 : ℤ) P)
    (x : R) : (meanderGramMatrix R n x).det = Polynomial.eval₂ (Int.castRingHom R) x P := by
  let lhsP : ℤ[X] := (meanderGramMatrix ℤ[X] n Polynomial.X).det
  have hpoly : lhsP = P := by
    apply Polynomial.eq_of_infinite_eval_eq lhsP P
    refine (Set.infinite_range_of_injective (f := fun m : ℕ ↦ (m + 1 : ℤ))
      (fun a b hab ↦ by dsimp at hab; omega)).mono ?_
    rintro _ ⟨m, rfl⟩
    change Polynomial.eval (m + 1 : ℤ) lhsP = Polynomial.eval (m + 1 : ℤ) P
    let evM : ℤ[X] →+* ℤ := Polynomial.evalRingHom (m + 1 : ℤ)
    have hevL : Polynomial.eval (m + 1 : ℤ) lhsP = (meanderGramMatrix ℤ n (m + 1 : ℤ)).det := by
      change evM lhsP = _; rw [RingHom.map_det]
      congr 1; ext A B; simp [RingHom.mapMatrix_apply, evM, meanderGramMatrix, subGramMatrix]
    rw [hevL, h m]
  let φ : ℤ[X] →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) x
  have hmap : φ lhsP = (meanderGramMatrix R n x).det := by
    rw [RingHom.map_det]
    congr 1; ext A B; simp [RingHom.mapMatrix_apply, φ, meanderGramMatrix, subGramMatrix]
  exact hmap.symm.trans (congrArg φ hpoly)

private lemma det_diag_mul_submatrix_mul_diag {α β R : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [CommRing R] (e : α ≃ β) (M : Matrix β β R)
    (A : Matrix α α R) (d : α → R) (c : R)
    (h : ∀ i j, d i * M (e i) (e j) * d j = c * A i j) :
    (∏ i, d i) * M.det * (∏ i, d i) = c ^ Fintype.card α * A.det := by
  have hmat : Matrix.diagonal d * Matrix.submatrix M e e * Matrix.diagonal d = c • A := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply, Matrix.smul_apply,
      smul_eq_mul]
    exact h i j
  have hd := congrArg Matrix.det hmat
  rwa [det_mul, det_mul, det_diagonal, Matrix.det_submatrix_equiv_self, det_smul] at hd

private lemma det_submatrix_eq_of_entry_mul {α β R : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [CommRing R] (e : α ≃ β) (M : Matrix β β R)
    (A : Matrix α α R) (d : α → R) (c : R)
    (h : ∀ i j, M (e i) (e j) = c * (d i * A i j * d j)) :
    M.det = c ^ Fintype.card α * ((∏ i, d i) * A.det * (∏ i, d i)) := by
  have hmat : Matrix.submatrix M e e = c • (Matrix.diagonal d * A * Matrix.diagonal d) := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    exact h i j
  have hd := congrArg Matrix.det hmat
  rwa [Matrix.det_submatrix_equiv_self, det_smul, det_mul, det_mul, det_diagonal] at hd

private lemma det_meander_mul_from_nc {k : ℕ} (N : ℤ) :
    (N ^ (2 * ∑ π : TauCeti.NoncrossingPartition (univ : Finset (Fin k)), #π.1.parts)) *
        (meanderGramMatrix ℤ (2 * k) N).det =
      (N ^ (k * catalan k)) * (ncGramMatrix ℤ k (N ^ 2)).det := by
  classical
  have hdet := det_diag_mul_submatrix_mul_diag (fatteningEquiv k)
    (meanderGramMatrix ℤ (2 * k) N) (ncGramMatrix ℤ k (N ^ 2)) (fun π ↦ N ^ #π.1.parts) (N ^ k)
    (fun π σ ↦ by
      calc N ^ #π.1.parts * meanderGramMatrix ℤ (2 * k) N (fatteningEquiv k π)
              (fatteningEquiv k σ) * N ^ #σ.1.parts
          = N ^ (#π.1.parts + #σ.1.parts) * meanderGramMatrix ℤ (2 * k) N
              (fatteningEquiv k π) (fatteningEquiv k σ) := by rw [pow_add]; ring
        _ = N ^ k * ncGramMatrix ℤ k (N ^ 2) π σ := meanderGramMatrix_fatteningEquiv_mul N π σ)
  rw [TauCeti.NoncrossingPartition.card_fin_eq_catalan, prod_pow_eq_pow_sum, ← pow_mul] at hdet
  rw [two_mul, pow_add, mul_right_comm, hdet]

/-- Explicit `NC_2(2)` Gram determinant `(meanderGramMatrix R 2 x).det = x`. -/
@[simp] theorem det_meanderGramMatrix_two {R : Type*} [CommRing R] (x : R) :
    (meanderGramMatrix R 2 x).det = x := by
  rw [det_meander_eq_of_pos_int_eval 2 Polynomial.X _ x, Polynomial.eval₂_X]
  intro m
  let N : ℤ := (m + 1 : ℤ)
  have hN0 : N ≠ 0 := by positivity
  have hrel := det_meander_mul_from_nc (k := 1) N
  have hsum1 : (∑ π : TauCeti.NoncrossingPartition (univ : Finset (Fin 1)), #π.1.parts) = 1 := by
    rw [sum_nc_parts_eq_sum_filter (by decide), Fin.sum_univ_one, Fin.val_zero,
      card_filter_zero_lt_parts (k := 1) (by decide) (by decide), catalan_one_eq]
  have hdet1 : (ncGramMatrix ℤ 1 (N ^ 2)).det = N ^ 2 := by
    rw [det_ncGramMatrix_eq_full_of_le_three (by decide), det_partitionGramMatrix_eq_prod_pow,
      prod_fin_card_eq (fun q ↦ (N ^ 2 - (q : ℤ)) ^
        #(univ.filter fun τ : Finpartition (univ : Finset (Fin 1)) ↦ q < #τ.parts)),
      Fin.prod_univ_one, Fin.val_zero,
      card_filter_zero_lt_parts (k := 1) (by decide) (by decide), catalan_one_eq]
    simp
  rw [hsum1, hdet1, catalan_one_eq] at hrel
  rw [Polynomial.eval_X]
  exact mul_left_cancel₀ (pow_ne_zero 2 hN0) (by simpa [pow_succ, mul_assoc] using hrel)

/-- Explicit `NC_2(4)` Gram determinant `(meanderGramMatrix R 4 x).det = x ^ 2 * (x ^ 2 - 1)`. -/
theorem det_meanderGramMatrix_four {R : Type*} [CommRing R] (x : R) :
    (meanderGramMatrix R 4 x).det = x ^ 2 * (x ^ 2 - 1) := by
  let P4 : ℤ[X] := Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 1)
  have hevP : Polynomial.eval₂ (Int.castRingHom R) x P4 = x ^ 2 * (x ^ 2 - 1) := by
    simp [P4, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
      Polynomial.eval₂_X, Polynomial.eval₂_one]
  rw [det_meander_eq_of_pos_int_eval 4 P4 _ x, hevP]
  intro m
  let N : ℤ := (m + 1 : ℤ)
  have hN0 : N ≠ 0 := by positivity
  have hrel := det_meander_mul_from_nc (k := 2) N
  have hsum2 : (∑ π : TauCeti.NoncrossingPartition (univ : Finset (Fin 2)), #π.1.parts) = 3 := by
    rw [sum_nc_parts_eq_sum_filter (by decide), Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      card_filter_zero_lt_parts (k := 2) (by decide) (by decide),
      card_filter_one_lt_parts (k := 2) (by decide) (by decide), catalan_two_eq]
  have hdet2 : (ncGramMatrix ℤ 2 (N ^ 2)).det = (N ^ 2) ^ 2 * (N ^ 2 - 1) := by
    rw [det_ncGramMatrix_eq_full_of_le_three (by decide), det_partitionGramMatrix_eq_prod_pow,
      prod_fin_card_eq (fun q ↦ (N ^ 2 - (q : ℤ)) ^
        #(univ.filter fun τ : Finpartition (univ : Finset (Fin 2)) ↦ q < #τ.parts)),
      Fin.prod_univ_two, Fin.val_zero, Fin.val_one,
      card_filter_zero_lt_parts (k := 2) (by decide) (by decide),
      card_filter_one_lt_parts (k := 2) (by decide) (by decide), catalan_two_eq]
    push_cast; ring
  rw [hsum2, hdet2, catalan_two_eq] at hrel
  change (meanderGramMatrix ℤ 4 N).det = Polynomial.eval N P4
  rw [show Polynomial.eval N P4 = N ^ 2 * (N ^ 2 - 1) by simp [P4]]
  refine mul_left_cancel₀ (pow_ne_zero 6 hN0) ?_
  calc N ^ 6 * (meanderGramMatrix ℤ 4 N).det
      = N ^ (2 * 3) * (meanderGramMatrix ℤ (2 * 2) N).det := rfl
    _ = N ^ (2 * 2) * ((N ^ 2) ^ 2 * (N ^ 2 - 1)) := hrel
    _ = N ^ 6 * (N ^ 2 * (N ^ 2 - 1)) := by ring

/-- Explicit `NC_2(6)` Gram determinant
`(meanderGramMatrix R 6 x).det = x ^ 5 * (x ^ 2 - 1) ^ 4 * (x ^ 2 - 2)`. -/
theorem det_meanderGramMatrix_six {R : Type*} [CommRing R] (x : R) :
    (meanderGramMatrix R 6 x).det = x ^ 5 * (x ^ 2 - 1) ^ 4 * (x ^ 2 - 2) := by
  let P6 : ℤ[X] := Polynomial.X ^ 5 * (Polynomial.X ^ 2 - 1) ^ 4 * (Polynomial.X ^ 2 - 2)
  have hevP : Polynomial.eval₂ (Int.castRingHom R) x P6 =
      x ^ 5 * (x ^ 2 - 1) ^ 4 * (x ^ 2 - 2) := by
    simp [P6, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
      Polynomial.eval₂_X, Polynomial.eval₂_one, Polynomial.eval₂_ofNat]
  rw [det_meander_eq_of_pos_int_eval 6 P6 _ x, hevP]
  intro m
  let N : ℤ := (m + 1 : ℤ)
  have hN0 : N ≠ 0 := by positivity
  have hrel := det_meander_mul_from_nc (k := 3) N
  have hsum3 : (∑ π : TauCeti.NoncrossingPartition (univ : Finset (Fin 3)), #π.1.parts) = 10 := by
    rw [sum_nc_parts_eq_sum_filter (by decide), Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
      Fin.val_two, card_filter_zero_lt_parts (k := 3) (by decide) (by decide),
      card_filter_one_lt_parts (k := 3) (by decide) (by decide), card_filter_two_lt_parts_three,
      catalan_three]
  rw [hsum3, det_ncGramMatrix_three, catalan_three] at hrel
  change (meanderGramMatrix ℤ 6 N).det = Polynomial.eval N P6
  rw [show Polynomial.eval N P6 = N ^ 5 * (N ^ 2 - 1) ^ 4 * (N ^ 2 - 2) by simp [P6]]
  refine mul_left_cancel₀ (pow_ne_zero 20 hN0) ?_
  calc N ^ 20 * (meanderGramMatrix ℤ 6 N).det = N ^ (2 * 10) * (meanderGramMatrix ℤ 6 N).det := rfl
    _ = N ^ (3 * 5) * ((N ^ 2) ^ 5 * (N ^ 2 - 1) ^ 4 * (N ^ 2 - 2)) := hrel
    _ = N ^ 20 * (N ^ 5 * (N ^ 2 - 1) ^ 4 * (N ^ 2 - 2)) := by ring

/-- **Di Francesco's meander Gram determinant**: for any field `K` of characteristic zero, any
`k : ℕ`, and any `x : K`, `(meanderGramMatrix K (2 * k) x).det = ∏ r ∈ Icc 1 k, P_r(x) ^ d_{k, r}`.
-/
theorem det_meanderGramMatrix_even_zpow (K : Type*) [Field K] [CharZero K] (k : ℕ) (x : K) :
    (meanderGramMatrix K (2 * k) x).det =
      ∏ r ∈ Icc 1 k, ((meanderChebyshev K r).eval x) ^ (meanderExpD k r) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.mul_zero, det_meanderGramMatrix_zero,
      Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0), prod_empty]
  · let col : Fin (2 * k) → Unit := fun _ ↦ ()
    let f : {P : Finpartition (univ : Finset (Fin (2 * k))) //
          P ∈ ncPairingFinset (2 * k) ∧ ∀ B ∈ P.parts, ∀ i ∈ B, ∀ j ∈ B, col i = col j} ≃
        {P : Finpartition (univ : Finset (Fin (2 * k))) // P.IsNoncrossing ∧ P.IsPairing} :=
      ⟨fun P ↦ ⟨P.1, mem_ncPairingFinset_iff.mp P.2.1⟩,
        fun P ↦ ⟨P.1, mem_ncPairingFinset_iff.mpr P.2, fun _ _ _ _ _ _ ↦ rfl⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    let e := (PaperLib.Finpartition.coloredHalfDiagramNilEquiv col).trans f
    let D : ℤ[X] := (meanderGramMatrix ℤ[X] (2 * k) Polynomial.X).det
    have hD_eq : D = (PaperLib.Finpartition.coloredGramMatrix ℤ[X] Polynomial.X col []).det := by
      rw [show D = (meanderGramMatrix ℤ[X] (2 * k) Polynomial.X).det from rfl,
        ← Matrix.det_reindex_self e]
      congr 1; ext H₁ H₂
      have hv : ∀ H,
          (PaperLib.Finpartition.coloredHalfDiagramNilEquiv col (e.symm H)).1 = H.1 := fun H ↦
        congrArg Subtype.val
          ((PaperLib.Finpartition.coloredHalfDiagramNilEquiv col).apply_symm_apply (f.symm H))
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, meanderGramMatrix,
        subGramMatrix_apply, PaperLib.Finpartition.coloredGramMatrix_apply,
        PaperLib.Finpartition.coloredCellInner_nil, hv]
    have huniv := PaperLib.Finpartition.det_coloredGramMatrix_mul_prod_meanderChebyshev col []
    rw [← hD_eq] at huniv
    have hbal_exp : ∀ r, meanderExpD k r = PaperLib.Finpartition.ballotExpD k r := fun _ ↦ by
      simp only [meanderExpD_def, PaperLib.Finpartition.ballotExpD_eq_diff, meanderBallotF_def,
        PaperLib.Finpartition.ballotF_def]
    simp_rw [hbal_exp]
    have hspec := PaperLib.Finpartition.eval_meander_eq_zpow_of_unit_walk K (Nat.pos_of_ne_zero hk0)
      D (fun r ↦ PaperLib.Finpartition.coloredWalkDownSteps col [] r) x
      (fun r hr ↦ PaperLib.Finpartition.coloredWalkDownSteps_unit k r hr) huniv
    have hevalD : Polynomial.eval₂RingHom (Int.castRingHom K) x D =
        (meanderGramMatrix K (2 * k) x).det := by
      rw [show D = (meanderGramMatrix ℤ[X] (2 * k) Polynomial.X).det from rfl, RingHom.map_det]
      congr 1; ext A B; simp [RingHom.mapMatrix_apply, meanderGramMatrix, subGramMatrix]
    exact hevalD.symm.trans hspec

/-- General parity meander Gram determinant over any field `K` of characteristic zero:
`(meanderGramMatrix K n x).det = ∏ r ∈ Icc 1 (n / 2), P_r(x) ^ d^{\mathrm{frac}}_{n, r}`. -/
theorem det_meanderGramMatrix_zpow (K : Type*) [Field K] [CharZero K] (n : ℕ) (x : K) :
    (meanderGramMatrix K n x).det =
      ∏ r ∈ Icc 1 (n / 2), ((meanderChebyshev K r).eval x) ^ (meanderExpFrac n r) := by
  by_cases heven : n % 2 = 0
  · have hdet := det_meanderGramMatrix_even_zpow K (n / 2) x
    rw [show 2 * (n / 2) = n by omega] at hdet; rw [hdet]
    exact prod_congr rfl fun r _ ↦ by simp [meanderExpFrac, heven]
  · have hdet := det_meanderGramMatrix_of_odd (R := K) (n / 2) x
    rw [show 2 * (n / 2) + 1 = n by omega] at hdet; rw [hdet]
    exact (prod_eq_one fun r _ ↦ by simp [meanderExpFrac, heven]).symm

/-- Kreweras exponent-sum identity on `NC(k)` (`k ≥ 1`):
`∑ π : NC(k), (2 * #π.1.parts - k) = catalan k`. -/
theorem sum_two_mul_card_parts_sub_nc_eq_catalan {k : ℕ} (hk : 1 ≤ k) :
    (∑ π : TauCeti.NoncrossingPartition (univ : Finset (Fin k)),
        (2 * (#π.1.parts : ℤ) - (k : ℤ))) = (catalan k : ℤ) := by
  have hne : (univ : Finset (Fin k)).Nonempty := univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  let eqK := Equiv.ofBijective (α := TauCeti.NoncrossingPartition (univ : Finset (Fin k)))
    TauCeti.NoncrossingPartition.kreweras TauCeti.NoncrossingPartition.kreweras_bijective
  have hsumK := Equiv.sum_comp eqK fun π ↦ (#π.1.parts : ℤ)
  have hpair : ∀ π : TauCeti.NoncrossingPartition (univ : Finset (Fin k)),
      (#π.1.parts : ℤ) + (#(TauCeti.NoncrossingPartition.kreweras π).1.parts : ℤ) = (k : ℤ) + 1 :=
    fun π ↦ by
      have hc := TauCeti.NoncrossingPartition.card_parts_add_card_parts_kreweras π hne
      rw [card_univ, Fintype.card_fin] at hc; exact_mod_cast hc
  have h2 : (∑ π : TauCeti.NoncrossingPartition (univ : Finset (Fin k)),
      (2 * (#π.1.parts : ℤ) - (k : ℤ))) =
      ∑ _π : TauCeti.NoncrossingPartition (univ : Finset (Fin k)), (1 : ℤ) := by
    have hsp : (∑ π : TauCeti.NoncrossingPartition (univ : Finset (Fin k)),
        (2 * (#π.1.parts : ℤ) - (k : ℤ))) =
      (∑ π : TauCeti.NoncrossingPartition (univ : Finset (Fin k)), (#π.1.parts : ℤ)) +
        (∑ π : TauCeti.NoncrossingPartition (univ : Finset (Fin k)), (#π.1.parts : ℤ)) -
        ∑ _π : TauCeti.NoncrossingPartition (univ : Finset (Fin k)), (k : ℤ) := by
      simp only [two_mul, sum_sub_distrib, sum_add_distrib]
    rw [hsp]; conv_lhs => arg 1; arg 2; rw [← hsumK]
    rw [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun π _ ↦ by
      rw [show eqK π = TauCeti.NoncrossingPartition.kreweras π from Equiv.ofBijective_apply _ _ π,
        hpair π]; ring
  rw [h2, sum_const, card_univ, TauCeti.NoncrossingPartition.card_fin_eq_catalan,
    nsmul_eq_mul, mul_one]

private lemma prod_zpow_eq_zpow_sum {K : Type*} [Field K] {ι : Type*}
    (s : Finset ι) {y : K} (hy : y ≠ 0) (f : ι → ℤ) : (∏ i ∈ s, y ^ f i) = y ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, zpow_add₀ hy]

/-- **Noncrossing partition Gram determinant at `y ^ 2`**: for any field `K` of characteristic zero,
any `k : ℕ`, and any nonzero `y : K`, `(ncGramMatrix K k (y ^ 2)).det =
y ^ (∑ π : NC(k), (2 * #π.parts - k)) * ∏ r ∈ Icc 1 k, P_r(y) ^ d_{k, r}`. -/
theorem det_ncGramMatrix_sq_zpow {K : Type*} [Field K] [CharZero K] (k : ℕ)
    {y : K} (hy : y ≠ 0) :
    (ncGramMatrix K k (y ^ 2)).det =
      y ^ (∑ π : TauCeti.NoncrossingPartition (univ : Finset (Fin k)),
          (2 * (#π.1.parts : ℤ) - (k : ℤ))) *
        ∏ r ∈ Icc 1 k, ((meanderChebyshev K r).eval y) ^ (meanderExpD k r) := by
  classical
  let u : Kˣ := Units.mk0 y hy
  have hdet := det_submatrix_eq_of_entry_mul (fatteningEquiv k)
    (meanderGramMatrix K (2 * k) y) (ncGramMatrix K k (y ^ 2)) (fun π ↦ y ^ (-(#π.1.parts : ℤ)))
    (y ^ k) (fun π σ ↦ by
      have hu := meanderGramMatrix_fatteningEquiv_unit u π σ
      have hi : ∀ m : ℕ, (((u ^ m)⁻¹ : Kˣ) : K) = y ^ (-(m : ℤ)) := fun m ↦ by
        rw [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]; rfl
      change meanderGramMatrix K (2 * k) (u : K) (fatteningEquiv k π) (fatteningEquiv k σ) = _
      rw [hu, hi #π.1.parts, hi #σ.1.parts]
      change y ^ k * y ^ (-(#π.1.parts : ℤ)) * ncGramMatrix K k (y ^ 2) π σ *
          y ^ (-(#σ.1.parts : ℤ)) = _; ring)
  rw [TauCeti.NoncrossingPartition.card_fin_eq_catalan, ← pow_mul] at hdet
  set S : ℤ := ∑ i : TauCeti.NoncrossingPartition (univ : Finset (Fin k)), (#i.1.parts : ℤ)
  have hprod : (∏ i : TauCeti.NoncrossingPartition (univ : Finset (Fin k)),
      y ^ (-(#i.1.parts : ℤ))) = y ^ (-S) := by
    rw [prod_zpow_eq_zpow_sum univ hy]; congr 1; simp [S, sum_neg_distrib]
  rw [hprod, det_meanderGramMatrix_even_zpow] at hdet
  have hexp : (∑ π : TauCeti.NoncrossingPartition (univ : Finset (Fin k)),
      (2 * (#π.1.parts : ℤ) - (k : ℤ))) = 2 * S - (catalan k : ℤ) * (k : ℤ) := by
    simp only [S, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      TauCeti.NoncrossingPartition.card_fin_eq_catalan, nsmul_eq_mul]
  rw [hexp]
  have hcancel : y ^ (k * catalan k) * y ^ (-S) * y ^ (-S) *
      y ^ (2 * S - (catalan k : ℤ) * (k : ℤ)) = 1 := by
    rw [← zpow_natCast y (k * catalan k), ← zpow_add₀ hy, ← zpow_add₀ hy, ← zpow_add₀ hy,
      show ((k * catalan k : ℕ) : ℤ) + -S + -S + (2 * S - (catalan k : ℤ) * (k : ℤ)) = 0 by
        push_cast; ring, zpow_zero]
  generalize (ncGramMatrix K k (y ^ 2)).det = Ddet at hdet ⊢
  calc Ddet = Ddet * (y ^ (k * catalan k) * y ^ (-S) * y ^ (-S) *
          y ^ (2 * S - (catalan k : ℤ) * (k : ℤ))) := by rw [hcancel, mul_one]
    _ = y ^ (2 * S - (catalan k : ℤ) * (k : ℤ)) *
          (y ^ (k * catalan k) * (y ^ (-S) * Ddet * y ^ (-S))) := by ring
    _ = _ := by rw [← hdet]

end MeanderDeterminant

end Finpartition
