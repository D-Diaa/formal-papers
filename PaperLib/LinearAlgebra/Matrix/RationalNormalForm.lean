module

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix

import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Frobenius Rational Normal Form of Square Matrices

This module develops the classical Frobenius Rational Normal Form (also known as the rational
canonical form) of square matrices `Matrix (Fin n) (Fin n) k` over an arbitrary field `k`. Every
square matrix over `k` is conjugate under `GL (Fin n) k` (`IsConj`) to a unique block-diagonal
matrix of Frobenius companion matrices indexed by a descending divisibility chain of monic
positive-degree invariant factors `P₁, …, Pᵣ ∈ k[X]` (`P_{i+1} ∣ P_i`) whose degrees sum to `n`.

## Main declarations

- `Matrix.blockDiagList`: block-diagonal square matrix assembled recursively from a list of square
  blocks `List (Σ d : ℕ, Matrix (Fin d) (Fin d) R)`.
- `Matrix.rationalNormalForm`, `Matrix.rationalNormalFormOfSum`: block-diagonal matrix of companion
  matrices `Matrix.companion p.natDegree p` for `P : List R[X]`, and its `Fin n`-reindexed form.
- `Matrix.IsInvariantFactors`, `Matrix.IsRationalNormalForm`: descending divisibility-chain
  predicate for invariant factors summing to degree `n`, and predicate characterizing rational
  normal form matrices.
- `Matrix.exists_rationalNormalForm_isConj`, `Matrix.invariantFactors_eq_of_isConj`,
  `Matrix.rationalNormalFormOfSum_injective`, `Matrix.existsUnique_isRationalNormalForm_isConj`:
  existence and uniqueness of the rational normal form up to `GL (Fin n) k`-conjugacy under
  standard Lean axioms.
- `Matrix.toRationalNormalForm`, `Matrix.rationalInvariantFactors`: canonical rational normal form
  representative and descending invariant-factor list of `A : Matrix (Fin n) (Fin n) k`, with
  similarity-classification APIs and concrete separation witnesses over `ℚ`.
-/

public section


open PaperLib PaperLib.Matrix
open Polynomial
open scoped Matrix

namespace Matrix

/-! ### List block-diagonal matrices and companion block assemblies -/

section BlockDiagList

private lemma symm_finSumFinEquiv_finCongr_left {m n k : ℕ} (h : m + n = k)
    {i : Fin k} (hi : i.1 < m) :
    (finSumFinEquiv.trans (finCongr h)).symm i = Sum.inl ⟨i.1, hi⟩ := by
  apply finSumFinEquiv.injective
  rw [Equiv.symm_trans_apply, Equiv.apply_symm_apply]; ext; simp

private lemma symm_finSumFinEquiv_finCongr_right {m n k : ℕ} (h : m + n = k)
    {i : Fin k} (hi : ¬ i.1 < m) :
    (finSumFinEquiv.trans (finCongr h)).symm i =
      Sum.inr ⟨i.1 - m, by have := i.2; omega⟩ := by
  apply finSumFinEquiv.injective
  rw [Equiv.symm_trans_apply, Equiv.apply_symm_apply]; ext
  simp only [finCongr_symm, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_right,
    Fin.val_natAdd]; omega

variable {R : Type*} [Zero R]

/-- Block-diagonal square matrix assembled recursively from a list of square matrix blocks
`blocks : List (Σ d : ℕ, Matrix (Fin d) (Fin d) R)`. -/
@[expose]
def blockDiagList : (blocks : List (Σ d : ℕ, Matrix (Fin d) (Fin d) R)) →
    Matrix (Fin (blocks.map Sigma.fst).sum) (Fin (blocks.map Sigma.fst).sum) R
  | [] => 0
  | b :: bs =>
    (Matrix.fromBlocks b.2 0 0 (blockDiagList bs)).reindex
      (finSumFinEquiv.trans (finCongr (by simp)))
      (finSumFinEquiv.trans (finCongr (by simp)))

@[simp, grind =]
theorem blockDiagList_nil :
    blockDiagList ([] : List (Σ d : ℕ, Matrix (Fin d) (Fin d) R)) = 0 := by rfl

theorem blockDiagList_cons (b : Σ d : ℕ, Matrix (Fin d) (Fin d) R)
    (bs : List (Σ d : ℕ, Matrix (Fin d) (Fin d) R)) :
    blockDiagList (b :: bs) =
      (Matrix.fromBlocks b.2 0 0 (blockDiagList bs)).reindex
        (finSumFinEquiv.trans (finCongr (by simp)))
        (finSumFinEquiv.trans (finCongr (by simp))) := by rfl

/-- Entrywise evaluation of `Matrix.blockDiagList (b :: bs)` across the leading `b.1 × b.1` block,
the trailing block `blockDiagList bs`, and the off-diagonal zero blocks. -/
theorem blockDiagList_cons_apply (b : Σ d : ℕ, Matrix (Fin d) (Fin d) R)
    (bs : List (Σ d : ℕ, Matrix (Fin d) (Fin d) R))
    (i j : Fin (((b :: bs).map Sigma.fst).sum)) :
    blockDiagList (b :: bs) i j =
      if hi : i.1 < b.1 then
        if hj : j.1 < b.1 then b.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else
        if hj : j.1 < b.1 then 0
        else blockDiagList bs ⟨i.1 - b.1, by have := i.2; simp at this; omega⟩
          ⟨j.1 - b.1, by have := j.2; simp at this; omega⟩ := by
  rw [blockDiagList_cons, reindex_apply, submatrix_apply]
  by_cases hi : i.1 < b.1 <;> by_cases hj : j.1 < b.1
  · rw [symm_finSumFinEquiv_finCongr_left _ hi, symm_finSumFinEquiv_finCongr_left _ hj]
    simp [hi, hj]
  · rw [symm_finSumFinEquiv_finCongr_left _ hi, symm_finSumFinEquiv_finCongr_right _ hj]
    simp [hi, hj]
  · rw [symm_finSumFinEquiv_finCongr_right _ hi, symm_finSumFinEquiv_finCongr_left _ hj]
    simp [hi, hj]
  · rw [symm_finSumFinEquiv_finCongr_right _ hi, symm_finSumFinEquiv_finCongr_right _ hj]
    simp [hi, hj]

theorem blockDiagList_singleton (b : Σ d : ℕ, Matrix (Fin d) (Fin d) R) :
    blockDiagList [b] = b.2.reindex (finCongr (by simp)) (finCongr (by simp)) := by
  ext i j
  have hi : i.1 < b.1 := by have := i.2; simp at this; omega
  have hj : j.1 < b.1 := by have := j.2; simp at this; omega
  rw [blockDiagList_cons_apply, dite_eq_left hi, dite_eq_left hj, reindex_apply, submatrix_apply]
  rfl

end BlockDiagList

section RationalNormalFormDefs

variable {R : Type*} [Ring R]

/-- Block-diagonal matrix of Frobenius companion matrices `Matrix.companion p.natDegree p`
associated with a list of polynomials `P : List R[X]`. -/
@[expose]
def rationalNormalForm (P : List R[X]) :
    Matrix (Fin (P.map Polynomial.natDegree).sum) (Fin (P.map Polynomial.natDegree).sum) R :=
  (blockDiagList (P.map fun p ↦ ⟨p.natDegree, Matrix.companion p.natDegree p⟩)).reindex
    (finCongr (by rw [List.map_map]; rfl)) (finCongr (by rw [List.map_map]; rfl))

theorem rationalNormalForm_def (P : List R[X]) :
    rationalNormalForm P =
      (blockDiagList (P.map fun p ↦ ⟨p.natDegree, Matrix.companion p.natDegree p⟩)).reindex
        (finCongr (by rw [List.map_map]; rfl)) (finCongr (by rw [List.map_map]; rfl)) := by rfl

@[simp, grind =]
theorem rationalNormalForm_nil : rationalNormalForm ([] : List R[X]) = 0 := by
  ext i; exact Fin.elim0 i

theorem rationalNormalForm_cons (p : R[X]) (ps : List R[X]) :
    rationalNormalForm (p :: ps) =
      (Matrix.fromBlocks (Matrix.companion p.natDegree p) 0 0 (rationalNormalForm ps)).reindex
        (finSumFinEquiv.trans (finCongr (by simp)))
        (finSumFinEquiv.trans (finCongr (by simp))) := by
  ext i j
  have h1 : rationalNormalForm (p :: ps) i j =
      blockDiagList (⟨p.natDegree, Matrix.companion p.natDegree p⟩ ::
        ps.map fun q ↦ ⟨q.natDegree, Matrix.companion q.natDegree q⟩)
        (Fin.cast (by simp [Function.comp_def]) i)
        (Fin.cast (by simp [Function.comp_def]) j) := rfl
  rw [h1, blockDiagList_cons_apply, reindex_apply, submatrix_apply]
  by_cases hi : i.1 < p.natDegree <;> by_cases hj : j.1 < p.natDegree
  · rw [symm_finSumFinEquiv_finCongr_left _ hi, symm_finSumFinEquiv_finCongr_left _ hj]
    simp [hi, hj]
  · rw [symm_finSumFinEquiv_finCongr_left _ hi, symm_finSumFinEquiv_finCongr_right _ hj]
    simp [hi, hj]
  · rw [symm_finSumFinEquiv_finCongr_right _ hi, symm_finSumFinEquiv_finCongr_left _ hj]
    simp [hi, hj]
  · rw [symm_finSumFinEquiv_finCongr_right _ hi, symm_finSumFinEquiv_finCongr_right _ hj]
    simp [hi, hj, rationalNormalForm_def]

/-- Block-diagonal companion matrix of `P : List R[X]` reindexed to `Matrix (Fin n) (Fin n) R`
along a degree-sum identity `hdeg : (P.map Polynomial.natDegree).sum = n`. -/
@[expose]
def rationalNormalFormOfSum (P : List R[X]) {n : ℕ}
    (hdeg : (P.map Polynomial.natDegree).sum = n) : Matrix (Fin n) (Fin n) R :=
  (rationalNormalForm P).reindex (finCongr hdeg) (finCongr hdeg)

theorem rationalNormalFormOfSum_def (P : List R[X]) {n : ℕ}
    (hdeg : (P.map Polynomial.natDegree).sum = n) :
    rationalNormalFormOfSum P hdeg =
      (rationalNormalForm P).reindex (finCongr hdeg) (finCongr hdeg) := by rfl

@[simp, grind =]
theorem rationalNormalFormOfSum_apply (P : List R[X]) {n : ℕ}
    (hdeg : (P.map Polynomial.natDegree).sum = n) (i j : Fin n) :
    rationalNormalFormOfSum P hdeg i j =
      rationalNormalForm P (Fin.cast hdeg.symm i) (Fin.cast hdeg.symm j) := by rfl

theorem rationalNormalFormOfSum_congr {P Q : List R[X]} {n : ℕ} (hPQ : P = Q)
    (hP : (P.map Polynomial.natDegree).sum = n)
    (hQ : (Q.map Polynomial.natDegree).sum = n) :
    rationalNormalFormOfSum P hP = rationalNormalFormOfSum Q hQ := by subst hPQ; rfl

@[simp]
theorem rationalNormalFormOfSum_rfl (P : List R[X]) :
    rationalNormalFormOfSum P rfl = rationalNormalForm P := by ext i j; rfl

theorem rationalNormalFormOfSum_singleton (p : R[X]) {n : ℕ} (hp : p.natDegree = n)
    (hdeg : ([p].map Polynomial.natDegree).sum = n) :
    rationalNormalFormOfSum [p] hdeg =
      (Matrix.companion p.natDegree p).reindex (finCongr hp) (finCongr hp) := by
  ext i j
  have h1 : rationalNormalFormOfSum [p] hdeg i j =
      blockDiagList [⟨p.natDegree, Matrix.companion p.natDegree p⟩]
        (Fin.cast (by simp) (Fin.cast hdeg.symm i))
        (Fin.cast (by simp) (Fin.cast hdeg.symm j)) := rfl
  rw [h1, blockDiagList_singleton]; rfl

end RationalNormalFormDefs

/-! ### Invariant-factor chains and the rational normal form predicate -/

section InvariantFactorsPred

variable {R : Type*} [CommRing R]

/-- A list `P : List R[X]` is a descending *invariant-factor chain* of total degree `n` if every
`p ∈ P` is monic of degree `≥ 1`, the degrees of `P` sum to `n`, and each entry divides the
preceding entry (`P.IsChain (fun p q ↦ q ∣ p)`). -/
@[expose]
def IsInvariantFactors (P : List R[X]) (n : ℕ) : Prop :=
  (∀ p ∈ P, p.Monic ∧ 1 ≤ p.natDegree) ∧
    (P.map Polynomial.natDegree).sum = n ∧
    P.IsChain (fun p q ↦ q ∣ p)

theorem isInvariantFactors_def (P : List R[X]) (n : ℕ) :
    IsInvariantFactors P n =
      ((∀ p ∈ P, p.Monic ∧ 1 ≤ p.natDegree) ∧
        (P.map Polynomial.natDegree).sum = n ∧
        P.IsChain (fun p q ↦ q ∣ p)) := rfl

theorem isInvariantFactors_iff {P : List R[X]} {n : ℕ} :
    IsInvariantFactors P n ↔
      (∀ p ∈ P, p.Monic ∧ 1 ≤ p.natDegree) ∧
        (P.map Polynomial.natDegree).sum = n ∧
        P.IsChain (fun p q ↦ q ∣ p) := Iff.rfl

theorem IsInvariantFactors.monic {P : List R[X]} {n : ℕ} (hP : IsInvariantFactors P n)
    {p : R[X]} (hp : p ∈ P) : p.Monic := (hP.1 p hp).1

theorem IsInvariantFactors.one_le_natDegree {P : List R[X]} {n : ℕ} (hP : IsInvariantFactors P n)
    {p : R[X]} (hp : p ∈ P) : 1 ≤ p.natDegree := (hP.1 p hp).2

theorem IsInvariantFactors.sum_natDegree {P : List R[X]} {n : ℕ} (hP : IsInvariantFactors P n) :
    (P.map Polynomial.natDegree).sum = n := hP.2.1

theorem IsInvariantFactors.isChain {P : List R[X]} {n : ℕ} (hP : IsInvariantFactors P n) :
    P.IsChain (fun p q ↦ q ∣ p) := hP.2.2

theorem isInvariantFactors_nil : IsInvariantFactors ([] : List R[X]) 0 := by
  simp [isInvariantFactors_iff]

/-- In a descending invariant-factor chain `P`, `P[j] ∣ P[i]` whenever `i ≤ j`. -/
theorem IsInvariantFactors.dvd_of_le {P : List R[X]} {n : ℕ} (hP : IsInvariantFactors P n)
    {i j : Fin P.length} (hij : i ≤ j) : P[j] ∣ P[i] := by
  have hrel : ∀ {a b : ℕ} (hb : b < P.length) (hab : a ≤ b),
      P[b] ∣ P[a]'(lt_of_le_of_lt hab hb) := by
    intro a b hb hab
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction k with
    | zero => exact dvd_rfl
    | succ k ih =>
      have hak : a + k < P.length := by omega
      exact (List.isChain_iff_getElem.mp hP.isChain (a + k) (by omega)).trans
        (ih hak (Nat.le_add_right a k))
  exact hrel j.2 hij

/-- Strict-index specialization of `IsInvariantFactors.dvd_of_le`: `P[j] ∣ P[i]` for `i < j`. -/
theorem IsInvariantFactors.dvd_of_lt {P : List R[X]} {n : ℕ} (hP : IsInvariantFactors P n)
    {i j : Fin P.length} (hij : i < j) : P[j] ∣ P[i] := hP.dvd_of_le hij.le

/-- Along an invariant-factor chain `P`, polynomial degrees are antitone (`i ≤ j →
P[j].natDegree ≤ P[i].natDegree`). -/
theorem IsInvariantFactors.antitone_natDegree {P : List R[X]} {n : ℕ}
    (hP : IsInvariantFactors P n) : Antitone (fun i : Fin P.length ↦ P[i].natDegree) := by
  intro i j hij; dsimp only
  have hi_pos : 1 ≤ P[i].natDegree := hP.one_le_natDegree (List.getElem_mem i.2)
  have hi_ne : P[i] ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hi_pos; omega
  obtain ⟨r, hr⟩ := hP.dvd_of_le hij
  have hr_ne : r ≠ 0 := fun hr0 ↦ hi_ne (by rw [hr, hr0, mul_zero])
  have hj_monic : P[j].Monic := hP.monic (List.getElem_mem j.2)
  have hlc : P[j].leadingCoeff * r.leadingCoeff ≠ 0 := by
    rw [hj_monic.leadingCoeff, one_mul]
    exact leadingCoeff_ne_zero.mpr hr_ne
  rw [hr, natDegree_mul' hlc]; exact Nat.le_add_right _ _

/-- A matrix `A : Matrix (Fin n) (Fin n) R` is in *rational normal form* if it equals
`rationalNormalFormOfSum P hP.2.1` for some invariant-factor chain `IsInvariantFactors P n`. -/
@[expose]
def IsRationalNormalForm {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ (P : List R[X]) (hP : IsInvariantFactors P n), A = rationalNormalFormOfSum P hP.2.1

theorem isRationalNormalForm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    A.IsRationalNormalForm =
      ∃ (P : List R[X]) (hP : IsInvariantFactors P n), A = rationalNormalFormOfSum P hP.2.1 := by
  rfl

theorem isRationalNormalForm_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) R} :
    A.IsRationalNormalForm ↔
      ∃ (P : List R[X]) (hP : IsInvariantFactors P n), A = rationalNormalFormOfSum P hP.2.1 := by
  rfl

theorem isRationalNormalForm_rationalNormalFormOfSum {P : List R[X]} {n : ℕ}
    (hP : IsInvariantFactors P n) :
    (rationalNormalFormOfSum P hP.2.1).IsRationalNormalForm := ⟨P, hP, rfl⟩

end InvariantFactorsPred

/-! ### Existence, uniqueness, and canonical Rational Normal Form over a field -/

section FieldTheoryRNF

variable {k : Type*} [Field k]

private lemma degree_sum_fin_lt {d : ℕ} (v : Fin d → k) :
    (∑ j : Fin d, C (v j) * X ^ j.1).degree < (d : WithBot ℕ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_sum_fin_C_mul_X_pow, dite_eq_right (Nat.not_lt.mpr hm)]

private lemma smul_modByMonic_eq {p : k[X]} (hp : p.Monic) (c : k) (Q : k[X]) :
    (c • Q) %ₘ p = c • (Q %ₘ p) := by
  refine (div_modByMonic_unique (c • (Q /ₘ p)) (c • (Q %ₘ p)) hp ⟨?_, ?_⟩).2
  · calc c • (Q %ₘ p) + p * (c • (Q /ₘ p))
        = c • (Q %ₘ p + p * (Q /ₘ p)) := by rw [smul_add, mul_smul_comm]
      _ = c • Q := by rw [modByMonic_add_div Q p]
  · exact (degree_smul_le c (Q %ₘ p)).trans_lt (degree_modByMonic_lt Q hp)

private noncomputable def quotSpanEquivFin {p : k[X]} (hp : p.Monic) :
    (k[X] ⧸ Ideal.span {p}) ≃ₗ[k] (Fin p.natDegree → k) :=
  let modLin : k[X] →ₗ[k] (Fin p.natDegree → k) :=
    { toFun := fun Q i ↦ (Q %ₘ p).coeff i.1
      map_add' := fun Q₁ Q₂ ↦ funext fun i ↦ by rw [add_modByMonic, coeff_add]; rfl
      map_smul' := fun c Q ↦ funext fun i ↦ by
        rw [smul_modByMonic_eq hp, AddMonoidAlgebra.coeff_smul_apply, RingHom.id_apply,
          Pi.smul_apply] }
  let toLinQ : (k[X] ⧸ Ideal.span {p}) →ₗ[k] (Fin p.natDegree → k) :=
    Submodule.liftQ ((Ideal.span {p}).restrictScalars k) modLin fun Q hQ ↦ by
      have hdvd : p ∣ Q := Ideal.mem_span_singleton.mp hQ
      ext i
      change (Q %ₘ p).coeff i.1 = 0
      rw [(modByMonic_eq_zero_iff_dvd hp).mpr hdvd, coeff_zero]
  { toLinearMap := toLinQ
    invFun := fun v ↦ Ideal.Quotient.mk (Ideal.span {p})
      (∑ j : Fin p.natDegree, C (v j) * X ^ j.1)
    left_inv := fun x ↦ by
      obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hsum : (∑ j : Fin p.natDegree, C ((Q %ₘ p).coeff j.1) * X ^ j.1) = Q %ₘ p := by
        ext m
        rw [coeff_sum_fin_C_mul_X_pow]
        by_cases hm : m < p.natDegree
        · rw [dite_eq_left hm]
        · rw [dite_eq_right hm]
          have hdeg : (Q %ₘ p).degree < (m : WithBot ℕ) :=
            (degree_modByMonic_lt Q hp).trans_le
              (by rw [degree_eq_natDegree hp.ne_zero]; exact Nat.cast_le.mpr (Nat.not_lt.mp hm))
          exact (coeff_eq_zero_of_degree_lt hdeg).symm
      change Ideal.Quotient.mk (Ideal.span {p})
        (∑ j : Fin p.natDegree, C ((Q %ₘ p).coeff j.1) * X ^ j.1) =
          Ideal.Quotient.mk (Ideal.span {p}) Q
      rw [hsum, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨-(Q /ₘ p), by
        have hdiv := modByMonic_add_div Q p
        calc Q %ₘ p - Q = Q %ₘ p - (Q %ₘ p + p * (Q /ₘ p)) := by rw [hdiv]
          _ = p * -(Q /ₘ p) := by ring⟩
    right_inv := fun v ↦ funext fun i ↦ by
      change ((∑ j : Fin p.natDegree, C (v j) * X ^ j.1) %ₘ p).coeff i.1 = v i
      have hdeg : (∑ j : Fin p.natDegree, C (v j) * X ^ j.1).degree < p.degree :=
        (degree_eq_natDegree hp.ne_zero) ▸ degree_sum_fin_lt v
      rw [(modByMonic_eq_self_iff hp).mpr hdeg, coeff_sum_fin_C_mul_X_pow, dite_eq_left i.2] }

private lemma quotSpanEquivFin_symm_single_one {p : k[X]} (hp : p.Monic)
    (j : Fin p.natDegree) :
    (quotSpanEquivFin hp).symm (Pi.single j 1) =
      Ideal.Quotient.mk (Ideal.span {p}) (X ^ j.1) := by
  change Ideal.Quotient.mk (Ideal.span {p})
      (∑ m : Fin p.natDegree, C ((Pi.single j (1 : k) : Fin p.natDegree → k) m) * X ^ m.1) = _
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, map_one, one_mul]
  · intro m _ hmj
    rw [Pi.single_eq_of_ne hmj, map_zero, zero_mul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma quotSpanEquivFin_X_smul {p : k[X]} (hp : p.Monic)
    (x : k[X] ⧸ Ideal.span {p}) :
    quotSpanEquivFin hp ((X : k[X]) • x) =
      Matrix.toLin' (Matrix.companion p.natDegree p) (quotSpanEquivFin hp x) := by
  let L₁ : (Fin p.natDegree → k) →ₗ[k] (Fin p.natDegree → k) :=
    (quotSpanEquivFin hp).toLinearMap ∘ₗ
      (Algebra.lsmul k k (k[X] ⧸ Ideal.span {p}) (X : k[X])) ∘ₗ
        (quotSpanEquivFin hp).symm.toLinearMap
  have hbasis : L₁ = Matrix.toLin' (Matrix.companion p.natDegree p) := by
    apply LinearMap.toMatrixAlgEquiv'.injective
    rw [show Matrix.toLin' (Matrix.companion p.natDegree p) =
      Matrix.toLinAlgEquiv' (Matrix.companion p.natDegree p) from rfl,
      LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv']
    ext i j
    rw [LinearMap.toMatrixAlgEquiv'_apply]
    have hL1 : L₁ (Pi.single j 1) i =
        quotSpanEquivFin hp ((X : k[X]) • (quotSpanEquivFin hp).symm (Pi.single j 1)) i := rfl
    rw [hL1, quotSpanEquivFin_symm_single_one]
    change quotSpanEquivFin hp (Ideal.Quotient.mk (Ideal.span {p}) (X * X ^ j.1)) i = _
    rw [← pow_succ']
    by_cases hj : j.1 + 1 < p.natDegree
    · have hpow : X ^ (j.1 + 1) =
          (X ^ (⟨j.1 + 1, hj⟩ : Fin p.natDegree).1 : k[X]) := rfl
      rw [hpow, ← quotSpanEquivFin_symm_single_one hp ⟨j.1 + 1, hj⟩,
        LinearEquiv.apply_symm_apply, companion_apply]
      simp [hj, Pi.single_apply, Fin.ext_iff]
    · have hj_eq : j.1 + 1 = p.natDegree := by have := j.2; omega
      have hP_sum : X ^ p.natDegree = p + ∑ m : Fin p.natDegree, C (-p.coeff m.1) * X ^ m.1 := by
        ext r
        rw [coeff_add, coeff_sum_fin_C_mul_X_pow, coeff_X_pow]
        rcases lt_trichotomy r p.natDegree with hr | rfl | hr
        · simp [hr.ne, hr]
        · simp [coeff_natDegree, hp.leadingCoeff]
        · simp [hr.ne', Nat.not_lt.mpr hr.le, coeff_eq_zero_of_natDegree_lt hr]
      have hmk_eq : Ideal.Quotient.mk (Ideal.span {p}) (X ^ (j.1 + 1)) =
          (quotSpanEquivFin hp).symm (fun m : Fin p.natDegree ↦ -p.coeff m.1) := by
        rw [hj_eq, hP_sum, map_add,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self p), zero_add]
        rfl
      rw [hmk_eq, LinearEquiv.apply_symm_apply, companion_apply]
      simp [hj]
  have hL := LinearMap.congr_fun hbasis (quotSpanEquivFin hp x)
  simpa [L₁] using hL

private noncomputable def piProdToSumLinearEquiv {m n l : ℕ} (h : m + n = l) :
    ((Fin m → k) × (Fin n → k)) ≃ₗ[k] (Fin l → k) where
  toFun p i := (Sum.elim p.1 p.2) ((finSumFinEquiv.trans (finCongr h)).symm i)
  invFun v := (fun i ↦ v (finSumFinEquiv.trans (finCongr h) (Sum.inl i)),
    fun j ↦ v (finSumFinEquiv.trans (finCongr h) (Sum.inr j)))
  map_add' _ _ := funext fun i ↦ by
    dsimp only [Pi.add_apply]
    rcases (finSumFinEquiv.trans (finCongr h)).symm i with a | b <;> rfl
  map_smul' _ _ := funext fun i ↦ by
    dsimp only [RingHom.id_apply, Pi.smul_apply]
    rcases (finSumFinEquiv.trans (finCongr h)).symm i with a | b <;> rfl
  left_inv p := by
    ext i <;> simp
  right_inv v := funext fun i ↦ by
    obtain ⟨s, rfl⟩ := (finSumFinEquiv.trans (finCongr h)).surjective i
    rcases s with a | b <;> simp

private lemma piProdToSumLinearEquiv_fromBlocks {m n l : ℕ} (h : m + n = l)
    (A : Matrix (Fin m) (Fin m) k) (D : Matrix (Fin n) (Fin n) k)
    (x : (Fin m → k) × (Fin n → k)) :
    piProdToSumLinearEquiv h (Matrix.toLin' A x.1, Matrix.toLin' D x.2) =
      Matrix.toLin' ((Matrix.fromBlocks A 0 0 D).reindex
        (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h)))
        (piProdToSumLinearEquiv h x) := by
  ext i
  obtain ⟨s, rfl⟩ := (finSumFinEquiv.trans (finCongr h)).surjective i
  change Sum.elim (A *ᵥ x.1) (D *ᵥ x.2)
      ((finSumFinEquiv.trans (finCongr h)).symm ((finSumFinEquiv.trans (finCongr h)) s)) =
    ((Matrix.fromBlocks A 0 0 D).reindex
      (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h)) *ᵥ
      fun j ↦ Sum.elim x.1 x.2 ((finSumFinEquiv.trans (finCongr h)).symm j))
      ((finSumFinEquiv.trans (finCongr h)) s)
  rw [Equiv.symm_apply_apply]
  have hmul :
      ((Matrix.fromBlocks A 0 0 D).reindex
        (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h)) *ᵥ
        fun j ↦ Sum.elim x.1 x.2 ((finSumFinEquiv.trans (finCongr h)).symm j))
        ((finSumFinEquiv.trans (finCongr h)) s) =
      (Matrix.fromBlocks A 0 0 D *ᵥ
        fun t ↦ Sum.elim x.1 x.2 ((finSumFinEquiv.trans (finCongr h)).symm
          ((finSumFinEquiv.trans (finCongr h)) t))) s := by
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply]
    exact (Equiv.sum_comp (finSumFinEquiv.trans (finCongr h))
      fun j ↦ Matrix.fromBlocks A 0 0 D s ((finSumFinEquiv.trans (finCongr h)).symm j) *
        Sum.elim x.1 x.2 ((finSumFinEquiv.trans (finCongr h)).symm j)).symm.trans
      (Finset.sum_congr rfl fun t _ ↦ by rw [Equiv.symm_apply_apply])
  rw [hmul]
  have hvec : (fun t ↦ Sum.elim x.1 x.2 ((finSumFinEquiv.trans (finCongr h)).symm
      ((finSumFinEquiv.trans (finCongr h)) t))) = Sum.elim x.1 x.2 :=
    funext fun t ↦ by rw [Equiv.symm_apply_apply]
  rw [hvec, Matrix.fromBlocks_mulVec]
  rcases s with a | b <;> simp

private noncomputable def piConsEquivProd {R : Type*} [CommRing R] (p : R[X]) (ps : List R[X]) :
    (∀ i : Fin (p :: ps).length, R[X] ⧸ Ideal.span {(p :: ps)[i]}) ≃ₗ[R[X]]
      (R[X] ⧸ Ideal.span {p}) × (∀ j : Fin ps.length, R[X] ⧸ Ideal.span {ps[j]}) where
  toFun f := (f 0, fun j ↦ f j.succ)
  invFun q := Fin.cases q.1 q.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  right_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)

private noncomputable def piQuotEquivRNF :
    {P : List k[X]} → (∀ p ∈ P, p.Monic) →
      (∀ i : Fin P.length, k[X] ⧸ Ideal.span {P[i]}) ≃ₗ[k]
        (Fin (P.map Polynomial.natDegree).sum → k)
  | [], _ =>
    { toFun := fun _ i ↦ Fin.elim0 i
      invFun := fun _ i ↦ Fin.elim0 i
      map_add' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i
      map_smul' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i
      left_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i }
  | p :: ps, hmon =>
    let hp : p.Monic := hmon p List.mem_cons_self
    let hps : ∀ q ∈ ps, q.Monic := fun q hq ↦ hmon q (List.mem_cons_of_mem p hq)
    ((piConsEquivProd p ps).restrictScalars k).trans
      (((quotSpanEquivFin hp).prodCongr (piQuotEquivRNF hps)).trans
        (piProdToSumLinearEquiv (by simp)))

private lemma piQuotEquivRNF_X_smul :
    ∀ {P : List k[X]} (hmon : ∀ p ∈ P, p.Monic)
      (g : ∀ i : Fin P.length, k[X] ⧸ Ideal.span {P[i]}),
      piQuotEquivRNF hmon ((X : k[X]) • g) =
        Matrix.toLin' (rationalNormalForm P) (piQuotEquivRNF hmon g)
  | [], _, _ => funext fun i ↦ Fin.elim0 i
  | p :: ps, hmon, g => by
    let hp : p.Monic := hmon p List.mem_cons_self
    let hps : ∀ q ∈ ps, q.Monic := fun q hq ↦ hmon q (List.mem_cons_of_mem p hq)
    let g0 : k[X] ⧸ Ideal.span {p} := g 0
    let gs : ∀ j : Fin ps.length, k[X] ⧸ Ideal.span {ps[j]} := fun j ↦ g j.succ
    have hstep :
        piQuotEquivRNF hmon ((X : k[X]) • g) =
          piProdToSumLinearEquiv (by simp)
            (quotSpanEquivFin hp ((X : k[X]) • g0),
              piQuotEquivRNF hps ((X : k[X]) • gs)) := rfl
    have hrhs :
        piQuotEquivRNF hmon g =
          piProdToSumLinearEquiv (by simp) (quotSpanEquivFin hp g0, piQuotEquivRNF hps gs) := rfl
    rw [hstep, hrhs, quotSpanEquivFin_X_smul hp g0, piQuotEquivRNF_X_smul hps gs,
      rationalNormalForm_cons]
    exact piProdToSumLinearEquiv_fromBlocks (by simp)
      (Matrix.companion p.natDegree p) (rationalNormalForm ps)
      (quotSpanEquivFin hp g0, piQuotEquivRNF hps gs)

private lemma aeval_intertwine {V₁ V₂ : Type*} [AddCommGroup V₁] [Module k V₁]
    [AddCommGroup V₂] [Module k V₂] (φ₁ : Module.End k V₁) (φ₂ : Module.End k V₂)
    (E : V₁ →ₗ[k] V₂) (hE : ∀ v, E (φ₁ v) = φ₂ (E v)) (f : k[X]) (v : V₁) :
    E (Polynomial.aeval φ₁ f v) = Polynomial.aeval φ₂ f (E v) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    simp [map_add, ih₁, ih₂]
  | monomial m c =>
    induction m with
    | zero =>
      simp [monomial_zero_left, Algebra.algebraMap_eq_smul_one]
    | succ m ih =>
      have hpow : monomial (m + 1) c = X * monomial m c := by
        rw [← C_mul_X_pow_eq_monomial, pow_succ', ← mul_assoc, mul_comm (C c) X, mul_assoc,
          C_mul_X_pow_eq_monomial]
      rw [hpow, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
        Polynomial.aeval_X, Polynomial.aeval_X, hE, ih]

private lemma toLin'_aeval {n : ℕ} (A : Matrix (Fin n) (Fin n) k) (f : k[X]) :
    Matrix.toLin' (Polynomial.aeval A f) = Polynomial.aeval (Matrix.toLin' A) f := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | monomial m c =>
    induction m with
    | zero =>
      ext v; simp [monomial_zero_left, Algebra.algebraMap_eq_smul_one, Matrix.toLin'_one]
    | succ m ih =>
      have hpow : monomial (m + 1) c = X * monomial m c := by
        rw [← C_mul_X_pow_eq_monomial, pow_succ', ← mul_assoc, mul_comm (C c) X, mul_assoc,
          C_mul_X_pow_eq_monomial]
      rw [hpow, map_mul, Matrix.toLin'_mul, map_mul, Polynomial.aeval_X, Polynomial.aeval_X, ih]
      rfl

private noncomputable def mulPolyQuotLin (p f : k[X]) :
    (k[X] ⧸ Ideal.span {p}) →ₗ[k] (k[X] ⧸ Ideal.span {p}) where
  toFun x := f • x
  map_add' _ _ := smul_add f _ _
  map_smul' c x := by
    rw [RingHom.id_apply, smul_comm]

private lemma aeval_mulPolyQuotLin_X {p : k[X]} (f : k[X]) (x : k[X] ⧸ Ideal.span {p}) :
    Polynomial.aeval (mulPolyQuotLin p X) f x = f • x := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, add_smul, LinearMap.add_apply, ih₁, ih₂]
  | monomial m c =>
    induction m with
    | zero =>
      rw [monomial_zero_left, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact congrArg (Ideal.Quotient.mk (Ideal.span {p})) (Polynomial.smul_eq_C_mul c)
    | succ m ih =>
      have hpow : monomial (m + 1) c = X * monomial m c := by
        rw [← C_mul_X_pow_eq_monomial, pow_succ', ← mul_assoc, mul_comm (C c) X, mul_assoc,
          C_mul_X_pow_eq_monomial]
      rw [hpow, map_mul, Polynomial.aeval_X, mul_apply_eq_comp, ih, mul_smul]
      rfl

private lemma piQuotEquivRNF_poly_smul {P : List k[X]} (hmon : ∀ p ∈ P, p.Monic) (f : k[X])
    (g : ∀ i : Fin P.length, k[X] ⧸ Ideal.span {P[i]}) :
    piQuotEquivRNF hmon (f • g) =
      Matrix.toLin' (Polynomial.aeval (rationalNormalForm P) f) (piQuotEquivRNF hmon g) := by
  let φ₁ : Module.End k (∀ i : Fin P.length, k[X] ⧸ Ideal.span {P[i]}) :=
    LinearMap.pi fun i ↦ (mulPolyQuotLin P[i] X).comp (LinearMap.proj i)
  have h1 : f • g = Polynomial.aeval φ₁ f g := by
    ext i
    exact (aeval_mulPolyQuotLin_X f (g i)).symm.trans
      (by
        induction f using Polynomial.induction_on' with
        | add f₁ f₂ ih₁ ih₂ =>
          simp only [map_add, LinearMap.add_apply]
          exact congrArg₂ (· + ·) ih₁ ih₂
        | monomial m c =>
          induction m with
          | zero => simp [monomial_zero_left, Algebra.algebraMap_eq_smul_one]
          | succ m ih =>
            have hpow : monomial (m + 1) c = X * monomial m c := by
              rw [← C_mul_X_pow_eq_monomial, pow_succ', ← mul_assoc, mul_comm (C c) X, mul_assoc,
                C_mul_X_pow_eq_monomial]
            rw [hpow, map_mul, map_mul, Polynomial.aeval_X, Polynomial.aeval_X,
              mul_apply_eq_comp, mul_apply_eq_comp, ih]
            rfl)
  rw [h1, toLin'_aeval]
  exact aeval_intertwine φ₁ (Matrix.toLin' (rationalNormalForm P))
    (piQuotEquivRNF hmon).toLinearMap (piQuotEquivRNF_X_smul hmon) f g

private lemma isCoprime_span_singleton_poly {a b : k[X]} (h : IsCoprime a b) :
    IsCoprime (Ideal.span ({a} : Set k[X])) (Ideal.span {b}) := by
  obtain ⟨u, v, huv⟩ := h
  exact Ideal.isCoprime_iff_exists.mpr
    ⟨u * a, Ideal.mem_span_singleton.mpr ⟨u, mul_comm u a⟩,
     v * b, Ideal.mem_span_singleton.mpr ⟨v, mul_comm v b⟩, huv⟩

private lemma prod_dvd_iff_forall_dvd_poly {ι : Type*} (s : Finset ι) (P : ι → k[X])
    (h : Set.Pairwise (s : Set ι) (Function.onFun IsCoprime P)) (x : k[X]) :
    (∏ i ∈ s, P i) ∣ x ↔ ∀ i ∈ s, P i ∣ x := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    have hcop : IsCoprime (P a) (∏ i ∈ t, P i) :=
      IsCoprime.prod_right fun i hi ↦ h (Finset.mem_cons_self a t)
        (Finset.mem_cons_of_mem hi) (fun hai ↦ hat (hai ▸ hi))
    rw [Finset.prod_cons]
    simp only [Finset.mem_cons, forall_eq_or_imp, ← ih (h.mono (Finset.subset_cons hat))]
    exact ⟨fun hab ↦ ⟨(dvd_mul_right _ _).trans hab, (dvd_mul_left _ _).trans hab⟩,
      fun ⟨ha, ht⟩ ↦ hcop.mul_dvd ha ht⟩

private noncomputable def quotientSpanProdEquivPiPoly {ι : Type*} [Fintype ι] {P : ι → k[X]}
    (h : Pairwise (Function.onFun IsCoprime P)) :
    (k[X] ⧸ Ideal.span {∏ i, P i}) ≃ₗ[k[X]] ∀ i : ι, k[X] ⧸ Ideal.span {P i} :=
  have hEq : Ideal.span ({∏ i, P i} : Set k[X]) = ⨅ i, Ideal.span {P i} := by
    ext x
    simp only [Ideal.mem_iInf, Ideal.mem_span_singleton]
    simpa using prod_dvd_iff_forall_dvd_poly Finset.univ P (fun _ _ _ _ hij ↦ h hij) x
  have hId : Pairwise (Function.onFun IsCoprime fun i ↦ Ideal.span ({P i} : Set k[X])) :=
    fun _ _ hij ↦ isCoprime_span_singleton_poly (h hij)
  let eRing := (Ideal.quotEquivOfEq hEq).trans (Ideal.quotientInfRingEquivPiQuotient _ hId)
  { eRing with map_smul' := fun _ x ↦ Quotient.inductionOn' x fun _ ↦ rfl }

private noncomputable def piProdCurryEquivPoly {α β : Type*}
    (M : α × β → Type*) [∀ p, AddCommMonoid (M p)] [∀ p, Module k[X] (M p)] :
    (∀ a : α, ∀ b : β, M (a, b)) ≃ₗ[k[X]] ∀ p : α × β, M p where
  toFun f p := f p.1 p.2
  invFun g a b := g (a, b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def quotSpanPiCongrPoly {α β : Type*} (e : α ≃ β)
    {f : α → k[X]} {g : β → k[X]} (hfg : ∀ a, f a = g (e a)) :
    (∀ a : α, k[X] ⧸ Ideal.span {f a}) ≃ₗ[k[X]] ∀ b : β, k[X] ⧸ Ideal.span {g b} :=
  (LinearEquiv.piCongrRight fun a ↦ Submodule.quotEquivOfEq _ _ (by rw [hfg a])).trans
    (LinearEquiv.piCongrLeft k[X] (fun b ↦ k[X] ⧸ Ideal.span {g b}) e)

private noncomputable def piDropSubsingletonEquivPoly {α : Type*} (p : α → Prop)
    [DecidablePred p] {M : α → Type*} [∀ a, AddCommMonoid (M a)] [∀ a, Module k[X] (M a)]
    (h0 : ∀ a, ¬ p a → Subsingleton (M a)) :
    (∀ a : α, M a) ≃ₗ[k[X]] ∀ a : {a // p a}, M a.1 where
  toFun f a := f a.1
  invFun g a := if ha : p a then g ⟨a, ha⟩ else 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := funext fun a ↦ by
    by_cases ha : p a
    · simp [ha]
    · simp [ha, (h0 a ha).elim 0 (f a)]
  right_inv _ := funext fun ⟨_, ha⟩ ↦ by simp [ha]

private lemma subsingleton_quotSpan_of_eq_one {p : k[X]} (hp : p = 1) :
    Subsingleton (k[X] ⧸ Ideal.span {p}) := by
  have htop : Ideal.span ({p} : Set k[X]) = ⊤ := by rw [hp, Ideal.span_singleton_one]
  exact ⟨fun x y ↦ by
    obtain ⟨qx, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨qy, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr (htop ▸ Submodule.mem_top)).trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (htop ▸ Submodule.mem_top)).symm⟩

private lemma exists_primary_quotient_equiv {n : ℕ} (A : Matrix (Fin n) (Fin n) k) :
    ∃ (s : ℕ) (P₀ : Fin s → k[X]) (e₀ : Fin s → ℕ),
      (∀ j, (P₀ j).Monic) ∧ (∀ j, Irreducible (P₀ j)) ∧ (∀ j, 0 < e₀ j) ∧
      Nonempty (Module.AEval' (Matrix.toLin' A) ≃ₗ[k[X]]
        ∀ j : Fin s, k[X] ⧸ Ideal.span {P₀ j ^ e₀ j}) := by
  classical
  have hfinV : FiniteDimensional k (Module.AEval' (Matrix.toLin' A)) :=
    (Module.AEval'.of (Matrix.toLin' A)).symm.finiteDimensional
  have hfinKX : Module.Finite k[X] (Module.AEval' (Matrix.toLin' A)) :=
    Module.Finite.of_restrictScalars_finite k k[X] _
  have htor : Module.IsTorsion k[X] (Module.AEval' (Matrix.toLin' A)) := fun x ↦ by
    refine ⟨⟨A.charpoly, mem_nonZeroDivisors_of_ne_zero (Matrix.charpoly_monic A).ne_zero⟩, ?_⟩
    apply (Module.AEval'.of (Matrix.toLin' A)).symm.injective
    have hsmul := Module.AEval.of_aeval_smul (Matrix.toLin' A) A.charpoly
      ((Module.AEval'.of (Matrix.toLin' A)).symm x)
    have hof : Module.AEval.of k (Fin n → k) (Matrix.toLin' A)
        ((Module.AEval'.of (Matrix.toLin' A)).symm x) = x :=
      (Module.AEval'.of (Matrix.toLin' A)).apply_symm_apply x
    rw [hof] at hsmul
    have hsymm : (Module.AEval'.of (Matrix.toLin' A)).symm (A.charpoly • x) =
        Polynomial.aeval (Matrix.toLin' A) A.charpoly •
          (Module.AEval'.of (Matrix.toLin' A)).symm x :=
      congrArg (Module.AEval'.of (Matrix.toLin' A)).symm hsmul.symm
    change (Module.AEval'.of (Matrix.toLin' A)).symm (A.charpoly • x) = _
    rw [hsymm, ← toLin'_aeval, Matrix.aeval_self_charpoly, map_zero, zero_smul, map_zero]
  obtain ⟨ι, hfinι, p, hp, exp, ⟨eDS⟩⟩ := Module.equiv_directSum_of_isTorsion (R := k[X]) htor
  let q : ι → k[X] := fun i ↦ p i * C (p i).leadingCoeff⁻¹
  have hu : ∀ i, IsUnit (C (p i).leadingCoeff⁻¹) := fun i ↦
    isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr (hp i).ne_zero)).isUnit
  have hq_mon : ∀ i, (q i).Monic := fun i ↦ by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C,
      mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr (hp i).ne_zero)]
  have hq_irr : ∀ i, Irreducible (q i) := fun i ↦
    Associated.irreducible ⟨((hu i).unit : k[X]ˣ), rfl⟩ (hp i)
  have hspan : ∀ i, Ideal.span ({p i ^ exp i} : Set k[X]) = Ideal.span {q i ^ exp i} := fun i ↦
    Ideal.span_singleton_eq_span_singleton.mpr
      ⟨((hu i).pow (exp i)).unit, by simp only [IsUnit.unit_spec, q, mul_pow]⟩
  let ιPos := {i : ι // 0 < exp i}
  let eFin : Fin (Fintype.card ιPos) ≃ ιPos := (Fintype.equivFin ιPos).symm
  let P₀ : Fin (Fintype.card ιPos) → k[X] := fun j ↦ q (eFin j).1
  let e₀ : Fin (Fintype.card ιPos) → ℕ := fun j ↦ exp (eFin j).1
  let e1 : DirectSum ι (fun i ↦ k[X] ⧸ Ideal.span {p i ^ exp i}) ≃ₗ[k[X]]
      ∀ j : Fin (Fintype.card ιPos), k[X] ⧸ Ideal.span {P₀ j ^ e₀ j} :=
    (DFinsupp.linearEquivFunOnFintype (R := k[X])).trans
      ((piDropSubsingletonEquivPoly (fun i : ι ↦ 0 < exp i) fun i hi ↦
          subsingleton_quotSpan_of_eq_one (by rw [Nat.eq_zero_of_not_pos hi, pow_zero])).trans
        ((LinearEquiv.piCongrRight fun a : ιPos ↦
            Submodule.quotEquivOfEq _ _ (hspan a.1)).trans
          (quotSpanPiCongrPoly eFin.symm (fun a ↦ by simp [P₀, e₀]))))
  exact ⟨Fintype.card ιPos, P₀, e₀, fun j ↦ hq_mon _, fun j ↦ hq_irr _, fun j ↦ (eFin j).2,
    ⟨eDS.trans e1⟩⟩

private lemma exists_invariantFactors_quotient_equiv {n : ℕ} (A : Matrix (Fin n) (Fin n) k) :
    ∃ (P : List k[X]),
      (∀ p ∈ P, p.Monic ∧ 1 ≤ p.natDegree) ∧ P.IsChain (fun p q ↦ q ∣ p) ∧
      Nonempty (Module.AEval' (Matrix.toLin' A) ≃ₗ[k[X]]
        ∀ i : Fin P.length, k[X] ⧸ Ideal.span {P[i]}) := by
  classical
  obtain ⟨s, P₀, e₀, hmon, hirr, hpos, ⟨ePrim⟩⟩ := exists_primary_quotient_equiv A
  let S : Finset k[X] := Finset.univ.image P₀
  let fib (Q : S) : Type _ := {j : Fin s // P₀ j = Q.1}
  let m (Q : S) : ℕ := Fintype.card (fib Q)
  let e0 (Q : S) : Fin (m Q) ≃ fib Q := (Fintype.equivFin (fib Q)).symm
  let σ (Q : S) : Fin (m Q) ≃ fib Q :=
    Fin.revPerm.trans ((Tuple.sort fun a : Fin (m Q) ↦ e₀ (e0 Q a).1).trans (e0 Q))
  have hanti : ∀ (Q : S) ⦃a b : Fin (m Q)⦄, a ≤ b → e₀ (σ Q b).1 ≤ e₀ (σ Q a).1 := fun Q _ _ hab ↦
    Tuple.monotone_sort (fun x : Fin (m Q) ↦ e₀ (e0 Q x).1) (Fin.rev_le_rev.mpr hab)
  let r : ℕ := Finset.univ.sup m
  have hm_le : ∀ Q : S, m Q ≤ r := fun Q ↦ Finset.le_sup (Finset.mem_univ Q)
  let E (i : Fin r) (Q : S) : ℕ := if hi : i.1 < m Q then e₀ (σ Q ⟨i.1, hi⟩).1 else 0
  have hS_monic : ∀ Q : S, Q.1.Monic := fun Q ↦ by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp Q.2; exact hj ▸ hmon j
  have hS_irr : ∀ Q : S, Irreducible Q.1 := fun Q ↦ by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp Q.2; exact hj ▸ hirr j
  let F (i : Fin r) : k[X] := ∏ Q : S, Q.1 ^ E i Q
  have hF_monic : ∀ i : Fin r, (F i).Monic := fun i ↦
    monic_prod_of_monic _ _ fun Q _ ↦ (hS_monic Q).pow (E i Q)
  have hF_pos : ∀ i : Fin r, 1 ≤ (F i).natDegree := fun i ↦ by
    have hr_pos : 0 < r := Nat.zero_lt_of_lt i.2
    have hne : (Finset.univ : Finset S).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : r = 0 := by simp [r, hempty]
      omega
    obtain ⟨Q₀, -, hQ₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne m
    have hiQ₀ : i.1 < m Q₀ := by have : m Q₀ = r := hQ₀.symm; omega
    have hE₀ : 1 ≤ E i Q₀ := by dsimp only [E]; rw [dite_eq_left hiQ₀]; exact hpos _
    have hle := natDegree_le_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ Q₀))
      (hF_monic i).ne_zero
    rw [natDegree_pow] at hle
    exact le_trans (Nat.mul_pos hE₀ (hS_irr Q₀).natDegree_pos) hle
  have hE_anti : ∀ {i i' : Fin r}, i ≤ i' → ∀ Q : S, E i' Q ≤ E i Q := fun {i i'} hii' Q ↦ by
    dsimp only [E]
    by_cases hi' : i'.1 < m Q
    · have hi : i.1 < m Q := lt_of_le_of_lt hii' hi'
      rw [dite_eq_left hi', dite_eq_left hi]; exact hanti Q (Fin.mk_le_mk.mpr hii')
    · rw [dite_eq_right hi']; exact Nat.zero_le _
  let P : List k[X] := List.ofFn F
  have hP_prop : ∀ p ∈ P, p.Monic ∧ 1 ≤ p.natDegree := by
    intro p hp; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact ⟨hF_monic i, hF_pos i⟩
  have hP_chain : P.IsChain (fun p q ↦ q ∣ p) := by
    rw [List.isChain_iff_getElem]; intro i hi
    simp only [P, List.length_ofFn] at hi; simp only [P, List.getElem_ofFn]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun Q _ ↦
      pow_dvd_pow Q.1 (hE_anti (Fin.mk_le_mk.mpr (Nat.le_succ i)) Q)
  have hcop : ∀ i : Fin r, Pairwise (Function.onFun IsCoprime fun Q : S ↦ Q.1 ^ E i Q) := by
    intro i Q₁ Q₂ hne
    exact ((hS_irr Q₁).coprime_iff_not_dvd.mpr fun hdvd ↦
      hne (Subtype.ext (eq_of_monic_of_associated (hS_monic Q₁) (hS_monic Q₂)
        ((hS_irr Q₁).associated_of_dvd (hS_irr Q₂) hdvd)))).pow
  let eCRT : (∀ i : Fin r, k[X] ⧸ Ideal.span {F i}) ≃ₗ[k[X]]
      ∀ p : Fin r × S, k[X] ⧸ Ideal.span {p.2.1 ^ E p.1 p.2} :=
    (LinearEquiv.piCongrRight fun i ↦ quotientSpanProdEquivPiPoly (hcop i)).trans
      (piProdCurryEquivPoly fun p : Fin r × S ↦ k[X] ⧸ Ideal.span {p.2.1 ^ E p.1 p.2})
  let Active := {p : Fin r × S // p.1.1 < m p.2}
  have hsub0 : ∀ p : Fin r × S, ¬ (p.1.1 < m p.2) →
      Subsingleton (k[X] ⧸ Ideal.span {p.2.1 ^ E p.1 p.2}) := fun p hp ↦
    subsingleton_quotSpan_of_eq_one (by dsimp only [E]; rw [dite_eq_right hp, pow_zero])
  let τ : Active ≃ Fin s :=
    { toFun := fun ⟨p, hp⟩ ↦ (σ p.2 ⟨p.1.1, hp⟩).1
      invFun := fun j ↦
        let Q : S := ⟨P₀ j, Finset.mem_image_of_mem P₀ (Finset.mem_univ j)⟩
        let a : Fin (m Q) := (σ Q).symm ⟨j, rfl⟩
        ⟨(⟨a.1, lt_of_lt_of_le a.2 (hm_le Q)⟩, Q), a.2⟩
      left_inv := fun ⟨⟨i, Q⟩, hp⟩ ↦ by
        dsimp only at hp
        have hjQ : (⟨P₀ (σ Q ⟨i.1, hp⟩).1,
            Finset.mem_image_of_mem P₀ (Finset.mem_univ _)⟩ : S) = Q :=
          Subtype.ext (σ Q ⟨i.1, hp⟩).2
        refine Subtype.ext (Prod.ext (Fin.ext ?_) hjQ)
        have hstep : ∀ (Q' : S) (_ : Q' = Q) (hj : P₀ (σ Q ⟨i.1, hp⟩).1 = Q'.1),
            ((σ Q').symm ⟨(σ Q ⟨i.1, hp⟩).1, hj⟩).1 = i.1 := by
          intro Q' hQQ' hj; subst Q'
          change ((σ Q).symm (σ Q ⟨i.1, hp⟩)).1 = i.1
          rw [(σ Q).symm_apply_apply]
        exact hstep _ hjQ rfl
      right_inv := fun j ↦ by
        let Q : S := ⟨P₀ j, Finset.mem_image_of_mem P₀ (Finset.mem_univ j)⟩
        let a : Fin (m Q) := (σ Q).symm ⟨j, rfl⟩
        change (σ Q ⟨a.1, a.2⟩).1 = j
        exact congrArg Subtype.val ((σ Q).apply_symm_apply ⟨j, rfl⟩) }
  have hτ_eq : ∀ u : Active, u.1.2.1 ^ E u.1.1 u.1.2 = P₀ (τ u) ^ e₀ (τ u) := fun ⟨p, hp⟩ ↦
    congrArg₂ (· ^ ·) (σ p.2 ⟨p.1.1, hp⟩).2.symm (dite_eq_left hp)
  let ePack := (piDropSubsingletonEquivPoly (fun p : Fin r × S ↦ p.1.1 < m p.2) hsub0).trans
    (quotSpanPiCongrPoly τ (g := fun j ↦ P₀ j ^ e₀ j) hτ_eq)
  let eFinList := quotSpanPiCongrPoly
    (finCongr List.length_ofFn : Fin P.length ≃ Fin r) (f := fun i : Fin P.length ↦ P[i])
    (g := F) (fun i ↦ by simp only [P, Fin.getElem_fin, List.getElem_ofFn]; rfl)
  exact ⟨P, hP_prop, hP_chain, ⟨ePrim.trans (ePack.symm.trans (eCRT.symm.trans eFinList.symm))⟩⟩

private lemma isConj_of_linearEquiv_toLin' {n : ℕ} {A B : Matrix (Fin n) (Fin n) k}
    (E : (Fin n → k) ≃ₗ[k] (Fin n → k))
    (hE : ∀ v : Fin n → k, E (Matrix.toLin' A v) = Matrix.toLin' B (E v)) :
    IsConj A B := by
  let ψ : GL (Fin n) k ≃* ((Fin n → k) ≃ₗ[k] (Fin n → k)) :=
    (Units.mapEquiv Matrix.toLinAlgEquiv'.toMulEquiv).trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv k (Fin n → k))
  obtain ⟨g, hg⟩ := ψ.surjective E
  refine ⟨g, ?_⟩
  rw [SemiconjBy]
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v ↦ ?_
  have h1 : ψ g (Matrix.toLin' A v) = Matrix.toLin' B (ψ g v) := hg ▸ hE v
  have h2 : ψ g (Matrix.toLin' A v) = Matrix.toLin' ((g : Matrix (Fin n) (Fin n) k) * A) v := by
    simp [ψ, Matrix.toLin'_mul]
  have h3 : Matrix.toLin' B (ψ g v) = Matrix.toLin' (B * (g : Matrix (Fin n) (Fin n) k)) v := by
    simp [ψ, Matrix.toLin'_mul]
  rw [← h2, ← h3, h1]

/-- **Existence of Frobenius Rational Normal Form**: every square matrix
`A : Matrix (Fin n) (Fin n) k` over a field `k` is conjugate (`IsConj`) under `GL (Fin n) k` to
`rationalNormalFormOfSum P hP.2.1` for some descending invariant-factor chain
`IsInvariantFactors P n`. -/
theorem exists_rationalNormalForm_isConj {n : ℕ} (A : Matrix (Fin n) (Fin n) k) :
    ∃ (P : List k[X]) (hP : IsInvariantFactors P n),
      IsConj A (rationalNormalFormOfSum P hP.2.1) := by
  obtain ⟨P, hP_prop, hP_chain, ⟨eMod⟩⟩ := exists_invariantFactors_quotient_equiv A
  let eLin : (Fin n → k) ≃ₗ[k] (Fin (P.map Polynomial.natDegree).sum → k) :=
    (Module.AEval'.of (Matrix.toLin' A)).trans
      ((eMod.restrictScalars k).trans (piQuotEquivRNF fun p hp ↦ (hP_prop p hp).1))
  have hdeg : (P.map Polynomial.natDegree).sum = n := by
    have hf := eLin.finrank_eq
    rwa [Module.finrank_fin_fun, Module.finrank_fin_fun, eq_comm] at hf
  have hP : IsInvariantFactors P n := ⟨hP_prop, hdeg, hP_chain⟩
  let Φ : (Fin n → k) ≃ₗ[k] (Fin n → k) :=
    eLin.trans (LinearEquiv.funCongrLeft k k (finCongr hdeg.symm))
  refine ⟨P, hP, isConj_of_linearEquiv_toLin' Φ fun v ↦ ?_⟩
  have hX : eMod ((X : k[X]) • Module.AEval'.of (Matrix.toLin' A) v) =
      (X : k[X]) • eMod (Module.AEval'.of (Matrix.toLin' A) v) :=
    map_smul eMod (X : k[X]) _
  have hX_RNF := piQuotEquivRNF_X_smul (fun p hp ↦ (hP_prop p hp).1)
    (eMod (Module.AEval'.of (Matrix.toLin' A) v))
  have heLin_X : eLin (Matrix.toLin' A v) = Matrix.toLin' (rationalNormalForm P) (eLin v) := by
    have h1 : eLin (Matrix.toLin' A v) =
        piQuotEquivRNF (fun p hp ↦ (hP_prop p hp).1)
          (eMod ((X : k[X]) • Module.AEval'.of (Matrix.toLin' A) v)) := by
      rw [Module.AEval'.X_smul_of]; rfl
    rw [h1, hX, hX_RNF]; rfl
  ext i
  change eLin (Matrix.toLin' A v) (Fin.cast hdeg.symm i) =
    (rationalNormalFormOfSum P hP.2.1 *ᵥ fun j ↦ eLin v (Fin.cast hdeg.symm j)) i
  rw [heLin_X, Matrix.toLin'_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  refine (Equiv.sum_comp (finCongr hdeg.symm)
    fun j ↦ rationalNormalForm P (Fin.cast hdeg.symm i) j * eLin v j).symm.trans
    (Finset.sum_congr rfl fun j _ ↦ rfl)

/-! ### Uniqueness of invariant factors and canonical Rational Normal Form -/

private lemma exists_pow_mul_coprime {q : k[X]} (hqi : Irreducible q) :
    ∀ (d : ℕ) (p : k[X]), p.natDegree = d → p ≠ 0 →
      ∃ (v : ℕ) (r : k[X]), p = q ^ v * r ∧ ¬ q ∣ r := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p hd hp0
    by_cases hdvd : q ∣ p
    · obtain ⟨p', rfl⟩ := hdvd
      have hp'0 : p' ≠ 0 := right_ne_zero_of_mul hp0
      have hdeg : p'.natDegree < d := by
        rw [← hd, natDegree_mul hqi.ne_zero hp'0]; have hqpos := hqi.natDegree_pos; omega
      obtain ⟨v', r, rfl, hnr⟩ := ih p'.natDegree hdeg p' rfl hp'0
      exact ⟨v' + 1, r, by rw [pow_succ', mul_assoc], hnr⟩
    · exact ⟨0, p, by simp, hdvd⟩

private lemma pow_dvd_iff_le_of_not_dvd {q r : k[X]} (hqi : Irreducible q) (hnr : ¬ q ∣ r)
    (v e : ℕ) : q ^ e ∣ q ^ v * r ↔ e ≤ v := by
  refine ⟨fun hdvd ↦ ?_, fun hev ↦ dvd_mul_of_dvd_left (pow_dvd_pow q hev) r⟩
  by_contra hlt
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (Nat.not_le.mp hlt))
  have hpow : q ^ (v + 1 + m) = q ^ v * (q * q ^ m) := by rw [pow_add, pow_add, pow_one, mul_assoc]
  rw [hpow, mul_dvd_mul_iff_left (pow_ne_zero v hqi.ne_zero)] at hdvd
  exact hnr ((dvd_mul_right q (q ^ m)).trans hdvd)

private lemma finrank_ker_mulPolyQuotLin_pow {q p : k[X]} (hqm : q.Monic) (hqi : Irreducible q)
    (hpm : p.Monic) (v : ℕ) (r : k[X]) (hpr : p = q ^ v * r) (hnr : ¬ q ∣ r) (e : ℕ) :
    Module.finrank k (LinearMap.ker (mulPolyQuotLin p (q ^ e))) = min e v * q.natDegree := by
  let m : ℕ := min e v
  let p' : k[X] := q ^ (v - m) * r
  have hp_fac : p = q ^ m * p' := by
    calc p = q ^ v * r := hpr
      _ = q ^ (m + (v - m)) * r := by congr 2; omega
      _ = q ^ m * p' := by rw [pow_add, mul_assoc]
  have hp'_ne : p' ≠ 0 := fun h0 ↦ hpm.ne_zero (by rw [hp_fac, h0, mul_zero])
  have hcop : IsCoprime p' (q ^ (e - m)) := by
    by_cases hev : e ≤ v
    · have hm : e - m = 0 := by omega
      rw [hm, pow_zero]; exact isCoprime_one_right
    · have hm : m = v := Nat.min_eq_right (Nat.not_le.mp hev).le
      have hp'_eq : p' = r := by simp [p', hm]
      rw [hp'_eq]; exact (hqi.coprime_iff_not_dvd.mpr hnr).symm.pow_right
  have hmem_ker : ∀ u : k[X],
      Ideal.Quotient.mk (Ideal.span {p}) u ∈ LinearMap.ker (mulPolyQuotLin p (q ^ e)) ↔
        p' ∣ u := by
    intro u
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk (Ideal.span {p}) (q ^ e * u) = 0 ↔ p' ∣ u
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hqe : q ^ e * u = q ^ m * (q ^ (e - m) * u) := by
      rw [← mul_assoc, ← pow_add]; congr 2; omega
    rw [hp_fac, hqe, mul_dvd_mul_iff_left (hqm.pow m).ne_zero]
    exact ⟨fun h ↦ hcop.dvd_of_dvd_mul_left h, fun h ↦ dvd_mul_of_dvd_right h _⟩
  let toKer : (k[X] ⧸ Ideal.span {q ^ m}) →ₗ[k]
      LinearMap.ker (mulPolyQuotLin p (q ^ e)) :=
    Submodule.liftQ ((Ideal.span {q ^ m}).restrictScalars k)
      { toFun := fun u ↦ ⟨Ideal.Quotient.mk (Ideal.span {p}) (p' * u),
          (hmem_ker (p' * u)).mpr (dvd_mul_right p' u)⟩
        map_add' := fun u₁ u₂ ↦ Subtype.ext (by simp [mul_add])
        map_smul' := fun c u ↦ Subtype.ext (by
          change Ideal.Quotient.mk (Ideal.span {p}) (p' * (c • u)) =
            c • Ideal.Quotient.mk (Ideal.span {p}) (p' * u)
          rw [mul_smul_comm]
          rfl) }
      fun u hu ↦ Subtype.ext (by
        obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hu
        change Ideal.Quotient.mk (Ideal.span {p}) (p' * (q ^ m * w)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact ⟨w, by rw [hp_fac]; ring⟩)
  have hbij : Function.Bijective toKer := by
    refine ⟨(injective_iff_map_eq_zero toKer).mpr fun x hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
      have h0 : Ideal.Quotient.mk (Ideal.span {p}) (p' * u) = 0 := congrArg Subtype.val hx
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hp_fac,
        mul_comm (q ^ m) p', mul_dvd_mul_iff_left hp'_ne] at h0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h0)
    · obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨w, rfl⟩ := (hmem_ker u).mp hy
      exact ⟨Ideal.Quotient.mk (Ideal.span {q ^ m}) w, rfl⟩
  rw [← (LinearEquiv.ofBijective toKer hbij).finrank_eq,
    (quotSpanEquivFin (hqm.pow m)).finrank_eq, Module.finrank_fin_fun, natDegree_pow]

private lemma finrank_ker_aeval_eq_of_isConj {n : ℕ} {A B : Matrix (Fin n) (Fin n) k}
    (h : IsConj A B) (f : k[X]) :
    Module.finrank k (LinearMap.ker (Matrix.toLin' (Polynomial.aeval A f))) =
      Module.finrank k (LinearMap.ker (Matrix.toLin' (Polynomial.aeval B f))) := by
  obtain ⟨g, hg⟩ := h
  let ψ : GL (Fin n) k ≃* ((Fin n → k) ≃ₗ[k] (Fin n → k)) :=
    (Units.mapEquiv Matrix.toLinAlgEquiv'.toMulEquiv).trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv k (Fin n → k))
  let E : (Fin n → k) ≃ₗ[k] (Fin n → k) := ψ g
  have hEA : ∀ v : Fin n → k, E (Matrix.toLin' A v) = Matrix.toLin' B (E v) := fun v ↦ by
    have h1 : ψ g (Matrix.toLin' A v) = Matrix.toLin' ((g : Matrix (Fin n) (Fin n) k) * A) v := by
      simp [ψ, Matrix.toLin'_mul]
    have h2 : Matrix.toLin' B (ψ g v) = Matrix.toLin' (B * (g : Matrix (Fin n) (Fin n) k)) v := by
      simp [ψ, Matrix.toLin'_mul]
    change ψ g (Matrix.toLin' A v) = Matrix.toLin' B (ψ g v)
    rw [h1, h2, hg.eq]
  have hEf : ∀ v : Fin n → k,
      E (Matrix.toLin' (Polynomial.aeval A f) v) =
        Matrix.toLin' (Polynomial.aeval B f) (E v) := fun v ↦ by
    rw [toLin'_aeval, toLin'_aeval]
    exact aeval_intertwine (Matrix.toLin' A) (Matrix.toLin' B) E.toLinearMap hEA f v
  let eKer : LinearMap.ker (Matrix.toLin' (Polynomial.aeval A f)) ≃ₗ[k]
      LinearMap.ker (Matrix.toLin' (Polynomial.aeval B f)) :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨E v, by
        rw [LinearMap.mem_ker] at hv ⊢; rw [← hEf v, hv, map_zero]⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨E.symm w, by
        rw [LinearMap.mem_ker] at hw ⊢
        apply E.injective; rw [hEf, E.apply_symm_apply, hw, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add E _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul E _ _)
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (E.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (E.apply_symm_apply w) }
  exact eKer.finrank_eq

private lemma reindex_aeval {m n : ℕ} (e : Fin m ≃ Fin n)
    (A : Matrix (Fin m) (Fin m) k) (f : k[X]) :
    Polynomial.aeval (A.reindex e e) f = (Polynomial.aeval A f).reindex e e := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, ih₁, ih₂]; ext i j
    simp [map_add, Matrix.reindex_apply, Matrix.submatrix_apply]
  | monomial d c =>
    induction d with
    | zero =>
      ext i j
      simp only [monomial_zero_left, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
        e.symm.injective.eq_iff]
    | succ d ih =>
      have hpow : monomial (d + 1) c = X * monomial d c := by
        rw [← C_mul_X_pow_eq_monomial, pow_succ', ← mul_assoc, mul_comm (C c) X, mul_assoc,
          C_mul_X_pow_eq_monomial]
      rw [hpow, map_mul, map_mul, Polynomial.aeval_X, Polynomial.aeval_X, ih]
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      exact Equiv.sum_comp e.symm fun j₁ ↦
        A (e.symm i) j₁ * (Polynomial.aeval A (monomial d c)) j₁ (e.symm j)

private lemma finrank_ker_aeval_rationalNormalFormOfSum {n : ℕ} {P : List k[X]}
    (hmon : ∀ p ∈ P, p.Monic) (hdeg : (P.map Polynomial.natDegree).sum = n) (f : k[X]) :
    Module.finrank k (LinearMap.ker (Matrix.toLin'
      (Polynomial.aeval (rationalNormalFormOfSum P hdeg) f))) =
      ∑ i : Fin P.length, Module.finrank k (LinearMap.ker (mulPolyQuotLin P[i] f)) := by
  let Φ : (∀ i : Fin P.length, k[X] ⧸ Ideal.span {P[i]}) ≃ₗ[k] (Fin n → k) :=
    (piQuotEquivRNF hmon).trans (LinearEquiv.funCongrLeft k k (finCongr hdeg.symm))
  let Lf : (∀ i : Fin P.length, k[X] ⧸ Ideal.span {P[i]}) →ₗ[k]
      (∀ i : Fin P.length, k[X] ⧸ Ideal.span {P[i]}) :=
    LinearMap.pi fun i ↦ (mulPolyQuotLin P[i] f).comp (LinearMap.proj i)
  have hΦf : ∀ g : ∀ i : Fin P.length, k[X] ⧸ Ideal.span {P[i]},
      Φ (Lf g) = Matrix.toLin' (Polynomial.aeval (rationalNormalFormOfSum P hdeg) f) (Φ g) := by
    intro g
    have hLf : Lf g = f • g := rfl
    have h1 := piQuotEquivRNF_poly_smul hmon f g
    have haeval : Polynomial.aeval (rationalNormalFormOfSum P hdeg) f =
        (Polynomial.aeval (rationalNormalForm P) f).reindex (finCongr hdeg) (finCongr hdeg) :=
      reindex_aeval (finCongr hdeg) (rationalNormalForm P) f
    ext i
    change piQuotEquivRNF hmon (Lf g) (Fin.cast hdeg.symm i) =
      (Polynomial.aeval (rationalNormalFormOfSum P hdeg) f *ᵥ
        fun j ↦ piQuotEquivRNF hmon g (Fin.cast hdeg.symm j)) i
    rw [hLf, h1, haeval, Matrix.toLin'_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    refine (Equiv.sum_comp (finCongr hdeg.symm)
      fun j ↦ Polynomial.aeval (rationalNormalForm P) f (Fin.cast hdeg.symm i) j *
        piQuotEquivRNF hmon g j).symm.trans (Finset.sum_congr rfl fun j _ ↦ rfl)
  let eKer1 : LinearMap.ker Lf ≃ₗ[k]
      LinearMap.ker (Matrix.toLin' (Polynomial.aeval (rationalNormalFormOfSum P hdeg) f)) :=
    { toFun := fun ⟨g, hg⟩ ↦ ⟨Φ g, by rw [LinearMap.mem_ker] at hg ⊢; rw [← hΦf g, hg, map_zero]⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨Φ.symm v, by
        rw [LinearMap.mem_ker] at hv ⊢
        apply Φ.injective; rw [hΦf, Φ.apply_symm_apply, hv, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add Φ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul Φ _ _)
      left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (Φ.symm_apply_apply g)
      right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (Φ.apply_symm_apply v) }
  let eKer2 : LinearMap.ker Lf ≃ₗ[k]
      ∀ i : Fin P.length, LinearMap.ker (mulPolyQuotLin P[i] f) :=
    { toFun := fun ⟨g, hg⟩ i ↦ ⟨g i, by rw [LinearMap.mem_ker] at hg ⊢; exact congrFun hg i⟩
      invFun := fun h ↦ ⟨fun i ↦ (h i).1, funext fun i ↦ (h i).2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hfin_ker : ∀ i : Fin P.length,
      Module.Finite k (LinearMap.ker (mulPolyQuotLin P[i] f)) := fun i ↦ by
    have hfinQ : FiniteDimensional k (k[X] ⧸ Ideal.span {P[i]}) :=
      (quotSpanEquivFin (hmon P[i] (List.getElem_mem i.2))).symm.finiteDimensional
    infer_instance
  rw [← eKer1.finrank_eq, eKer2.finrank_eq, Module.finrank_pi_fintype]

private lemma filter_card_pow_dvd_eq {n : ℕ} {P Q : List k[X]}
    (hP : IsInvariantFactors P n) (hQ : IsInvariantFactors Q n)
    (h : IsConj (rationalNormalFormOfSum P hP.2.1) (rationalNormalFormOfSum Q hQ.2.1))
    {q : k[X]} (hqm : q.Monic) (hqi : Irreducible q) (e : ℕ)
    (SP : Fin P.length → Prop) [DecidablePred SP] (hSP : ∀ i, SP i ↔ q ^ (e + 1) ∣ P[i])
    (SQ : Fin Q.length → Prop) [DecidablePred SQ] (hSQ : ∀ j, SQ j ↔ q ^ (e + 1) ∣ Q[j]) :
    (Finset.univ.filter SP).card = (Finset.univ.filter SQ).card := by
  have hdiff_list : ∀ {L : List k[X]} (hL : IsInvariantFactors L n)
      (SL : Fin L.length → Prop) [DecidablePred SL],
      (∀ i, SL i ↔ q ^ (e + 1) ∣ L[i]) →
      Module.finrank k (LinearMap.ker (Matrix.toLin'
        (Polynomial.aeval (rationalNormalFormOfSum L hL.2.1) (q ^ (e + 1))))) -
      Module.finrank k (LinearMap.ker (Matrix.toLin'
        (Polynomial.aeval (rationalNormalFormOfSum L hL.2.1) (q ^ e)))) =
      (Finset.univ.filter SL).card * q.natDegree := by
    intro L hL SL _ hSL
    have hmonL : ∀ p ∈ L, p.Monic := fun p hp ↦ hL.monic hp
    rw [finrank_ker_aeval_rationalNormalFormOfSum hmonL hL.2.1 (q ^ (e + 1)),
      finrank_ker_aeval_rationalNormalFormOfSum hmonL hL.2.1 (q ^ e)]
    have hterm : ∀ i : Fin L.length,
        Module.finrank k (LinearMap.ker (mulPolyQuotLin L[i] (q ^ (e + 1)))) =
          Module.finrank k (LinearMap.ker (mulPolyQuotLin L[i] (q ^ e))) +
            (if SL i then 1 else 0) * q.natDegree := by
      intro i
      have hp_mon : L[i].Monic := hL.monic (List.getElem_mem i.2)
      obtain ⟨v, r, hpr, hnr⟩ := exists_pow_mul_coprime hqi L[i].natDegree L[i] rfl hp_mon.ne_zero
      rw [finrank_ker_mulPolyQuotLin_pow hqm hqi hp_mon v r hpr hnr (e + 1),
        finrank_ker_mulPolyQuotLin_pow hqm hqi hp_mon v r hpr hnr e]
      have hdvd_iff : q ^ (e + 1) ∣ L[i] ↔ e + 1 ≤ v := by
        rw [hpr]; exact pow_dvd_iff_le_of_not_dvd hqi hnr v (e + 1)
      by_cases hSLi : SL i
      · have hv : e + 1 ≤ v := hdvd_iff.mp ((hSL i).mp hSLi)
        simp [hSLi, Nat.min_eq_left hv, Nat.min_eq_left (by omega : e ≤ v), Nat.add_mul]
      · have hv : ¬ (e + 1 ≤ v) := mt hdvd_iff.mpr (mt (hSL i).mpr hSLi)
        simp [hSLi, Nat.min_eq_right (by omega : v ≤ e + 1), Nat.min_eq_right (by omega : v ≤ e)]
    have hsum :
        (∑ i : Fin L.length,
          Module.finrank k (LinearMap.ker (mulPolyQuotLin L[i] (q ^ (e + 1))))) =
        (∑ i : Fin L.length,
          Module.finrank k (LinearMap.ker (mulPolyQuotLin L[i] (q ^ e)))) +
        (Finset.univ.filter SL).card * q.natDegree := by
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, ← Finset.sum_mul,
        Finset.sum_boole]
      simp only [Nat.cast_id]
    omega
  have hP_eq := hdiff_list hP SP hSP
  have hQ_eq := hdiff_list hQ SQ hSQ
  rw [finrank_ker_aeval_eq_of_isConj h (q ^ (e + 1)),
    finrank_ker_aeval_eq_of_isConj h (q ^ e), hQ_eq] at hP_eq
  exact Nat.eq_of_mul_eq_mul_right hqi.natDegree_pos hP_eq.symm

private lemma downward_closed_iff_lt_card {L : ℕ} (S : Fin L → Prop) [DecidablePred S]
    (hdown : ∀ {i j : Fin L}, i ≤ j → S j → S i) (i : Fin L) :
    S i ↔ i.1 < (Finset.univ.filter S).card := by
  refine ⟨fun hSi ↦ ?_, fun hlt ↦ ?_⟩
  · have hsub : Finset.image (fun m : Fin (i.1 + 1) ↦ (⟨m.1, by omega⟩ : Fin L)) Finset.univ ⊆
        Finset.univ.filter S := by
      intro x hx; obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdown (Fin.mk_le_mk.mpr (by omega)) hSi⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun _ _ hab ↦ Fin.ext (Fin.mk.inj hab)),
      Finset.card_fin] at hcard; omega
  · by_contra hnSi
    have hsub : Finset.univ.filter S ⊆
        Finset.image (fun m : Fin i.1 ↦ (⟨m.1, by omega⟩ : Fin L)) Finset.univ := by
      intro x hx
      have hxi : x.1 < i.1 := by
        by_contra hge
        exact hnSi (hdown (Fin.mk_le_mk.mpr (Nat.not_lt.mp hge)) (Finset.mem_filter.mp hx).2)
      exact Finset.mem_image.mpr ⟨⟨x.1, hxi⟩, Finset.mem_univ _, Fin.ext rfl⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun _ _ hab ↦ Fin.ext (Fin.mk.inj hab)),
      Finset.card_fin] at hcard; omega

private lemma exists_monic_irreducible_dvd {a : k[X]} (ha_nu : ¬ IsUnit a) (ha0 : a ≠ 0) :
    ∃ q : k[X], q.Monic ∧ Irreducible q ∧ q ∣ a := by
  obtain ⟨p, hpi, hpdvd⟩ := WfDvdMonoid.exists_irreducible_factor ha_nu ha0
  let q : k[X] := p * C p.leadingCoeff⁻¹
  have hu : IsUnit (C p.leadingCoeff⁻¹) :=
    isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hpi.ne_zero)).isUnit
  have hqm : q.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C,
      mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hpi.ne_zero)]
  refine ⟨q, hqm, Associated.irreducible ⟨hu.unit, rfl⟩ hpi, dvd_trans ⟨C p.leadingCoeff, ?_⟩ hpdvd⟩
  simp only [q, mul_assoc, ← C_mul,
    inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hpi.ne_zero), map_one, mul_one]

private lemma eq_of_monic_of_prime_pow_dvd_iff :
    ∀ (d : ℕ) (a b : k[X]), a.natDegree = d → a.Monic → b.Monic →
      (∀ (q : k[X]), q.Monic → Irreducible q → ∀ e : ℕ, q ^ (e + 1) ∣ a ↔ q ^ (e + 1) ∣ b) →
      a = b := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro a b hd ham hbm hiff
    by_cases ha_unit : IsUnit a
    · have hb_unit : IsUnit b := by
        by_contra hnb
        obtain ⟨q, hqm, hqi, hqdvd_b⟩ := exists_monic_irreducible_dvd hnb hbm.ne_zero
        have hqdvd_a : q ∣ a := by simpa using (hiff q hqm hqi 0).mpr (by simpa using hqdvd_b)
        exact hqi.not_isUnit (isUnit_of_dvd_unit hqdvd_a ha_unit)
      exact eq_of_monic_of_associated ham hbm ⟨ha_unit.unit⁻¹ * hb_unit.unit, by simp [← mul_assoc]⟩
    · obtain ⟨q, hqm, hqi, hqdvd_a⟩ := exists_monic_irreducible_dvd ha_unit ham.ne_zero
      have hqdvd_b : q ∣ b := by simpa using (hiff q hqm hqi 0).mp (by simpa using hqdvd_a)
      obtain ⟨a', rfl⟩ := hqdvd_a; obtain ⟨b', rfl⟩ := hqdvd_b
      have ha'm : a'.Monic := by
        have h1 : (q * a').leadingCoeff = 1 := ham.leadingCoeff
        rwa [leadingCoeff_mul, hqm.leadingCoeff, one_mul] at h1
      have hb'm : b'.Monic := by
        have h1 : (q * b').leadingCoeff = 1 := hbm.leadingCoeff
        rwa [leadingCoeff_mul, hqm.leadingCoeff, one_mul] at h1
      have ha'_deg : a'.natDegree < d := by
        rw [← hd, natDegree_mul hqm.ne_zero ha'm.ne_zero]; have hqpos := hqi.natDegree_pos; omega
      congr 1
      refine ih a'.natDegree ha'_deg a' b' rfl ha'm hb'm fun r hrm hri e ↦ ?_
      by_cases hrq : r = q
      · subst r
        have h1 : q ^ (e + 1) ∣ a' ↔ q ^ ((e + 1) + 1) ∣ q * a' := by
          nth_rw 2 [pow_succ']; rw [mul_dvd_mul_iff_left hqi.ne_zero]
        have h2 : q ^ (e + 1) ∣ b' ↔ q ^ ((e + 1) + 1) ∣ q * b' := by
          nth_rw 2 [pow_succ']; rw [mul_dvd_mul_iff_left hqi.ne_zero]
        rw [h1, h2]; exact hiff q hqm hqi (e + 1)
      · have hcop : IsCoprime (r ^ (e + 1)) q :=
          (hri.coprime_iff_not_dvd.mpr fun hdvd ↦
            hrq (eq_of_monic_of_associated hrm hqm (hri.associated_of_dvd hqi hdvd))).pow_left
        exact ⟨fun hd ↦ hcop.dvd_of_dvd_mul_left
            ((hiff r hrm hri e).mp (dvd_mul_of_dvd_right hd q)),
          fun hd ↦ hcop.dvd_of_dvd_mul_left
            ((hiff r hrm hri e).mpr (dvd_mul_of_dvd_right hd q))⟩

/-- **Uniqueness of Invariant Factors**: if two descending invariant-factor chains `P, Q`
produce conjugate rational normal forms `rationalNormalFormOfSum P hP.2.1` and
`rationalNormalFormOfSum Q hQ.2.1`, then `P = Q`. -/
theorem invariantFactors_eq_of_isConj {n : ℕ} {P Q : List k[X]}
    (hP : IsInvariantFactors P n) (hQ : IsInvariantFactors Q n)
    (h : IsConj (rationalNormalFormOfSum P hP.2.1) (rationalNormalFormOfSum Q hQ.2.1)) :
    P = Q := by
  classical
  have hcard_eq : ∀ {q : k[X]} (hqm : q.Monic) (hqi : Irreducible q) (e : ℕ),
      (Finset.univ.filter fun i : Fin P.length ↦ q ^ (e + 1) ∣ P[i]).card =
        (Finset.univ.filter fun j : Fin Q.length ↦ q ^ (e + 1) ∣ Q[j]).card :=
    fun hqm hqi e ↦
      filter_card_pow_dvd_eq hP hQ h hqm hqi e _ (fun _ ↦ Iff.rfl) _ (fun _ ↦ Iff.rfl)
  have hlen_le : ∀ {A B : List k[X]} (hA : IsInvariantFactors A n)
      (hc : ∀ {q : k[X]}, q.Monic → Irreducible q → ∀ e : ℕ,
        (Finset.univ.filter fun i : Fin A.length ↦ q ^ (e + 1) ∣ A[i]).card =
          (Finset.univ.filter fun j : Fin B.length ↦ q ^ (e + 1) ∣ B[j]).card),
      A.length ≤ B.length := by
    intro A B hA hc; by_contra hlt
    have hBL : B.length < A.length := Nat.not_le.mp hlt
    let idxA : Fin A.length := ⟨B.length, hBL⟩
    have hA_deg : 1 ≤ A[idxA].natDegree := hA.one_le_natDegree (List.getElem_mem hBL)
    have hA_mon : A[idxA].Monic := hA.monic (List.getElem_mem hBL)
    obtain ⟨q, hqm, hqi, hqdvd⟩ := exists_monic_irreducible_dvd
      (not_isUnit_of_natDegree_pos A[idxA] (by omega)) hA_mon.ne_zero
    have hltA := (downward_closed_iff_lt_card
      (fun i : Fin A.length ↦ q ^ (0 + 1) ∣ A[i])
      (fun hij hd ↦ hd.trans (hA.dvd_of_le hij)) idxA).mp (by simpa using hqdvd)
    have hleB : (Finset.univ.filter fun j : Fin B.length ↦ q ^ (0 + 1) ∣ B[j]).card ≤
        B.length := (Finset.card_filter_le _ _).trans (by simp)
    rw [hc hqm hqi 0] at hltA; exact Nat.not_lt.mpr hleB hltA
  have hlen : P.length = Q.length :=
    le_antisymm (hlen_le hP fun hqm hqi e ↦ hcard_eq hqm hqi e)
      (hlen_le hQ fun hqm hqi e ↦ (hcard_eq hqm hqi e).symm)
  refine List.ext_getElem hlen fun i hiP hiQ ↦ ?_
  refine eq_of_monic_of_prime_pow_dvd_iff P[i].natDegree P[i] Q[i] rfl
    (hP.monic (List.getElem_mem hiP)) (hQ.monic (List.getElem_mem hiQ)) fun q hqm hqi e ↦ ?_
  have hP_iff := downward_closed_iff_lt_card
    (fun idx : Fin P.length ↦ q ^ (e + 1) ∣ P[idx])
    (fun hij hd ↦ hd.trans (hP.dvd_of_le hij)) ⟨i, hiP⟩
  have hQ_iff := downward_closed_iff_lt_card
    (fun idx : Fin Q.length ↦ q ^ (e + 1) ∣ Q[idx])
    (fun hij hd ↦ hd.trans (hQ.dvd_of_le hij)) ⟨i, hiQ⟩
  rw [Fin.getElem_fin] at hP_iff hQ_iff; rw [hP_iff, hQ_iff, hcard_eq hqm hqi e]

/-- Distinct invariant-factor chains produce distinct rational normal forms. -/
theorem rationalNormalFormOfSum_injective {n : ℕ} {P Q : List k[X]}
    (hP : IsInvariantFactors P n) (hQ : IsInvariantFactors Q n)
    (h : rationalNormalFormOfSum P hP.2.1 = rationalNormalFormOfSum Q hQ.2.1) : P = Q :=
  invariantFactors_eq_of_isConj hP hQ (h ▸ IsConj.refl _)

/-- **Existence and uniqueness of the Frobenius Rational Normal Form**: every square matrix
`A : Matrix (Fin n) (Fin n) k` is conjugate under `GL (Fin n) k` to a unique matrix
`R : Matrix (Fin n) (Fin n) k` satisfying `R.IsRationalNormalForm`. -/
theorem existsUnique_isRationalNormalForm_isConj {n : ℕ} (A : Matrix (Fin n) (Fin n) k) :
    ∃! R : Matrix (Fin n) (Fin n) k, R.IsRationalNormalForm ∧ IsConj A R := by
  obtain ⟨P, hP, hconj⟩ := exists_rationalNormalForm_isConj A
  refine ⟨rationalNormalFormOfSum P hP.2.1, ⟨⟨P, hP, rfl⟩, hconj⟩, ?_⟩
  rintro R ⟨⟨Q, hQ, rfl⟩, hconjR⟩
  exact rationalNormalFormOfSum_congr
    (invariantFactors_eq_of_isConj hQ hP (hconjR.symm.trans hconj)) hQ.2.1 hP.2.1

/-- Canonical Frobenius rational normal form representative of `A : Matrix (Fin n) (Fin n) k`. -/
noncomputable def toRationalNormalForm {n : ℕ} (A : Matrix (Fin n) (Fin n) k) :
    Matrix (Fin n) (Fin n) k :=
  (existsUnique_isRationalNormalForm_isConj A).choose

theorem toRationalNormalForm_isRationalNormalForm {n : ℕ} (A : Matrix (Fin n) (Fin n) k) :
    A.toRationalNormalForm.IsRationalNormalForm :=
  ((existsUnique_isRationalNormalForm_isConj A).choose_spec.1).1

theorem isConj_toRationalNormalForm {n : ℕ} (A : Matrix (Fin n) (Fin n) k) :
    IsConj A A.toRationalNormalForm :=
  ((existsUnique_isRationalNormalForm_isConj A).choose_spec.1).2

theorem toRationalNormalForm_eq_of_isConj {n : ℕ} {A B : Matrix (Fin n) (Fin n) k}
    (h : IsConj A B) : A.toRationalNormalForm = B.toRationalNormalForm :=
  (existsUnique_isRationalNormalForm_isConj A).unique
    ⟨toRationalNormalForm_isRationalNormalForm A, isConj_toRationalNormalForm A⟩
    ⟨toRationalNormalForm_isRationalNormalForm B, h.trans (isConj_toRationalNormalForm B)⟩

theorem toRationalNormalForm_eq_iff_isConj {n : ℕ} {A B : Matrix (Fin n) (Fin n) k} :
    A.toRationalNormalForm = B.toRationalNormalForm ↔ IsConj A B :=
  ⟨fun h ↦ (isConj_toRationalNormalForm A).trans (h ▸ (isConj_toRationalNormalForm B).symm),
    toRationalNormalForm_eq_of_isConj⟩

theorem toRationalNormalForm_of_isRationalNormalForm {n : ℕ} {R : Matrix (Fin n) (Fin n) k}
    (hR : R.IsRationalNormalForm) : R.toRationalNormalForm = R :=
  ((existsUnique_isRationalNormalForm_isConj R).unique
    ⟨toRationalNormalForm_isRationalNormalForm R, isConj_toRationalNormalForm R⟩
    ⟨hR, IsConj.refl R⟩)

theorem toRationalNormalForm_rationalNormalFormOfSum {n : ℕ} {P : List k[X]}
    (hP : IsInvariantFactors P n) :
    (rationalNormalFormOfSum P hP.2.1).toRationalNormalForm =
      rationalNormalFormOfSum P hP.2.1 :=
  toRationalNormalForm_of_isRationalNormalForm (isRationalNormalForm_rationalNormalFormOfSum hP)

/-- Canonical descending list of invariant factors `P : List k[X]` of a square matrix
`A : Matrix (Fin n) (Fin n) k`. -/
noncomputable def rationalInvariantFactors {n : ℕ} (A : Matrix (Fin n) (Fin n) k) : List k[X] :=
  (exists_rationalNormalForm_isConj A).choose

theorem isInvariantFactors_rationalInvariantFactors {n : ℕ} (A : Matrix (Fin n) (Fin n) k) :
    IsInvariantFactors A.rationalInvariantFactors n :=
  (exists_rationalNormalForm_isConj A).choose_spec.choose

theorem toRationalNormalForm_eq_rationalNormalFormOfSum_rationalInvariantFactors {n : ℕ}
    (A : Matrix (Fin n) (Fin n) k) :
    A.toRationalNormalForm =
      rationalNormalFormOfSum A.rationalInvariantFactors
        (isInvariantFactors_rationalInvariantFactors A).2.1 := by
  have hP := isInvariantFactors_rationalInvariantFactors A
  have hconj : IsConj A (rationalNormalFormOfSum A.rationalInvariantFactors hP.2.1) :=
    (exists_rationalNormalForm_isConj A).choose_spec.choose_spec
  exact (existsUnique_isRationalNormalForm_isConj A).unique
    ⟨toRationalNormalForm_isRationalNormalForm A, isConj_toRationalNormalForm A⟩
    ⟨isRationalNormalForm_rationalNormalFormOfSum hP, hconj⟩

theorem rationalInvariantFactors_rationalNormalFormOfSum {n : ℕ} {P : List k[X]}
    (hP : IsInvariantFactors P n) :
    (rationalNormalFormOfSum P hP.2.1).rationalInvariantFactors = P := by
  have hQ := isInvariantFactors_rationalInvariantFactors (rationalNormalFormOfSum P hP.2.1)
  have hconj : IsConj (rationalNormalFormOfSum P hP.2.1)
      (rationalNormalFormOfSum (rationalNormalFormOfSum P hP.2.1).rationalInvariantFactors
        hQ.2.1) :=
    (exists_rationalNormalForm_isConj (rationalNormalFormOfSum P hP.2.1)).choose_spec.choose_spec
  exact invariantFactors_eq_of_isConj hQ hP hconj.symm

theorem rationalInvariantFactors_eq_of_isConj {n : ℕ} {A B : Matrix (Fin n) (Fin n) k}
    (h : IsConj A B) : A.rationalInvariantFactors = B.rationalInvariantFactors := by
  have hA := isInvariantFactors_rationalInvariantFactors A
  have hB := isInvariantFactors_rationalInvariantFactors B
  have hconjA : IsConj A (rationalNormalFormOfSum A.rationalInvariantFactors hA.2.1) :=
    (exists_rationalNormalForm_isConj A).choose_spec.choose_spec
  have hconjB : IsConj B (rationalNormalFormOfSum B.rationalInvariantFactors hB.2.1) :=
    (exists_rationalNormalForm_isConj B).choose_spec.choose_spec
  exact invariantFactors_eq_of_isConj hA hB (hconjA.symm.trans (h.trans hconjB))

theorem rationalInvariantFactors_eq_iff_isConj {n : ℕ} {A B : Matrix (Fin n) (Fin n) k} :
    A.rationalInvariantFactors = B.rationalInvariantFactors ↔ IsConj A B := by
  refine ⟨fun h ↦ ?_, rationalInvariantFactors_eq_of_isConj⟩
  rw [← toRationalNormalForm_eq_iff_isConj,
    toRationalNormalForm_eq_rationalNormalFormOfSum_rationalInvariantFactors A,
    toRationalNormalForm_eq_rationalNormalFormOfSum_rationalInvariantFactors B]
  exact rationalNormalFormOfSum_congr h
    (isInvariantFactors_rationalInvariantFactors A).2.1
    (isInvariantFactors_rationalInvariantFactors B).2.1

end FieldTheoryRNF

/-! ### Concrete rational separation witnesses on `2 × 2` matrices over `ℚ` -/

section RatWitnesses

/-- `[X - 1, X - 1]` is an invariant-factor chain of degree `2` over `ℚ`. -/
theorem isInvariantFactors_pair_X_sub_one_rat :
    IsInvariantFactors ([X - 1, X - 1] : List ℚ[X]) 2 := by
  have hm : (X - 1 : ℚ[X]).Monic := monic_X_sub_C (1 : ℚ)
  have hd : (X - 1 : ℚ[X]).natDegree = 1 := natDegree_X_sub_C (1 : ℚ)
  simp [IsInvariantFactors, hm, hd]

/-- The `2 × 2` identity matrix over `ℚ` has descending invariant factors `[X - 1, X - 1]`. -/
theorem rationalInvariantFactors_one_fin_two_rat :
    (1 : Matrix (Fin 2) (Fin 2) ℚ).rationalInvariantFactors = [X - 1, X - 1] := by
  have hP := isInvariantFactors_pair_X_sub_one_rat
  have hd : (X - 1 : ℚ[X]).natDegree = 1 := natDegree_X_sub_C (1 : ℚ)
  have h1 : rationalNormalFormOfSum ([X - 1, X - 1] : List ℚ[X]) hP.2.1 =
      (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
    ext i j
    have h0 : rationalNormalFormOfSum ([X - 1, X - 1] : List ℚ[X]) hP.2.1 i j =
        blockDiagList [⟨(X - 1 : ℚ[X]).natDegree, Matrix.companion _ (X - 1 : ℚ[X])⟩,
          ⟨(X - 1 : ℚ[X]).natDegree, Matrix.companion _ (X - 1 : ℚ[X])⟩]
          (Fin.cast (by simp [hd]) i) (Fin.cast (by simp [hd]) j) := rfl
    rw [h0, blockDiagList_cons_apply]
    fin_cases i <;> fin_cases j <;> simp [hd, blockDiagList_singleton, companion_apply]
  rw [← h1]
  exact rationalInvariantFactors_rationalNormalFormOfSum hP

/-- `[X ^ 2 - 1]` is an invariant-factor chain of degree `2` over `ℚ`. -/
theorem isInvariantFactors_singleton_X_sq_sub_one_rat :
    IsInvariantFactors ([X ^ 2 - 1] : List ℚ[X]) 2 := by
  have hm : (X ^ 2 - 1 : ℚ[X]).Monic := by
    simpa using monic_X_pow_sub_C (1 : ℚ) (n := 2) (by decide)
  have hd : (X ^ 2 - 1 : ℚ[X]).natDegree = 2 := by
    simpa using natDegree_X_pow_sub_C (R := ℚ) (n := 2) (1 : ℚ)
  simp [IsInvariantFactors, hm, hd]

/-- The `2 × 2` companion matrix of `X ^ 2 - 1` over `ℚ` has invariant factors `[X ^ 2 - 1]`. -/
theorem rationalInvariantFactors_companion_X_sq_sub_one_rat :
    (Matrix.companion 2 (X ^ 2 - 1 : ℚ[X])).rationalInvariantFactors = [X ^ 2 - 1] := by
  have hP := isInvariantFactors_singleton_X_sq_sub_one_rat
  have hd : (X ^ 2 - 1 : ℚ[X]).natDegree = 2 := by
    simpa using natDegree_X_pow_sub_C (R := ℚ) (n := 2) (1 : ℚ)
  have hcomp : rationalNormalFormOfSum ([X ^ 2 - 1] : List ℚ[X]) hP.2.1 =
      Matrix.companion 2 (X ^ 2 - 1 : ℚ[X]) := by
    rw [rationalNormalFormOfSum_singleton (X ^ 2 - 1 : ℚ[X]) hd hP.2.1]
    ext i j; simp [reindex_apply, submatrix_apply, hd]
  rw [← hcomp]
  exact rationalInvariantFactors_rationalNormalFormOfSum hP

/-- The `2 × 2` diagonal matrix `diag(1, -1)` over `ℚ` is conjugate to `companion 2 (X ^ 2 - 1)`
and therefore also has invariant factors `[X ^ 2 - 1]`. -/
theorem rationalInvariantFactors_diagonal_one_neg_one_rat :
    (Matrix.diagonal (![1, -1] : Fin 2 → ℚ)).rationalInvariantFactors = [X ^ 2 - 1] := by
  let P : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j : Fin 2 ↦
    if i = 1 ∧ j = 1 then -1 else 1
  let Pinv : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j : Fin 2 ↦
    if i = 1 ∧ j = 1 then -(1 / 2 : ℚ) else (1 / 2 : ℚ)
  let g : GL (Fin 2) ℚ :=
    { val := P, inv := Pinv
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two]; norm_num }
  have hconj : IsConj (Matrix.diagonal (![1, -1] : Fin 2 → ℚ))
      (Matrix.companion 2 (X ^ 2 - 1 : ℚ[X])) := by
    refine ⟨g, ?_⟩
    rw [SemiconjBy]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [g, P, Matrix.mul_apply, Fin.sum_univ_two, companion_apply, coeff_one]
  rw [rationalInvariantFactors_eq_of_isConj hconj]
  exact rationalInvariantFactors_companion_X_sq_sub_one_rat

/-- Over `ℚ`, the `2 × 2` identity matrix and `Matrix.companion 2 (X ^ 2 - 1)` are not
conjugate, separated by their invariant-factor lists `[X - 1, X - 1] ≠ [X ^ 2 - 1]`. -/
theorem not_isConj_one_companion_X_sq_sub_one_rat :
    ¬ IsConj (1 : Matrix (Fin 2) (Fin 2) ℚ) (Matrix.companion 2 (X ^ 2 - 1 : ℚ[X])) := by
  intro hconj
  have heq := rationalInvariantFactors_eq_of_isConj hconj
  rw [rationalInvariantFactors_one_fin_two_rat,
    rationalInvariantFactors_companion_X_sq_sub_one_rat] at heq
  have hlen := congrArg List.length heq; simp at hlen

end RatWitnesses

end Matrix

