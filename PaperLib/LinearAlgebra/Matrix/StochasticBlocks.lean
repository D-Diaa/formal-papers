module

public import PaperLib.LinearAlgebra.Matrix.Substochastic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Directed Cycles, Permutation Similarity, AM-GM Criterion, and Stochastic Block Decomposition

Reusable structural theory for permutation similarity, sigma-indexed block-diagonal stochastic
matrices, the AM-GM determinant/spectral criterion characterizing permutation matrices among
row-stochastic matrices, and the Berman–Plemmons irreducible block-diagonal decomposition of
row-stochastic matrices admitting a strictly positive left stationary vector:

1. **Directed cycle matrices**: `Matrix.directedCycle R n` on `Fin n`, its characterization as
   `(Equiv.addRight (1 : Fin n)).permMatrix R` when `[NeZero n]`, row-stochasticity,
   irreducibility, determinant `(-1) ^ (n - 1)`, characteristic polynomial `X ^ n - 1`, and exact
   order `(directedCycle R n) ^ c = 1 ↔ n ∣ c` for `0 < n`.
2. **Permutation similarity**: `Matrix.IsPermSimilar A B` (`∃ σ : Equiv.Perm ι, A.reindex σ σ = B`),
   equivalence relation laws, matrix conjugation characterizations
   `σ.permMatrix R * A * (σ.permMatrix R)⁻¹ = B` and `P * A * P⁻¹ = B`, and invariance of
   `rowStochastic`, `IsPermutationMatrix`, `IsIrreducible`, `charpoly`, `det`, `rank`, `pow`,
   `mulVec`, and `vecMul`.
3. **Sigma-indexed block-diagonal matrices**: `Matrix.sigmaBlockDiagEquiv blocks e` flattening an
   indexed square-block family along `e : (Σ k, Fin (sizes k)) ≃ Fin n`, entry evaluation lemmas,
   row-stochasticity characterization `Matrix.mem_rowStochastic_sigmaBlockDiagEquiv`, and
   characteristic polynomial factorization `Matrix.charpoly_sigmaBlockDiagEquiv`.
4. **AM-GM stochastic permutation criterion**:
   `Matrix.isPermutationMatrix_of_mem_rowStochastic_of_abs_det_eq_one` via `L * Lᵀ` positive
   semidefiniteness and `Real.geom_mean_le_arith_mean_weighted`, its complex unit-spectrum corollary
   `Matrix.isPermutationMatrix_of_mem_rowStochastic_of_forall_eigenvalue_norm_eq_one` (giving finite
   order and `L ^ (Fintype.card ι).factorial = 1`), and the irreducible directed-cycle
   classifications `Matrix.isPermSimilar_directedCycle_of_isIrreducible_of_abs_det_eq_one` and
   `Matrix.isPermSimilar_directedCycle_of_isIrreducible_of_forall_eigenvalue_norm_eq_one`.
5. **Berman–Plemmons positive-left-eigenvector block decomposition**:
   `Matrix.communicates_equivalence_of_mem_rowStochastic_of_pos_vecMul` showing that a positive
   left `1`-eigenvector turns communication into an equivalence relation with zero cross-class
   entries, and `Matrix.exists_permSimilar_sigmaBlockDiagEquiv_of_mem_rowStochastic_of_pos_vecMul`
   extracting a permutation-similar block-diagonal form of `t = L.charpoly.rootMultiplicity 1`
   irreducible row-stochastic blocks.
6. **Concrete `Fin 2` and `Fin 3` witnesses**: `Matrix.directedCycle_fin_three_witness`,
   `Matrix.finThreeBlockStochastic_witness`, and sharpness witnesses for `|det| = 1` and signs.

## Main declarations

* `Matrix.directedCycle`, `Matrix.directedCycle_def`, `Matrix.directedCycle_apply`,
  `Matrix.directedCycle_eq_permMatrix`, `Matrix.isPermutationMatrix_directedCycle`,
  `Matrix.directedCycle_mem_rowStochastic`, `Matrix.isIrreducible_directedCycle`,
  `Matrix.directedCycle_pow_eq_one_iff`, `Matrix.det_directedCycle`,
  `Matrix.charpoly_directedCycle`.
* `Matrix.IsPermSimilar`, `Matrix.isPermSimilar_def`,
  `Matrix.isPermSimilar_iff_exists_permMatrix`,
  `Matrix.isPermSimilar_iff_exists_isPermutationMatrix`,
  `Matrix.IsPermSimilar.refl`, `Matrix.IsPermSimilar.symm`, `Matrix.IsPermSimilar.trans`,
  `Matrix.IsPermSimilar.mem_rowStochastic_iff`, `Matrix.IsPermSimilar.isIrreducible_iff`,
  `Matrix.IsPermSimilar.charpoly_eq`, `Matrix.IsPermSimilar.det_eq`,
  `Matrix.IsPermSimilar.rank_eq`, `Matrix.IsPermSimilar.pow`, `Matrix.IsPermSimilar.mulVec`,
  `Matrix.IsPermSimilar.vecMul`, `Matrix.IsPermSimilar.mulVec_eq_smul_iff`.
* `Matrix.sigmaBlockDiagEquiv`, `Matrix.sigmaBlockDiagEquiv_def`,
  `Matrix.sigmaBlockDiagEquiv_apply`, `Matrix.mem_rowStochastic_sigmaBlockDiagEquiv`,
  `Matrix.charpoly_sigmaBlockDiagEquiv`.
* `Matrix.IsPermutationMatrix.pow_factorial_eq_one`,
  `Matrix.isPermutationMatrix_of_mem_rowStochastic_of_abs_det_eq_one`,
  `Matrix.isPermutationMatrix_of_mem_rowStochastic_of_forall_eigenvalue_norm_eq_one`,
  `Matrix.isPermSimilar_directedCycle_of_isIrreducible_of_abs_det_eq_one`,
  `Matrix.isPermSimilar_directedCycle_of_isIrreducible_of_forall_eigenvalue_norm_eq_one`.
* `Matrix.communicates_equivalence_of_mem_rowStochastic_of_pos_vecMul`,
  `Matrix.exists_permSimilar_sigmaBlockDiagEquiv_of_mem_rowStochastic_of_pos_vecMul`.
* Concrete witnesses: `Matrix.directedCycle_fin_three_witness`,
  `Matrix.finThreeBlockStochastic`, `Matrix.finThreeBlockStochastic_witness`,
  `Matrix.finTwoConsensus_not_isPermutationMatrix_witness`,
  `Matrix.directedCycle_fin_two_neg_det_witness`.
-/

@[expose] public section

open Polynomial
open scoped ComplexOrder Matrix

namespace Matrix

/-! ### 1. Directed cycle matrices -/

section DirectedCycle

/-- The `n × n` directed cycle matrix over `R`, with `1` at `(i, j)` whenever
`i + 1 ≡ j [MOD n]` and `0` elsewhere. -/
def directedCycle (R : Type*) [Zero R] [One R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i j : Fin n) ↦ if (i : ℕ) + 1 ≡ (j : ℕ) [MOD n] then 1 else 0

/-- Definitional expansion of `Matrix.directedCycle`. -/
theorem directedCycle_def (R : Type*) [Zero R] [One R] (n : ℕ) :
    directedCycle R n =
      Matrix.of fun (i j : Fin n) ↦ if (i : ℕ) + 1 ≡ (j : ℕ) [MOD n] then 1 else 0 := rfl

/-- Entrywise evaluation of `Matrix.directedCycle`. -/
@[simp, grind =]
theorem directedCycle_apply (R : Type*) [Zero R] [One R] {n : ℕ} (i j : Fin n) :
    directedCycle R n i j = if (i : ℕ) + 1 ≡ (j : ℕ) [MOD n] then 1 else 0 := rfl

private lemma modEq_succ_iff_add_one_eq {n : ℕ} [NeZero n] (i j : Fin n) :
    ((i : ℕ) + 1 ≡ (j : ℕ) [MOD n]) ↔ i + 1 = j := by
  rw [Nat.ModEq, Nat.mod_eq_of_lt j.isLt, Fin.ext_iff, Fin.val_add]
  have h1 : (1 : Fin n).val = 1 % n := Fin.val_one' n
  rw [h1, Nat.add_mod_mod]

/-- When `n ≠ 0`, `Matrix.directedCycle R n` coincides with the permutation matrix of
`Equiv.addRight (1 : Fin n)`. -/
theorem directedCycle_eq_permMatrix (R : Type*) [Zero R] [One R] (n : ℕ) [NeZero n] :
    directedCycle R n = (Equiv.addRight (1 : Fin n)).permMatrix R := by
  ext i j
  simp only [directedCycle_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Equiv.coe_addRight, Option.mem_def, Option.some.injEq,
    modEq_succ_iff_add_one_eq, eq_comm]

/-- For every `n : ℕ`, `Matrix.directedCycle R n` is a permutation matrix (vacuously when `n = 0`).
-/
theorem isPermutationMatrix_directedCycle (R : Type*) [Zero R] [One R] (n : ℕ) :
    IsPermutationMatrix (directedCycle R n) := by
  cases n with
  | zero => exact ⟨Equiv.refl (Fin 0), Subsingleton.elim _ _⟩
  | succ m => exact ⟨Equiv.addRight (1 : Fin (m + 1)), directedCycle_eq_permMatrix R (m + 1)⟩

/-- `Matrix.directedCycle R n` is row-stochastic over any ordered semiring `R`. -/
theorem directedCycle_mem_rowStochastic (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (n : ℕ) : directedCycle R n ∈ rowStochastic R (Fin n) := by
  cases n with
  | zero => exact ⟨fun i ↦ isEmptyElim i, funext fun i ↦ isEmptyElim i⟩
  | succ m =>
    rw [directedCycle_eq_permMatrix R (m + 1)]
    exact permMatrix_mem_rowStochastic

private lemma permMatrix_pow {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (σ : Equiv.Perm ι) (k : ℕ) : (σ.permMatrix R) ^ k = (σ ^ k).permMatrix R := by
  have h1 : permMatrixHom (R := R) σ⁻¹ = σ.permMatrix R := by
    simp only [permMatrixHom_apply, inv_inv]
  rw [← h1, ← map_pow, permMatrixHom_apply, ← inv_pow, inv_inv]

private lemma addRight_one_pow_apply {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    ((Equiv.addRight (1 : Fin n)) ^ k) i = i + Fin.ofNat n k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsucc : Fin.ofNat n k + 1 = Fin.ofNat n (k + 1) := by
      ext
      simp [Fin.val_add, Nat.add_mod_mod]
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.coe_addRight, ih]
    dsimp only
    rw [add_assoc, hsucc]

/-- `Matrix.directedCycle R n` is irreducible (vacuously for `n = 0`, and with path length
`(j - i).val + n` for `n > 0`). -/
theorem isIrreducible_directedCycle (R : Type*) [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (n : ℕ) : (directedCycle R n).IsIrreducible := by
  have hnn : ∀ i j : Fin n, 0 ≤ directedCycle R n i j := fun i j ↦ by
    simp only [directedCycle_apply]
    split_ifs <;> simp
  rw [isIrreducible_iff_forall_hasAccess hnn]
  intro i j
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨(j - i).val + n, by omega, ?_⟩
  rw [directedCycle_eq_permMatrix, permMatrix_pow, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, addRight_one_pow_apply]
  have hcast : Fin.ofNat n ((j - i).val + n) = j - i := by
    ext
    simp only [Fin.val_ofNat, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (j - i).isLt
  rw [hcast, add_sub_cancel]
  simp

/-- For `0 < n` over a nontrivial ring `R`, `(directedCycle R n) ^ c = 1` if and only if
`n ∣ c`. -/
theorem directedCycle_pow_eq_one_iff (R : Type*) [Ring R] [Nontrivial R] {n : ℕ} (hn : 0 < n)
    (c : ℕ) : (directedCycle R n) ^ c = 1 ↔ n ∣ c := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [directedCycle_eq_permMatrix, permMatrix_pow]
  constructor
  · intro h
    have h00 := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      addRight_one_pow_apply, Option.mem_def, Option.some.injEq, Matrix.one_apply_eq] at h00
    have heq : Fin.ofNat n c = 0 := by
      by_contra hne
      have h0' : (⟨0, hn⟩ : Fin n) + Fin.ofNat n c ≠ ⟨0, hn⟩ := by
        simpa using hne
      rw [ite_eq_right h0'] at h00
      exact zero_ne_one h00
    have hmod : c % n = 0 := by
      have hv := congrArg Fin.val heq
      simpa [Fin.val_ofNat] using hv
    exact Nat.dvd_of_mod_eq_zero hmod
  · rintro ⟨m, rfl⟩
    ext i j
    have hcast : Fin.ofNat n (n * m) = 0 := by
      ext
      simp
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      addRight_one_pow_apply, hcast, Option.mem_def, Option.some.injEq, Matrix.one_apply]
    simp

private lemma addRight_one_eq_finRotate (n : ℕ) [NeZero n] :
    Equiv.addRight (1 : Fin n) = finRotate n := by
  ext i
  rw [Equiv.coe_addRight, finRotate_apply]

/-- For `0 < n`, the determinant of `Matrix.directedCycle R n` is `(-1) ^ (n - 1)`. -/
theorem det_directedCycle (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n) :
    (directedCycle R n).det = (-1) ^ (n - 1) := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [directedCycle_eq_permMatrix, addRight_one_eq_finRotate, det_permutation, sign_finRotate]
  simp

/-- For `0 < n`, the characteristic polynomial of `Matrix.directedCycle R n` is `X ^ n - 1`. -/
theorem charpoly_directedCycle (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n) :
    (directedCycle R n).charpoly = X ^ n - 1 := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have h1 : directedCycle R 1 = 1 := by
      ext i j; simp [Subsingleton.elim i j, Matrix.one_apply]
    rw [h1, charpoly_one, Fintype.card_fin, pow_one, pow_one]
  have : NeZero n := ⟨hn.ne'⟩
  set A := directedCycle R n
  have hne1 : ∀ i : Fin n, i + 1 ≠ i := fun i h ↦ by
    have h1 : (1 : Fin n) = 0 := by
      have hsub := congrArg (· - i) h
      simpa using hsub
    have hval := congrArg Fin.val h1
    rw [Fin.val_one' n, Nat.mod_eq_of_lt hn2, Fin.val_zero] at hval
    omega
  have hdiag : ∀ i : Fin n, A.charmatrix i i = X := fun i ↦ by
    simp only [A, charmatrix_apply_eq, directedCycle_apply]
    split_ifs with h
    · exact absurd ((modEq_succ_iff_add_one_eq i i).mp h) (hne1 i)
    · simp
  have hoff : ∀ i j : Fin n, i ≠ j → A.charmatrix i j = if i + 1 = j then -1 else 0 :=
    fun i j hij ↦ by
      simp only [A, charmatrix_apply_ne _ _ _ hij, directedCycle_apply, modEq_succ_iff_add_one_eq]
      split_ifs <;> simp
  have hsurv : ∀ τ : Equiv.Perm (Fin n),
      (∏ i : Fin n, A.charmatrix (τ i) i) ≠ 0 → τ = 1 ∨ τ = (finRotate n)⁻¹ := by
    intro τ hprod
    have hstep : ∀ i : Fin n, τ i = i ∨ τ i + 1 = i := fun i ↦ by
      have hi : A.charmatrix (τ i) i ≠ 0 :=
        fun h0 ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ i) h0)
      by_cases heq : τ i = i
      · exact Or.inl heq
      · rw [hoff (τ i) i heq] at hi
        split_ifs at hi with h
        · exact Or.inr h
        · exact absurd rfl hi
    by_cases hfix : ∃ i₀ : Fin n, τ i₀ = i₀
    · left
      obtain ⟨i₀, hi₀⟩ := hfix
      have hsucc (k : ℕ) : Fin.ofNat n k + 1 = Fin.ofNat n (k + 1) := by
        ext; simp [Fin.val_add, Nat.add_mod_mod]
      have hwalk : ∀ k : ℕ, τ (i₀ + Fin.ofNat n k) = i₀ + Fin.ofNat n k := by
        intro k
        induction k with
        | zero => simpa using hi₀
        | succ k ih =>
          rcases hstep (i₀ + Fin.ofNat n (k + 1)) with h | h
          · exact h
          · exfalso
            have hadd : τ (i₀ + Fin.ofNat n (k + 1)) + 1 = (i₀ + Fin.ofNat n k) + 1 := by
              rw [← hsucc k] at h ⊢
              conv_rhs => rw [add_assoc]
              exact h
            have hinj : i₀ + Fin.ofNat n (k + 1) = i₀ + Fin.ofNat n k :=
              τ.injective ((add_right_cancel hadd).trans ih.symm)
            rw [← hsucc k, ← add_assoc] at hinj
            exact hne1 (i₀ + Fin.ofNat n k) hinj
      refine Equiv.Perm.ext fun i ↦ ?_
      have hi : i = i₀ + Fin.ofNat n (i - i₀).val := by
        ext; simp
      rw [hi, hwalk (i - i₀).val]
      simp
    · right
      push Not at hfix
      refine Equiv.Perm.ext fun i ↦ ?_
      have hi1 : τ i + 1 = i := (hstep i).resolve_left (hfix i)
      have hrot : finRotate n (τ i) = i := by
        change Equiv.addRight (1 : Fin n) (τ i) = i at hi1
        rwa [addRight_one_eq_finRotate] at hi1
      exact (Equiv.eq_symm_apply (finRotate n)).mpr hrot
  rw [charpoly, det_apply']
  have hsub :
      ∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign τ : ℤ) : R[X]) *
          ∏ i : Fin n, A.charmatrix (τ i) i =
        ∑ τ ∈ ({(1 : Equiv.Perm (Fin n)), (finRotate n)⁻¹} : Finset (Equiv.Perm (Fin n))),
          ((Equiv.Perm.sign τ : ℤ) : R[X]) * ∏ i : Fin n, A.charmatrix (τ i) i := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun τ _ hnot ↦ ?_).symm
    have h0 : ∏ i : Fin n, A.charmatrix (τ i) i = 0 := by
      by_contra hne
      rcases hsurv τ hne with rfl | rfl <;> simp at hnot
    rw [h0, mul_zero]
  have hne_rot : (1 : Equiv.Perm (Fin n)) ≠ (finRotate n)⁻¹ := by
    intro h
    have h0 := congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ⁻¹ 0) h
    simp only [inv_one, inv_inv, Equiv.Perm.coe_one, id_eq, ← addRight_one_eq_finRotate,
      Equiv.coe_addRight, zero_add] at h0
    exact hne1 0 (by simpa using h0.symm)
  rw [hsub, Finset.sum_pair hne_rot]
  have h1 : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin n)) : ℤ) : R[X]) *
      ∏ i : Fin n, A.charmatrix ((1 : Equiv.Perm (Fin n)) i) i = X ^ n := by
    simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one,
      id_eq, hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2 : ((Equiv.Perm.sign (finRotate n)⁻¹ : ℤ) : R[X]) *
      ∏ i : Fin n, A.charmatrix ((finRotate n)⁻¹ i) i = (-1 : R[X]) := by
    have hterm : ∀ i : Fin n, A.charmatrix ((finRotate n)⁻¹ i) i = -1 := fun i ↦ by
      have happly : (finRotate n)⁻¹ i + 1 = i := by
        change Equiv.addRight (1 : Fin n) ((finRotate n)⁻¹ i) = i
        rw [addRight_one_eq_finRotate]
        exact Equiv.apply_symm_apply (finRotate n) i
      have hne' : (finRotate n)⁻¹ i ≠ i := fun h ↦ by
        rw [h] at happly; exact hne1 i happly
      rw [hoff _ _ hne', ite_eq_left happly]
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Equiv.Perm.sign_inv, sign_finRotate]
    have hexp : n - 1 + n = 2 * (n - 1) + 1 := by omega
    push_cast
    rw [← pow_add, hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  rw [h1, h2, sub_eq_add_neg]

end DirectedCycle

/-! ### 2. Permutation similarity and structural invariants -/

section PermSimilar

/-- Two square matrices `A` and `B` on `ι` are permutation-similar if `A.reindex σ σ = B` for some
permutation `σ : Equiv.Perm ι`. -/
def IsPermSimilar {ι R : Type*} (A B : Matrix ι ι R) : Prop :=
  ∃ σ : Equiv.Perm ι, A.reindex σ σ = B

/-- Definitional expansion of `Matrix.IsPermSimilar`. -/
theorem isPermSimilar_def {ι R : Type*} (A B : Matrix ι ι R) :
    IsPermSimilar A B ↔ ∃ σ : Equiv.Perm ι, A.reindex σ σ = B := Iff.rfl

/-- Permutation similarity is reflexive. -/
theorem IsPermSimilar.refl {ι R : Type*} (A : Matrix ι ι R) : IsPermSimilar A A :=
  ⟨Equiv.refl ι, by simp⟩

/-- Permutation similarity is symmetric. -/
theorem IsPermSimilar.symm {ι R : Type*} {A B : Matrix ι ι R} (h : IsPermSimilar A B) :
    IsPermSimilar B A := by
  obtain ⟨σ, rfl⟩ := h
  exact ⟨σ.symm, by simp⟩

/-- Permutation similarity is transitive. -/
theorem IsPermSimilar.trans {ι R : Type*} {A B C : Matrix ι ι R}
    (hAB : IsPermSimilar A B) (hBC : IsPermSimilar B C) : IsPermSimilar A C := by
  obtain ⟨σ, rfl⟩ := hAB
  obtain ⟨τ, rfl⟩ := hBC
  exact ⟨σ.trans τ, by simp⟩

section PermMatrixConjugation

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]

private lemma permMatrix_mul_transpose_self [Semiring R] (σ : Equiv.Perm ι) :
    σ.permMatrix R * (σ.permMatrix R)ᵀ = 1 := by
  rw [transpose_permMatrix, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]

private lemma permMatrix_inv_eq_transpose [CommRing R] (σ : Equiv.Perm ι) :
    (σ.permMatrix R)⁻¹ = (σ.permMatrix R)ᵀ :=
  Matrix.inv_eq_right_inv (permMatrix_mul_transpose_self σ)

private lemma transpose_permMatrix_mul_permMatrix [Semiring R] (σ : Equiv.Perm ι)
    (A : Matrix ι ι R) : (σ.permMatrix R)ᵀ * A * σ.permMatrix R = A.reindex σ σ := by
  ext i j
  rw [Matrix.mul_apply, transpose_permMatrix]
  have h1 : ∀ k, (σ⁻¹.permMatrix R * A) i k = A (σ.symm i) k := fun k ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm i)]
    · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    · intro l _ hl
      simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Option.mem_def, Option.some.injEq]
      rw [ite_eq_right (fun h ↦ hl (by simpa [Equiv.Perm.inv_def] using h.symm)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]
  rw [Finset.sum_eq_single (σ.symm j)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, reindex_apply]
  · intro k _ hk
    have hne : σ k ≠ j := fun h ↦ hk ((Equiv.symm_apply_eq σ).mpr h.symm).symm
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq]
    rw [ite_eq_right (fun h ↦ hne h), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma permMatrix_mul_transpose_permMatrix [Semiring R] (σ : Equiv.Perm ι)
    (A : Matrix ι ι R) : σ.permMatrix R * A * (σ.permMatrix R)ᵀ = A.reindex σ.symm σ.symm := by
  have h := transpose_permMatrix_mul_permMatrix σ⁻¹ A
  simpa [transpose_permMatrix, Equiv.Perm.inv_def] using h

/-- Permutation similarity over a commutative ring is equivalent to conjugation
`σ.permMatrix R * A * (σ.permMatrix R)⁻¹ = B`. -/
theorem isPermSimilar_iff_exists_permMatrix [CommRing R] (A B : Matrix ι ι R) :
    IsPermSimilar A B ↔ ∃ σ : Equiv.Perm ι, σ.permMatrix R * A * (σ.permMatrix R)⁻¹ = B := by
  constructor
  · rintro ⟨σ, rfl⟩
    refine ⟨σ⁻¹, ?_⟩
    rw [permMatrix_inv_eq_transpose, permMatrix_mul_transpose_permMatrix]
    rfl
  · rintro ⟨σ, h⟩
    refine ⟨σ.symm, ?_⟩
    rwa [permMatrix_inv_eq_transpose, permMatrix_mul_transpose_permMatrix] at h

/-- Permutation similarity over a commutative ring is equivalent to conjugation `P * A * P⁻¹ = B`
by some permutation matrix `P`. -/
theorem isPermSimilar_iff_exists_isPermutationMatrix [CommRing R] (A B : Matrix ι ι R) :
    IsPermSimilar A B ↔ ∃ P : Matrix ι ι R, IsPermutationMatrix P ∧ P * A * P⁻¹ = B := by
  rw [isPermSimilar_iff_exists_permMatrix]
  constructor
  · rintro ⟨σ, h⟩; exact ⟨σ.permMatrix R, ⟨σ, rfl⟩, h⟩
  · rintro ⟨P, ⟨σ, rfl⟩, h⟩; exact ⟨σ, h⟩

end PermMatrixConjugation

section Invariants

variable {ι R : Type*}

/-- Permutation similarity preserves row-stochasticity. -/
theorem IsPermSimilar.mem_rowStochastic_iff [Fintype ι] [DecidableEq ι]
    [Semiring R] [PartialOrder R] [IsOrderedRing R] {A B : Matrix ι ι R}
    (h : IsPermSimilar A B) : A ∈ rowStochastic R ι ↔ B ∈ rowStochastic R ι := by
  obtain ⟨σ, rfl⟩ := h
  exact (reindex_mem_rowStochastic_iff (M := A) (e₁ := σ) (e₂ := σ)).symm

/-- Permutation similarity preserves `IsPermutationMatrix`. -/
theorem IsPermSimilar.isPermutationMatrix_iff [DecidableEq ι] [Zero R] [One R]
    {A B : Matrix ι ι R} (h : IsPermSimilar A B) :
    IsPermutationMatrix A ↔ IsPermutationMatrix B := by
  obtain ⟨σ, rfl⟩ := h
  have hconj : ∀ τ : Equiv.Perm ι, (τ.permMatrix R).reindex σ σ = (σ * τ * σ⁻¹).permMatrix R := by
    intro τ
    ext i j
    simp only [reindex_apply, submatrix_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Option.mem_def,
      Option.some.injEq]
    have hiff : τ (σ.symm i) = σ.symm j ↔ σ (τ (σ.symm i)) = j := by
      rw [← σ.eq_symm_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl
  constructor
  · rintro ⟨τ, rfl⟩; exact ⟨σ * τ * σ⁻¹, hconj τ⟩
  · rintro ⟨ρ, hρ⟩
    refine ⟨σ⁻¹ * ρ * σ, ?_⟩
    have h' : ((σ⁻¹ * ρ * σ).permMatrix R).reindex σ σ = ρ.permMatrix R := by
      rw [hconj]; simp [mul_assoc]
    rw [← h'] at hρ
    exact Equiv.injective (reindex σ σ) hρ

private lemma isIrreducible_reindex_of {ι κ R : Type*} [Ring R] [LinearOrder R]
    (e : ι ≃ κ) {A : Matrix ι ι R} (hA : A.IsIrreducible) : (A.reindex e e).IsIrreducible := by
  refine ⟨fun i j ↦ hA.nonneg (e.symm i) (e.symm j), fun i j ↦ ?_⟩
  let _ : Quiver ι := A.toQuiver
  let _ : Quiver κ := (A.reindex e e).toQuiver
  obtain ⟨p, hp⟩ := hA.connected (e.symm i) (e.symm j)
  have hbuild : ∀ {a b : ι} (q : Quiver.Path a b), 0 < q.length →
      ∃ q' : Quiver.Path (e a) (e b), 0 < q'.length := by
    intro a b q hq
    induction q with
    | nil => simp at hq
    | @cons b' c' q₀ edge ih =>
      have hedge : 0 < (A.reindex e e) (e b') (e c') := by simpa [reindex_apply] using edge.down
      cases q₀ with
      | nil => exact ⟨Quiver.Path.nil.cons (PLift.up hedge), Nat.one_pos⟩
      | cons _ _ =>
        obtain ⟨q', _⟩ := ih (Nat.succ_pos _)
        exact ⟨q'.cons (PLift.up hedge), Nat.succ_pos _⟩
  have hfin {x y : κ} (hx : e (e.symm i) = x) (hy : e (e.symm j) = y) :
      ∃ q' : Quiver.Path x y, 0 < q'.length := by
    subst hx; subst hy; exact hbuild p hp
  exact hfin (e.apply_symm_apply i) (e.apply_symm_apply j)

/-- Reindexing along any equivalence preserves matrix irreducibility. -/
theorem isIrreducible_reindex_iff {κ : Type*} [Ring R] [LinearOrder R]
    (e : ι ≃ κ) (A : Matrix ι ι R) :
    (A.reindex e e).IsIrreducible ↔ A.IsIrreducible := by
  refine ⟨fun hB ↦ ?_, isIrreducible_reindex_of e⟩
  have h := isIrreducible_reindex_of e.symm hB
  simpa using h

/-- Permutation similarity preserves irreducibility. -/
theorem IsPermSimilar.isIrreducible_iff [Ring R] [LinearOrder R] {A B : Matrix ι ι R}
    (h : IsPermSimilar A B) : A.IsIrreducible ↔ B.IsIrreducible := by
  obtain ⟨σ, rfl⟩ := h
  exact (isIrreducible_reindex_iff σ A).symm

/-- Permutation similarity preserves the characteristic polynomial. -/
theorem IsPermSimilar.charpoly_eq [Fintype ι] [DecidableEq ι] [CommRing R] {A B : Matrix ι ι R}
    (h : IsPermSimilar A B) : A.charpoly = B.charpoly := by
  obtain ⟨σ, rfl⟩ := h
  exact (charpoly_reindex σ A).symm

/-- Permutation similarity preserves the determinant. -/
theorem IsPermSimilar.det_eq [Fintype ι] [DecidableEq ι] [CommRing R] {A B : Matrix ι ι R}
    (h : IsPermSimilar A B) : A.det = B.det := by
  obtain ⟨σ, rfl⟩ := h
  exact (det_reindex_self σ A).symm

/-- Permutation similarity preserves matrix rank. -/
theorem IsPermSimilar.rank_eq [Fintype ι] [CommSemiring R] {A B : Matrix ι ι R}
    (h : IsPermSimilar A B) : A.rank = B.rank := by
  obtain ⟨σ, rfl⟩ := h
  exact (rank_reindex σ σ A).symm

/-- Permutation similarity is preserved by taking natural-number matrix powers. -/
theorem IsPermSimilar.pow [Fintype ι] [DecidableEq ι] [Semiring R] {A B : Matrix ι ι R}
    (h : IsPermSimilar A B) (k : ℕ) : IsPermSimilar (A ^ k) (B ^ k) := by
  obtain ⟨σ, rfl⟩ := h
  refine ⟨σ, ?_⟩
  change reindexRingEquiv R σ (A ^ k) = reindexRingEquiv R σ A ^ k
  exact map_pow (reindexRingEquiv R σ) A k

private lemma reindex_mulVec [Fintype ι] [NonUnitalNonAssocSemiring R]
    (e : ι ≃ ι) (A : Matrix ι ι R) (v : ι → R) :
    (A.reindex e e) *ᵥ v = (A *ᵥ (v ∘ e)) ∘ e.symm :=
  submatrix_mulVec_equiv A v e.symm e.symm

private lemma vecMul_reindex [Fintype ι] [NonUnitalNonAssocSemiring R]
    (e : ι ≃ ι) (A : Matrix ι ι R) (v : ι → R) :
    v ᵥ* (A.reindex e e) = ((v ∘ e) ᵥ* A) ∘ e.symm :=
  submatrix_vecMul_equiv A v e.symm e.symm

/-- Right action of permutation-similar matrices matches up to permuting vector coordinates. -/
theorem IsPermSimilar.mulVec [Fintype ι] [NonUnitalNonAssocSemiring R]
    {A B : Matrix ι ι R} (h : IsPermSimilar A B) :
    ∃ σ : Equiv.Perm ι, ∀ v : ι → R, B *ᵥ v = (A *ᵥ (v ∘ σ)) ∘ σ.symm := by
  obtain ⟨σ, rfl⟩ := h
  exact ⟨σ, fun v ↦ reindex_mulVec σ A v⟩

/-- Left action of permutation-similar matrices matches up to permuting vector coordinates. -/
theorem IsPermSimilar.vecMul [Fintype ι] [NonUnitalNonAssocSemiring R]
    {A B : Matrix ι ι R} (h : IsPermSimilar A B) :
    ∃ σ : Equiv.Perm ι, ∀ v : ι → R, v ᵥ* B = ((v ∘ σ) ᵥ* A) ∘ σ.symm := by
  obtain ⟨σ, rfl⟩ := h
  exact ⟨σ, fun v ↦ vecMul_reindex σ A v⟩

/-- Permutation similarity preserves the existence of a nonzero right eigenvector for `r`. -/
theorem IsPermSimilar.mulVec_eq_smul_iff [Fintype ι] [Semiring R]
    {A B : Matrix ι ι R} (h : IsPermSimilar A B) (r : R) :
    (∃ v : ι → R, v ≠ 0 ∧ A *ᵥ v = r • v) ↔ (∃ v : ι → R, v ≠ 0 ∧ B *ᵥ v = r • v) := by
  obtain ⟨σ, rfl⟩ := h
  constructor
  · rintro ⟨v, hv0, hAv⟩
    refine ⟨v ∘ σ.symm, fun h0 ↦ hv0 (funext fun i ↦ by simpa using congrFun h0 (σ i)), ?_⟩
    rw [reindex_mulVec]
    have hcomp : (v ∘ σ.symm) ∘ σ = v := by ext i; simp
    rw [hcomp, hAv]
    rfl
  · rintro ⟨v, hv0, hBv⟩
    refine ⟨v ∘ σ, fun h0 ↦ hv0 (funext fun i ↦ by simpa using congrFun h0 (σ.symm i)), ?_⟩
    rw [reindex_mulVec] at hBv
    ext i
    simpa using congrFun hBv (σ i)

/-- Permutation similarity preserves the existence of a strictly positive left `1`-eigenvector. -/
theorem IsPermSimilar.exists_pos_vecMul_eq [Fintype ι] [Semiring R] [LT R]
    {A B : Matrix ι ι R} (h : IsPermSimilar A B) {w : ι → R}
    (hw : ∀ i, 0 < w i) (hwA : w ᵥ* A = w) :
    ∃ w' : ι → R, (∀ i, 0 < w' i) ∧ w' ᵥ* B = w' := by
  obtain ⟨σ, rfl⟩ := h
  refine ⟨w ∘ σ.symm, fun i ↦ hw (σ.symm i), ?_⟩
  rw [vecMul_reindex]
  have hcomp : (w ∘ σ.symm) ∘ σ = w := by ext i; simp
  rw [hcomp, hwA]

end Invariants

end PermSimilar

/-! ### 3. Sigma-indexed block-diagonal matrices -/

section SigmaBlockDiag

/-- Flatten an indexed family of square blocks `blocks k` on `Fin (sizes k)` into an `n × n`
matrix via a coordinate equivalence `e : (Σ k, Fin (sizes k)) ≃ Fin n`. -/
def sigmaBlockDiagEquiv {t n : ℕ} {sizes : Fin t → ℕ} {R : Type*} [Zero R]
    (blocks : ∀ k : Fin t, Matrix (Fin (sizes k)) (Fin (sizes k)) R)
    (e : (Σ k, Fin (sizes k)) ≃ Fin n) : Matrix (Fin n) (Fin n) R :=
  (Matrix.blockDiagonal' blocks).reindex e e

/-- Definitional expansion of `Matrix.sigmaBlockDiagEquiv`. -/
theorem sigmaBlockDiagEquiv_def {t n : ℕ} {sizes : Fin t → ℕ} {R : Type*} [Zero R]
    (blocks : ∀ k : Fin t, Matrix (Fin (sizes k)) (Fin (sizes k)) R)
    (e : (Σ k, Fin (sizes k)) ≃ Fin n) :
    sigmaBlockDiagEquiv blocks e = (Matrix.blockDiagonal' blocks).reindex e e := rfl

/-- Entrywise evaluation of `Matrix.sigmaBlockDiagEquiv`. -/
@[simp]
theorem sigmaBlockDiagEquiv_apply {t n : ℕ} {sizes : Fin t → ℕ} {R : Type*} [Zero R]
    (blocks : ∀ k : Fin t, Matrix (Fin (sizes k)) (Fin (sizes k)) R)
    (e : (Σ k, Fin (sizes k)) ≃ Fin n) (p q : Fin n) :
    sigmaBlockDiagEquiv blocks e p q =
      if h : (e.symm p).1 = (e.symm q).1 then
        blocks (e.symm p).1 (e.symm p).2 (Fin.cast (congrArg sizes h.symm) (e.symm q).2)
      else 0 := by
  simp only [sigmaBlockDiagEquiv_def, reindex_apply, submatrix_apply]
  rcases h1 : e.symm p with ⟨k₁, i⟩
  rcases h2 : e.symm q with ⟨k₂, j⟩
  dsimp only
  rw [blockDiagonal'_apply]
  by_cases hk : k₁ = k₂
  · subst hk; simp
  · simp [hk]

/-- Diagonal-block entry evaluation of `Matrix.sigmaBlockDiagEquiv`. -/
theorem sigmaBlockDiagEquiv_apply_eq {t n : ℕ} {sizes : Fin t → ℕ} {R : Type*} [Zero R]
    (blocks : ∀ k : Fin t, Matrix (Fin (sizes k)) (Fin (sizes k)) R)
    (e : (Σ k, Fin (sizes k)) ≃ Fin n) (k : Fin t) (i j : Fin (sizes k)) :
    sigmaBlockDiagEquiv blocks e (e ⟨k, i⟩) (e ⟨k, j⟩) = blocks k i j := by
  rw [sigmaBlockDiagEquiv_def, reindex_apply, submatrix_apply]
  simp only [Equiv.symm_apply_apply, blockDiagonal'_apply_eq]

/-- Off-diagonal-block vanishing of `Matrix.sigmaBlockDiagEquiv`. -/
theorem sigmaBlockDiagEquiv_apply_ne {t n : ℕ} {sizes : Fin t → ℕ} {R : Type*} [Zero R]
    (blocks : ∀ k : Fin t, Matrix (Fin (sizes k)) (Fin (sizes k)) R)
    (e : (Σ k, Fin (sizes k)) ≃ Fin n) {k k' : Fin t} (h : k ≠ k')
    (i : Fin (sizes k)) (j : Fin (sizes k')) :
    sigmaBlockDiagEquiv blocks e (e ⟨k, i⟩) (e ⟨k', j⟩) = 0 := by
  simp [h]

/-- A sigma block-diagonal matrix is row-stochastic if and only if every diagonal block is
row-stochastic. -/
theorem mem_rowStochastic_sigmaBlockDiagEquiv {t n : ℕ} {sizes : Fin t → ℕ} {R : Type*}
    [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (blocks : ∀ k : Fin t, Matrix (Fin (sizes k)) (Fin (sizes k)) R)
    (e : (Σ k, Fin (sizes k)) ≃ Fin n) :
    sigmaBlockDiagEquiv blocks e ∈ rowStochastic R (Fin n) ↔
      ∀ k : Fin t, blocks k ∈ rowStochastic R (Fin (sizes k)) := by
  rw [sigmaBlockDiagEquiv_def, reindex_mem_rowStochastic_iff, mem_rowStochastic_iff_sum]
  simp_rw [mem_rowStochastic_iff_sum]
  constructor
  · rintro ⟨hnn, hsum⟩ k
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · simpa only [blockDiagonal'_apply_eq] using hnn ⟨k, i⟩ ⟨k, j⟩
    · have hrow := hsum ⟨k, i⟩
      rw [← Finset.univ_sigma_univ, Finset.sum_sigma] at hrow
      have hsingle : ∀ k' : Fin t, k' ≠ k →
          ∑ j : Fin (sizes k'), blockDiagonal' blocks ⟨k, i⟩ ⟨k', j⟩ = 0 := fun k' hk' ↦
        Finset.sum_eq_zero fun j _ ↦ blockDiagonal'_apply_ne blocks i j hk'.symm
      rw [Finset.sum_eq_single k (fun k' _ hk' ↦ hsingle k' hk')
        (fun h ↦ absurd (Finset.mem_univ k) h)] at hrow
      simpa only [blockDiagonal'_apply_eq] using hrow
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨k, i⟩ ⟨k', j⟩
      by_cases hkk' : k = k'
      · subst hkk'; simpa only [blockDiagonal'_apply_eq] using (h k).1 i j
      · rw [blockDiagonal'_apply_ne blocks i j hkk']
    · rintro ⟨k, i⟩
      rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
      have hsingle : ∀ k' : Fin t, k' ≠ k →
          ∑ j : Fin (sizes k'), blockDiagonal' blocks ⟨k, i⟩ ⟨k', j⟩ = 0 := fun k' hk' ↦
        Finset.sum_eq_zero fun j _ ↦ blockDiagonal'_apply_ne blocks i j hk'.symm
      rw [Finset.sum_eq_single k (fun k' _ hk' ↦ hsingle k' hk')
        (fun hm ↦ absurd (Finset.mem_univ k) hm)]
      simpa only [blockDiagonal'_apply_eq] using (h k).2 i

/-- The characteristic polynomial of `Matrix.sigmaBlockDiagEquiv blocks e` is the product of the
characteristic polynomials of the diagonal blocks `blocks k`. -/
theorem charpoly_sigmaBlockDiagEquiv {t n : ℕ} {sizes : Fin t → ℕ} {R : Type*} [CommRing R]
    (blocks : ∀ k : Fin t, Matrix (Fin (sizes k)) (Fin (sizes k)) R)
    (e : (Σ k, Fin (sizes k)) ≃ Fin n) :
    (sigmaBlockDiagEquiv blocks e).charpoly = ∏ k : Fin t, (blocks k).charpoly := by
  classical
  rw [sigmaBlockDiagEquiv_def, charpoly_reindex,
    (blockTriangular_blockDiagonal' blocks).charpoly]
  have hblock (k : Fin t) :
      ((blockDiagonal' blocks).toSquareBlock Sigma.fst k).charpoly = (blocks k).charpoly := by
    let ek : { p : Σ j : Fin t, Fin (sizes j) // p.1 = k } ≃ Fin (sizes k) :=
      { toFun := fun ⟨⟨_, i⟩, hk⟩ ↦ Fin.cast (congrArg sizes hk) i
        invFun := fun i ↦ ⟨⟨k, i⟩, rfl⟩
        left_inv := fun ⟨⟨k', i⟩, hk⟩ ↦ by subst hk; rfl
        right_inv := fun i ↦ rfl }
    have hre : ((blockDiagonal' blocks).toSquareBlock Sigma.fst k).reindex ek ek = blocks k := by
      ext i j
      simp [ek, toSquareBlock_def]
    rw [← hre, charpoly_reindex]
  simp_rw [hblock]
  refine Finset.prod_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
  have hempty : IsEmpty (Fin (sizes k)) := ⟨fun i ↦
    hk (Finset.mem_image.mpr ⟨⟨k, i⟩, Finset.mem_univ _, rfl⟩)⟩
  exact charpoly_isEmpty

end SigmaBlockDiag

/-! ### 4. AM-GM stochastic permutation criterion -/

section AmGmCriterion

/-- Every permutation matrix on a finite index type `ι` has order dividing `(Fintype.card ι)!`. -/
theorem IsPermutationMatrix.pow_factorial_eq_one {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] {A : Matrix ι ι R} (hA : IsPermutationMatrix A) :
    A ^ (Fintype.card ι).factorial = 1 := by
  obtain ⟨σ, rfl⟩ := hA
  have h1 : permMatrixHom (R := R) σ⁻¹ = σ.permMatrix R := by
    simp only [permMatrixHom_apply, inv_inv]
  rw [← h1, ← map_pow]
  have hdvd : orderOf σ⁻¹ ∣ (Fintype.card ι).factorial := by
    rw [← Fintype.card_perm]
    exact orderOf_dvd_card
  obtain ⟨m, hm⟩ := hdvd
  rw [hm, pow_mul, pow_orderOf_eq_one, one_pow, map_one]

/-- **AM-GM stochastic permutation criterion**: any row-stochastic real matrix `L` satisfying
`|L.det| = 1` is a permutation matrix. -/
theorem isPermutationMatrix_of_mem_rowStochastic_of_abs_det_eq_one {ι : Type*}
    [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ} (hL : L ∈ rowStochastic ℝ ι)
    (hdet : |L.det| = 1) : IsPermutationMatrix L := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨Equiv.refl ι, Subsingleton.elim _ _⟩
  | inr _ =>
    set n : ℕ := Fintype.card ι
    have hn_pos : 0 < n := Fintype.card_pos
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    set G : Matrix ι ι ℝ := L * Lᵀ
    have hG_psd : G.PosSemidef := by
      simpa only [G, conjTranspose_eq_transpose_of_trivial] using
        posSemidef_self_mul_conjTranspose L
    have hG_herm : G.IsHermitian := hG_psd.isHermitian
    set μ : ι → ℝ := hG_herm.eigenvalues
    have hμ_nn : ∀ i, 0 ≤ μ i := hG_psd.eigenvalues_nonneg
    have hdetG : G.det = 1 := by
      calc G.det = L.det * Lᵀ.det := det_mul L Lᵀ
        _ = L.det * L.det := by rw [det_transpose]
        _ = |L.det| ^ 2 := by rw [← sq, sq_abs]
        _ = 1 := by rw [hdet, one_pow]
    have hprod_μ : ∏ i : ι, μ i = 1 := by
      simpa [μ] using hG_herm.det_eq_prod_eigenvalues.symm.trans hdetG
    have htr_μ : G.trace = ∑ i : ι, μ i := by
      simpa [μ] using hG_herm.trace_eq_sum_eigenvalues
    have htraceG : G.trace = ∑ i : ι, ∑ j : ι, L i j ^ 2 := by
      simp only [G, trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]
    have hsq_le : ∀ i j : ι, L i j ^ 2 ≤ L i j := fun i j ↦ by
      have h0 : 0 ≤ L i j := nonneg_of_mem_rowStochastic hL
      have h1 : L i j ≤ 1 := le_one_of_mem_rowStochastic hL
      nlinarith
    have htrace_le : G.trace ≤ n := by
      calc G.trace = ∑ i : ι, ∑ j : ι, L i j ^ 2 := htraceG
        _ ≤ ∑ i : ι, ∑ j : ι, L i j :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hsq_le i j
        _ = ∑ _i : ι, (1 : ℝ) :=
            Finset.sum_congr rfl fun i _ ↦ sum_row_of_mem_rowStochastic hL i
        _ = n := by simp [n]
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : ι ↦ (n : ℝ)⁻¹) μ
      (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n))
      (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact mul_inv_cancel₀ hn_ne)
      (fun i _ ↦ hμ_nn i)
    have hgm : ∏ i : ι, μ i ^ ((n : ℝ)⁻¹) = 1 := by
      rw [Real.finsetProd_rpow _ _ (fun i _ ↦ hμ_nn i), hprod_μ, Real.one_rpow]
    have ham : ∑ i : ι, (n : ℝ)⁻¹ * μ i ≤ 1 := by
      rw [← Finset.mul_sum, ← htr_μ]
      calc (n : ℝ)⁻¹ * G.trace ≤ (n : ℝ)⁻¹ * n :=
            mul_le_mul_of_nonneg_left htrace_le (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ = 1 := inv_mul_cancel₀ hn_ne
    have ham_eq : ∑ i : ι, (n : ℝ)⁻¹ * μ i = 1 := le_antisymm ham (hgm ▸ hamgm)
    have htrace_eq : G.trace = n := by
      have hmul : (n : ℝ)⁻¹ * G.trace = (n : ℝ)⁻¹ * n := by
        calc (n : ℝ)⁻¹ * G.trace = (n : ℝ)⁻¹ * ∑ i : ι, μ i := by rw [htr_μ]
          _ = ∑ i : ι, (n : ℝ)⁻¹ * μ i := Finset.mul_sum _ _ _
          _ = 1 := ham_eq
          _ = (n : ℝ)⁻¹ * n := (inv_mul_cancel₀ hn_ne).symm
      exact mul_left_cancel₀ (inv_ne_zero hn_ne) hmul
    have hdiff0 : ∑ i : ι, ∑ j : ι, (L i j - L i j ^ 2) = 0 := by
      have hrow_sum : ∑ i : ι, ∑ j : ι, L i j = n := by
        calc ∑ i : ι, ∑ j : ι, L i j = ∑ _i : ι, (1 : ℝ) :=
              Finset.sum_congr rfl fun i _ ↦ sum_row_of_mem_rowStochastic hL i
          _ = n := by simp [n]
      simp only [Finset.sum_sub_distrib, ← htraceG, htrace_eq, hrow_sum, sub_self]
    have h01 : ∀ i j : ι, L i j = 0 ∨ L i j = 1 := fun i j ↦ by
      have hrow0 : ∑ k : ι, (L i k - L i k ^ 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ sub_nonneg.mpr (hsq_le a b)).mp
          hdiff0 i (Finset.mem_univ i)
      have hent : L i j - L i j ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sub_nonneg.mpr (hsq_le i b)).mp
          hrow0 j (Finset.mem_univ j)
      have hfac : L i j * (1 - L i j) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    have hrow_unique : ∀ i : ι, ∃ j : ι, L i j = 1 ∧ ∀ k, k ≠ j → L i k = 0 := fun i ↦ by
      have hex : ∃ j : ι, L i j = 1 := by
        by_contra hno
        push Not at hno
        have hall0 : ∀ j : ι, L i j = 0 := fun j ↦ (h01 i j).resolve_right (hno j)
        have hsum := sum_row_of_mem_rowStochastic hL i
        simp [hall0] at hsum
      obtain ⟨j, hj1⟩ := hex
      have hrest : ∑ k ∈ Finset.univ.erase j, L i k = 0 := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun k ↦ L i k) (Finset.mem_univ j)
        linarith [sum_row_of_mem_rowStochastic hL i]
      refine ⟨j, hj1, fun k hk ↦ (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
        nonneg_of_mem_rowStochastic hL).mp hrest k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)⟩
    choose f hf1 hf0 using hrow_unique
    have hdet_ne : L.det ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hdet
      exact zero_ne_one hdet
    have hinj : Function.Injective f := fun i₁ i₂ hfeq ↦ by
      by_contra hne
      have hrow_eq : L i₁ = L i₂ := funext fun j ↦ by
        by_cases hj : j = f i₁
        · rw [hj, hf1 i₁, hfeq, hf1 i₂]
        · rw [hf0 i₁ j hj, hf0 i₂ j (hfeq ▸ hj)]
      exact hdet_ne (det_zero_of_row_eq hne hrow_eq)
    refine ⟨Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩, ?_⟩
    ext i j
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq]
    split_ifs with hij
    · subst hij; exact hf1 i
    · exact hf0 i j (Ne.symm hij)

/-- If every complex eigenvalue of `L : Matrix ι ι ℝ` has modulus `1`, then `|L.det| = 1`. -/
theorem abs_det_eq_one_of_forall_eigenvalue_norm_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (heig : ∀ μ : ℂ, (L.map Complex.ofReal).charpoly.IsRoot μ → ‖μ‖ = 1) :
    |L.det| = 1 := by
  have hdetC : (L.det : ℂ) = (L.map Complex.ofReal).charpoly.roots.prod := by
    rw [← Matrix.det_eq_prod_roots_charpoly]
    change Complex.ofRealHom L.det = (Complex.ofRealHom.mapMatrix L).det
    exact RingHom.map_det Complex.ofRealHom L
  have hprod : ∀ s : Multiset ℂ, (∀ μ ∈ s, ‖μ‖ = 1) → ‖s.prod‖ = 1 := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      rw [Multiset.prod_cons, norm_mul, hs a (Multiset.mem_cons_self a s), one_mul]
      exact ih fun μ hμ ↦ hs μ (Multiset.mem_cons_of_mem hμ)
  have hnorm : ‖(L.map Complex.ofReal).charpoly.roots.prod‖ = 1 :=
    hprod _ fun μ hμ ↦ heig μ ((mem_roots (charpoly_monic _).ne_zero).mp hμ)
  rw [← hdetC, Complex.norm_real, Real.norm_eq_abs] at hnorm
  exact hnorm

/-- A row-stochastic real matrix all of whose complex eigenvalues lie on the unit circle is a
permutation matrix. -/
theorem isPermutationMatrix_of_mem_rowStochastic_of_forall_eigenvalue_norm_eq_one {ι : Type*}
    [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ} (hL : L ∈ rowStochastic ℝ ι)
    (heig : ∀ μ : ℂ, (L.map Complex.ofReal).charpoly.IsRoot μ → ‖μ‖ = 1) :
    IsPermutationMatrix L :=
  isPermutationMatrix_of_mem_rowStochastic_of_abs_det_eq_one hL
    (abs_det_eq_one_of_forall_eigenvalue_norm_eq_one heig)

/-- A row-stochastic real matrix whose complex eigenvalues all have modulus `1` has a positive
power equal to the identity, and in particular `L ^ (Fintype.card ι)! = 1`. -/
theorem pow_factorial_eq_one_of_mem_rowStochastic_of_forall_eigenvalue_norm_eq_one {ι : Type*}
    [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ} (hL : L ∈ rowStochastic ℝ ι)
    (heig : ∀ μ : ℂ, (L.map Complex.ofReal).charpoly.IsRoot μ → ‖μ‖ = 1) :
    (∃ m : ℕ, 1 ≤ m ∧ L ^ m = 1) ∧ L ^ (Fintype.card ι).factorial = 1 :=
  have hperm := isPermutationMatrix_of_mem_rowStochastic_of_forall_eigenvalue_norm_eq_one hL heig
  ⟨hperm.exists_pow_eq_one, hperm.pow_factorial_eq_one⟩

private theorem permMatrix_isPermSimilar_directedCycle_of_isIrreducible {n : ℕ} (hn : 0 < n)
    (τ : Equiv.Perm (Fin n)) (hirr : (τ.permMatrix ℝ).IsIrreducible) :
    IsPermSimilar (τ.permMatrix ℝ) (directedCycle ℝ n) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hreach : ∀ j : Fin n, ∃ k : ℕ, (τ ^ k) ⟨0, hn⟩ = j := fun j ↦ by
    obtain ⟨k, _, hk⟩ := hirr.hasAccess ⟨0, hn⟩ j
    rw [permMatrix_pow] at hk
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq] at hk
    refine ⟨k, ?_⟩
    by_contra hne
    rw [ite_eq_right hne] at hk
    exact lt_irrefl (0 : ℝ) hk
  have hpig : ∃ a b : Fin (n + 1), a < b ∧ (τ ^ a.val) ⟨0, hn⟩ = (τ ^ b.val) ⟨0, hn⟩ := by
    by_contra hno
    push Not at hno
    have hinj : Function.Injective (fun k : Fin (n + 1) ↦ (τ ^ k.val) ⟨0, hn⟩) := by
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hno a b hlt hab
      · exact hno b a hlt hab.symm
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hle
    omega
  obtain ⟨a, b, hab, heq⟩ := hpig
  set d : ℕ := b.val - a.val
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hab
  have hd_le : d ≤ n := by have := b.isLt; omega
  have hτd : (τ ^ d) ⟨0, hn⟩ = ⟨0, hn⟩ := by
    have hadd : (τ ^ a.val) ((τ ^ d) ⟨0, hn⟩) = (τ ^ a.val) ⟨0, hn⟩ := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, show a.val + d = b.val by omega]
      exact heq.symm
    exact (τ ^ a.val).injective hadd
  have hmod_orb : ∀ k : ℕ, (τ ^ k) ⟨0, hn⟩ = (τ ^ (k % d)) ⟨0, hn⟩ := fun k ↦ by
    induction k using Nat.strong_induction_on with | ind k ih =>
    by_cases hlt : k < d
    · rw [Nat.mod_eq_of_lt hlt]
    · have hkge : d ≤ k := not_lt.mp hlt
      have hsub : k - d < k := Nat.sub_lt (lt_of_lt_of_le hd_pos hkge) hd_pos
      have hk_eq : (τ ^ k) ⟨0, hn⟩ = (τ ^ (k - d)) ⟨0, hn⟩ := by
        conv_lhs => rw [show k = (k - d) + d by omega]
        rw [pow_add, Equiv.Perm.mul_apply, hτd]
      rw [hk_eq, ih (k - d) hsub, Nat.mod_eq_sub_mod hkge]
  have hf_surj : Function.Surjective (fun m : Fin d ↦ (τ ^ m.val) ⟨0, hn⟩) := fun j ↦ by
    obtain ⟨k, hk⟩ := hreach j
    refine ⟨⟨k % d, Nat.mod_lt k hd_pos⟩, ?_⟩
    change (τ ^ (k % d)) ⟨0, hn⟩ = j
    rw [← hmod_orb k, hk]
  have hn_le_d : n ≤ d := by
    have hle := Fintype.card_le_of_surjective (fun m : Fin d ↦ (τ ^ m.val) ⟨0, hn⟩) hf_surj
    simpa only [Fintype.card_fin] using hle
  have hd_eq : d = n := le_antisymm hd_le hn_le_d
  have hτn : (τ ^ n) ⟨0, hn⟩ = ⟨0, hn⟩ :=
    (congrArg (fun k ↦ (τ ^ k) ⟨0, hn⟩) hd_eq.symm).trans hτd
  let g : Fin n → Fin n := fun m ↦ (τ ^ m.val) ⟨0, hn⟩
  have hg_surj : Function.Surjective g := fun j ↦ by
    obtain ⟨m, hm⟩ := hf_surj j
    exact ⟨⟨m.val, hd_eq ▸ m.isLt⟩, hm⟩
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr hg_surj, hg_surj⟩
  have hg_succ : ∀ m : Fin n, σ (m + 1) = τ (σ m) := fun m ↦ by
    change g (m + 1) = τ (g m)
    by_cases hm : m.val + 1 < n
    · have hval : (m + 1).val = m.val + 1 := by
        rw [Fin.val_add, Fin.val_one' n, Nat.add_mod_mod, Nat.mod_eq_of_lt hm]
      simp only [g, hval, pow_succ', Equiv.Perm.mul_apply]
    · have hm_eq : m.val + 1 = n := by have := m.isLt; omega
      have hm0 : m + 1 = 0 := Fin.ext (by
        rw [Fin.val_add, Fin.val_one' n, Nat.add_mod_mod, hm_eq, Nat.mod_self, Fin.val_zero])
      rw [hm0]
      change g 0 = τ (g m)
      have hpow_n : τ (g m) = (τ ^ n) ⟨0, hn⟩ := by
        simp only [g, ← Equiv.Perm.mul_apply, ← pow_succ', hm_eq]
      rw [hpow_n, hτn]
      simp [g]
  refine ⟨σ.symm, ?_⟩
  rw [directedCycle_eq_permMatrix]
  ext i j
  simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.coe_addRight, Option.mem_def,
    Option.some.injEq]
  have hiff : τ (σ i) = σ j ↔ i + 1 = j := by
    rw [← hg_succ i]
    exact σ.injective.eq_iff
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

/-- Any irreducible row-stochastic real matrix `L` with `|L.det| = 1` is permutation-similar to
`Matrix.directedCycle ℝ n`. -/
theorem isPermSimilar_directedCycle_of_isIrreducible_of_abs_det_eq_one {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L ∈ rowStochastic ℝ (Fin n)) (hirr : L.IsIrreducible)
    (hdet : |L.det| = 1) : IsPermSimilar L (directedCycle ℝ n) := by
  cases n with
  | zero => exact ⟨Equiv.refl (Fin 0), Subsingleton.elim _ _⟩
  | succ m =>
    obtain ⟨τ, rfl⟩ := isPermutationMatrix_of_mem_rowStochastic_of_abs_det_eq_one hL hdet
    exact permMatrix_isPermSimilar_directedCycle_of_isIrreducible (Nat.succ_pos m) τ hirr

/-- Any irreducible row-stochastic real matrix `L` all of whose complex eigenvalues have modulus `1`
is permutation-similar to `Matrix.directedCycle ℝ n`. -/
theorem isPermSimilar_directedCycle_of_isIrreducible_of_forall_eigenvalue_norm_eq_one {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L ∈ rowStochastic ℝ (Fin n)) (hirr : L.IsIrreducible)
    (heig : ∀ μ : ℂ, (L.map Complex.ofReal).charpoly.IsRoot μ → ‖μ‖ = 1) :
    IsPermSimilar L (directedCycle ℝ n) :=
  isPermSimilar_directedCycle_of_isIrreducible_of_abs_det_eq_one hL hirr
    (abs_det_eq_one_of_forall_eigenvalue_norm_eq_one heig)

end AmGmCriterion

/-! ### 5. Berman–Plemmons positive-left-eigenvector block decomposition -/

section BermanPlemmons

/-- **Berman–Plemmons reachability dichotomy**: if a row-stochastic matrix `L` admits a strictly
positive left `1`-eigenvector `w`, then every state accesses itself, every positive entry
`L i j > 0` admits a return path `HasAccess L j i`, `Communicates L` is an equivalence relation,
and `L i j = 0` whenever `i` and `j` do not communicate. -/
theorem communicates_equivalence_of_mem_rowStochastic_of_pos_vecMul {ι : Type*}
    [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ} (hL : L ∈ rowStochastic ℝ ι)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hwL : w ᵥ* L = w) :
    (∀ i, HasAccess L i i) ∧
      (∀ i j, 0 < L i j → HasAccess L j i) ∧
      Equivalence (Communicates L) ∧
      (∀ i j, ¬ Communicates L i j → L i j = 0) := by
  classical
  have hnn : ∀ i j, 0 ≤ L i j := fun i j ↦ nonneg_of_mem_rowStochastic hL
  have hret : ∀ i j, 0 < L i j → HasAccess L j i := by
    intro i j hij
    let S : Finset ι := Finset.univ.filter fun k ↦ k = j ∨ HasAccess L j k
    have hjS : j ∈ S := by simp [S]
    have hclosed : ∀ x ∈ S, ∀ y ∉ S, L x y = 0 := fun x hx y hy ↦ by
      by_contra hne
      have hpos : 0 < L x y := lt_of_le_of_ne (hnn x y) (Ne.symm hne)
      have hjx : HasAccess L j y := by
        rcases (by simpa [S] using hx : x = j ∨ HasAccess L j x) with rfl | hacc
        · exact hasAccess_of_pos hpos
        · exact hacc.trans hnn (hasAccess_of_pos hpos)
      exact hy (by simp [S, hjx])
    have hrowS : ∀ x ∈ S, ∑ k ∈ S, L x k = 1 := fun x hx ↦ by
      rw [← sum_row_of_mem_rowStochastic hL x]
      exact Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ hclosed x hx y hy
    have hsum_w : ∑ k ∈ S, w k = ∑ x : ι, w x * ∑ k ∈ S, L x k := by
      calc ∑ k ∈ S, w k = ∑ k ∈ S, (w ᵥ* L) k :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hwL]
        _ = ∑ k ∈ S, ∑ x : ι, w x * L x k := by simp [vecMul, dotProduct]
        _ = ∑ x : ι, ∑ k ∈ S, w x * L x k := Finset.sum_comm
        _ = ∑ x : ι, w x * ∑ k ∈ S, L x k :=
            Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι) (· ∈ S)
      (fun x ↦ w x * ∑ k ∈ S, L x k)
    have hS_part : ∑ x ∈ Finset.univ.filter (· ∈ S), w x * ∑ k ∈ S, L x k = ∑ x ∈ S, w x := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [hrowS x hx, mul_one]
    rw [hS_part, ← hsum_w] at hsplit
    have hcompl0 : ∑ x ∈ Finset.univ.filter (fun x ↦ x ∉ S), w x * ∑ k ∈ S, L x k = 0 := by
      linarith
    have hiS : i ∈ S := by
      by_contra hi_not
      have hterm : w i * ∑ k ∈ S, L i k = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ mul_nonneg (hw x).le
          (Finset.sum_nonneg fun k _ ↦ hnn x k)).mp hcompl0 i
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_not⟩)
      have hsum_i : ∑ k ∈ S, L i k = 0 := (mul_eq_zero.mp hterm).resolve_left (hw i).ne'
      have hij0 : L i j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn i k).mp hsum_i j hjS
      exact hij.ne' hij0
    rcases (by simpa [S] using hiS : i = j ∨ HasAccess L j i) with rfl | hji
    · exact hasAccess_of_pos hij
    · exact hji
  have hself : ∀ i, HasAccess L i i := fun i ↦ by
    have hex : ∃ j, 0 < L i j := by
      by_contra hno
      push Not at hno
      have hall0 : ∀ j, L i j = 0 := fun j ↦ le_antisymm (hno j) (hnn i j)
      have hsum := sum_row_of_mem_rowStochastic hL i
      simp [hall0] at hsum
    obtain ⟨j, hij⟩ := hex
    exact (hasAccess_of_pos hij).trans hnn (hret i j hij)
  have hequiv : Equivalence (Communicates L) :=
    ⟨fun i ↦ ⟨hself i, hself i⟩, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans hnn h2⟩
  have hzero : ∀ i j, ¬ Communicates L i j → L i j = 0 := fun i j hnot ↦ by
    refine le_antisymm ?_ (hnn i j)
    by_contra! hpos
    exact hnot ⟨hasAccess_of_pos hpos, hret i j hpos⟩
  exact ⟨hself, hret, hequiv, hzero⟩

private theorem rootMultiplicity_finset_prod {R ι : Type*} [CommRing R] [IsDomain R]
    (s : Finset ι) (f : ι → R[X]) (a : R) (hf : ∀ k ∈ s, f k ≠ 0) :
    (∏ k ∈ s, f k).rootMultiplicity a = ∑ k ∈ s, (f k).rootMultiplicity a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have hfk : f k ≠ 0 := hf k (Finset.mem_insert_self k s)
    have hprod_ne : ∏ j ∈ s, f j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hk, Finset.sum_insert hk,
      rootMultiplicity_mul (mul_ne_zero hfk hprod_ne),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

/-- **Berman–Plemmons block decomposition**: every row-stochastic real matrix `L` admitting a
strictly positive left `1`-eigenvector is permutation-similar to a block-diagonal matrix
`Matrix.sigmaBlockDiagEquiv blocks e` of `t = L.charpoly.rootMultiplicity 1` nonempty irreducible
row-stochastic diagonal blocks. -/
theorem exists_permSimilar_sigmaBlockDiagEquiv_of_mem_rowStochastic_of_pos_vecMul {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L ∈ rowStochastic ℝ (Fin n))
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (hwL : w ᵥ* L = w) :
    ∃ (t : ℕ) (sizes : Fin t → ℕ)
      (blocks : ∀ k : Fin t, Matrix (Fin (sizes k)) (Fin (sizes k)) ℝ)
      (e : (Σ k, Fin (sizes k)) ≃ Fin n),
      (∀ k, 1 ≤ sizes k) ∧ (∑ k, sizes k = n) ∧
      (∀ k, blocks k ∈ rowStochastic ℝ (Fin (sizes k)) ∧ (blocks k).IsIrreducible) ∧
      IsPermSimilar L (sigmaBlockDiagEquiv blocks e) ∧
      t = L.charpoly.rootMultiplicity 1 := by
  classical
  obtain ⟨_, _, hequiv, hzero⟩ :=
    communicates_equivalence_of_mem_rowStochastic_of_pos_vecMul hL hw hwL
  let s : Setoid (Fin n) := ⟨Communicates L, hequiv⟩
  let Q := Quotient s
  let t : ℕ := Fintype.card Q
  let qEquiv : Fin t ≃ Q := (Fintype.equivFin Q).symm
  let g : Fin n → Fin t := fun i ↦ qEquiv.symm (Quotient.mk s i)
  let sizes : Fin t → ℕ := fun k ↦ Fintype.card { i : Fin n // g i = k }
  let ek : ∀ k : Fin t, { i : Fin n // g i = k } ≃ Fin (sizes k) :=
    fun k ↦ Fintype.equivFin { i : Fin n // g i = k }
  let e0 : (Σ k : Fin t, Fin (sizes k)) ≃ Fin n :=
    (Equiv.sigmaCongrRight fun k ↦ (ek k).symm).trans (Equiv.sigmaFiberEquiv g)
  have hsum : ∑ k : Fin t, sizes k = n := by
    rw [← Fintype.card_fin n, ← Fintype.card_congr e0, Fintype.card_sigma]
    simp only [Fintype.card_fin]
  have hsizes : ∀ k : Fin t, 1 ≤ sizes k := fun k ↦ by
    obtain ⟨i, hi⟩ := Quotient.mk_surjective (qEquiv k)
    have hgi : g i = k := by simp [g, hi]
    exact Fintype.card_pos_iff.mpr ⟨⟨i, hgi⟩⟩
  let e : (Σ k : Fin t, Fin (sizes k)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  let blocks : ∀ k : Fin t, Matrix (Fin (sizes k)) (Fin (sizes k)) ℝ :=
    fun k ↦ Matrix.of fun a b ↦ L (e0 ⟨k, a⟩) (e0 ⟨k, b⟩)
  have he0_eq (k : Fin t) (a : Fin (sizes k)) : g (e0 ⟨k, a⟩) = k :=
    ((ek k).symm a).2
  have hcomm_iff (p q : Fin n) : Communicates L p q ↔ g p = g q := by
    have hq : Quotient.mk s p = Quotient.mk s q ↔ Communicates L p q := Quotient.eq
    simp only [g, Equiv.apply_eq_iff_eq]
    exact hq.symm
  have hL_eq : L = sigmaBlockDiagEquiv blocks e0 := by
    ext p q
    obtain ⟨⟨k₁, a₁⟩, rfl⟩ := e0.surjective p
    obtain ⟨⟨k₂, a₂⟩, rfl⟩ := e0.surjective q
    by_cases hk : k₁ = k₂
    · subst hk
      rw [sigmaBlockDiagEquiv_apply_eq]
      rfl
    · rw [sigmaBlockDiagEquiv_apply_ne blocks e0 hk]
      refine hzero _ _ ?_
      rw [hcomm_iff, he0_eq k₁ a₁, he0_eq k₂ a₂]
      exact hk
  have hperm : IsPermSimilar L (sigmaBlockDiagEquiv blocks e) := by
    refine ⟨e0.symm.trans e, ?_⟩
    rw [hL_eq, sigmaBlockDiagEquiv_def, sigmaBlockDiagEquiv_def]
    ext p q
    simp [reindex_apply, submatrix_apply]
  have hblocks : ∀ k : Fin t, blocks k ∈ rowStochastic ℝ (Fin (sizes k)) ∧
      (blocks k).IsIrreducible := fun k ↦ by
    have hsto_all : sigmaBlockDiagEquiv blocks e0 ∈ rowStochastic ℝ (Fin n) := hL_eq ▸ hL
    have hsto_k : blocks k ∈ rowStochastic ℝ (Fin (sizes k)) :=
      (mem_rowStochastic_sigmaBlockDiagEquiv blocks e0).mp hsto_all k
    have hCk : IsCommunicatingClass L { i : Fin n | g i = k } := by
      refine ⟨⟨e0 ⟨k, ⟨0, hsizes k⟩⟩, he0_eq k _⟩, fun i hi j hj ↦ ?_, fun i hi m hm hcomm ↦ ?_⟩
      · exact (hcomm_iff i j).mpr (hi.trans hj.symm)
      · exact hm (hi.symm.trans ((hcomm_iff i m).mp hcomm)).symm
    have hsub_irr := isIrreducible_submatrixClass (fun _ _ ↦ nonneg_of_mem_rowStochastic hL) hCk
    have hre_k : (submatrixClass L { i : Fin n | g i = k }).reindex (ek k) (ek k) = blocks k := by
      ext a b
      simp [blocks, submatrixClass_apply, reindex_apply, e0]
    have hirr_k : (blocks k).IsIrreducible := by
      rw [← hre_k]
      exact (isIrreducible_reindex_iff (ek k) _).mpr hsub_irr
    exact ⟨hsto_k, hirr_k⟩
  have ht_eq : t = L.charpoly.rootMultiplicity 1 := by
    rw [hperm.charpoly_eq, charpoly_sigmaBlockDiagEquiv]
    rw [rootMultiplicity_finset_prod Finset.univ (fun k ↦ (blocks k).charpoly) 1
      (fun k _ ↦ (charpoly_monic _).ne_zero)]
    have hmult (k : Fin t) : (blocks k).charpoly.rootMultiplicity 1 = 1 := by
      have _ : Nonempty (Fin (sizes k)) := ⟨⟨0, hsizes k⟩⟩
      refine (hblocks k).2.rootMultiplicity_charpoly_eq_one (v := fun _ ↦ (1 : ℝ))
        (fun _ ↦ zero_lt_one) ?_
      have h1 := one_vecMul_of_mem_rowStochastic (hblocks k).1
      ext i
      exact (congrFun h1 i).trans (by simp)
    simp [hmult]
  exact ⟨t, sizes, blocks, e, hsizes, hsum, hblocks, hperm, ht_eq⟩

end BermanPlemmons

/-! ### 6. Concrete witnesses -/

section Witnesses

/-- Concrete `Fin 3` witness: `Matrix.directedCycle ℝ 3` is an irreducible row-stochastic
permutation matrix with determinant `1`, characteristic polynomial `X ^ 3 - 1`, and
`(directedCycle ℝ 3) ^ c = 1 ↔ 3 ∣ c`. -/
theorem directedCycle_fin_three_witness :
    directedCycle ℝ 3 ∈ rowStochastic ℝ (Fin 3) ∧
      (directedCycle ℝ 3).IsIrreducible ∧
      IsPermutationMatrix (directedCycle ℝ 3) ∧
      (directedCycle ℝ 3).det = 1 ∧
      (directedCycle ℝ 3).charpoly = X ^ 3 - 1 ∧
      ∀ c : ℕ, (directedCycle ℝ 3) ^ c = 1 ↔ 3 ∣ c :=
  ⟨directedCycle_mem_rowStochastic ℝ 3,
    isIrreducible_directedCycle ℝ 3,
    isPermutationMatrix_directedCycle ℝ 3,
    by simpa using det_directedCycle ℝ (n := 3) (by decide),
    charpoly_directedCycle ℝ (n := 3) (by decide),
    directedCycle_pow_eq_one_iff ℝ (n := 3) (by decide)⟩

/-- Concrete reducible `Fin 3` block-stochastic matrix `(1) ⊕ [[1/2, 1/2], [1/2, 1/2]]`. -/
noncomputable def finThreeBlockStochastic : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 0 else 1 / 2)

/-- Witness for `Matrix.finThreeBlockStochastic`: it is row-stochastic and reducible with Perron
root `1`, positive left `1`-eigenvector `(1, 1, 1)`, characteristic polynomial `(X - 1) ^ 2 * X`,
and multiplicity `2` at eigenvalue `1`. -/
theorem finThreeBlockStochastic_witness :
    finThreeBlockStochastic ∈ rowStochastic ℝ (Fin 3) ∧
      ¬ finThreeBlockStochastic.IsIrreducible ∧
      perronRoot finThreeBlockStochastic = 1 ∧
      ((fun _ : Fin 3 ↦ (1 : ℝ)) ᵥ* finThreeBlockStochastic = fun _ ↦ 1) ∧
      finThreeBlockStochastic.charpoly = (X - 1) ^ 2 * X ∧
      finThreeBlockStochastic.charpoly.rootMultiplicity 1 = 2 := by
  have hsto : finThreeBlockStochastic ∈ rowStochastic ℝ (Fin 3) :=
    mem_rowStochastic_iff_sum.mpr
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [finThreeBlockStochastic],
       fun i ↦ by fin_cases i <;> norm_num [finThreeBlockStochastic, Fin.sum_univ_three]⟩
  have hnirr : ¬ finThreeBlockStochastic.IsIrreducible := fun hirr ↦ by
    obtain ⟨k, _, hk⟩ := hirr.hasAccess 0 1
    have hrow0 : ∀ m : ℕ, ∀ j : Fin 3, j ≠ 0 → (finThreeBlockStochastic ^ m) 0 j = 0 := by
      intro m
      induction m with
      | zero => intro j hj; simp [hj.symm]
      | succ m ih =>
        intro j hj
        rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, ih 1 (by decide), ih 2 (by decide)]
        norm_num [finThreeBlockStochastic, hj]
    exact hk.ne' (hrow0 k 1 (by decide))
  have hvec : (fun _ : Fin 3 ↦ (1 : ℝ)) ᵥ* finThreeBlockStochastic = fun _ ↦ 1 := by
    ext j
    fin_cases j <;> norm_num [finThreeBlockStochastic, vecMul, dotProduct, Fin.sum_univ_three]
  let sizes : Fin 2 → ℕ
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
  let blocks : ∀ k : Fin 2, Matrix (Fin (sizes k)) (Fin (sizes k)) ℝ
    | ⟨0, _⟩ => (1 : Matrix (Fin 1) (Fin 1) ℝ)
    | ⟨1, _⟩ => completeConsensus (Fin 2)
  let e : (Σ k : Fin 2, Fin (sizes k)) ≃ Fin 3 :=
    { toFun := fun
        | ⟨⟨0, _⟩, _⟩ => 0
        | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => 1
        | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => 2
      invFun := fun
        | ⟨0, _⟩ => ⟨0, 0⟩
        | ⟨1, _⟩ => ⟨1, 0⟩
        | ⟨2, _⟩ => ⟨1, 1⟩
      left_inv := by
        rintro ⟨k, a⟩
        fin_cases k
        · fin_cases a; rfl
        · fin_cases a <;> rfl
      right_inv := by
        intro i
        fin_cases i <;> rfl }
  have heq : finThreeBlockStochastic = sigmaBlockDiagEquiv blocks e := by
    have h00 : e ⟨0, 0⟩ = 0 := rfl
    have h10 : e ⟨1, 0⟩ = 1 := rfl
    have h11 : e ⟨1, 1⟩ = 2 := rfl
    ext i j
    fin_cases i <;> fin_cases j
    · change finThreeBlockStochastic (e ⟨0, 0⟩) (e ⟨0, 0⟩) =
        sigmaBlockDiagEquiv blocks e (e ⟨0, 0⟩) (e ⟨0, 0⟩)
      rw [sigmaBlockDiagEquiv_apply_eq, h00]; norm_num [finThreeBlockStochastic, blocks]
    · change finThreeBlockStochastic (e ⟨0, 0⟩) (e ⟨1, 0⟩) =
        sigmaBlockDiagEquiv blocks e (e ⟨0, 0⟩) (e ⟨1, 0⟩)
      rw [sigmaBlockDiagEquiv_apply_ne blocks e (by decide), h00, h10]
      norm_num [finThreeBlockStochastic]
    · change finThreeBlockStochastic (e ⟨0, 0⟩) (e ⟨1, 1⟩) =
        sigmaBlockDiagEquiv blocks e (e ⟨0, 0⟩) (e ⟨1, 1⟩)
      rw [sigmaBlockDiagEquiv_apply_ne blocks e (by decide), h00, h11]
      norm_num [finThreeBlockStochastic]
    · change finThreeBlockStochastic (e ⟨1, 0⟩) (e ⟨0, 0⟩) =
        sigmaBlockDiagEquiv blocks e (e ⟨1, 0⟩) (e ⟨0, 0⟩)
      rw [sigmaBlockDiagEquiv_apply_ne blocks e (by decide), h10, h00]
      norm_num [finThreeBlockStochastic]
    · change finThreeBlockStochastic (e ⟨1, 0⟩) (e ⟨1, 0⟩) =
        sigmaBlockDiagEquiv blocks e (e ⟨1, 0⟩) (e ⟨1, 0⟩)
      rw [sigmaBlockDiagEquiv_apply_eq, h10]; norm_num [finThreeBlockStochastic, blocks]
    · change finThreeBlockStochastic (e ⟨1, 0⟩) (e ⟨1, 1⟩) =
        sigmaBlockDiagEquiv blocks e (e ⟨1, 0⟩) (e ⟨1, 1⟩)
      rw [sigmaBlockDiagEquiv_apply_eq, h10, h11]; norm_num [finThreeBlockStochastic, blocks]
    · change finThreeBlockStochastic (e ⟨1, 1⟩) (e ⟨0, 0⟩) =
        sigmaBlockDiagEquiv blocks e (e ⟨1, 1⟩) (e ⟨0, 0⟩)
      rw [sigmaBlockDiagEquiv_apply_ne blocks e (by decide), h11, h00]
      norm_num [finThreeBlockStochastic]
    · change finThreeBlockStochastic (e ⟨1, 1⟩) (e ⟨1, 0⟩) =
        sigmaBlockDiagEquiv blocks e (e ⟨1, 1⟩) (e ⟨1, 0⟩)
      rw [sigmaBlockDiagEquiv_apply_eq, h11, h10]; norm_num [finThreeBlockStochastic, blocks]
    · change finThreeBlockStochastic (e ⟨1, 1⟩) (e ⟨1, 1⟩) =
        sigmaBlockDiagEquiv blocks e (e ⟨1, 1⟩) (e ⟨1, 1⟩)
      rw [sigmaBlockDiagEquiv_apply_eq, h11]; norm_num [finThreeBlockStochastic, blocks]
  have hchar : finThreeBlockStochastic.charpoly = (X - 1) ^ 2 * X := by
    rw [heq, charpoly_sigmaBlockDiagEquiv, Fin.prod_univ_two]
    have hc0 : (blocks 0).charpoly = X - 1 := by
      change (1 : Matrix (Fin 1) (Fin 1) ℝ).charpoly = X - 1
      simp [charpoly_one]
    have hc1 : (blocks 1).charpoly = (X - 1) * X := by
      change (completeConsensus (Fin 2)).charpoly = (X - 1) * X
      simpa using charpoly_completeConsensus (ι := Fin 2)
    rw [hc0, hc1]
    ring
  have hmult : finThreeBlockStochastic.charpoly.rootMultiplicity 1 = 2 := by
    have hsq_eq : (X - 1 : ℝ[X]) = X - C (1 : ℝ) := by simp
    have hne : ((X - 1 : ℝ[X]) ^ 2 * X) ≠ 0 := by
      rw [hsq_eq]
      exact mul_ne_zero (pow_ne_zero 2 (X_sub_C_ne_zero 1)) X_ne_zero
    rw [hchar, rootMultiplicity_mul hne]
    have hX1 : (X : ℝ[X]).rootMultiplicity 1 = 0 :=
      rootMultiplicity_eq_zero (by simp : (X : ℝ[X]).eval 1 ≠ 0)
    have hsq : ((X - 1 : ℝ[X]) ^ 2).rootMultiplicity 1 = 2 := by
      rw [hsq_eq]
      exact rootMultiplicity_X_sub_C_pow (a := (1 : ℝ)) (n := 2)
    rw [hsq, hX1]
  exact ⟨hsto, hnirr, perronRoot_eq_one_of_mem_rowStochastic hsto, hvec, hchar, hmult⟩

/-- Sharpness witness for `|L.det| = 1`: `completeConsensus (Fin 2)` is irreducible and
row-stochastic with `det = 0`, and fails to be a permutation matrix. -/
theorem finTwoConsensus_not_isPermutationMatrix_witness :
    completeConsensus (Fin 2) ∈ rowStochastic ℝ (Fin 2) ∧
      (completeConsensus (Fin 2)).IsIrreducible ∧
      (completeConsensus (Fin 2)).det = 0 ∧
      ¬ IsPermutationMatrix (completeConsensus (Fin 2)) := by
  have hsto : completeConsensus (Fin 2) ∈ rowStochastic ℝ (Fin 2) :=
    completeConsensus_mem_rowStochastic
  have hirr : (completeConsensus (Fin 2)).IsIrreducible :=
    (isIrreducible_iff_forall_hasAccess hsto.1).mpr fun i j ↦ ⟨1, le_rfl, by norm_num⟩
  have hdet : (completeConsensus (Fin 2)).det = 0 := by
    rw [Matrix.det_fin_two]
    norm_num
  have hnp : ¬ IsPermutationMatrix (completeConsensus (Fin 2)) := by
    rw [isPermutationMatrix_iff_unique_one]
    rintro ⟨hrow, _⟩
    obtain ⟨j, hj, _⟩ := hrow 0
    fin_cases j <;> norm_num at hj
  exact ⟨hsto, hirr, hdet, hnp⟩

/-- Sign-sharpness witness on `Fin 2`: `Matrix.directedCycle ℝ 2` has determinant `-1`
(`|det| = 1`), is an irreducible row-stochastic permutation matrix, and satisfies
`A ^ c = 1 ↔ 2 ∣ c`. -/
theorem directedCycle_fin_two_neg_det_witness :
    directedCycle ℝ 2 ∈ rowStochastic ℝ (Fin 2) ∧
      (directedCycle ℝ 2).IsIrreducible ∧
      (directedCycle ℝ 2).det = -1 ∧
      |((directedCycle ℝ 2).det)| = 1 ∧
      IsPermutationMatrix (directedCycle ℝ 2) ∧
      ∀ c : ℕ, (directedCycle ℝ 2) ^ c = 1 ↔ 2 ∣ c :=
  ⟨directedCycle_mem_rowStochastic ℝ 2,
    isIrreducible_directedCycle ℝ 2,
    by simpa using det_directedCycle ℝ (n := 2) (by decide),
    by simp [det_directedCycle ℝ (n := 2) (by decide)],
    isPermutationMatrix_directedCycle ℝ 2,
    directedCycle_pow_eq_one_iff ℝ (n := 2) (by decide)⟩

end Witnesses

end Matrix
