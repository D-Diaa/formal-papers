module

public import PaperLib.LinearAlgebra.BilinearForm.CharTwo
public import PaperLib.LinearAlgebra.SymplecticGroup.BinaryOrthogonal.Basic
public import PaperLib.LinearAlgebra.SymplecticGroup.Card
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.LinearAlgebra.SymplecticGroup.BinaryOrthogonal.HouseholderGen
import Mathlib.FieldTheory.Finiteness
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.BlockSucc

/-!
# Symplectic Quotient and Exact Order of Binary Orthogonal Groups

This module connects binary orthogonal groups $\mathrm{O}(N, \mathbb{F}_2)$ with finite binary
symplectic groups $\mathrm{Sp}_{2n}(\mathbb{F}_2)$ and computes the exact group order of
$\mathrm{O}(N, \mathbb{F}_2)$ for all $N \in \mathbb{N}$ under standard Lean axioms:

1. **Binary orthogonal order formula**: `Matrix.SymplecticGroup.binaryOrthogonalOrder N`, giving
   $2^{n^2} \prod_{i=1}^{n-1} (4^i - 1)$ for $N = 2n$ and $|\mathrm{Sp}_{2n}(\mathbb{F}_2)|$ for
   $N = 2n + 1$.
2. **Prefix-sum symplectic hyperplane basis**:
   `Matrix.SymplecticGroup.sympHyperplaneRow n N i`, an explicit family of $2n$ even-parity rows
   for $2n < N$ whose Gram matrix is `Matrix.blockHyperbolic (ZMod 2) n`, together with the
   even-dimension projection and dual matrices `evenSympProjMatrix` and `evenSympDualMatrix`.
3. **Odd-dimensional isomorphism**:
   `Matrix.SymplecticGroup.orthogonalOddEquivSymplectic :`
   $\mathrm{O}(2n + 1, \mathbb{F}_2) \simeq^* \mathrm{Sp}_{2n}(\mathbb{F}_2)$ and exact order
   `Matrix.SymplecticGroup.natCard_orthogonalGroup_odd`.
4. **Even-dimensional quotient and splitting**: the surjective homomorphism
   `Matrix.SymplecticGroup.orthogonalEvenQuotientHom :`
   $\mathrm{O}(2n + 2, \mathbb{F}_2) \to^* \mathrm{Sp}_{2n}(\mathbb{F}_2)$ with section
   `Matrix.SymplecticGroup.symplecticToOrthogonalEvenHom`, exact fiber cardinality $2^{2n+1}$,
   and even-dimensional group order `Matrix.SymplecticGroup.natCard_orthogonalGroup_even`.

## Main declarations

* `Matrix.SymplecticGroup.binaryOrthogonalOrder`: order formula for $\mathrm{O}(N, \mathbb{F}_2)$.
* `Matrix.SymplecticGroup.sympHyperplaneRow`, `Matrix.SymplecticGroup.evenSympProjMatrix`,
  `Matrix.SymplecticGroup.evenSympDualMatrix`: explicit prefix-sum symplectic rows and dual.
* `Matrix.SymplecticGroup.oddSympProjMatrix`, `Matrix.SymplecticGroup.oddSympAugMatrix`,
  `Matrix.SymplecticGroup.orthogonalOddEquivSymplectic`,
  `Matrix.SymplecticGroup.natCard_orthogonalGroup_odd`: odd-dimensional isomorphism and order.
* `Matrix.SymplecticGroup.orthogonalEvenQuotientHom`,
  `Matrix.SymplecticGroup.coe_orthogonalEvenQuotientHom`,
  `Matrix.SymplecticGroup.symplecticToOrthogonalEvenHom`,
  `Matrix.SymplecticGroup.natCard_fiber_orthogonalEvenQuotientHom`,
  `Matrix.SymplecticGroup.natCard_orthogonalGroup_even`,
  `Matrix.SymplecticGroup.natCard_orthogonalGroup_even_mul_sub`: even-dimensional quotient,
  splitting, fiber size, and order.
-/

public section

namespace Matrix.SymplecticGroup

open PaperLib.Matrix.SymplecticGroup

/-- Local commutative star structure on `ZMod 2`. -/
private local instance instStarRingZModTwo : StarRing (ZMod 2) := starRingOfComm

private lemma zmodTwo_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide

private lemma zmodTwo_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

private lemma fin_filter_le_card {N m : ℕ} (hm : m < N) :
    (Finset.univ.filter fun t : Fin N ↦ t.1 ≤ m).card = m + 1 := by
  have himg : (Finset.univ.filter fun t : Fin N ↦ t.1 ≤ m).image Fin.val =
      Finset.range (m + 1) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ by omega, fun hk ↦ ⟨⟨k, by omega⟩, by simp; omega, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

private lemma dotProduct_zmodTwo_eq_card_filter {N : ℕ} (u v : Fin N → ZMod 2) :
    u ⬝ᵥ v = ((Finset.univ.filter fun t : Fin N ↦ u t = 1 ∧ v t = 1).card : ZMod 2) := by
  rw [dotProduct]
  have hterm : ∀ t : Fin N, u t * v t = if u t = 1 ∧ v t = 1 then (1 : ZMod 2) else 0 :=
    fun t ↦ by
      rcases zmodTwo_eq_zero_or_one (u t) with hu | hu <;>
        rcases zmodTwo_eq_zero_or_one (v t) with hv | hv <;> simp [hu, hv]
  rw [Finset.sum_congr rfl fun t _ ↦ hterm t, ← Finset.sum_filter]
  simp

/-! ### Part 1: Order Formula for Binary Orthogonal Groups -/

section OrderFormula

/-- Closed-form order of $\mathrm{O}(N, \mathbb{F}_2)$:
$2^{n^2} \prod_{i=1}^{n-1} (4^i - 1)$ for $N = 2n$, and $|\mathrm{Sp}_{2n}(\mathbb{F}_2)|$ for
$N = 2n + 1$. -/
def binaryOrthogonalOrder (N : ℕ) : ℕ :=
  if N % 2 = 0 then
    2 ^ ((N / 2) ^ 2) * ∏ i ∈ Finset.Ico 1 (N / 2), (4 ^ i - 1)
  else
    symplecticGroupOrder 2 (N / 2)

/-- Definitional unfolding of `binaryOrthogonalOrder`. -/
theorem binaryOrthogonalOrder_def (N : ℕ) :
    binaryOrthogonalOrder N =
      if N % 2 = 0 then
        2 ^ ((N / 2) ^ 2) * ∏ i ∈ Finset.Ico 1 (N / 2), (4 ^ i - 1)
      else
        symplecticGroupOrder 2 (N / 2) := by rfl

/-- In dimension `0`, `binaryOrthogonalOrder 0 = 1`. -/
@[simp]
theorem binaryOrthogonalOrder_zero : binaryOrthogonalOrder 0 = 1 := by
  simp [binaryOrthogonalOrder_def]

/-- In even dimension `2 * n`, `binaryOrthogonalOrder (2 * n)` equals
$2^{n^2} \prod_{i=1}^{n-1} (4^i - 1)$. -/
@[simp]
theorem binaryOrthogonalOrder_two_mul (n : ℕ) :
    binaryOrthogonalOrder (2 * n) = 2 ^ (n ^ 2) * ∏ i ∈ Finset.Ico 1 n, (4 ^ i - 1) := by
  simp [binaryOrthogonalOrder_def]

/-- In odd dimension `2 * n + 1`, `binaryOrthogonalOrder (2 * n + 1)` equals
`symplecticGroupOrder 2 n`. -/
@[simp]
theorem binaryOrthogonalOrder_two_mul_add_one (n : ℕ) :
    binaryOrthogonalOrder (2 * n + 1) = symplecticGroupOrder 2 n := by
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [binaryOrthogonalOrder_def, hdiv]

/-- For every `N : ℕ`, `binaryOrthogonalOrder N` is strictly positive. -/
@[simp]
theorem binaryOrthogonalOrder_pos (N : ℕ) : 0 < binaryOrthogonalOrder N := by
  rw [binaryOrthogonalOrder_def]
  split_ifs
  · refine mul_pos (pow_pos (by decide) _) (Finset.prod_pos fun i hi ↦ ?_)
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have h4 : 1 < 4 ^ i := one_lt_pow₀ (by decide) (by omega)
    omega
  · exact symplecticGroupOrder_pos (by decide) _

/-- Even-dimensional binary orthogonal order relation:
`binaryOrthogonalOrder (2 * n + 2) = 2 ^ (2 * n + 1) * symplecticGroupOrder 2 n`. -/
@[simp]
theorem binaryOrthogonalOrder_even_eq_mul_symplectic (n : ℕ) :
    binaryOrthogonalOrder (2 * n + 2) = 2 ^ (2 * n + 1) * symplecticGroupOrder 2 n := by
  rw [show 2 * n + 2 = 2 * (n + 1) by ring, binaryOrthogonalOrder_two_mul,
    symplecticGroupOrder_def]
  have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by ext i; simp
  have hprod : (∏ i ∈ Finset.Ico 1 (n + 1), (4 ^ i - 1)) =
      ∏ k ∈ Finset.Icc 1 n, (2 ^ (2 * k) - 1) := by
    rw [hIco]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  have hpow : 2 ^ ((n + 1) ^ 2) = 2 ^ (2 * n + 1) * 2 ^ (n ^ 2) := by
    rw [show (n + 1) ^ 2 = (2 * n + 1) + n ^ 2 by ring, pow_add]
  rw [hprod, hpow, mul_assoc]

end OrderFormula

/-! ### Part 2: Prefix-Sum Symplectic Hyperplane Basis Rows -/

section SymplecticHyperplaneRows

/-- Explicit prefix-sum symplectic hyperplane basis row $r_i \in \mathbb{F}_2^N$
(`i : Fin (2 * n)`):
* for $i = 2k$: $r_{2k}(t) = 1 \iff t \le 2k \lor t = 2k + 2$,
* for $i = 2k + 1$: $r_{2k+1}(t) = 1 \iff t \le 2k + 1$. -/
def sympHyperplaneRow (n N : ℕ) (i : Fin (2 * n)) : Fin N → ZMod 2 :=
  fun t ↦
    if i.1 % 2 = 0 then
      if t.1 ≤ i.1 ∨ t.1 = i.1 + 2 then 1 else 0
    else
      if t.1 ≤ i.1 then 1 else 0

/-- Definitional unfolding of `sympHyperplaneRow`. -/
theorem sympHyperplaneRow_def (n N : ℕ) (i : Fin (2 * n)) :
    sympHyperplaneRow n N i = fun t : Fin N ↦
      if i.1 % 2 = 0 then
        if t.1 ≤ i.1 ∨ t.1 = i.1 + 2 then 1 else 0
      else
        if t.1 ≤ i.1 then 1 else 0 := by rfl

/-- Entry evaluation of `sympHyperplaneRow`. -/
@[simp, grind =]
theorem sympHyperplaneRow_apply (n N : ℕ) (i : Fin (2 * n)) (t : Fin N) :
    sympHyperplaneRow n N i t =
      if i.1 % 2 = 0 then
        if t.1 ≤ i.1 ∨ t.1 = i.1 + 2 then 1 else 0
      else
        if t.1 ≤ i.1 then 1 else 0 := by rfl

private lemma le_of_sympHyperplaneRow_eq_one {n N : ℕ} {i : Fin (2 * n)} {t : Fin N}
    (ht : sympHyperplaneRow n N i t = 1) : t.1 ≤ 2 * (i.1 / 2) + 2 := by
  rw [sympHyperplaneRow_apply] at ht
  by_cases hi0 : i.1 % 2 = 0 <;> simp only [hi0, ↓reduceIte] at ht <;> split_ifs at ht with h1
  · omega
  · exact absurd ht zero_ne_one
  · omega
  · exact absurd ht zero_ne_one

private lemma sympHyperplaneRow_eq_one_of_le {n N : ℕ} {j : Fin (2 * n)} {t : Fin N}
    (ht : t.1 ≤ 2 * (j.1 / 2)) : sympHyperplaneRow n N j t = 1 := by
  rw [sympHyperplaneRow_apply]
  have htj : t.1 ≤ j.1 := by omega
  by_cases hj0 : j.1 % 2 = 0 <;> simp [hj0, htj]

/-- Every prefix-sum row `sympHyperplaneRow n N i` for `2 * n < N` has even parity (`0`). -/
theorem parity_sympHyperplaneRow {n N : ℕ} (hN : 2 * n < N) (i : Fin (2 * n)) :
    parity (sympHyperplaneRow n N i) = 0 := by
  rw [parity_eq_zero_iff_even_hammingWeight, hammingWeight_def]
  by_cases hi : i.1 % 2 = 0
  · let p : Fin N := ⟨i.1 + 2, by omega⟩
    let S := Finset.univ.filter fun t : Fin N ↦ t.1 ≤ i.1
    have hflt : (Finset.univ.filter fun t : Fin N ↦ sympHyperplaneRow n N i t = 1) =
        insert p S := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        sympHyperplaneRow_apply, hi, ↓reduceIte, S, p, Fin.ext_iff]
      constructor
      · intro h; split_ifs at h with h1
        · exact h1.elim Or.inr Or.inl
        · exact absurd h zero_ne_one
      · rintro (heq | hle)
        · simp [heq]
        · simp [hle]
    have hp : p ∉ S := by simp [S, p]
    rw [hflt, Finset.card_insert_of_notMem hp, fin_filter_le_card (by omega : i.1 < N)]
    exact ⟨i.1 / 2 + 1, by omega⟩
  · have hflt : (Finset.univ.filter fun t : Fin N ↦ sympHyperplaneRow n N i t = 1) =
        Finset.univ.filter fun t : Fin N ↦ t.1 ≤ i.1 := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sympHyperplaneRow_apply, hi,
        ↓reduceIte]; split_ifs with h1 <;> simp [h1]
    rw [hflt, fin_filter_le_card (by omega : i.1 < N)]
    exact ⟨i.1 / 2 + 1, by omega⟩

/-- The Gram matrix of `sympHyperplaneRow n N` (`2 * n < N`) is
`Matrix.blockHyperbolic (ZMod 2) n`. -/
theorem dotProduct_sympHyperplaneRow {n N : ℕ} (hN : 2 * n < N) (i j : Fin (2 * n)) :
    sympHyperplaneRow n N i ⬝ᵥ sympHyperplaneRow n N j =
      Matrix.blockHyperbolic (ZMod 2) n i j := by
  wlog hij : i.1 ≤ j.1 generalizing i j
  · rw [dotProduct_comm, (Matrix.isSymm_blockHyperbolic (ZMod 2) n).apply j i]
    exact this j i (by omega)
  by_cases heq : i = j
  · subst heq; rw [← parity_def, parity_sympHyperplaneRow hN i, Matrix.blockHyperbolic_apply]; simp
  · have hlt : i.1 < j.1 := lt_of_le_of_ne hij (fun h ↦ heq (Fin.ext h))
    by_cases hpair : i.1 % 2 = 0 ∧ j.1 = i.1 + 1
    · rcases hpair with ⟨hi0, hj1⟩
      have hj0 : j.1 % 2 ≠ 0 := by omega
      have hflt : (Finset.univ.filter fun t : Fin N ↦
          sympHyperplaneRow n N i t = 1 ∧ sympHyperplaneRow n N j t = 1) =
          Finset.univ.filter fun t : Fin N ↦ t.1 ≤ i.1 := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sympHyperplaneRow_apply, hi0,
          hj0, ↓reduceIte]
        constructor
        · rintro ⟨h1, h2⟩; split_ifs at h1 h2 with h1c h2c
          · exact h1c.elim id fun _ ↦ by omega
          · exact absurd h2 zero_ne_one
          · exact absurd h1 zero_ne_one
          · exact absurd h1 zero_ne_one
        · intro hle
          have hle2 : t.1 ≤ j.1 := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hle) h,
            ite_eq_left_iff.mpr fun h ↦ absurd hle2 h]
          exact ⟨rfl, rfl⟩
      rw [dotProduct_zmodTwo_eq_card_filter, hflt, fin_filter_le_card (by omega : i.1 < N)]
      have hblock : Matrix.blockHyperbolic (ZMod 2) n i j = 1 := by
        rw [Matrix.blockHyperbolic_apply]
        have hdiv : (i : ℕ) / 2 = (j : ℕ) / 2 := by omega
        simp [hdiv, heq]
      rw [hblock, Nat.cast_add, Nat.cast_one,
        show (i.1 : ZMod 2) = 0 from
          (ZMod.natCast_eq_zero_iff i.1 2).mpr (Nat.dvd_of_mod_eq_zero hi0), zero_add]
    · have hdiv_lt : i.1 / 2 < j.1 / 2 := by omega
      have hsub : ∀ t : Fin N,
          sympHyperplaneRow n N i t = 1 → sympHyperplaneRow n N j t = 1 := fun t ht ↦
        sympHyperplaneRow_eq_one_of_le ((le_of_sympHyperplaneRow_eq_one ht).trans (by omega))
      have hdot : sympHyperplaneRow n N i ⬝ᵥ sympHyperplaneRow n N j =
          parity (sympHyperplaneRow n N i) := by
        rw [parity_def, dotProduct_zmodTwo_eq_card_filter, dotProduct_zmodTwo_eq_card_filter]
        congr 2; ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_self_iff]
        exact ⟨And.left, fun h ↦ ⟨h, hsub t h⟩⟩
      rw [hdot, parity_sympHyperplaneRow hN i, Matrix.blockHyperbolic_apply]
      simp [hdiv_lt.ne]

private lemma sympHyperplaneRow_last (n : ℕ) (i : Fin (2 * n)) :
    sympHyperplaneRow n (2 * n + 2) i (Fin.last (2 * n + 1)) = 0 := by
  rw [sympHyperplaneRow_apply]
  split_ifs with hi0 h1 h2
  · simp only [Fin.val_last] at h1; omega
  · rfl
  · simp only [Fin.val_last] at h2; omega
  · rfl

private def sympProjMat (n N : ℕ) : Matrix (Fin (2 * n)) (Fin N) (ZMod 2) :=
  Matrix.of fun i t ↦ sympHyperplaneRow n N i t

private def sympDualMat (n N : ℕ) : Matrix (Fin N) (Fin (2 * n)) (ZMod 2) :=
  (sympProjMat n N)ᵀ * Matrix.blockHyperbolic (ZMod 2) n

private lemma sympProjMat_mul_transpose {n N : ℕ} (hN : 2 * n < N) :
    sympProjMat n N * (sympProjMat n N)ᵀ = Matrix.blockHyperbolic (ZMod 2) n := by
  ext i j; rw [Matrix.mul_apply]; exact dotProduct_sympHyperplaneRow hN i j

private lemma sympProjMat_mul_dual {n N : ℕ} (hN : 2 * n < N) :
    sympProjMat n N * sympDualMat n N = 1 := by
  rw [sympDualMat, ← Matrix.mul_assoc, sympProjMat_mul_transpose hN,
    Matrix.blockHyperbolic_mul_self]

private lemma sympProjMat_mulVec_allOnes {n N : ℕ} (hN : 2 * n < N) :
    sympProjMat n N *ᵥ allOnes N = 0 := by
  ext i; change sympHyperplaneRow n N i ⬝ᵥ allOnes N = 0
  rw [← parity_eq_dotProduct_allOnes, parity_sympHyperplaneRow hN]

private lemma allOnes_vecMul_sympDualMat {n N : ℕ} (hN : 2 * n < N) :
    allOnes N ᵥ* sympDualMat n N = 0 := by
  rw [← Matrix.mulVec_transpose, sympDualMat, Matrix.transpose_mul, Matrix.transpose_transpose,
    (Matrix.isSymm_blockHyperbolic (ZMod 2) n).eq, ← Matrix.mulVec_mulVec,
    sympProjMat_mulVec_allOnes hN, Matrix.mulVec_zero]

private lemma parity_sympDualMat_mulVec {n N : ℕ} (hN : 2 * n < N)
    (x : Fin (2 * n) → ZMod 2) :
    parity (sympDualMat n N *ᵥ x) = 0 := by
  rw [parity_eq_dotProduct_allOnes, dotProduct_comm, Matrix.dotProduct_mulVec,
    allOnes_vecMul_sympDualMat hN, zero_dotProduct]

end SymplecticHyperplaneRows

/-! ### Part 3: Odd-Dimensional Isomorphism $\mathrm{O}(2n + 1, \mathbb{F}_2) \simeq \mathrm{Sp}$ -/

section OddIsomorphism

/-- The $2n \times (2n + 1)$ projection matrix with rows `sympHyperplaneRow n (2 * n + 1) i`. -/
def oddSympProjMatrix (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n + 1)) (ZMod 2) :=
  sympProjMat n (2 * n + 1)

/-- Entry evaluation of `oddSympProjMatrix`. -/
@[simp, grind =]
theorem oddSympProjMatrix_apply (n : ℕ) (i : Fin (2 * n)) (t : Fin (2 * n + 1)) :
    oddSympProjMatrix n i t = sympHyperplaneRow n (2 * n + 1) i t := by rfl

/-- The $(2n + 1) \times (2n + 1)$ augmented basis matrix obtained by appending the row
`allOnes (2 * n + 1)` to `oddSympProjMatrix n`. -/
def oddSympAugMatrix (n : ℕ) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2) :=
  Matrix.of (Fin.lastCases (allOnes (2 * n + 1)) fun i ↦ sympHyperplaneRow n (2 * n + 1) i)

/-- Even-block row evaluation of `oddSympAugMatrix`. -/
@[simp]
theorem oddSympAugMatrix_castSucc (n : ℕ) (i : Fin (2 * n)) (t : Fin (2 * n + 1)) :
    oddSympAugMatrix n i.castSucc t = oddSympProjMatrix n i t := by
  simp [oddSympAugMatrix, oddSympProjMatrix, sympProjMat]

/-- Last-row evaluation of `oddSympAugMatrix`. -/
@[simp]
theorem oddSympAugMatrix_last (n : ℕ) (t : Fin (2 * n + 1)) :
    oddSympAugMatrix n (Fin.last (2 * n)) t = 1 := by simp [oddSympAugMatrix]

private def oddSympAugInvMatrix (n : ℕ) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2) :=
  Matrix.of fun r c ↦
    Fin.lastCases (allOnes (2 * n + 1) r) (fun j ↦ sympDualMat n (2 * n + 1) r j) c

@[simp]
private lemma oddSympAugInvMatrix_castSucc (n : ℕ) (r : Fin (2 * n + 1)) (j : Fin (2 * n)) :
    oddSympAugInvMatrix n r j.castSucc = sympDualMat n (2 * n + 1) r j := by
  simp [oddSympAugInvMatrix]

@[simp]
private lemma oddSympAugInvMatrix_last (n : ℕ) (r : Fin (2 * n + 1)) :
    oddSympAugInvMatrix n r (Fin.last (2 * n)) = 1 := by simp [oddSympAugInvMatrix]

private lemma oddSympAugMatrix_mul_inv (n : ℕ) :
    oddSympAugMatrix n * oddSympAugInvMatrix n = 1 := by
  ext r c
  rw [Matrix.mul_apply]
  induction r using Fin.lastCases with
  | last =>
    induction c using Fin.lastCases with
    | last =>
      have h1 : (∑ x : Fin (2 * n + 1),
          oddSympAugMatrix n (Fin.last (2 * n)) x *
            oddSympAugInvMatrix n x (Fin.last (2 * n))) = parity (allOnes (2 * n + 1)) := by
        rw [parity_def, dotProduct]; simp [allOnes_apply]
      rw [h1, parity_allOnes_two_mul_add_one]; simp
    | cast j =>
      have h0 : (∑ x : Fin (2 * n + 1),
          oddSympAugMatrix n (Fin.last (2 * n)) x * oddSympAugInvMatrix n x j.castSucc) =
          (allOnes (2 * n + 1) ᵥ* sympDualMat n (2 * n + 1)) j := by
        rw [Matrix.vecMul, dotProduct]; simp [allOnes_apply]
      rw [h0, allOnes_vecMul_sympDualMat (by omega), Pi.zero_apply]
      simp [(Fin.castSucc_lt_last j).ne']
  | cast i =>
    induction c using Fin.lastCases with
    | last =>
      have h0 : (∑ x : Fin (2 * n + 1),
          oddSympAugMatrix n i.castSucc x * oddSympAugInvMatrix n x (Fin.last (2 * n))) =
          (sympProjMat n (2 * n + 1) *ᵥ allOnes (2 * n + 1)) i := by
        rw [Matrix.mulVec, dotProduct]; simp [oddSympProjMatrix, allOnes_apply]
      rw [h0, sympProjMat_mulVec_allOnes (by omega), Pi.zero_apply]
      simp [(Fin.castSucc_lt_last i).ne]
    | cast j =>
      have h1 : (∑ x : Fin (2 * n + 1),
          oddSympAugMatrix n i.castSucc x * oddSympAugInvMatrix n x j.castSucc) =
          (sympProjMat n (2 * n + 1) * sympDualMat n (2 * n + 1)) i j := by
        rw [Matrix.mul_apply]; simp [oddSympProjMatrix]
      rw [h1, sympProjMat_mul_dual (by omega)]
      simp [Matrix.one_apply, Fin.castSucc_inj]

private lemma oddSympAugInvMatrix_mul_aug (n : ℕ) :
    oddSympAugInvMatrix n * oddSympAugMatrix n = 1 :=
  mul_eq_one_comm.mp (oddSympAugMatrix_mul_inv n)

private lemma oddSympAugInvMatrix_transpose_mul_self (n : ℕ) :
    (oddSympAugInvMatrix n)ᵀ * oddSympAugInvMatrix n =
      Matrix.blockSucc (Matrix.blockHyperbolic (ZMod 2) n) := by
  ext r c
  rw [Matrix.mul_apply]
  induction r using Fin.lastCases with
  | last =>
    induction c using Fin.lastCases with
    | last =>
      rw [Matrix.blockSucc_last_last]
      have h1 : (∑ x : Fin (2 * n + 1),
          (oddSympAugInvMatrix n)ᵀ (Fin.last (2 * n)) x *
            oddSympAugInvMatrix n x (Fin.last (2 * n))) = parity (allOnes (2 * n + 1)) := by
        rw [parity_def, dotProduct]; simp [allOnes_apply]
      rw [h1, parity_allOnes_two_mul_add_one]
    | cast j =>
      rw [Matrix.blockSucc_last_castSucc]
      have h0 : (∑ x : Fin (2 * n + 1),
          (oddSympAugInvMatrix n)ᵀ (Fin.last (2 * n)) x *
            oddSympAugInvMatrix n x j.castSucc) =
          (allOnes (2 * n + 1) ᵥ* sympDualMat n (2 * n + 1)) j := by
        rw [Matrix.vecMul, dotProduct]; simp [allOnes_apply]
      rw [h0, allOnes_vecMul_sympDualMat (by omega), Pi.zero_apply]
  | cast i =>
    induction c using Fin.lastCases with
    | last =>
      rw [Matrix.blockSucc_castSucc_last]
      have h0 : (∑ x : Fin (2 * n + 1),
          (oddSympAugInvMatrix n)ᵀ i.castSucc x *
            oddSympAugInvMatrix n x (Fin.last (2 * n))) =
          (allOnes (2 * n + 1) ᵥ* sympDualMat n (2 * n + 1)) i := by
        rw [Matrix.vecMul, dotProduct]; simp [allOnes_apply, mul_comm]
      rw [h0, allOnes_vecMul_sympDualMat (by omega), Pi.zero_apply]
    | cast j =>
      rw [Matrix.blockSucc_castSucc_castSucc]
      have hblock : (∑ x : Fin (2 * n + 1),
          (oddSympAugInvMatrix n)ᵀ i.castSucc x * oddSympAugInvMatrix n x j.castSucc) =
          ((sympDualMat n (2 * n + 1))ᵀ * sympDualMat n (2 * n + 1)) i j := by
        rw [Matrix.mul_apply]; simp
      have hQ : (sympDualMat n (2 * n + 1))ᵀ * sympDualMat n (2 * n + 1) =
          Matrix.blockHyperbolic (ZMod 2) n := by
        rw [sympDualMat, Matrix.transpose_mul, Matrix.transpose_transpose,
          (Matrix.isSymm_blockHyperbolic (ZMod 2) n).eq, Matrix.mul_assoc,
          ← Matrix.mul_assoc (sympProjMat n (2 * n + 1)), sympProjMat_mul_transpose (by omega),
          Matrix.blockHyperbolic_mul_self, Matrix.mul_one]
      rw [hblock, hQ]

private lemma oddSympAugMatrix_mul_row_castSucc (n : ℕ)
    (A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2)) (i : Fin (2 * n))
    (x : Fin (2 * n + 1)) :
    (oddSympAugMatrix n * A) i.castSucc x = (sympProjMat n (2 * n + 1) * A) i x := by
  rw [Matrix.mul_apply, Matrix.mul_apply]; simp [oddSympProjMatrix]

private lemma oddSympAugMatrix_mul_row_last (n : ℕ)
    (A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2)) (x : Fin (2 * n + 1)) :
    (oddSympAugMatrix n * A) (Fin.last (2 * n)) x = (allOnes (2 * n + 1) ᵥ* A) x := by
  rw [Matrix.mul_apply, Matrix.vecMul, dotProduct]; simp [allOnes_apply]

private lemma oddSympAugMatrix_conj_of_mem_orthogonalGroup (n : ℕ)
    {A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2)}
    (hA : A ∈ Matrix.orthogonalGroup (Fin (2 * n + 1)) (ZMod 2)) :
    oddSympAugMatrix n * A * oddSympAugInvMatrix n =
      Matrix.blockSucc (sympProjMat n (2 * n + 1) * A * sympDualMat n (2 * n + 1)) := by
  have h1 : A *ᵥ allOnes (2 * n + 1) = allOnes (2 * n + 1) :=
    mulVec_allOnes_eq_of_mem_orthogonalGroup hA
  have h1t : allOnes (2 * n + 1) ᵥ* A = allOnes (2 * n + 1) := by
    rw [← Matrix.mulVec_transpose]
    exact mulVec_allOnes_eq_of_mem_orthogonalGroup (Matrix.transpose_mem_unitaryGroup_iff.mpr hA)
  ext r c
  rw [Matrix.mul_apply]
  induction r using Fin.lastCases with
  | last =>
    induction c using Fin.lastCases with
    | last =>
      rw [Matrix.blockSucc_last_last]
      simp_rw [oddSympAugMatrix_mul_row_last, oddSympAugInvMatrix_last, h1t, allOnes_apply,
        mul_one]
      simpa [parity_def, dotProduct] using parity_allOnes_two_mul_add_one n
    | cast j =>
      rw [Matrix.blockSucc_last_castSucc]
      simp_rw [oddSympAugMatrix_mul_row_last, oddSympAugInvMatrix_castSucc, h1t]
      change (allOnes (2 * n + 1) ᵥ* sympDualMat n (2 * n + 1)) j = 0
      rw [allOnes_vecMul_sympDualMat (by omega), Pi.zero_apply]
  | cast i =>
    induction c using Fin.lastCases with
    | last =>
      rw [Matrix.blockSucc_castSucc_last]
      simp_rw [oddSympAugMatrix_mul_row_castSucc, oddSympAugInvMatrix_last, mul_one]
      have hsum : (∑ x : Fin (2 * n + 1), (sympProjMat n (2 * n + 1) * A) i x) =
          (sympProjMat n (2 * n + 1) *ᵥ (A *ᵥ allOnes (2 * n + 1))) i := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]; simp [allOnes_apply]
      rw [hsum, h1, sympProjMat_mulVec_allOnes (by omega), Pi.zero_apply]
    | cast j =>
      rw [Matrix.blockSucc_castSucc_castSucc, Matrix.mul_apply]
      simp_rw [oddSympAugMatrix_mul_row_castSucc, oddSympAugInvMatrix_castSucc]

private lemma blockSucc_inj_iff {n : ℕ}
    {M₁ M₂ : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2)} :
    Matrix.blockSucc M₁ = Matrix.blockSucc M₂ ↔ M₁ = M₂ :=
  ⟨fun h ↦ Matrix.ext fun i j ↦ by
    have h' := congrFun (congrFun h i.castSucc) j.castSucc
    simpa [Matrix.blockSucc_castSucc_castSucc] using h', fun h ↦ h ▸ rfl⟩

private lemma blockSucc_mul_blockSucc {n : ℕ}
    (M₁ M₂ : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2)) :
    Matrix.blockSucc M₁ * Matrix.blockSucc M₂ = Matrix.blockSucc (M₁ * M₂) := by
  ext r c
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  induction r using Fin.lastCases with
  | last => induction c using Fin.lastCases <;>
      simp [Matrix.blockSucc_last_castSucc, Matrix.blockSucc_last_last]
  | cast i => induction c using Fin.lastCases <;>
      simp [Matrix.blockSucc_castSucc_last, Matrix.blockSucc_castSucc_castSucc, Matrix.mul_apply]

private lemma blockSucc_transpose {n : ℕ}
    (M : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2)) :
    (Matrix.blockSucc M)ᵀ = Matrix.blockSucc Mᵀ := by
  ext r c
  induction r using Fin.lastCases with
  | last => induction c using Fin.lastCases <;> simp
  | cast i => induction c using Fin.lastCases <;> simp

private lemma reindex_twoMul_symm_mul (n : ℕ)
    (M N : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2)) :
    Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm
        (M * N) =
      Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm M *
        Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm N := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, Equiv.symm_symm]
  exact (Equiv.sum_comp (Matrix.finSumEquivTwoMul n) _).symm

private lemma reindex_twoMul_symm_blockHyperbolic (n : ℕ) :
    Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm
        (Matrix.blockHyperbolic (ZMod 2) n) =
      Matrix.J (Fin n) (ZMod 2) := by
  ext i j
  simp [Matrix.reindex_apply,
    ← Matrix.reindex_J_eq_blockHyperbolic (R := ZMod 2) (by decide) n]

private lemma mem_symplecticGroup_reindex_iff_blockHyperbolic {n : ℕ}
    {M : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2)} :
    Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm M ∈
        Matrix.symplecticGroup (Fin n) (ZMod 2) ↔
      Mᵀ * Matrix.blockHyperbolic (ZMod 2) n * M = Matrix.blockHyperbolic (ZMod 2) n := by
  have htr :
      (Matrix.reindex (Matrix.finSumEquivTwoMul n).symm
        (Matrix.finSumEquivTwoMul n).symm M)ᵀ =
        Matrix.reindex (Matrix.finSumEquivTwoMul n).symm
          (Matrix.finSumEquivTwoMul n).symm Mᵀ := by
    ext i j; rfl
  rw [_root_.SymplecticGroup.mem_iff', htr, ← reindex_twoMul_symm_blockHyperbolic n,
    ← reindex_twoMul_symm_mul, ← reindex_twoMul_symm_mul]
  exact (Matrix.reindex (Matrix.finSumEquivTwoMul n).symm
    (Matrix.finSumEquivTwoMul n).symm).injective.eq_iff

private lemma mem_symplecticGroup_oddProj (n : ℕ)
    {A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2)}
    (hA : A ∈ Matrix.orthogonalGroup (Fin (2 * n + 1)) (ZMod 2)) :
    Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm
        (sympProjMat n (2 * n + 1) * A * sympDualMat n (2 * n + 1)) ∈
      Matrix.symplecticGroup (Fin n) (ZMod 2) := by
  rw [mem_symplecticGroup_reindex_iff_blockHyperbolic, ← blockSucc_inj_iff,
    ← blockSucc_mul_blockSucc, ← blockSucc_mul_blockSucc, ← blockSucc_transpose,
    ← oddSympAugMatrix_conj_of_mem_orthogonalGroup n hA,
    ← oddSympAugInvMatrix_transpose_mul_self]
  have hAtA : Aᵀ * A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (2 * n + 1)) (ZMod 2)).mp hA
  have hAug1 : oddSympAugInvMatrix n * oddSympAugMatrix n = 1 := oddSympAugInvMatrix_mul_aug n
  have hAug1t : (oddSympAugMatrix n)ᵀ * (oddSympAugInvMatrix n)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hAug1, Matrix.transpose_one]
  calc
    (oddSympAugMatrix n * A * oddSympAugInvMatrix n)ᵀ *
        ((oddSympAugInvMatrix n)ᵀ * oddSympAugInvMatrix n) *
        (oddSympAugMatrix n * A * oddSympAugInvMatrix n)
        = (oddSympAugInvMatrix n)ᵀ * Aᵀ *
            ((oddSympAugMatrix n)ᵀ * (oddSympAugInvMatrix n)ᵀ) *
            (oddSympAugInvMatrix n * oddSympAugMatrix n) * A * oddSympAugInvMatrix n := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (oddSympAugInvMatrix n)ᵀ * (Aᵀ * A) * oddSympAugInvMatrix n := by
          rw [hAug1t, Matrix.mul_one, hAug1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (oddSympAugInvMatrix n)ᵀ * oddSympAugInvMatrix n := by rw [hAtA, Matrix.mul_one]

private lemma mem_orthogonalGroup_oddAug (n : ℕ)
    (S : Matrix.symplecticGroup (Fin n) (ZMod 2)) :
    oddSympAugInvMatrix n *
        Matrix.blockSucc
          (Matrix.reindex (Matrix.finSumEquivTwoMul n) (Matrix.finSumEquivTwoMul n)
            (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2))) *
        oddSympAugMatrix n ∈
      Matrix.orthogonalGroup (Fin (2 * n + 1)) (ZMod 2) := by
  let M : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2) :=
    Matrix.reindex (Matrix.finSumEquivTwoMul n) (Matrix.finSumEquivTwoMul n)
      (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2))
  have hM : Mᵀ * Matrix.blockHyperbolic (ZMod 2) n * M =
      Matrix.blockHyperbolic (ZMod 2) n :=
    mem_symplecticGroup_reindex_iff_blockHyperbolic.mp (by simp [M, S.2])
  rw [Matrix.mem_orthogonalGroup_iff' (Fin (2 * n + 1)) (ZMod 2)]
  have hAug1 : oddSympAugInvMatrix n * oddSympAugMatrix n = 1 := oddSympAugInvMatrix_mul_aug n
  have hAug1t : (oddSympAugMatrix n)ᵀ * (oddSympAugInvMatrix n)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hAug1, Matrix.transpose_one]
  calc
    (oddSympAugInvMatrix n * Matrix.blockSucc M * oddSympAugMatrix n)ᵀ *
        (oddSympAugInvMatrix n * Matrix.blockSucc M * oddSympAugMatrix n)
        = (oddSympAugMatrix n)ᵀ *
            ((Matrix.blockSucc M)ᵀ * ((oddSympAugInvMatrix n)ᵀ * oddSympAugInvMatrix n) *
              Matrix.blockSucc M) * oddSympAugMatrix n := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (oddSympAugMatrix n)ᵀ * Matrix.blockSucc (Mᵀ * Matrix.blockHyperbolic (ZMod 2) n * M) *
            oddSympAugMatrix n := by
          rw [oddSympAugInvMatrix_transpose_mul_self, blockSucc_transpose, blockSucc_mul_blockSucc,
            blockSucc_mul_blockSucc]
    _ = ((oddSympAugMatrix n)ᵀ * (oddSympAugInvMatrix n)ᵀ) *
            (oddSympAugInvMatrix n * oddSympAugMatrix n) := by
          rw [hM, ← oddSympAugInvMatrix_transpose_mul_self]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hAug1t, hAug1, Matrix.one_mul]

/-- Canonical group isomorphism
$\mathrm{O}(2n + 1, \mathbb{F}_2) \simeq^* \mathrm{Sp}_{2n}(\mathbb{F}_2)$ via projection onto
the even-parity hyperplane `evenParitySubmodule (2 * n + 1)` in the basis `sympHyperplaneRow`. -/
def orthogonalOddEquivSymplectic (n : ℕ) :
    Matrix.orthogonalGroup (Fin (2 * n + 1)) (ZMod 2) ≃*
      Matrix.symplecticGroup (Fin n) (ZMod 2) where
  toFun A :=
    ⟨Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm
        (sympProjMat n (2 * n + 1) * (A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2)) *
          sympDualMat n (2 * n + 1)),
      mem_symplecticGroup_oddProj n A.2⟩
  invFun S :=
    ⟨oddSympAugInvMatrix n *
        Matrix.blockSucc
          (Matrix.reindex (Matrix.finSumEquivTwoMul n) (Matrix.finSumEquivTwoMul n)
            (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2))) *
        oddSympAugMatrix n,
      mem_orthogonalGroup_oddAug n S⟩
  left_inv A := by
    refine Subtype.ext ?_
    dsimp only
    have hre :
        Matrix.reindex (Matrix.finSumEquivTwoMul n) (Matrix.finSumEquivTwoMul n)
          (Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm
            (sympProjMat n (2 * n + 1) *
              (A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2)) *
              sympDualMat n (2 * n + 1))) =
          sympProjMat n (2 * n + 1) * (A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2)) *
            sympDualMat n (2 * n + 1) := by simp
    rw [hre, ← oddSympAugMatrix_conj_of_mem_orthogonalGroup n A.2]
    calc
      oddSympAugInvMatrix n *
          (oddSympAugMatrix n * (A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2)) *
            oddSympAugInvMatrix n) *
          oddSympAugMatrix n
          = (oddSympAugInvMatrix n * oddSympAugMatrix n) *
              (A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2)) *
              (oddSympAugInvMatrix n * oddSympAugMatrix n) := by simp only [Matrix.mul_assoc]
      _ = (A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2)) := by
          rw [oddSympAugInvMatrix_mul_aug, Matrix.one_mul, Matrix.mul_one]
  right_inv S := by
    refine Subtype.ext ?_
    dsimp only
    let M := Matrix.reindex (Matrix.finSumEquivTwoMul n) (Matrix.finSumEquivTwoMul n)
      (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2))
    have hAug :
        oddSympAugMatrix n * (oddSympAugInvMatrix n * Matrix.blockSucc M * oddSympAugMatrix n) *
            oddSympAugInvMatrix n = Matrix.blockSucc M := by
      calc
        oddSympAugMatrix n * (oddSympAugInvMatrix n * Matrix.blockSucc M * oddSympAugMatrix n) *
            oddSympAugInvMatrix n
            = (oddSympAugMatrix n * oddSympAugInvMatrix n) * Matrix.blockSucc M *
                (oddSympAugMatrix n * oddSympAugInvMatrix n) := by simp only [Matrix.mul_assoc]
        _ = Matrix.blockSucc M := by
            rw [oddSympAugMatrix_mul_inv, Matrix.one_mul, Matrix.mul_one]
    have hconj : sympProjMat n (2 * n + 1) *
        (oddSympAugInvMatrix n * Matrix.blockSucc M * oddSympAugMatrix n) *
        sympDualMat n (2 * n + 1) = M := by
      ext i j
      have hij := congrFun (congrFun hAug i.castSucc) j.castSucc
      simp only [Matrix.blockSucc_castSucc_castSucc] at hij
      rw [← hij, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [oddSympAugMatrix_mul_row_castSucc, oddSympAugInvMatrix_castSucc]
    rw [hconj]; simp [M]
  map_mul' A B := by
    refine Subtype.ext ?_
    change Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm
        (sympProjMat n (2 * n + 1) *
          ((A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2)) *
            (B : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2))) *
          sympDualMat n (2 * n + 1)) =
      Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm
          (sympProjMat n (2 * n + 1) *
            (A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2)) *
            sympDualMat n (2 * n + 1)) *
        Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm
          (sympProjMat n (2 * n + 1) *
            (B : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2)) *
            sympDualMat n (2 * n + 1))
    rw [← reindex_twoMul_symm_mul]
    congr 1
    have hAB : ((A * B : Matrix.orthogonalGroup (Fin (2 * n + 1)) (ZMod 2)) :
          Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2)) =
        (A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2)) *
          (B : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2)) := rfl
    rw [← blockSucc_inj_iff, ← blockSucc_mul_blockSucc, ← hAB,
      ← oddSympAugMatrix_conj_of_mem_orthogonalGroup n A.2,
      ← oddSympAugMatrix_conj_of_mem_orthogonalGroup n B.2,
      ← oddSympAugMatrix_conj_of_mem_orthogonalGroup n (A * B).2, hAB]
    calc
      oddSympAugMatrix n *
          ((A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2)) *
            (B : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2))) *
          oddSympAugInvMatrix n
          = oddSympAugMatrix n * (A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2)) *
              1 * (B : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2)) *
              oddSympAugInvMatrix n := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = oddSympAugMatrix n * (A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2)) *
              (oddSympAugInvMatrix n * oddSympAugMatrix n) *
              (B : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2)) *
              oddSympAugInvMatrix n := by rw [oddSympAugInvMatrix_mul_aug]
      _ = (oddSympAugMatrix n * (A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2)) *
            oddSympAugInvMatrix n) *
            (oddSympAugMatrix n * (B : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2)) *
            oddSympAugInvMatrix n) := by simp only [Matrix.mul_assoc]

/-- Underlying matrix of `orthogonalOddEquivSymplectic n A`. -/
@[simp, grind =]
theorem coe_orthogonalOddEquivSymplectic (n : ℕ)
    (A : Matrix.orthogonalGroup (Fin (2 * n + 1)) (ZMod 2)) :
    ((orthogonalOddEquivSymplectic n A : Matrix.symplecticGroup (Fin n) (ZMod 2)) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) =
      Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm
        (oddSympProjMatrix n * (A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2)) *
          (oddSympProjMatrix n)ᵀ * Matrix.blockHyperbolic (ZMod 2) n) := by
  change Matrix.reindex _ _ (sympProjMat n (2 * n + 1) * _ * sympDualMat n (2 * n + 1)) = _
  simp only [sympDualMat, oddSympProjMatrix, Matrix.mul_assoc]

/-- In odd dimension `2 * n + 1`, the cardinality of
`Matrix.orthogonalGroup (Fin (2 * n + 1)) (ZMod 2)` equals
`binaryOrthogonalOrder (2 * n + 1)` (`= symplecticGroupOrder 2 n`). -/
theorem natCard_orthogonalGroup_odd (n : ℕ) :
    Nat.card (Matrix.orthogonalGroup (Fin (2 * n + 1)) (ZMod 2)) =
      binaryOrthogonalOrder (2 * n + 1) := by
  rw [Nat.card_congr (orthogonalOddEquivSymplectic n).toEquiv,
    PaperLib.Matrix.SymplecticGroup.natCard_eq (K := ZMod 2) n, ZMod.card,
    binaryOrthogonalOrder_two_mul_add_one]

end OddIsomorphism

/-! ### Part 4: Even-Dimensional Quotient, Splitting, Fiber Cardinality, and Order -/

section EvenQuotient

private lemma sympDualMat_even_last (n : ℕ) (j : Fin (2 * n)) :
    sympDualMat n (2 * n + 2) (Fin.last (2 * n + 1)) j = 0 := by
  rw [sympDualMat, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  change sympHyperplaneRow n (2 * n + 2) k (Fin.last (2 * n + 1)) * _ = 0
  rw [sympHyperplaneRow_last, zero_mul]

private lemma sympDualMat_mul_proj_mulVec_of_even (n : ℕ)
    {v : Fin (2 * n + 2) → ZMod 2} (hv : parity v = 0) :
    (sympDualMat n (2 * n + 2) * sympProjMat n (2 * n + 2)) *ᵥ v =
      v + v (Fin.last (2 * n + 1)) • allOnes (2 * n + 2) := by
  let c : ZMod 2 := v (Fin.last (2 * n + 1))
  let v₀ : Fin (2 * n + 2) → ZMod 2 := v + c • allOnes (2 * n + 2)
  have hv₀_p : parity v₀ = 0 := by
    rw [parity_add, hv, zero_add, parity_eq_dotProduct_allOnes, smul_dotProduct,
      ← parity_eq_dotProduct_allOnes, show 2 * n + 2 = 2 * (n + 1) from by ring,
      parity_allOnes_two_mul, smul_zero]
  have hv₀_last : v₀ (Fin.last (2 * n + 1)) = 0 := by simp [v₀, c, zmodTwo_add_self]
  let v' : Fin (2 * n + 1) → ZMod 2 := fun t ↦ v₀ t.castSucc
  have hv'_p : parity v' = 0 := by
    have hsum : parity v₀ = parity v' := by
      rw [parity_def, parity_def, dotProduct, dotProduct, Fin.sum_univ_castSucc, hv₀_last,
        mul_zero, add_zero]
    rw [← hsum, hv₀_p]
  have hQP_odd : (sympDualMat n (2 * n + 1) * sympProjMat n (2 * n + 1)) *ᵥ v' = v' := by
    have h1 : (oddSympAugInvMatrix n * oddSympAugMatrix n) *ᵥ v' = v' := by
      rw [oddSympAugInvMatrix_mul_aug, Matrix.one_mulVec]
    have hlast : (oddSympAugMatrix n *ᵥ v') (Fin.last (2 * n)) = 0 := by
      rw [Matrix.mulVec, dotProduct]
      have hdot : (∑ x : Fin (2 * n + 1),
          oddSympAugMatrix n (Fin.last (2 * n)) x * v' x) = parity v' := by
        rw [parity_eq_dotProduct_allOnes, dotProduct]
        refine Finset.sum_congr rfl fun x _ ↦ by simp [mul_comm]
      rw [hdot, hv'_p]
    ext t
    have ht := congrFun h1 t
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hlast,
      mul_zero, add_zero] at ht
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    convert ht using 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mulVec, dotProduct, sympProjMat]
  have hP_v : sympProjMat n (2 * n + 2) *ᵥ v = sympProjMat n (2 * n + 1) *ᵥ v' := by
    have hc0 : sympProjMat n (2 * n + 2) *ᵥ (c • allOnes (2 * n + 2)) = 0 := by
      rw [Matrix.mulVec_smul, sympProjMat_mulVec_allOnes (by omega), smul_zero]
    have hv_eq : sympProjMat n (2 * n + 2) *ᵥ v = sympProjMat n (2 * n + 2) *ᵥ v₀ := by
      rw [show v₀ = v + c • allOnes (2 * n + 2) from rfl, Matrix.mulVec_add, hc0, add_zero]
    rw [hv_eq]
    ext i
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_castSucc,
      hv₀_last, mul_zero, add_zero]
    rfl
  rw [← Matrix.mulVec_mulVec, hP_v]
  ext r
  induction r using Fin.lastCases with
  | last =>
    rw [Matrix.mulVec, dotProduct]
    simp_rw [sympDualMat_even_last, zero_mul, Finset.sum_const_zero]
    exact hv₀_last.symm
  | cast t =>
    have ht := congrFun hQP_odd t
    rw [← Matrix.mulVec_mulVec] at ht
    have hrow : ∀ j : Fin (2 * n),
        sympDualMat n (2 * n + 2) t.castSucc j = sympDualMat n (2 * n + 1) t j := fun j ↦ by
      simp [sympDualMat, Matrix.mul_apply, Function.swap, sympProjMat]
    rw [Matrix.mulVec, dotProduct, show (∑ j : Fin (2 * n),
        sympDualMat n (2 * n + 2) t.castSucc j * (sympProjMat n (2 * n + 1) *ᵥ v') j) =
        (sympDualMat n (2 * n + 1) *ᵥ (sympProjMat n (2 * n + 1) *ᵥ v')) t from by
      rw [Matrix.mulVec, dotProduct]; simp_rw [hrow], ht]

private lemma mem_symplecticGroup_evenQuot (n : ℕ)
    {A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)}
    (hA : A ∈ Matrix.orthogonalGroup (Fin (2 * n + 2)) (ZMod 2)) :
    Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm
        (sympProjMat n (2 * n + 2) * A * sympDualMat n (2 * n + 2)) ∈
      Matrix.symplecticGroup (Fin n) (ZMod 2) := by
  rw [mem_symplecticGroup_reindex_iff_blockHyperbolic]
  let M := sympProjMat n (2 * n + 2) * A * sympDualMat n (2 * n + 2)
  have hvec : ∀ x : Fin (2 * n) → ZMod 2,
      (Mᵀ * Matrix.blockHyperbolic (ZMod 2) n * M) *ᵥ x =
        Matrix.blockHyperbolic (ZMod 2) n *ᵥ x := by
    intro x
    let v := A *ᵥ (sympDualMat n (2 * n + 2) *ᵥ x)
    have hv_p : parity v = 0 := by
      rw [parity_mulVec_of_mem_orthogonalGroup hA, parity_sympDualMat_mulVec (by omega)]
    have hQP := sympDualMat_mul_proj_mulVec_of_even n hv_p
    have hAtA : Aᵀ * A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (2 * n + 2)) (ZMod 2)).mp hA
    have hAt1 : Aᵀ *ᵥ allOnes (2 * n + 2) = allOnes (2 * n + 2) :=
      mulVec_allOnes_eq_of_mem_orthogonalGroup (Matrix.transpose_mem_unitaryGroup_iff.mpr hA)
    have hMt : Mᵀ = Matrix.blockHyperbolic (ZMod 2) n * sympProjMat n (2 * n + 2) * Aᵀ *
        (sympProjMat n (2 * n + 2))ᵀ := by
      simp only [M, sympDualMat, Matrix.transpose_mul, Matrix.transpose_transpose,
        (Matrix.isSymm_blockHyperbolic (ZMod 2) n).eq, Matrix.mul_assoc]
    calc
      (Mᵀ * Matrix.blockHyperbolic (ZMod 2) n * M) *ᵥ x
          = Mᵀ *ᵥ (Matrix.blockHyperbolic (ZMod 2) n *ᵥ (M *ᵥ x)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (Matrix.blockHyperbolic (ZMod 2) n * sympProjMat n (2 * n + 2) * Aᵀ) *ᵥ
            ((sympDualMat n (2 * n + 2) * sympProjMat n (2 * n + 2)) *ᵥ v) := by
          rw [hMt]; simp only [M, v, sympDualMat, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (Matrix.blockHyperbolic (ZMod 2) n * sympProjMat n (2 * n + 2) * Aᵀ) *ᵥ
            (v + v (Fin.last (2 * n + 1)) • allOnes (2 * n + 2)) := by rw [hQP]
      _ = Matrix.blockHyperbolic (ZMod 2) n *ᵥ
            ((sympProjMat n (2 * n + 2) *ᵥ ((Aᵀ * A) *ᵥ (sympDualMat n (2 * n + 2) *ᵥ x))) +
              v (Fin.last (2 * n + 1)) •
                (sympProjMat n (2 * n + 2) *ᵥ (Aᵀ *ᵥ allOnes (2 * n + 2)))) := by
          simp only [v, Matrix.mulVec_add, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
            Matrix.mul_assoc]
      _ = Matrix.blockHyperbolic (ZMod 2) n *ᵥ x := by
          rw [hAtA, Matrix.one_mulVec, Matrix.mulVec_mulVec, sympProjMat_mul_dual (by omega),
            Matrix.one_mulVec, hAt1, sympProjMat_mulVec_allOnes (by omega), smul_zero, add_zero]
  ext i j
  simpa [M, Matrix.mulVec_single_one] using congrFun (hvec (Pi.single j 1)) i

/-- The canonical quotient homomorphism
$\mathrm{O}(2n + 2, \mathbb{F}_2) \to^* \mathrm{Sp}_{2n}(\mathbb{F}_2)$ induced on
$E_{2n+2} / \langle \mathbf{1}_{2n+2} \rangle$. -/
def orthogonalEvenQuotientHom (n : ℕ) :
    Matrix.orthogonalGroup (Fin (2 * n + 2)) (ZMod 2) →*
      Matrix.symplecticGroup (Fin n) (ZMod 2) where
  toFun A :=
    ⟨Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm
        (sympProjMat n (2 * n + 2) * (A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *
          sympDualMat n (2 * n + 2)),
      mem_symplecticGroup_evenQuot n A.2⟩
  map_one' := by
    refine Subtype.ext ?_
    change Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm
        (sympProjMat n (2 * n + 2) * 1 * sympDualMat n (2 * n + 2)) = 1
    rw [Matrix.mul_one, sympProjMat_mul_dual (by omega)]
    ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
  map_mul' A B := by
    refine Subtype.ext ?_
    change Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm
        (sympProjMat n (2 * n + 2) *
          ((A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *
            (B : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2))) *
          sympDualMat n (2 * n + 2)) =
      Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm
          (sympProjMat n (2 * n + 2) *
            (A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *
            sympDualMat n (2 * n + 2)) *
        Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm
          (sympProjMat n (2 * n + 2) *
            (B : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *
            sympDualMat n (2 * n + 2))
    rw [← reindex_twoMul_symm_mul]
    congr 1
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    let v := (B : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *ᵥ
      (sympDualMat n (2 * n + 2) *ᵥ x)
    have hv_p : parity v = 0 := by
      rw [parity_mulVec_of_mem_orthogonalGroup B.2, parity_sympDualMat_mulVec (by omega)]
    have hQP := sympDualMat_mul_proj_mulVec_of_even n hv_p
    have hA1 : (A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *ᵥ
        allOnes (2 * n + 2) = allOnes (2 * n + 2) :=
      mulVec_allOnes_eq_of_mem_orthogonalGroup A.2
    calc
      (sympProjMat n (2 * n + 2) *
          ((A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *
            (B : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2))) *
          sympDualMat n (2 * n + 2)) *ᵥ x
          = sympProjMat n (2 * n + 2) *ᵥ
              ((A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *ᵥ v) := by
            simp only [v, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = sympProjMat n (2 * n + 2) *ᵥ
            ((A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *ᵥ
              (v + v (Fin.last (2 * n + 1)) • allOnes (2 * n + 2))) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, hA1, Matrix.mulVec_add, Matrix.mulVec_smul,
            sympProjMat_mulVec_allOnes (by omega), smul_zero, add_zero]
      _ = ((sympProjMat n (2 * n + 2) *
              (A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *
              sympDualMat n (2 * n + 2)) *
            (sympProjMat n (2 * n + 2) *
              (B : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *
              sympDualMat n (2 * n + 2))) *ᵥ x := by
          rw [← hQP]; simp only [v, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Splitting homomorphism
$\mathrm{Sp}_{2n}(\mathbb{F}_2) \to^* \mathrm{O}(2n + 2, \mathbb{F}_2)$ given by extending
`orthogonalOddEquivSymplectic` via `orthogonalBlockSucc`. -/
def symplecticToOrthogonalEvenHom (n : ℕ) :
    Matrix.symplecticGroup (Fin n) (ZMod 2) →*
      Matrix.orthogonalGroup (Fin (2 * n + 2)) (ZMod 2) :=
  (TauCeti.orthogonalBlockSucc (ZMod 2) (2 * n + 1)).comp
    (orthogonalOddEquivSymplectic n).symm.toMonoidHom

/-- Pointwise section identity: `orthogonalEvenQuotientHom n` is a left inverse to
`symplecticToOrthogonalEvenHom n`. -/
@[simp]
theorem orthogonalEvenQuotientHom_symplecticToOrthogonalEvenHom (n : ℕ)
    (S : Matrix.symplecticGroup (Fin n) (ZMod 2)) :
    orthogonalEvenQuotientHom n (symplecticToOrthogonalEvenHom n S) = S := by
  let A₀ := (orthogonalOddEquivSymplectic n).symm S
  have hmat :
      sympProjMat n (2 * n + 2) *
          ((symplecticToOrthogonalEvenHom n S :
            Matrix.orthogonalGroup (Fin (2 * n + 2)) (ZMod 2)) :
            Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *
          sympDualMat n (2 * n + 2) =
        sympProjMat n (2 * n + 1) *
          (A₀ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2)) *
          sympDualMat n (2 * n + 1) := by
    have hblock :
        ((symplecticToOrthogonalEvenHom n S :
          Matrix.orthogonalGroup (Fin (2 * n + 2)) (ZMod 2)) :
          Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) =
          Matrix.blockSucc (A₀ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2)) :=
      TauCeti.coe_orthogonalBlockSucc (ZMod 2) (2 * n + 1) A₀
    rw [hblock]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, sympDualMat_even_last,
      mul_zero, add_zero]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hrow : (sympProjMat n (2 * n + 2) *
          Matrix.blockSucc (A₀ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2))) i
          c.castSucc =
        (sympProjMat n (2 * n + 1) *
          (A₀ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2))) i c := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]; simp [sympProjMat]
    have hdual : sympDualMat n (2 * n + 2) c.castSucc j = sympDualMat n (2 * n + 1) c j := by
      simp [sympDualMat, Matrix.mul_apply, Function.swap, sympProjMat]
    rw [hrow, hdual]
  have hS : orthogonalOddEquivSymplectic n A₀ = S :=
    (orthogonalOddEquivSymplectic n).apply_symm_apply S
  refine Subtype.ext ?_
  calc
    ((orthogonalEvenQuotientHom n (symplecticToOrthogonalEvenHom n S) :
        Matrix.symplecticGroup (Fin n) (ZMod 2)) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2))
        = Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm
            (sympProjMat n (2 * n + 2) *
              ((symplecticToOrthogonalEvenHom n S :
                Matrix.orthogonalGroup (Fin (2 * n + 2)) (ZMod 2)) :
                Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *
              sympDualMat n (2 * n + 2)) := rfl
    _ = Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm
          (sympProjMat n (2 * n + 1) *
            (A₀ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (ZMod 2)) *
            sympDualMat n (2 * n + 1)) := by rw [hmat]
    _ = ((orthogonalOddEquivSymplectic n A₀ : Matrix.symplecticGroup (Fin n) (ZMod 2)) :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) := rfl
    _ = (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) := congrArg Subtype.val hS

/-- Composition identity: `orthogonalEvenQuotientHom n ∘ symplecticToOrthogonalEvenHom n = id`. -/
theorem orthogonalEvenQuotientHom_comp_symplecticToOrthogonalEvenHom (n : ℕ) :
    (orthogonalEvenQuotientHom n).comp (symplecticToOrthogonalEvenHom n) = MonoidHom.id _ :=
  MonoidHom.ext (orthogonalEvenQuotientHom_symplecticToOrthogonalEvenHom n)

/-- `orthogonalEvenQuotientHom n` is surjective onto `Matrix.symplecticGroup (Fin n) (ZMod 2)`. -/
theorem orthogonalEvenQuotientHom_surjective (n : ℕ) :
    Function.Surjective (orthogonalEvenQuotientHom n) :=
  fun S ↦ ⟨symplecticToOrthogonalEvenHom n S,
    orthogonalEvenQuotientHom_symplecticToOrthogonalEvenHom n S⟩

/-- `symplecticToOrthogonalEvenHom n` is injective. -/
theorem symplecticToOrthogonalEvenHom_injective (n : ℕ) :
    Function.Injective (symplecticToOrthogonalEvenHom n) :=
  Function.LeftInverse.injective (orthogonalEvenQuotientHom_symplecticToOrthogonalEvenHom n)

private def eLastEven (n : ℕ) : Fin (2 * n + 2) → ZMod 2 :=
  Pi.single (Fin.last (2 * n + 1)) 1

private lemma parity_eLastEven (n : ℕ) : parity (eLastEven n) = 1 :=
  parity_single (Fin.last (2 * n + 1))

private def evenKerMatrix (n : ℕ) (w : Fin (2 * n + 2) → ZMod 2) :
    Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2) :=
  1 + Matrix.vecMulVec (w + eLastEven n) (allOnes (2 * n + 2)) +
    Matrix.vecMulVec (allOnes (2 * n + 2)) (w + eLastEven n) +
    ((w + eLastEven n) ⬝ᵥ eLastEven n) •
      Matrix.vecMulVec (allOnes (2 * n + 2)) (allOnes (2 * n + 2))

private lemma evenKerMatrix_mulVec_of_even (n : ℕ) (w : Fin (2 * n + 2) → ZMod 2)
    {v : Fin (2 * n + 2) → ZMod 2} (hv : parity v = 0) :
    evenKerMatrix n w *ᵥ v = v + ((w + eLastEven n) ⬝ᵥ v) • allOnes (2 * n + 2) := by
  have h1v : allOnes (2 * n + 2) ⬝ᵥ v = 0 := by
    rw [dotProduct_comm, ← parity_eq_dotProduct_allOnes, hv]
  dsimp only [evenKerMatrix]
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    h1v, zero_smul, add_zero, op_smul_eq_smul, smul_zero]

private lemma evenKerMatrix_mulVec_eLast (n : ℕ) (w : Fin (2 * n + 2) → ZMod 2) :
    evenKerMatrix n w *ᵥ eLastEven n = w := by
  have h1e : allOnes (2 * n + 2) ⬝ᵥ eLastEven n = 1 := by
    rw [dotProduct_comm, ← parity_eq_dotProduct_allOnes, parity_eLastEven]
  dsimp only [evenKerMatrix]
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    h1e, one_smul, op_smul_eq_smul]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, allOnes_apply, mul_one]
  have hz := zmodTwo_add_self ((w + eLastEven n) ⬝ᵥ eLastEven n)
  calc
    eLastEven n i + (w i + eLastEven n i) + (w + eLastEven n) ⬝ᵥ eLastEven n +
        (w + eLastEven n) ⬝ᵥ eLastEven n
        = w i + (eLastEven n i + eLastEven n i) +
            ((w + eLastEven n) ⬝ᵥ eLastEven n + (w + eLastEven n) ⬝ᵥ eLastEven n) := by ring
    _ = w i := by rw [zmodTwo_add_self, hz, add_zero, add_zero]

private lemma evenKerMatrix_mem_orthogonalGroup (n : ℕ) {w : Fin (2 * n + 2) → ZMod 2}
    (hw : parity w = 1) :
    evenKerMatrix n w ∈ Matrix.orthogonalGroup (Fin (2 * n + 2)) (ZMod 2) := by
  let a := w + eLastEven n
  let c := a ⬝ᵥ eLastEven n
  let N := Matrix.vecMulVec a (allOnes (2 * n + 2)) +
    Matrix.vecMulVec (allOnes (2 * n + 2)) a +
    c • Matrix.vecMulVec (allOnes (2 * n + 2)) (allOnes (2 * n + 2))
  have hker_eq : evenKerMatrix n w = 1 + N := by
    simp only [evenKerMatrix, N, a, c, add_assoc]
  have hsymm : (evenKerMatrix n w)ᵀ = evenKerMatrix n w := by
    rw [hker_eq]
    simp only [N, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.transpose_vecMulVec]
    rw [add_comm (Matrix.vecMulVec (allOnes (2 * n + 2)) a)]
  have ha1 : allOnes (2 * n + 2) ⬝ᵥ a = 0 := by
    rw [dotProduct_comm, ← parity_eq_dotProduct_allOnes, parity_add, hw, parity_eLastEven,
      zmodTwo_add_self]
  have h11 : allOnes (2 * n + 2) ⬝ᵥ allOnes (2 * n + 2) = 0 := by
    rw [← parity_def, show 2 * n + 2 = 2 * (n + 1) from by ring, parity_allOnes_two_mul]
  have haa : a ⬝ᵥ a = 0 := by
    rw [← parity_def, parity_add, hw, parity_eLastEven, zmodTwo_add_self]
  have hN2 : N * N = 0 := by
    simp only [N, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.vecMulVec_mul_vecMulVec, ha1, h11, haa, dotProduct_comm a (allOnes (2 * n + 2)),
      zero_smul, Matrix.vecMulVec_zero, smul_zero, add_zero]
  have hNadd : N + N = 0 := by ext i j; exact zmodTwo_add_self _
  rw [Matrix.mem_orthogonalGroup_iff (Fin (2 * n + 2)) (ZMod 2), hsymm, hker_eq,
    add_mul, Matrix.one_mul, mul_add N 1 N, Matrix.mul_one, ← add_assoc, add_assoc 1, hN2,
    add_zero, hNadd, add_zero]

private lemma evenKerMatrix_quot_eq_one (n : ℕ) {w : Fin (2 * n + 2) → ZMod 2}
    (hw : parity w = 1) :
    orthogonalEvenQuotientHom n
      ⟨evenKerMatrix n w, evenKerMatrix_mem_orthogonalGroup n hw⟩ = 1 := by
  refine Subtype.ext ?_
  change Matrix.reindex _ _
    (sympProjMat n (2 * n + 2) * evenKerMatrix n w * sympDualMat n (2 * n + 2)) = 1
  have hmat : sympProjMat n (2 * n + 2) * evenKerMatrix n w * sympDualMat n (2 * n + 2) = 1 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    let u := sympDualMat n (2 * n + 2) *ᵥ x
    have hu : parity u = 0 := parity_sympDualMat_mulVec (by omega) x
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change sympProjMat n (2 * n + 2) *ᵥ (evenKerMatrix n w *ᵥ u) = 1 *ᵥ x
    rw [evenKerMatrix_mulVec_of_even n w hu, Matrix.mulVec_add, Matrix.mulVec_smul,
      sympProjMat_mulVec_allOnes (by omega), smul_zero, add_zero, Matrix.mulVec_mulVec,
      sympProjMat_mul_dual (by omega)]
  rw [hmat]
  ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]

private lemma eq_evenKerMatrix_of_quot_eq_one (n : ℕ)
    {A : Matrix.orthogonalGroup (Fin (2 * n + 2)) (ZMod 2)}
    (hA : orthogonalEvenQuotientHom n A = 1) :
    (A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) =
      evenKerMatrix n
        ((A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *ᵥ eLastEven n) := by
  let w := (A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *ᵥ eLastEven n
  have hw : parity w = 1 := by rw [parity_mulVec_of_mem_orthogonalGroup A.2, parity_eLastEven]
  have hPAQ : sympProjMat n (2 * n + 2) *
      (A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *
      sympDualMat n (2 * n + 2) = 1 := by
    have hre := congrArg Subtype.val hA
    change Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm
        (sympProjMat n (2 * n + 2) *
          (A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *
          sympDualMat n (2 * n + 2)) = 1 at hre
    apply (Matrix.reindex (Matrix.finSumEquivTwoMul n).symm
      (Matrix.finSumEquivTwoMul n).symm).injective
    rw [hre]; ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
  have hAv (v : Fin (2 * n + 2) → ZMod 2) (hv : parity v = 0) :
      (A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *ᵥ v =
        v + ((w + eLastEven n) ⬝ᵥ v) • allOnes (2 * n + 2) := by
    let Av := (A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *ᵥ v
    have hAv_p : parity Av = 0 := by rw [parity_mulVec_of_mem_orthogonalGroup A.2, hv]
    have hP_Av : sympProjMat n (2 * n + 2) *ᵥ Av = sympProjMat n (2 * n + 2) *ᵥ v := by
      have hQP := sympDualMat_mul_proj_mulVec_of_even n hv
      calc
        sympProjMat n (2 * n + 2) *ᵥ Av
            = sympProjMat n (2 * n + 2) *ᵥ
                ((A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *ᵥ
                  (v + v (Fin.last (2 * n + 1)) • allOnes (2 * n + 2))) := by
              rw [Matrix.mulVec_add, Matrix.mulVec_smul,
                mulVec_allOnes_eq_of_mem_orthogonalGroup A.2, Matrix.mulVec_add,
                Matrix.mulVec_smul, sympProjMat_mulVec_allOnes (by omega), smul_zero, add_zero]
        _ = (sympProjMat n (2 * n + 2) *
              (A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *
              sympDualMat n (2 * n + 2)) *ᵥ (sympProjMat n (2 * n + 2) *ᵥ v) := by
            rw [← hQP]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = sympProjMat n (2 * n + 2) *ᵥ v := by rw [hPAQ, Matrix.one_mulVec]
    have hdiff_p : parity (Av + v) = 0 := by rw [parity_add, hAv_p, hv, add_zero]
    have hQP_diff := sympDualMat_mul_proj_mulVec_of_even n hdiff_p
    have hP_diff : sympProjMat n (2 * n + 2) *ᵥ (Av + v) = 0 := by
      rw [Matrix.mulVec_add, hP_Av]; ext i; exact zmodTwo_add_self _
    rw [← Matrix.mulVec_mulVec, hP_diff, Matrix.mulVec_zero] at hQP_diff
    let c : ZMod 2 := (Av + v) (Fin.last (2 * n + 1))
    have hAv_eq : Av = v + c • allOnes (2 * n + 2) := by
      ext i
      have hi := congrFun hQP_diff.symm i
      simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, allOnes_apply] at hi ⊢
      have hsub := congrArg (Av i + ·) hi
      rw [add_zero] at hsub
      have hlhs : Av i + (Av i + v i + c * 1) = v i + c * 1 := by
        rw [← add_assoc (Av i), ← add_assoc (Av i), zmodTwo_add_self, zero_add]
      exact hsub.symm.trans hlhs
    have hdot : w ⬝ᵥ Av = eLastEven n ⬝ᵥ v :=
      Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp A.2 (eLastEven n) v
    have hc : c = (w + eLastEven n) ⬝ᵥ v := by
      have hw1 : w ⬝ᵥ allOnes (2 * n + 2) = 1 := by rw [← parity_eq_dotProduct_allOnes, hw]
      rw [hAv_eq, dotProduct_add, dotProduct_smul, hw1, smul_eq_mul, mul_one] at hdot
      have hadd := congrArg (w ⬝ᵥ v + ·) hdot
      rw [← add_assoc, zmodTwo_add_self, zero_add] at hadd
      rw [add_dotProduct]; exact hadd
    change Av = _; rw [hAv_eq, hc]
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  let vx := x + parity x • eLastEven n
  have hvx : parity vx = 0 := by
    rw [parity_add]
    conv_lhs => rhs; rw [parity_eq_dotProduct_allOnes, smul_dotProduct,
      ← parity_eq_dotProduct_allOnes, parity_eLastEven, smul_eq_mul, mul_one]
    exact zmodTwo_add_self (parity x)
  have hx_dec : x = vx + parity x • eLastEven n := by
    ext i; simp only [vx, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [add_assoc, zmodTwo_add_self, add_zero]
  have hL : (A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *ᵥ x =
      (A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *ᵥ vx +
        parity x • ((A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *ᵥ eLastEven n) := by
    rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add, ← hx_dec]
  have hR : evenKerMatrix n w *ᵥ x =
      evenKerMatrix n w *ᵥ vx + parity x • (evenKerMatrix n w *ᵥ eLastEven n) := by
    rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add, ← hx_dec]
  rw [hL, hR, hAv vx hvx, evenKerMatrix_mulVec_of_even n w hvx, evenKerMatrix_mulVec_eLast n w]

/-- Every fiber `{A : O(2n + 2, F_2) // orthogonalEvenQuotientHom n A = S}` has cardinality
$2^{2n + 1}$. -/
theorem natCard_fiber_orthogonalEvenQuotientHom (n : ℕ)
    (S : Matrix.symplecticGroup (Fin n) (ZMod 2)) :
    Nat.card {A : Matrix.orthogonalGroup (Fin (2 * n + 2)) (ZMod 2) //
      orthogonalEvenQuotientHom n A = S} = 2 ^ (2 * n + 1) := by
  let A₀ := symplecticToOrthogonalEvenHom n S
  have hA₀ : orthogonalEvenQuotientHom n A₀ = S :=
    orthogonalEvenQuotientHom_symplecticToOrthogonalEvenHom n S
  let φ₁ :
      {A : Matrix.orthogonalGroup (Fin (2 * n + 2)) (ZMod 2) //
          orthogonalEvenQuotientHom n A = S} ≃
        {K : Matrix.orthogonalGroup (Fin (2 * n + 2)) (ZMod 2) //
          orthogonalEvenQuotientHom n K = 1} :=
    { toFun := fun A ↦ ⟨A.1 * A₀⁻¹, by rw [map_mul, map_inv, A.2, hA₀, mul_inv_cancel]⟩
      invFun := fun K ↦ ⟨K.1 * A₀, by rw [map_mul, K.2, hA₀, one_mul]⟩
      left_inv := fun A ↦ Subtype.ext (inv_mul_cancel_right A.1 A₀)
      right_inv := fun K ↦ Subtype.ext (mul_inv_cancel_right K.1 A₀) }
  let φ₂ :
      {K : Matrix.orthogonalGroup (Fin (2 * n + 2)) (ZMod 2) //
          orthogonalEvenQuotientHom n K = 1} ≃
        oddParitySet (2 * n + 2) :=
    { toFun := fun K ↦ ⟨(K.1 : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *ᵥ
        eLastEven n, by
        rw [mem_oddParitySet_iff, parity_mulVec_of_mem_orthogonalGroup K.1.2, parity_eLastEven]⟩
      invFun := fun w ↦
        ⟨⟨evenKerMatrix n w.1, evenKerMatrix_mem_orthogonalGroup n (mem_oddParitySet_iff.mp w.2)⟩,
          evenKerMatrix_quot_eq_one n (mem_oddParitySet_iff.mp w.2)⟩
      left_inv := fun K ↦
        Subtype.ext (Subtype.ext (eq_evenKerMatrix_of_quot_eq_one n K.2).symm)
      right_inv := fun w ↦ Subtype.ext (evenKerMatrix_mulVec_eLast n w.1) }
  rw [Nat.card_congr (φ₁.trans φ₂), natCard_oddParitySet (2 * n + 2) (by omega)]; simp

/-- In even dimension `2 * n`, the cardinality of `Matrix.orthogonalGroup (Fin (2 * n)) (ZMod 2)`
equals `binaryOrthogonalOrder (2 * n)`. -/
theorem natCard_orthogonalGroup_even (n : ℕ) :
    Nat.card (Matrix.orthogonalGroup (Fin (2 * n)) (ZMod 2)) =
      binaryOrthogonalOrder (2 * n) := by
  cases n with
  | zero =>
    rw [binaryOrthogonalOrder_zero]
    let _ : Unique (Matrix.orthogonalGroup (Fin (2 * 0)) (ZMod 2)) :=
      { default := 1
        uniq := fun A ↦ Subtype.ext (Matrix.ext fun i _ ↦ Fin.elim0 i) }
    exact Nat.card_unique
  | succ m =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring]
    have : Fintype (Matrix.symplecticGroup (Fin m) (ZMod 2)) := Fintype.ofFinite _
    let φ :
        Matrix.orthogonalGroup (Fin (2 * m + 2)) (ZMod 2) ≃
          (S : Matrix.symplecticGroup (Fin m) (ZMod 2)) ×
            {A : Matrix.orthogonalGroup (Fin (2 * m + 2)) (ZMod 2) //
              orthogonalEvenQuotientHom m A = S} :=
      { toFun := fun A ↦ ⟨orthogonalEvenQuotientHom m A, A, rfl⟩
        invFun := fun p ↦ p.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, _, rfl⟩ ↦ rfl }
    rw [Nat.card_congr φ, Nat.card_sigma]
    simp_rw [natCard_fiber_orthogonalEvenQuotientHom]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      PaperLib.Matrix.SymplecticGroup.natCard_eq (K := ZMod 2) m, ZMod.card, smul_eq_mul, mul_comm,
      binaryOrthogonalOrder_even_eq_mul_symplectic]

/-- For `1 ≤ n`,
$|\mathrm{O}(2n, \mathbb{F}_2)| \cdot (4^n - 1) = |\mathrm{Sp}_{2n}(\mathbb{F}_2)|$. -/
theorem natCard_orthogonalGroup_even_mul_sub (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (Matrix.orthogonalGroup (Fin (2 * n)) (ZMod 2)) * (4 ^ n - 1) =
      symplecticGroupOrder 2 n := by
  rw [natCard_orthogonalGroup_even, binaryOrthogonalOrder_two_mul, symplecticGroupOrder_def]
  have hIcc : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have hnot : n ∉ Finset.Ico 1 n := by simp
  have hprod : (∏ k ∈ Finset.Icc 1 n, (2 ^ (2 * k) - 1)) =
      (∏ i ∈ Finset.Ico 1 n, (4 ^ i - 1)) * (4 ^ n - 1) := by
    rw [hIcc, Finset.prod_insert hnot, mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun k _ ↦ by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    · rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  rw [hprod, mul_assoc]

/-- The $2n \times (2n + 2)$ projection matrix with rows `sympHyperplaneRow n (2 * n + 2) i`. -/
def evenSympProjMatrix (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n + 2)) (ZMod 2) :=
  sympProjMat n (2 * n + 2)

/-- Definitional unfolding of `evenSympProjMatrix`. -/
theorem evenSympProjMatrix_def (n : ℕ) :
    evenSympProjMatrix n = Matrix.of fun i t ↦ sympHyperplaneRow n (2 * n + 2) i t := by rfl

/-- Entry evaluation of `evenSympProjMatrix`. -/
@[simp, grind =]
theorem evenSympProjMatrix_apply (n : ℕ) (i : Fin (2 * n)) (t : Fin (2 * n + 2)) :
    evenSympProjMatrix n i t = sympHyperplaneRow n (2 * n + 2) i t := by rfl

/-- The $(2n + 2) \times 2n$ symplectic dual matrix `(evenSympProjMatrix n)ᵀ * blockHyperbolic`.
-/
def evenSympDualMatrix (n : ℕ) : Matrix (Fin (2 * n + 2)) (Fin (2 * n)) (ZMod 2) :=
  sympDualMat n (2 * n + 2)

/-- Definitional unfolding of `evenSympDualMatrix`. -/
theorem evenSympDualMatrix_def (n : ℕ) :
    evenSympDualMatrix n = (evenSympProjMatrix n)ᵀ * Matrix.blockHyperbolic (ZMod 2) n := by rfl

/-- Right-inverse relation `evenSympProjMatrix n * evenSympDualMatrix n = 1`. -/
theorem evenSympProjMatrix_mul_dual (n : ℕ) :
    evenSympProjMatrix n * evenSympDualMatrix n = 1 :=
  sympProjMat_mul_dual (by omega)

/-- `evenSympProjMatrix n` annihilates `allOnes (2 * n + 2)`. -/
theorem evenSympProjMatrix_mulVec_allOnes (n : ℕ) :
    evenSympProjMatrix n *ᵥ allOnes (2 * n + 2) = 0 :=
  sympProjMat_mulVec_allOnes (by omega)

/-- Every vector in the image of `evenSympDualMatrix n` has even parity. -/
theorem parity_evenSympDualMatrix_mulVec (n : ℕ) (x : Fin (2 * n) → ZMod 2) :
    parity (evenSympDualMatrix n *ᵥ x) = 0 :=
  parity_sympDualMat_mulVec (by omega) x

/-- Reconstruction identity on even-parity vectors `v : Fin (2 * n + 2) → ZMod 2`:
`(evenSympDualMatrix n * evenSympProjMatrix n) *ᵥ v = v + v (Fin.last (2 * n + 1)) • 1`. -/
theorem evenSympDualMatrix_mul_proj_mulVec_of_even (n : ℕ)
    {v : Fin (2 * n + 2) → ZMod 2} (hv : parity v = 0) :
    (evenSympDualMatrix n * evenSympProjMatrix n) *ᵥ v =
      v + v (Fin.last (2 * n + 1)) • allOnes (2 * n + 2) :=
  sympDualMat_mul_proj_mulVec_of_even n hv

/-- Underlying matrix of `orthogonalEvenQuotientHom n A`. -/
@[simp, grind =]
theorem coe_orthogonalEvenQuotientHom (n : ℕ)
    (A : Matrix.orthogonalGroup (Fin (2 * n + 2)) (ZMod 2)) :
    ((orthogonalEvenQuotientHom n A : Matrix.symplecticGroup (Fin n) (ZMod 2)) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) =
      Matrix.reindex (Matrix.finSumEquivTwoMul n).symm (Matrix.finSumEquivTwoMul n).symm
        (evenSympProjMatrix n * (A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) (ZMod 2)) *
          evenSympDualMatrix n) := by rfl

end EvenQuotient

end Matrix.SymplecticGroup
