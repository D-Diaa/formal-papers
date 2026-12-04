/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.BoxComplement
public import PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter.DotEsymm

import PaperLib.Combinatorics.SymmetricFunction.ExtendedSchur.Laurent
import TauCeti.Combinatorics.Young.BoxShuffle

/-!
# Classical Dual Jacobi--Trudi Identities (`Bₙ`, `Cₙ`, `Dₙ`)

Classical dual Jacobi--Trudi (Nägelsbach--Kostka) determinant identities expressing the
division-free Weyl characters of types `Bₙ` (`SO(2n+1)`), `Cₙ` (`Sp(2n)`), and `Dₙ` (`O(2n)`)
as `k × k` determinants in the self-dual elementary symmetric evaluations `dotEsymm` over every
commutative ring `K` (plus the `1/2` field form in type `Dₙ` when `2 ≠ 0`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `WeylCharacter.spCharacter_eq_det_dotEsymm`: Symplectic (`Cₙ`, `Sp(2n)`) dual Jacobi--Trudi
  determinant identity over any commutative ring `K`.
* `WeylCharacter.soOddCharacter_eq_det_dotEsymm`: Odd-orthogonal (`Bₙ`, `SO(2n+1)`) dual
  Jacobi--Trudi determinant identity over any commutative ring `K`.
* `WeylCharacter.two_mul_oEvenCharacter_eq_det_dotEsymm`: Even-orthogonal (`Dₙ`, `O(2n)`) dual
  Jacobi--Trudi determinant identity (cleared-denominator integer form) over any commutative ring.
* `WeylCharacter.oEvenCharacter_eq_half_det_dotEsymm`: Even-orthogonal (`Dₙ`, `O(2n)`) dual
  Jacobi--Trudi determinant identity over any field `K` with `2 ≠ 0`.
* `WeylCharacter.dualJacobiTrudi_witness_two_one`,
  `WeylCharacter.dualJacobiTrudi_witness_one_zero`: Concrete rank-`2` (`n = 2, k = 2`) witnesses
  over `ℚˣ`.

## References

* K. Koike and I. Terada, *Young-diagrammatic methods for the representation theory of the
  classical groups of type $B_n$, $C_n$, $D_n$*, J. Algebra 107 (1987), 466--511,
  doi:10.1016/0021-8693(87)90099-8.
* W. Fulton and J. Harris, *Representation Theory: A First Course*, Springer, 2004 (orig. 1991),
  doi:10.1007/978-1-4612-0979-9.
* H. Weyl, *The Classical Groups: Their Invariants and Representations*, Princeton University
  Press, 1947 (orig. 1939), doi:10.1515/9781400883905.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, doi:10.1093/oso/9780198534891.001.0001.
-/

public section

namespace WeylCharacter

open Finset TauCeti PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter

/-! ## Section 1: Classical Dual Jacobi--Trudi Identities (`Bₙ`, `Cₙ`, `Dₙ`) -/

section ClassicalDualJacobiTrudi

private theorem block_annihilation_det {R : Type*} [CommRing R] {n k : ℕ}
    (A : Matrix (Fin k) (Fin (n + k)) R) (B : Matrix (Fin (n + k)) (Fin n) R)
    (τ : Equiv.Perm (Fin (n + k)))
    (hAB : ∀ (r : Fin k) (b : Fin n), ∑ s : Fin (n + k), A r s * B s b = 0) :
    Equiv.Perm.sign τ •
      ((Matrix.of fun r c : Fin k ↦ A r (τ (Fin.natAdd n c))).det *
        (Matrix.of fun a b : Fin n ↦ B (Fin.castAdd k a) b).det) =
      (Matrix.of fun a b : Fin n ↦ B (τ (Fin.castAdd k a)) b).det *
        (Matrix.of fun r c : Fin k ↦ A r (Fin.natAdd n c)).det := by
  classical
  -- Step 1: Assemble the `(n + k) × (n + k)` block-bordered matrices `X_sq` and `Y_sq`.
  let e : Fin n ⊕ Fin k ≃ Fin (n + k) := finSumFinEquiv
  let X : Matrix (Fin n ⊕ Fin k) (Fin (n + k)) R := Matrix.of fun i s ↦
    match i with | Sum.inl a => if s = τ (Fin.castAdd k a) then 1 else 0 | Sum.inr r => A r s
  let Y : Matrix (Fin (n + k)) (Fin n ⊕ Fin k) R := Matrix.of fun s j ↦
    match j with | Sum.inl b => B s b | Sum.inr c => if s = Fin.natAdd n c then 1 else 0
  let X_sq := X.submatrix id e; let Y_sq := Y.submatrix e id
  -- Step 2: Expand `X_sq * Y_sq` into an upper-triangular block matrix using `A * B = 0`.
  have hXY : X_sq * Y_sq = Matrix.fromBlocks
      (Matrix.of fun a b : Fin n ↦ B (τ (Fin.castAdd k a)) b)
      (Matrix.of fun (a : Fin n) (c : Fin k) ↦
        if τ (Fin.castAdd k a) = Fin.natAdd n c then (1 : R) else 0)
      0 (Matrix.of fun r c : Fin k ↦ A r (Fin.natAdd n c)) := by
    ext i j; rw [Matrix.mul_apply]
    have hsum : (∑ t : Fin n ⊕ Fin k, X_sq i t * Y_sq t j) = ∑ s : Fin (n + k), X i s * Y s j :=
      Fintype.sum_equiv e _ (fun s ↦ X i s * Y s j) (fun _ ↦ rfl)
    rw [hsum]; cases i with
    | inl a => cases j with
      | inl b =>
        simp only [X, Y, Matrix.of_apply, Matrix.fromBlocks_apply₁₁]
        rw [Finset.sum_eq_single (τ (Fin.castAdd k a)) (fun _ _ hs ↦ by simp [hs])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      | inr c =>
        simp only [X, Y, Matrix.of_apply, Matrix.fromBlocks_apply₁₂]
        rw [Finset.sum_eq_single (τ (Fin.castAdd k a)) (fun _ _ hs ↦ by simp [hs])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    | inr r => cases j with
      | inl b => exact hAB r b
      | inr c =>
        simp only [X, Y, Matrix.of_apply, Matrix.fromBlocks_apply₂₂]
        rw [Finset.sum_eq_single (Fin.natAdd n c) (fun _ _ hs ↦ by simp [hs])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  have hdetXY : (X_sq * Y_sq).det =
      (Matrix.of fun a b : Fin n ↦ B (τ (Fin.castAdd k a)) b).det *
        (Matrix.of fun r c : Fin k ↦ A r (Fin.natAdd n c)).det := by
    rw [hXY, Matrix.det_fromBlocks_zero₂₁]
  -- Step 3: Compute `det Y_sq` directly and `det X_sq` after permuting columns by `τ`.
  have hdetY : Y_sq.det = (Matrix.of fun a b : Fin n ↦ B (Fin.castAdd k a) b).det := by
    have hYblk : Y_sq = Matrix.fromBlocks (Matrix.of fun a b : Fin n ↦ B (Fin.castAdd k a) b) 0
        (Matrix.of fun (r : Fin k) (b : Fin n) ↦ B (Fin.natAdd n r) b) 1 := by
      ext i j; cases i with
      | inl a => cases j with
        | inl b => rfl
        | inr c =>
          simp only [Y_sq, Y, e, Matrix.submatrix_apply, Matrix.of_apply, id_eq,
            finSumFinEquiv_apply_left, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
          rw [ite_eq_right fun h ↦ by have := congrArg Fin.val h; simp at this; omega]
      | inr r => cases j with
        | inl b => rfl
        | inr c =>
          simp only [Y_sq, Y, e, Matrix.submatrix_apply, Matrix.of_apply, id_eq,
            finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
          by_cases hrc : r = c
          · subst hrc; simp
          · simp [hrc, show Fin.natAdd n r ≠ Fin.natAdd n c from fun h ↦ hrc (by
              ext; have := congrArg Fin.val h; simp at this; omega)]
    rw [hYblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  let σ : Equiv.Perm (Fin n ⊕ Fin k) := e.trans (τ.trans e.symm)
  have hsign_eq : Equiv.Perm.sign σ = Equiv.Perm.sign τ := Equiv.Perm.sign_permCongr e.symm τ
  have hXperm : X_sq.submatrix id σ = Matrix.fromBlocks 1 0
      (Matrix.of fun (r : Fin k) (a : Fin n) ↦ A r (τ (Fin.castAdd k a)))
      (Matrix.of fun r c : Fin k ↦ A r (τ (Fin.natAdd n c))) := by
    ext i j; have heσ : e (σ j) = τ (e j) := by simp [σ]
    cases i with
    | inl a => cases j with
      | inl b =>
        simp only [X_sq, X, Matrix.submatrix_apply, id_eq, heσ, Matrix.of_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.one_apply, e, finSumFinEquiv_apply_left]
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab, show τ (Fin.castAdd k b) ≠ τ (Fin.castAdd k a) from fun h ↦
            hab (Fin.ext (by have := congrArg Fin.val (τ.injective h); simp at this; omega))]
      | inr c =>
        simp only [X_sq, X, Matrix.submatrix_apply, id_eq, heσ, Matrix.of_apply,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, e, finSumFinEquiv_apply_right]
        rw [ite_eq_right fun h ↦ by have := congrArg Fin.val (τ.injective h); simp at this; omega]
    | inr r => cases j <;> simp [X_sq, X, heσ, e]
  have hdetX : X_sq.det =
      Equiv.Perm.sign τ • (Matrix.of fun r c : Fin k ↦ A r (τ (Fin.natAdd n c))).det := by
    have h2 : (X_sq.submatrix id σ).det = Equiv.Perm.sign σ • X_sq.det := by
      rw [← Matrix.det_transpose, show (X_sq.submatrix id σ).transpose =
        X_sq.transpose.submatrix σ id by ext; rfl, Matrix.det_permute, Matrix.det_transpose,
        Units.smul_def, zsmul_eq_mul]
    rw [hXperm, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, hsign_eq] at h2
    have h3 := congrArg (Equiv.Perm.sign τ • ·) h2
    rw [smul_smul, Int.units_mul_self, one_smul] at h3; exact h3.symm
  -- Step 4: Equate `det X_sq * det Y_sq = det (X_sq * Y_sq)`.
  rw [Matrix.det_mul, hdetX, hdetY, smul_mul_assoc] at hdetXY; exact hdetXY

private theorem det_neg_one_pow_mul_rows_cols {R : Type*} [CommRing R] {k : ℕ}
    (f g : Fin k → ℕ) (M : Matrix (Fin k) (Fin k) R) :
    (Matrix.of fun i j : Fin k ↦ (-1 : R) ^ f i * (-1 : R) ^ g j * M i j).det =
      (∏ i : Fin k, (-1 : R) ^ (f i + g i)) * M.det := by
  rw [show (Matrix.of fun i j : Fin k ↦ (-1 : R) ^ f i * (-1 : R) ^ g j * M i j) =
      Matrix.of fun i j ↦ (-1 : R) ^ f i * (Matrix.of fun a b ↦ (-1 : R) ^ g b * M a b) i j by
      ext i j; simp [mul_assoc], Matrix.det_mul_column, Matrix.det_mul_row, ← mul_assoc,
    ← Finset.prod_mul_distrib]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ (pow_add (-1 : R) (f i) (g i)).symm

private theorem neg_one_pow_mul_self {R : Type*} [Ring R] (m : ℕ) :
    (-1 : R) ^ m * (-1 : R) ^ m = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

private abbrev UnivLaurent (n : ℕ) := AddMonoidAlgebra ℤ (Fin n →₀ ℤ)

private noncomputable def univUnit (n : ℕ) (i : Fin n) : (FractionRing (UnivLaurent n))ˣ :=
  Units.map (algebraMap (UnivLaurent n) (FractionRing (UnivLaurent n))).toMonoidHom
    (laurentVarUnit (R := ℤ) i)

private theorem laurent_single_ne {n : ℕ} {i j : Fin n} {a b : ℤ} (h : i ≠ j ∨ a ≠ b)
    (ha : a ≠ 0) : Finsupp.single i a ≠ Finsupp.single j b := fun heq ↦ by
  have hi : (Finsupp.single i a : Fin n →₀ ℤ) i = (Finsupp.single j b : Fin n →₀ ℤ) i :=
    congrArg (fun d : Fin n →₀ ℤ ↦ d i) heq
  rw [Finsupp.single_eq_same, Finsupp.single_apply] at hi
  by_cases hij : j = i
  · subst hij; rw [ite_eq_left rfl] at hi; exact h.elim (fun h ↦ h rfl) (fun hab ↦ hab hi)
  · rw [ite_eq_right hij] at hi; exact ha hi

private theorem univUnit_pow_injective_sum_inv (n : ℕ) {p : ℕ} (hp : p ≠ 0) :
    Function.Injective (fun j : Fin n ↦
      ((univUnit n j ^ p : (FractionRing (UnivLaurent n))ˣ) : FractionRing (UnivLaurent n)) +
        (((univUnit n j)⁻¹ ^ p : (FractionRing (UnivLaurent n))ˣ) :
          FractionRing (UnivLaurent n))) := by
  intro i j hij; by_contra hne
  let φ := algebraMap (UnivLaurent n) (FractionRing (UnivLaurent n))
  have hp1 : ∀ a : Fin n, ((univUnit n a ^ p : (FractionRing (UnivLaurent n))ˣ) :
      FractionRing (UnivLaurent n)) = φ (laurentVar (R := ℤ) a p) := fun a ↦ by
    change φ ((laurentVarUnit (R := ℤ) a : UnivLaurent n)) ^ p = _
    rw [← map_pow, val_laurentVarUnit, laurentVar_pow, mul_one]
  have hp2 : ∀ a : Fin n, (((univUnit n a)⁻¹ ^ p : (FractionRing (UnivLaurent n))ˣ) :
      FractionRing (UnivLaurent n)) = φ (laurentVar (R := ℤ) a (-(p : ℤ))) := fun a ↦ by
    have hinv : (((univUnit n a)⁻¹ : (FractionRing (UnivLaurent n))ˣ) :
        FractionRing (UnivLaurent n)) = φ (laurentVar (R := ℤ) a (-1)) := by
      rw [univUnit, ← map_inv (Units.map φ.toMonoidHom)]; rfl
    rw [Units.val_pow_eq_pow_val, hinv, ← map_pow, laurentVar_pow, mul_neg_one]
  have hval : φ (laurentVar (R := ℤ) i p + laurentVar i (-(p : ℤ))) =
      φ (laurentVar (R := ℤ) j p + laurentVar j (-(p : ℤ))) := by
    rw [map_add, map_add, ← hp1 i, ← hp2 i, ← hp1 j, ← hp2 j]; exact hij
  have hcoeff := congrArg (fun f : UnivLaurent n ↦ f.coeff (Finsupp.single i (p : ℤ)))
    (IsFractionRing.injective (UnivLaurent n) (FractionRing (UnivLaurent n)) hval)
  simp only [laurentVar_def, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
    Finsupp.add_apply, Finsupp.single_apply] at hcoeff
  have hpz : (p : ℤ) ≠ 0 := by omega
  rw [ite_eq_left trivial, ite_eq_right (laurent_single_ne (Or.inr (by omega)) hpz).symm,
    ite_eq_right (laurent_single_ne (Or.inl hne) hpz).symm,
    ite_eq_right (laurent_single_ne (Or.inl hne) hpz).symm] at hcoeff; omega

private theorem univUnit_ne_inv (n : ℕ) (j : Fin n) :
    (univUnit n j : FractionRing (UnivLaurent n)) ≠
      (((univUnit n j)⁻¹ : (FractionRing (UnivLaurent n))ˣ) : FractionRing (UnivLaurent n)) := by
  intro heq
  let φ := algebraMap (UnivLaurent n) (FractionRing (UnivLaurent n))
  have hval : φ (laurentVar (R := ℤ) j 1) = φ (laurentVar (R := ℤ) j (-1)) := by
    have hinv : (((univUnit n j)⁻¹ : (FractionRing (UnivLaurent n))ˣ) :
        FractionRing (UnivLaurent n)) = φ (laurentVar (R := ℤ) j (-1)) := by
      rw [univUnit, ← map_inv (Units.map φ.toMonoidHom)]; rfl
    rw [← hinv]; exact heq
  have hcoeff := congrArg (fun f : UnivLaurent n ↦ f.coeff (Finsupp.single j 1))
    (IsFractionRing.injective (UnivLaurent n) (FractionRing (UnivLaurent n)) hval)
  simp only [laurentVar_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hcoeff
  rw [ite_eq_left trivial, ite_eq_right (laurent_single_ne (Or.inr (by omega)) one_ne_zero).symm]
    at hcoeff; omega

private theorem spWeylDenom_univUnit_ne_zero (n : ℕ) : spWeylDenom n (univUnit n) ≠ 0 :=
  (spWeylDenom_ne_zero_iff n (univUnit n)).mpr
    ⟨univUnit_ne_inv n, by simpa using univUnit_pow_injective_sum_inv n one_ne_zero⟩

private theorem soOddWeylDenom_univUnit_ne_zero (n : ℕ) : soOddWeylDenom n (univUnit n) ≠ 0 :=
  (soOddWeylDenom_ne_zero_iff n (univUnit n)).mpr
    ⟨univUnit_ne_inv n, univUnit_pow_injective_sum_inv n (by decide)⟩

private theorem soEvenWeylDenom_univUnit_ne_zero (n : ℕ) : soEvenWeylDenom n (univUnit n) ≠ 0 := by
  have h2ne : (2 : UnivLaurent n) ≠ 0 := fun hz ↦ by
    have h2eq : (2 : UnivLaurent n) = AddMonoidAlgebra.single 0 (2 : ℤ) := by
      rw [show (2 : UnivLaurent n) = 1 + 1 by ring, AddMonoidAlgebra.one_def,
        ← AddMonoidAlgebra.single_add]; norm_num
    have hc := congrArg (fun f : UnivLaurent n ↦ f.coeff 0) (h2eq.symm.trans hz)
    simp [AddMonoidAlgebra.coeff_single] at hc
  have : NeZero (2 : FractionRing (UnivLaurent n)) := ⟨fun h ↦ h2ne <|
    IsFractionRing.injective (UnivLaurent n) (FractionRing (UnivLaurent n))
      (by rw [map_ofNat, map_zero, h])⟩
  exact (soEvenWeylDenom_ne_zero_iff n (univUnit n)).mpr
    (by simpa using univUnit_pow_injective_sum_inv n one_ne_zero)

private theorem isSpDominantWeight_rowLen (n : ℕ) (μ : YoungDiagram) :
    IsSpDominantWeight n (fun i : Fin n ↦ (μ.rowLen i : ℤ)) :=
  ⟨fun _ _ hij ↦ Int.ofNat_le.mpr (μ.rowLen_anti _ _ hij), fun _ ↦ Nat.cast_nonneg _⟩

private theorem sign_boxShuffle_cancel {R : Type*} [CommRing R] {n k : ℕ} {μ : YoungDiagram}
    (hm : μ.colLen 0 ≤ n) (hk : μ.rowLen 0 ≤ k) :
    Equiv.Perm.sign (YoungDiagram.boxShufflePerm hm hk) •
      (∏ j : Fin k, (-1 : R) ^ ((n + (j : ℕ) - μ.colLen j) + (n + (j : ℕ)))) = 1 := by
  have hcol : ∀ j : Fin k, μ.colLen j ≤ n := fun j ↦
    (μ.colLen_anti 0 (j : ℕ) (Nat.zero_le _)).trans hm
  have hcard : ∑ i : Fin k, μ.colLen i = μ.card := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ μ.colLen j), ← μ.card_transpose,
      YoungDiagram.card_eq_sum_range_rowLen μ.transpose (N := k)
        (by rw [YoungDiagram.colLen_transpose]; exact hk)]
    simp only [YoungDiagram.rowLen_transpose]
  have hprod : (∏ j : Fin k, (-1 : R) ^ ((n + (j : ℕ) - μ.colLen j) + (n + (j : ℕ)))) =
      (-1 : R) ^ μ.card := by
    rw [← hcard, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_; have := hcol j
    rw [show (n + (j : ℕ) - μ.colLen j) + (n + (j : ℕ)) =
        μ.colLen j + 2 * (n + (j : ℕ) - μ.colLen j) by omega, pow_add, pow_mul]; norm_num
  rw [hprod, YoungDiagram.sign_boxShufflePerm, Units.smul_def, zsmul_eq_mul,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  push_cast; rw [← mul_pow]; norm_num

private theorem cancel_revPerm_sign {R : Type*} [CommRing R] (n : ℕ) (s : ℤˣ) (a b c d : R)
    (hs : s • a = 1)
    (h : s • ((a * b) * (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) • c)) =
      (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) • d)) : b * c = d := by
  let r : ℤˣ := Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))
  have hrZ : (r : ℤ) * (r : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hr : ((r : ℤ) : R) * ((r : ℤ) : R) = 1 := by
    rw [← Int.cast_mul, hrZ, Int.cast_one]
  rw [Units.smul_def, zsmul_eq_mul] at hs
  rw [Units.smul_def, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul] at h
  linear_combination ((r : ℤ) : R) * h - b * c * hr - (b * c * ((r : ℤ) : R) ^ 2) * hs + d * hr

private lemma boxShufflePerm_natAdd_val {n k : ℕ} {μ : YoungDiagram}
    (hm : μ.colLen 0 ≤ n) (hk : μ.rowLen 0 ≤ k) (c : Fin k) :
    (YoungDiagram.boxShufflePerm hm hk (Fin.natAdd n c) : ℕ) = n + (c : ℕ) - μ.colLen c := by
  simp only [YoungDiagram.boxShufflePerm_apply_val, Fin.val_natAdd,
    YoungDiagram.boxShuffle_def, show ¬(n + (c : ℕ) < n) by omega, ↓reduceIte,
    Nat.add_sub_cancel_left]

private lemma map_evalLaurent_laurentVarUnit {K : Type*} [CommRing K] {n : ℕ} (x : Fin n → Kˣ) :
    (fun j : Fin n ↦ Units.map (evalLaurent (R := ℤ) x).toMonoidHom (laurentVarUnit (R := ℤ) j)) =
      x := by
  ext j; simp

private lemma map_det_dotEsymm_sub {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n k : ℕ} (f g : Fin k → Fin k → ℤ) (x : Fin n → Rˣ) :
    φ ((Matrix.of fun i j : Fin k ↦ dotEsymm n R (f i j) x - dotEsymm n R (g i j) x).det) =
      (Matrix.of fun i j : Fin k ↦
        dotEsymm n S (f i j) (fun a ↦ Units.map φ.toMonoidHom (x a)) -
          dotEsymm n S (g i j) (fun a ↦ Units.map φ.toMonoidHom (x a))).det := by
  rw [RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sub, map_dotEsymm]

private lemma map_det_dotEsymm_add {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n k : ℕ} (f g : Fin k → Fin k → ℤ) (x : Fin n → Rˣ) :
    φ ((Matrix.of fun i j : Fin k ↦ dotEsymm n R (f i j) x + dotEsymm n R (g i j) x).det) =
      (Matrix.of fun i j : Fin k ↦
        dotEsymm n S (f i j) (fun a ↦ Units.map φ.toMonoidHom (x a)) +
          dotEsymm n S (g i j) (fun a ↦ Units.map φ.toMonoidHom (x a))).det := by
  rw [RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_add, map_dotEsymm]

private theorem spWeylDenom_mul_det_dotEsymm {R : Type*} [CommRing R] {n k : ℕ}
    {μ : YoungDiagram} (hμ : μ ≤ YoungDiagram.rectangle n k) (x : Fin n → Rˣ) :
    (Matrix.of fun i j : Fin k ↦
        dotEsymm n R ((μ.colLen i : ℤ) - i + j) x -
          dotEsymm n R ((μ.colLen i : ℤ) - i - j - 2) x).det * spWeylDenom n x =
      spWeylNum n (fun i : Fin n ↦ (μ.rowLen i : ℤ)) x := by
  -- Step 1: Build the type-`Cₙ` annihilating pair `(A, B)` and box-shuffle permutation `τ`.
  obtain ⟨hm, hk⟩ := YoungDiagram.le_rectangle_iff.mp hμ
  have hcol : ∀ j : Fin k, μ.colLen j ≤ n := fun j ↦
    (μ.colLen_anti 0 (j : ℕ) (Nat.zero_le _)).trans hm
  set τ : Equiv.Perm (Fin (n + k)) := YoungDiagram.boxShufflePerm hm hk
  let A : Matrix (Fin k) (Fin (n + k)) R := Matrix.of fun r s ↦
    (-1 : R) ^ (s : ℕ) * (-1 : R) ^ (n + (r : ℕ)) *
      (dotEsymm n R ((n : ℤ) + r - s) x - dotEsymm n R ((n : ℤ) + r + s + 2) x)
  let B : Matrix (Fin (n + k)) (Fin n) R := Matrix.of fun s b ↦
    ((x b ^ (((s : ℕ) + 1 : ℕ) : ℤ) : Rˣ) : R) - ((x b ^ (-(((s : ℕ) + 1 : ℕ) : ℤ)) : Rˣ) : R)
  have hAB : ∀ (r : Fin k) (b : Fin n), ∑ s : Fin (n + k), A r s * B s b = 0 := fun r b ↦ by
    have := r.isLt; have := b.isLt
    have hann := dotEsymm_annihilate_C (R := R) (N := n + k - 1) x b (t := r) (by omega)
    rw [show n + k - 1 + 1 = n + k by omega] at hann
    have hmul := congrArg (((-1 : R) ^ (n + (r : ℕ))) * ·) hann
    rw [mul_zero, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range] at hmul
    exact (Finset.sum_congr rfl fun s _ ↦ by simp only [A, B, Matrix.of_apply]; ring).trans hmul
  have hblk := block_annihilation_det A B τ hAB
  -- Step 2: Evaluate the four block determinants (`A_id`, `B_id`, `B_τ`, and `A_τ`).
  have hdetA_id : (Matrix.of fun r c : Fin k ↦ A r (Fin.natAdd n c)).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ fun r c hrc ↦ by
      simp only [A, Matrix.of_apply, Fin.val_natAdd, Nat.cast_add]; have : (r : ℕ) < (c : ℕ) := hrc
      rw [dotEsymm_of_neg (by omega), dotEsymm_of_gt (by omega), sub_zero, mul_zero]]
    refine Finset.prod_eq_one fun r _ ↦ ?_
    simp only [A, Matrix.of_apply, Fin.val_natAdd, Nat.cast_add]
    rw [show (n : ℤ) + r - ((n : ℤ) + r) = 0 by ring, dotEsymm_zero, dotEsymm_of_gt (by omega),
      sub_zero, mul_one, neg_one_pow_mul_self]
  have hdetB_id : (Matrix.of fun a b : Fin n ↦ B (Fin.castAdd k a) b).det =
      Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) • spWeylDenom n x := by
    rw [spWeylDenom_def, show (Matrix.of fun a b : Fin n ↦ B (Fin.castAdd k a) b) =
        (spWeylMatrix n (spRho n) x).submatrix Fin.revPerm id by
      ext a b; simp only [B, Matrix.of_apply, Matrix.submatrix_apply, spWeylMatrix_apply,
        Fin.revPerm_apply, id_eq, Fin.val_castAdd, spRho_apply, Fin.val_rev]
      rw [show ((n : ℤ) - ((n - ((a : ℕ) + 1) : ℕ) : ℤ)) = (((a : ℕ) + 1 : ℕ) : ℤ) by
        have := a.isLt; omega], Matrix.det_permute, Units.smul_def, zsmul_eq_mul]
  have hdetB_τ : (Matrix.of fun a b : Fin n ↦ B (τ (Fin.castAdd k a)) b).det =
      Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) •
        spWeylNum n (fun i : Fin n ↦ (μ.rowLen i : ℤ)) x := by
    rw [spWeylNum_def, show (Matrix.of fun a b : Fin n ↦ B (τ (Fin.castAdd k a)) b) =
        (spWeylMatrix n ((fun i : Fin n ↦ (μ.rowLen i : ℤ)) + spRho n) x).submatrix
          Fin.revPerm id by
      ext a b; simp only [B, Matrix.of_apply, Matrix.submatrix_apply, spWeylMatrix_apply,
        Fin.revPerm_apply, id_eq, τ, YoungDiagram.boxShufflePerm_apply_val, Fin.val_castAdd,
        YoungDiagram.boxShuffle_def, a.isLt, ↓reduceIte, Pi.add_apply, spRho_apply, Fin.val_rev]
      rw [show (((μ.rowLen (n - ((a : ℕ) + 1)) + (a : ℕ) + 1 : ℕ) : ℤ)) =
          (μ.rowLen (n - ((a : ℕ) + 1)) : ℤ) + ((n : ℤ) - ((n - ((a : ℕ) + 1) : ℕ) : ℤ)) by
        have := a.isLt; omega], Matrix.det_permute, Units.smul_def, zsmul_eq_mul]
  have hdetA_τ : (Matrix.of fun r c : Fin k ↦ A r (τ (Fin.natAdd n c))).det =
      (∏ j : Fin k, (-1 : R) ^ ((n + (j : ℕ) - μ.colLen j) + (n + (j : ℕ)))) *
        (Matrix.of fun i j : Fin k ↦ dotEsymm n R ((μ.colLen i : ℤ) - i + j) x -
          dotEsymm n R ((μ.colLen i : ℤ) - i - j - 2) x).det := by
    have hmat : (Matrix.of fun r c : Fin k ↦ A r (τ (Fin.natAdd n c))) = Matrix.of fun r c : Fin k ↦
        (-1 : R) ^ (n + (r : ℕ)) * (-1 : R) ^ (n + (c : ℕ) - μ.colLen c) *
          (Matrix.of fun c' r' : Fin k ↦ dotEsymm n R ((μ.colLen c' : ℤ) - c' + r') x -
            dotEsymm n R ((μ.colLen c' : ℤ) - c' - r' - 2) x).transpose r c := by
      ext r c
      have hτc : (τ (Fin.natAdd n c) : ℕ) = n + (c : ℕ) - μ.colLen c :=
        boxShufflePerm_natAdd_val hm hk c
      have hc := hcol c; simp only [A, Matrix.of_apply, Matrix.transpose_apply, hτc]
      rw [show ((n : ℤ) + r - ((n + (c : ℕ) - μ.colLen c : ℕ) : ℤ)) = (μ.colLen c : ℤ) - c + r by
          omega,
        show ((n : ℤ) + r + ((n + (c : ℕ) - μ.colLen c : ℕ) : ℤ) + 2) =
          2 * (n : ℤ) - ((μ.colLen c : ℤ) - c - r - 2) by omega, dotEsymm_symm]; ring
    rw [hmat, det_neg_one_pow_mul_rows_cols, Matrix.det_transpose]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [add_comm]
  -- Step 3: Cancel `sign τ` and `sign Fin.revPerm` to isolate the Weyl numerator.
  rw [hdetA_id, mul_one, hdetB_id, hdetB_τ, hdetA_τ] at hblk
  exact cancel_revPerm_sign n _ _ _ _ _ (sign_boxShuffle_cancel hm hk) hblk

/-- **Symplectic (`Cₙ`, `Sp(2n)`) Classical Dual Jacobi--Trudi Identity**: over EVERY commutative
ring `K`, for any Young diagram `μ ≤ rectangle n k` and any `x : Fin n → Kˣ`,
`spCharacter n (fun i ↦ μ.rowLen i) x = det (ė_{μ'_i - i + j}(x) - ė_{μ'_i - i - j - 2}(x))`. -/
theorem spCharacter_eq_det_dotEsymm {K : Type*} [CommRing K] {n k : ℕ} {μ : YoungDiagram}
    (hμ : μ ≤ YoungDiagram.rectangle n k) (x : Fin n → Kˣ) :
    spCharacter n (fun i ↦ (μ.rowLen i : ℤ)) x =
      (Matrix.of fun i j : Fin k ↦
        dotEsymm n K ((μ.colLen i : ℤ) - i + j) x -
          dotEsymm n K ((μ.colLen i : ℤ) - i - j - 2) x).det := by
  have huniv_frac : spCharacter n (fun i ↦ (μ.rowLen i : ℤ)) (univUnit n) =
      (Matrix.of fun i j : Fin k ↦
        dotEsymm n (FractionRing (UnivLaurent n)) ((μ.colLen i : ℤ) - i + j) (univUnit n) -
          dotEsymm n (FractionRing (UnivLaurent n)) ((μ.colLen i : ℤ) - i - j - 2)
            (univUnit n)).det :=
    mul_right_cancel₀ (spWeylDenom_univUnit_ne_zero n) <| by
      rw [spCharacter_mul_spWeylDenom (isSpDominantWeight_rowLen n μ),
        spWeylDenom_mul_det_dotEsymm hμ]
  let φ := algebraMap (UnivLaurent n) (FractionRing (UnivLaurent n))
  have huniv : spCharacter n (fun i ↦ (μ.rowLen i : ℤ)) (laurentVarUnit (R := ℤ)) =
      (Matrix.of fun i j : Fin k ↦
        dotEsymm n (UnivLaurent n) ((μ.colLen i : ℤ) - i + j) (laurentVarUnit (R := ℤ)) -
          dotEsymm n (UnivLaurent n) ((μ.colLen i : ℤ) - i - j - 2)
            (laurentVarUnit (R := ℤ))).det := by
    refine IsFractionRing.injective (UnivLaurent n) (FractionRing (UnivLaurent n)) ?_
    change φ _ = φ _
    rw [map_spCharacter, map_det_dotEsymm_sub φ]
    exact huniv_frac
  have heval := congrArg (evalLaurent (R := ℤ) x) huniv
  rw [map_spCharacter, map_det_dotEsymm_sub (evalLaurent (R := ℤ) x),
    map_evalLaurent_laurentVarUnit x] at heval
  exact heval

private theorem soOddWeylDenom_mul_det_dotEsymm {R : Type*} [CommRing R] {n k : ℕ}
    {μ : YoungDiagram} (hμ : μ ≤ YoungDiagram.rectangle n k) (u : Fin n → Rˣ) :
    (Matrix.of fun i j : Fin k ↦
        dotEsymm n R ((μ.colLen i : ℤ) - i + j) (fun a ↦ u a ^ 2) +
          dotEsymm n R ((μ.colLen i : ℤ) - i - j - 1) (fun a ↦ u a ^ 2)).det *
        soOddWeylDenom n u =
      soOddWeylNum n (fun i : Fin n ↦ (μ.rowLen i : ℤ)) u := by
  -- Step 1: Build the type-`Bₙ` annihilating pair `(A, B)` and box-shuffle permutation `τ`.
  obtain ⟨hm, hk⟩ := YoungDiagram.le_rectangle_iff.mp hμ
  have hcol : ∀ j : Fin k, μ.colLen j ≤ n := fun j ↦
    (μ.colLen_anti 0 (j : ℕ) (Nat.zero_le _)).trans hm
  set τ : Equiv.Perm (Fin (n + k)) := YoungDiagram.boxShufflePerm hm hk
  let x : Fin n → Rˣ := fun a ↦ u a ^ 2
  let A : Matrix (Fin k) (Fin (n + k)) R := Matrix.of fun r s ↦
    (-1 : R) ^ (s : ℕ) * (-1 : R) ^ (n + (r : ℕ)) *
      (dotEsymm n R ((n : ℤ) + r - s) x + dotEsymm n R ((n : ℤ) + r + s + 1) x)
  let B : Matrix (Fin (n + k)) (Fin n) R := Matrix.of fun s b ↦
    ((u b ^ ((2 * (s : ℕ) + 1 : ℕ) : ℤ) : Rˣ) : R) -
      ((u b ^ (-((2 * (s : ℕ) + 1 : ℕ) : ℤ)) : Rˣ) : R)
  have hAB : ∀ (r : Fin k) (b : Fin n), ∑ s : Fin (n + k), A r s * B s b = 0 := fun r b ↦ by
    have := r.isLt; have := b.isLt
    have hann := dotEsymm_annihilate_B (R := R) (N := n + k - 1) u b (t := r) (by omega)
    rw [show n + k - 1 + 1 = n + k by omega] at hann
    have hmul := congrArg (((-1 : R) ^ (n + (r : ℕ))) * ·) hann
    rw [mul_zero, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range] at hmul
    exact (Finset.sum_congr rfl fun s _ ↦ by simp only [A, B, Matrix.of_apply, x]; ring).trans hmul
  have hblk := block_annihilation_det A B τ hAB
  -- Step 2: Evaluate the four block determinants (`A_id`, `B_id`, `B_τ`, and `A_τ`).
  have hdetA_id : (Matrix.of fun r c : Fin k ↦ A r (Fin.natAdd n c)).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ fun r c hrc ↦ by
      simp only [A, Matrix.of_apply, Fin.val_natAdd, Nat.cast_add]; have : (r : ℕ) < (c : ℕ) := hrc
      rw [dotEsymm_of_neg (by omega), dotEsymm_of_gt (by omega), add_zero, mul_zero]]
    refine Finset.prod_eq_one fun r _ ↦ ?_
    simp only [A, Matrix.of_apply, Fin.val_natAdd, Nat.cast_add]
    rw [show (n : ℤ) + r - ((n : ℤ) + r) = 0 by ring, dotEsymm_zero, dotEsymm_of_gt (by omega),
      add_zero, mul_one, neg_one_pow_mul_self]
  have hdetB_id : (Matrix.of fun a b : Fin n ↦ B (Fin.castAdd k a) b).det =
      Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) • soOddWeylDenom n u := by
    rw [soOddWeylDenom_def, show (Matrix.of fun a b : Fin n ↦ B (Fin.castAdd k a) b) =
        (soOddWeylMatrix n (spinOddDoubledRho n) u).submatrix Fin.revPerm id by
      ext a b; simp only [B, Matrix.of_apply, Matrix.submatrix_apply, soOddWeylMatrix_apply,
        Fin.revPerm_apply, id_eq, Fin.val_castAdd, spinOddDoubledRho_apply, Fin.val_rev]
      rw [show 2 * ((n : ℤ) - 1 - ((n - ((a : ℕ) + 1) : ℕ) : ℤ)) + 1 =
          ((2 * (a : ℕ) + 1 : ℕ) : ℤ) by have := a.isLt; omega],
      Matrix.det_permute, Units.smul_def, zsmul_eq_mul]
  have hdetB_τ : (Matrix.of fun a b : Fin n ↦ B (τ (Fin.castAdd k a)) b).det =
      Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) •
        soOddWeylNum n (fun i : Fin n ↦ (μ.rowLen i : ℤ)) u := by
    rw [soOddWeylNum_def, show (Matrix.of fun a b : Fin n ↦ B (τ (Fin.castAdd k a)) b) =
        (soOddWeylMatrix n
          (2 • (fun i : Fin n ↦ (μ.rowLen i : ℤ)) + spinOddDoubledRho n) u).submatrix
          Fin.revPerm id by
      ext a b; simp only [B, Matrix.of_apply, Matrix.submatrix_apply, soOddWeylMatrix_apply,
        Fin.revPerm_apply, id_eq, τ, YoungDiagram.boxShufflePerm_apply_val, Fin.val_castAdd,
        YoungDiagram.boxShuffle_def, a.isLt, ↓reduceIte, Pi.add_apply, spinOddDoubledRho_apply]
      have h2smul : (2 • (fun i : Fin n ↦ (μ.rowLen i : ℤ))) a.rev =
          2 * (μ.rowLen (n - ((a : ℕ) + 1)) : ℤ) := by simp [Pi.smul_apply, Fin.val_rev]
      rw [h2smul, Fin.val_rev, show ((2 * (μ.rowLen (n - ((a : ℕ) + 1)) + (a : ℕ)) + 1 : ℕ) : ℤ) =
          2 * (μ.rowLen (n - ((a : ℕ) + 1)) : ℤ) +
            (2 * ((n : ℤ) - 1 - ((n - ((a : ℕ) + 1) : ℕ) : ℤ)) + 1) by have := a.isLt; omega],
      Matrix.det_permute, Units.smul_def, zsmul_eq_mul]
  have hdetA_τ : (Matrix.of fun r c : Fin k ↦ A r (τ (Fin.natAdd n c))).det =
      (∏ j : Fin k, (-1 : R) ^ ((n + (j : ℕ) - μ.colLen j) + (n + (j : ℕ)))) *
        (Matrix.of fun i j : Fin k ↦ dotEsymm n R ((μ.colLen i : ℤ) - i + j) x +
          dotEsymm n R ((μ.colLen i : ℤ) - i - j - 1) x).det := by
    have hmat : (Matrix.of fun r c : Fin k ↦ A r (τ (Fin.natAdd n c))) = Matrix.of fun r c : Fin k ↦
        (-1 : R) ^ (n + (r : ℕ)) * (-1 : R) ^ (n + (c : ℕ) - μ.colLen c) *
          (Matrix.of fun c' r' : Fin k ↦ dotEsymm n R ((μ.colLen c' : ℤ) - c' + r') x +
            dotEsymm n R ((μ.colLen c' : ℤ) - c' - r' - 1) x).transpose r c := by
      ext r c
      have hτc : (τ (Fin.natAdd n c) : ℕ) = n + (c : ℕ) - μ.colLen c :=
        boxShufflePerm_natAdd_val hm hk c
      have hc := hcol c; simp only [A, Matrix.of_apply, Matrix.transpose_apply, hτc]
      rw [show ((n : ℤ) + r - ((n + (c : ℕ) - μ.colLen c : ℕ) : ℤ)) = (μ.colLen c : ℤ) - c + r by
          omega,
        show ((n : ℤ) + r + ((n + (c : ℕ) - μ.colLen c : ℕ) : ℤ) + 1) =
          2 * (n : ℤ) - ((μ.colLen c : ℤ) - c - r - 1) by omega, dotEsymm_symm]; ring
    rw [hmat, det_neg_one_pow_mul_rows_cols, Matrix.det_transpose]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [add_comm]
  rw [hdetA_id, mul_one, hdetB_id, hdetB_τ, hdetA_τ] at hblk
  exact cancel_revPerm_sign n _ _ _ _ _ (sign_boxShuffle_cancel hm hk) hblk

/-- **Odd-Orthogonal (`Bₙ`, `SO(2n+1)`) Classical Dual Jacobi--Trudi Identity**: over EVERY
commutative ring `K`, for any Young diagram `μ ≤ rectangle n k` and any `x : Fin n → Kˣ`,
`soOddCharacter n (fun i ↦ μ.rowLen i) x = det (ė_{μ'_i - i + j}(x) + ė_{μ'_i - i - j - 1}(x))`. -/
theorem soOddCharacter_eq_det_dotEsymm {K : Type*} [CommRing K] {n k : ℕ} {μ : YoungDiagram}
    (hμ : μ ≤ YoungDiagram.rectangle n k) (x : Fin n → Kˣ) :
    soOddCharacter n (fun i ↦ (μ.rowLen i : ℤ)) x =
      (Matrix.of fun i j : Fin k ↦
        dotEsymm n K ((μ.colLen i : ℤ) - i + j) x +
          dotEsymm n K ((μ.colLen i : ℤ) - i - j - 1) x).det := by
  have huniv_sq : soOddCharacter n (fun i ↦ (μ.rowLen i : ℤ)) (fun a ↦ univUnit n a ^ 2) =
      (Matrix.of fun i j : Fin k ↦
        dotEsymm n (FractionRing (UnivLaurent n)) ((μ.colLen i : ℤ) - i + j)
            (fun a ↦ univUnit n a ^ 2) +
          dotEsymm n (FractionRing (UnivLaurent n)) ((μ.colLen i : ℤ) - i - j - 1)
            (fun a ↦ univUnit n a ^ 2)).det :=
    mul_right_cancel₀ (soOddWeylDenom_univUnit_ne_zero n) <| by
      rw [soOddCharacter_mul_soOddWeylDenom (isSpDominantWeight_rowLen n μ),
        soOddWeylDenom_mul_det_dotEsymm hμ]
  let φ := algebraMap (UnivLaurent n) (FractionRing (UnivLaurent n))
  let sqHom : UnivLaurent n →+* UnivLaurent n :=
    evalLaurent (R := ℤ) (fun a : Fin n ↦ laurentVarUnit (R := ℤ) a ^ 2)
  have hsq_inj : Function.Injective sqHom := by
    let dbl : (Fin n →₀ ℤ) →+ (Fin n →₀ ℤ) :=
      Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulLeft (2 : ℤ))
    have hdbl : Function.Injective dbl := fun d₁ d₂ h ↦ by
      ext a; have ha : dbl d₁ a = dbl d₂ a := congrArg (fun d : Fin n →₀ ℤ ↦ d a) h
      change 2 * d₁ a = 2 * d₂ a at ha; omega
    have heq : ∀ f : UnivLaurent n, sqHom f = AddMonoidAlgebra.mapDomain dbl f := fun f ↦ by
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add f g hf hg => rw [map_add, hf, hg, ← AddMonoidAlgebra.mapDomain_add]
      | single d r =>
        dsimp only [sqHom]; rw [evalLaurent_single, AddMonoidAlgebra.mapDomain_single]
        have hprod : (d.prod fun i e ↦ (((laurentVarUnit (R := ℤ) i ^ 2) ^ e :
            (UnivLaurent n)ˣ) : UnivLaurent n)) = AddMonoidAlgebra.single (dbl d) 1 := by
          rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
          have hterm : ∀ i : Fin n, (((laurentVarUnit (R := ℤ) i ^ 2) ^ (d i) :
              (UnivLaurent n)ˣ) : UnivLaurent n) = laurentVar i (dbl d i) := fun i ↦ by
            rw [← zpow_natCast (laurentVarUnit i) 2, ← zpow_mul, val_zpow_laurentVarUnit]
            congr 1
          rw [Finset.prod_congr rfl fun i _ ↦ hterm i, prod_laurentVar]; congr 1; ext i; simp
        rw [hprod, show algebraMap ℤ (UnivLaurent n) r = AddMonoidAlgebra.single 0 r from rfl,
          AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    intro f g hfg; rw [heq f, heq g] at hfg; exact AddMonoidAlgebra.mapDomain_injective hdbl hfg
  have huniv_sq' : sqHom (soOddCharacter n (fun i ↦ (μ.rowLen i : ℤ)) (laurentVarUnit (R := ℤ))) =
      sqHom ((Matrix.of fun i j : Fin k ↦
        dotEsymm n (UnivLaurent n) ((μ.colLen i : ℤ) - i + j) (laurentVarUnit (R := ℤ)) +
          dotEsymm n (UnivLaurent n) ((μ.colLen i : ℤ) - i - j - 1)
            (laurentVarUnit (R := ℤ))).det) := by
    refine IsFractionRing.injective (UnivLaurent n) (FractionRing (UnivLaurent n)) ?_
    change φ _ = φ _
    have hu1 : (fun j : Fin n ↦ Units.map sqHom.toMonoidHom (laurentVarUnit (R := ℤ) j)) =
        fun j : Fin n ↦ laurentVarUnit (R := ℤ) j ^ 2 := by ext j; simp [sqHom]
    have hu2 : (fun j : Fin n ↦ Units.map φ.toMonoidHom (laurentVarUnit (R := ℤ) j ^ 2)) =
        fun j : Fin n ↦ univUnit n j ^ 2 := by ext j; simp [univUnit, φ]
    have hu12 : (fun j : Fin n ↦ Units.map φ.toMonoidHom
        (Units.map sqHom.toMonoidHom (laurentVarUnit (R := ℤ) j))) =
        fun j : Fin n ↦ univUnit n j ^ 2 := funext fun j ↦ by
      rw [congrFun hu1 j]; exact congrFun hu2 j
    rw [map_soOddCharacter sqHom, hu1, map_soOddCharacter φ, hu2, huniv_sq,
      map_det_dotEsymm_add sqHom, map_det_dotEsymm_add φ, hu12]
  have heval := congrArg (evalLaurent (R := ℤ) x) (hsq_inj huniv_sq')
  rw [map_soOddCharacter, map_det_dotEsymm_add (evalLaurent (R := ℤ) x),
    map_evalLaurent_laurentVarUnit x] at heval
  exact heval

private theorem soEvenWeylDenom_mul_det_dotEsymm {R : Type*} [CommRing R] {n k : ℕ} (hn : 1 ≤ n)
    (hk1 : 1 ≤ k) {μ : YoungDiagram} (hμ : μ ≤ YoungDiagram.rectangle n k) (x : Fin n → Rˣ) :
    (Matrix.of fun i j : Fin k ↦
        dotEsymm n R ((μ.colLen i : ℤ) - i + j) x +
          dotEsymm n R ((μ.colLen i : ℤ) - i - j) x).det * soEvenWeylDenom n x =
      (if μ.rowLen (n - 1) = 0 then (2 : R) else 4) *
        (soEvenSumMatrix n ((fun i : Fin n ↦ (μ.rowLen i : ℤ)) + soEvenRho n) x).det := by
  -- Step 1: Build the type-`Dₙ` annihilating pair `(A, B)` and box-shuffle permutation `τ`.
  obtain ⟨hm, hk⟩ := YoungDiagram.le_rectangle_iff.mp hμ
  have hcol : ∀ j : Fin k, μ.colLen j ≤ n := fun j ↦
    (μ.colLen_anti 0 (j : ℕ) (Nat.zero_le _)).trans hm
  set τ : Equiv.Perm (Fin (n + k)) := YoungDiagram.boxShufflePerm hm hk
  let A : Matrix (Fin k) (Fin (n + k)) R := Matrix.of fun r s ↦
    (-1 : R) ^ (s : ℕ) * (-1 : R) ^ (n + (r : ℕ)) *
      (if (s : ℕ) = 0 then dotEsymm n R ((n : ℤ) + r) x
        else dotEsymm n R ((n : ℤ) + r - s) x + dotEsymm n R ((n : ℤ) + r + s) x)
  let B : Matrix (Fin (n + k)) (Fin n) R := Matrix.of fun s b ↦
    ((x b ^ ((s : ℕ) : ℤ) : Rˣ) : R) + ((x b ^ (-((s : ℕ) : ℤ)) : Rˣ) : R)
  have hAB : ∀ (r : Fin k) (b : Fin n), ∑ s : Fin (n + k), A r s * B s b = 0 := fun r b ↦ by
    have := r.isLt; have := b.isLt
    have hann := dotEsymm_annihilate_D (R := R) (N := n + k - 1) x b (t := r) (by omega)
    rw [show n + k - 1 + 1 = n + k by omega] at hann
    have hmul := congrArg (((-1 : R) ^ (n + (r : ℕ))) * ·) hann
    rw [mul_zero, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range] at hmul
    exact (Finset.sum_congr rfl fun s _ ↦ by simp only [A, B, Matrix.of_apply]; ring).trans hmul
  have hblk := block_annihilation_det A B τ hAB
  -- Step 2: Evaluate the four block determinants (`A_id`, `B_id`, `B_τ`, and `A_τ`).
  have hdetA_id : (Matrix.of fun r c : Fin k ↦ A r (Fin.natAdd n c)).det = 2 := by
    rw [Matrix.det_of_isLowerTriangular _ fun r c hrc ↦ by
      simp only [A, Matrix.of_apply, Fin.val_natAdd, Nat.cast_add,
        show n + (c : ℕ) ≠ 0 by omega, ↓reduceIte]; have : (r : ℕ) < (c : ℕ) := hrc
      rw [dotEsymm_of_neg (by omega), dotEsymm_of_gt (by omega), add_zero, mul_zero]]
    rw [Finset.prod_eq_single (⟨0, hk1⟩ : Fin k)]
    · simp only [A, Matrix.of_apply, Fin.val_natAdd, Nat.cast_add, add_zero, Nat.cast_zero,
        show n ≠ 0 by omega, ↓reduceIte, sub_self, dotEsymm_zero,
        show (n : ℤ) + n = 2 * n by ring, dotEsymm_two_mul, neg_one_pow_mul_self, one_mul]; norm_num
    · intro r _ hr; have : 0 < (r : ℕ) := Nat.pos_of_ne_zero fun h ↦ hr (Fin.ext h)
      simp only [A, Matrix.of_apply, Fin.val_natAdd, Nat.cast_add,
        show n + (r : ℕ) ≠ 0 by omega, ↓reduceIte]
      rw [show (n : ℤ) + r - ((n : ℤ) + r) = 0 by ring, dotEsymm_zero, dotEsymm_of_gt (by omega),
        add_zero, mul_one, neg_one_pow_mul_self]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hdetB_id : (Matrix.of fun a b : Fin n ↦ B (Fin.castAdd k a) b).det =
      Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) • soEvenWeylDenom n x := by
    rw [soEvenWeylDenom_def, show (Matrix.of fun a b : Fin n ↦ B (Fin.castAdd k a) b) =
        (soEvenSumMatrix n (soEvenRho n) x).submatrix Fin.revPerm id by
      ext a b; simp only [B, Matrix.of_apply, Matrix.submatrix_apply, soEvenSumMatrix_apply,
        Fin.revPerm_apply, id_eq, Fin.val_castAdd, soEvenRho_apply, Fin.val_rev]
      rw [show ((n : ℤ) - 1 - ((n - ((a : ℕ) + 1) : ℕ) : ℤ)) = ((a : ℕ) : ℤ) by
        have := a.isLt; omega], Matrix.det_permute, Units.smul_def, zsmul_eq_mul]
  have hdetB_τ : (Matrix.of fun a b : Fin n ↦ B (τ (Fin.castAdd k a)) b).det =
      Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) •
        (soEvenSumMatrix n ((fun i : Fin n ↦ (μ.rowLen i : ℤ)) + soEvenRho n) x).det := by
    rw [show (Matrix.of fun a b : Fin n ↦ B (τ (Fin.castAdd k a)) b) =
        (soEvenSumMatrix n ((fun i : Fin n ↦ (μ.rowLen i : ℤ)) + soEvenRho n) x).submatrix
          Fin.revPerm id by
      ext a b; simp only [B, Matrix.of_apply, Matrix.submatrix_apply, soEvenSumMatrix_apply,
        Fin.revPerm_apply, id_eq, τ, YoungDiagram.boxShufflePerm_apply_val, Fin.val_castAdd,
        YoungDiagram.boxShuffle_def, a.isLt, ↓reduceIte, Pi.add_apply, soEvenRho_apply, Fin.val_rev]
      rw [show ((μ.rowLen (n - ((a : ℕ) + 1)) + (a : ℕ) : ℕ) : ℤ) =
          (μ.rowLen (n - ((a : ℕ) + 1)) : ℤ) +
            ((n : ℤ) - 1 - ((n - ((a : ℕ) + 1) : ℕ) : ℤ)) by have := a.isLt; omega],
      Matrix.det_permute, Units.smul_def, zsmul_eq_mul]
  have hcol0_iff : μ.colLen 0 = n ↔ μ.rowLen (n - 1) ≠ 0 :=
    ⟨fun h0 hrow ↦ by
        have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega :
          n - 1 < μ.colLen 0)); omega,
     fun hrow ↦ by
        have := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega :
          0 < μ.rowLen (n - 1))); omega⟩
  have hdetA_τ : (if μ.rowLen (n - 1) = 0 then (1 : R) else 2) *
      (Matrix.of fun r c : Fin k ↦ A r (τ (Fin.natAdd n c))).det =
      (∏ j : Fin k, (-1 : R) ^ ((n + (j : ℕ) - μ.colLen j) + (n + (j : ℕ)))) *
        (Matrix.of fun i j : Fin k ↦ dotEsymm n R ((μ.colLen i : ℤ) - i + j) x +
          dotEsymm n R ((μ.colLen i : ℤ) - i - j) x).det := by
    let colScale : Fin k → R := fun c ↦ if (c : ℕ) = 0 ∧ μ.rowLen (n - 1) ≠ 0 then 2 else 1
    have hprod_scale : (∏ c : Fin k, colScale c) =
        if μ.rowLen (n - 1) = 0 then (1 : R) else 2 := by
      rw [Finset.prod_eq_single (⟨0, hk1⟩ : Fin k)]
      · by_cases hz : μ.rowLen (n - 1) = 0 <;> simp [colScale, hz]
      · intro c _ hc; simp [colScale, show (c : ℕ) ≠ 0 from fun h ↦ hc (Fin.ext h)]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [← hprod_scale, ← Matrix.det_mul_row]
    have hmat : (Matrix.of fun r c : Fin k ↦ colScale c * A r (τ (Fin.natAdd n c))) =
        Matrix.of fun r c : Fin k ↦
          (-1 : R) ^ (n + (r : ℕ)) * (-1 : R) ^ (n + (c : ℕ) - μ.colLen c) *
            (Matrix.of fun c' r' : Fin k ↦ dotEsymm n R ((μ.colLen c' : ℤ) - c' + r') x +
              dotEsymm n R ((μ.colLen c' : ℤ) - c' - r') x).transpose r c := by
      ext r c
      have hτc : (τ (Fin.natAdd n c) : ℕ) = n + (c : ℕ) - μ.colLen c :=
        boxShufflePerm_natAdd_val hm hk c
      have hc := hcol c; simp only [A, Matrix.of_apply, Matrix.transpose_apply, hτc]
      by_cases hzero : n + (c : ℕ) - μ.colLen c = 0
      · have hc0 : (c : ℕ) = 0 := by omega
        have hcolc : μ.colLen c = n := by omega
        have hcol0 : μ.colLen 0 = n := by rwa [← hc0]
        have hne : μ.rowLen (n - 1) ≠ 0 := hcol0_iff.mp hcol0
        rw [ite_eq_left hzero]
        have hcs : colScale c = 2 := by simp [colScale, hc0, hne]
        rw [hcs, hc0, hcol0, Nat.cast_zero, sub_zero, dotEsymm_center_symm (R := R) n (r : ℤ) x]
        ring
      · have hnot : ¬((c : ℕ) = 0 ∧ μ.rowLen (n - 1) ≠ 0) := by
          rintro ⟨hc0, hne⟩; have hcol0 := hcol0_iff.mpr hne; rw [hc0, hcol0] at hzero; omega
        rw [ite_eq_right hzero]
        have hcs : colScale c = 1 := by simp [colScale, hnot]
        rw [hcs, one_mul,
          show ((n : ℤ) + r - ((n + (c : ℕ) - μ.colLen c : ℕ) : ℤ)) = (μ.colLen c : ℤ) - c + r by
            omega,
          show ((n : ℤ) + r + ((n + (c : ℕ) - μ.colLen c : ℕ) : ℤ)) =
            2 * (n : ℤ) - ((μ.colLen c : ℤ) - c - r) by omega, dotEsymm_symm]; ring
    change (Matrix.of fun r c : Fin k ↦ colScale c * A r (τ (Fin.natAdd n c))).det = _
    rw [hmat, det_neg_one_pow_mul_rows_cols, Matrix.det_transpose]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [add_comm]
  rw [hdetA_id, hdetB_id, hdetB_τ] at hblk
  have hblk_s := congrArg ((if μ.rowLen (n - 1) = 0 then (1 : R) else 2) * ·) hblk
  rw [mul_smul_comm, ← mul_assoc, hdetA_τ] at hblk_s
  have hrhs : (if μ.rowLen (n - 1) = 0 then (1 : R) else 2) *
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) •
          (soEvenSumMatrix n ((fun i : Fin n ↦ (μ.rowLen i : ℤ)) + soEvenRho n) x).det) * 2) =
      Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) •
        ((if μ.rowLen (n - 1) = 0 then (2 : R) else 4) *
          (soEvenSumMatrix n ((fun i : Fin n ↦ (μ.rowLen i : ℤ)) + soEvenRho n) x).det) := by
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
    by_cases hz : μ.rowLen (n - 1) = 0 <;> simp [hz] <;> ring
  rw [hrhs] at hblk_s
  exact cancel_revPerm_sign n _ _ _ _ _ (sign_boxShuffle_cancel hm hk) hblk_s

/-- **Even-Orthogonal (`Dₙ`, `O(2n)`) Classical Dual Jacobi--Trudi Identity (integer form)**:
over EVERY commutative ring `K`, for `1 ≤ k`, `μ ≤ rectangle n k`, and `x : Fin n → Kˣ`,
`2 * oEvenCharacter n (fun i ↦ μ.rowLen i) x = det (ė_{μ'_i - i + j}(x) + ė_{μ'_i - i - j}(x))`. -/
theorem two_mul_oEvenCharacter_eq_det_dotEsymm {K : Type*} [CommRing K] {n k : ℕ} (hk1 : 1 ≤ k)
    {μ : YoungDiagram} (hμ : μ ≤ YoungDiagram.rectangle n k) (x : Fin n → Kˣ) :
    2 * oEvenCharacter n (fun i ↦ (μ.rowLen i : ℤ)) x =
      (Matrix.of fun i j : Fin k ↦
        dotEsymm n K ((μ.colLen i : ℤ) - i + j) x +
          dotEsymm n K ((μ.colLen i : ℤ) - i - j) x).det := by
  cases n with
  | zero =>
    have hμbot : μ = ⊥ := le_bot_iff.mp (by simpa using hμ); subst hμbot
    rw [show (fun i : Fin 0 ↦ ((⊥ : YoungDiagram).rowLen i : ℤ)) = 0 from funext fun i ↦ i.elim0,
      oEvenCharacter_zero_weight, mul_one]; symm
    rw [Matrix.det_of_isUpperTriangular fun i j hij ↦ by
      simp only [Matrix.of_apply, YoungDiagram.colLen_bot, Nat.cast_zero, zero_sub]
      have : (j : ℕ) < (i : ℕ) := hij
      rw [dotEsymm_of_neg (by omega), dotEsymm_of_neg (by omega), add_zero]]
    rw [Finset.prod_eq_single (⟨0, hk1⟩ : Fin k)]
    · simp only [Matrix.of_apply, YoungDiagram.colLen_bot, Nat.cast_zero,
        sub_zero, add_zero, dotEsymm_zero]; norm_num
    · intro i _ hi
      have hipos : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
      simp only [Matrix.of_apply, YoungDiagram.colLen_bot, Nat.cast_zero, zero_sub,
        neg_add_cancel, dotEsymm_zero]
      rw [dotEsymm_of_neg (by omega : -((i : ℕ) : ℤ) - (i : ℕ) < 0), add_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_pos m
    have huniv_frac : 2 * oEvenCharacter (m + 1) (fun i ↦ (μ.rowLen i : ℤ)) (univUnit (m + 1)) =
        (Matrix.of fun i j : Fin k ↦
          dotEsymm (m + 1) (FractionRing (UnivLaurent (m + 1))) ((μ.colLen i : ℤ) - i + j)
              (univUnit (m + 1)) +
            dotEsymm (m + 1) (FractionRing (UnivLaurent (m + 1))) ((μ.colLen i : ℤ) - i - j)
              (univUnit (m + 1))).det := by
      refine mul_right_cancel₀ (soEvenWeylDenom_univUnit_ne_zero (m + 1)) ?_
      rw [soEvenWeylDenom_mul_det_dotEsymm hn hk1 hμ]
      have hchar := oEvenCharacter_mul_soEvenWeylDenom hn (isSpDominantWeight_rowLen (m + 1) μ)
        (univUnit (m + 1))
      by_cases hz : μ.rowLen (m + 1 - 1) = 0
      · have hz' : ((μ.rowLen (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) : ℤ)) = 0 := by
          exact_mod_cast hz
        rw [ite_eq_left hz]; rw [ite_eq_left hz'] at hchar; linear_combination hchar
      · have hz' : ((μ.rowLen (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) : ℤ)) ≠ 0 := by
          exact_mod_cast hz
        rw [ite_eq_right hz]; rw [ite_eq_right hz', add_zero, one_mul] at hchar
        linear_combination 2 * hchar
    let φ := algebraMap (UnivLaurent (m + 1)) (FractionRing (UnivLaurent (m + 1)))
    have huniv : 2 * oEvenCharacter (m + 1) (fun i ↦ (μ.rowLen i : ℤ))
        (laurentVarUnit (R := ℤ)) =
        (Matrix.of fun i j : Fin k ↦
          dotEsymm (m + 1) (UnivLaurent (m + 1)) ((μ.colLen i : ℤ) - i + j)
              (laurentVarUnit (R := ℤ)) +
            dotEsymm (m + 1) (UnivLaurent (m + 1)) ((μ.colLen i : ℤ) - i - j)
              (laurentVarUnit (R := ℤ))).det := by
      refine IsFractionRing.injective (UnivLaurent (m + 1))
        (FractionRing (UnivLaurent (m + 1))) ?_
      change φ _ = φ _
      rw [map_mul, map_ofNat, map_oEvenCharacter, map_det_dotEsymm_add φ]
      exact huniv_frac
    have heval := congrArg (evalLaurent (R := ℤ) x) huniv
    rw [map_mul, map_ofNat, map_oEvenCharacter, map_det_dotEsymm_add (evalLaurent (R := ℤ) x),
      map_evalLaurent_laurentVarUnit x] at heval
    exact heval

/-- **Even-Orthogonal (`Dₙ`, `O(2n)`) Classical Dual Jacobi--Trudi Identity (field form)**:
over any field `K` with `2 ≠ 0`, for `1 ≤ k`, `μ ≤ rectangle n k`, and `x : Fin n → Kˣ`,
`oEvenCharacter n (fun i ↦ μ.rowLen i) x = (1/2) * det (ė_{μ'_i - i + j} + ė_{μ'_i - i - j})`. -/
theorem oEvenCharacter_eq_half_det_dotEsymm {K : Type*} [Field K] [NeZero (2 : K)] {n k : ℕ}
    (hk1 : 1 ≤ k) {μ : YoungDiagram} (hμ : μ ≤ YoungDiagram.rectangle n k) (x : Fin n → Kˣ) :
    oEvenCharacter n (fun i ↦ (μ.rowLen i : ℤ)) x =
      (1 / 2 : K) * (Matrix.of fun i j : Fin k ↦
        dotEsymm n K ((μ.colLen i : ℤ) - i + j) x +
          dotEsymm n K ((μ.colLen i : ℤ) - i - j) x).det := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [← two_mul_oEvenCharacter_eq_det_dotEsymm hk1 hμ x]; field_simp

end ClassicalDualJacobiTrudi

/-! ## Section 2: Concrete Non-Vacuity Witnesses (`n = 2, k = 2` on `ℚˣ`) -/

section Witnesses

private theorem dotEsymm_fin_two_vals (x : Fin 2 → ℚˣ) :
    dotEsymm 2 ℚ 0 x = 1 ∧
      dotEsymm 2 ℚ 1 x = (x 0 : ℚ) + (x 1 : ℚ) + ((x 0)⁻¹ : ℚˣ) + ((x 1)⁻¹ : ℚˣ) ∧
      dotEsymm 2 ℚ 2 x =
        2 + ((x 0 : ℚ) + ((x 0)⁻¹ : ℚˣ)) * ((x 1 : ℚ) + ((x 1)⁻¹ : ℚˣ)) ∧
      dotEsymm 2 ℚ 3 x = (x 0 : ℚ) + (x 1 : ℚ) + ((x 0)⁻¹ : ℚˣ) + ((x 1)⁻¹ : ℚˣ) ∧
      dotEsymm 2 ℚ 4 x = 1 := by
  have hgen := prod_one_add_mul_inv_eq_sum_dotEsymm 2 x
  have hc : ∀ m : ℕ, m ≤ 4 →
      (∏ i : Fin 2, (1 + Polynomial.C (x i : ℚ) * Polynomial.X) *
        (1 + Polynomial.C (((x i)⁻¹ : ℚˣ) : ℚ) * Polynomial.X)).coeff m =
      dotEsymm 2 ℚ (m : ℤ) x := fun m hm ↦ by
    rw [hgen, Polynomial.finsetSum_coeff, Finset.sum_eq_single m (fun _ _ hbm ↦ by simp [hbm.symm])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot),
      Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  have hprod : (∏ i : Fin 2, (1 + Polynomial.C (x i : ℚ) * Polynomial.X) *
        (1 + Polynomial.C (((x i)⁻¹ : ℚˣ) : ℚ) * Polynomial.X)) =
      (1 + Polynomial.C ((x 0 : ℚ) + ((x 0)⁻¹ : ℚˣ)) * Polynomial.X + Polynomial.X ^ 2) *
        (1 + Polynomial.C ((x 1 : ℚ) + ((x 1)⁻¹ : ℚˣ)) * Polynomial.X + Polynomial.X ^ 2) := by
    rw [Fin.prod_univ_two]
    have hp : ∀ i : Fin 2, (1 + Polynomial.C (x i : ℚ) * Polynomial.X) *
        (1 + Polynomial.C (((x i)⁻¹ : ℚˣ) : ℚ) * Polynomial.X) =
        1 + Polynomial.C ((x i : ℚ) + ((x i)⁻¹ : ℚˣ)) * Polynomial.X + Polynomial.X ^ 2 :=
      fun i ↦ by
        have hm : Polynomial.C (x i : ℚ) * Polynomial.C (((x i)⁻¹ : ℚˣ) : ℚ) = 1 := by
          rw [← map_mul, Units.mul_inv, map_one]
        rw [map_add]; linear_combination Polynomial.X ^ 2 * hm
    rw [hp 0, hp 1]
  have h1 : dotEsymm 2 ℚ 1 x = (x 0 : ℚ) + (x 1 : ℚ) + ((x 0)⁻¹ : ℚˣ) + ((x 1)⁻¹ : ℚˣ) := by
    have h := hc 1 (by decide); rw [hprod, Nat.cast_one] at h
    rw [← h, Polynomial.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]; ring
  have h2 : dotEsymm 2 ℚ 2 x =
      2 + ((x 0 : ℚ) + ((x 0)⁻¹ : ℚˣ)) * ((x 1 : ℚ) + ((x 1)⁻¹ : ℚˣ)) := by
    have h := hc 2 (by decide); rw [hprod, Nat.cast_ofNat] at h
    rw [← h, Polynomial.coeff_mul, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]; ring
  refine ⟨dotEsymm_zero 2 x, h1, h2, ?_, dotEsymm_two_mul 2 x⟩
  have h3 := dotEsymm_symm (R := ℚ) 2 1 x; norm_num at h3; rw [h3, h1]

private theorem dotEsymm_fin_two_two_three {x : Fin 2 → ℚˣ} (hx0 : (x 0 : ℚ) = 2)
    (hx1 : (x 1 : ℚ) = 3) :
    dotEsymm 2 ℚ 0 x = 1 ∧ dotEsymm 2 ℚ 1 x = 35 / 6 ∧ dotEsymm 2 ℚ 2 x = 62 / 6 ∧
      dotEsymm 2 ℚ 3 x = 35 / 6 ∧ dotEsymm 2 ℚ 4 x = 1 := by
  have hx0_inv : (((x 0)⁻¹ : ℚˣ) : ℚ) = 1 / 2 := by
    have h : (x 0 : ℚ) * (((x 0)⁻¹ : ℚˣ) : ℚ) = 1 := by exact_mod_cast Units.mul_inv (x 0)
    rw [hx0] at h; linarith
  have hx1_inv : (((x 1)⁻¹ : ℚˣ) : ℚ) = 1 / 3 := by
    have h : (x 1 : ℚ) * (((x 1)⁻¹ : ℚˣ) : ℚ) = 1 := by exact_mod_cast Units.mul_inv (x 1)
    rw [hx1] at h; linarith
  obtain ⟨he0, he1, he2, he3, he4⟩ := dotEsymm_fin_two_vals x
  refine ⟨he0, ?_, ?_, ?_, he4⟩
  · rw [he1, hx0, hx1, hx0_inv, hx1_inv]; norm_num
  · rw [he2, hx0, hx1, hx0_inv, hx1_inv]; norm_num
  · rw [he3, hx0, hx1, hx0_inv, hx1_inv]; norm_num

private theorem dualJacobiTrudi_witness_chars {μ : YoungDiagram}
    (hμ : μ ≤ YoungDiagram.rectangle 2 2) {c₀ c₁ : ℕ}
    (hc0 : μ.colLen 0 = c₀) (hc1 : μ.colLen 1 = c₁) {x : Fin 2 → ℚˣ} {vB vC vD : ℚ}
    (hB : (dotEsymm 2 ℚ c₀ x + dotEsymm 2 ℚ ((c₀ : ℤ) - 1) x) *
        (dotEsymm 2 ℚ c₁ x + dotEsymm 2 ℚ ((c₁ : ℤ) - 3) x) -
      (dotEsymm 2 ℚ ((c₀ : ℤ) + 1) x + dotEsymm 2 ℚ ((c₀ : ℤ) - 2) x) *
        (dotEsymm 2 ℚ ((c₁ : ℤ) - 1) x + dotEsymm 2 ℚ ((c₁ : ℤ) - 2) x) = vB)
    (hC : (dotEsymm 2 ℚ c₀ x - dotEsymm 2 ℚ ((c₀ : ℤ) - 2) x) *
        (dotEsymm 2 ℚ c₁ x - dotEsymm 2 ℚ ((c₁ : ℤ) - 4) x) -
      (dotEsymm 2 ℚ ((c₀ : ℤ) + 1) x - dotEsymm 2 ℚ ((c₀ : ℤ) - 3) x) *
        (dotEsymm 2 ℚ ((c₁ : ℤ) - 1) x - dotEsymm 2 ℚ ((c₁ : ℤ) - 3) x) = vC)
    (hD : (1 / 2 : ℚ) * ((dotEsymm 2 ℚ c₀ x + dotEsymm 2 ℚ c₀ x) *
        (dotEsymm 2 ℚ c₁ x + dotEsymm 2 ℚ ((c₁ : ℤ) - 2) x) -
      (dotEsymm 2 ℚ ((c₀ : ℤ) + 1) x + dotEsymm 2 ℚ ((c₀ : ℤ) - 1) x) *
        (dotEsymm 2 ℚ ((c₁ : ℤ) - 1) x + dotEsymm 2 ℚ ((c₁ : ℤ) - 1) x)) = vD) :
    μ ≤ YoungDiagram.rectangle 2 2 ∧
      soOddCharacter 2 (fun i ↦ (μ.rowLen i : ℤ)) x = vB ∧
      spCharacter 2 (fun i ↦ (μ.rowLen i : ℤ)) x = vC ∧
      oEvenCharacter 2 (fun i ↦ (μ.rowLen i : ℤ)) x = vD := by
  refine ⟨hμ, ?_, ?_, ?_⟩
  · rw [soOddCharacter_eq_det_dotEsymm hμ x, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, hc0, hc1, Nat.cast_zero, Nat.cast_one,
      sub_zero, add_zero]
    rw [show (c₁ : ℤ) - 1 + 1 = c₁ by ring, show (c₁ : ℤ) - 1 - 1 - 1 = c₁ - 3 by ring,
      show (c₀ : ℤ) - 1 - 1 = c₀ - 2 by ring, show (c₁ : ℤ) - 1 - 1 = c₁ - 2 by ring]
    exact hB
  · rw [spCharacter_eq_det_dotEsymm hμ x, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, hc0, hc1, Nat.cast_zero, Nat.cast_one,
      sub_zero, add_zero]
    rw [show (c₁ : ℤ) - 1 + 1 = c₁ by ring, show (c₁ : ℤ) - 1 - 1 - 2 = c₁ - 4 by ring,
      show (c₀ : ℤ) - 1 - 2 = c₀ - 3 by ring, show (c₁ : ℤ) - 1 - 2 = c₁ - 3 by ring]
    exact hC
  · rw [oEvenCharacter_eq_half_det_dotEsymm (by decide) hμ x, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, hc0, hc1, Nat.cast_zero, Nat.cast_one,
      sub_zero, add_zero]
    rw [show (c₁ : ℤ) - 1 + 1 = c₁ by ring, show (c₁ : ℤ) - 1 - 1 = c₁ - 2 by ring]
    exact hD

/-- Non-vacuity witness (`n = 2, k = 2`, `μ = (2, 1)`, `x = ![2, 3]` over `ℚˣ`): verifies all
three classical dual Jacobi--Trudi identities (`B₂`, `C₂`, `D₂`) simultaneously with explicit
nonzero rational values. -/
theorem dualJacobiTrudi_witness_two_one :
    let μ : YoungDiagram := YoungDiagram.ofRowLensFin ![2, 1] (by decide)
    let x : Fin 2 → ℚˣ := ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)]
    μ ≤ YoungDiagram.rectangle 2 2 ∧
      soOddCharacter 2 (fun i ↦ (μ.rowLen i : ℤ)) x = 3149 / 36 ∧
      spCharacter 2 (fun i ↦ (μ.rowLen i : ℤ)) x = 875 / 18 ∧
      oEvenCharacter 2 (fun i ↦ (μ.rowLen i : ℤ)) x = 875 / 18 := by
  let μ : YoungDiagram := YoungDiagram.ofRowLensFin ![2, 1] (by decide)
  let x : Fin 2 → ℚˣ := ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)]
  have hr0 : μ.rowLen 0 = 2 := YoungDiagram.rowLen_ofRowLensFin (![2, 1] : Fin 2 → ℕ) (by decide) 0
  have hr1 : μ.rowLen 1 = 1 := YoungDiagram.rowLen_ofRowLensFin (![2, 1] : Fin 2 → ℕ) (by decide) 1
  have hμ : μ ≤ YoungDiagram.rectangle 2 2 :=
    YoungDiagram.le_rectangle_iff.mpr ⟨YoungDiagram.colLen_zero_ofRowLensFin_le _ _, by omega⟩
  have hcol0 : μ.colLen 0 = 2 := le_antisymm (YoungDiagram.colLen_zero_ofRowLensFin_le _ _)
    (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)))
  have hcol1 : μ.colLen 1 = 1 := le_antisymm (by
      by_contra hgt
      have := YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : 1 < μ.colLen 1)); omega)
    (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)))
  obtain ⟨he0, he1, he2, he3, he4⟩ :=
    dotEsymm_fin_two_two_three (x := x) (by simp [x]) (by simp [x])
  exact dualJacobiTrudi_witness_chars (x := x) hμ hcol0 hcol1
    (by norm_num [he0, he1, he2, he3, he4]) (by norm_num [he0, he1, he2, he3, he4])
    (by norm_num [he0, he1, he2, he3, he4])

/-- Non-vacuity witness (`n = 2, k = 2`, `μ = (1, 0)` with `λ₁ = 0`, `x = ![2, 3]` over `ℚˣ`):
exercises the `λₙ₋₁ = 0` branch of `O(4)` alongside `SO(5)` and `Sp(4)`. -/
theorem dualJacobiTrudi_witness_one_zero :
    let μ : YoungDiagram := YoungDiagram.ofRowLensFin ![1, 0] (by decide)
    let x : Fin 2 → ℚˣ := ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)]
    μ ≤ YoungDiagram.rectangle 2 2 ∧
      soOddCharacter 2 (fun i ↦ (μ.rowLen i : ℤ)) x = 41 / 6 ∧
      spCharacter 2 (fun i ↦ (μ.rowLen i : ℤ)) x = 35 / 6 ∧
      oEvenCharacter 2 (fun i ↦ (μ.rowLen i : ℤ)) x = 35 / 6 := by
  let μ : YoungDiagram := YoungDiagram.ofRowLensFin ![1, 0] (by decide)
  let x : Fin 2 → ℚˣ := ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)]
  have hr0 : μ.rowLen 0 = 1 := YoungDiagram.rowLen_ofRowLensFin (![1, 0] : Fin 2 → ℕ) (by decide) 0
  have hr1 : μ.rowLen 1 = 0 := YoungDiagram.rowLen_ofRowLensFin (![1, 0] : Fin 2 → ℕ) (by decide) 1
  have hμ : μ ≤ YoungDiagram.rectangle 2 2 :=
    YoungDiagram.le_rectangle_iff.mpr ⟨YoungDiagram.colLen_zero_ofRowLensFin_le _ _, by omega⟩
  have hcol0 : μ.colLen 0 = 1 := le_antisymm (by
      by_contra hgt
      have := YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : 1 < μ.colLen 0)); omega)
    (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)))
  have hcol1 : μ.colLen 1 = 0 := by
    by_contra hne
    have := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : 0 < μ.colLen 1)); omega
  obtain ⟨he0, he1, he2, he3, he4⟩ :=
    dotEsymm_fin_two_two_three (x := x) (by simp [x]) (by simp [x])
  exact dualJacobiTrudi_witness_chars (x := x) hμ hcol0 hcol1
    (by norm_num [he0, he1, he2, he3, he4]) (by norm_num [he0, he1, he2, he3, he4])
    (by norm_num [he0, he1, he2, he3, he4])

end Witnesses

end WeylCharacter
