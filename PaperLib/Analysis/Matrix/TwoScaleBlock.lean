/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Analysis.Complex.DegreeDropRoots
import PaperLib.LinearAlgebra.Matrix.BlockEigenvalue
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic

/-!
# Eigenvalue Asymptotics of Two-Scale Block Matrices

This module develops the algebraic API and singular-perturbation eigenvalue asymptotics for
generalized two-scale `2 × 2` block matrices
`twoScaleBlock K L H G ε = fromBlocks (ε • K) (ε • L) H G` over arbitrary finite index types
`ι₁` and `ι₂` under standard Lean axioms:

1. **Two-scale block matrix API**: `PaperLib.Matrix.twoScaleBlock`, entrywise and specialization
   identities (`twoScaleBlock_def`, `twoScaleBlock_apply_*`, `twoScaleBlock_zero`,
   `twoScaleBlock_smul`, `twoScaleBlock_map`), and the `ε = 0` characteristic polynomial
   factorization `PaperLib.Matrix.charpoly_twoScaleBlock_zero`.
2. **Hermitian and symmetric preservation for generalized Schur complements**: preservation of
   `IsHermitian` and `IsSymm` under `Matrix.genSchurComplement₂₂ K L H G⁻¹` (`= K - L * G⁻¹ * H`),
   including the coupling patterns `H = Lᴴ`, `H = -Lᴴ`, `H = Lᵀ`, and `H = -Lᵀ`.
3. **Complex and real two-scale eigenvalue asymptotics**: when `G` is invertible, the
   `Fintype.card ι₁ + Fintype.card ι₂` eigenvalues of `twoScaleBlock K L H G ε` split as `ε → 0`
   into `Fintype.card ι₁` slow eigenvalues `Λ ε (Sum.inl i) = ε * μ i + o(ε)` governed by the
   eigenvalues `μ` of `genSchurComplement₂₂ K L H G⁻¹` and `Fintype.card ι₂` fast eigenvalues
   `Λ ε (Sum.inr j) → ν j` converging to the eigenvalues `ν` of `G`
   (`PaperLib.Matrix.exists_eigenvalue_asymptotics_twoScaleBlock`,
   `PaperLib.Matrix.exists_eigenvalue_asymptotics_twoScaleBlock_real`, and
   `PaperLib.Matrix.exists_real_eigenvalue_asymptotics_twoScaleBlock_of_isSymm`).

## Main definitions

* `PaperLib.Matrix.twoScaleBlock`: the two-scale `2 × 2` block matrix
  `fromBlocks (ε • K) (ε • L) H G`.

## Main results

* `PaperLib.Matrix.twoScaleBlock_def`, `PaperLib.Matrix.twoScaleBlock_apply_inl_inl`,
  `PaperLib.Matrix.twoScaleBlock_apply_inl_inr`, `PaperLib.Matrix.twoScaleBlock_apply_inr_inl`,
  `PaperLib.Matrix.twoScaleBlock_apply_inr_inr`, `PaperLib.Matrix.twoScaleBlock_zero`,
  `PaperLib.Matrix.twoScaleBlock_smul`, `PaperLib.Matrix.twoScaleBlock_map`,
  `PaperLib.Matrix.charpoly_twoScaleBlock_zero`.
* `PaperLib.Matrix.IsHermitian.genSchurComplement₂₂`,
  `PaperLib.Matrix.IsHermitian.genSchurComplement₂₂_of_conjTranspose`,
  `PaperLib.Matrix.IsHermitian.genSchurComplement₂₂_of_neg_conjTranspose`,
  `PaperLib.Matrix.IsSymm.genSchurComplement₂₂`,
  `PaperLib.Matrix.IsSymm.genSchurComplement₂₂_of_transpose`,
  `PaperLib.Matrix.IsSymm.genSchurComplement₂₂_of_neg_transpose`.
* `PaperLib.Matrix.exists_eigenvalue_asymptotics_twoScaleBlock`: complex two-scale eigenvalue
  asymptotics.
* `PaperLib.Matrix.exists_eigenvalue_asymptotics_twoScaleBlock_real`: real-matrix and
  real-parameter two-scale eigenvalue asymptotics via complexification.
* `PaperLib.Matrix.exists_real_eigenvalue_asymptotics_twoScaleBlock_of_isSymm`,
  `PaperLib.Matrix.exists_real_eigenvalue_asymptotics_twoScaleBlock_of_isSymm_transpose`,
  `PaperLib.Matrix.exists_real_eigenvalue_asymptotics_twoScaleBlock_of_isSymm_neg_transpose`:
  real symmetric two-scale eigenvalue asymptotics with real leading-order eigenvalues `μ` and `ν`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 1985,
  DOI `10.1017/cbo9780511810817`.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics, Vol. 169, Springer, 1997,
  DOI `10.1007/978-1-4612-0653-8`.
* F. Zhang (ed.), *The Schur Complement and Its Applications*, Numerical Methods and Algorithms,
  Vol. 4, Springer, 2005, DOI `10.1007/b105056`, ISBN `0387242716`.
-/

namespace PaperLib

public section

namespace Matrix

open Asymptotics Filter Topology
open _root_.Matrix _root_.Polynomial

/-! ### 1. Two-scale block matrix API -/

section TwoScaleBlockAPI

section Basic

variable {ι₁ ι₂ R : Type*} [CommRing R]

/-- The generalized two-scale `2 × 2` block matrix
`fromBlocks (ε • K) (ε • L) H G : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R`. -/
def twoScaleBlock (K : _root_.Matrix ι₁ ι₁ R) (L : _root_.Matrix ι₁ ι₂ R)
    (H : _root_.Matrix ι₂ ι₁ R) (G : _root_.Matrix ι₂ ι₂ R) (ε : R) :
    _root_.Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R :=
  fromBlocks (ε • K) (ε • L) H G

/-- Definitional equation for `PaperLib.Matrix.twoScaleBlock`. -/
theorem twoScaleBlock_def (K : _root_.Matrix ι₁ ι₁ R) (L : _root_.Matrix ι₁ ι₂ R)
    (H : _root_.Matrix ι₂ ι₁ R) (G : _root_.Matrix ι₂ ι₂ R) (ε : R) :
    twoScaleBlock K L H G ε = fromBlocks (ε • K) (ε • L) H G := by
  unfold twoScaleBlock
  rfl

/-- Upper-left block entry of `PaperLib.Matrix.twoScaleBlock`. -/
@[simp]
theorem twoScaleBlock_apply_inl_inl (K : _root_.Matrix ι₁ ι₁ R) (L : _root_.Matrix ι₁ ι₂ R)
    (H : _root_.Matrix ι₂ ι₁ R) (G : _root_.Matrix ι₂ ι₂ R) (ε : R) (i j : ι₁) :
    twoScaleBlock K L H G ε (Sum.inl i) (Sum.inl j) = ε * K i j := by
  simp [twoScaleBlock_def]

/-- Upper-right block entry of `PaperLib.Matrix.twoScaleBlock`. -/
@[simp]
theorem twoScaleBlock_apply_inl_inr (K : _root_.Matrix ι₁ ι₁ R) (L : _root_.Matrix ι₁ ι₂ R)
    (H : _root_.Matrix ι₂ ι₁ R) (G : _root_.Matrix ι₂ ι₂ R) (ε : R) (i : ι₁) (j : ι₂) :
    twoScaleBlock K L H G ε (Sum.inl i) (Sum.inr j) = ε * L i j := by
  simp [twoScaleBlock_def]

/-- Lower-left block entry of `PaperLib.Matrix.twoScaleBlock`. -/
@[simp]
theorem twoScaleBlock_apply_inr_inl (K : _root_.Matrix ι₁ ι₁ R) (L : _root_.Matrix ι₁ ι₂ R)
    (H : _root_.Matrix ι₂ ι₁ R) (G : _root_.Matrix ι₂ ι₂ R) (ε : R) (i : ι₂) (j : ι₁) :
    twoScaleBlock K L H G ε (Sum.inr i) (Sum.inl j) = H i j := by
  simp [twoScaleBlock_def]

/-- Lower-right block entry of `PaperLib.Matrix.twoScaleBlock`. -/
@[simp]
theorem twoScaleBlock_apply_inr_inr (K : _root_.Matrix ι₁ ι₁ R) (L : _root_.Matrix ι₁ ι₂ R)
    (H : _root_.Matrix ι₂ ι₁ R) (G : _root_.Matrix ι₂ ι₂ R) (ε : R) (i j : ι₂) :
    twoScaleBlock K L H G ε (Sum.inr i) (Sum.inr j) = G i j := by
  simp [twoScaleBlock_def]

/-- At `ε = 0`, `PaperLib.Matrix.twoScaleBlock` reduces to the block lower-triangular matrix
`fromBlocks 0 0 H G`. -/
@[simp]
theorem twoScaleBlock_zero (K : _root_.Matrix ι₁ ι₁ R) (L : _root_.Matrix ι₁ ι₂ R)
    (H : _root_.Matrix ι₂ ι₁ R) (G : _root_.Matrix ι₂ ι₂ R) :
    twoScaleBlock K L H G 0 = fromBlocks 0 0 H G := by
  simp [twoScaleBlock_def]

/-- Scalar multiplication acts entrywise on the blocks of `PaperLib.Matrix.twoScaleBlock`. -/
theorem twoScaleBlock_smul (c : R) (K : _root_.Matrix ι₁ ι₁ R) (L : _root_.Matrix ι₁ ι₂ R)
    (H : _root_.Matrix ι₂ ι₁ R) (G : _root_.Matrix ι₂ ι₂ R) (ε : R) :
    c • twoScaleBlock K L H G ε = twoScaleBlock (c • K) (c • L) (c • H) (c • G) ε := by
  simp only [twoScaleBlock_def, fromBlocks_smul, smul_comm c ε]

end Basic

section Map

variable {ι₁ ι₂ R S : Type*} [CommRing R] [CommRing S]

/-- Mapping a ring homomorphism entrywise commutes with `PaperLib.Matrix.twoScaleBlock`. -/
@[simp]
theorem twoScaleBlock_map (f : R →+* S) (K : _root_.Matrix ι₁ ι₁ R) (L : _root_.Matrix ι₁ ι₂ R)
    (H : _root_.Matrix ι₂ ι₁ R) (G : _root_.Matrix ι₂ ι₂ R) (ε : R) :
    (twoScaleBlock K L H G ε).map f =
      twoScaleBlock (K.map f) (L.map f) (H.map f) (G.map f) (f ε) := by
  ext i j
  cases i <;> cases j <;> simp [twoScaleBlock_def]

end Map

section CharpolyZero

variable {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  [CommRing R]

/-- At `ε = 0`, the characteristic polynomial of `PaperLib.Matrix.twoScaleBlock K L H G 0`
equals `X ^ Fintype.card ι₁ * G.charpoly`. -/
theorem charpoly_twoScaleBlock_zero (K : _root_.Matrix ι₁ ι₁ R) (L : _root_.Matrix ι₁ ι₂ R)
    (H : _root_.Matrix ι₂ ι₁ R) (G : _root_.Matrix ι₂ ι₂ R) :
    (twoScaleBlock K L H G 0).charpoly = X ^ Fintype.card ι₁ * G.charpoly := by
  rw [twoScaleBlock_zero, charpoly, charmatrix]
  have hmat :
      scalar (ι₁ ⊕ ι₂) X - C.mapMatrix (fromBlocks (0 : _root_.Matrix ι₁ ι₁ R) 0 H G) =
        fromBlocks (scalar ι₁ X) 0 (-(H.map C)) (scalar ι₂ X - C.mapMatrix G) := by
    ext i j
    cases i <;> cases j <;> simp [scalar_apply, diagonal_apply]
  rw [hmat, det_fromBlocks_zero₁₂]
  have hdet : (scalar ι₁ (X : R[X])).det = X ^ Fintype.card ι₁ := by
    change (diagonal fun _ : ι₁ ↦ (X : R[X])).det = X ^ Fintype.card ι₁
    rw [det_diagonal, Finset.prod_const, Finset.card_univ]
  rw [hdet]
  rfl

end CharpolyZero

end TwoScaleBlockAPI

/-! ### 2. Symmetry and Hermitian preservation for generalized Schur complements -/

section SchurSymmetry

section HermitianBase

variable {ι₁ ι₂ R : Type*} [Fintype ι₂] [CommRing R] [StarRing R]

/-- If `K` and `L * M * H` are Hermitian, then the generalized `(2,2)` Schur complement
`genSchurComplement₂₂ K L H M = K - L * M * H` is Hermitian. -/
theorem IsHermitian.genSchurComplement₂₂ {K : _root_.Matrix ι₁ ι₁ R} {L : _root_.Matrix ι₁ ι₂ R}
    {H : _root_.Matrix ι₂ ι₁ R} {M : _root_.Matrix ι₂ ι₂ R} (hK : K.IsHermitian)
    (hLMH : (L * M * H).IsHermitian) :
    (_root_.Matrix.genSchurComplement₂₂ K L H M).IsHermitian := by
  rw [genSchurComplement₂₂_def]
  exact hK.sub hLMH

end HermitianBase

section HermitianInv

variable {ι₁ ι₂ R : Type*} [Fintype ι₂] [DecidableEq ι₂] [CommRing R] [StarRing R]

/-- If `K` and `G` are Hermitian over a star commutative ring, then
`genSchurComplement₂₂ K L Lᴴ G⁻¹` is Hermitian. -/
theorem IsHermitian.genSchurComplement₂₂_of_conjTranspose {K : _root_.Matrix ι₁ ι₁ R}
    (L : _root_.Matrix ι₁ ι₂ R) {G : _root_.Matrix ι₂ ι₂ R} (hK : K.IsHermitian)
    (hG : G.IsHermitian) :
    (_root_.Matrix.genSchurComplement₂₂ K L Lᴴ G⁻¹).IsHermitian := by
  refine IsHermitian.genSchurComplement₂₂ hK ?_
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_nonsing_inv, hG.eq, _root_.Matrix.mul_assoc]

/-- If `K` and `G` are Hermitian over a star commutative ring, then
`genSchurComplement₂₂ K L (-Lᴴ) G⁻¹` is Hermitian. -/
theorem IsHermitian.genSchurComplement₂₂_of_neg_conjTranspose {K : _root_.Matrix ι₁ ι₁ R}
    (L : _root_.Matrix ι₁ ι₂ R) {G : _root_.Matrix ι₂ ι₂ R} (hK : K.IsHermitian)
    (hG : G.IsHermitian) :
    (_root_.Matrix.genSchurComplement₂₂ K L (-Lᴴ) G⁻¹).IsHermitian := by
  refine IsHermitian.genSchurComplement₂₂ hK ?_
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_neg,
    conjTranspose_conjTranspose, conjTranspose_nonsing_inv, hG.eq, _root_.Matrix.mul_neg,
    _root_.Matrix.neg_mul, _root_.Matrix.mul_assoc]

end HermitianInv

section SymmBase

variable {ι₁ ι₂ R : Type*} [Fintype ι₂] [CommRing R]

/-- If `K` and `L * M * H` are symmetric over a commutative ring, then
`genSchurComplement₂₂ K L H M = K - L * M * H` is symmetric. -/
theorem IsSymm.genSchurComplement₂₂ {K : _root_.Matrix ι₁ ι₁ R} {L : _root_.Matrix ι₁ ι₂ R}
    {H : _root_.Matrix ι₂ ι₁ R} {M : _root_.Matrix ι₂ ι₂ R} (hK : K.IsSymm)
    (hLMH : (L * M * H).IsSymm) :
    (_root_.Matrix.genSchurComplement₂₂ K L H M).IsSymm := by
  rw [genSchurComplement₂₂_def]
  exact hK.sub hLMH

end SymmBase

section SymmInv

variable {ι₁ ι₂ R : Type*} [Fintype ι₂] [DecidableEq ι₂] [CommRing R]

/-- If `K` and `G` are symmetric over a commutative ring, then
`genSchurComplement₂₂ K L Lᵀ G⁻¹` is symmetric. -/
theorem IsSymm.genSchurComplement₂₂_of_transpose {K : _root_.Matrix ι₁ ι₁ R}
    (L : _root_.Matrix ι₁ ι₂ R) {G : _root_.Matrix ι₂ ι₂ R} (hK : K.IsSymm)
    (hG : G.IsSymm) :
    (_root_.Matrix.genSchurComplement₂₂ K L Lᵀ G⁻¹).IsSymm := by
  refine IsSymm.genSchurComplement₂₂ hK ?_
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose,
    transpose_nonsing_inv, hG.eq, _root_.Matrix.mul_assoc]

/-- If `K` and `G` are symmetric over a commutative ring, then
`genSchurComplement₂₂ K L (-Lᵀ) G⁻¹` is symmetric. -/
theorem IsSymm.genSchurComplement₂₂_of_neg_transpose {K : _root_.Matrix ι₁ ι₁ R}
    (L : _root_.Matrix ι₁ ι₂ R) {G : _root_.Matrix ι₂ ι₂ R} (hK : K.IsSymm)
    (hG : G.IsSymm) :
    (_root_.Matrix.genSchurComplement₂₂ K L (-Lᵀ) G⁻¹).IsSymm := by
  refine IsSymm.genSchurComplement₂₂ hK ?_
  rw [IsSymm, transpose_mul, transpose_mul, transpose_neg, transpose_transpose,
    transpose_nonsing_inv, hG.eq, _root_.Matrix.mul_neg, _root_.Matrix.neg_mul,
    _root_.Matrix.mul_assoc]

end SymmInv

end SchurSymmetry

/-! ### 3. Eigenvalue asymptotics for two-scale block matrices -/

section Asymptotics

section Helpers

private lemma finset_sum_coeff {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha]

private lemma continuous_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun ε ↦ ∑ i ∈ s, f i ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_coeff_prod {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ[X]) (hf : ∀ i ∈ s, ∀ k : ℕ, Continuous fun ε ↦ (f i ε).coeff k)
    (k : ℕ) :
    Continuous fun ε ↦ (∏ i ∈ s, f i ε).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simpa using continuous_const
  | @insert a s ha ih =>
    have hmul :
        (fun ε ↦ (∏ i ∈ insert a s, f i ε).coeff k) =
          fun ε ↦ ∑ x ∈ Finset.antidiagonal k,
            (f a ε).coeff x.1 * (∏ i ∈ s, f i ε).coeff x.2 := by
      ext ε
      rw [Finset.prod_insert ha, coeff_mul]
    rw [hmul]
    refine continuous_finset_sum_complex _ _ fun x _ ↦ ?_
    exact (hf a (Finset.mem_insert_self a s) x.1).mul
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) x.2)

private lemma continuous_coeff_det {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℂ → _root_.Matrix n n ℂ[X])
    (hA : ∀ i j : n, ∀ k : ℕ, Continuous fun ε ↦ (A ε i j).coeff k) (k : ℕ) :
    Continuous fun ε ↦ (A ε).det.coeff k := by
  have hdet :
      (fun ε ↦ (A ε).det.coeff k) =
        fun ε ↦ ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℂ) * (∏ i : n, A ε (σ i) i).coeff k := by
    ext ε
    rw [det_apply, finset_sum_coeff]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul, coeff_intCast_mul]
  rw [hdet]
  refine continuous_finset_sum_complex _ _ fun σ _ ↦ continuous_const.mul ?_
  exact continuous_coeff_prod Finset.univ (fun i ε ↦ A ε (σ i) i)
    (fun i _ m ↦ hA (σ i) i m) k

private lemma exists_fin_of_rel_map_univ {α β : Type*} {r : α → β → Prop} {n : ℕ}
    {a : Fin n → α} {t : Multiset β} (h : Multiset.Rel r (Finset.univ.val.map a) t) :
    ∃ b : Fin n → β, t = Finset.univ.val.map b ∧ ∀ i, r (a i) (b i) := by
  induction n generalizing t with
  | zero =>
    have h0 : Finset.univ.val.map a = 0 := by simp
    rw [h0, Multiset.rel_zero_left] at h; subst h
    exact ⟨Fin.elim0, by simp, fun i ↦ i.elim0⟩
  | succ n ih =>
    have huniv : Finset.univ.val.map a = a 0 ::ₘ Finset.univ.val.map (a ∘ Fin.succ) := by
      rw [Fin.univ_succ]; simp [Function.comp_def]
    rw [huniv, Multiset.rel_cons_left] at h
    obtain ⟨y, t', hy, ht', rfl⟩ := h
    obtain ⟨b', rfl, hb'⟩ := ih ht'
    refine ⟨Fin.cons y b', ?_, fun i ↦ Fin.cases hy hb' i⟩
    rw [Fin.univ_succ]; simp [Function.comp_def]

private lemma multiset_map_univ_equiv {ι α β : Type*} [Fintype ι] [Fintype α]
    (e : ι ≃ α) (f : α → β) :
    Finset.univ.val.map (f ∘ e) = Finset.univ.val.map f := by
  classical
  have h : Finset.univ.map e.toEmbedding = (Finset.univ : Finset α) := by
    ext a; simp
  rw [← h, Finset.map_val, Multiset.map_map]; rfl

private lemma exists_fun_of_rel_map_univ {ι α β : Type*} [Fintype ι] {r : α → β → Prop}
    {a : ι → α} {t : Multiset β} (h : Multiset.Rel r (Finset.univ.val.map a) t) :
    ∃ b : ι → β, t = Finset.univ.val.map b ∧ ∀ i, r (a i) (b i) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have ha : Finset.univ.val.map a = Finset.univ.val.map (a ∘ e.symm) := by
    simpa [Function.comp_def] using (multiset_map_univ_equiv e.symm a).symm
  rw [ha] at h
  obtain ⟨bFin, ht, hb⟩ := exists_fin_of_rel_map_univ h
  refine ⟨bFin ∘ e, ?_, fun i ↦ by simpa using hb (e i)⟩
  rw [ht]
  exact (multiset_map_univ_equiv e bFin).symm

private lemma exists_prod_X_sub_C_of_monic {ι : Type*} [Fintype ι] {p : ℂ[X]}
    (hp : p.Monic) (hp_deg : p.natDegree = Fintype.card ι) :
    ∃ α : ι → ℂ, p = ∏ i : ι, (X - C (α i)) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hcard : p.roots.card = Fintype.card ι := by
    rw [← hp_deg]; exact splits_iff_card_roots.mp (IsAlgClosed.splits p)
  have hsplit : p = (p.roots.map fun z ↦ X - C z).prod :=
    (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp (hcard.trans hp_deg.symm)).symm
  set l := p.roots.toList
  have hl : l.length = Fintype.card ι := by simpa [l] using hcard
  let α : ι → ℂ := fun i ↦ l[(e i).1]'(by omega)
  have hroots : p.roots = Finset.univ.val.map α := by
    have hfin :
        (l : Multiset ℂ) =
          Finset.univ.val.map
            (fun k : Fin (Fintype.card ι) ↦ l[k.1]'(by omega)) := by
      rw [Fin.univ_val_map]
      congr 1
      exact List.ext_getElem (by simp [hl]) fun k hk _ ↦ by simp
    rw [← Multiset.coe_toList p.roots, hfin]
    exact (multiset_map_univ_equiv e
      (fun k : Fin (Fintype.card ι) ↦ l[k.1]'(by omega))).symm
  refine ⟨α, ?_⟩
  rw [hsplit, hroots, Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl

end Helpers

section SlowRescaledHelpers

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

private noncomputable def slowRescaledCharpoly (K : _root_.Matrix ι₁ ι₁ ℂ)
    (L : _root_.Matrix ι₁ ι₂ ℂ) (H : _root_.Matrix ι₂ ι₁ ℂ) (G : _root_.Matrix ι₂ ι₂ ℂ)
    (ε : ℂ) : ℂ[X] :=
  (fromBlocks (scalar ι₁ X - C.mapMatrix K) (-(L.map C)) (-(H.map C))
    (C ε • scalar ι₂ X - C.mapMatrix G)).det

private theorem charpoly_twoScaleBlock_comp_C_mul_X (K : _root_.Matrix ι₁ ι₁ ℂ)
    (L : _root_.Matrix ι₁ ι₂ ℂ) (H : _root_.Matrix ι₂ ι₁ ℂ) (G : _root_.Matrix ι₂ ι₂ ℂ)
    (ε : ℂ) :
    (twoScaleBlock K L H G ε).charpoly.comp (C ε * X) =
      C (ε ^ Fintype.card ι₁) * slowRescaledCharpoly K L H G ε := by
  let φ : ℂ[X] →+* ℂ[X] := eval₂RingHom C (C ε * X)
  have hcomp :
      (twoScaleBlock K L H G ε).charpoly.comp (C ε * X) =
        ((twoScaleBlock K L H G ε).charmatrix.map φ).det := by
    rw [charpoly, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  rw [hcomp, slowRescaledCharpoly]
  have hfactor :
      (twoScaleBlock K L H G ε).charmatrix.map φ =
        fromBlocks (C ε • (1 : _root_.Matrix ι₁ ι₁ ℂ[X])) 0 0 1 *
          fromBlocks (scalar ι₁ X - C.mapMatrix K) (-(L.map C)) (-(H.map C))
            (C ε • scalar ι₂ X - C.mapMatrix G) := by
    rw [fromBlocks_multiply]
    refine _root_.Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j
    · by_cases h : i = j <;>
        simp [twoScaleBlock_def, charmatrix, scalar_apply, φ, h, mul_sub]
    · simp [twoScaleBlock_def, charmatrix, scalar_apply, φ, C_mul]
    · simp [twoScaleBlock_def, charmatrix, scalar_apply, φ]
    · by_cases h : i = j <;>
        simp [twoScaleBlock_def, charmatrix, scalar_apply, φ, h, mul_sub]
  rw [hfactor, det_mul, det_fromBlocks_zero₁₂, det_smul, det_one, mul_one, det_one, mul_one,
    ← C_pow]

private theorem slowRescaledCharpoly_zero (K : _root_.Matrix ι₁ ι₁ ℂ)
    (L : _root_.Matrix ι₁ ι₂ ℂ) (H : _root_.Matrix ι₂ ι₁ ℂ) {G : _root_.Matrix ι₂ ι₂ ℂ}
    (hG : IsUnit G) :
    slowRescaledCharpoly K L H G 0 =
      C ((-G).det) * (_root_.Matrix.genSchurComplement₂₂ K L H G⁻¹).charpoly := by
  rw [slowRescaledCharpoly, C_0, zero_smul, zero_sub]
  have hGC : IsUnit (-(C.mapMatrix G)) := by
    simpa [RingHom.mapMatrix_apply, _root_.Matrix.map_neg] using
      (hG.map (RingHom.mapMatrix (C : ℂ →+* ℂ[X]))).neg
  rw [det_fromBlocks_neg_eq_det_mul_blockSchurMatrix _ _ _ hGC]
  have hdet : (-(C.mapMatrix G)).det = C ((-G).det) := by
    rw [← map_neg, ← RingHom.map_det]
  have hschur :
      blockSchurMatrix (scalar ι₁ X - C.mapMatrix K) (-(L.map C)) (-(C.mapMatrix G))
          (H.map C) =
        (_root_.Matrix.genSchurComplement₂₂ K L H G⁻¹).charmatrix := by
    rw [blockSchurMatrix_def, charmatrix, genSchurComplement₂₂_def]
    have hGG : G * G⁻¹ = 1 := mul_nonsing_inv G ((isUnit_iff_isUnit_det G).mp hG)
    have hinv : (-(C.mapMatrix G))⁻¹ = -(C.mapMatrix G⁻¹) := by
      refine inv_eq_right_inv ?_
      rw [neg_mul_neg, ← map_mul, hGG, map_one]
    rw [hinv, _root_.Matrix.neg_mul, _root_.Matrix.mul_neg, neg_neg,
      RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      ← _root_.Matrix.map_mul, ← _root_.Matrix.map_mul]
    refine _root_.Matrix.ext fun i j ↦ ?_
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply]
    rw [map_sub]
    ring
  rw [hdet, hschur, charpoly]

private theorem continuous_coeff_charpoly_twoScaleBlock (K : _root_.Matrix ι₁ ι₁ ℂ)
    (L : _root_.Matrix ι₁ ι₂ ℂ) (H : _root_.Matrix ι₂ ι₁ ℂ) (G : _root_.Matrix ι₂ ι₂ ℂ)
    (k : ℕ) :
    Continuous fun ε : ℂ ↦ (twoScaleBlock K L H G ε).charpoly.coeff k := by
  refine continuous_coeff_det (fun ε ↦ (twoScaleBlock K L H G ε).charmatrix) ?_ k
  intro i j m
  cases i <;> cases j <;>
    simp only [charmatrix, Matrix.sub_apply, scalar_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, twoScaleBlock_apply_inl_inl, twoScaleBlock_apply_inl_inr,
      twoScaleBlock_apply_inr_inl, twoScaleBlock_apply_inr_inr, coeff_sub, coeff_C] <;>
    split_ifs <;> fun_prop

private lemma continuous_coeff_slowRescaledCharpoly_entry (K : _root_.Matrix ι₁ ι₁ ℂ)
    (L : _root_.Matrix ι₁ ι₂ ℂ) (H : _root_.Matrix ι₂ ι₁ ℂ) (G : _root_.Matrix ι₂ ι₂ ℂ)
    (i j : ι₁ ⊕ ι₂) (m : ℕ) :
    Continuous fun ε : ℂ ↦
      (fromBlocks (scalar ι₁ X - C.mapMatrix K) (-(L.map C)) (-(H.map C))
        (C ε • scalar ι₂ X - C.mapMatrix G) i j).coeff m := by
  cases i <;> cases j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, scalar_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul, coeff_sub, coeff_neg,
      coeff_C_mul, coeff_C] <;>
    split_ifs <;> fun_prop

private theorem continuous_coeff_slowRescaledCharpoly (K : _root_.Matrix ι₁ ι₁ ℂ)
    (L : _root_.Matrix ι₁ ι₂ ℂ) (H : _root_.Matrix ι₂ ι₁ ℂ) (G : _root_.Matrix ι₂ ι₂ ℂ)
    (k : ℕ) :
    Continuous fun ε : ℂ ↦ (slowRescaledCharpoly K L H G ε).coeff k := by
  refine continuous_coeff_det (fun ε ↦ fromBlocks (scalar ι₁ X - C.mapMatrix K)
    (-(L.map C)) (-(H.map C)) (C ε • scalar ι₂ X - C.mapMatrix G)) ?_ k
  exact continuous_coeff_slowRescaledCharpoly_entry K L H G

private lemma exists_twoScaleBlock_roots_near (K : _root_.Matrix ι₁ ι₁ ℂ)
    (L : _root_.Matrix ι₁ ι₂ ℂ) (H : _root_.Matrix ι₂ ι₁ ℂ) (G : _root_.Matrix ι₂ ι₂ ℂ)
    (hG : IsUnit G) {μ : ι₁ → ℂ}
    (hμ : (_root_.Matrix.genSchurComplement₂₂ K L H G⁻¹).charpoly = ∏ i : ι₁, (X - C (μ i)))
    {ν : ι₂ → ℂ} (hν : G.charpoly = ∏ j : ι₂, (X - C (ν j))) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ε : ℂ, ε ≠ 0 → ‖ε‖ < δ →
      ∃ Λ : ι₁ ⊕ ι₂ → ℂ,
        (twoScaleBlock K L H G ε).charpoly = ∏ k : ι₁ ⊕ ι₂, (X - C (Λ k)) ∧
        (∀ i : ι₁, ‖Λ (Sum.inl i) - ε * μ i‖ < η * ‖ε‖) ∧
        (∀ j : ι₂, ‖Λ (Sum.inr j) - ν j‖ < η) := by
  classical
  let n₁ : ℕ := Fintype.card ι₁
  let n₂ : ℕ := Fintype.card ι₂
  let m : ℕ := n₁ + n₂
  have hnm : n₁ ≤ m := Nat.le_add_right n₁ n₂
  let e₁ : ι₁ ≃ Fin n₁ := Fintype.equivFin ι₁
  let P : ℂ → ℂ[X] := fun ε ↦ (twoScaleBlock K L H G ε).charpoly
  let Q : ℂ → ℂ[X] := slowRescaledCharpoly K L H G
  have hν_ne : ∀ j : ι₂, ν j ≠ 0 := by
    intro j h0
    have hdet : G.det ≠ 0 := ((isUnit_iff_isUnit_det G).mp hG).ne_zero
    have heval : G.charpoly.eval 0 = (-G).det := by
      have hm : G.charmatrix.map (evalRingHom (0 : ℂ)) = -G := by
        refine _root_.Matrix.ext fun i j ↦ ?_
        by_cases h : i = j <;> simp [charmatrix, scalar_apply, h]
      change (evalRingHom (0 : ℂ)) G.charpoly = (-G).det
      rw [charpoly, RingHom.map_det, RingHom.mapMatrix_apply, hm]
    have hprod : G.charpoly.eval 0 = 0 := by
      rw [hν, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h0])
    rw [hprod, det_neg] at heval
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hdet heval.symm
  let r₀ : ℝ :=
    if hne : (Finset.univ : Finset ι₂).Nonempty then
      (1 / 2 : ℝ) * Finset.univ.inf' hne (fun j ↦ ‖ν j‖)
    else 1
  have hr₀_pos : 0 < r₀ := by
    by_cases hne : (Finset.univ : Finset ι₂).Nonempty
    · simp only [r₀, hne, ↓reduceDIte]
      have hinf : 0 < Finset.univ.inf' hne (fun j ↦ ‖ν j‖) :=
        (Finset.lt_inf'_iff hne).mpr fun j _ ↦ norm_pos_iff.mpr (hν_ne j)
      positivity
    · simp only [r₀, hne, ↓reduceDIte]
      exact one_pos
  have hr₀_le : ∀ j : ι₂, 2 * r₀ ≤ ‖ν j‖ := by
    intro j
    have hne : (Finset.univ : Finset ι₂).Nonempty := ⟨j, Finset.mem_univ j⟩
    simp only [r₀, hne, ↓reduceDIte]
    have hle : Finset.univ.inf' hne (fun k ↦ ‖ν k‖) ≤ ‖ν j‖ :=
      Finset.inf'_le (fun k ↦ ‖ν k‖) (Finset.mem_univ j)
    linarith
  have hQ0_eq : Q 0 = C ((-G).det) * ∏ i : Fin n₁, (X - C (μ (e₁.symm i))) := by
    rw [show Q 0 = slowRescaledCharpoly K L H G 0 from rfl, slowRescaledCharpoly_zero K L H hG, hμ]
    congr 1
    exact (Fintype.prod_equiv e₁.symm _ _ fun _ ↦ rfl).symm
  have hdet_negG_ne : (-G).det ≠ 0 :=
    ((isUnit_iff_isUnit_det (-G)).mp hG.neg).ne_zero
  have hQ0_monic_prod :
      (∏ i : Fin n₁, (X - C (μ (e₁.symm i)))).Monic :=
    monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hQ0_ne : Q 0 ≠ 0 := by
    rw [hQ0_eq]
    exact mul_ne_zero (C_ne_zero.mpr hdet_negG_ne) hQ0_monic_prod.ne_zero
  have hQ0_deg : (Q 0).natDegree = n₁ := by
    rw [hQ0_eq, natDegree_C_mul hdet_negG_ne,
      natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
    simp
  have hQ0_lc : (Q 0).leadingCoeff = (-G).det := by
    rw [hQ0_eq, leadingCoeff_mul, leadingCoeff_C, hQ0_monic_prod.leadingCoeff, mul_one]
  have hQ0_fac : Q 0 = C (Q 0).leadingCoeff * ∏ i : Fin n₁, (X - C (μ (e₁.symm i))) := by
    rw [hQ0_lc]; exact hQ0_eq
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    PaperLib.Complex.exists_roots_norm_sub_lt_of_degreeDrop_of_eq_prod hnm hQ0_ne hQ0_deg hQ0_fac hη
  have hQ_coeff_nhds :
      ∀ k ≤ m, ∃ d > 0, ∀ ε : ℂ, ‖ε‖ < d → ‖(Q ε).coeff k - (Q 0).coeff k‖ < δ₁ := by
    intro k _
    have hcont : ContinuousAt (fun ε : ℂ ↦ (Q ε).coeff k) 0 :=
      (continuous_coeff_slowRescaledCharpoly K L H G k).continuousAt
    obtain ⟨d, hd_pos, hd_ball⟩ := Metric.continuousAt_iff.mp hcont δ₁ hδ₁_pos
    exact ⟨d, hd_pos, fun ε hε ↦ by
      simpa [dist_eq_norm] using hd_ball (by simpa [dist_eq_norm] using hε)⟩
  choose dQ hdQ_pos hdQ using hQ_coeff_nhds
  let δQ : ℝ := (Finset.range (m + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
    fun k ↦ if hk : k ≤ m then dQ k hk else 1
  have hδQ_pos : 0 < δQ := by
    refine (Finset.lt_inf'_iff _).mpr fun k hk ↦ ?_
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simpa [hk'] using hdQ_pos k hk'
  have hP0_monic : (P 0).Monic := charpoly_monic _
  have hP0_deg : (P 0).natDegree = m := by
    dsimp only [P]
    rw [charpoly_natDegree_eq_dim]
    simp [m, n₁, n₂]
  let ρ : ℝ := min r₀ η
  have hρ_pos : 0 < ρ := lt_min hr₀_pos hη
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hP0_monic.exists_rel_roots_norm_sub_lt hρ_pos
  have hP_coeff_nhds :
      ∀ k ≤ m, ∃ d > 0, ∀ ε : ℂ, ‖ε‖ < d → ‖(P ε).coeff k - (P 0).coeff k‖ < δ₂ := by
    intro k _
    have hcont : ContinuousAt (fun ε : ℂ ↦ (P ε).coeff k) 0 :=
      (continuous_coeff_charpoly_twoScaleBlock K L H G k).continuousAt
    obtain ⟨d, hd_pos, hd_ball⟩ := Metric.continuousAt_iff.mp hcont δ₂ hδ₂_pos
    exact ⟨d, hd_pos, fun ε hε ↦ by
      simpa [dist_eq_norm] using hd_ball (by simpa [dist_eq_norm] using hε)⟩
  choose dP hdP_pos hdP using hP_coeff_nhds
  let δP : ℝ := (Finset.range (m + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
    fun k ↦ if hk : k ≤ m then dP k hk else 1
  have hδP_pos : 0 < δP := by
    refine (Finset.lt_inf'_iff _).mpr fun k hk ↦ ?_
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simpa [hk'] using hdP_pos k hk'
  let Mμ : ℝ :=
    if hne : (Finset.univ : Finset ι₁).Nonempty then
      Finset.univ.sup' hne (fun i ↦ ‖μ i‖)
    else 0
  have hMμ_nonneg : 0 ≤ Mμ := by
    by_cases hne : (Finset.univ : Finset ι₁).Nonempty
    · simp only [Mμ, hne, ↓reduceDIte]
      obtain ⟨i₀, hi₀⟩ := hne
      exact (norm_nonneg (μ i₀)).trans (Finset.le_sup' (fun i ↦ ‖μ i‖) hi₀)
    · simp only [Mμ, hne, ↓reduceDIte]
      exact le_refl 0
  have hMμ_le : ∀ i : ι₁, ‖μ i‖ ≤ Mμ := by
    intro i
    have hne : (Finset.univ : Finset ι₁).Nonempty := ⟨i, Finset.mem_univ i⟩
    simp only [Mμ, hne, ↓reduceDIte]
    exact Finset.le_sup' (fun k ↦ ‖μ k‖) (Finset.mem_univ i)
  have hbound_pos : 0 < Mμ + η := add_pos_of_nonneg_of_pos hMμ_nonneg hη
  let δ : ℝ := min (min δQ δP) (r₀ / (Mμ + η))
  have hδ_pos : 0 < δ := lt_min (lt_min hδQ_pos hδP_pos) (div_pos hr₀_pos hbound_pos)
  refine ⟨δ, hδ_pos, fun ε hε_ne hε_lt ↦ ?_⟩
  have hε_lt_Q : ‖ε‖ < δQ := lt_of_lt_of_le hε_lt (min_le_left _ _ |>.trans (min_le_left _ _))
  have hε_lt_P : ‖ε‖ < δP := lt_of_lt_of_le hε_lt (min_le_left _ _ |>.trans (min_le_right _ _))
  have hε_lt_r₀ : ‖ε‖ * (Mμ + η) < r₀ := by
    have h1 : ‖ε‖ < r₀ / (Mμ + η) := lt_of_lt_of_le hε_lt (min_le_right _ _)
    exact (lt_div_iff₀ hbound_pos).mp h1
  have hQ_close : ∀ k ≤ m, ‖(Q ε).coeff k - (Q 0).coeff k‖ < δ₁ := by
    intro k hk
    have hle : δQ ≤ dQ k hk := by
      have := Finset.inf'_le (fun j ↦ if hj : j ≤ m then dQ j hj else 1)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      simpa [hk] using this
    exact hdQ k hk ε (lt_of_lt_of_le hε_lt_Q hle)
  have hP_close : ∀ k < m, ‖(P ε).coeff k - (P 0).coeff k‖ < δ₂ := by
    intro k hk
    have hle : δP ≤ dP k hk.le := by
      have := Finset.inf'_le (fun j ↦ if hj : j ≤ m then dP j hj else 1)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk.le))
      simpa [hk.le] using this
    exact hdP k hk.le ε (lt_of_lt_of_le hε_lt_P hle)
  have hPε_monic : (P ε).Monic := charpoly_monic _
  have hPε_deg : (P ε).natDegree = m := by
    simp [P, m, n₁, n₂]
  have hcomp_deg : ((P ε).comp (C ε * X)).natDegree = m := by
    rw [natDegree_comp, hPε_deg, natDegree_C_mul_X ε hε_ne, mul_one]
  have hcomp_lc : ((P ε).comp (C ε * X)).leadingCoeff = ε ^ m := by
    rw [leadingCoeff_comp (by rw [natDegree_C_mul_X ε hε_ne]; exact one_ne_zero),
      hPε_monic.leadingCoeff, leadingCoeff_C_mul_X, one_mul, hPε_deg]
  have hcomp_ne : (P ε).comp (C ε * X) ≠ 0 := by
    intro h0
    have hlc := congrArg leadingCoeff h0
    rw [hcomp_lc, leadingCoeff_zero] at hlc
    exact pow_ne_zero m hε_ne hlc
  have hcomp_eq : (P ε).comp (C ε * X) = C (ε ^ n₁) * Q ε :=
    charpoly_twoScaleBlock_comp_C_mul_X K L H G ε
  have hQε_ne : Q ε ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcomp_eq
    exact hcomp_ne hcomp_eq
  have hQε_deg : (Q ε).natDegree = m := by
    have := congrArg natDegree hcomp_eq
    rw [hcomp_deg, natDegree_C_mul (pow_ne_zero n₁ hε_ne)] at this
    exact this.symm
  have hQε_lc : (Q ε).leadingCoeff = ε ^ n₂ := by
    have hlc := congrArg leadingCoeff hcomp_eq
    rw [hcomp_lc, leadingCoeff_mul, leadingCoeff_C] at hlc
    have hpow : ε ^ m = ε ^ n₁ * ε ^ n₂ := by simp [m, pow_add]
    rw [hpow] at hlc
    exact (mul_left_cancel₀ (pow_ne_zero n₁ hε_ne) hlc).symm
  obtain ⟨β, hβ_fac, hβ_slow, _⟩ := hδ₁ (Q ε) hQε_ne hQε_deg hQ_close
  have hPε_fac_beta : P ε = ∏ j : Fin m, (X - C (ε * β j)) := by
    let R : ℂ[X] := ∏ j : Fin m, (X - C (ε * β j))
    have hR_comp : R.comp (C ε * X) = (P ε).comp (C ε * X) := by
      calc
        R.comp (C ε * X) = ∏ j : Fin m, (C ε * X - C (ε * β j)) := by
          simp [R, prod_comp, sub_comp, X_comp, C_comp]
        _ = ∏ j : Fin m, (C ε * (X - C (β j))) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [C_mul, mul_sub]
        _ = C (ε ^ m) * ∏ j : Fin m, (X - C (β j)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, C_pow]
        _ = C (ε ^ n₁) * (C (ε ^ n₂) * ∏ j : Fin m, (X - C (β j))) := by
          simp [m, pow_add, C_mul, mul_assoc]
        _ = C (ε ^ n₁) * Q ε := by
          rw [← hQε_lc, ← hβ_fac]
        _ = (P ε).comp (C ε * X) := hcomp_eq.symm
    have hcancel := congrArg (fun r : ℂ[X] ↦ r.comp (C ε⁻¹ * X)) hR_comp
    have h_id : (C ε * X).comp (C ε⁻¹ * X) = X := by
      simp [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hε_ne]
    simpa [R, comp_assoc, h_id, comp_X] using hcancel.symm
  have hPε_roots_beta : (P ε).roots = Finset.univ.val.map (fun j : Fin m ↦ ε * β j) := by
    rw [hPε_fac_beta, roots_prod_X_sub_C_map]
  let α₀ : ι₁ ⊕ ι₂ → ℂ := Sum.elim (fun _ ↦ 0) ν
  have hP0_fac : P 0 = ∏ k : ι₁ ⊕ ι₂, (X - C (α₀ k)) := by
    rw [show P 0 = (twoScaleBlock K L H G 0).charpoly from rfl, charpoly_twoScaleBlock_zero, hν,
      Fintype.prod_sum_type]
    simp [α₀]
  have hP0_roots : (P 0).roots = Finset.univ.val.map α₀ := by
    rw [hP0_fac, roots_prod_X_sub_C_map]
  have hrel : Multiset.Rel (fun z w : ℂ ↦ ‖z - w‖ < ρ) (P 0).roots (P ε).roots := by
    refine hδ₂ (P ε) hPε_monic (hPε_deg.trans hP0_deg.symm) ?_
    intro k hk
    exact hP_close k (hk.trans_eq hP0_deg)
  rw [hP0_roots] at hrel
  obtain ⟨γ, hγ_roots, hγ_close⟩ := exists_fun_of_rel_map_univ hrel
  let dSlow : ι₁ → ℂ := fun i ↦ ε * β (Fin.castLE hnm (e₁ i))
  let D_slow : Multiset ℂ := Finset.univ.val.map dSlow
  let S_slow : Multiset ℂ := Finset.univ.val.map (fun i : ι₁ ↦ γ (Sum.inl i))
  let F_fast : Multiset ℂ := Finset.univ.val.map (fun j : ι₂ ↦ γ (Sum.inr j))
  have hγ_split : Finset.univ.val.map γ = S_slow + F_fast := by
    have huniv :
        (Finset.univ : Finset (ι₁ ⊕ ι₂)) =
          (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
            (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) (by
              rw [Finset.disjoint_left]
              rintro _ h1 h2
              rcases Finset.mem_map.mp h1 with ⟨i, _, rfl⟩
              rcases Finset.mem_map.mp h2 with ⟨j, _, h⟩
              dsimp at h
              exact Sum.inl_ne_inr h.symm) := by
      ext x
      cases x <;> simp
    rw [huniv, Finset.disjUnion_val, Multiset.map_add, Finset.map_val, Finset.map_val,
      Multiset.map_map, Multiset.map_map]
    rfl
  have hD_le_roots : D_slow ≤ (P ε).roots := by
    rw [hPε_roots_beta]
    have hinj : Function.Injective (fun i : ι₁ ↦ Fin.castLE hnm (e₁ i)) :=
      (Fin.castLE_injective hnm).comp e₁.injective
    have hmap_le : Finset.univ.val.map (fun i : ι₁ ↦ Fin.castLE hnm (e₁ i)) ≤
        (Finset.univ : Finset (Fin m)).val := by
      let f : ι₁ ↪ Fin m := ⟨fun i ↦ Fin.castLE hnm (e₁ i), hinj⟩
      change Finset.univ.val.map f ≤ (Finset.univ : Finset (Fin m)).val
      rw [← Finset.map_val]
      exact (Multiset.le_iff_subset (Finset.nodup _)).mpr fun x _ ↦ Finset.mem_univ x
    simpa [D_slow, Multiset.map_map, Function.comp_def] using
      Multiset.map_le_map (f := fun j : Fin m ↦ ε * β j) hmap_le
  have hD_norm : ∀ z ∈ D_slow, ‖z‖ < r₀ := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
    have h1 : ‖β (Fin.castLE hnm (e₁ i)) - μ i‖ < η := by
      simpa using hβ_slow (e₁ i)
    have h2 : ‖β (Fin.castLE hnm (e₁ i))‖ < Mμ + η := by
      have htri : ‖β (Fin.castLE hnm (e₁ i))‖ ≤
          ‖β (Fin.castLE hnm (e₁ i)) - μ i‖ + ‖μ i‖ := by
        simpa [sub_add_cancel] using norm_add_le (β (Fin.castLE hnm (e₁ i)) - μ i) (μ i)
      linarith [hMμ_le i]
    calc
      ‖dSlow i‖ = ‖ε‖ * ‖β (Fin.castLE hnm (e₁ i))‖ := norm_mul _ _
      _ ≤ ‖ε‖ * (Mμ + η) := mul_le_mul_of_nonneg_left h2.le (norm_nonneg _)
      _ < r₀ := hε_lt_r₀
  have hF_norm : ∀ w ∈ F_fast, r₀ < ‖w‖ := by
    intro w hw
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hw
    have h1 : ‖ν j - γ (Sum.inr j)‖ < ρ := by simpa [α₀] using hγ_close (Sum.inr j)
    have h2 : ‖ν j - γ (Sum.inr j)‖ < r₀ := lt_of_lt_of_le h1 (min_le_left _ _)
    have htri : ‖ν j‖ - ‖ν j - γ (Sum.inr j)‖ ≤ ‖γ (Sum.inr j)‖ := by
      have hsub : ν j = (ν j - γ (Sum.inr j)) + γ (Sum.inr j) := by ring
      have := norm_add_le (ν j - γ (Sum.inr j)) (γ (Sum.inr j))
      rw [← hsub] at this
      linarith
    linarith [hr₀_le j]
  have hdisj : Disjoint D_slow F_fast := by
    rw [Multiset.disjoint_left]
    intro z hzD hzF
    exact (hD_norm z hzD).not_ge (hF_norm z hzF).le
  have hD_le_S : D_slow ≤ S_slow := by
    rw [hγ_roots, hγ_split] at hD_le_roots
    rw [Multiset.le_iff_count]
    intro z
    have hle := Multiset.le_iff_count.mp hD_le_roots z
    rw [Multiset.count_add] at hle
    by_cases hz : z ∈ D_slow
    · have hzF : z ∉ F_fast := Multiset.disjoint_left.mp hdisj hz
      rw [Multiset.count_eq_zero.mpr hzF, add_zero] at hle
      exact hle
    · rw [Multiset.count_eq_zero.mpr hz]
      exact Nat.zero_le _
  have hD_eq_S : D_slow = S_slow :=
    Multiset.eq_of_le_of_card_le hD_le_S (by simp [D_slow, S_slow])
  let Λ : ι₁ ⊕ ι₂ → ℂ := Sum.elim dSlow (fun j ↦ γ (Sum.inr j))
  have hPε_roots_Λ : (P ε).roots = Finset.univ.val.map Λ := by
    rw [hγ_roots, hγ_split, ← hD_eq_S]
    have huniv :
        (Finset.univ : Finset (ι₁ ⊕ ι₂)) =
          (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
            (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) (by
              rw [Finset.disjoint_left]
              rintro _ h1 h2
              rcases Finset.mem_map.mp h1 with ⟨i, _, rfl⟩
              rcases Finset.mem_map.mp h2 with ⟨j, _, h⟩
              dsimp at h
              exact Sum.inl_ne_inr h.symm) := by
      ext x
      cases x <;> simp
    symm
    rw [huniv, Finset.disjUnion_val, Multiset.map_add, Finset.map_val, Finset.map_val,
      Multiset.map_map, Multiset.map_map]
    rfl
  refine ⟨Λ, ?_, ?_, ?_⟩
  · have hcard : (P ε).roots.card = (P ε).natDegree :=
      splits_iff_card_roots.mp (IsAlgClosed.splits (P ε))
    have hsplit : P ε = ((P ε).roots.map fun z ↦ X - C z).prod :=
      (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPε_monic hcard).symm
    change P ε = ∏ k : ι₁ ⊕ ι₂, (X - C (Λ k))
    rw [hsplit, hPε_roots_Λ, Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  · intro i
    have h1 : ‖β (Fin.castLE hnm (e₁ i)) - μ i‖ < η := by
      simpa using hβ_slow (e₁ i)
    have hε_pos : 0 < ‖ε‖ := norm_pos_iff.mpr hε_ne
    calc
      ‖Λ (Sum.inl i) - ε * μ i‖ = ‖ε * (β (Fin.castLE hnm (e₁ i)) - μ i)‖ := by
        simp [Λ, dSlow, mul_sub]
      _ = ‖ε‖ * ‖β (Fin.castLE hnm (e₁ i)) - μ i‖ := norm_mul _ _
      _ < ‖ε‖ * η := mul_lt_mul_of_pos_left h1 hε_pos
      _ = η * ‖ε‖ := mul_comm _ _
  · intro j
    have h1 : ‖ν j - γ (Sum.inr j)‖ < ρ := by simpa [α₀] using hγ_close (Sum.inr j)
    simpa [Λ, norm_sub_rev] using lt_of_lt_of_le h1 (min_le_right _ _)

end SlowRescaledHelpers

section MainTheorems

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- **Complex two-scale eigenvalue asymptotics**: for `twoScaleBlock K L H G ε` over `ℂ` with
invertible `G` and fixed root enumerations `μ` of `genSchurComplement₂₂ K L H G⁻¹` and `ν` of
`G`, there exists a family `Λ : ℂ → ι₁ ⊕ ι₂ → ℂ` of characteristic roots of
`twoScaleBlock K L H G ε` such that `Λ ε (Sum.inl i) - ε * μ i =o[𝓝 0] (fun ε ↦ ε)` for
every `i : ι₁` and `Λ ε (Sum.inr j) → ν j` as `ε → 0` for every `j : ι₂`. -/
theorem exists_eigenvalue_asymptotics_twoScaleBlock (K : _root_.Matrix ι₁ ι₁ ℂ)
    (L : _root_.Matrix ι₁ ι₂ ℂ) (H : _root_.Matrix ι₂ ι₁ ℂ) (G : _root_.Matrix ι₂ ι₂ ℂ)
    (hG : IsUnit G) {μ : ι₁ → ℂ}
    (hμ : (_root_.Matrix.genSchurComplement₂₂ K L H G⁻¹).charpoly = ∏ i : ι₁, (X - C (μ i)))
    {ν : ι₂ → ℂ} (hν : G.charpoly = ∏ j : ι₂, (X - C (ν j))) :
    ∃ Λ : ℂ → ι₁ ⊕ ι₂ → ℂ,
      (∀ ε : ℂ, (twoScaleBlock K L H G ε).charpoly = ∏ k : ι₁ ⊕ ι₂, (X - C (Λ ε k))) ∧
      (∀ i : ι₁, (fun ε : ℂ ↦ Λ ε (Sum.inl i) - ε * μ i) =o[𝓝 (0 : ℂ)] (fun ε ↦ ε)) ∧
      (∀ j : ι₂, Tendsto (fun ε : ℂ ↦ Λ ε (Sum.inr j)) (𝓝 (0 : ℂ)) (𝓝 (ν j))) := by
  classical
  have happrox : ∀ n : ℕ, ∃ δ > 0, ∀ ε : ℂ, ε ≠ 0 → ‖ε‖ < δ →
      ∃ Λ : ι₁ ⊕ ι₂ → ℂ,
        (twoScaleBlock K L H G ε).charpoly = ∏ k : ι₁ ⊕ ι₂, (X - C (Λ k)) ∧
        (∀ i : ι₁, ‖Λ (Sum.inl i) - ε * μ i‖ < (1 / ((n : ℝ) + 1)) * ‖ε‖) ∧
        (∀ j : ι₂, ‖Λ (Sum.inr j) - ν j‖ < 1 / ((n : ℝ) + 1)) :=
    fun n ↦ exists_twoScaleBlock_roots_near K L H G hG hμ hν (by positivity)
  choose δ₀ hδ₀_pos hδ₀_prop using happrox
  let δ : ℕ → ℝ := Nat.rec (min (δ₀ 0) 1) fun n d ↦ min d (min (δ₀ (n + 1)) (1 / ((n : ℝ) + 2)))
  have hδ_pos : ∀ n : ℕ, 0 < δ n := by
    intro n
    induction n with
    | zero => exact lt_min (hδ₀_pos 0) one_pos
    | succ n ih => exact lt_min ih (lt_min (hδ₀_pos (n + 1)) (by positivity))
  have hδ_le_δ₀ : ∀ n : ℕ, δ n ≤ δ₀ n := by
    intro n
    cases n with
    | zero => exact min_le_left _ _
    | succ n => exact (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_inv : ∀ n : ℕ, δ n ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    cases n with
    | zero =>
      have hle : δ 0 ≤ 1 := min_le_right (δ₀ 0) 1
      simpa using hle
    | succ n =>
      have hle : δ (n + 1) ≤ 1 / ((n : ℝ) + 2) :=
        (min_le_right _ _).trans (min_le_right _ _)
      rw [show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring]
      exact hle
  have hδ_anti : Antitone δ :=
    antitone_nat_of_succ_le fun n ↦ min_le_left _ _
  have h_exists_pointwise : ∀ ε : ℂ, ∃ Λε : ι₁ ⊕ ι₂ → ℂ,
      (twoScaleBlock K L H G ε).charpoly = ∏ k : ι₁ ⊕ ι₂, (X - C (Λε k)) ∧
      ∀ N : ℕ, ‖ε‖ < δ N →
        (∀ i : ι₁, ‖Λε (Sum.inl i) - ε * μ i‖ ≤ (1 / ((N : ℝ) + 1)) * ‖ε‖) ∧
        (∀ j : ι₂, ‖Λε (Sum.inr j) - ν j‖ < 1 / ((N : ℝ) + 1)) := by
    intro ε
    by_cases h0 : ε = 0
    · subst h0
      refine ⟨Sum.elim (fun _ ↦ 0) ν, ?_, fun N _ ↦ ?_⟩
      · rw [charpoly_twoScaleBlock_zero, hν, Fintype.prod_sum_type]
        simp
      · simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, zero_mul, sub_self, norm_zero]
        exact ⟨fun _ ↦ le_refl _, fun _ ↦ by positivity⟩
    · rcases lt_or_ge ‖ε‖ (δ 0) with hlt0 | hge0
      · obtain ⟨M, hM⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr h0)
        have hnotM : ¬ (‖ε‖ < δ M) := not_lt.mpr ((hδ_le_inv M).trans hM.le)
        have hex_step : ∀ k : ℕ, ¬ (‖ε‖ < δ k) → ∃ n : ℕ, ‖ε‖ < δ n ∧ ¬ (‖ε‖ < δ (n + 1)) := by
          intro k
          induction k with
          | zero => intro h; exact absurd hlt0 h
          | succ k ih =>
            intro hk1
            rcases lt_or_ge ‖ε‖ (δ k) with hk | hk
            · exact ⟨k, hk, hk1⟩
            · exact ih (not_lt.mpr hk)
        obtain ⟨n, hn_lt, hn_succ⟩ := hex_step M hnotM
        obtain ⟨Λε, hfac, hslow, hfast⟩ :=
          hδ₀_prop n ε h0 (lt_of_lt_of_le hn_lt (hδ_le_δ₀ n))
        refine ⟨Λε, hfac, fun N hε_lt ↦ ?_⟩
        have hN_le_n : N ≤ n := by
          by_contra hlt_n
          have hle_succ : n + 1 ≤ N := Nat.lt_of_not_ge hlt_n
          exact hn_succ (lt_of_lt_of_le hε_lt (hδ_anti hle_succ))
        have hinv_le : (1 / ((n : ℝ) + 1)) ≤ 1 / ((N : ℝ) + 1) := by gcongr
        exact ⟨fun i ↦ (hslow i).le.trans (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg ε)),
          fun j ↦ (hfast j).trans_le hinv_le⟩
      · obtain ⟨Λε, hfac⟩ := exists_prod_X_sub_C_of_monic (ι := ι₁ ⊕ ι₂)
          (charpoly_monic (twoScaleBlock K L H G ε)) (by simp)
        exact ⟨Λε, hfac, fun N hε_lt ↦
          absurd (lt_of_lt_of_le hε_lt (hδ_anti (Nat.zero_le N))) (not_lt.mpr hge0)⟩
  choose Λ hΛ_fac hΛ_bound using h_exists_pointwise
  refine ⟨Λ, hΛ_fac, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hc
    refine Metric.eventually_nhds_iff.mpr ⟨δ N, hδ_pos N, fun ε hε ↦ ?_⟩
    have hε' : ‖ε‖ < δ N := by simpa [dist_eq_norm] using hε
    exact ((hΛ_bound ε N hε').1 i).trans (mul_le_mul_of_nonneg_right hN.le (norm_nonneg ε))
  · rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    refine Metric.eventually_nhds_iff.mpr ⟨δ N, hδ_pos N, fun ε hε ↦ ?_⟩
    have hε' : ‖ε‖ < δ N := by simpa [dist_eq_norm] using hε
    rw [dist_eq_norm]
    exact ((hΛ_bound ε N hε').2 j).trans hN

omit [Fintype ι₁] [DecidableEq ι₁] in
private lemma genSchurComplement₂₂_map_ofReal (K : _root_.Matrix ι₁ ι₁ ℝ)
    (L : _root_.Matrix ι₁ ι₂ ℝ) (H : _root_.Matrix ι₂ ι₁ ℝ) {G : _root_.Matrix ι₂ ι₂ ℝ}
    (hG : IsUnit G) :
    (_root_.Matrix.genSchurComplement₂₂ K L H G⁻¹).map Complex.ofReal =
      _root_.Matrix.genSchurComplement₂₂ (K.map Complex.ofReal) (L.map Complex.ofReal)
        (H.map Complex.ofReal) (G.map Complex.ofReal)⁻¹ := by
  have hGG : G * G⁻¹ = 1 := mul_nonsing_inv G ((isUnit_iff_isUnit_det G).mp hG)
  have hinv : (G.map Complex.ofReal)⁻¹ = G⁻¹.map Complex.ofReal := by
    refine inv_eq_right_inv ?_
    change G.map Complex.ofRealHom * G⁻¹.map Complex.ofRealHom = 1
    rw [← _root_.Matrix.map_mul, hGG,
      _root_.Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)]
  rw [genSchurComplement₂₂_def, genSchurComplement₂₂_def, hinv]
  refine _root_.Matrix.ext fun i j ↦ ?_
  simp [Matrix.mul_apply]

/-- **Real-matrix two-scale eigenvalue asymptotics**: for real block matrices `K, L, H, G` with
`G` invertible and complexified root enumerations `μ` of `genSchurComplement₂₂ K L H G⁻¹` and
`ν` of `G`, there exists `Λ : ℝ → ι₁ ⊕ ι₂ → ℂ` factoring
`((twoScaleBlock K L H G ε).map Complex.ofReal).charpoly` for every `ε : ℝ` such that
`Λ ε (Sum.inl i) - (ε : ℂ) * μ i =o[𝓝 (0 : ℝ)] (fun ε ↦ (ε : ℂ))` and
`Λ ε (Sum.inr j) → ν j` as `ε → 0` in `ℝ`. -/
theorem exists_eigenvalue_asymptotics_twoScaleBlock_real (K : _root_.Matrix ι₁ ι₁ ℝ)
    (L : _root_.Matrix ι₁ ι₂ ℝ) (H : _root_.Matrix ι₂ ι₁ ℝ) (G : _root_.Matrix ι₂ ι₂ ℝ)
    (hG : IsUnit G) {μ : ι₁ → ℂ}
    (hμ : ((_root_.Matrix.genSchurComplement₂₂ K L H G⁻¹).map Complex.ofReal).charpoly =
      ∏ i : ι₁, (X - C (μ i)))
    {ν : ι₂ → ℂ} (hν : (G.map Complex.ofReal).charpoly = ∏ j : ι₂, (X - C (ν j))) :
    ∃ Λ : ℝ → ι₁ ⊕ ι₂ → ℂ,
      (∀ ε : ℝ,
        ((twoScaleBlock K L H G ε).map Complex.ofReal).charpoly =
          ∏ k : ι₁ ⊕ ι₂, (X - C (Λ ε k))) ∧
      (∀ i : ι₁,
        (fun ε : ℝ ↦ Λ ε (Sum.inl i) - (ε : ℂ) * μ i) =o[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ (ε : ℂ))) ∧
      (∀ j : ι₂, Tendsto (fun ε : ℝ ↦ Λ ε (Sum.inr j)) (𝓝 (0 : ℝ)) (𝓝 (ν j))) := by
  have hGC : IsUnit (G.map Complex.ofReal) := by
    change IsUnit (RingHom.mapMatrix Complex.ofRealHom G)
    exact hG.map (RingHom.mapMatrix Complex.ofRealHom)
  have hμC :
      (_root_.Matrix.genSchurComplement₂₂ (K.map Complex.ofReal) (L.map Complex.ofReal)
          (H.map Complex.ofReal) (G.map Complex.ofReal)⁻¹).charpoly =
        ∏ i : ι₁, (X - C (μ i)) := by
    rwa [← genSchurComplement₂₂_map_ofReal K L H hG]
  obtain ⟨ΛC, hfacC, hslowC, hfastC⟩ :=
    exists_eigenvalue_asymptotics_twoScaleBlock (K.map Complex.ofReal) (L.map Complex.ofReal)
      (H.map Complex.ofReal) (G.map Complex.ofReal) hGC hμC hν
  refine ⟨fun ε ↦ ΛC (ε : ℂ), fun ε ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hmap :
        (twoScaleBlock K L H G ε).map Complex.ofReal =
          twoScaleBlock (K.map Complex.ofReal) (L.map Complex.ofReal)
            (H.map Complex.ofReal) (G.map Complex.ofReal) (ε : ℂ) :=
      twoScaleBlock_map Complex.ofRealHom K L H G ε
    rw [hmap]
    exact hfacC (ε : ℂ)
  · exact (hslowC i).comp_tendsto (Complex.continuous_ofReal.tendsto 0)
  · exact (hfastC j).comp (Complex.continuous_ofReal.tendsto 0)

/-- **Symmetric real two-scale eigenvalue asymptotics**: when `K` and `G` are real symmetric,
`G` is invertible, and `(L * G⁻¹ * H).IsSymm`, there exist real eigenvalue tuples `μ : ι₁ → ℝ`
of `genSchurComplement₂₂ K L H G⁻¹` and `ν : ι₂ → ℝ` of `G` together with `Λ : ℝ → ι₁ ⊕ ι₂ → ℂ`
satisfying the two-scale characteristic polynomial factorization and asymptotics as `ε → 0` in `ℝ`.
-/
theorem exists_real_eigenvalue_asymptotics_twoScaleBlock_of_isSymm (K : _root_.Matrix ι₁ ι₁ ℝ)
    (L : _root_.Matrix ι₁ ι₂ ℝ) (H : _root_.Matrix ι₂ ι₁ ℝ) (G : _root_.Matrix ι₂ ι₂ ℝ)
    (hK : K.IsSymm) (hG_symm : G.IsSymm) (hG : IsUnit G) (hLGH : (L * G⁻¹ * H).IsSymm) :
    ∃ (μ : ι₁ → ℝ) (ν : ι₂ → ℝ) (Λ : ℝ → ι₁ ⊕ ι₂ → ℂ),
      (_root_.Matrix.genSchurComplement₂₂ K L H G⁻¹).charpoly = ∏ i : ι₁, (X - C (μ i)) ∧
      G.charpoly = ∏ j : ι₂, (X - C (ν j)) ∧
      (∀ ε : ℝ,
        ((twoScaleBlock K L H G ε).map Complex.ofReal).charpoly =
          ∏ k : ι₁ ⊕ ι₂, (X - C (Λ ε k))) ∧
      (∀ i : ι₁,
        (fun ε : ℝ ↦ Λ ε (Sum.inl i) - (ε : ℂ) * (μ i : ℂ)) =o[𝓝 (0 : ℝ)]
          (fun ε : ℝ ↦ (ε : ℂ))) ∧
      (∀ j : ι₂, Tendsto (fun ε : ℝ ↦ Λ ε (Sum.inr j)) (𝓝 (0 : ℝ)) (𝓝 (ν j : ℂ))) := by
  have hS_herm : (_root_.Matrix.genSchurComplement₂₂ K L H G⁻¹).IsHermitian :=
    isHermitian_iff_isSymm.mpr (IsSymm.genSchurComplement₂₂ hK hLGH)
  have hG_herm : G.IsHermitian := isHermitian_iff_isSymm.mpr hG_symm
  let μ : ι₁ → ℝ := hS_herm.eigenvalues
  let ν : ι₂ → ℝ := hG_herm.eigenvalues
  have hμ : (_root_.Matrix.genSchurComplement₂₂ K L H G⁻¹).charpoly = ∏ i : ι₁, (X - C (μ i)) :=
    hS_herm.charpoly_eq
  have hν : G.charpoly = ∏ j : ι₂, (X - C (ν j)) := hG_herm.charpoly_eq
  have hμC :
      ((_root_.Matrix.genSchurComplement₂₂ K L H G⁻¹).map Complex.ofReal).charpoly =
        ∏ i : ι₁, (X - C (μ i : ℂ)) := by
    change ((_root_.Matrix.genSchurComplement₂₂ K L H G⁻¹).map Complex.ofRealHom).charpoly = _
    rw [charpoly_map, hμ, Polynomial.map_prod]
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hνC : (G.map Complex.ofReal).charpoly = ∏ j : ι₂, (X - C (ν j : ℂ)) := by
    change (G.map Complex.ofRealHom).charpoly = _
    rw [charpoly_map, hν, Polynomial.map_prod]
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  obtain ⟨Λ, hfac, hslow, hfast⟩ :=
    exists_eigenvalue_asymptotics_twoScaleBlock_real K L H G hG hμC hνC
  exact ⟨μ, ν, Λ, hμ, hν, hfac, hslow, hfast⟩

/-- Symmetric real two-scale eigenvalue asymptotics for transpose coupling `H = Lᵀ`. -/
theorem exists_real_eigenvalue_asymptotics_twoScaleBlock_of_isSymm_transpose
    (K : _root_.Matrix ι₁ ι₁ ℝ) (L : _root_.Matrix ι₁ ι₂ ℝ) (G : _root_.Matrix ι₂ ι₂ ℝ)
    (hK : K.IsSymm) (hG_symm : G.IsSymm) (hG : IsUnit G) :
    ∃ (μ : ι₁ → ℝ) (ν : ι₂ → ℝ) (Λ : ℝ → ι₁ ⊕ ι₂ → ℂ),
      (_root_.Matrix.genSchurComplement₂₂ K L Lᵀ G⁻¹).charpoly = ∏ i : ι₁, (X - C (μ i)) ∧
      G.charpoly = ∏ j : ι₂, (X - C (ν j)) ∧
      (∀ ε : ℝ,
        ((twoScaleBlock K L Lᵀ G ε).map Complex.ofReal).charpoly =
          ∏ k : ι₁ ⊕ ι₂, (X - C (Λ ε k))) ∧
      (∀ i : ι₁,
        (fun ε : ℝ ↦ Λ ε (Sum.inl i) - (ε : ℂ) * (μ i : ℂ)) =o[𝓝 (0 : ℝ)]
          (fun ε : ℝ ↦ (ε : ℂ))) ∧
      (∀ j : ι₂, Tendsto (fun ε : ℝ ↦ Λ ε (Sum.inr j)) (𝓝 (0 : ℝ)) (𝓝 (ν j : ℂ))) := by
  have hLGL : (L * G⁻¹ * Lᵀ).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv,
      hG_symm.eq, _root_.Matrix.mul_assoc]
  exact exists_real_eigenvalue_asymptotics_twoScaleBlock_of_isSymm K L Lᵀ G hK hG_symm hG hLGL

/-- Symmetric real two-scale eigenvalue asymptotics for skew-transpose coupling `H = -Lᵀ`. -/
theorem exists_real_eigenvalue_asymptotics_twoScaleBlock_of_isSymm_neg_transpose
    (K : _root_.Matrix ι₁ ι₁ ℝ) (L : _root_.Matrix ι₁ ι₂ ℝ) (G : _root_.Matrix ι₂ ι₂ ℝ)
    (hK : K.IsSymm) (hG_symm : G.IsSymm) (hG : IsUnit G) :
    ∃ (μ : ι₁ → ℝ) (ν : ι₂ → ℝ) (Λ : ℝ → ι₁ ⊕ ι₂ → ℂ),
      (_root_.Matrix.genSchurComplement₂₂ K L (-Lᵀ) G⁻¹).charpoly = ∏ i : ι₁, (X - C (μ i)) ∧
      G.charpoly = ∏ j : ι₂, (X - C (ν j)) ∧
      (∀ ε : ℝ,
        ((twoScaleBlock K L (-Lᵀ) G ε).map Complex.ofReal).charpoly =
          ∏ k : ι₁ ⊕ ι₂, (X - C (Λ ε k))) ∧
      (∀ i : ι₁,
        (fun ε : ℝ ↦ Λ ε (Sum.inl i) - (ε : ℂ) * (μ i : ℂ)) =o[𝓝 (0 : ℝ)]
          (fun ε : ℝ ↦ (ε : ℂ))) ∧
      (∀ j : ι₂, Tendsto (fun ε : ℝ ↦ Λ ε (Sum.inr j)) (𝓝 (0 : ℝ)) (𝓝 (ν j : ℂ))) := by
  have hLGL : (L * G⁻¹ * (-Lᵀ)).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_neg, transpose_transpose,
      transpose_nonsing_inv, hG_symm.eq, _root_.Matrix.mul_neg, _root_.Matrix.neg_mul,
      _root_.Matrix.mul_assoc]
  exact exists_real_eigenvalue_asymptotics_twoScaleBlock_of_isSymm K L (-Lᵀ) G hK hG_symm hG hLGL

/- Non-vacuity witness on `Fin 1 ⊕ Fin 1` with `K = 1`, `L = 1`, `H = -Lᵀ = -1`, `G = 1`:
the generalized Schur complement equals `2`, giving slow eigenvalue `μ 0 = 2` and fast eigenvalue
`ν 0 = 1`. -/
example :
    let K : _root_.Matrix (Fin 1) (Fin 1) ℝ := 1
    let L : _root_.Matrix (Fin 1) (Fin 1) ℝ := 1
    let G : _root_.Matrix (Fin 1) (Fin 1) ℝ := 1
    ∃ (μ : Fin 1 → ℝ) (ν : Fin 1 → ℝ) (Λ : ℝ → Fin 1 ⊕ Fin 1 → ℂ),
      (_root_.Matrix.genSchurComplement₂₂ K L (-Lᵀ) G⁻¹).charpoly = ∏ i : Fin 1, (X - C (μ i)) ∧
      G.charpoly = ∏ j : Fin 1, (X - C (ν j)) ∧
      (∀ ε : ℝ,
        ((twoScaleBlock K L (-Lᵀ) G ε).map Complex.ofReal).charpoly =
          ∏ k : Fin 1 ⊕ Fin 1, (X - C (Λ ε k))) ∧
      (∀ i : Fin 1,
        (fun ε : ℝ ↦ Λ ε (Sum.inl i) - (ε : ℂ) * (μ i : ℂ)) =o[𝓝 (0 : ℝ)]
          (fun ε : ℝ ↦ (ε : ℂ))) ∧
      (∀ j : Fin 1, Tendsto (fun ε : ℝ ↦ Λ ε (Sum.inr j)) (𝓝 (0 : ℝ)) (𝓝 (ν j : ℂ))) := by
  dsimp only
  exact exists_real_eigenvalue_asymptotics_twoScaleBlock_of_isSymm_neg_transpose
    (1 : _root_.Matrix (Fin 1) (Fin 1) ℝ) (1 : _root_.Matrix (Fin 1) (Fin 1) ℝ)
    (1 : _root_.Matrix (Fin 1) (Fin 1) ℝ) isSymm_one isSymm_one isUnit_one

end MainTheorems

end Asymptotics

end Matrix

end

end PaperLib
