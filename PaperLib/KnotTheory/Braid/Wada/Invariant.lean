module

public import PaperLib.KnotTheory.Braid.Wada.Basic
public import PaperLib.KnotTheory.Braid.Wada.ElementaryIdeal
public import PaperLib.KnotTheory.Braid.Wada.FreeGroup
public import PaperLib.KnotTheory.Braid.HalfTwist
public import PaperLib.KnotTheory.JonesPolynomial.Basic
public import TauCeti.KnotTheory.Burau.Alexander
public import TauCeti.KnotTheory.Markov.Basic

import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.Polynomial
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Markov Invariance of Wada Elementary Ideals and the Normalized Wada Polynomial

This module connects Wada's free-group Fox Jacobian (`PaperLib.KnotTheory.wadaFoxJacobian`) with
Wada's matrix representation (`PaperLib.KnotTheory.wada`), defines the Wada elementary ideals
`PaperLib.MarkovBraid.wadaElementaryIdeal` and the normalized Wada polynomial
`PaperLib.MarkovBraid.wadaPolynomial` over $\mathbb{Z}[T; T^{-1}]$, proves their invariance under
all Markov moves (`TauCeti.MarkovEquiv`), descends them to `PaperLib.MarkovQuotient`, and states
the specialization conjecture relating Wada's polynomial to the Alexander polynomial at $T = -1$.

## Main declarations

- **Wada–Fox Jacobian realization**: `PaperLib.KnotTheory.wadaFoxJacobian_eq_wada_reverse`,
  `PaperLib.KnotTheory.coe_wada_eq_wadaFoxJacobian_reverse`.
- **Wada elementary ideals and Markov invariance**: `PaperLib.MarkovBraid.wadaElementaryIdeal`,
  `PaperLib.MarkovBraid.wadaElementaryIdeal_def`,
  `PaperLib.MarkovBraid.wadaElementaryIdeal_of_neg`,
  `PaperLib.MarkovBraid.wadaElementaryIdeal_of_le`,
  `PaperLib.MarkovBraid.wadaElementaryIdeal_zero`,
  `PaperLib.MarkovBraid.wadaElementaryIdeal_monotone`,
  `PaperLib.MarkovBraid.map_wadaElementaryIdeal`,
  `PaperLib.MarkovBraid.wadaElementaryIdeal_one_strand`,
  `PaperLib.MarkovBraid.wadaElementaryIdeal_conj`,
  `PaperLib.MarkovBraid.wadaElementaryIdeal_stabilize`,
  `PaperLib.MarkovBraid.wadaElementaryIdeal_stabilizeInv`,
  `PaperLib.IsMarkovMove.wadaElementaryIdeal_eq`,
  `PaperLib.MarkovEquiv.wadaElementaryIdeal_eq`,
  `PaperLib.MarkovQuotient.wadaElementaryIdeal`.
- **Normalized Wada polynomial**: `PaperLib.MarkovBraid.wadaPolyRank`,
  `PaperLib.MarkovBraid.wadaPolyRank_pos`, `PaperLib.MarkovBraid.wadaPolyRank_le`,
  `PaperLib.MarkovBraid.wadaPolynomial`, `PaperLib.MarkovBraid.wadaPolynomial_def`,
  `PaperLib.MarkovBraid.isNormalized_wadaPolynomial`,
  `PaperLib.MarkovBraid.wadaPolynomial_ne_zero`,
  `PaperLib.MarkovBraid.wadaElementaryIdeal_le_span_wadaPolynomial`,
  `PaperLib.MarkovBraid.eq_wadaPolynomial_of_isNormalized_of_ideal_eq`,
  `PaperLib.MarkovEquiv.wadaPolyRank_eq`, `PaperLib.MarkovEquiv.wadaPolynomial_eq`,
  `PaperLib.MarkovQuotient.wadaPolyRank`, `PaperLib.MarkovQuotient.wadaPolynomial`.
- **Specialization conjecture**: `PaperLib.KnotTheory.WadaAlexanderSpecializationConjecture`,
  `PaperLib.KnotTheory.wadaAlexanderSpecializationConjecture_iff`.
-/

public section

open Matrix LaurentPolynomial

namespace PaperLib

open TauCeti

/-! ### 1. Wada–Fox Jacobian Realization via Braid Reversal -/

namespace KnotTheory

open TauCeti.BraidGroup

private lemma wadaFoxJacobian_sigma_eq_wadaMatrix {R : Type*} [Ring R] {n : ℕ}
    (t : Rˣ) (i : Fin (n - 1)) :
    wadaFoxJacobian n t (sigma i) = wadaMatrix t i := by
  ext a b
  rw [wadaFoxJacobian_sigma_apply, wadaMatrix_apply, wadaCol_apply, wadaRow_apply]
  have hne := strand_ne_strandSucc i
  have hp : (altCyclicParam t i.1 : R) = (wadaGenParam t i.1 : R) := by
    rw [altCyclicParam_def, wadaGenParam_def]
  by_cases ha₁ : a = strand i
  · subst ha₁
    by_cases hb₁ : b = strand i
    · subst hb₁; simp [hne, hp]
    · by_cases hb₂ : b = strandSucc i
      · subst hb₂; simp [hne, hne.symm, hp, sq]
      · simp [hb₁, hb₂, Ne.symm hb₁]
  · by_cases ha₂ : a = strandSucc i
    · subst ha₂
      by_cases hb₁ : b = strand i
      · subst hb₁; simp [hne, hne.symm]
      · by_cases hb₂ : b = strandSucc i
        · subst hb₂; simp [hne.symm, hp]
        · simp [hb₁, hb₂, Ne.symm hb₂]
    · by_cases hab : a = b
      · subst hab; simp [ha₁, ha₂]
      · simp [ha₁, ha₂, hab]

/-- **Fox–Wada Jacobian realization**: for every braid `b : BraidGroup n`, the alternating-cyclic
Wada–Fox Jacobian `wadaFoxJacobian n t b` equals the Wada matrix of the reversed braid
`BraidGroup.reverse b`. -/
theorem wadaFoxJacobian_eq_wada_reverse {R : Type*} [Ring R] (n : ℕ) (t : Rˣ)
    (b : BraidGroup n) :
    wadaFoxJacobian n t b = (wada n t (reverse b) : _root_.Matrix (Fin n) (Fin n) R) := by
  induction b using sigma_induction_on with
  | sigma i =>
    rw [wadaFoxJacobian_sigma_eq_wadaMatrix, reverse_sigma, wada_sigma, coe_wadaGL]
  | one =>
    rw [wadaFoxJacobian_one, reverse_one, map_one, Units.val_one]
  | mul b₁ b₂ ih₁ ih₂ =>
    rw [wadaFoxJacobian_mul, ih₁, ih₂, reverse_mul, map_mul, Units.val_mul]
  | inv b ih =>
    have hmul : (wada n t (reverse b) : _root_.Matrix (Fin n) (Fin n) R) * wadaFoxJacobian n t b⁻¹ =
        (wada n t (reverse b) : _root_.Matrix (Fin n) (Fin n) R) *
          (wada n t (reverse b⁻¹) : _root_.Matrix (Fin n) (Fin n) R) := by
      calc (wada n t (reverse b) : _root_.Matrix (Fin n) (Fin n) R) * wadaFoxJacobian n t b⁻¹
          = wadaFoxJacobian n t b * wadaFoxJacobian n t b⁻¹ := by rw [ih]
        _ = wadaFoxJacobian n t (b⁻¹ * b) := (wadaFoxJacobian_mul n t b⁻¹ b).symm
        _ = 1 := by rw [inv_mul_cancel, wadaFoxJacobian_one]
        _ = (wada n t (reverse b * reverse b⁻¹) : _root_.Matrix (Fin n) (Fin n) R) := by
          rw [← reverse_mul, inv_mul_cancel, reverse_one, map_one, Units.val_one]
        _ = (wada n t (reverse b) : _root_.Matrix (Fin n) (Fin n) R) *
              (wada n t (reverse b⁻¹) : _root_.Matrix (Fin n) (Fin n) R) := by
          rw [map_mul, Units.val_mul]
    have hleft : (wada n t (reverse b)⁻¹ : _root_.Matrix (Fin n) (Fin n) R) *
        (wada n t (reverse b) : _root_.Matrix (Fin n) (Fin n) R) = 1 := by
      rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    have hcongr := congrArg ((wada n t (reverse b)⁻¹ : _root_.Matrix (Fin n) (Fin n) R) * ·) hmul
    simpa only [← _root_.Matrix.mul_assoc, hleft, _root_.Matrix.one_mul] using hcongr

/-- The Wada matrix of `b : BraidGroup n` equals the alternating-cyclic Wada–Fox Jacobian of
`BraidGroup.reverse b`. -/
theorem coe_wada_eq_wadaFoxJacobian_reverse {R : Type*} [Ring R] (n : ℕ) (t : Rˣ)
    (b : BraidGroup n) :
    (wada n t b : _root_.Matrix (Fin n) (Fin n) R) = wadaFoxJacobian n t (reverse b) := by
  rw [wadaFoxJacobian_eq_wada_reverse, reverse_reverse]

end KnotTheory

/-! ### 2. Wada Elementary Ideals and Markov Invariance -/

namespace KnotTheory

open TauCeti.BraidGroup

private theorem row_wada_strandIncl_last {R : Type*} [Ring R] {n : ℕ} (t : Rˣ)
    (b : BraidGroup (n + 1)) :
    (wada (n + 2) t (strandIncl b) :
        _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R).row (Fin.last (n + 1)) =
      Pi.single (Fin.last (n + 1)) 1 := by
  rw [← _root_.Matrix.single_one_vecMul]
  induction b using sigma_induction_on with
  | sigma i =>
    rw [strandIncl_sigma, wada_sigma, coe_wadaGL, vecMul_wadaMatrix, dotProduct_wadaCol,
      strand_castSucc, strandSucc_castSucc]
    simp
  | one => rw [map_one, map_one, Units.val_one, _root_.Matrix.vecMul_one]
  | mul _ _ hb hb' =>
    simp only [map_mul, Units.val_mul, ← _root_.Matrix.vecMul_vecMul, hb, hb']
  | inv b hb =>
    have hmul : ((Pi.single (Fin.last (n + 1)) 1 : Fin (n + 2) → R) ᵥ*
          (wada (n + 2) t (strandIncl b) : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R)) ᵥ*
        (wada (n + 2) t (strandIncl b⁻¹) : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R) =
        Pi.single (Fin.last (n + 1)) 1 := by
      rw [_root_.Matrix.vecMul_vecMul, ← Units.val_mul, ← map_mul, ← map_mul, mul_inv_cancel,
        map_one, map_one, Units.val_one, _root_.Matrix.vecMul_one]
    rwa [hb] at hmul

private lemma wadaMatrix_last_col_castSucc {R : Type*} [Ring R] {n : ℕ} (t : Rˣ)
    (c : Fin (n + 1)) :
    (wadaMatrix (n := n + 2) t (Fin.last n)).col c.castSucc =
      if c = Fin.last n then
        (1 + (wadaGenParam t (Fin.last n) : R)) • Pi.single (Fin.last n).castSucc 1 -
          Pi.single (Fin.last (n + 1)) 1
      else Pi.single c.castSucc 1 := by
  ext r
  have hcLt := c.isLt
  have hrLt := r.isLt
  split_ifs with hc
  · subst hc
    simp only [_root_.Matrix.col_apply, wadaMatrix_apply, wadaRow_apply, wadaCol_apply,
      Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, Fin.ext_iff,
      val_strand, val_strandSucc, Fin.val_castSucc, Fin.val_last]
    by_cases hr1 : (r : ℕ) = n <;> by_cases hr2 : (r : ℕ) = n + 1 <;>
      simp [hr1, hr2]
  · simp only [_root_.Matrix.col_apply, wadaMatrix_apply, wadaRow_apply, wadaCol_apply,
      Pi.single_apply, Fin.ext_iff, val_strand, val_strandSucc,
      Fin.val_castSucc, Fin.val_last] at hc ⊢
    by_cases hr1 : (r : ℕ) = n <;> by_cases hr2 : (r : ℕ) = n + 1 <;>
      by_cases hrc : (r : ℕ) = (c : ℕ) <;>
      simp [hc, hr1, hr2, hrc] <;> omega

private lemma wadaMatrix_last_col_last {R : Type*} [Ring R] {n : ℕ} (t : Rˣ) :
    (wadaMatrix (n := n + 2) t (Fin.last n)).col (Fin.last (n + 1)) =
      ((wadaGenParam t (Fin.last n) : R) ^ 2) • Pi.single (Fin.last n).castSucc 1 +
        (1 - (wadaGenParam t (Fin.last n) : R)) • Pi.single (Fin.last (n + 1)) 1 := by
  ext r
  simp only [_root_.Matrix.col_apply, wadaMatrix_apply, wadaRow_apply, wadaCol_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Pi.single_apply, Fin.ext_iff, val_strand, val_strandSucc,
    Fin.val_castSucc, Fin.val_last]
  have hrLt := r.isLt
  by_cases hr1 : (r : ℕ) = n <;> by_cases hr2 : (r : ℕ) = n + 1 <;>
    simp [hr1, hr2, sq]

private lemma inv_wadaMatrix_last_col_castSucc {R : Type*} [CommRing R] {n : ℕ} (t : Rˣ)
    (c : Fin (n + 1)) :
    (wadaMatrix (n := n + 2) t (Fin.last n))⁻¹.col c.castSucc =
      if c = Fin.last n then
        (1 - (wadaGenParam t (Fin.last n) : R)) • Pi.single (Fin.last n).castSucc 1 +
          Pi.single (Fin.last (n + 1)) 1
      else Pi.single c.castSucc 1 := by
  ext r
  have hcLt := c.isLt
  have hrLt := r.isLt
  split_ifs with hc
  · subst hc
    simp only [_root_.Matrix.col_apply, inv_wadaMatrix, _root_.Matrix.add_apply,
      _root_.Matrix.one_apply, vecMulVec_apply, wadaRow_apply, wadaCol_apply, Pi.add_apply,
      Pi.smul_apply, Pi.single_apply, smul_eq_mul, Fin.ext_iff, val_strand, val_strandSucc,
      Fin.val_castSucc, Fin.val_last]
    by_cases hr1 : (r : ℕ) = n <;> by_cases hr2 : (r : ℕ) = n + 1 <;>
      simp [hr1, hr2] <;> try omega
    ring
  · simp only [_root_.Matrix.col_apply, inv_wadaMatrix, _root_.Matrix.add_apply,
      _root_.Matrix.one_apply, vecMulVec_apply, wadaRow_apply, wadaCol_apply, Pi.single_apply,
      Fin.ext_iff, val_strand, val_strandSucc, Fin.val_castSucc, Fin.val_last] at hc ⊢
    by_cases hr1 : (r : ℕ) = n <;> by_cases hr2 : (r : ℕ) = n + 1 <;>
      by_cases hrc : (r : ℕ) = (c : ℕ) <;>
      simp [hc, hr1, hr2, hrc] <;> omega

private lemma inv_wadaMatrix_last_col_last {R : Type*} [CommRing R] {n : ℕ} (t : Rˣ) :
    (wadaMatrix (n := n + 2) t (Fin.last n))⁻¹.col (Fin.last (n + 1)) =
      (-((wadaGenParam t (Fin.last n) : R) ^ 2)) • Pi.single (Fin.last n).castSucc 1 +
        (1 + (wadaGenParam t (Fin.last n) : R)) • Pi.single (Fin.last (n + 1)) 1 := by
  ext r
  simp only [_root_.Matrix.col_apply, inv_wadaMatrix, _root_.Matrix.add_apply,
    _root_.Matrix.one_apply, vecMulVec_apply, wadaRow_apply, wadaCol_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  simp only [Pi.single_apply, Fin.ext_iff, val_strand, val_strandSucc,
    Fin.val_castSucc, Fin.val_last]
  have hrLt := r.isLt
  by_cases hr1 : (r : ℕ) = n <;> by_cases hr2 : (r : ℕ) = n + 1 <;>
    simp [hr1, hr2, sq]

private def rowElimUpperRightGL {R : Type*} [CommRing R] {n : ℕ} (w : Fin (n + 1) → R) :
    GL (Fin (n + 2)) R :=
  TauCeti.oneSubVecMulVecGL (-1) (-Fin.lastCases 0 w) (Pi.single (Fin.last (n + 1)) 1)
    (by simp [single_dotProduct])

private lemma rowElimUpperRightGL_mul_apply {R : Type*} [CommRing R] {n : ℕ}
    (w : Fin (n + 1) → R) (M : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (r s : Fin (n + 2)) :
    ((rowElimUpperRightGL w : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R) * M) r s =
      M r s + (Fin.lastCases 0 w r) * M (Fin.last (n + 1)) s := by
  simp only [rowElimUpperRightGL, TauCeti.coe_oneSubVecMulVecGL, _root_.Matrix.sub_apply,
    _root_.Matrix.one_apply, _root_.Matrix.mul_apply, vecMulVec_apply, Pi.neg_apply,
    Pi.single_apply, neg_mul, sub_neg_eq_add]
  simp [add_mul, Finset.sum_add_distrib]

end KnotTheory

namespace MarkovBraid

open TauCeti.BraidGroup KnotTheory

section ElementaryIdeal

variable {R : Type*} [CommRing R]

/-- The $k$-th Wada elementary ideal $E_k(W_{n, t}(\beta) - I_n)$ of a closed braid presentation
`β : MarkovBraid` at a unit `t : Rˣ`. -/
noncomputable def wadaElementaryIdeal (β : MarkovBraid) (t : Rˣ) (k : ℤ) : Ideal R :=
  PaperLib.Matrix.elementaryIdeal
    ((wada (β.predStrands + 1) t β.braid :
      _root_.Matrix (Fin (β.predStrands + 1)) (Fin (β.predStrands + 1)) R) - 1) k

/-- Defining equation for `PaperLib.MarkovBraid.wadaElementaryIdeal`. -/
theorem wadaElementaryIdeal_def (β : MarkovBraid) (t : Rˣ) (k : ℤ) :
    wadaElementaryIdeal β t k =
      PaperLib.Matrix.elementaryIdeal
        ((wada (β.predStrands + 1) t β.braid :
          _root_.Matrix (Fin (β.predStrands + 1)) (Fin (β.predStrands + 1)) R) - 1) k :=
  (rfl)

/-- Negative-index Wada elementary ideals vanish. -/
@[simp, grind =]
theorem wadaElementaryIdeal_of_neg (β : MarkovBraid) (t : Rˣ) {k : ℤ} (hk : k < 0) :
    wadaElementaryIdeal β t k = ⊥ :=
  PaperLib.Matrix.elementaryIdeal_of_neg _ hk

/-- For $k \ge n$, the $k$-th Wada elementary ideal of an $n$-strand braid is the unit ideal. -/
@[simp, grind =]
theorem wadaElementaryIdeal_of_le (β : MarkovBraid) (t : Rˣ) {k : ℤ}
    (hk : (β.predStrands + 1 : ℤ) ≤ k) :
    wadaElementaryIdeal β t k = ⊤ :=
  PaperLib.Matrix.elementaryIdeal_of_le _ hk

/-- The zeroth Wada elementary ideal always vanishes because $W_{n, t}(\beta) - I_n$ is singular. -/
@[simp]
theorem wadaElementaryIdeal_zero (β : MarkovBraid) (t : Rˣ) :
    wadaElementaryIdeal β t 0 = ⊥ := by
  rw [wadaElementaryIdeal_def, PaperLib.Matrix.elementaryIdeal_zero_eq_span_det,
    det_wada_sub_one, Ideal.span_singleton_eq_bot]

/-- The Wada elementary ideals form an ascending chain $E_k \le E_{k'}$ for $k \le k'$. -/
theorem wadaElementaryIdeal_monotone (β : MarkovBraid) (t : Rˣ) :
    Monotone (wadaElementaryIdeal β t) :=
  PaperLib.Matrix.elementaryIdeal_monotone _

/-- Scalar base change of Wada elementary ideals along a ring homomorphism `φ : R →+* S`. -/
theorem map_wadaElementaryIdeal {S : Type*} [CommRing S] (φ : R →+* S) (β : MarkovBraid)
    (t : Rˣ) (k : ℤ) :
    wadaElementaryIdeal β (Units.map φ.toMonoidHom t) k =
      Ideal.map φ (wadaElementaryIdeal β t k) := by
  have hmap :
      (wada (β.predStrands + 1) (Units.map φ.toMonoidHom t) β.braid :
        _root_.Matrix (Fin (β.predStrands + 1)) (Fin (β.predStrands + 1)) S) =
      (wada (β.predStrands + 1) t β.braid :
        _root_.Matrix (Fin (β.predStrands + 1)) (Fin (β.predStrands + 1)) R).map φ :=
    (map_coe_wada φ (β.predStrands + 1) t β.braid).symm
  have hsub :
      ((wada (β.predStrands + 1) (Units.map φ.toMonoidHom t) β.braid :
          _root_.Matrix (Fin (β.predStrands + 1)) (Fin (β.predStrands + 1)) S) - 1) =
        ((wada (β.predStrands + 1) t β.braid :
            _root_.Matrix (Fin (β.predStrands + 1)) (Fin (β.predStrands + 1)) R) - 1).map φ := by
    ext i j
    have hij := congrFun (congrFun hmap i) j
    simp only [_root_.Matrix.sub_apply, _root_.Matrix.map_apply, _root_.Matrix.one_apply]
    rw [hij]
    simp [apply_ite φ]
  rw [wadaElementaryIdeal_def, wadaElementaryIdeal_def, hsub,
    PaperLib.Matrix.map_elementaryIdeal]

/-- On one strand, $E_k = \bot$ for $k \le 0$ and $E_k = \top$ for $k \ge 1$. -/
theorem wadaElementaryIdeal_one_strand (t : Rˣ) (b : BraidGroup 1) (k : ℤ) :
    wadaElementaryIdeal (⟨0, b⟩ : MarkovBraid) t k = if k ≤ 0 then ⊥ else ⊤ := by
  split_ifs with hk
  · rcases lt_or_eq_of_le hk with hlt | rfl
    · exact wadaElementaryIdeal_of_neg _ t hlt
    · exact wadaElementaryIdeal_zero _ t
  · exact wadaElementaryIdeal_of_le _ t (by simp; omega)

/-- **Markov move I (conjugation) preserves every Wada elementary ideal.** -/
theorem wadaElementaryIdeal_conj {n : ℕ} (t : Rˣ) (b c : BraidGroup (n + 1)) (k : ℤ) :
    wadaElementaryIdeal (⟨n, c * b * c⁻¹⟩ : MarkovBraid) t k =
      wadaElementaryIdeal (⟨n, b⟩ : MarkovBraid) t k := by
  have hinv : (wada (n + 1) t c : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
      (((wada (n + 1) t c)⁻¹ : GL (Fin (n + 1)) R) :
        _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hconj :
      (wada (n + 1) t (c * b * c⁻¹) : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) R) - 1 =
      (wada (n + 1) t c : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
        ((wada (n + 1) t b : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) R) - 1) *
        (((wada (n + 1) t c)⁻¹ : GL (Fin (n + 1)) R) :
          _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, _root_.Matrix.mul_sub,
      _root_.Matrix.sub_mul, _root_.Matrix.mul_one, hinv]
  rw [wadaElementaryIdeal_def, wadaElementaryIdeal_def, hconj]
  exact PaperLib.Matrix.elementaryIdeal_conj _ _ k

/-- **Markov move II (positive stabilization) preserves every Wada elementary ideal.** -/
theorem wadaElementaryIdeal_stabilize {n : ℕ} (t : Rˣ) (b : BraidGroup (n + 1)) (k : ℤ) :
    wadaElementaryIdeal (⟨n + 1, strandIncl b * sigma (Fin.last n)⟩ : MarkovBraid) t k =
      wadaElementaryIdeal (⟨n, b⟩ : MarkovBraid) t k := by
  let B : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) R := wada (n + 1) t b
  let ε : R := (wadaGenParam t (Fin.last n) : R)
  let M : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
    (wada (n + 2) t (strandIncl b * sigma (Fin.last n)) :
      _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R) - 1
  let P := rowElimUpperRightGL (fun r : Fin (n + 1) ↦ B r (Fin.last n) * ε)
  have hmul : (wada (n + 2) t (strandIncl b * sigma (Fin.last n)) :
      _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R) =
      (wada (n + 2) t (strandIncl b) : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R) *
        wadaMatrix t (Fin.last n) := by
    rw [map_mul, Units.val_mul, wada_sigma, coe_wadaGL]
  have hlast_row : ∀ s : Fin (n + 2),
      M (Fin.last (n + 1)) s =
        if s = (Fin.last n).castSucc then -1
        else if s = Fin.last (n + 1) then -ε
        else 0 := by
    intro s
    have hrow : ∀ a : Fin (n + 2),
        (wada (n + 2) t (strandIncl b) : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R)
          (Fin.last (n + 1)) a = if a = Fin.last (n + 1) then 1 else 0 :=
      fun a ↦ by
        simpa [_root_.Matrix.row_apply, Pi.single_apply] using
          congrFun (row_wada_strandIncl_last t b) a
    dsimp only [M]
    rw [hmul, _root_.Matrix.sub_apply, _root_.Matrix.mul_apply]
    simp only [hrow, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [_root_.Matrix.one_apply, wadaMatrix_apply, wadaCol_apply, wadaRow_apply,
      Fin.ext_iff, val_strand, val_strandSucc, Fin.val_castSucc, Fin.val_last]
    refine Fin.lastCases ?_ (fun c ↦ ?_) s
    · simp
      rfl
    · have hcLt := c.isLt
      have hcNe : (c : ℕ) ≠ n + 1 := by omega
      by_cases hc : (c : ℕ) = n <;> simp [hc, hcNe]
  have hPM_sub : ∀ i j : Fin (n + 1),
      ((P : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R) * M) i.castSucc j.castSucc =
        (B - 1) i j := by
    intro i j
    rw [rowElimUpperRightGL_mul_apply, Fin.lastCases_castSucc, hlast_row]
    have hcol := wadaMatrix_last_col_castSucc t j
    have hMij : M i.castSucc j.castSucc =
        ((wada (n + 2) t (strandIncl b) : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R) *ᵥ
          (wadaMatrix (n := n + 2) t (Fin.last n)).col j.castSucc) i.castSucc -
          (if i = j then 1 else 0) := by
      simp [M, _root_.Matrix.sub_apply, _root_.Matrix.mul_apply, _root_.Matrix.mulVec, dotProduct,
        _root_.Matrix.col_apply, _root_.Matrix.one_apply]
    rw [hMij, hcol]
    rcases eq_or_ne j (Fin.last n) with rfl | hj
    · simp only [↓reduceIte, _root_.Matrix.mulVec_sub, _root_.Matrix.mulVec_smul,
        _root_.Matrix.mulVec_single_one, col_wada_strandIncl_last, Pi.sub_apply, Pi.smul_apply,
        Pi.single_apply, Fin.castSucc_ne_last, smul_eq_mul, sub_zero, _root_.Matrix.sub_apply,
        _root_.Matrix.one_apply]
      have hBi :
          (wada (n + 2) t (strandIncl b) : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R).col
            (Fin.last n).castSucc i.castSucc = B i (Fin.last n) := by
        simpa [B, _root_.Matrix.col_apply, _root_.Matrix.submatrix_apply] using
          congrFun (congrFun (submatrix_wada_strandIncl t b) i) (Fin.last n)
      rw [hBi]; dsimp only [ε]; ring
    · simp only [hj, ↓reduceIte, Fin.castSucc_inj, Fin.castSucc_ne_last,
        _root_.Matrix.mulVec_single_one, _root_.Matrix.sub_apply, _root_.Matrix.one_apply, mul_zero,
        add_zero]
      have hBi :
          (wada (n + 2) t (strandIncl b) : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R).col
            j.castSucc i.castSucc = B i j := by
        simpa [B, _root_.Matrix.col_apply, _root_.Matrix.submatrix_apply] using
          congrFun (congrFun (submatrix_wada_strandIncl t b) i) j
      rw [hBi]
  have hPM_lastCol : ∀ i : Fin (n + 1),
      ((P : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R) * M)
        i.castSucc (Fin.last (n + 1)) = 0 := by
    intro i
    rw [rowElimUpperRightGL_mul_apply, Fin.lastCases_castSucc, hlast_row]
    have hMlast : M i.castSucc (Fin.last (n + 1)) =
        ((wada (n + 2) t (strandIncl b) : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R) *ᵥ
          (wadaMatrix (n := n + 2) t (Fin.last n)).col (Fin.last (n + 1))) i.castSucc := by
      simp [M, _root_.Matrix.sub_apply, _root_.Matrix.mul_apply, _root_.Matrix.mulVec, dotProduct,
        _root_.Matrix.col_apply, Fin.castSucc_ne_last]
    rw [hMlast, wadaMatrix_last_col_last]
    simp only [_root_.Matrix.mulVec_add, _root_.Matrix.mulVec_smul,
      _root_.Matrix.mulVec_single_one, col_wada_strandIncl_last, Pi.add_apply, Pi.smul_apply,
      Pi.single_apply, Fin.castSucc_ne_last, smul_eq_mul, mul_zero, add_zero,
      (Fin.castSucc_ne_last _).symm, ↓reduceIte]
    have hBi : (wada (n + 2) t (strandIncl b) : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R).col
        (Fin.last n).castSucc i.castSucc = B i (Fin.last n) := by
      simpa [B, _root_.Matrix.col_apply, _root_.Matrix.submatrix_apply] using
        congrFun (congrFun (submatrix_wada_strandIncl t b) i) (Fin.last n)
    rw [hBi]; dsimp only [ε]; ring
  have hPM_corner : IsUnit (((P : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R) * M)
      (Fin.last (n + 1)) (Fin.last (n + 1))) := by
    rw [rowElimUpperRightGL_mul_apply, Fin.lastCases_last, zero_mul, add_zero, hlast_row]
    simp only [(Fin.castSucc_ne_last (Fin.last n)).symm, ↓reduceIte]
    exact (wadaGenParam t (Fin.last n)).isUnit.neg
  rw [wadaElementaryIdeal_def, wadaElementaryIdeal_def]
  change PaperLib.Matrix.elementaryIdeal M k = PaperLib.Matrix.elementaryIdeal (B - 1) k
  rw [← PaperLib.Matrix.elementaryIdeal_units_mul P M k]
  exact PaperLib.Matrix.elementaryIdeal_eq_of_lastCol_single _ (B - 1) hPM_sub hPM_lastCol
    hPM_corner k

/-- **Markov move II (negative stabilization) preserves every Wada elementary ideal.** -/
theorem wadaElementaryIdeal_stabilizeInv {n : ℕ} (t : Rˣ) (b : BraidGroup (n + 1)) (k : ℤ) :
    wadaElementaryIdeal (⟨n + 1, strandIncl b * (sigma (Fin.last n))⁻¹⟩ : MarkovBraid) t k =
      wadaElementaryIdeal (⟨n, b⟩ : MarkovBraid) t k := by
  let B : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) R := wada (n + 1) t b
  let ε : R := (wadaGenParam t (Fin.last n) : R)
  let M : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
    (wada (n + 2) t (strandIncl b * (sigma (Fin.last n))⁻¹) :
      _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R) - 1
  let P := rowElimUpperRightGL (fun r : Fin (n + 1) ↦ B r (Fin.last n) * ε)
  have hmul : (wada (n + 2) t (strandIncl b * (sigma (Fin.last n))⁻¹) :
      _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R) =
      (wada (n + 2) t (strandIncl b) : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R) *
        (wadaMatrix t (Fin.last n))⁻¹ := by
    rw [map_mul, Units.val_mul, map_inv, _root_.Matrix.coe_units_inv, wada_sigma, coe_wadaGL]
  have hlast_row : ∀ s : Fin (n + 2),
      M (Fin.last (n + 1)) s =
        if s = (Fin.last n).castSucc then 1
        else if s = Fin.last (n + 1) then ε
        else 0 := by
    intro s
    have hrow : ∀ a : Fin (n + 2),
        (wada (n + 2) t (strandIncl b) : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R)
          (Fin.last (n + 1)) a = if a = Fin.last (n + 1) then 1 else 0 :=
      fun a ↦ by
        simpa [_root_.Matrix.row_apply, Pi.single_apply] using
          congrFun (row_wada_strandIncl_last t b) a
    have hinv : (wadaMatrix (n := n + 2) t (Fin.last n))⁻¹ =
        1 + vecMulVec (wadaCol (n := n + 2) (wadaGenParam t (Fin.last n) : R) (Fin.last n))
          (wadaRow (n := n + 2) (wadaGenParam t (Fin.last n) : R) (Fin.last n)) :=
      inv_wadaMatrix (n := n + 2) t (Fin.last n)
    dsimp only [M]
    rw [hmul, hinv, _root_.Matrix.sub_apply, _root_.Matrix.mul_apply]
    simp only [hrow, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, _root_.Matrix.one_apply,
      _root_.Matrix.add_apply, vecMulVec_apply, wadaCol_apply, wadaRow_apply]
    refine Fin.lastCases ?_ (fun c ↦ ?_) s
    · simp only [↓reduceIte, (Fin.castSucc_ne_last (Fin.last n)).symm, Fin.ext_iff, val_strand,
        val_strandSucc, Fin.val_last]
      simp [ε]
    · simp only [(Fin.castSucc_ne_last c).symm, ↓reduceIte, Fin.ext_iff,
        val_strand, val_strandSucc, Fin.val_castSucc, Fin.val_last]
      rcases eq_or_ne c (Fin.last n) with rfl | hc
      · simp
      · have hne : (c : ℕ) ≠ n := fun h ↦ hc (Fin.ext h)
        have hlt := c.isLt
        simp [hne, show (c : ℕ) ≠ n + 1 by omega]
  have hPM_sub : ∀ i j : Fin (n + 1),
      ((P : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R) * M) i.castSucc j.castSucc =
        (B - 1) i j := by
    intro i j
    rw [rowElimUpperRightGL_mul_apply, Fin.lastCases_castSucc, hlast_row]
    have hcol := inv_wadaMatrix_last_col_castSucc t j
    have hMij : M i.castSucc j.castSucc =
        ((wada (n + 2) t (strandIncl b) : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R) *ᵥ
          (wadaMatrix (n := n + 2) t (Fin.last n))⁻¹.col j.castSucc) i.castSucc -
          (if i = j then 1 else 0) := by
      simp [M, _root_.Matrix.sub_apply, _root_.Matrix.mul_apply, _root_.Matrix.mulVec, dotProduct,
        _root_.Matrix.col_apply, _root_.Matrix.one_apply]
    rw [hMij, hcol]
    rcases eq_or_ne j (Fin.last n) with rfl | hj
    · simp only [↓reduceIte, _root_.Matrix.mulVec_add, _root_.Matrix.mulVec_smul,
        _root_.Matrix.mulVec_single_one, col_wada_strandIncl_last, Pi.add_apply, Pi.smul_apply,
        Pi.single_apply, Fin.castSucc_ne_last, smul_eq_mul, mul_one, add_zero,
        _root_.Matrix.sub_apply, _root_.Matrix.one_apply]
      have hBi :
          (wada (n + 2) t (strandIncl b) : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R).col
            (Fin.last n).castSucc i.castSucc = B i (Fin.last n) := by
        simpa [B, _root_.Matrix.col_apply, _root_.Matrix.submatrix_apply] using
          congrFun (congrFun (submatrix_wada_strandIncl t b) i) (Fin.last n)
      rw [hBi]; dsimp only [ε]; ring
    · simp only [hj, ↓reduceIte, Fin.castSucc_inj, Fin.castSucc_ne_last,
        _root_.Matrix.mulVec_single_one, _root_.Matrix.sub_apply, _root_.Matrix.one_apply, mul_zero,
        add_zero]
      have hBi :
          (wada (n + 2) t (strandIncl b) : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R).col
            j.castSucc i.castSucc = B i j := by
        simpa [B, _root_.Matrix.col_apply, _root_.Matrix.submatrix_apply] using
          congrFun (congrFun (submatrix_wada_strandIncl t b) i) j
      rw [hBi]
  have hPM_lastCol : ∀ i : Fin (n + 1),
      ((P : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R) * M)
        i.castSucc (Fin.last (n + 1)) = 0 := by
    intro i
    rw [rowElimUpperRightGL_mul_apply, Fin.lastCases_castSucc, hlast_row]
    have hMlast : M i.castSucc (Fin.last (n + 1)) =
        ((wada (n + 2) t (strandIncl b) : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R) *ᵥ
          (wadaMatrix (n := n + 2) t (Fin.last n))⁻¹.col (Fin.last (n + 1))) i.castSucc := by
      simp [M, _root_.Matrix.sub_apply, _root_.Matrix.mul_apply, _root_.Matrix.mulVec, dotProduct,
        _root_.Matrix.col_apply, Fin.castSucc_ne_last]
    rw [hMlast, inv_wadaMatrix_last_col_last]
    simp only [_root_.Matrix.mulVec_add, _root_.Matrix.mulVec_smul,
      _root_.Matrix.mulVec_single_one, col_wada_strandIncl_last, Pi.add_apply, Pi.smul_apply,
      Pi.single_apply, Fin.castSucc_ne_last, smul_eq_mul, mul_zero, add_zero,
      (Fin.castSucc_ne_last _).symm, ↓reduceIte]
    have hBi : (wada (n + 2) t (strandIncl b) : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R).col
        (Fin.last n).castSucc i.castSucc = B i (Fin.last n) := by
      simpa [B, _root_.Matrix.col_apply, _root_.Matrix.submatrix_apply] using
        congrFun (congrFun (submatrix_wada_strandIncl t b) i) (Fin.last n)
    rw [hBi]; dsimp only [ε]; ring
  have hPM_corner : IsUnit (((P : _root_.Matrix (Fin (n + 2)) (Fin (n + 2)) R) * M)
      (Fin.last (n + 1)) (Fin.last (n + 1))) := by
    rw [rowElimUpperRightGL_mul_apply, Fin.lastCases_last, zero_mul, add_zero, hlast_row]
    simp only [(Fin.castSucc_ne_last (Fin.last n)).symm, ↓reduceIte]
    exact (wadaGenParam t (Fin.last n)).isUnit
  rw [wadaElementaryIdeal_def, wadaElementaryIdeal_def]
  change PaperLib.Matrix.elementaryIdeal M k = PaperLib.Matrix.elementaryIdeal (B - 1) k
  rw [← PaperLib.Matrix.elementaryIdeal_units_mul P M k]
  exact PaperLib.Matrix.elementaryIdeal_eq_of_lastCol_single _ (B - 1) hPM_sub hPM_lastCol
    hPM_corner k

end ElementaryIdeal

end MarkovBraid

/-- Every generating Markov move preserves all Wada elementary ideals. -/
theorem IsMarkovMove.wadaElementaryIdeal_eq {R : Type*} [CommRing R] {β γ : MarkovBraid}
    (h : IsMarkovMove β γ) (t : Rˣ) (k : ℤ) :
    MarkovBraid.wadaElementaryIdeal β t k = MarkovBraid.wadaElementaryIdeal γ t k := by
  induction h with
  | conj b c => exact MarkovBraid.wadaElementaryIdeal_conj t b c k
  | stabilize b => exact MarkovBraid.wadaElementaryIdeal_stabilize t b k
  | stabilizeInv b => exact MarkovBraid.wadaElementaryIdeal_stabilizeInv t b k

/-- **Markov invariance of Wada elementary ideals**: Markov-equivalent braids have identical Wada
elementary ideals for every `k : ℤ` and every unit parameter `t : Rˣ`. -/
theorem MarkovEquiv.wadaElementaryIdeal_eq {R : Type*} [CommRing R] {β γ : MarkovBraid}
    (h : MarkovEquiv β γ) (t : Rˣ) (k : ℤ) :
    MarkovBraid.wadaElementaryIdeal β t k = MarkovBraid.wadaElementaryIdeal γ t k :=
  h.induction (fun hmove ↦ IsMarkovMove.wadaElementaryIdeal_eq hmove t k) (fun _ ↦ rfl)
    (fun _ ih ↦ ih.symm) (fun _ _ ih ih' ↦ ih.trans ih')

namespace MarkovQuotient

open PaperLib.MarkovBraid (toMarkovQuotient)

/-- The $k$-th Wada elementary ideal descended to Markov equivalence classes `MarkovQuotient`. -/
noncomputable def wadaElementaryIdeal {R : Type*} [CommRing R] (q : MarkovQuotient)
    (t : Rˣ) (k : ℤ) : Ideal R :=
  Quotient.liftOn q (fun β ↦ MarkovBraid.wadaElementaryIdeal β t k)
    fun _ _ h ↦ MarkovEquiv.wadaElementaryIdeal_eq h t k

/-- Evaluating `MarkovQuotient.wadaElementaryIdeal` on `toMarkovQuotient β` recovers
`MarkovBraid.wadaElementaryIdeal`. -/
@[simp, grind =]
theorem wadaElementaryIdeal_toMarkovQuotient {R : Type*} [CommRing R] (β : MarkovBraid)
    (t : Rˣ) (k : ℤ) :
    wadaElementaryIdeal (toMarkovQuotient β) t k = MarkovBraid.wadaElementaryIdeal β t k :=
  (rfl)

end MarkovQuotient

/-! ### 3. The Normalized Wada Polynomial over $\mathbb{Z}[T; T^{-1}]$ -/

namespace MarkovBraid

open PaperLib.LaurentPolynomial (IsNormalized canonicalNormalize isNormalized_canonicalNormalize
  canonicalNormalize_zero canonicalNormalize_eq_zero_iff associated_canonicalNormalize
  canonicalNormalize_eq_of_associated canonicalNormalize_eq_self_of_isNormalized)

private theorem wadaElementaryIdeal_exists_ne_bot (β : MarkovBraid) :
    ∃ k : ℕ, wadaElementaryIdeal β (isUnit_T (R := ℤ) 1).unit k ≠ ⊥ := by
  refine ⟨β.predStrands + 1, ?_⟩
  rw [wadaElementaryIdeal_of_le _ _ (by push_cast; rfl)]
  exact top_ne_bot

/-- The smallest nonnegative index `k : ℕ` for which the $k$-th Wada elementary ideal over
$\mathbb{Z}[T; T^{-1}]$ is nonzero. -/
noncomputable def wadaPolyRank (β : MarkovBraid) : ℕ :=
  Nat.find (wadaElementaryIdeal_exists_ne_bot β)

/-- Specification of `wadaPolyRank`: the Wada elementary ideal at `wadaPolyRank β` is nonzero. -/
theorem wadaElementaryIdeal_wadaPolyRank_ne_bot (β : MarkovBraid) :
    wadaElementaryIdeal β (isUnit_T (R := ℤ) 1).unit (wadaPolyRank β) ≠ ⊥ :=
  Nat.find_spec (wadaElementaryIdeal_exists_ne_bot β)

/-- Minimality of `wadaPolyRank`: every strictly smaller nonnegative index has zero Wada elementary
ideal. -/
theorem wadaElementaryIdeal_eq_bot_of_lt_wadaPolyRank (β : MarkovBraid) {k : ℕ}
    (hk : k < wadaPolyRank β) :
    wadaElementaryIdeal β (isUnit_T (R := ℤ) 1).unit k = ⊥ :=
  not_not.1 (Nat.find_min (wadaElementaryIdeal_exists_ne_bot β) hk)

/-- Because the $0$-th Wada elementary ideal always vanishes, `wadaPolyRank β` is at least `1`. -/
theorem wadaPolyRank_pos (β : MarkovBraid) : 1 ≤ wadaPolyRank β := by
  by_contra hlt
  have h0 : wadaPolyRank β = 0 := by omega
  have hne := wadaElementaryIdeal_wadaPolyRank_ne_bot β
  rw [h0, Nat.cast_zero, wadaElementaryIdeal_zero] at hne
  exact hne rfl

/-- `wadaPolyRank β` is bounded above by the strand count `β.predStrands + 1`. -/
theorem wadaPolyRank_le (β : MarkovBraid) : wadaPolyRank β ≤ β.predStrands + 1 :=
  Nat.find_min' (wadaElementaryIdeal_exists_ne_bot β) <| by
    rw [wadaElementaryIdeal_of_le _ _ (by push_cast; rfl)]
    exact top_ne_bot

private noncomputable def shiftLaurentToPoly (f : ℤ[T;T⁻¹]) : Polynomial ℤ :=
  if h : f = 0 then 0
  else
    let m : ℤ := f.coeff.support.min'
      (Finsupp.support_nonempty_iff.2 (AddMonoidAlgebra.coeff_inj.ne.2 h))
    trunc (f * T (-m))

private lemma shiftLaurentToPoly_zero : shiftLaurentToPoly 0 = 0 :=
  dite_eq_left rfl

private lemma associated_toLaurent_shiftLaurentToPoly (f : ℤ[T;T⁻¹]) :
    Associated (shiftLaurentToPoly f).toLaurent f := by
  by_cases hf : f = 0
  · subst hf; simp [shiftLaurentToPoly_zero]
  · rw [shiftLaurentToPoly, dite_eq_right hf]
    dsimp only
    set m : ℤ := f.coeff.support.min'
      (Finsupp.support_nonempty_iff.2 (AddMonoidAlgebra.coeff_inj.ne.2 hf))
    have hneg : ∀ k : ℤ, k < 0 → (f * T (-m)).coeff k = 0 := by
      intro k hk
      rw [mul_comm, coeff_T_mul, sub_neg_eq_add]
      by_contra hne
      have hmem : k + m ∈ f.coeff.support := Finsupp.mem_support_iff.2 hne
      have hle : m ≤ k + m := Finset.min'_le _ _ hmem
      omega
    obtain ⟨P, hP⟩ := TauCeti.exists_toLaurent_eq_iff.2 hneg
    rw [← hP, Polynomial.trunc_toLaurent, hP]
    refine ⟨(isUnit_T (R := ℤ) m).unit, ?_⟩
    change f * T (-m) * T m = f
    rw [mul_T_assoc, neg_add_cancel, T_zero, mul_one]

private lemma shiftLaurentToPoly_eq_zero_iff (f : ℤ[T;T⁻¹]) :
    shiftLaurentToPoly f = 0 ↔ f = 0 := by
  constructor
  · intro h0
    have hassoc := associated_toLaurent_shiftLaurentToPoly f
    rw [h0, map_zero] at hassoc
    obtain ⟨u, hu⟩ := hassoc
    rw [zero_mul] at hu
    exact hu.symm
  · rintro rfl; exact shiftLaurentToPoly_zero

private lemma coeff_zero_shiftLaurentToPoly_ne_zero {f : ℤ[T;T⁻¹]} (hf : f ≠ 0) :
    (shiftLaurentToPoly f).coeff 0 ≠ 0 := by
  rw [shiftLaurentToPoly, dite_eq_right hf]
  dsimp only
  set m : ℤ := f.coeff.support.min'
    (Finsupp.support_nonempty_iff.2 (AddMonoidAlgebra.coeff_inj.ne.2 hf))
  have hneg : ∀ k : ℤ, k < 0 → (f * T (-m)).coeff k = 0 := by
    intro k hk
    rw [mul_comm, coeff_T_mul, sub_neg_eq_add]
    by_contra hne
    have hmem : k + m ∈ f.coeff.support := Finsupp.mem_support_iff.2 hne
    have hle : m ≤ k + m := Finset.min'_le _ _ hmem
    omega
  obtain ⟨P, hP⟩ := TauCeti.exists_toLaurent_eq_iff.2 hneg
  have h0eq : (Polynomial.toLaurent P).coeff 0 = P.coeff 0 := by
    rw [Polynomial.toLaurent_apply]
    change (Finsupp.mapDomain (Nat.cast : ℕ → ℤ) P.coeff) 0 = P.coeff 0
    rw [Finsupp.mapDomain_apply]
    simp only [Finsupp.single_apply, Nat.cast_eq_zero, Finsupp.sum_ite_eq',
      Finsupp.mem_support_iff, ite_not]
    split_ifs with h0 <;> simp [h0]
  rw [← hP, Polynomial.trunc_toLaurent, ← h0eq, hP,
    mul_comm, coeff_T_mul, sub_neg_eq_add, zero_add]
  exact Finsupp.mem_support_iff.1 (Finset.min'_mem _ _)

private lemma not_X_dvd_shiftLaurentToPoly {f : ℤ[T;T⁻¹]} (hf : f ≠ 0) :
    ¬ Polynomial.X ∣ shiftLaurentToPoly f := by
  rintro ⟨q, hq⟩
  have h0 := congrArg (fun P : Polynomial ℤ ↦ P.coeff 0) hq
  rw [Polynomial.coeff_X_mul_zero] at h0
  exact coeff_zero_shiftLaurentToPoly_ne_zero hf h0

private lemma exists_toLaurent_eq_mul_T_natCast (a : ℤ[T;T⁻¹]) :
    ∃ (k : ℕ) (A : Polynomial ℤ), A.toLaurent = a * T (k : ℤ) := by
  by_cases ha : a = 0
  · subst ha; exact ⟨0, 0, by simp⟩
  · set m : ℤ := a.coeff.support.min'
      (Finsupp.support_nonempty_iff.2 (AddMonoidAlgebra.coeff_inj.ne.2 ha))
    refine ⟨(-m).toNat, trunc (a * T ((-m).toNat : ℤ)), ?_⟩
    have hneg : ∀ r : ℤ, r < 0 → (a * T ((-m).toNat : ℤ)).coeff r = 0 := by
      intro r hr
      rw [mul_comm, coeff_T_mul]
      by_contra hne
      have hle : m ≤ r - ((-m).toNat : ℤ) :=
        Finset.min'_le _ _ (Finsupp.mem_support_iff.2 hne)
      omega
    obtain ⟨A, hA⟩ := TauCeti.exists_toLaurent_eq_iff.2 hneg
    rw [← hA, Polynomial.trunc_toLaurent, hA]

private lemma shiftLaurentToPoly_dvd_of_dvd {f h : ℤ[T;T⁻¹]} (hf : f ≠ 0) (hdvd : f ∣ h) :
    shiftLaurentToPoly f ∣ shiftLaurentToPoly h := by
  by_cases hh : h = 0
  · subst hh; simp [shiftLaurentToPoly_zero]
  · have hdvdL : (shiftLaurentToPoly f).toLaurent ∣ (shiftLaurentToPoly h).toLaurent :=
      (associated_toLaurent_shiftLaurentToPoly f).dvd_iff_dvd_left.2
        ((associated_toLaurent_shiftLaurentToPoly h).dvd_iff_dvd_right.2 hdvd)
    obtain ⟨a, ha⟩ := hdvdL
    obtain ⟨k, A, hA⟩ := exists_toLaurent_eq_mul_T_natCast a
    have hTk : ∀ m : ℕ, (T (1 : ℤ) : ℤ[T;T⁻¹]) ^ m = T (m : ℤ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih, ← T_add, Nat.cast_succ]
    have hpoly : shiftLaurentToPoly h * Polynomial.X ^ k = A * shiftLaurentToPoly f := by
      apply Polynomial.toLaurent_injective
      simp only [map_mul, map_pow, Polynomial.toLaurent_X, hTk, hA, ha]
      ring
    have hpow_cancel : ∀ m : ℕ,
        shiftLaurentToPoly f ∣ shiftLaurentToPoly h * Polynomial.X ^ m →
          shiftLaurentToPoly f ∣ shiftLaurentToPoly h := by
      intro m
      induction m with
      | zero => intro h0; simpa using h0
      | succ m ih =>
        intro hm
        rw [pow_succ, ← mul_assoc] at hm
        obtain ⟨c, hc⟩ := hm
        have hXdvd : Polynomial.X ∣ shiftLaurentToPoly f * c :=
          ⟨shiftLaurentToPoly h * Polynomial.X ^ m, by
            calc
              shiftLaurentToPoly f * c = shiftLaurentToPoly h * Polynomial.X ^ m * Polynomial.X :=
                hc.symm
              _ = Polynomial.X * (shiftLaurentToPoly h * Polynomial.X ^ m) := mul_comm _ _⟩
        rcases Polynomial.irreducible_X.prime.dvd_or_dvd hXdvd with hX | ⟨q, rfl⟩
        · exact absurd hX (not_X_dvd_shiftLaurentToPoly hf)
        · apply ih
          refine ⟨q, mul_right_cancel₀ Polynomial.X_ne_zero ?_⟩
          calc
            shiftLaurentToPoly h * Polynomial.X ^ m * Polynomial.X =
                shiftLaurentToPoly f * (Polynomial.X * q) := hc
            _ = shiftLaurentToPoly f * q * Polynomial.X := by ring
    exact hpow_cancel k ⟨A, by rw [hpoly, mul_comm]⟩

private lemma dvd_of_shiftLaurentToPoly_dvd {f h : ℤ[T;T⁻¹]}
    (hdvd : shiftLaurentToPoly f ∣ shiftLaurentToPoly h) : f ∣ h :=
  (associated_toLaurent_shiftLaurentToPoly f).dvd_iff_dvd_left.1
    ((associated_toLaurent_shiftLaurentToPoly h).dvd_iff_dvd_right.1
      (map_dvd (Polynomial.toLaurent : Polynomial ℤ →+* ℤ[T;T⁻¹]) hdvd))

/-- Greatest common divisor of all $(n - k) \times (n - k)$ Wada minors at $t = T$, computed via
the UFD $\mathbb{Z}[X]$ and embedded back into $\mathbb{Z}[T; T^{-1}]$. -/
noncomputable def wadaMinorGcd (β : MarkovBraid) (k : ℕ) : ℤ[T;T⁻¹] :=
  let _ := Classical.decEq (Polynomial ℤ)
  let _ := UniqueFactorizationMonoid.toGCDMonoid (Polynomial ℤ)
  let n := β.predStrands + 1
  let M : _root_.Matrix (Fin n) (Fin n) ℤ[T;T⁻¹] :=
    (KnotTheory.wada n (isUnit_T (R := ℤ) 1).unit β.braid :
      _root_.Matrix (Fin n) (Fin n) ℤ[T;T⁻¹]) - 1
  if n ≤ k then 1
  else
    (Finset.univ.gcd fun p : (Fin (n - k) → Fin n) × (Fin (n - k) → Fin n) ↦
      shiftLaurentToPoly (M.submatrix p.1 p.2).det).toLaurent

private lemma wadaMinorGcd_dvd_of_mem {β : MarkovBraid} {k : ℕ} {x : ℤ[T;T⁻¹]}
    (hx : x ∈ wadaElementaryIdeal β (isUnit_T (R := ℤ) 1).unit k) :
    wadaMinorGcd β k ∣ x := by
  let _ := Classical.decEq (Polynomial ℤ)
  let _ := UniqueFactorizationMonoid.toGCDMonoid (Polynomial ℤ)
  dsimp only [wadaMinorGcd]
  split_ifs with hk
  · exact one_dvd x
  · rw [MarkovBraid.wadaElementaryIdeal_def,
      PaperLib.Matrix.elementaryIdeal_eq_span_det_submatrix] at hx
    refine Submodule.span_induction ?_ (dvd_zero _) (fun _ _ _ _ ha hb ↦ dvd_add ha hb)
      (fun a _ _ hb ↦ dvd_mul_of_dvd_right hb a) hx
    rintro _ ⟨rc, rfl⟩
    exact dvd_of_shiftLaurentToPoly_dvd <| by
      by_cases h0 : (((KnotTheory.wada (β.predStrands + 1) (isUnit_T (R := ℤ) 1).unit β.braid :
            _root_.Matrix (Fin (β.predStrands + 1)) (Fin (β.predStrands + 1)) ℤ[T;T⁻¹]) -
            1).submatrix
          rc.1 rc.2).det = 0
      · simp [h0, shiftLaurentToPoly_zero]
      · exact shiftLaurentToPoly_dvd_of_dvd
          (by
            intro hg0
            rw [Polynomial.toLaurent_eq_zero, Finset.gcd_eq_zero_iff] at hg0
            exact h0 ((shiftLaurentToPoly_eq_zero_iff _).1 (hg0 rc (Finset.mem_univ rc))))
          ((associated_toLaurent_shiftLaurentToPoly _).dvd_iff_dvd_right.1
            (map_dvd (Polynomial.toLaurent : Polynomial ℤ →+* ℤ[T;T⁻¹])
              (Finset.gcd_dvd (Finset.mem_univ rc))))

private lemma dvd_wadaMinorGcd_of_ideal_le {β γ : MarkovBraid} {k : ℕ}
    (hle : wadaElementaryIdeal β (isUnit_T (R := ℤ) 1).unit k ≤
      wadaElementaryIdeal γ (isUnit_T (R := ℤ) 1).unit k) :
    wadaMinorGcd γ k ∣ wadaMinorGcd β k := by
  let _ := Classical.decEq (Polynomial ℤ)
  let _ := UniqueFactorizationMonoid.toGCDMonoid (Polynomial ℤ)
  by_cases hk : γ.predStrands + 1 ≤ k
  · simp only [wadaMinorGcd, hk, ↓reduceIte]
    exact one_dvd _
  · by_cases hkβ : β.predStrands + 1 ≤ k
    · have htop : (⊤ : Ideal ℤ[T;T⁻¹]) ≤
          wadaElementaryIdeal γ (isUnit_T (R := ℤ) 1).unit k := by
        rwa [← wadaElementaryIdeal_of_le β (isUnit_T (R := ℤ) 1).unit (Nat.cast_le.2 hkβ)]
      have h1 : (1 : ℤ[T;T⁻¹]) ∈ wadaElementaryIdeal γ (isUnit_T (R := ℤ) 1).unit k :=
        htop Submodule.mem_top
      have hdvd := wadaMinorGcd_dvd_of_mem h1
      simpa only [wadaMinorGcd, hk, hkβ, ↓reduceIte] using hdvd
    · simp only [wadaMinorGcd, hk, hkβ, ↓reduceIte]
      refine map_dvd (Polynomial.toLaurent : Polynomial ℤ →+* ℤ[T;T⁻¹])
        (Finset.dvd_gcd fun rc _ ↦ ?_)
      have hmem : (((KnotTheory.wada (β.predStrands + 1) (isUnit_T (R := ℤ) 1).unit β.braid :
            _root_.Matrix (Fin (β.predStrands + 1)) (Fin (β.predStrands + 1)) ℤ[T;T⁻¹]) -
            1).submatrix
          rc.1 rc.2).det ∈ wadaElementaryIdeal β (isUnit_T (R := ℤ) 1).unit k := by
        rw [MarkovBraid.wadaElementaryIdeal_def,
          PaperLib.Matrix.elementaryIdeal_eq_span_det_submatrix]
        exact Ideal.subset_span ⟨rc, rfl⟩
      have hdvd := wadaMinorGcd_dvd_of_mem (hle hmem)
      simp only [wadaMinorGcd, hk, ↓reduceIte] at hdvd
      by_cases hg0 : (Finset.univ.gcd fun p :
            (Fin (γ.predStrands + 1 - k) → Fin (γ.predStrands + 1)) ×
            (Fin (γ.predStrands + 1 - k) → Fin (γ.predStrands + 1)) ↦
          shiftLaurentToPoly
            ((((KnotTheory.wada (γ.predStrands + 1) (isUnit_T (R := ℤ) 1).unit γ.braid :
                _root_.Matrix (Fin (γ.predStrands + 1)) (Fin (γ.predStrands + 1)) ℤ[T;T⁻¹]) -
                1).submatrix
              p.1 p.2).det)) = 0
      · rw [hg0, map_zero, zero_dvd_iff] at hdvd
        simp [hdvd, shiftLaurentToPoly_zero]
      · have hne : (Finset.univ.gcd fun p :
              (Fin (γ.predStrands + 1 - k) → Fin (γ.predStrands + 1)) ×
              (Fin (γ.predStrands + 1 - k) → Fin (γ.predStrands + 1)) ↦
            shiftLaurentToPoly
              ((((KnotTheory.wada (γ.predStrands + 1) (isUnit_T (R := ℤ) 1).unit γ.braid :
                  _root_.Matrix (Fin (γ.predStrands + 1)) (Fin (γ.predStrands + 1)) ℤ[T;T⁻¹]) -
                  1).submatrix
                p.1 p.2).det)).toLaurent ≠ 0 :=
          Polynomial.toLaurent_ne_zero.2 hg0
        have hdvd' := shiftLaurentToPoly_dvd_of_dvd hne hdvd
        have hgcd_coprime : ¬ Polynomial.X ∣
            (Finset.univ.gcd fun p :
                (Fin (γ.predStrands + 1 - k) → Fin (γ.predStrands + 1)) ×
                (Fin (γ.predStrands + 1 - k) → Fin (γ.predStrands + 1)) ↦
              shiftLaurentToPoly
                ((((KnotTheory.wada (γ.predStrands + 1) (isUnit_T (R := ℤ) 1).unit γ.braid :
                    _root_.Matrix (Fin (γ.predStrands + 1)) (Fin (γ.predStrands + 1)) ℤ[T;T⁻¹]) -
                    1).submatrix
                  p.1 p.2).det)) := by
          intro hX
          rw [Finset.dvd_gcd_iff] at hX
          rw [Finset.gcd_eq_zero_iff] at hg0
          push Not at hg0
          obtain ⟨p, _, hp⟩ := hg0
          exact not_X_dvd_shiftLaurentToPoly ((shiftLaurentToPoly_eq_zero_iff _).not.1 hp)
            (hX p (Finset.mem_univ p))
        have hm :
            shiftLaurentToPoly
                (Finset.univ.gcd fun p :
                    (Fin (γ.predStrands + 1 - k) → Fin (γ.predStrands + 1)) ×
                    (Fin (γ.predStrands + 1 - k) → Fin (γ.predStrands + 1)) ↦
                  shiftLaurentToPoly
                    ((((KnotTheory.wada (γ.predStrands + 1) (isUnit_T (R := ℤ) 1).unit γ.braid :
                        _root_.Matrix (Fin (γ.predStrands + 1))
                          (Fin (γ.predStrands + 1)) ℤ[T;T⁻¹]) -
                        1).submatrix
                      p.1 p.2).det)).toLaurent =
              Finset.univ.gcd fun p :
                  (Fin (γ.predStrands + 1 - k) → Fin (γ.predStrands + 1)) ×
                  (Fin (γ.predStrands + 1 - k) → Fin (γ.predStrands + 1)) ↦
                shiftLaurentToPoly
                  ((((KnotTheory.wada (γ.predStrands + 1) (isUnit_T (R := ℤ) 1).unit γ.braid :
                      _root_.Matrix (Fin (γ.predStrands + 1))
                        (Fin (γ.predStrands + 1)) ℤ[T;T⁻¹]) -
                      1).submatrix
                    p.1 p.2).det) := by
          rw [shiftLaurentToPoly, dite_eq_right hne]
          dsimp only
          set G : Polynomial ℤ := Finset.univ.gcd fun p :
              (Fin (γ.predStrands + 1 - k) → Fin (γ.predStrands + 1)) ×
              (Fin (γ.predStrands + 1 - k) → Fin (γ.predStrands + 1)) ↦
            shiftLaurentToPoly
              ((((KnotTheory.wada (γ.predStrands + 1) (isUnit_T (R := ℤ) 1).unit γ.braid :
                  _root_.Matrix (Fin (γ.predStrands + 1)) (Fin (γ.predStrands + 1)) ℤ[T;T⁻¹]) -
                  1).submatrix
                p.1 p.2).det)
          have hmin : (Polynomial.toLaurent G).coeff.support.min'
              (Finsupp.support_nonempty_iff.2 (AddMonoidAlgebra.coeff_inj.ne.2 hne)) = 0 := by
            refine le_antisymm ?_ ?_
            · refine Finset.min'_le _ 0 (Finsupp.mem_support_iff.2 ?_)
              have h0eq : (Polynomial.toLaurent G).coeff 0 = G.coeff 0 := by
                rw [Polynomial.toLaurent_apply]
                change (Finsupp.mapDomain (Nat.cast : ℕ → ℤ) G.coeff) 0 =
                  G.coeff 0
                rw [Finsupp.mapDomain_apply]
                simp only [Finsupp.single_apply, Nat.cast_eq_zero, Finsupp.sum_ite_eq',
                  Finsupp.mem_support_iff, ite_not]
                split_ifs with h0 <;> simp [h0]
              rw [h0eq]
              intro h0
              apply hgcd_coprime
              exact Polynomial.X_dvd_iff.2 h0
            · refine Finset.le_min' _ _ _ fun r hr ↦ ?_
              by_contra hlt
              rw [Finsupp.mem_support_iff, Polynomial.toLaurent_apply] at hr
              change (Finsupp.mapDomain (Nat.cast : ℕ → ℤ) G.coeff) r ≠ 0 at hr
              rw [Finsupp.mapDomain_apply] at hr
              simp only [Finsupp.single_apply, show ∀ a : ℕ, (a : ℤ) ≠ r from fun a ↦ by omega,
                ↓reduceIte, Finsupp.sum, Finset.sum_const_zero] at hr
              exact hr rfl
          rw [hmin, neg_zero, T_zero, mul_one, Polynomial.trunc_toLaurent]
        rwa [hm] at hdvd'

private lemma wadaMinorGcd_eq_zero_iff (β : MarkovBraid) (k : ℕ) :
    wadaMinorGcd β k = 0 ↔ wadaElementaryIdeal β (isUnit_T (R := ℤ) 1).unit k = ⊥ := by
  let _ := Classical.decEq (Polynomial ℤ)
  let _ := UniqueFactorizationMonoid.toGCDMonoid (Polynomial ℤ)
  constructor
  · intro h0
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have hdvd := wadaMinorGcd_dvd_of_mem hx
    rw [h0] at hdvd
    exact zero_dvd_iff.1 hdvd
  · intro hbot
    dsimp only [wadaMinorGcd]
    split_ifs with hk
    · exfalso
      rw [wadaElementaryIdeal_of_le β (isUnit_T (R := ℤ) 1).unit (by exact_mod_cast hk)] at hbot
      exact top_ne_bot hbot
    · rw [Polynomial.toLaurent_eq_zero, Finset.gcd_eq_zero_iff]
      intro rc _
      have hmem : (((KnotTheory.wada (β.predStrands + 1) (isUnit_T (R := ℤ) 1).unit β.braid :
            _root_.Matrix (Fin (β.predStrands + 1)) (Fin (β.predStrands + 1)) ℤ[T;T⁻¹]) -
            1).submatrix
          rc.1 rc.2).det ∈ wadaElementaryIdeal β (isUnit_T (R := ℤ) 1).unit k := by
        rw [MarkovBraid.wadaElementaryIdeal_def,
          PaperLib.Matrix.elementaryIdeal_eq_span_det_submatrix]
        exact Ideal.subset_span ⟨rc, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      simp [hmem, shiftLaurentToPoly_zero]

/-- **The normalized Wada polynomial** of `β : MarkovBraid` in $\mathbb{Z}[T; T^{-1}]$: the unique
canonically normalized generator (no negative exponents, nonzero constant term, positive leading
coefficient) of the greatest common divisor of all $(n - k) \times (n - k)$ minors at the first
nonzero Wada elementary ideal index $k = \mathrm{wadaPolyRank}(\beta)$. -/
noncomputable def wadaPolynomial (β : MarkovBraid) : ℤ[T;T⁻¹] :=
  canonicalNormalize (wadaMinorGcd β (wadaPolyRank β))

/-- Definitional formula for `PaperLib.MarkovBraid.wadaPolynomial`. -/
theorem wadaPolynomial_def (β : MarkovBraid) :
    wadaPolynomial β = canonicalNormalize (wadaMinorGcd β (wadaPolyRank β)) :=
  (rfl)

/-- `wadaPolynomial β` is always nonzero. -/
theorem wadaPolynomial_ne_zero (β : MarkovBraid) : wadaPolynomial β ≠ 0 := by
  intro h0
  rw [wadaPolynomial_def, canonicalNormalize_eq_zero_iff, wadaMinorGcd_eq_zero_iff] at h0
  exact wadaElementaryIdeal_wadaPolyRank_ne_bot β h0

/-- `wadaPolynomial β` is always canonically normalized in $\mathbb{Z}[T; T^{-1}]$. -/
theorem isNormalized_wadaPolynomial (β : MarkovBraid) : IsNormalized (wadaPolynomial β) := by
  refine isNormalized_canonicalNormalize fun h0 ↦ wadaPolynomial_ne_zero β ?_
  rw [wadaPolynomial_def, h0, canonicalNormalize_zero]

/-- The first nonzero Wada elementary ideal is contained in the principal ideal generated by
`wadaPolynomial β`. -/
theorem wadaElementaryIdeal_le_span_wadaPolynomial (β : MarkovBraid) :
    wadaElementaryIdeal β (isUnit_T (R := ℤ) 1).unit (wadaPolyRank β) ≤
      Ideal.span {wadaPolynomial β} := by
  intro x hx
  rw [Ideal.mem_span_singleton]
  exact (associated_canonicalNormalize (wadaMinorGcd β (wadaPolyRank β))).dvd_iff_dvd_left.2
    (wadaMinorGcd_dvd_of_mem hx)

/-- Uniqueness characterization: whenever the first nonzero Wada elementary ideal of `β` is
principal and generated by a canonically normalized polynomial `p : ℤ[T;T⁻¹]`, that generator
equals `wadaPolynomial β`. -/
theorem eq_wadaPolynomial_of_isNormalized_of_ideal_eq (β : MarkovBraid) {p : ℤ[T;T⁻¹]}
    (hp : IsNormalized p)
    (hid : Ideal.span {p} =
      wadaElementaryIdeal β (isUnit_T (R := ℤ) 1).unit (wadaPolyRank β)) :
    p = wadaPolynomial β := by
  have hdvd1 : wadaMinorGcd β (wadaPolyRank β) ∣ p :=
    wadaMinorGcd_dvd_of_mem (hid ▸ Ideal.mem_span_singleton_self p)
  have hdvd2 : p ∣ wadaMinorGcd β (wadaPolyRank β) := by
    let _ := Classical.decEq (Polynomial ℤ)
    let _ := UniqueFactorizationMonoid.toGCDMonoid (Polynomial ℤ)
    dsimp only [wadaMinorGcd]
    split_ifs with hk
    · have htop : (⊤ : Ideal ℤ[T;T⁻¹]) ≤ Ideal.span {p} := by
        rw [hid, wadaElementaryIdeal_of_le β (isUnit_T (R := ℤ) 1).unit (by exact_mod_cast hk)]
      exact Ideal.mem_span_singleton.1 (htop Submodule.mem_top)
    · refine (associated_toLaurent_shiftLaurentToPoly p).dvd_iff_dvd_left.1
        (map_dvd Polynomial.toLaurent (Finset.dvd_gcd fun q _ ↦
          shiftLaurentToPoly_dvd_of_dvd hp.ne_zero ?_))
      rw [← Ideal.mem_span_singleton, hid, MarkovBraid.wadaElementaryIdeal_def,
        PaperLib.Matrix.elementaryIdeal_eq_span_det_submatrix]
      exact Ideal.subset_span ⟨q, rfl⟩
  have hassoc : Associated (wadaMinorGcd β (wadaPolyRank β)) p :=
    associated_of_dvd_dvd hdvd1 hdvd2
  rw [wadaPolynomial_def, canonicalNormalize_eq_of_associated hassoc,
    canonicalNormalize_eq_self_of_isNormalized hp]

end MarkovBraid

/-- Markov-equivalent braids have the same Wada polynomial rank `wadaPolyRank`. -/
theorem MarkovEquiv.wadaPolyRank_eq {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    MarkovBraid.wadaPolyRank β = MarkovBraid.wadaPolyRank γ := by
  classical
  simp only [MarkovBraid.wadaPolyRank]
  exact Nat.find_congr' (fun {k} ↦ by rw [MarkovEquiv.wadaElementaryIdeal_eq h])

/-- **Markov invariance of the normalized Wada polynomial**: Markov-equivalent braids have
identical normalized Wada polynomials in $\mathbb{Z}[T; T^{-1}]$. -/
theorem MarkovEquiv.wadaPolynomial_eq {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    MarkovBraid.wadaPolynomial β = MarkovBraid.wadaPolynomial γ := by
  have hrank : MarkovBraid.wadaPolyRank β = MarkovBraid.wadaPolyRank γ :=
    MarkovEquiv.wadaPolyRank_eq h
  have hideal :
      MarkovBraid.wadaElementaryIdeal β (isUnit_T (R := ℤ) 1).unit
        (MarkovBraid.wadaPolyRank β) =
      MarkovBraid.wadaElementaryIdeal γ (isUnit_T (R := ℤ) 1).unit
        (MarkovBraid.wadaPolyRank β) :=
    MarkovEquiv.wadaElementaryIdeal_eq h _ _
  have hassoc : Associated (MarkovBraid.wadaMinorGcd β (MarkovBraid.wadaPolyRank β))
      (MarkovBraid.wadaMinorGcd γ (MarkovBraid.wadaPolyRank γ)) := by
    rw [← hrank]
    exact associated_of_dvd_dvd
      (MarkovBraid.dvd_wadaMinorGcd_of_ideal_le (le_of_eq hideal.symm))
      (MarkovBraid.dvd_wadaMinorGcd_of_ideal_le (le_of_eq hideal))
  rw [MarkovBraid.wadaPolynomial_def, MarkovBraid.wadaPolynomial_def,
    PaperLib.LaurentPolynomial.canonicalNormalize_eq_of_associated hassoc]

namespace MarkovQuotient

open PaperLib.MarkovBraid (toMarkovQuotient)

/-- The Wada polynomial rank descended to Markov equivalence classes `MarkovQuotient`. -/
noncomputable def wadaPolyRank (q : MarkovQuotient) : ℕ :=
  Quotient.liftOn q MarkovBraid.wadaPolyRank fun _ _ h ↦ MarkovEquiv.wadaPolyRank_eq h

/-- Evaluating `MarkovQuotient.wadaPolyRank` on `toMarkovQuotient β` recovers
`MarkovBraid.wadaPolyRank`. -/
@[simp, grind =]
theorem wadaPolyRank_toMarkovQuotient (β : MarkovBraid) :
    wadaPolyRank (toMarkovQuotient β) = MarkovBraid.wadaPolyRank β :=
  (rfl)

/-- The normalized Wada polynomial descended to Markov equivalence classes `MarkovQuotient`. -/
noncomputable def wadaPolynomial (q : MarkovQuotient) : ℤ[T;T⁻¹] :=
  Quotient.liftOn q MarkovBraid.wadaPolynomial fun _ _ h ↦ MarkovEquiv.wadaPolynomial_eq h

/-- Evaluating `MarkovQuotient.wadaPolynomial` on `toMarkovQuotient β` recovers
`MarkovBraid.wadaPolynomial`. -/
@[simp, grind =]
theorem wadaPolynomial_toMarkovQuotient (β : MarkovBraid) :
    wadaPolynomial (toMarkovQuotient β) = MarkovBraid.wadaPolynomial β :=
  (rfl)

end MarkovQuotient

/-! ### 4. Open Specialization Conjecture -/

namespace KnotTheory

/-- **Wada–Alexander Specialization Conjecture** (V.~Shpilrain, *Knot invariants from
representations of braids by automorphisms of a free group*, 2025, Conjecture 1; attributed
there to results of M.~Wada, *Topology* **31** (1992), 399–406 and M.~Sakuma, *Proc. Japan Acad.
Ser. A* **67** (1991), 176–177): for every closed braid presentation `β : MarkovBraid`, the
normalized Wada polynomial `MarkovBraid.wadaPolynomial β` agrees with the canonical normalization
of the Burau–Alexander invariant specialized at $t = -1$ (as a constant polynomial in
$\mathbb{Z}[T; T^{-1}]$). -/
def WadaAlexanderSpecializationConjecture : Prop :=
  ∀ β : MarkovBraid,
    MarkovBraid.wadaPolynomial β =
      PaperLib.LaurentPolynomial.canonicalNormalize
        (Int.castRingHom ℤ[T;T⁻¹] (β.burauAlexander (-1 : ℤˣ)))

/-- Definitional characterization of
`PaperLib.KnotTheory.WadaAlexanderSpecializationConjecture`. -/
theorem wadaAlexanderSpecializationConjecture_iff :
    WadaAlexanderSpecializationConjecture ↔
      ∀ β : MarkovBraid,
        MarkovBraid.wadaPolynomial β =
          PaperLib.LaurentPolynomial.canonicalNormalize
            (Int.castRingHom ℤ[T;T⁻¹] (β.burauAlexander (-1 : ℤˣ))) :=
  Iff.rfl

end KnotTheory

end PaperLib
