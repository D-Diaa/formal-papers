/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import PaperLib.KnotTheory.SeifertMatrix.IntersectionForm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.KnotTheory.TristramLevine.Nullity
import TauCeti.KnotTheory.TristramLevine.Enlargement

/-!
# Symplectic-Radical Intersection Forms and Free-Group Abelianization

This module develops the canonical rank-`2g` skew-symmetric intersection matrix
`sympRadIntersection g k = Matrix.symplecticBlockDiag g ℤ ⊕ 0_k` on `Fin (2 * g + k)`, its
alternating and rational-rank properties, free-group abelianization matrices `freeGroupAbMatrix`,
and unimodular integral congruence theorems for skew-symmetric one-row/one-column borderings
`borderSkew Ω a`:
- When `a` lies in the column space of `Ω` (`a = Ω *ᵥ w`), `borderSkew Ω a` is unimodularly
  congruent over `ℤ` to `sympRadIntersection g (k + 1)` (corresponding to boundary-parallel plumbing
  `(g, b) ↦ (g, b + 1)`).
- When `a` pairs to `1` with a primitive radical vector `u` (`Ω *ᵥ u = 0`, `u ⬝ᵥ a = 1`),
  `borderSkew Ω a` is unimodularly congruent over `ℤ` to `sympRadIntersection (g + 1) k`
  (corresponding to distinct-boundary plumbing `(g, b) ↦ (g + 1, b - 1)`).

## Main definitions

- `PaperLib.LowDimTopology.Contact.freeGroupAb`: abelianization homomorphism
  `FreeGroup (Fin r) →* Multiplicative (Fin r → ℤ)`.
- `PaperLib.LowDimTopology.Contact.freeGroupAbMatrix`: induced `ℤ`-linear homology matrix of a
  free-group endomorphism.
- `PaperLib.LowDimTopology.Contact.sympRadIntersection`: canonical rank-`2g` alternating
  intersection matrix `Matrix.symplecticBlockDiag g ℤ ⊕ 0_k` on `Fin (2 * g + k)`.
- `PaperLib.LowDimTopology.Contact.borderSkew`: skew-symmetric bordering of an `r × r` matrix `Ω`
  by a column vector `a` and row vector `-a`.

## Main results

- `PaperLib.LowDimTopology.Contact.freeGroupAb_hom_apply`,
  `PaperLib.LowDimTopology.Contact.freeGroupAbMatrix_comp`,
  `PaperLib.LowDimTopology.Contact.freeGroupAbMatrix_reindex`: functoriality and reindexing for
  `freeGroupAbMatrix`.
- `PaperLib.LowDimTopology.Contact.rank_sympRadIntersection_rat`: the rational rank of
  `sympRadIntersection g k` is `2 * g`.
- `PaperLib.LowDimTopology.Contact.exists_congr_sympRadIntersection_sameBoundary`: unimodular
  congruence from `borderSkew Ω (Ω *ᵥ w)` to `sympRadIntersection g (k + 1)`.
- `PaperLib.LowDimTopology.Contact.exists_congr_sympRadIntersection_distinctBoundary`: unimodular
  congruence from `borderSkew Ω a` to `sympRadIntersection (g + 1) k` when `a` pairs to `1` with
  a radical vector `u`.

## References

- E. Giroux, *Géométrie de contact: de la dimension trois vers les dimensions supérieures*, in
  *Proceedings of the International Congress of Mathematicians, Vol. II (Beijing, 2002)*, Higher
  Education Press, 2002, pp. 405–414, `arXiv:math/0305129`, `doi:10.48550/arxiv.math/0305129`.
- J. B. Etnyre, *Lectures on open book decompositions and contact structures*, in *Floer Homology,
  Gauge Theory, and Low-Dimensional Topology*, Clay Math. Proc., vol. 5, Amer. Math. Soc., 2006,
  pp. 103–141, `arXiv:math/0409402`, `doi:10.48550/arxiv.math/0409402`.
- N. Bourbaki, *Algebra II: Chapters 4–7*, Elements of Mathematics, Springer-Verlag, Berlin, 1990
  (alternating bilinear forms over a principal ideal domain), `doi:10.1007/978-3-642-00428-5`.
-/

namespace PaperLib.LowDimTopology.Contact

open scoped Matrix
open Matrix

public section

/-- Abelianization homomorphism `FreeGroup (Fin r) →* Multiplicative (Fin r → ℤ)` computing
the signed homology coordinates of a loop in `H₁(Σ; ℤ) ≅ ℤ^r`. -/
@[expose] def freeGroupAb (r : ℕ) : FreeGroup (Fin r) →* Multiplicative (Fin r → ℤ) :=
  FreeGroup.lift fun i ↦ Multiplicative.ofAdd (Pi.single i (1 : ℤ))

/-- Evaluation of `freeGroupAb` on a generator `FreeGroup.of i`. -/
@[simp] theorem freeGroupAb_of (r : ℕ) (i : Fin r) :
    Multiplicative.toAdd (freeGroupAb r (FreeGroup.of i)) = Pi.single i (1 : ℤ) := by
  simp [freeGroupAb]

/-- Naturality of `freeGroupAb` under generator inclusion `Fin.castSucc : Fin r → Fin (r + 1)`. -/
theorem freeGroupAb_map_castSucc (r : ℕ) (w : FreeGroup (Fin r)) (i : Fin r) :
    Multiplicative.toAdd (freeGroupAb (r + 1) (FreeGroup.map Fin.castSucc w)) i.castSucc =
      Multiplicative.toAdd (freeGroupAb r w) i := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of a =>
    simp only [FreeGroup.map.of, freeGroupAb_of]
    by_cases h : a = i
    · subst h; simp
    · have h' : a.castSucc ≠ i.castSucc := fun hc ↦ h (Fin.castSucc_injective r hc)
      simp [Pi.single_eq_of_ne' h, Pi.single_eq_of_ne' h']
  | inv_of a =>
    simp only [map_inv, FreeGroup.map.of, toAdd_inv, Pi.neg_apply, freeGroupAb_of]
    by_cases h : a = i
    · subst h; simp
    · have h' : a.castSucc ≠ i.castSucc := fun hc ↦ h (Fin.castSucc_injective r hc)
      simp [Pi.single_eq_of_ne' h, Pi.single_eq_of_ne' h']
  | mul x y ihx ihy =>
    simp only [map_mul, toAdd_mul, Pi.add_apply, ihx, ihy]

/-- The last coordinate of `freeGroupAb (r + 1)` vanishes on words embedded via `Fin.castSucc`. -/
@[simp] theorem freeGroupAb_map_castSucc_last (r : ℕ) (w : FreeGroup (Fin r)) :
    Multiplicative.toAdd (freeGroupAb (r + 1) (FreeGroup.map Fin.castSucc w)) (Fin.last r) = 0 := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of a => simp [Fin.castSucc_ne_last]
  | inv_of a => simp [Fin.castSucc_ne_last]
  | mul x y ihx ihy => simp [ihx, ihy]

/-- Induced `ℤ`-linear homology matrix of a free-group endomorphism `φ`, whose `j`-th column is the
abelianization of `φ (FreeGroup.of j)`. -/
@[expose] def freeGroupAbMatrix {r : ℕ} (φ : FreeGroup (Fin r) →* FreeGroup (Fin r)) :
    Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j ↦ Multiplicative.toAdd (freeGroupAb r (φ (FreeGroup.of j))) i

/-- Entrywise evaluation of `freeGroupAbMatrix`. -/
@[simp] theorem freeGroupAbMatrix_apply {r : ℕ} (φ : FreeGroup (Fin r) →* FreeGroup (Fin r))
    (i j : Fin r) :
    freeGroupAbMatrix φ i j = Multiplicative.toAdd (freeGroupAb r (φ (FreeGroup.of j))) i := rfl

/-- Action of `freeGroupAbMatrix φ` on abelianized words:
`[φ w] = (freeGroupAbMatrix φ) *ᵥ [w]`. -/
theorem freeGroupAb_hom_apply {r : ℕ} (φ : FreeGroup (Fin r) →* FreeGroup (Fin r))
    (w : FreeGroup (Fin r)) :
    Multiplicative.toAdd (freeGroupAb r (φ w)) =
      freeGroupAbMatrix φ *ᵥ Multiplicative.toAdd (freeGroupAb r w) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of a =>
    ext i
    simp [Matrix.mulVec, dotProduct, freeGroupAbMatrix_apply, Pi.single_apply]
  | inv_of a =>
    ext i
    simp [Matrix.mulVec, dotProduct, freeGroupAbMatrix_apply, Pi.single_apply]
  | mul x y ihx ihy =>
    simp [map_mul, toAdd_mul, ihx, ihy, Matrix.mulVec_add]

/-- Functoriality of `freeGroupAbMatrix` under composition of endomorphisms. -/
theorem freeGroupAbMatrix_comp {r : ℕ}
    (ψ φ : FreeGroup (Fin r) →* FreeGroup (Fin r)) :
    freeGroupAbMatrix (ψ.comp φ) = freeGroupAbMatrix ψ * freeGroupAbMatrix φ := by
  ext i j
  have h1 := congrFun (freeGroupAb_hom_apply ψ (φ (FreeGroup.of j))) i
  simpa [freeGroupAbMatrix_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h1

/-- Identity law for `freeGroupAbMatrix`. -/
@[simp] theorem freeGroupAbMatrix_id (r : ℕ) :
    freeGroupAbMatrix (MonoidHom.id (FreeGroup (Fin r))) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h, Pi.single_eq_of_ne h]

/-- Transport of `freeGroupAbMatrix` under a reindexing equivalence `Fin r ≃ Fin r'`. -/
theorem freeGroupAbMatrix_reindex {r r' : ℕ} (e : Fin r ≃ Fin r')
    (φ : FreeGroup (Fin r) →* FreeGroup (Fin r)) :
    freeGroupAbMatrix
        (((FreeGroup.freeGroupCongr e).toMonoidHom.comp φ).comp
          (FreeGroup.freeGroupCongr e.symm).toMonoidHom) =
      (freeGroupAbMatrix φ).submatrix e.symm e.symm := by
  ext i j
  have hmap : ∀ (w : FreeGroup (Fin r)) (k : Fin r'),
      Multiplicative.toAdd (freeGroupAb r' (FreeGroup.freeGroupCongr e w)) k =
        Multiplicative.toAdd (freeGroupAb r w) (e.symm k) := by
    intro w k
    induction w using FreeGroup.induction_on with
    | one => simp
    | of a =>
      simp only [FreeGroup.freeGroupCongr_apply, FreeGroup.map.of, freeGroupAb_of]
      by_cases hk : a = e.symm k
      · subst hk; simp
      · have hk' : e a ≠ k := fun h ↦ hk (e.symm_apply_eq.mpr h.symm).symm
        simp [Pi.single_eq_of_ne' hk, Pi.single_eq_of_ne' hk']
    | inv_of a =>
      simp only [map_inv, FreeGroup.freeGroupCongr_apply, FreeGroup.map.of, toAdd_inv, Pi.neg_apply,
        freeGroupAb_of]
      by_cases hk : a = e.symm k
      · subst hk; simp
      · have hk' : e a ≠ k := fun h ↦ hk (e.symm_apply_eq.mpr h.symm).symm
        simp [Pi.single_eq_of_ne' hk, Pi.single_eq_of_ne' hk']
    | mul x y ihx ihy =>
      simp only [FreeGroup.freeGroupCongr_apply] at ihx ihy ⊢
      simp [map_mul, toAdd_mul, ihx, ihy]
  simp only [freeGroupAbMatrix_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    FreeGroup.freeGroupCongr_apply, FreeGroup.map.of, Matrix.submatrix_apply]
  exact hmap (φ (FreeGroup.of (e.symm j))) i

/-- Canonical rank-`2g` skew-symmetric intersection matrix `Matrix.symplecticBlockDiag g ℤ ⊕ 0_k`
on `Fin (2 * g + k)`, modeling the algebraic intersection pairing on `H₁(Σ_{g, k+1}; ℤ)`. -/
@[expose] def sympRadIntersection (g k : ℕ) : Matrix (Fin (2 * g + k)) (Fin (2 * g + k)) ℤ :=
  (Matrix.fromBlocks (Matrix.symplecticBlockDiag g ℤ) 0 0
    (0 : Matrix (Fin k) (Fin k) ℤ)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

private theorem finSumFinEquiv_symm_eq_inl {m n : ℕ} {x : Fin (m + n)} (hx : x.1 < m) :
    (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)).symm x = Sum.inl ⟨x.1, hx⟩ := by
  refine (Equiv.symm_apply_eq _).mpr ?_
  ext; rfl

private theorem finSumFinEquiv_symm_eq_inr {m n : ℕ} {x : Fin (m + n)} (hx : m ≤ x.1) :
    (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)).symm x = Sum.inr ⟨x.1 - m, by omega⟩ := by
  refine (Equiv.symm_apply_eq _).mpr ?_
  ext; simp; omega

/-- Entrywise characterization of `sympRadIntersection g k`. -/
theorem sympRadIntersection_apply (g k : ℕ) (i j : Fin (2 * g + k)) :
    sympRadIntersection g k i j =
      if hi : i.1 < 2 * g then
        if hj : j.1 < 2 * g then Matrix.symplecticBlockDiag g ℤ ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else 0 := by
  simp only [sympRadIntersection, Matrix.submatrix_apply]
  split_ifs with hi hj
  · rw [finSumFinEquiv_symm_eq_inl hi, finSumFinEquiv_symm_eq_inl hj]; rfl
  · have hj' : 2 * g ≤ j.1 := Nat.le_of_not_lt hj
    rw [finSumFinEquiv_symm_eq_inl hi, finSumFinEquiv_symm_eq_inr hj']; rfl
  · have hi' : 2 * g ≤ i.1 := Nat.le_of_not_lt hi
    by_cases hj : j.1 < 2 * g
    · rw [finSumFinEquiv_symm_eq_inr hi', finSumFinEquiv_symm_eq_inl hj]; rfl
    · rw [finSumFinEquiv_symm_eq_inr hi', finSumFinEquiv_symm_eq_inr (Nat.le_of_not_lt hj)]; rfl

/-- When `k = 0`, `sympRadIntersection g 0` matches `Matrix.symplecticBlockDiag g ℤ`. -/
theorem sympRadIntersection_zero_right (g : ℕ) :
    sympRadIntersection g 0 =
      (Matrix.symplecticBlockDiag g ℤ).submatrix (finCongr (Nat.add_zero (2 * g)))
        (finCongr (Nat.add_zero (2 * g))) := by
  ext i j
  rw [sympRadIntersection_apply]
  split_ifs with hi hj
  · rfl
  · exfalso; exact hj (by omega)
  · exfalso; exact hi (by omega)

/-- On genus-`0` planar surfaces, `sympRadIntersection 0 k` vanishes identically. -/
@[simp] theorem sympRadIntersection_zero_left (k : ℕ) :
    sympRadIntersection 0 k = 0 := by
  ext i j
  rw [sympRadIntersection_apply]
  split_ifs <;> first | exfalso; omega | simp

/-- Every `sympRadIntersection g k` is alternating. -/
theorem isAlternating_sympRadIntersection (g k : ℕ) :
    (sympRadIntersection g k).IsAlternating := by
  have halt := Matrix.isAlternating_iff.mp (Matrix.isAlternating_symplecticBlockDiag g ℤ)
  have hblk : (Matrix.fromBlocks (Matrix.symplecticBlockDiag g ℤ) 0 0
      (0 : Matrix (Fin k) (Fin k) ℤ)).IsAlternating := by
    rw [Matrix.isAlternating_iff]
    refine ⟨?_, ?_⟩
    · ext (i | i) (j | j)
      · have h := congrFun (congrFun halt.1 i) j
        simpa using h
      · simp
      · simp
      · simp
    · intro x
      cases x with
      | inl a => exact halt.2 a
      | inr b => simp
  exact hblk.submatrix finSumFinEquiv.symm

/-- The rational matrix rank of `sympRadIntersection g k` is `2 * g`. -/
theorem rank_sympRadIntersection_rat (g k : ℕ) :
    ((sympRadIntersection g k).map (Int.castRingHom ℚ)).rank = 2 * g := by
  let f := Int.castRingHom ℚ
  have hblk_map : (sympRadIntersection g k).map f =
      (Matrix.fromBlocks (Matrix.symplecticBlockDiag g ℚ) 0 0
        (0 : Matrix (Fin k) (Fin k) ℚ)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j
    simp only [Matrix.map_apply, sympRadIntersection, Matrix.submatrix_apply]
    cases finSumFinEquiv.symm i with
    | inl i₁ =>
      cases finSumFinEquiv.symm j with
      | inl j₁ => simp [f, Matrix.symplecticBlockDiag_apply]
      | inr j₂ => simp [f]
    | inr i₂ =>
      cases finSumFinEquiv.symm j with
      | inl j₁ => simp [f]
      | inr j₂ => simp [f]
  have hdet_symp : (Matrix.symplecticBlockDiag g ℚ).det = 1 := by
    have hpf := (Matrix.isAlternating_symplecticBlockDiag g ℚ).pfaffian_sq_eq_det
    rw [Matrix.pfaffian_symplecticBlockDiag] at hpf
    simp [← hpf]
  have hnull_symp : (Matrix.symplecticBlockDiag g ℚ).nullity = 0 :=
    (Matrix.nullity_eq_zero_iff_det_ne_zero _).mpr (by rw [hdet_symp]; exact one_ne_zero)
  have hnull_blk :
      (Matrix.fromBlocks (Matrix.symplecticBlockDiag g ℚ) 0 0
        (0 : Matrix (Fin k) (Fin k) ℚ)).nullity = k := by
    rw [Matrix.nullity_fromBlocks_zero, hnull_symp, Matrix.nullity_zero, Fintype.card_fin,
      zero_add]
  have hrank_blk :
      (Matrix.fromBlocks (Matrix.symplecticBlockDiag g ℚ) 0 0
        (0 : Matrix (Fin k) (Fin k) ℚ)).rank = 2 * g := by
    have h := Matrix.rank_add_nullity
      (Matrix.fromBlocks (Matrix.symplecticBlockDiag g ℚ) 0 0 (0 : Matrix (Fin k) (Fin k) ℚ))
    rw [hnull_blk, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
    omega
  rw [hblk_map, Matrix.rank_submatrix]
  exact hrank_blk

private theorem fin_castAdd_one {r : ℕ} (i : Fin r) : Fin.castAdd 1 i = i.castSucc := rfl

private theorem fin_natAdd_zero {r : ℕ} : Fin.natAdd r (0 : Fin 1) = Fin.last r := rfl

/-- Skew-symmetric bordering `[[Ω, a], [-aᵀ, 0]]` of an `r × r` matrix `Ω` by a vector `a`. -/
@[expose] def borderSkew {r : ℕ} (Ω : Matrix (Fin r) (Fin r) ℤ) (a : Fin r → ℤ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases 0 (fun j' ↦ -a j') j)
      (fun i' ↦ Fin.lastCases (a i') (fun j' ↦ Ω i' j') j)
      i

/-- Block-matrix presentation of `borderSkew Ω a` under `finSumFinEquiv`. -/
theorem borderSkew_fromBlocks {r : ℕ} (Ω : Matrix (Fin r) (Fin r) ℤ) (a : Fin r → ℤ) :
    (borderSkew Ω a).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks Ω (Matrix.of fun i _ ↦ a i) (Matrix.of fun _ j ↦ -a j) 0 := by
  ext (i | i) (j | j)
  · simp [borderSkew, fin_castAdd_one]
  · fin_cases j; simp [borderSkew, fin_castAdd_one, fin_natAdd_zero]
  · fin_cases i; simp [borderSkew, fin_castAdd_one, fin_natAdd_zero]
  · fin_cases i; fin_cases j; simp [borderSkew, fin_natAdd_zero]

/-- Entrywise characterization of `borderSkew Ω a`. -/
theorem borderSkew_apply {r : ℕ} (Ω : Matrix (Fin r) (Fin r) ℤ) (a : Fin r → ℤ)
    (i j : Fin (r + 1)) :
    borderSkew Ω a i j =
      if hi : i.1 < r then
        if hj : j.1 < r then Ω ⟨i.1, hi⟩ ⟨j.1, hj⟩ else a ⟨i.1, hi⟩
      else
        if hj : j.1 < r then -a ⟨j.1, hj⟩ else 0 := by
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
    simp [borderSkew]

/-- Upper-left entry of `borderSkew Ω a`. -/
@[simp] theorem borderSkew_castSucc_castSucc {r : ℕ} (Ω : Matrix (Fin r) (Fin r) ℤ)
    (a : Fin r → ℤ) (i j : Fin r) :
    borderSkew Ω a i.castSucc j.castSucc = Ω i j := by
  simp [borderSkew]

/-- Upper-right entry of `borderSkew Ω a`. -/
@[simp] theorem borderSkew_castSucc_last {r : ℕ} (Ω : Matrix (Fin r) (Fin r) ℤ)
    (a : Fin r → ℤ) (i : Fin r) :
    borderSkew Ω a i.castSucc (Fin.last r) = a i := by
  simp [borderSkew]

/-- Lower-left entry of `borderSkew Ω a`. -/
@[simp] theorem borderSkew_last_castSucc {r : ℕ} (Ω : Matrix (Fin r) (Fin r) ℤ)
    (a : Fin r → ℤ) (j : Fin r) :
    borderSkew Ω a (Fin.last r) j.castSucc = -a j := by
  simp [borderSkew]

/-- Bottom-right entry of `borderSkew Ω a`. -/
@[simp] theorem borderSkew_last_last {r : ℕ} (Ω : Matrix (Fin r) (Fin r) ℤ) (a : Fin r → ℤ) :
    borderSkew Ω a (Fin.last r) (Fin.last r) = 0 := by
  simp [borderSkew]

/-- Equivariance of `borderSkew` under block-diagonal congruence `diag(P, 1)`. -/
theorem borderSkew_congr {r : ℕ} (P Ω : Matrix (Fin r) (Fin r) ℤ) (a : Fin r → ℤ) :
    let P_ext : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
      (Matrix.fromBlocks P 0 0 (1 : Matrix (Fin 1) (Fin 1) ℤ)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm
    P_ext * borderSkew Ω a * P_extᵀ = borderSkew (P * Ω * Pᵀ) (P *ᵥ a) := by
  intro P_ext
  have hPsub : P_ext.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks P 0 0 (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
    ext (x | x) (y | y) <;> simp [P_ext]
  have hsub : (P_ext * borderSkew Ω a * P_extᵀ).submatrix finSumFinEquiv finSumFinEquiv =
      (borderSkew (P * Ω * Pᵀ) (P *ᵥ a)).submatrix finSumFinEquiv finSumFinEquiv := by
    have htr : P_extᵀ.submatrix finSumFinEquiv finSumFinEquiv =
        (P_ext.submatrix finSumFinEquiv finSumFinEquiv)ᵀ := rfl
    rw [Matrix.submatrix_mul (he₂ := finSumFinEquiv.bijective),
      Matrix.submatrix_mul (he₂ := finSumFinEquiv.bijective),
      htr, hPsub, borderSkew_fromBlocks, borderSkew_fromBlocks, Matrix.fromBlocks_transpose,
      Matrix.transpose_one, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    have h1 : P * (Matrix.of fun i _ ↦ a i) = Matrix.of fun i (_ : Fin 1) ↦ (P *ᵥ a) i := by
      ext i j; fin_cases j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have h2 : (Matrix.of fun (_ : Fin 1) j ↦ -a j) * Pᵀ =
        Matrix.of fun _ j ↦ -(P *ᵥ a) j := by
      ext i j; fin_cases i
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
        Matrix.mulVec, dotProduct]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    simp [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, h1, h2]
  ext i j
  have hi := finSumFinEquiv.apply_symm_apply i
  have hj := finSumFinEquiv.apply_symm_apply j
  have h := congrFun (congrFun hsub (finSumFinEquiv.symm i)) (finSumFinEquiv.symm j)
  simpa [Matrix.submatrix_apply, hi, hj] using h

/-- Shear congruence shifting the border vector `a` by `-Ω *ᵥ w` for any alternating `Ω`. -/
theorem borderSkew_kill {r : ℕ} {Ω : Matrix (Fin r) (Fin r) ℤ}
    (hΩ_alt : Ω.IsAlternating) (w a : Fin r → ℤ) :
    ∃ Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ,
      Q.det = 1 ∧ Q * borderSkew Ω a * Qᵀ = borderSkew Ω (a - Ω *ᵥ w) := by
  have hΩ_skew : ∀ x y, Ω x y = -Ω y x :=
    fun x y ↦ congrFun (congrFun (Matrix.isAlternating_iff.mp hΩ_alt).1 y) x
  let Q₁ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
    Matrix.of fun i j ↦
      Fin.lastCases (Fin.lastCases 1 (fun j' ↦ -w j') j)
        (fun i' ↦ Fin.lastCases 0 (fun j' ↦ (1 : Matrix (Fin r) (Fin r) ℤ) i' j') j) i
  have hQ₁_sub : Q₁.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℤ) 0 (Matrix.of fun _ j ↦ -w j) 1 := by
    ext (i | i) (j | j)
    · simp [Q₁, fin_castAdd_one]
    · fin_cases j; simp [Q₁, fin_castAdd_one, fin_natAdd_zero]
    · fin_cases i; simp [Q₁, fin_castAdd_one, fin_natAdd_zero]
    · fin_cases i; fin_cases j; simp [Q₁, fin_natAdd_zero]
  have hQ₁_det : Q₁.det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv Q₁, hQ₁_sub,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  refine ⟨Q₁, hQ₁_det, ?_⟩
  have hquad0 : (∑ x : Fin r, w x * (Ω *ᵥ w) x) = 0 := by
    have hskew : (∑ x : Fin r, ∑ y : Fin r, w x * Ω x y * w y) =
        -(∑ x : Fin r, ∑ y : Fin r, w x * Ω x y * w y) := by
      conv_lhs => rw [Finset.sum_comm]; arg 2; ext y; arg 2; ext x; rw [hΩ_skew x y]
      simp only [Finset.sum_neg_distrib, mul_neg, neg_mul]
      congr 1; refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
    have : (∑ x : Fin r, ∑ y : Fin r, w x * Ω x y * w y) = 0 := by omega
    simpa [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using this
  have hrow_last : ∀ x : Fin (r + 1),
      (∑ y : Fin (r + 1), Q₁ (Fin.last r) y * borderSkew Ω a y x) =
        Fin.lastCases (-(w ⬝ᵥ a)) (fun j' ↦ -a j' + (Ω *ᵥ w) j') x := by
    intro x
    rw [Fin.sum_univ_castSucc]
    simp only [Q₁, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, one_mul]
    refine Fin.lastCases ?_ (fun j' ↦ ?_) x
    · simp only [borderSkew, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
        add_zero, dotProduct, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    · simp only [borderSkew, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
        Matrix.mulVec, dotProduct]
      have h : (∑ y : Fin r, -w y * Ω y j') = ∑ y : Fin r, Ω j' y * w y :=
        Finset.sum_congr rfl fun y _ ↦ by rw [hΩ_skew y j']; ring
      linarith
  have hrow_cast : ∀ (i' : Fin r) (x : Fin (r + 1)),
      (∑ y : Fin (r + 1), Q₁ i'.castSucc y * borderSkew Ω a y x) =
        borderSkew Ω a i'.castSucc x := by
    intro i' x
    rw [Fin.sum_univ_castSucc]
    simp only [Q₁, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, zero_mul, add_zero]
    rw [Finset.sum_eq_single i' (fun y _ hy ↦ by simp [Matrix.one_apply_ne hy.symm]) (by simp)]
    simp
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp_rw [hrow_last]
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Q₁, Matrix.of_apply, mul_one,
      borderSkew]
    have hsum : (∑ x : Fin r, (-a x + (Ω *ᵥ w) x) * -w x) =
        w ⬝ᵥ a - ∑ x : Fin r, w x * (Ω *ᵥ w) x := by
      simp only [dotProduct, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum, hquad0, sub_zero]; ring
  · simp_rw [hrow_last]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Q₁, Matrix.of_apply, mul_zero, add_zero]
    rw [Finset.sum_eq_single j' (fun x _ hx ↦ by simp [Matrix.one_apply_ne hx.symm]) (by simp)]
    simp [borderSkew]; ring
  · simp_rw [hrow_cast]
    simp only [Q₁, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, mul_one,
      borderSkew, Pi.sub_apply, Matrix.mulVec, dotProduct]
    have hsum : (∑ x : Fin r, Ω i' x * -w x) = -(∑ x : Fin r, Ω i' x * w x) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    linarith
  · simp_rw [hrow_cast]
    simp only [Q₁, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, add_zero]
    rw [Finset.sum_eq_single j' (fun x _ hx ↦ by simp [Matrix.one_apply_ne hx.symm]) (by simp)]
    simp [borderSkew]

private theorem exists_unimodular_mulVec_eq_single_zero_aux :
    ∀ (m : ℕ) (v u : Fin (m + 1) → ℤ), u ⬝ᵥ v = 1 →
      ∃ R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
        IsUnit R.det ∧ R *ᵥ v = Pi.single 0 1
  | 0, v, u, huv => by
    have huv0 : u 0 * v 0 = 1 := by simpa [dotProduct] using huv
    have hv : v 0 = 1 ∨ v 0 = -1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp huv0 with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
    refine ⟨Matrix.of ![![v 0]], ?_, ?_⟩
    · rw [Matrix.det_fin_one]
      rcases hv with h | h <;> simp [h]
    · ext i; fin_cases i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      rcases hv with h | h <;> simp [h]
  | m + 1, v, u, huv => by
    let x := v (Fin.last m).castSucc
    let y := v (Fin.last (m + 1))
    let B₂ : Matrix (Fin 2) (Fin 2) ℤ :=
      if hxy : x = 0 ∧ y = 0 then 1
      else
        let d : ℤ := (Int.gcd x y : ℤ)
        Matrix.of ![![Int.gcdA x y, Int.gcdB x y], ![-(y / d), x / d]]
    have hB₂_det : B₂.det = 1 := by
      by_cases hxy : x = 0 ∧ y = 0
      · simp [B₂, hxy]
      · simp only [B₂, hxy, ↓reduceDIte, Matrix.det_fin_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        let d : ℤ := (Int.gcd x y : ℤ)
        have hd0 : d ≠ 0 := fun hd ↦ hxy (Int.gcd_eq_zero_iff.mp (by omega))
        have hbez : d = x * Int.gcdA x y + y * Int.gcdB x y := Int.gcd_eq_gcd_ab x y
        have hdx : d * (x / d) = x := Int.mul_ediv_cancel' (Int.gcd_dvd_left x y)
        have hdy : d * (y / d) = y := Int.mul_ediv_cancel' (Int.gcd_dvd_right x y)
        exact mul_left_cancel₀ hd0 (by
          linear_combination -hbez + Int.gcdA x y * hdx + Int.gcdB x y * hdy)
    have hB₂_last : (B₂ *ᵥ ![x, y]) 1 = 0 := by
      by_cases hxy : x = 0 ∧ y = 0
      · simp [B₂, hxy]
      · simp only [B₂, hxy, ↓reduceDIte, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        let d : ℤ := (Int.gcd x y : ℤ)
        have hd0 : d ≠ 0 := fun hd ↦ hxy (Int.gcd_eq_zero_iff.mp (by omega))
        have hdx : d * (x / d) = x := Int.mul_ediv_cancel' (Int.gcd_dvd_left x y)
        have hdy : d * (y / d) = y := Int.mul_ediv_cancel' (Int.gcd_dvd_right x y)
        exact mul_left_cancel₀ hd0 (by linear_combination -x * hdy + y * hdx)
    let eSplit : Fin m ⊕ Fin 2 ≃ Fin (m + 2) :=
      finSumFinEquiv.trans (finCongr (by omega : m + 2 = m + 1 + 1))
    let B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ :=
      (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℤ) 0 0 B₂).submatrix
        eSplit.symm eSplit.symm
    have hB_det : B.det = 1 := by
      rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
        one_mul, hB₂_det]
    have hB_unit : IsUnit B.det := by rw [hB_det]; exact isUnit_one
    have hBv_last : (B *ᵥ v) (Fin.last (m + 1)) = 0 := by
      have he1 : eSplit (Sum.inr 0) = (Fin.last m).castSucc := by
        ext; simp [eSplit, finSumFinEquiv]
      have he2 : eSplit (Sum.inr 1) = Fin.last (m + 1) := by
        ext; simp [eSplit, finSumFinEquiv]
      have hsub : (B *ᵥ v) (eSplit (Sum.inr 1)) =
          ((Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℤ) 0 0 B₂) *ᵥ (v ∘ eSplit))
            (Sum.inr 1) := by
        simp only [Matrix.mulVec, dotProduct, B]
        rw [← Equiv.sum_comp eSplit]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Matrix.submatrix_apply]
      rw [he2] at hsub; rw [hsub]
      simp only [Matrix.fromBlocks_mulVec, Sum.elim_inr, Matrix.zero_mulVec, zero_add]
      have hve : (v ∘ eSplit) ∘ Sum.inr = ![x, y] := by
        ext i; fin_cases i <;> simp [x, y, he1, he2]
      rw [hve]; exact hB₂_last
    let v' : Fin (m + 1) → ℤ := fun i ↦ (B *ᵥ v) i.castSucc
    let u' : Fin (m + 1) → ℤ := fun i ↦ (B⁻¹ᵀ *ᵥ u) i.castSucc
    have hu'v' : u' ⬝ᵥ v' = 1 := by
      have hfull : (B⁻¹ᵀ *ᵥ u) ⬝ᵥ (B *ᵥ v) = 1 := by
        calc (B⁻¹ᵀ *ᵥ u) ⬝ᵥ (B *ᵥ v)
            = (u ᵥ* B⁻¹) ⬝ᵥ (B *ᵥ v) := by rw [Matrix.mulVec_transpose]
          _ = u ⬝ᵥ (B⁻¹ *ᵥ (B *ᵥ v)) := (Matrix.dotProduct_mulVec u B⁻¹ (B *ᵥ v)).symm
          _ = u ⬝ᵥ v := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB_unit, Matrix.one_mulVec]
          _ = 1 := huv
      rw [dotProduct, Fin.sum_univ_castSucc, hBv_last, mul_zero, add_zero] at hfull
      exact hfull
    obtain ⟨R₀, hR₀_unit, hR₀v'⟩ := exists_unimodular_mulVec_eq_single_zero_aux m v' u' hu'v'
    let R_ext : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ :=
      Matrix.of fun i j ↦
        Fin.lastCases (Fin.lastCases 1 0 j) (fun i' ↦ Fin.lastCases 0 (fun j' ↦ R₀ i' j') j) i
    let eExt : Fin (m + 1) ⊕ Fin 1 ≃ Fin (m + 2) := finSumFinEquiv
    have hR_sub : R_ext.submatrix eExt eExt =
        Matrix.fromBlocks R₀ 0 0 (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
      ext (i | i) (j | j)
      · simp [R_ext, eExt, fin_castAdd_one]
      · fin_cases j; simp [R_ext, eExt, fin_castAdd_one, fin_natAdd_zero]
      · fin_cases i; simp [R_ext, eExt, fin_castAdd_one, fin_natAdd_zero]
      · fin_cases i; fin_cases j; simp [R_ext, eExt, fin_natAdd_zero]
    have hR_ext_unit : IsUnit R_ext.det := by
      rw [← Matrix.det_submatrix_equiv_self eExt R_ext, hR_sub,
        Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
      exact hR₀_unit
    refine ⟨R_ext * B, ?_, ?_⟩
    · rw [Matrix.det_mul]; exact hR_ext_unit.mul hB_unit
    · rw [← Matrix.mulVec_mulVec]
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
        simp only [R_ext, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
          one_mul, hBv_last]
        have hne : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := by
          intro h; have := congrArg Fin.val h; simp at this
        simp [hne]
      · have hrow : (R_ext *ᵥ (B *ᵥ v)) j.castSucc = (R₀ *ᵥ v') j := by
          rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
          simp [R_ext, v', Matrix.mulVec, dotProduct]
        rw [hrow, hR₀v']
        by_cases hj : j = 0
        · subst hj; simp
        · have hj' : j.castSucc ≠ 0 := fun h ↦ hj (Fin.ext (by simpa using congrArg Fin.val h))
          simp [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj']

/-- Unimodular congruence of `borderSkew Ω (Ω *ᵥ w)` to `sympRadIntersection g (k + 1)`
whenever `Ω` is alternating and unimodularly congruent to `sympRadIntersection g k`. -/
theorem exists_congr_sympRadIntersection_sameBoundary {g k : ℕ}
    {Ω : Matrix (Fin (2 * g + k)) (Fin (2 * g + k)) ℤ}
    (hΩ_alt : Ω.IsAlternating)
    {P : Matrix (Fin (2 * g + k)) (Fin (2 * g + k)) ℤ} (hP : IsUnit P.det)
    (hcongr : P * Ω * Pᵀ = sympRadIntersection g k)
    (w : Fin (2 * g + k) → ℤ) :
    ∃ P' : Matrix (Fin (2 * g + (k + 1))) (Fin (2 * g + (k + 1))) ℤ,
      IsUnit P'.det ∧ P' * borderSkew Ω (Ω *ᵥ w) * P'ᵀ = sympRadIntersection g (k + 1) := by
  let r := 2 * g + k
  obtain ⟨Q₁, hQ₁_det, hQ₁_eq⟩ := borderSkew_kill hΩ_alt w (Ω *ᵥ w)
  rw [sub_self] at hQ₁_eq
  let P_ext : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
    (Matrix.fromBlocks P 0 0 (1 : Matrix (Fin 1) (Fin 1) ℤ)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm
  have hP_ext_unit : IsUnit P_ext.det := by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    exact hP
  refine ⟨P_ext * Q₁, ?_, ?_⟩
  · rw [Matrix.det_mul, hQ₁_det, mul_one]; exact hP_ext_unit
  · have hmul : P_ext * Q₁ * borderSkew Ω (Ω *ᵥ w) * (P_ext * Q₁)ᵀ =
        P_ext * borderSkew Ω 0 * P_extᵀ := by
      rw [Matrix.transpose_mul]
      calc P_ext * Q₁ * borderSkew Ω (Ω *ᵥ w) * (Q₁ᵀ * P_extᵀ)
          = P_ext * (Q₁ * borderSkew Ω (Ω *ᵥ w) * Q₁ᵀ) * P_extᵀ := by
            simp only [Matrix.mul_assoc]
        _ = P_ext * borderSkew Ω 0 * P_extᵀ := by rw [hQ₁_eq]
    rw [hmul, borderSkew_congr, hcongr, Matrix.mulVec_zero]
    ext i j
    simp only [borderSkew_apply, sympRadIntersection_apply]
    split_ifs <;> first | exfalso; omega | simp

/-- Unimodular congruence of `borderSkew Ω a` to `sympRadIntersection (g + 1) k` whenever
`Ω` is unimodularly congruent to `sympRadIntersection g (k + 1)` and `a` pairs to `1` with
a radical vector `u` (`Ω *ᵥ u = 0`). -/
theorem exists_congr_sympRadIntersection_distinctBoundary {g k : ℕ}
    {Ω : Matrix (Fin (2 * g + (k + 1))) (Fin (2 * g + (k + 1))) ℤ}
    {P : Matrix (Fin (2 * g + (k + 1))) (Fin (2 * g + (k + 1))) ℤ} (hP : IsUnit P.det)
    (hcongr : P * Ω * Pᵀ = sympRadIntersection g (k + 1))
    {a u : Fin (2 * g + (k + 1)) → ℤ} (hu_rad : Ω *ᵥ u = 0) (hua : u ⬝ᵥ a = 1) :
    let e₂ : Fin (2 * g + (k + 1) + 1) ≃ Fin (2 * (g + 1) + k) := finCongr (by omega)
    ∃ P' : Matrix (Fin (2 * (g + 1) + k)) (Fin (2 * (g + 1) + k)) ℤ,
      IsUnit P'.det ∧
        P' * (borderSkew Ω a).submatrix e₂.symm e₂.symm * P'ᵀ = sympRadIntersection (g + 1) k := by
  intro e₂
  let r := 2 * g + (k + 1)
  let P_ext : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
    (Matrix.fromBlocks P 0 0 (1 : Matrix (Fin 1) (Fin 1) ℤ)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm
  have hP_ext_unit : IsUnit P_ext.det := by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    exact hP
  let a' : Fin r → ℤ := P *ᵥ a
  let u' : Fin r → ℤ := P⁻¹ᵀ *ᵥ u
  have hu'a' : u' ⬝ᵥ a' = 1 := by
    calc (P⁻¹ᵀ *ᵥ u) ⬝ᵥ (P *ᵥ a)
        = (u ᵥ* P⁻¹) ⬝ᵥ (P *ᵥ a) := by rw [Matrix.mulVec_transpose]
      _ = u ⬝ᵥ (P⁻¹ *ᵥ (P *ᵥ a)) := (Matrix.dotProduct_mulVec u P⁻¹ (P *ᵥ a)).symm
      _ = u ⬝ᵥ a := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP, Matrix.one_mulVec]
      _ = 1 := hua
  have hsymp_u' : sympRadIntersection g (k + 1) *ᵥ u' = 0 := by
    have hPu : Pᵀ *ᵥ (P⁻¹ᵀ *ᵥ u) = u := by
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hP,
        Matrix.transpose_one, Matrix.one_mulVec]
    rw [← hcongr, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPu, hu_rad, Matrix.mulVec_zero]
  let a₁ : Fin (2 * g) → ℤ := fun i ↦ a' (finSumFinEquiv (Sum.inl i))
  let a₂ : Fin (k + 1) → ℤ := fun i ↦ a' (finSumFinEquiv (Sum.inr i))
  let u₁ : Fin (2 * g) → ℤ := fun i ↦ u' (finSumFinEquiv (Sum.inl i))
  let u₂ : Fin (k + 1) → ℤ := fun i ↦ u' (finSumFinEquiv (Sum.inr i))
  have hu₁ : u₁ = 0 := by
    have hmul₁ : Matrix.symplecticBlockDiag g ℤ *ᵥ u₁ = 0 := by
      ext i
      have h0 := congrFun hsymp_u' (finSumFinEquiv (Sum.inl i))
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct] at h0 ⊢
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type] at h0
      have hsum2 : (∑ x : Fin (k + 1),
          sympRadIntersection g (k + 1) (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr x)) *
            u' (finSumFinEquiv (Sum.inr x))) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [sympRadIntersection_apply]
        split_ifs with h1 h2 <;> simp at *; omega
      rw [hsum2, add_zero] at h0
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [sympRadIntersection_apply]
      split_ifs with h1 h2
      · rfl
      · simp at h2
      · simp at h1
    have hdet_symp : IsUnit (Matrix.symplecticBlockDiag g ℤ).det := by
      have hpf := (Matrix.isAlternating_symplecticBlockDiag g ℤ).pfaffian_sq_eq_det
      rw [Matrix.pfaffian_symplecticBlockDiag] at hpf
      have hd : (Matrix.symplecticBlockDiag g ℤ).det = 1 := by simp [← hpf]
      rw [hd]; exact isUnit_one
    calc u₁ = 1 *ᵥ u₁ := (Matrix.one_mulVec u₁).symm
      _ = ((Matrix.symplecticBlockDiag g ℤ)⁻¹ * Matrix.symplecticBlockDiag g ℤ) *ᵥ u₁ := by
        rw [Matrix.nonsing_inv_mul _ hdet_symp]
      _ = (Matrix.symplecticBlockDiag g ℤ)⁻¹ *ᵥ (Matrix.symplecticBlockDiag g ℤ *ᵥ u₁) :=
        (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmul₁, Matrix.mulVec_zero]
  have hu₂a₂ : u₂ ⬝ᵥ a₂ = 1 := by
    have hs := hu'a'
    rw [dotProduct, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type] at hs
    have hz : (∑ x : Fin (2 * g),
        u' (finSumFinEquiv (Sum.inl x)) * a' (finSumFinEquiv (Sum.inl x))) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hx : u' (finSumFinEquiv (Sum.inl x)) = 0 := congrFun hu₁ x
      rw [hx, zero_mul]
    rw [hz, zero_add] at hs
    exact hs
  obtain ⟨R, hR_unit, hRa₂⟩ := exists_unimodular_mulVec_eq_single_zero_aux k a₂ u₂ hu₂a₂
  let P_R : Matrix (Fin r) (Fin r) ℤ :=
    (Matrix.fromBlocks (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) 0 0 R).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm
  have hP_R_unit : IsUnit P_R.det := by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
    exact hR_unit
  let P_R_ext : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
    (Matrix.fromBlocks P_R 0 0 (1 : Matrix (Fin 1) (Fin 1) ℤ)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm
  have hP_R_ext_unit : IsUnit P_R_ext.det := by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    exact hP_R_unit
  have hP_R_congr : P_R * sympRadIntersection g (k + 1) * P_Rᵀ = sympRadIntersection g (k + 1) := by
    have hPsub : P_R.submatrix finSumFinEquiv finSumFinEquiv =
        Matrix.fromBlocks (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) 0 0 R := by
      ext (x | x) (y | y) <;> simp [P_R]
    have hSsub : (sympRadIntersection g (k + 1)).submatrix finSumFinEquiv finSumFinEquiv =
        Matrix.fromBlocks (Matrix.symplecticBlockDiag g ℤ) 0 0
          (0 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) := by
      ext (x | x) (y | y) <;> simp [sympRadIntersection]
    have htr : P_Rᵀ.submatrix finSumFinEquiv finSumFinEquiv =
        (P_R.submatrix finSumFinEquiv finSumFinEquiv)ᵀ := rfl
    have hsub : (P_R * sympRadIntersection g (k + 1) * P_Rᵀ).submatrix
          finSumFinEquiv finSumFinEquiv =
        (sympRadIntersection g (k + 1)).submatrix finSumFinEquiv finSumFinEquiv := by
      rw [Matrix.submatrix_mul (he₂ := finSumFinEquiv.bijective),
        Matrix.submatrix_mul (he₂ := finSumFinEquiv.bijective),
        htr, hPsub, hSsub, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero]
    ext i j
    have hi := finSumFinEquiv.apply_symm_apply i
    have hj := finSumFinEquiv.apply_symm_apply j
    have h := congrFun (congrFun hsub (finSumFinEquiv.symm i)) (finSumFinEquiv.symm j)
    simpa [Matrix.submatrix_apply, hi, hj] using h
  let a'' : Fin r → ℤ := fun i ↦
    match finSumFinEquiv.symm i with
    | Sum.inl x => a₁ x
    | Sum.inr y => (Pi.single (0 : Fin (k + 1)) (1 : ℤ) : Fin (k + 1) → ℤ) y
  have hP_Ra' : P_R *ᵥ a' = a'' := by
    ext i
    have hsub : (P_R *ᵥ a') (finSumFinEquiv (finSumFinEquiv.symm i)) =
        ((Matrix.fromBlocks (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) 0 0 R) *ᵥ
          (a' ∘ finSumFinEquiv)) (finSumFinEquiv.symm i) := by
      simp only [Matrix.mulVec, dotProduct, P_R]
      rw [← Equiv.sum_comp finSumFinEquiv]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [Matrix.submatrix_apply]
    rw [finSumFinEquiv.apply_symm_apply] at hsub
    rw [hsub]
    dsimp [a'']
    cases hx : finSumFinEquiv.symm i with
    | inl x =>
      simp only [Matrix.fromBlocks_mulVec, Sum.elim_inl, Matrix.one_mulVec, Matrix.zero_mulVec,
        add_zero, Function.comp_apply, a₁]
    | inr y =>
      simp only [Matrix.fromBlocks_mulVec, Sum.elim_inr, Matrix.zero_mulVec, zero_add]
      have hcomp : (a' ∘ finSumFinEquiv) ∘ Sum.inr = a₂ := by ext z; simp [a₂]
      rw [hcomp, hRa₂]
  let w₁ : Fin (2 * g) → ℤ := (Matrix.symplecticBlockDiag g ℤ)⁻¹ *ᵥ a₁
  let w_full : Fin r → ℤ := fun i ↦
    match finSumFinEquiv.symm i with
    | Sum.inl x => w₁ x
    | Sum.inr _ => 0
  have hSw : sympRadIntersection g (k + 1) *ᵥ w_full = fun i ↦
      match finSumFinEquiv.symm i with
      | Sum.inl x => a₁ x
      | Sum.inr _ => 0 := by
    have hdet_symp : IsUnit (Matrix.symplecticBlockDiag g ℤ).det := by
      have hpf := (Matrix.isAlternating_symplecticBlockDiag g ℤ).pfaffian_sq_eq_det
      rw [Matrix.pfaffian_symplecticBlockDiag] at hpf
      have hd : (Matrix.symplecticBlockDiag g ℤ).det = 1 := by simp [← hpf]
      rw [hd]; exact isUnit_one
    have hSw₁ : Matrix.symplecticBlockDiag g ℤ *ᵥ w₁ = a₁ := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_symp, Matrix.one_mulVec]
    ext i
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    have hsum2 : (∑ x : Fin (k + 1),
        sympRadIntersection g (k + 1) i (finSumFinEquiv (Sum.inr x)) *
          w_full (finSumFinEquiv (Sum.inr x))) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [w_full]
    rw [hsum2, add_zero]
    cases hi : finSumFinEquiv.symm i with
    | inl x =>
      have hi' : i = finSumFinEquiv (Sum.inl x) := (Equiv.symm_apply_eq _).mp hi
      subst hi'
      have hsum1 : (∑ y : Fin (2 * g),
          sympRadIntersection g (k + 1) (finSumFinEquiv (Sum.inl x)) (finSumFinEquiv (Sum.inl y)) *
            w_full (finSumFinEquiv (Sum.inl y))) =
          (Matrix.symplecticBlockDiag g ℤ *ᵥ w₁) x := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [sympRadIntersection_apply]
        split_ifs with h1 h2
        · simp [w_full]
        · simp at h2
        · simp at h1
      rw [hsum1, hSw₁]
    | inr y =>
      have hi' : i = finSumFinEquiv (Sum.inr y) := (Equiv.symm_apply_eq _).mp hi
      subst hi'
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      rw [sympRadIntersection_apply]
      split_ifs with h1 h2 <;> simp at *; omega
  let a₃ : Fin r → ℤ := a'' - sympRadIntersection g (k + 1) *ᵥ w_full
  have ha₃ : a₃ = Pi.single (⟨2 * g, by omega⟩ : Fin r) (1 : ℤ) := by
    ext i
    simp only [a₃, Pi.sub_apply, hSw]
    cases hi : finSumFinEquiv.symm i with
    | inl x =>
      have hi' : i = finSumFinEquiv (Sum.inl x) := (Equiv.symm_apply_eq _).mp hi
      subst hi'
      have hne : finSumFinEquiv (Sum.inl x) ≠ (⟨2 * g, by omega⟩ : Fin r) := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      rw [Pi.single_eq_of_ne hne]
      simp [a'']
    | inr y =>
      have hi' : i = finSumFinEquiv (Sum.inr y) := (Equiv.symm_apply_eq _).mp hi
      subst hi'
      simp only [a'', Equiv.symm_apply_apply, sub_zero]
      by_cases hy : y = 0
      · subst hy
        have heq : finSumFinEquiv (Sum.inr (0 : Fin (k + 1))) = (⟨2 * g, by omega⟩ : Fin r) := by
          ext; simp
        rw [heq]; simp
      · have hne : finSumFinEquiv (Sum.inr y) ≠ (⟨2 * g, by omega⟩ : Fin r) := by
          intro h; have := congrArg Fin.val h; simp at this
          exact hy (Fin.ext (by omega))
        rw [Pi.single_eq_of_ne hy, Pi.single_eq_of_ne hne]
  obtain ⟨Q_kill, hQ_kill_det, hQ_kill_eq⟩ :=
    borderSkew_kill (isAlternating_sympRadIntersection g (k + 1)) w_full a''
  let toF : Fin (2 * (g + 1) + k) → Fin (2 * (g + 1) + k) := fun i ↦
    if i.1 < 2 * g + 1 then i
    else if i.1 = 2 * g + 1 then ⟨2 * g + k + 1, by omega⟩
    else ⟨i.1 - 1, by omega⟩
  let invF : Fin (2 * (g + 1) + k) → Fin (2 * (g + 1) + k) := fun j ↦
    if j.1 < 2 * g + 1 then j
    else if h2 : j.1 = 2 * g + k + 1 then ⟨2 * g + 1, by omega⟩
    else ⟨j.1 + 1, by omega⟩
  let σ : Equiv.Perm (Fin (2 * (g + 1) + k)) :=
    { toFun := toF
      invFun := invF
      left_inv := fun i ↦ by
        rcases lt_trichotomy i.1 (2 * g + 1) with hi | hi | hi
        · have h1 : toF i = i := ite_eq_left hi
          have h2 : invF i = i := ite_eq_left hi
          change invF (toF i) = i; rw [h1, h2]
        · have h1 : toF i = ⟨2 * g + k + 1, by omega⟩ := by
            dsimp [toF]; rw [ite_eq_right (by omega), ite_eq_left hi]
          have h2 : invF ⟨2 * g + k + 1, by omega⟩ = ⟨2 * g + 1, by omega⟩ := by
            dsimp [invF]; rw [ite_eq_right (by omega), dite_eq_left rfl]
          change invF (toF i) = i; rw [h1, h2]; ext; exact hi.symm
        · have h1 : toF i = ⟨i.1 - 1, by omega⟩ := by
            dsimp [toF]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          have h2 : invF ⟨i.1 - 1, by omega⟩ = ⟨(i.1 - 1) + 1, by omega⟩ := by
            dsimp [invF]; rw [ite_eq_right (by omega),
              dite_eq_right (by change i.1 - 1 ≠ 2 * g + k + 1; omega)]
          change invF (toF i) = i; rw [h1, h2]; ext; change (i.1 - 1) + 1 = i.1; omega
      right_inv := fun j ↦ by
        by_cases hj1 : j.1 < 2 * g + 1
        · have h1 : invF j = j := ite_eq_left hj1
          have h2 : toF j = j := ite_eq_left hj1
          change toF (invF j) = j; rw [h1, h2]
        · by_cases hj2 : j.1 = 2 * g + k + 1
          · have h1 : invF j = ⟨2 * g + 1, by omega⟩ := by
              dsimp [invF]; rw [ite_eq_right hj1, dite_eq_left hj2]
            have h2 : toF ⟨2 * g + 1, by omega⟩ = ⟨2 * g + k + 1, by omega⟩ := by
              dsimp [toF]; rw [ite_eq_right (by omega), ite_eq_left rfl]
            change toF (invF j) = j; rw [h1, h2]; ext; exact hj2.symm
          · have h1 : invF j = ⟨j.1 + 1, by omega⟩ := by
              dsimp [invF]; rw [ite_eq_right hj1, dite_eq_right hj2]
            have h2 : toF ⟨j.1 + 1, by omega⟩ = ⟨(j.1 + 1) - 1, by omega⟩ := by
              dsimp [toF]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
            change toF (invF j) = j; rw [h1, h2]; ext; change (j.1 + 1) - 1 = j.1; omega }
  let P_perm : Matrix (Fin (2 * (g + 1) + k)) (Fin (2 * (g + 1) + k)) ℤ :=
    (1 : Matrix (Fin (2 * (g + 1) + k)) (Fin (2 * (g + 1) + k)) ℤ).submatrix σ id
  have hP_perm_unit : IsUnit P_perm.det := by
    rw [Matrix.det_permute, Matrix.det_one, mul_one]
    exact Units.isUnit _
  let P_pre : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := Q_kill * P_R_ext * P_ext
  have hP_pre_unit : IsUnit P_pre.det := by
    rw [Matrix.det_mul, Matrix.det_mul, hQ_kill_det, one_mul]
    exact hP_R_ext_unit.mul hP_ext_unit
  have hP_pre_eq : P_pre * borderSkew Ω a * P_preᵀ =
      borderSkew (sympRadIntersection g (k + 1)) a₃ := by
    have hmul : P_pre * borderSkew Ω a * P_preᵀ =
        Q_kill * (P_R_ext * (P_ext * borderSkew Ω a * P_extᵀ) * P_R_extᵀ) * Q_killᵀ := by
      dsimp [P_pre]
      rw [Matrix.transpose_mul, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [hmul, borderSkew_congr, hcongr, borderSkew_congr, hP_R_congr, hP_Ra']
    exact hQ_kill_eq
  let P_pre' : Matrix (Fin (2 * (g + 1) + k)) (Fin (2 * (g + 1) + k)) ℤ :=
    P_pre.submatrix e₂.symm e₂.symm
  have hP_pre'_unit : IsUnit P_pre'.det := by
    rw [Matrix.det_submatrix_equiv_self]
    exact hP_pre_unit
  refine ⟨P_perm * P_pre', ?_, ?_⟩
  · rw [Matrix.det_mul]; exact hP_perm_unit.mul hP_pre'_unit
  · have hmul : P_perm * P_pre' * (borderSkew Ω a).submatrix e₂.symm e₂.symm * (P_perm * P_pre')ᵀ =
        P_perm * (P_pre' * (borderSkew Ω a).submatrix e₂.symm e₂.symm * P_pre'ᵀ) * P_permᵀ := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    have hcongr' : P_pre' * (borderSkew Ω a).submatrix e₂.symm e₂.symm * P_pre'ᵀ =
        (borderSkew (sympRadIntersection g (k + 1)) a₃).submatrix e₂.symm e₂.symm := by
      have hsub : P_pre' * (borderSkew Ω a).submatrix e₂.symm e₂.symm * P_pre'ᵀ =
          (P_pre * borderSkew Ω a * P_preᵀ).submatrix e₂.symm e₂.symm := by
        ext i j
        simp only [P_pre', Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
        rw [← Equiv.sum_comp e₂.symm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Equiv.sum_comp e₂.symm]
      rw [hsub, hP_pre_eq]
    rw [hmul, hcongr']
    have hperm_act : ∀ M : Matrix (Fin (2 * (g + 1) + k)) (Fin (2 * (g + 1) + k)) ℤ,
        P_perm * M * P_permᵀ = M.submatrix σ σ := by
      intro M
      ext i j
      simp only [P_perm, Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
        Matrix.transpose_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ j)
        (fun y _ hy ↦ by rw [ite_eq_right hy.symm, mul_zero]) (by simp)]
      rw [Finset.sum_eq_single (σ i)
        (fun x _ hx ↦ by rw [ite_eq_right hx.symm, zero_mul]) (by simp)]
      simp
    rw [hperm_act]
    ext i j
    simp only [Matrix.submatrix_apply, borderSkew_apply, ha₃, sympRadIntersection_apply]
    have hτ : ∀ x : Fin (2 * (g + 1) + k),
        (e₂.symm (σ x)).1 =
          if x.1 < 2 * g + 1 then x.1
          else if x.1 = 2 * g + 1 then r
          else x.1 - 1 := fun x ↦ by
      change (σ x).1 = _
      dsimp [σ, toF]
      split_ifs <;> rfl
    rw [hτ i, hτ j]
    rcases lt_trichotomy i.1 (2 * g + 1) with hi | hi | hi <;>
      rcases lt_trichotomy j.1 (2 * g + 1) with hj | hj | hj
    · rw [ite_eq_left hi, ite_eq_left hj, dite_eq_left (by omega), dite_eq_left (by omega)]
      by_cases hi1 : i.1 < 2 * g <;> by_cases hj1 : j.1 < 2 * g
      · rw [dite_eq_left hi1, dite_eq_left hj1,
          dite_eq_left (by omega), dite_eq_left (by omega)]
        simp [Matrix.symplecticBlockDiag_apply]
      · rw [dite_eq_left hi1, dite_eq_right hj1,
          dite_eq_left (by omega), dite_eq_left (by omega)]
        simp only [Matrix.symplecticBlockDiag_apply]
        have hdiv : i.1 / 2 ≠ j.1 / 2 := by omega
        simp [hdiv]
      · rw [dite_eq_right hi1, dite_eq_left (by omega), dite_eq_left (by omega)]
        simp only [Matrix.symplecticBlockDiag_apply]
        have hdiv : i.1 / 2 ≠ j.1 / 2 := by omega
        simp [hdiv]
      · rw [dite_eq_right hi1, dite_eq_left (by omega), dite_eq_left (by omega)]
        simp only [Matrix.symplecticBlockDiag_apply]
        have hm : i.1 % 2 = 0 ∧ j.1 % 2 = 0 := by omega
        simp [hm.1, hm.2]
    · rw [ite_eq_left hi, ite_eq_right (by omega), ite_eq_left hj, dite_eq_left (by omega),
        dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
      simp only [Pi.single_apply, Fin.ext_iff, Matrix.symplecticBlockDiag_apply]
      by_cases hi2g : i.1 = 2 * g
      · have hjdiv : j.1 / 2 = g := by omega
        have hm2 : j.1 % 2 = 1 := by omega
        simp [hi2g, hjdiv, hm2]
      · have hd : i.1 / 2 ≠ j.1 / 2 := by omega
        simp [hi2g, hd]
    · rw [ite_eq_left hi, ite_eq_right (by omega), ite_eq_right (by omega),
        dite_eq_left (by omega), dite_eq_left (by omega)]
      by_cases hi1 : i.1 < 2 * g
      · rw [dite_eq_left hi1, dite_eq_right (by omega), dite_eq_left (by omega),
          dite_eq_right (by omega)]
      · rw [dite_eq_right hi1, dite_eq_left (by omega), dite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_left hi, ite_eq_left hj, dite_eq_right (by omega),
        dite_eq_left (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
      simp only [Pi.single_apply, Fin.ext_iff, Matrix.symplecticBlockDiag_apply]
      by_cases hj2g : j.1 = 2 * g
      · have hd : i.1 / 2 = j.1 / 2 := by omega
        have hm1 : i.1 % 2 = 1 := by omega
        simp [hj2g, hd, hm1]
      · have hd : i.1 / 2 ≠ j.1 / 2 := by omega
        simp [hj2g, hd]
    · rw [ite_eq_right (by omega), ite_eq_left hi, ite_eq_right (by omega), ite_eq_left hj,
        dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega),
        dite_eq_left (by omega)]
      simp only [Matrix.symplecticBlockDiag_apply]
      have hm : i.1 % 2 = 1 ∧ j.1 % 2 = 1 := by omega
      simp [hm.1, hm.2]
    · rw [ite_eq_right (by omega), ite_eq_left hi, ite_eq_right (by omega),
        ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega),
        dite_eq_left (by omega), dite_eq_right (by omega)]
      simp only [Pi.single_apply, Fin.ext_iff]
      have hne : j.1 - 1 ≠ 2 * g := by omega
      simp [hne]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj,
        dite_eq_left (by omega), dite_eq_left (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left hj, dite_eq_left (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega)]
      simp only [Pi.single_apply, Fin.ext_iff]
      have hne : i.1 - 1 ≠ 2 * g := by omega
      simp [hne]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega)]

end

end PaperLib.LowDimTopology.Contact
