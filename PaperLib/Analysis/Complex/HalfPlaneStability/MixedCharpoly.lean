/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.HalfPlaneStability.Preservers
public import PaperLib.Analysis.Complex.OrderedRoots
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Symmetric Rank-One Pencils and Binary Mixed Characteristic Polynomials

This module develops multivariate stability and univariate real-rootedness for binary mixed
characteristic polynomials of real symmetric matrices perturbed by rank-one outer products,
following Marcus--Spielman--Srivastava's method of interlacing families and mixed characteristic
polynomials:

1. **Symmetric rank-one matrix pencils (`Matrix.rankOnePencilPoly`)**:
   the determinant polynomial
   `det (z I - B + ∑ i ∈ s, x_i v_i v_iᵀ) : MvPolynomial (Option ι) ℂ`
   for a real matrix `B` and vectors `v : ι → n → ℝ`, its evaluation and coordinate
   specializations at `0` and `-1`, upper-half-plane stability when `B` is symmetric
   (`Matrix.IsSymm.isHalfPlaneStable_rankOnePencilPoly`), and multiaffine degree bound
   `degreeOf (some k) ≤ 1` (`Matrix.degreeOf_rankOnePencilPoly_le_one`) via Schur complements
   (`Matrix.det_fromBlocks_one₁₁`).
2. **Multiaffine binary Lieb--Sokal lemma (`MvPolynomial.subsetSpecialize_pderiv_binary_eq`,
   `MvPolynomial.IsHalfPlaneStable.binary_specialize_eq_zero_or_isHalfPlaneStable`)**:
   for a half-plane stable polynomial `f` of degree at most `1` in distinct variables `i₀ ≠ i₁`
   and `0 ≤ p ≤ 1`, the convex specialization
   `p f|_{i₀=-1, i₁=0} + (1 - p) f|_{i₀=0, i₁=-1}` coincides with setting `{i₀, i₁}` to `0` in
   `f - p ∂_{i₀} f - (1 - p) ∂_{i₁} f`, hence is either `0` or half-plane stable.
3. **Binary mixed characteristic polynomials (`Matrix.binaryMixedCharpoly`)**:
   the convex combination of characteristic polynomials
   `∑ σ : (s → Bool), C (∏ i : s, if σ i then p i.1 else 1 - p i.1) *`
   `(B + ∑ i : s, vecMulVec (r i.1 (σ i)) (r i.1 (σ i))).charpoly`,
   base and insertion recurrences, unconditional monicity (`Matrix.monic_binaryMixedCharpoly`)
   and degree (`Matrix.natDegree_binaryMixedCharpoly`), complex half-plane stability
   (`Matrix.IsSymm.isHalfPlaneStable_map_binaryMixedCharpoly`), real splitting
   (`Matrix.IsSymm.splits_binaryMixedCharpoly`), and ordered real root realization
   (`Matrix.IsSymm.isRoot_orderedRootRe_binaryMixedCharpoly`).
4. **Concrete `[Nontrivial]` and sharpness witnesses** on `Fin 1` and `Fin 2`.

## Main declarations

* `Matrix.IsSymm.add_vecMulVec_self`, `Matrix.IsSymm.add_sum_vecMulVec_self`,
  `Matrix.rankOnePencilPoly`, `Matrix.rankOnePencilPoly_def`, `Matrix.rankOnePencilPoly_empty`,
  `Matrix.eval_rankOnePencilPoly`, `Matrix.aeval_optionElim_X_zero_rankOnePencilPoly`,
  `Matrix.coordSpecialize_rankOnePencilPoly_of_notMem`,
  `Matrix.coordSpecialize_rankOnePencilPoly_of_mem`,
  `Matrix.coordSpecialize_rankOnePencilPoly_zero`,
  `Matrix.coordSpecialize_rankOnePencilPoly_neg_one`,
  `Matrix.IsSymm.isHalfPlaneStable_rankOnePencilPoly`, `Matrix.degreeOf_rankOnePencilPoly_le_one`.
* `MvPolynomial.subsetSpecialize_pderiv_binary_eq`,
  `MvPolynomial.IsHalfPlaneStable.binary_specialize_eq_zero_or_isHalfPlaneStable`.
* `Matrix.binaryMixedCharpoly`, `Matrix.binaryMixedCharpoly_def`,
  `Matrix.binaryMixedCharpoly_empty`, `Matrix.binaryMixedCharpoly_insert`,
  `Matrix.sum_binaryWeights_eq_one`, `Matrix.monic_binaryMixedCharpoly`,
  `Matrix.natDegree_binaryMixedCharpoly`, `Matrix.binaryMixedCharpoly_ne_zero`,
  `Matrix.IsSymm.isHalfPlaneStable_map_binaryMixedCharpoly`,
  `Matrix.IsSymm.splits_binaryMixedCharpoly`,
  `Matrix.IsSymm.isRoot_orderedRootRe_binaryMixedCharpoly`.
* `Matrix.rankOnePencilPoly_one_finOne`, `Matrix.binaryMixedCharpoly_finOne_witness`,
  `Matrix.binaryMixedCharpoly_finTwo_witness`,
  `Matrix.not_splits_binaryMixedCharpoly_finTwo_out_of_range`.
-/

public section

open scoped Matrix

/-! ### 1. Symmetric Rank-One Matrix Pencils -/

namespace Matrix

section SymmRankOne

variable {n : Type*}

private lemma isSymm_vecMulVec_self (u : n → ℝ) : (vecMulVec u u).IsSymm := by
  ext i j
  simp [vecMulVec_apply, mul_comm]

/-- Adding a symmetric outer product `vecMulVec u u` preserves matrix symmetry. -/
theorem IsSymm.add_vecMulVec_self {B : Matrix n n ℝ} (hB : B.IsSymm) (u : n → ℝ) :
    (B + vecMulVec u u).IsSymm :=
  hB.add (isSymm_vecMulVec_self u)

/-- Adding a finite sum of symmetric outer products `vecMulVec (v i) (v i)` preserves matrix
symmetry. -/
theorem IsSymm.add_sum_vecMulVec_self {κ : Type*} {B : Matrix n n ℝ} (hB : B.IsSymm)
    (v : κ → n → ℝ) (s : Finset κ) :
    (B + ∑ i ∈ s, vecMulVec (v i) (v i)).IsSymm := by
  refine hB.add ?_
  ext a b
  simp only [Matrix.transpose_apply, Matrix.sum_apply, vecMulVec_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (v i b) (v i a)

end SymmRankOne

section RankOnePencil

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-- The multivariate determinant pencil
`det (z I - B + ∑ i ∈ s, x_i v_i v_iᵀ)` over `ℂ`, associating `none` with the spectral
variable `z` and `some i` with rank-one perturbation variables. -/
noncomputable def rankOnePencilPoly (B : Matrix n n ℝ) (v : ι → n → ℝ) (s : Finset ι) :
    MvPolynomial (Option ι) ℂ :=
  (diagonal (fun _ ↦ (MvPolynomial.X none : MvPolynomial (Option ι) ℂ)) -
      B.map ((MvPolynomial.C (σ := Option ι) (R := ℂ)).comp Complex.ofRealHom) +
      ∑ i ∈ s, (MvPolynomial.X (some i) : MvPolynomial (Option ι) ℂ) •
        (vecMulVec (v i) (v i)).map
          ((MvPolynomial.C (σ := Option ι) (R := ℂ)).comp Complex.ofRealHom)).det

/-- Definitional unfolding of `Matrix.rankOnePencilPoly`. -/
theorem rankOnePencilPoly_def (B : Matrix n n ℝ) (v : ι → n → ℝ) (s : Finset ι) :
    rankOnePencilPoly B v s =
      (diagonal (fun _ ↦ (MvPolynomial.X none : MvPolynomial (Option ι) ℂ)) -
          B.map ((MvPolynomial.C (σ := Option ι) (R := ℂ)).comp Complex.ofRealHom) +
          ∑ i ∈ s, (MvPolynomial.X (some i) : MvPolynomial (Option ι) ℂ) •
            (vecMulVec (v i) (v i)).map
              ((MvPolynomial.C (σ := Option ι) (R := ℂ)).comp Complex.ofRealHom)).det := by
  rfl

/-- At `s = ∅`, `Matrix.rankOnePencilPoly` reduces to the characteristic determinant of `B` in
the variable `MvPolynomial.X none`. -/
@[simp]
theorem rankOnePencilPoly_empty (B : Matrix n n ℝ) (v : ι → n → ℝ) :
    rankOnePencilPoly B v ∅ =
      (diagonal (fun _ ↦ MvPolynomial.X none) -
        B.map ((MvPolynomial.C (σ := Option ι) (R := ℂ)).comp Complex.ofRealHom)).det := by
  simp [rankOnePencilPoly_def]

/-- Pointwise evaluation formula for `Matrix.rankOnePencilPoly`. -/
@[simp]
theorem eval_rankOnePencilPoly (B : Matrix n n ℝ) (v : ι → n → ℝ) (s : Finset ι)
    (z : Option ι → ℂ) :
    MvPolynomial.eval z (rankOnePencilPoly B v s) =
      (diagonal (fun _ ↦ z none) - B.map Complex.ofRealHom +
        ∑ i ∈ s, z (some i) • (vecMulVec (v i) (v i)).map Complex.ofRealHom).det := by
  rw [rankOnePencilPoly_def, RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_sub,
    map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, RingHom.comp_apply,
    Complex.ofRealHom_eq_coe]
  split_ifs <;> simp

/-- Evaluating `Matrix.rankOnePencilPoly` at `none ↦ Polynomial.X` and `some _ ↦ 0` recovers the
characteristic polynomial of `B` mapped to `ℂ[X]`. -/
theorem aeval_optionElim_X_zero_rankOnePencilPoly (B : Matrix n n ℝ) (v : ι → n → ℝ)
    (s : Finset ι) :
    MvPolynomial.aeval (Option.elim' Polynomial.X (0 : ι → Polynomial ℂ))
        (rankOnePencilPoly B v s) =
      B.charpoly.map (algebraMap ℝ ℂ) := by
  rw [rankOnePencilPoly_def, AlgHom.map_det, ← Matrix.charpoly_map B (algebraMap ℝ ℂ),
    Matrix.charpoly]
  congr 1
  ext a b
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_sub,
    map_sum, map_mul, MvPolynomial.aeval_X, Option.elim'_some, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, add_zero, Matrix.charmatrix_apply]
  split_ifs with h <;> simp [h]

section CoordSpecialize

variable [DecidableEq ι]

omit [Fintype n] in
private lemma map_coordSpecialize_pencil (B : Matrix n n ℝ) (v : ι → n → ℝ) (s : Finset ι)
    (k : ι) (w : ℂ) :
    (diagonal (fun _ ↦ (MvPolynomial.X none : MvPolynomial (Option ι) ℂ)) -
        B.map ((MvPolynomial.C (σ := Option ι) (R := ℂ)).comp Complex.ofRealHom) +
        ∑ i ∈ s, (MvPolynomial.X (some i) : MvPolynomial (Option ι) ℂ) •
          (vecMulVec (v i) (v i)).map
            ((MvPolynomial.C (σ := Option ι) (R := ℂ)).comp Complex.ofRealHom)).map
        (MvPolynomial.coordSpecialize (some k) w) =
      diagonal (fun _ ↦ (MvPolynomial.X none : MvPolynomial (Option ι) ℂ)) -
        B.map ((MvPolynomial.C (σ := Option ι) (R := ℂ)).comp Complex.ofRealHom) +
        ∑ i ∈ s, (if i = k then MvPolynomial.C w else MvPolynomial.X (some i)) •
          (vecMulVec (v i) (v i)).map
            ((MvPolynomial.C (σ := Option ι) (R := ℂ)).comp Complex.ofRealHom) := by
  refine Matrix.ext fun a b ↦ ?_
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_sub, map_sum, map_mul]
  have hdiag :
      (MvPolynomial.coordSpecialize (some k) w) (if a = b then MvPolynomial.X none else 0) =
        if a = b then MvPolynomial.X none else 0 := by
    split_ifs <;> simp [MvPolynomial.coordSpecialize_X_of_ne (Option.some_ne_none k).symm]
  rw [hdiag]
  congr 1
  · congr 1
    simp [MvPolynomial.algebraMap_eq]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hik : i = k
    · subst hik
      simp [MvPolynomial.algebraMap_eq]
    · have hne : (some i : Option ι) ≠ some k := fun h ↦ hik (Option.some.inj h)
      simp [hik, MvPolynomial.coordSpecialize_X_of_ne hne, MvPolynomial.algebraMap_eq]

/-- Specializing `some k` when `k ∉ s` leaves `Matrix.rankOnePencilPoly B v s` unchanged. -/
theorem coordSpecialize_rankOnePencilPoly_of_notMem (B : Matrix n n ℝ) (v : ι → n → ℝ)
    {s : Finset ι} {k : ι} (hk : k ∉ s) (w : ℂ) :
    MvPolynomial.coordSpecialize (some k) w (rankOnePencilPoly B v s) =
      rankOnePencilPoly B v s := by
  rw [rankOnePencilPoly_def, AlgHom.map_det]
  change ((diagonal (fun _ ↦ (MvPolynomial.X none : MvPolynomial (Option ι) ℂ)) -
      B.map ((MvPolynomial.C (σ := Option ι) (R := ℂ)).comp Complex.ofRealHom) +
      ∑ i ∈ s, (MvPolynomial.X (some i) : MvPolynomial (Option ι) ℂ) •
        (vecMulVec (v i) (v i)).map
          ((MvPolynomial.C (σ := Option ι) (R := ℂ)).comp Complex.ofRealHom)).map
      (MvPolynomial.coordSpecialize (some k) w)).det = rankOnePencilPoly B v s
  rw [map_coordSpecialize_pencil, rankOnePencilPoly_def]
  congr 1
  refine congrArg _ (Finset.sum_congr rfl fun i hi ↦ ?_)
  have hik : i ≠ k := fun h ↦ hk (h ▸ hi)
  simp [hik]

/-- Specializing `some k` to a real value `c` when `k ∈ s` absorbs `-c • vecMulVec (v k) (v k)`
into `B` and removes `k` from `s`. -/
theorem coordSpecialize_rankOnePencilPoly_of_mem (B : Matrix n n ℝ) (v : ι → n → ℝ)
    {s : Finset ι} {k : ι} (hk : k ∈ s) (c : ℝ) :
    MvPolynomial.coordSpecialize (some k) (c : ℂ) (rankOnePencilPoly B v s) =
      rankOnePencilPoly (B - c • vecMulVec (v k) (v k)) v (s.erase k) := by
  rw [rankOnePencilPoly_def, AlgHom.map_det]
  change ((diagonal (fun _ ↦ (MvPolynomial.X none : MvPolynomial (Option ι) ℂ)) -
      B.map ((MvPolynomial.C (σ := Option ι) (R := ℂ)).comp Complex.ofRealHom) +
      ∑ i ∈ s, (MvPolynomial.X (some i) : MvPolynomial (Option ι) ℂ) •
        (vecMulVec (v i) (v i)).map
          ((MvPolynomial.C (σ := Option ι) (R := ℂ)).comp Complex.ofRealHom)).map
      (MvPolynomial.coordSpecialize (some k) (c : ℂ))).det =
    rankOnePencilPoly (B - c • vecMulVec (v k) (v k)) v (s.erase k)
  rw [map_coordSpecialize_pencil, rankOnePencilPoly_def]
  congr 1
  refine Matrix.ext fun a b ↦ ?_
  have hsplit :
      ((∑ i ∈ s, (if i = k then MvPolynomial.C (c : ℂ) else MvPolynomial.X (some i)) •
          (vecMulVec (v i) (v i)).map
            ((MvPolynomial.C (σ := Option ι) (R := ℂ)).comp Complex.ofRealHom)) :
          Matrix n n (MvPolynomial (Option ι) ℂ)) a b =
        MvPolynomial.C (c : ℂ) *
            ((vecMulVec (v k) (v k)).map
              ((MvPolynomial.C (σ := Option ι) (R := ℂ)).comp Complex.ofRealHom) a b) +
          ((∑ i ∈ s.erase k, (MvPolynomial.X (some i) : MvPolynomial (Option ι) ℂ) •
            (vecMulVec (v i) (v i)).map
              ((MvPolynomial.C (σ := Option ι) (R := ℂ)).comp Complex.ofRealHom)) :
            Matrix n n (MvPolynomial (Option ι) ℂ)) a b := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.add_sum_erase s _ hk]
    simp only [↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [(Finset.mem_erase.mp hi).1]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, RingHom.comp_apply,
    Complex.ofRealHom_eq_coe] at hsplit ⊢
  rw [hsplit]
  simp only [Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Complex.ofReal_sub,
    Complex.ofReal_mul, map_sub, map_mul]
  ring

/-- Specializing `some k` to `0` erases `k` from the index finset `s`. -/
@[simp]
theorem coordSpecialize_rankOnePencilPoly_zero (B : Matrix n n ℝ) (v : ι → n → ℝ)
    (s : Finset ι) (k : ι) :
    MvPolynomial.coordSpecialize (some k) 0 (rankOnePencilPoly B v s) =
      rankOnePencilPoly B v (s.erase k) := by
  by_cases hk : k ∈ s
  · simpa using coordSpecialize_rankOnePencilPoly_of_mem B v hk 0
  · rw [Finset.erase_eq_of_notMem hk]
    exact coordSpecialize_rankOnePencilPoly_of_notMem B v hk 0

/-- Specializing `some k` to `-1` when `k ∈ s` shifts `B` to `B + vecMulVec (v k) (v k)` and
erases `k` from `s`. -/
theorem coordSpecialize_rankOnePencilPoly_neg_one (B : Matrix n n ℝ) (v : ι → n → ℝ)
    {s : Finset ι} {k : ι} (hk : k ∈ s) :
    MvPolynomial.coordSpecialize (some k) (-1) (rankOnePencilPoly B v s) =
      rankOnePencilPoly (B + vecMulVec (v k) (v k)) v (s.erase k) := by
  have h := coordSpecialize_rankOnePencilPoly_of_mem B v hk (-1)
  simpa [sub_eq_add_neg, neg_smul] using h

end CoordSpecialize

omit [Fintype n] [DecidableEq n] in
private lemma isHermitian_map_ofReal {B : Matrix n n ℝ} (hB : B.IsSymm) :
    (B.map Complex.ofRealHom).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.star_def,
    Complex.conj_ofReal, hB.apply j i]

omit [DecidableEq n] in
private lemma star_dotProduct_self_eq_sum_normSq (w : n → ℂ) :
    star w ⬝ᵥ w = ((∑ a : n, Complex.normSq (w a) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mul_comm, Complex.mul_conj]

omit [DecidableEq n] in
private lemma star_dotProduct_vecMulVec_mulVec (u : n → ℝ) (w : n → ℂ) :
    star w ⬝ᵥ ((vecMulVec u u).map Complex.ofRealHom *ᵥ w) =
      ((Complex.normSq (∑ a : n, (u a : ℂ) * w a) : ℝ) : ℂ) := by
  let z : ℂ := ∑ a : n, (u a : ℂ) * w a
  have hsum : star w ⬝ᵥ ((vecMulVec u u).map Complex.ofRealHom *ᵥ w) = starRingEnd ℂ z * z := by
    simp only [dotProduct, mulVec, Matrix.map_apply, vecMulVec_apply, Complex.ofRealHom_eq_coe,
      Pi.star_apply, Complex.star_def, map_sum, map_mul, Complex.conj_ofReal, z,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hsum, mul_comm, Complex.mul_conj]

/-- **Upper-half-plane stability of symmetric rank-one matrix pencils.**
If `B : Matrix n n ℝ` is symmetric, then `rankOnePencilPoly B v s` has no zero with all
coordinates in `{z : ℂ | 0 < z.im}`. -/
theorem IsSymm.isHalfPlaneStable_rankOnePencilPoly {B : Matrix n n ℝ} (hB : B.IsSymm)
    (v : ι → n → ℝ) (s : Finset ι) :
    (rankOnePencilPoly B v s).IsHalfPlaneStable := by
  refine MvPolynomial.isHalfPlaneStable_iff_forall.mpr fun z hz hzero ↦ ?_
  rw [eval_rankOnePencilPoly] at hzero
  let M : Matrix n n ℂ :=
    diagonal (fun _ ↦ z none) - B.map Complex.ofRealHom +
      ∑ i ∈ s, z (some i) • (vecMulVec (v i) (v i)).map Complex.ofRealHom
  change M.det = 0 at hzero
  have hnot_inj : ¬ Function.Injective M.mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, hzero]
    exact not_isUnit_zero
  obtain ⟨w₁, w₂, hmw, hne⟩ := Function.not_injective_iff.mp hnot_inj
  let w : n → ℂ := w₁ - w₂
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr hne
  have hMw : M *ᵥ w = 0 := by
    dsimp [w]
    rw [Matrix.mulVec_sub, hmw, sub_self]
  have him_zero : (star w ⬝ᵥ (M *ᵥ w)).im = 0 := by
    rw [hMw, dotProduct_zero, Complex.zero_im]
  have hdiag : (star w ⬝ᵥ (diagonal (fun _ ↦ z none) *ᵥ w)).im =
      (z none).im * ∑ a : n, Complex.normSq (w a) := by
    rw [show diagonal (fun _ ↦ z none) *ᵥ w = z none • w from by ext i; simp, dotProduct_smul,
      smul_eq_mul, star_dotProduct_self_eq_sum_normSq, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add, mul_comm]
  have hBim : (star w ⬝ᵥ (B.map Complex.ofRealHom *ᵥ w)).im = 0 := by
    simpa using (isHermitian_map_ofReal hB).im_star_dotProduct_mulVec_self w
  have hsum_nonneg :
      0 ≤ (star w ⬝ᵥ ((∑ i ∈ s, z (some i) •
        (vecMulVec (v i) (v i)).map Complex.ofRealHom) *ᵥ w)).im := by
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.im_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, star_dotProduct_vecMulVec_mulVec,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    exact mul_nonneg (hz (some i)).le (Complex.normSq_nonneg _)
  have hsplit : (star w ⬝ᵥ (M *ᵥ w)).im =
      (star w ⬝ᵥ (diagonal (fun _ ↦ z none) *ᵥ w)).im -
        (star w ⬝ᵥ (B.map Complex.ofRealHom *ᵥ w)).im +
        (star w ⬝ᵥ ((∑ i ∈ s, z (some i) •
          (vecMulVec (v i) (v i)).map Complex.ofRealHom) *ᵥ w)).im := by
    dsimp [M]
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub,
      Complex.add_im, Complex.sub_im]
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hw_ne
  have hnorm_pos : 0 < ∑ a : n, Complex.normSq (w a) :=
    Finset.sum_pos' (fun a _ ↦ Complex.normSq_nonneg (w a))
      ⟨a₀, Finset.mem_univ a₀, Complex.normSq_pos.mpr ha₀⟩
  have hpos : 0 < (z none).im * ∑ a : n, Complex.normSq (w a) :=
    mul_pos (hz none) hnorm_pos
  linarith

private lemma degreeOf_zsmul_le {σ R : Type*} [CommRing R] (x : σ) (m : ℤ)
    (f : MvPolynomial σ R) : (m • f).degreeOf x ≤ f.degreeOf x := by
  rw [zsmul_eq_mul]
  exact MvPolynomial.degreeOf_C_mul_le f x (m : R)

private lemma degreeOf_neg_eq {σ R : Type*} [CommRing R] (x : σ)
    (f : MvPolynomial σ R) : (-f).degreeOf x = f.degreeOf x := by
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup, MvPolynomial.support_neg]

private lemma degreeOf_sub_le {σ R : Type*} [CommRing R] (x : σ)
    (f g : MvPolynomial σ R) :
    (f - g).degreeOf x ≤ max (f.degreeOf x) (g.degreeOf x) := by
  rw [sub_eq_add_neg, ← degreeOf_neg_eq x g]
  exact MvPolynomial.degreeOf_add_le x f (-g)

private lemma degreeOf_det_le_of_col {α σ R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (A : Matrix α α (MvPolynomial σ R)) (x : σ) (c : α)
    (hc : ∀ i, (A i c).degreeOf x ≤ 1)
    (hother : ∀ i j, j ≠ c → (A i j).degreeOf x = 0) :
    A.det.degreeOf x ≤ 1 := by
  rw [Matrix.det_apply]
  refine (MvPolynomial.degreeOf_sum_le x Finset.univ _).trans (Finset.sup_le fun σ _ ↦ ?_)
  refine (degreeOf_zsmul_le x _ _).trans ?_
  refine (MvPolynomial.degreeOf_prod_le x Finset.univ _).trans ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
  have hrest : ∑ q ∈ Finset.univ.erase c, (A (σ q) q).degreeOf x = 0 :=
    Finset.sum_eq_zero fun q hq ↦ hother (σ q) q (Finset.mem_erase.mp hq).1
  rw [hrest, add_zero]
  exact hc (σ c)

private lemma degreeOf_det_eq_zero_of_forall {α σ R : Type*} [Fintype α] [DecidableEq α]
    [CommRing R] (A : Matrix α α (MvPolynomial σ R)) (x : σ)
    (h : ∀ i j, (A i j).degreeOf x = 0) :
    A.det.degreeOf x = 0 := by
  rw [Matrix.det_apply]
  refine Nat.eq_zero_of_le_zero ?_
  refine (MvPolynomial.degreeOf_sum_le x Finset.univ _).trans (Finset.sup_le fun σ _ ↦ ?_)
  refine (degreeOf_zsmul_le x _ _).trans ?_
  refine (MvPolynomial.degreeOf_prod_le x Finset.univ _).trans ?_
  simp [h]

omit [Fintype n] in
private lemma degreeOf_pencilBase_eq_zero (B : Matrix n n ℝ) (v : ι → n → ℝ) (s : Finset ι)
    (k : ι) (hk : k ∉ s) (a b : n) :
    (((diagonal (fun _ ↦ (MvPolynomial.X none : MvPolynomial (Option ι) ℂ)) -
        B.map ((MvPolynomial.C (σ := Option ι) (R := ℂ)).comp Complex.ofRealHom) +
        ∑ i ∈ s, (MvPolynomial.X (some i) : MvPolynomial (Option ι) ℂ) •
          (vecMulVec (v i) (v i)).map
            ((MvPolynomial.C (σ := Option ι) (R := ℂ)).comp Complex.ofRealHom)) :
          Matrix n n (MvPolynomial (Option ι) ℂ)) a b).degreeOf
        (some k) = 0 := by
  classical
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.sum_apply]
  refine Nat.eq_zero_of_le_zero ?_
  refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
    · split_ifs
      · simp [MvPolynomial.degreeOf_X_of_ne (Option.some_ne_none k)]
      · simp
    · simp
  · refine (MvPolynomial.degreeOf_sum_le _ s _).trans (Finset.sup_le fun i hi ↦ ?_)
    have hik : i ≠ k := fun h ↦ hk (h ▸ hi)
    have hne : (some k : Option ι) ≠ some i := fun h ↦ hik (Option.some.inj h).symm
    rw [Matrix.smul_apply, smul_eq_mul]
    refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    simp [MvPolynomial.degreeOf_X_of_ne hne]

/-- **Multiaffine property of `Matrix.rankOnePencilPoly`**: every perturbation variable
`some k` appears with partial degree at most `1`. -/
theorem degreeOf_rankOnePencilPoly_le_one (B : Matrix n n ℝ) (v : ι → n → ℝ) (s : Finset ι)
    (k : ι) :
    (rankOnePencilPoly B v s).degreeOf (some k) ≤ 1 := by
  classical
  let d0 : Matrix n n (MvPolynomial (Option ι) ℂ) :=
    diagonal (fun _ ↦ (MvPolynomial.X none : MvPolynomial (Option ι) ℂ)) -
      B.map ((MvPolynomial.C (σ := Option ι) (R := ℂ)).comp Complex.ofRealHom)
  let base : Matrix n n (MvPolynomial (Option ι) ℂ) :=
    d0 + ∑ i ∈ s.erase k, (MvPolynomial.X (some i) : MvPolynomial (Option ι) ℂ) •
      (vecMulVec (v i) (v i)).map
        ((MvPolynomial.C (σ := Option ι) (R := ℂ)).comp Complex.ofRealHom)
  have hbase_deg : ∀ a b, (base a b).degreeOf (some k) = 0 :=
    degreeOf_pencilBase_eq_zero B v (s.erase k) k (Finset.notMem_erase k s)
  by_cases hk : k ∈ s
  · let u : n → MvPolynomial (Option ι) ℂ := fun a ↦ MvPolynomial.C (v k a : ℂ)
    let B₁₂ : Matrix Unit n (MvPolynomial (Option ι) ℂ) := Matrix.of fun _ j ↦ -(u j)
    let C₂₁ : Matrix n Unit (MvPolynomial (Option ι) ℂ) :=
      Matrix.of fun i _ ↦ MvPolynomial.X (some k) * u i
    have hmul : base - C₂₁ * B₁₂ =
        d0 + ∑ i ∈ s, (MvPolynomial.X (some i) : MvPolynomial (Option ι) ℂ) •
          (vecMulVec (v i) (v i)).map
            ((MvPolynomial.C (σ := Option ι) (R := ℂ)).comp Complex.ofRealHom) := by
      refine Matrix.ext fun a b ↦ ?_
      have hcb : (C₂₁ * B₁₂) a b = -(MvPolynomial.X (some k) * (u a * u b)) := by
        simp only [Matrix.mul_apply, Fintype.sum_unique, B₁₂, C₂₁, Matrix.of_apply, mul_neg]
        ring
      have hterm :
          ((MvPolynomial.X (some k) : MvPolynomial (Option ι) ℂ) •
              (vecMulVec (v k) (v k)).map
                ((MvPolynomial.C (σ := Option ι) (R := ℂ)).comp Complex.ofRealHom)) a b =
            MvPolynomial.X (some k) * (u a * u b) := by
        simp [u, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
      have hsum :
          ((∑ i ∈ s, (MvPolynomial.X (some i) : MvPolynomial (Option ι) ℂ) •
              (vecMulVec (v i) (v i)).map
                ((MvPolynomial.C (σ := Option ι) (R := ℂ)).comp Complex.ofRealHom)) :
              Matrix n n (MvPolynomial (Option ι) ℂ)) a b =
            ((MvPolynomial.X (some k) : MvPolynomial (Option ι) ℂ) •
                (vecMulVec (v k) (v k)).map
                  ((MvPolynomial.C (σ := Option ι) (R := ℂ)).comp Complex.ofRealHom)) a b +
              ((∑ i ∈ s.erase k, (MvPolynomial.X (some i) : MvPolynomial (Option ι) ℂ) •
                (vecMulVec (v i) (v i)).map
                  ((MvPolynomial.C (σ := Option ι) (R := ℂ)).comp Complex.ofRealHom)) :
                Matrix n n (MvPolynomial (Option ι) ℂ)) a b := by
        simp only [Matrix.sum_apply]
        exact (Finset.add_sum_erase s _ hk).symm
      change d0 a b + _ - (C₂₁ * B₁₂) a b = d0 a b + _
      rw [hcb, hsum, hterm]
      ring
    rw [rankOnePencilPoly_def]
    change (d0 + _).det.degreeOf (some k) ≤ 1
    rw [← hmul, ← Matrix.det_fromBlocks_one₁₁ B₁₂ C₂₁ base]
    refine degreeOf_det_le_of_col (Matrix.fromBlocks 1 B₁₂ C₂₁ base) (some k) (Sum.inl ())
      (fun p ↦ ?_) (fun p q hq ↦ ?_)
    · cases p with
      | inl _ => simp
      | inr i =>
        simp only [Matrix.fromBlocks_apply₂₁, C₂₁, Matrix.of_apply]
        refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
        simp [u]
    · cases q with
      | inl _ => exact absurd rfl hq
      | inr j =>
        cases p with
        | inl _ =>
          simp only [Matrix.fromBlocks_apply₁₂, B₁₂, Matrix.of_apply, degreeOf_neg_eq]
          simp [u]
        | inr i =>
          simp only [Matrix.fromBlocks_apply₂₂]
          exact hbase_deg i j
  · have hEq : rankOnePencilPoly B v s = base.det := by
      dsimp only [base, d0]
      rw [rankOnePencilPoly_def, Finset.erase_eq_of_notMem hk]
    rw [hEq]
    exact (degreeOf_det_eq_zero_of_forall base (some k) hbase_deg).trans_le (Nat.zero_le 1)

end RankOnePencil

end Matrix

/-! ### 2. Multiaffine Binary Lieb--Sokal Lemma -/

namespace MvPolynomial

section BinaryLiebSokal

private lemma subsetSpecialize_pair_zero {ι : Type*} [DecidableEq ι] (i₀ i₁ : ι)
    (f : MvPolynomial ι ℂ) :
    subsetSpecialize {i₀, i₁} 0 f =
      MvPolynomial.coordSpecialize i₀ 0 (MvPolynomial.coordSpecialize i₁ 0 f) := by
  rw [show ({i₀, i₁} : Finset ι) = insert i₀ (insert i₁ ∅) from rfl,
    subsetSpecialize_insert, subsetSpecialize_insert, subsetSpecialize_empty]
  rfl

private lemma pderiv_monomial_of_le_one {ι : Type*} (m : ι →₀ ℕ) (c : ℂ)
    {i : ι} (hm : m i ≤ 1) :
    pderiv i (monomial m c) = if m i = 1 then monomial (m.erase i) c else 0 := by
  classical
  rw [pderiv_monomial]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with h0 | h1
  · simp [h0]
  · simp only [h1, Nat.cast_one, mul_one, ↓reduceIte]
    refine congrArg (fun e ↦ monomial e c) (Finsupp.ext fun j ↦ ?_)
    by_cases hji : j = i
    · subst hji; simp [h1]
    · simp [hji]

private lemma erase_erase_comm {ι : Type*} (m : ι →₀ ℕ) (i₀ i₁ : ι) :
    (m.erase i₀).erase i₁ = (m.erase i₁).erase i₀ := by
  classical
  ext j
  simp only [Finsupp.erase_apply]
  by_cases hj₀ : j = i₀ <;> by_cases hj₁ : j = i₁ <;> simp [hj₀, hj₁]

private lemma subsetSpecialize_pderiv_binary_monomial {ι : Type*} [DecidableEq ι]
    {i₀ i₁ : ι} (hi : i₀ ≠ i₁) {m : ι →₀ ℕ} (hm₀ : m i₀ ≤ 1) (hm₁ : m i₁ ≤ 1) (c : ℂ)
    (p : ℝ) :
    subsetSpecialize {i₀, i₁} 0
        (monomial m c - C (p : ℂ) * pderiv i₀ (monomial m c) -
          C (1 - p : ℂ) * pderiv i₁ (monomial m c)) =
      C (p : ℂ) * MvPolynomial.coordSpecialize i₀ (-1)
          (MvPolynomial.coordSpecialize i₁ 0 (monomial m c)) +
        C (1 - p : ℂ) * MvPolynomial.coordSpecialize i₀ 0
          (MvPolynomial.coordSpecialize i₁ (-1) (monomial m c)) := by
  rw [map_sub, map_sub, map_mul, map_mul, algHom_C, algHom_C]
  rw [pderiv_monomial_of_le_one m c hm₀, pderiv_monomial_of_le_one m c hm₁]
  rw [subsetSpecialize_pair_zero, subsetSpecialize_pair_zero, subsetSpecialize_pair_zero]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm₀ with h0 | h0 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm₁ with h1 | h1
  · have hm'₀ : (m.erase i₁) i₀ = 0 := by simp [hi, h0]
    simp only [h0, h1, Nat.zero_ne_one, ↓reduceIte, mul_zero, map_zero, sub_zero,
      coordSpecialize_monomial, hm'₀, pow_zero, mul_one]
    have her0 : (m.erase i₁).erase i₀ = m := by
      ext j
      simp only [Finsupp.erase_apply]
      by_cases hj₀ : j = i₀
      · subst hj₀; simp [h0]
      · by_cases hj₁ : j = i₁
        · subst hj₁; simp [hj₀, h1]
        · simp [hj₀, hj₁]
    rw [her0, ← add_mul, ← map_add]
    simp
  · have hm' : (m.erase i₁) i₀ = 0 := by simp [hi, h0]
    simp [h0, h1, hm', coordSpecialize_monomial]
  · have hm' : (m.erase i₀) i₁ = 0 := by simp [hi.symm, h1]
    simp [h0, h1, hm', coordSpecialize_monomial]
  · have hm'₀ : (m.erase i₁) i₀ = 1 := by simp [hi, h0]
    have hm'₁ : (m.erase i₀) i₁ = 1 := by simp [hi.symm, h1]
    simp [h0, h1, hm'₀, hm'₁, coordSpecialize_monomial, erase_erase_comm]

/-- **Multiaffine binary differentiation-specialization identity**: when `f` has degree at most
`1` in distinct variables `i₀ ≠ i₁`, setting `{i₀, i₁}` to `0` in
`f - p ∂_{i₀} f - (1 - p) ∂_{i₁} f` equals the convex combination
`p f|_{i₀=-1, i₁=0} + (1 - p) f|_{i₀=0, i₁=-1}`. -/
theorem subsetSpecialize_pderiv_binary_eq {ι : Type*} [DecidableEq ι]
    {f : MvPolynomial ι ℂ} {i₀ i₁ : ι} (hi : i₀ ≠ i₁)
    (hdeg₀ : f.degreeOf i₀ ≤ 1) (hdeg₁ : f.degreeOf i₁ ≤ 1) (p : ℝ) :
    subsetSpecialize {i₀, i₁} 0
        (f - C (p : ℂ) * pderiv i₀ f - C (1 - p : ℂ) * pderiv i₁ f) =
      C (p : ℂ) * MvPolynomial.coordSpecialize i₀ (-1)
          (MvPolynomial.coordSpecialize i₁ 0 f) +
        C (1 - p : ℂ) * MvPolynomial.coordSpecialize i₀ 0
          (MvPolynomial.coordSpecialize i₁ (-1) f) := by
  have hf : f = ∑ m ∈ f.support, monomial m (f.coeff m) := f.as_sum
  rw [hf]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm₀ : m i₀ ≤ 1 := (monomial_le_degreeOf i₀ hm).trans hdeg₀
  have hm₁ : m i₁ ≤ 1 := (monomial_le_degreeOf i₁ hm).trans hdeg₁
  simpa only [map_sub, map_mul, algHom_C] using
    subsetSpecialize_pderiv_binary_monomial hi hm₀ hm₁ (f.coeff m) p

/-- **Multiaffine binary Lieb--Sokal specialization**: if `f : MvPolynomial ι ℂ` is half-plane
stable with `f.degreeOf i₀ ≤ 1`, `f.degreeOf i₁ ≤ 1` (`i₀ ≠ i₁`), and `0 ≤ p ≤ 1`, then
`C (p : ℂ) * coordSpecialize i₀ (-1) (coordSpecialize i₁ 0 f) +`
`C (1 - p : ℂ) * coordSpecialize i₀ 0 (coordSpecialize i₁ (-1) f)` is either `0` or half-plane
stable. -/
theorem IsHalfPlaneStable.binary_specialize_eq_zero_or_isHalfPlaneStable
    {ι : Type*} [DecidableEq ι] {f : MvPolynomial ι ℂ} (hf : f.IsHalfPlaneStable)
    {i₀ i₁ : ι} (hi : i₀ ≠ i₁) (hdeg₀ : f.degreeOf i₀ ≤ 1) (hdeg₁ : f.degreeOf i₁ ≤ 1)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    C (p : ℂ) * MvPolynomial.coordSpecialize i₀ (-1) (MvPolynomial.coordSpecialize i₁ 0 f) +
        C (1 - p : ℂ) * MvPolynomial.coordSpecialize i₀ 0
          (MvPolynomial.coordSpecialize i₁ (-1) f) = 0 ∨
      (C (p : ℂ) * MvPolynomial.coordSpecialize i₀ (-1) (MvPolynomial.coordSpecialize i₁ 0 f) +
        C (1 - p : ℂ) * MvPolynomial.coordSpecialize i₀ 0
          (MvPolynomial.coordSpecialize i₁ (-1) f)).IsHalfPlaneStable := by
  have h1X : (1 + X none : MvPolynomial (Option ι) ℂ).IsHalfPlaneStable := by
    refine isHalfPlaneStable_iff_forall.mpr fun z hz h0 ↦ ?_
    rw [map_add, map_one, eval_X] at h0
    have him : 0 < (1 + z none).im := by simpa using hz none
    rw [h0, Complex.zero_im] at him
    exact lt_irrefl 0 him
  have hlift : (MvPolynomial.rename some f + X none * MvPolynomial.rename some f :
      MvPolynomial (Option ι) ℂ).IsHalfPlaneStable := by
    rw [show MvPolynomial.rename some f + X none * MvPolynomial.rename some f =
        (1 + X none) * MvPolynomial.rename some f by ring,
      isHalfPlaneStable_mul_iff]
    exact ⟨h1X, hf.rename some⟩
  let v : ι → ℝ := fun i ↦ if i = i₀ then p else 1 - p
  have hv : ∀ i ∈ ({i₀, i₁} : Finset ι), 0 ≤ v i := fun i hi_mem ↦ by
    rcases Finset.mem_insert.mp hi_mem with rfl | hi_mem
    · simpa [v] using hp₀
    · rw [Finset.mem_singleton] at hi_mem
      subst hi_mem
      simpa [v, hi.symm] using sub_nonneg.mpr hp₁
  have hsum : (∑ i ∈ ({i₀, i₁} : Finset ι), C (v i : ℂ) * pderiv i f) =
      C (p : ℂ) * pderiv i₀ f + C (1 - p : ℂ) * pderiv i₁ f := by
    rw [Finset.sum_pair hi]
    simp [v, hi.symm]
  have hls := lieb_sokal_sum hlift {i₀, i₁} hv
  rw [hsum, ← sub_sub] at hls
  rw [← subsetSpecialize_pderiv_binary_eq hi hdeg₀ hdeg₁ p]
  rcases hls with h0 | hst
  · exact Or.inl (by rw [h0, map_zero])
  · have hsp := hst.subsetSpecialize_real_eq_zero_or_isHalfPlaneStable {i₀, i₁} (0 : ι → ℝ)
    simpa [Pi.zero_def] using hsp

end BinaryLiebSokal

end MvPolynomial

/-! ### 3. Binary Mixed Characteristic Polynomials and Real Splitting -/

namespace Matrix

section BinaryMixedCharpoly

section EquivHelpers

variable {ι : Type*} [DecidableEq ι]

private def insertBoolEquiv {k : ι} {s : Finset ι} (hk : k ∉ s) :
    (↥(insert k s) → Bool) ≃ Bool × (↥s → Bool) where
  toFun σ := (σ ⟨k, Finset.mem_insert_self k s⟩, fun i ↦ σ ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
  invFun bt i :=
    if h : i.1 = k then bt.1 else bt.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
  left_inv σ := by
    ext i
    by_cases h : i.1 = k
    · simp only [dite_eq_left h]
      exact congrArg σ (Subtype.ext h.symm)
    · simp [h]
  right_inv bt := by
    rcases bt with ⟨b, τ⟩
    refine Prod.ext (by simp) (funext fun i ↦ ?_)
    have hik : i.1 ≠ k := fun h ↦ hk (h ▸ i.2)
    simp [hik]

private def insertSubtypeEquiv {k : ι} {s : Finset ι} (hk : k ∉ s) :
    ↥(insert k s) ≃ Option ↥s where
  toFun i :=
    if h : i.1 = k then none else some ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
  invFun
    | none => ⟨k, Finset.mem_insert_self k s⟩
    | some i => ⟨i.1, Finset.mem_insert_of_mem i.2⟩
  left_inv i := by
    by_cases h : i.1 = k
    · simp only [dite_eq_left h]
      exact Subtype.ext h.symm
    · simp [h]
  right_inv x := by
    cases x with
    | none => simp
    | some i =>
      have hik : i.1 ≠ k := fun h ↦ hk (h ▸ i.2)
      simp [hik]

private lemma prod_insert_bool_weight {k : ι} {s : Finset ι} (hk : k ∉ s) (p : ι → ℝ)
    (b : Bool) (τ : s → Bool) :
    (∏ i : ↥(insert k s),
        if (insertBoolEquiv hk).symm (b, τ) i then p i.1 else 1 - p i.1) =
      (if b then p k else 1 - p k) * (∏ i : s, if τ i then p i.1 else 1 - p i.1) := by
  rw [Fintype.prod_equiv (insertSubtypeEquiv hk) _ (fun x ↦
    match x with
    | none => if b then p k else 1 - p k
    | some i => if τ i then p i.1 else 1 - p i.1)]
  · simp [Fintype.prod_option]
  · intro i
    by_cases h : i.1 = k <;> simp [insertSubtypeEquiv, insertBoolEquiv, h]

private lemma sum_insert_bool_vecMulVec {n : Type*} {k : ι} {s : Finset ι} (hk : k ∉ s)
    (r : ι → Bool → n → ℝ) (b : Bool) (τ : s → Bool) :
    (∑ i : ↥(insert k s),
        vecMulVec (r i.1 ((insertBoolEquiv hk).symm (b, τ) i))
          (r i.1 ((insertBoolEquiv hk).symm (b, τ) i))) =
      vecMulVec (r k b) (r k b) + ∑ i : s, vecMulVec (r i.1 (τ i)) (r i.1 (τ i)) := by
  rw [Fintype.sum_equiv (insertSubtypeEquiv hk) _ (fun x ↦
    match x with
    | none => vecMulVec (r k b) (r k b)
    | some i => vecMulVec (r i.1 (τ i)) (r i.1 (τ i)))]
  · simp [Fintype.sum_option]
  · intro i
    by_cases h : i.1 = k <;> simp [insertSubtypeEquiv, insertBoolEquiv, h]

end EquivHelpers

variable {ι n : Type*} [DecidableEq ι] [Fintype n] [DecidableEq n]

/-- The **binary mixed characteristic polynomial** of `B : Matrix n n ℝ` with binary rank-one
vector pairs `r : ι → Bool → n → ℝ`, weights `p : ι → ℝ`, and index finset `s : Finset ι`:
`∑ σ : (s → Bool), C (∏ i : s, if σ i then p i.1 else 1 - p i.1) *`
`(B + ∑ i : s, vecMulVec (r i.1 (σ i)) (r i.1 (σ i))).charpoly`. -/
noncomputable def binaryMixedCharpoly (B : Matrix n n ℝ) (r : ι → Bool → n → ℝ) (p : ι → ℝ)
    (s : Finset ι) : Polynomial ℝ :=
  ∑ σ : (s → Bool),
    Polynomial.C (∏ i : s, if σ i then p i.1 else 1 - p i.1) *
      (B + ∑ i : s, vecMulVec (r i.1 (σ i)) (r i.1 (σ i))).charpoly

/-- Definitional unfolding of `Matrix.binaryMixedCharpoly`. -/
theorem binaryMixedCharpoly_def (B : Matrix n n ℝ) (r : ι → Bool → n → ℝ) (p : ι → ℝ)
    (s : Finset ι) :
    binaryMixedCharpoly B r p s =
      ∑ σ : (s → Bool),
        Polynomial.C (∏ i : s, if σ i then p i.1 else 1 - p i.1) *
          (B + ∑ i : s, vecMulVec (r i.1 (σ i)) (r i.1 (σ i))).charpoly := by
  rfl

/-- At `s = ∅`, `Matrix.binaryMixedCharpoly` equals `B.charpoly`. -/
@[simp]
theorem binaryMixedCharpoly_empty (B : Matrix n n ℝ) (r : ι → Bool → n → ℝ) (p : ι → ℝ) :
    binaryMixedCharpoly B r p ∅ = B.charpoly := by
  rw [binaryMixedCharpoly_def, Fintype.sum_unique]
  simp [Finset.univ_eq_empty]

/-- Insertion recurrence for `Matrix.binaryMixedCharpoly`: inserting `k ∉ s` splits the
mixed characteristic polynomial into a convex combination of two shifted mixed characteristic
polynomials. -/
theorem binaryMixedCharpoly_insert (B : Matrix n n ℝ) (r : ι → Bool → n → ℝ) (p : ι → ℝ)
    {k : ι} {s : Finset ι} (hk : k ∉ s) :
    binaryMixedCharpoly B r p (insert k s) =
      Polynomial.C (p k) *
          binaryMixedCharpoly (B + vecMulVec (r k true) (r k true)) r p s +
        Polynomial.C (1 - p k) *
          binaryMixedCharpoly (B + vecMulVec (r k false) (r k false)) r p s := by
  rw [binaryMixedCharpoly_def]
  rw [Fintype.sum_equiv (insertBoolEquiv hk) _ (fun bt : Bool × (s → Bool) ↦
    Polynomial.C ((if bt.1 then p k else 1 - p k) *
        ∏ i : s, if bt.2 i then p i.1 else 1 - p i.1) *
      ((B + vecMulVec (r k bt.1) (r k bt.1)) +
        ∑ i : s, vecMulVec (r i.1 (bt.2 i)) (r i.1 (bt.2 i))).charpoly)]
  · rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, map_mul, mul_assoc]
    simp_rw [← Finset.mul_sum, binaryMixedCharpoly_def]
  · intro σ
    have hinv : (insertBoolEquiv hk).symm (insertBoolEquiv hk σ) = σ :=
      (insertBoolEquiv hk).left_inv σ
    have hw := prod_insert_bool_weight hk p (insertBoolEquiv hk σ).1 (insertBoolEquiv hk σ).2
    have hm := sum_insert_bool_vecMulVec hk r (insertBoolEquiv hk σ).1 (insertBoolEquiv hk σ).2
    rw [hinv] at hw hm
    rw [hw, hm, add_assoc]

/-- The binary product weights in `Matrix.binaryMixedCharpoly` sum unconditionally to `1`. -/
theorem sum_binaryWeights_eq_one (p : ι → ℝ) (s : Finset ι) :
    ∑ σ : (s → Bool), (∏ i : s, if σ i then p i.1 else 1 - p i.1) = 1 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Fintype.sum_unique]
    simp [Finset.univ_eq_empty]
  | insert k s hk ih =>
    rw [Fintype.sum_equiv (insertBoolEquiv hk) _ (fun bt : Bool × (s → Bool) ↦
      (if bt.1 then p k else 1 - p k) * ∏ i : s, if bt.2 i then p i.1 else 1 - p i.1)]
    · rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [Bool.false_eq_true, ↓reduceIte, ← Finset.mul_sum, ih, mul_one]
      ring
    · intro σ
      have hinv : (insertBoolEquiv hk).symm (insertBoolEquiv hk σ) = σ :=
        (insertBoolEquiv hk).left_inv σ
      have hw := prod_insert_bool_weight hk p (insertBoolEquiv hk σ).1 (insertBoolEquiv hk σ).2
      rwa [hinv] at hw

private theorem monic_and_natDegree_binaryMixedCharpoly (r : ι → Bool → n → ℝ) (p : ι → ℝ)
    (s : Finset ι) :
    ∀ B : Matrix n n ℝ,
      (binaryMixedCharpoly B r p s).Monic ∧
        (binaryMixedCharpoly B r p s).natDegree = Fintype.card n := by
  induction s using Finset.induction_on with
  | empty =>
    intro B
    rw [binaryMixedCharpoly_empty]
    exact ⟨Matrix.charpoly_monic B, Matrix.charpoly_natDegree_eq_dim B⟩
  | insert k s hk ih =>
    intro B
    rw [binaryMixedCharpoly_insert B r p hk]
    obtain ⟨hm₁, hd₁⟩ := ih (B + vecMulVec (r k true) (r k true))
    obtain ⟨hm₂, hd₂⟩ := ih (B + vecMulVec (r k false) (r k false))
    let P₁ := binaryMixedCharpoly (B + vecMulVec (r k true) (r k true)) r p s
    let P₂ := binaryMixedCharpoly (B + vecMulVec (r k false) (r k false)) r p s
    let d := Fintype.card n
    let Q := Polynomial.C (p k) * P₁ + Polynomial.C (1 - p k) * P₂
    have hcoeff_gt : ∀ m, d < m → Q.coeff m = 0 := fun m hm ↦ by
      have h1 : P₁.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hd₁.symm ▸ hm)
      have h2 : P₂.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hd₂.symm ▸ hm)
      dsimp only [Q]
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, h1, h2]
      ring
    have hcoeff_d : Q.coeff d = 1 := by
      have h1 : P₁.coeff d = 1 := by
        dsimp [d]
        rw [← hd₁]
        exact hm₁.leadingCoeff
      have h2 : P₂.coeff d = 1 := by
        dsimp [d]
        rw [← hd₂]
        exact hm₂.leadingCoeff
      dsimp only [Q]
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, h1, h2]
      ring
    have hdeg_le : Q.natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_gt
    have hd_le : d ≤ Q.natDegree := Polynomial.le_natDegree_of_ne_zero (by simp [hcoeff_d])
    have hdeg : Q.natDegree = d := le_antisymm hdeg_le hd_le
    have hmonic : Q.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff_d]
    exact ⟨hmonic, hdeg⟩

/-- `Matrix.binaryMixedCharpoly B r p s` is unconditionally monic for every weight function
`p : ι → ℝ`. -/
theorem monic_binaryMixedCharpoly (B : Matrix n n ℝ) (r : ι → Bool → n → ℝ) (p : ι → ℝ)
    (s : Finset ι) : (binaryMixedCharpoly B r p s).Monic :=
  (monic_and_natDegree_binaryMixedCharpoly r p s B).1

/-- `Matrix.binaryMixedCharpoly B r p s` has degree equal to `Fintype.card n`. -/
@[simp]
theorem natDegree_binaryMixedCharpoly (B : Matrix n n ℝ) (r : ι → Bool → n → ℝ) (p : ι → ℝ)
    (s : Finset ι) : (binaryMixedCharpoly B r p s).natDegree = Fintype.card n :=
  (monic_and_natDegree_binaryMixedCharpoly r p s B).2

/-- `Matrix.binaryMixedCharpoly B r p s` is always nonzero. -/
@[simp]
theorem binaryMixedCharpoly_ne_zero (B : Matrix n n ℝ) (r : ι → Bool → n → ℝ) (p : ι → ℝ)
    (s : Finset ι) : binaryMixedCharpoly B r p s ≠ 0 :=
  (monic_binaryMixedCharpoly B r p s).ne_zero

private noncomputable def partiallyMixedPencil (B : Matrix n n ℝ) (r : ι → Bool → n → ℝ)
    (p : ι → ℝ) (t u : Finset ι) : MvPolynomial (Option (ι × Bool)) ℂ :=
  ∑ σ : (t → Bool),
    MvPolynomial.C ((∏ i : t, if σ i then p i.1 else 1 - p i.1 : ℝ) : ℂ) *
      rankOnePencilPoly (B + ∑ i : t, vecMulVec (r i.1 (σ i)) (r i.1 (σ i)))
        (fun ib : ι × Bool ↦ r ib.1 ib.2) (u ×ˢ Finset.univ)

private lemma partiallyMixedPencil_empty_left (B : Matrix n n ℝ) (r : ι → Bool → n → ℝ)
    (p : ι → ℝ) (u : Finset ι) :
    partiallyMixedPencil B r p ∅ u =
      rankOnePencilPoly B (fun ib : ι × Bool ↦ r ib.1 ib.2) (u ×ˢ Finset.univ) := by
  rw [partiallyMixedPencil, Fintype.sum_unique]
  simp [Finset.univ_eq_empty]

private lemma partiallyMixedPencil_ne_zero (B : Matrix n n ℝ) (r : ι → Bool → n → ℝ)
    (p : ι → ℝ) (t u : Finset ι) :
    partiallyMixedPencil B r p t u ≠ 0 := by
  intro h0
  have haev := congrArg
    (MvPolynomial.aeval (Option.elim' Polynomial.X (0 : ι × Bool → Polynomial ℂ))) h0
  rw [map_zero, partiallyMixedPencil, map_sum] at haev
  have heq :
      (∑ σ : (t → Bool),
          MvPolynomial.aeval (Option.elim' Polynomial.X (0 : ι × Bool → Polynomial ℂ))
            (MvPolynomial.C ((∏ i : t, if σ i then p i.1 else 1 - p i.1 : ℝ) : ℂ) *
              rankOnePencilPoly (B + ∑ i : t, vecMulVec (r i.1 (σ i)) (r i.1 (σ i)))
                (fun ib : ι × Bool ↦ r ib.1 ib.2) (u ×ˢ Finset.univ))) =
        (binaryMixedCharpoly B r p t).map (algebraMap ℝ ℂ) := by
    rw [binaryMixedCharpoly_def, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes,
      aeval_optionElim_X_zero_rankOnePencilPoly, Polynomial.map_mul, Polynomial.map_C,
      Complex.coe_algebraMap, Polynomial.algebraMap_eq]
  rw [heq] at haev
  exact ((monic_binaryMixedCharpoly B r p t).map (algebraMap ℝ ℂ)).ne_zero haev

private lemma degreeOf_partiallyMixedPencil_le_one (B : Matrix n n ℝ) (r : ι → Bool → n → ℝ)
    (p : ι → ℝ) (t u : Finset ι) (ib : ι × Bool) :
    (partiallyMixedPencil B r p t u).degreeOf (some ib) ≤ 1 := by
  rw [partiallyMixedPencil]
  refine (MvPolynomial.degreeOf_sum_le _ Finset.univ _).trans (Finset.sup_le fun σ _ ↦ ?_)
  exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (degreeOf_rankOnePencilPoly_le_one _ _ _ _)

private lemma erase_insert_product_bool {k : ι} {u : Finset ι} (hk : k ∉ u)
    {b₁ b₂ : Bool} (hb : b₁ ≠ b₂) :
    (((insert k u ×ˢ (Finset.univ : Finset Bool)).erase (k, b₁)).erase (k, b₂)) =
      u ×ˢ Finset.univ := by
  ext ⟨x, c⟩
  simp only [Finset.mem_erase, ne_eq, Prod.mk.injEq, not_and, Finset.mem_product,
    Finset.mem_insert, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨hc2, hc1, rfl | hxu⟩
    · exfalso
      cases b₁ <;> cases b₂ <;> cases c <;> simp at hb hc1 hc2
    · exact hxu
  · intro hxu
    have hxk : x ≠ k := fun h ↦ hk (h ▸ hxu)
    exact ⟨fun h ↦ absurd h hxk, fun h ↦ absurd h hxk, Or.inr hxu⟩

private lemma binary_specialize_partiallyMixedPencil (B : Matrix n n ℝ) (r : ι → Bool → n → ℝ)
    (p : ι → ℝ) {k : ι} {t u : Finset ι} (hkt : k ∉ t) (hku : k ∉ u) :
    MvPolynomial.C (p k : ℂ) *
        MvPolynomial.coordSpecialize (some (k, true)) (-1)
          (MvPolynomial.coordSpecialize (some (k, false)) 0
            (partiallyMixedPencil B r p t (insert k u))) +
      MvPolynomial.C (1 - p k : ℂ) *
        MvPolynomial.coordSpecialize (some (k, true)) 0
          (MvPolynomial.coordSpecialize (some (k, false)) (-1)
            (partiallyMixedPencil B r p t (insert k u))) =
      partiallyMixedPencil B r p (insert k t) u := by
  let v : ι × Bool → n → ℝ := fun ib ↦ r ib.1 ib.2
  have htrue :
      MvPolynomial.coordSpecialize (some (k, true)) (-1)
          (MvPolynomial.coordSpecialize (some (k, false)) 0
            (partiallyMixedPencil B r p t (insert k u))) =
        ∑ σ : (t → Bool),
          MvPolynomial.C ((∏ i : t, if σ i then p i.1 else 1 - p i.1 : ℝ) : ℂ) *
            rankOnePencilPoly
              (B + vecMulVec (r k true) (r k true) +
                ∑ i : t, vecMulVec (r i.1 (σ i)) (r i.1 (σ i)))
              v (u ×ˢ Finset.univ) := by
    rw [partiallyMixedPencil, map_sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_mul, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes,
      ← MvPolynomial.C_eq_algebraMap]
    congr 1
    rw [coordSpecialize_rankOnePencilPoly_zero]
    have hmem : (k, true) ∈ ((insert k u ×ˢ (Finset.univ : Finset Bool)).erase (k, false)) := by
      simp
    rw [coordSpecialize_rankOnePencilPoly_neg_one _ _ hmem,
      erase_insert_product_bool hku Bool.false_ne_true, add_right_comm]
  have hfalse :
      MvPolynomial.coordSpecialize (some (k, true)) 0
          (MvPolynomial.coordSpecialize (some (k, false)) (-1)
            (partiallyMixedPencil B r p t (insert k u))) =
        ∑ σ : (t → Bool),
          MvPolynomial.C ((∏ i : t, if σ i then p i.1 else 1 - p i.1 : ℝ) : ℂ) *
            rankOnePencilPoly
              (B + vecMulVec (r k false) (r k false) +
                ∑ i : t, vecMulVec (r i.1 (σ i)) (r i.1 (σ i)))
              v (u ×ˢ Finset.univ) := by
    rw [partiallyMixedPencil, map_sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_mul, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes,
      ← MvPolynomial.C_eq_algebraMap]
    congr 1
    have hmem : (k, false) ∈ (insert k u ×ˢ (Finset.univ : Finset Bool)) := by simp
    rw [coordSpecialize_rankOnePencilPoly_neg_one _ _ hmem,
      coordSpecialize_rankOnePencilPoly_zero,
      erase_insert_product_bool hku Bool.false_ne_true, add_right_comm]
  rw [htrue, hfalse, partiallyMixedPencil]
  symm
  rw [Fintype.sum_equiv (insertBoolEquiv hkt) _ (fun bt : Bool × (t → Bool) ↦
    MvPolynomial.C (((if bt.1 then p k else 1 - p k) *
        ∏ i : t, if bt.2 i then p i.1 else 1 - p i.1 : ℝ) : ℂ) *
      rankOnePencilPoly
        (B + vecMulVec (r k bt.1) (r k bt.1) +
          ∑ i : t, vecMulVec (r i.1 (bt.2 i)) (r i.1 (bt.2 i)))
        v (u ×ˢ Finset.univ))]
  · rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_one, map_mul, mul_assoc, Finset.mul_sum]
  · intro σ
    have hinv : (insertBoolEquiv hkt).symm (insertBoolEquiv hkt σ) = σ :=
      (insertBoolEquiv hkt).left_inv σ
    have hw := prod_insert_bool_weight hkt p (insertBoolEquiv hkt σ).1 (insertBoolEquiv hkt σ).2
    have hm := sum_insert_bool_vecMulVec hkt r (insertBoolEquiv hkt σ).1 (insertBoolEquiv hkt σ).2
    rw [hinv] at hw hm
    rw [hw, hm, add_assoc]

private lemma isHalfPlaneStable_partiallyMixedPencil_induction (B : Matrix n n ℝ)
    (r : ι → Bool → n → ℝ) (p : ι → ℝ) (u : Finset ι) :
    ∀ t : Finset ι, Disjoint t u → (∀ i ∈ u, 0 ≤ p i ∧ p i ≤ 1) →
      (partiallyMixedPencil B r p t u).IsHalfPlaneStable →
      (partiallyMixedPencil B r p (t ∪ u) ∅).IsHalfPlaneStable := by
  induction u using Finset.induction_on with
  | empty =>
    intro t _ _ hstab
    simpa using hstab
  | insert k u hku ih =>
    intro t hdisj hp hstab
    have hkt : k ∉ t := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self k u)
    have hdisj' : Disjoint (insert k t) u := by
      rw [Finset.disjoint_insert_left]
      exact ⟨hku, Finset.disjoint_of_subset_right (Finset.subset_insert k u) hdisj⟩
    have hpk := hp k (Finset.mem_insert_self k u)
    have hne : (some (k, true) : Option (ι × Bool)) ≠ some (k, false) := by simp
    have hbin := hstab.binary_specialize_eq_zero_or_isHalfPlaneStable hne
      (degreeOf_partiallyMixedPencil_le_one B r p t (insert k u) (k, true))
      (degreeOf_partiallyMixedPencil_le_one B r p t (insert k u) (k, false))
      hpk.1 hpk.2
    rw [binary_specialize_partiallyMixedPencil B r p hkt hku] at hbin
    have hstab' : (partiallyMixedPencil B r p (insert k t) u).IsHalfPlaneStable :=
      hbin.resolve_left (partiallyMixedPencil_ne_zero B r p (insert k t) u)
    have hres := ih (insert k t) hdisj'
      (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)) hstab'
    rwa [Finset.insert_union, ← Finset.union_insert] at hres

/-- **Complex upper-half-plane stability of binary mixed characteristic polynomials.**
If `B : Matrix n n ℝ` is symmetric and `0 ≤ p i ≤ 1` for all `i ∈ s`, then
`(binaryMixedCharpoly B r p s).map (algebraMap ℝ ℂ)` is half-plane stable. -/
theorem IsSymm.isHalfPlaneStable_map_binaryMixedCharpoly {B : Matrix n n ℝ} (hB : B.IsSymm)
    (r : ι → Bool → n → ℝ) {p : ι → ℝ} {s : Finset ι}
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) :
    ((binaryMixedCharpoly B r p s).map (algebraMap ℝ ℂ)).IsHalfPlaneStable := by
  have hbase : (partiallyMixedPencil B r p ∅ s).IsHalfPlaneStable := by
    rw [partiallyMixedPencil_empty_left]
    exact hB.isHalfPlaneStable_rankOnePencilPoly _ _
  have hstab : (partiallyMixedPencil B r p s ∅).IsHalfPlaneStable := by
    have h := isHalfPlaneStable_partiallyMixedPencil_induction B r p s ∅
      (Finset.disjoint_empty_left s) hp hbase
    simpa using h
  refine Polynomial.isHalfPlaneStable_iff_forall.mpr fun z hz ↦ ?_
  let w : Option (ι × Bool) → ℂ := Option.elim' z (fun _ ↦ Complex.I)
  have hw : ∀ o, 0 < (w o).im := fun o ↦ by
    cases o with
    | none => simpa [w] using hz
    | some _ => simp [w]
  have hev := hstab.eval_ne_zero hw
  have heq : MvPolynomial.eval w (partiallyMixedPencil B r p s ∅) =
      ((binaryMixedCharpoly B r p s).map (algebraMap ℝ ℂ)).eval z := by
    rw [partiallyMixedPencil, map_sum, binaryMixedCharpoly_def, Polynomial.map_sum,
      Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_mul, MvPolynomial.eval_C, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul,
      Polynomial.eval_C, Complex.coe_algebraMap]
    congr 1
    rw [eval_rankOnePencilPoly, Finset.empty_product, Finset.sum_empty, add_zero,
      ← Matrix.charpoly_map _ (algebraMap ℝ ℂ), Matrix.eval_charpoly]
    congr 1
  rwa [heq] at hev

/-- **Real-rootedness (splitting over `ℝ`) of binary mixed characteristic polynomials.**
If `B : Matrix n n ℝ` is symmetric and `0 ≤ p i ≤ 1` for all `i ∈ s`, then
`Matrix.binaryMixedCharpoly B r p s` splits into linear factors over `ℝ`. -/
theorem IsSymm.splits_binaryMixedCharpoly {B : Matrix n n ℝ} (hB : B.IsSymm)
    (r : ι → Bool → n → ℝ) {p : ι → ℝ} {s : Finset ι}
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) :
    (binaryMixedCharpoly B r p s).Splits := by
  have hstab := hB.isHalfPlaneStable_map_binaryMixedCharpoly r hp
  have hsplitsC : ((binaryMixedCharpoly B r p s).map (algebraMap ℝ ℂ)).Splits :=
    IsAlgClosed.splits _
  refine hsplitsC.of_splits_map_of_injective Complex.ofReal_injective fun z hz ↦ ?_
  have him : z.im = 0 := hstab.roots_im_eq_zero_of_real z hz
  exact ⟨z.re, Complex.ext rfl (by simp [him])⟩

/-- Every ordered root real part of the monic polynomial `Matrix.binaryMixedCharpoly B r p s`
is an actual real root of `Matrix.binaryMixedCharpoly B r p s` whenever `B` is symmetric and
`0 ≤ p i ≤ 1` for all `i ∈ s`. -/
theorem IsSymm.isRoot_orderedRootRe_binaryMixedCharpoly {B : Matrix n n ℝ} (hB : B.IsSymm)
    (r : ι → Bool → n → ℝ) {p : ι → ℝ} {s : Finset ι}
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) (k : Fin (Fintype.card n)) :
    (binaryMixedCharpoly B r p s).IsRoot
      (Complex.orderedRootRe (Fintype.card n) k
        (fun i ↦ ((binaryMixedCharpoly B r p s).coeff i.1 : ℂ))) := by
  let q := binaryMixedCharpoly B r p s
  let d := Fintype.card n
  let a : Fin d → ℝ := fun i ↦ q.coeff i.1
  have hq_monic : q.Monic := monic_binaryMixedCharpoly B r p s
  have hq_deg : q.natDegree = d := natDegree_binaryMixedCharpoly B r p s
  have hq_eq : q = Polynomial.monicCoeffPoly a := by
    ext m
    by_cases hlt : m < d
    · simp [Polynomial.coeff_monicCoeffPoly_of_lt a hlt, a]
    · by_cases heq : m = d
      · subst heq
        rw [Polynomial.coeff_monicCoeffPoly_self, ← hq_deg]
        exact hq_monic.leadingCoeff
      · have hgt : d < m := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        have hm1 : q.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hq_deg ▸ hgt)
        have hm2 : (Polynomial.monicCoeffPoly a).coeff m = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt
            ((Polynomial.natDegree_monicCoeffPoly a).symm ▸ hgt)
        rw [hm1, hm2]
  have hmap : q.map (algebraMap ℝ ℂ) = Polynomial.monicCoeffPoly (fun i : Fin d ↦ (a i : ℂ)) := by
    rw [hq_eq, Polynomial.map_monicCoeffPoly]
    rfl
  obtain ⟨z, hz_root, hz_re⟩ :=
    Complex.exists_isRoot_re_eq_orderedRootRe d k (fun i : Fin d ↦ (a i : ℂ))
  rw [← hmap] at hz_root
  have hstab := hB.isHalfPlaneStable_map_binaryMixedCharpoly r hp
  have hz_mem : z ∈ (q.map (algebraMap ℝ ℂ)).roots :=
    (Polynomial.mem_roots hstab.ne_zero).mpr hz_root
  have hz_im : z.im = 0 := hstab.roots_im_eq_zero_of_real z hz_mem
  have hz_coe : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz_im])
  rw [hz_coe, Polynomial.IsRoot.def, ← Complex.coe_algebraMap, Polynomial.eval_map,
    ← Polynomial.aeval_def, Polynomial.aeval_ofReal] at hz_root
  have hz_real : q.eval z.re = 0 := Complex.ofReal_eq_zero.mp (by simpa using hz_root)
  dsimp [a, q] at hz_re
  rw [Polynomial.IsRoot.def, ← hz_re]
  exact hz_real

end BinaryMixedCharpoly

/-! ### 4. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- Concrete `Fin 1` witness for `Matrix.rankOnePencilPoly`: the `1 × 1` identity matrix
perturbed by the constant vector `1` at `{0}` gives `X none - 1 + X (some 0)`, which is
half-plane stable and has partial degree at most `1` in `some 0`. -/
theorem rankOnePencilPoly_one_finOne :
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let v : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    rankOnePencilPoly B v {0} =
      MvPolynomial.X none - 1 + MvPolynomial.X (some 0) ∧
      (rankOnePencilPoly B v {0}).IsHalfPlaneStable ∧
      (rankOnePencilPoly B v {0}).degreeOf (some 0) ≤ 1 := by
  intro B v
  have hB : B.IsSymm := Matrix.isSymm_one
  have heq : rankOnePencilPoly B v {0} = MvPolynomial.X none - 1 + MvPolynomial.X (some 0) := by
    rw [rankOnePencilPoly_def, Matrix.det_unique]
    simp [B, v, vecMulVec_apply]
  exact ⟨heq, hB.isHalfPlaneStable_rankOnePencilPoly v {0},
    degreeOf_rankOnePencilPoly_le_one B v {0} 0⟩

/-- Concrete `Fin 1` witness for `Matrix.binaryMixedCharpoly`: mixing `1 + 1 = 2` (weight `1/3`)
and `1 + 4 = 5` (weight `2/3`) yields `X - 4`, which is monic and splits over `ℝ`. -/
theorem binaryMixedCharpoly_finOne_witness :
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let r : Fin 1 → Bool → Fin 1 → ℝ := fun _ b _ ↦ if b then 1 else 2
    let p : Fin 1 → ℝ := fun _ ↦ 1 / 3
    binaryMixedCharpoly B r p {0} = Polynomial.X - Polynomial.C 4 ∧
      (binaryMixedCharpoly B r p {0}).Monic ∧
      (binaryMixedCharpoly B r p {0}).Splits := by
  intro B r p
  have hB : B.IsSymm := Matrix.isSymm_one
  have hp : ∀ i ∈ ({0} : Finset (Fin 1)), 0 ≤ p i ∧ p i ≤ 1 := fun i _ ↦ by
    dsimp [p]; norm_num
  have hcalc : binaryMixedCharpoly B r p {0} = Polynomial.X - Polynomial.C 4 := by
    rw [show ({0} : Finset (Fin 1)) = insert 0 ∅ from rfl,
      binaryMixedCharpoly_insert B r p (Finset.notMem_empty 0),
      binaryMixedCharpoly_empty, binaryMixedCharpoly_empty]
    have hc1 : (B + vecMulVec (r 0 true) (r 0 true)).charpoly = Polynomial.X - Polynomial.C 2 := by
      rw [Matrix.charpoly, Matrix.det_unique]
      dsimp only [B, r]
      simp only [Fin.isValue, Fin.default_eq_zero, charmatrix_apply_eq, Matrix.add_apply,
        Matrix.one_apply_eq, vecMulVec_apply, ↓reduceIte, mul_one, map_add, map_one, sub_right_inj]
      rw [← Polynomial.C_1, ← Polynomial.C_add]
      norm_num
    have hc2 : (B + vecMulVec (r 0 false) (r 0 false)).charpoly =
        Polynomial.X - Polynomial.C 5 := by
      rw [Matrix.charpoly, Matrix.det_unique]
      dsimp only [B, r]
      simp only [Fin.isValue, Fin.default_eq_zero, charmatrix_apply_eq, Matrix.add_apply,
        Matrix.one_apply_eq, vecMulVec_apply, Bool.false_eq_true, ↓reduceIte, map_add, map_one,
        map_mul, sub_right_inj]
      rw [show (1 : Polynomial ℝ) + Polynomial.C 2 * Polynomial.C 2 = Polynomial.C 5 by
        rw [← Polynomial.C_mul, ← Polynomial.C_1, ← Polynomial.C_add]; norm_num]
    rw [hc1, hc2]
    dsimp [p]
    ext k
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
      Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs <;> norm_num
  exact ⟨hcalc, monic_binaryMixedCharpoly B r p {0}, hB.splits_binaryMixedCharpoly r hp⟩

private lemma finTwo_mixed_formula (p₀ : ℝ) :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let r : Fin 1 → Bool → Fin 2 → ℝ := fun _ b i ↦ if b then 1 else if i = 0 then 1 else -1
    let p : Fin 1 → ℝ := fun _ ↦ p₀
    binaryMixedCharpoly B r p {0} =
      Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X + Polynomial.C (1 - 4 * p₀) := by
  intro B r p
  rw [show ({0} : Finset (Fin 1)) = insert 0 ∅ from rfl,
    binaryMixedCharpoly_insert B r p (Finset.notMem_empty 0),
    binaryMixedCharpoly_empty, binaryMixedCharpoly_empty]
  have hc1 : (B + vecMulVec (r 0 true) (r 0 true)).charpoly =
      Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X - Polynomial.C 3 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    dsimp only [B, r]
    simp only [Fin.isValue, Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.add_apply,
      Matrix.of_apply, vecMulVec_apply, ↓reduceIte, zero_ne_one, one_ne_zero, mul_one, zero_add,
      map_add, map_one, map_ofNat]
    ring
  have hc2 : (B + vecMulVec (r 0 false) (r 0 false)).charpoly =
      Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X + 1 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    dsimp only [B, r]
    simp only [Fin.isValue, Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.add_apply,
      Matrix.of_apply, vecMulVec_apply, Bool.false_eq_true, ↓reduceIte, zero_ne_one, one_ne_zero,
      mul_one, mul_neg, neg_neg, zero_add, add_neg_cancel, map_zero, map_one, map_ofNat]
    ring
  rw [hc1, hc2]
  dsimp [p]
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one]
  split_ifs <;> ring

/-- Concrete non-commuting `Fin 2` witness for `Matrix.binaryMixedCharpoly`: for `B = A(K₂)`,
`r 0 true = (1, 1)`, `r 0 false = (1, -1)`, and `p 0 = 1 / 4`, the matrices `B + r₁ r₁ᵀ`
(charpoly `X² - 2X - 3`) and `B + r₂ r₂ᵀ` (charpoly `(X - 1)²`) mix to `X² - 2X`, which
splits over `ℝ` and has complex map half-plane stable. -/
theorem binaryMixedCharpoly_finTwo_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let r : Fin 1 → Bool → Fin 2 → ℝ := fun _ b i ↦ if b then 1 else if i = 0 then 1 else -1
    let p : Fin 1 → ℝ := fun _ ↦ 1 / 4
    binaryMixedCharpoly B r p {0} = Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X ∧
      (binaryMixedCharpoly B r p {0}).Splits ∧
      ((binaryMixedCharpoly B r p {0}).map (algebraMap ℝ ℂ)).IsHalfPlaneStable := by
  intro B r p
  have hB : B.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hp : ∀ i ∈ ({0} : Finset (Fin 1)), 0 ≤ p i ∧ p i ≤ 1 := fun i _ ↦ by
    dsimp [p]; norm_num
  have hcalc : binaryMixedCharpoly B r p {0} =
      Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X := by
    have h := finTwo_mixed_formula (1 / 4)
    dsimp only at h
    norm_num at h
    exact h
  exact ⟨hcalc, hB.splits_binaryMixedCharpoly r hp,
    hB.isHalfPlaneStable_map_binaryMixedCharpoly r hp⟩

/-- Sharpness witness for `0 ≤ p i ≤ 1`: using the same `Fin 2` data as
`Matrix.binaryMixedCharpoly_finTwo_witness` with `p 0 = -2` gives `X² - 2X + 9`, which neither
splits over `ℝ` nor stays half-plane stable. -/
theorem not_splits_binaryMixedCharpoly_finTwo_out_of_range :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let r : Fin 1 → Bool → Fin 2 → ℝ := fun _ b i ↦ if b then 1 else if i = 0 then 1 else -1
    let p : Fin 1 → ℝ := fun _ ↦ -2
    binaryMixedCharpoly B r p {0} =
        Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X + Polynomial.C 9 ∧
      ¬ (binaryMixedCharpoly B r p {0}).Splits ∧
      ¬ ((binaryMixedCharpoly B r p {0}).map (algebraMap ℝ ℂ)).IsHalfPlaneStable := by
  intro B r p
  have hcalc : binaryMixedCharpoly B r p {0} =
      Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X + Polynomial.C 9 := by
    have h := finTwo_mixed_formula (-2)
    dsimp only at h
    norm_num at h
    exact h
  have hnot_stab : ¬ ((binaryMixedCharpoly B r p {0}).map (algebraMap ℝ ℂ)).IsHalfPlaneStable := by
    intro hstab
    let z : ℂ := 1 + (2 * Real.sqrt 2 : ℝ) * Complex.I
    have hz : 0 < z.im := by
      have him : z.im = 2 * Real.sqrt 2 := by simp [z, Complex.add_im, Complex.mul_im]
      rw [him]
      positivity
    have hev : ((binaryMixedCharpoly B r p {0}).map (algebraMap ℝ ℂ)).eval z = 0 := by
      rw [hcalc]
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_mul, Polynomial.map_C, Complex.coe_algebraMap, Polynomial.eval_add,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      have hsq : ((2 * Real.sqrt 2 : ℝ) : ℂ) * Complex.I *
          (((2 * Real.sqrt 2 : ℝ) : ℂ) * Complex.I) = -8 := by
        have h2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        calc
          ((2 * Real.sqrt 2 : ℝ) : ℂ) * Complex.I * (((2 * Real.sqrt 2 : ℝ) : ℂ) * Complex.I)
              = (((4 * (Real.sqrt 2) ^ 2 : ℝ) : ℂ)) * (Complex.I * Complex.I) := by
                push_cast; ring
          _ = 8 * (-1) := by rw [h2, Complex.I_mul_I]; norm_num
          _ = -8 := by norm_num
      dsimp [z]
      linear_combination hsq
    exact hstab.eval_ne_zero hz hev
  have hnot_splits : ¬ (binaryMixedCharpoly B r p {0}).Splits := by
    intro hsp
    have hmap : ((binaryMixedCharpoly B r p {0}).map (algebraMap ℝ ℂ)).IsHalfPlaneStable := by
      rw [Polynomial.isHalfPlaneStable_map_real_iff
        (binaryMixedCharpoly_ne_zero B r p {0})]
      intro z hz
      have hroots : ((binaryMixedCharpoly B r p {0}).map (algebraMap ℝ ℂ)).roots =
          (binaryMixedCharpoly B r p {0}).roots.map (algebraMap ℝ ℂ) :=
        hsp.roots_map_of_injective Complex.ofReal_injective
      rw [hroots, Multiset.mem_map] at hz
      obtain ⟨r₀, _, rfl⟩ := hz
      simp
    exact hnot_stab hmap
  exact ⟨hcalc, hnot_splits, hnot_stab⟩

end Witnesses

end Matrix
