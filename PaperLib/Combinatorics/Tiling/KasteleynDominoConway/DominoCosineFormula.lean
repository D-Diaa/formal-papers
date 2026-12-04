/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.Tiling.KasteleynDominoConway.KasteleynPfaffian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Combinatorics.Tiling.KasteleynDominoConway.DominoGridTiling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Positivity

/-!
# Kasteleyn–Temperley–Fisher Exact Domino Tiling Formula

This module establishes the exact trigonometric product formula of Kasteleyn (1961) and
Temperley–Fisher (1961) for the number of domino tilings (perfect matchings) of an `m × n`
rectangular grid graph `Combinatorics.Grid.rectGridGraph m n`, proved via explicit discrete sine
diagonalization of the squared Kasteleyn skew-adjacency matrix.

All results are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.Combinatorics.Tiling.rectangularGrid_perfectMatching_pow_four`: universal fourth-power
  spectral product formula for the number of perfect matchings of
  `Combinatorics.Grid.rectGridGraph m n` for all `m, n : ℕ`.
* `PaperLib.Combinatorics.Tiling.rectangularGrid_dominoTiling_cosineFormula`: the
  Kasteleyn–Temperley–Fisher exact cosine product formula whenever `Even m ∨ Even n`.
* `PaperLib.Combinatorics.Tiling.rectangularGrid_perfectMatching_card_of_odd`: vanishing of the
  number of perfect matchings when `Odd m ∧ Odd n`.
* `PaperLib.Combinatorics.Tiling.rectGridGraph_two_two_perfectMatching_card`,
  `PaperLib.Combinatorics.Tiling.rectGridGraph_three_two_perfectMatching_card`: exact small-grid
  evaluations yielding `2` domino tilings for `2 × 2` and `3` domino tilings for `3 × 2`.

## References

* P. W. Kasteleyn, *The statistics of dimers on a lattice: I. The number of dimer arrangements on
  a quadratic lattice*, Physica 27 (1961), no. 12, 1209–1225,
  doi:10.1016/0031-8914(61)90063-5.
* H. N. V. Temperley and M. E. Fisher, *Dimer problem in statistical mechanics—an exact result*,
  Philosophical Magazine 6 (1961), no. 68, 1061–1063, doi:10.1080/14786436108243366.
* L. Lovász and M. D. Plummer, *Matching Theory*, AMS Chelsea Publishing (2009), Ch. 8,
  ISBN 978-0-8218-4759-6.

## Tags

domino tiling, perfect matching, Kasteleyn matrix, Temperley–Fisher formula, rectangular grid
-/

public section

namespace PaperLib.Combinatorics.Tiling

open Combinatorics.Grid Combinatorics.KasteleynConleyBellman
open scoped Combinatorics.KasteleynConleyBellman Matrix

/-! ### Discrete Sine Spectral Theory of the Skew-Symmetric Path Matrix -/

section DominoCosineSpectral

private def skewPathMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦ if i.1 + 1 = j.1 then 1 else if j.1 + 1 = i.1 then -1 else 0

private lemma skewPathMatrix_apply (m : ℕ) (i j : Fin m) :
    skewPathMatrix m i j = if i.1 + 1 = j.1 then 1 else if j.1 + 1 = i.1 then -1 else 0 := rfl

private lemma skewPathMatrix_transpose (m : ℕ) :
    (skewPathMatrix m)ᵀ = -skewPathMatrix m := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewPathMatrix_apply]
  split_ifs <;> first | rfl | omega | simp

private noncomputable def gridTheta (m : ℕ) (k : Fin m) : ℝ :=
  (((k.1 + 1 : ℕ) : ℝ) * Real.pi) / ((m : ℝ) + 1)

private noncomputable def discreteComplexSineMode (m : ℕ) (k j : Fin m) : ℂ :=
  Complex.I ^ j.1 * ((Real.sin (((j.1 + 1 : ℕ) : ℝ) * gridTheta m k) : ℝ) : ℂ)

private lemma skewPathMatrix_mulVec_ext {m : ℕ} (v : Fin m → ℂ) (vExt : ℕ → ℂ)
    (hv0 : vExt 0 = 0) (hvm : vExt (m + 1) = 0)
    (hv : ∀ j : Fin m, v j = vExt (j.1 + 1)) (i : Fin m) :
    (skewPathMatrix m *ᵥ v) i = vExt (i.1 + 2) - vExt i.1 := by
  simp only [Matrix.mulVec, dotProduct, skewPathMatrix_apply]
  have hsplit : ∀ j : Fin m,
      (if i.1 + 1 = j.1 then (1 : ℂ) else if j.1 + 1 = i.1 then -1 else 0) * v j =
      (if i.1 + 1 = j.1 then v j else 0) - (if j.1 + 1 = i.1 then v j else 0) := fun j ↦ by
    by_cases h1 : i.1 + 1 = j.1
    · have h2 : j.1 + 1 ≠ i.1 := by omega
      simp [h1, h2]
    · by_cases h2 : j.1 + 1 = i.1 <;> simp [h1, h2]
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have hp1 : (∑ j : Fin m, if i.1 + 1 = j.1 then v j else 0) = vExt (i.1 + 2) := by
    by_cases hi : i.1 + 1 < m
    · rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩
        (fun j _ hj ↦ ite_eq_right_iff.mpr fun heq ↦ (hj (Fin.ext heq.symm)).elim)
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp [hv ⟨i.1 + 1, hi⟩, add_assoc]
    · have him : i.1 + 2 = m + 1 := by omega
      rw [him, hvm]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun heq ↦ (hi (heq ▸ j.2)).elim
  have hm1 : (∑ j : Fin m, if j.1 + 1 = i.1 then v j else 0) = vExt i.1 := by
    by_cases hi : 0 < i.1
    · have him : i.1 - 1 < m := by omega
      rw [Finset.sum_eq_single ⟨i.1 - 1, him⟩
        (fun j _ hj ↦ ite_eq_right_iff.mpr fun heq ↦ (hj (Fin.ext (by dsimp; omega))).elim)
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp [show i.1 - 1 + 1 = i.1 by omega, hv ⟨i.1 - 1, him⟩]
    · have hi0 : i.1 = 0 := by omega
      rw [hi0, hv0]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun heq ↦ by omega
  rw [hp1, hm1]

private lemma skewPathMatrix_mulVec_mode (m : ℕ) (k : Fin m) :
    skewPathMatrix m *ᵥ discreteComplexSineMode m k =
      (2 * Complex.I * (Real.cos (gridTheta m k) : ℂ)) • discreteComplexSineMode m k := by
  ext i
  let θ := gridTheta m k
  let vExt : ℕ → ℂ := fun r ↦
    if r = 0 then 0 else Complex.I ^ (r - 1) * ((Real.sin ((r : ℝ) * θ) : ℝ) : ℂ)
  have hvm : vExt (m + 1) = 0 := by
    have hne : (m : ℝ) + 1 ≠ 0 := by positivity
    have hmul : ((m + 1 : ℕ) : ℝ) * θ = ((k.1 + 1 : ℕ) : ℝ) * Real.pi := by
      dsimp [θ, gridTheta]
      push_cast
      field_simp
    dsimp only [vExt]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.add_one_ne_zero m)), hmul,
      Real.sin_nat_mul_pi, Complex.ofReal_zero, mul_zero]
  have hv : ∀ j : Fin m, discreteComplexSineMode m k j = vExt (j.1 + 1) := fun j ↦ by
    simp [vExt, discreteComplexSineMode, θ]
  rw [skewPathMatrix_mulVec_ext (discreteComplexSineMode m k) vExt rfl hvm hv i]
  have hdiff : vExt (i.1 + 2) - vExt i.1 = Complex.I ^ (i.1 + 1) *
      (((Real.sin (((i.1 + 2 : ℕ) : ℝ) * θ) + Real.sin ((i.1 : ℝ) * θ) : ℝ)) : ℂ) := by
    by_cases hi0 : i.1 = 0
    · simp [vExt, hi0]
    · have hpow : Complex.I ^ (i.1 - 1) = -Complex.I ^ (i.1 + 1) := by
        have h1 : Complex.I ^ (i.1 + 1) = Complex.I ^ (i.1 - 1) * Complex.I ^ 2 := by
          rw [← pow_add]
          congr 1
          omega
        rw [h1, Complex.I_sq]
        ring
      simp only [vExt, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, hi0,
        show i.1 + 2 - 1 = i.1 + 1 by omega, hpow]
      push_cast
      ring
  have htrig : Real.sin (((i.1 + 2 : ℕ) : ℝ) * θ) + Real.sin ((i.1 : ℝ) * θ) =
      2 * Real.cos θ * Real.sin (((i.1 + 1 : ℕ) : ℝ) * θ) := by
    have h1 : ((i.1 + 2 : ℕ) : ℝ) * θ = ((i.1 + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have h2 : (i.1 : ℝ) * θ = ((i.1 + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  rw [hdiff, htrig]
  simp only [Pi.smul_apply, smul_eq_mul, discreteComplexSineMode, θ, pow_succ]
  push_cast
  ring

private lemma skewPathMatrix_sq_mulVec_mode (m : ℕ) (k : Fin m) :
    (skewPathMatrix m * skewPathMatrix m) *ᵥ discreteComplexSineMode m k =
      (-((4 * Real.cos (gridTheta m k) ^ 2 : ℝ) : ℂ)) • discreteComplexSineMode m k := by
  rw [← Matrix.mulVec_mulVec, skewPathMatrix_mulVec_mode, Matrix.mulVec_smul,
    skewPathMatrix_mulVec_mode, smul_smul]
  congr 1
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
  ring_nf
  rw [Complex.I_sq]
  ring

private noncomputable def modeNormSq (m : ℕ) (k : Fin m) : ℝ :=
  ∑ j : Fin m, Real.sin (((j.1 + 1 : ℕ) : ℝ) * gridTheta m k) ^ 2

private lemma modeNormSq_pos (m : ℕ) (k : Fin m) : 0 < modeNormSq m k := by
  let j0 : Fin m := ⟨0, Nat.zero_lt_of_lt k.isLt⟩
  have h0 : 0 < Real.sin (((j0.1 + 1 : ℕ) : ℝ) * gridTheta m k) ^ 2 := by
    have hpos : 0 < gridTheta m k := by dsimp [gridTheta]; positivity
    have hlt : gridTheta m k < Real.pi := by
      dsimp [gridTheta]
      rw [div_lt_iff₀ (by positivity)]
      have hk : ((k.1 + 1 : ℕ) : ℝ) < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ k.isLt
      nlinarith [Real.pi_pos]
    have hs : 0 < Real.sin (((j0.1 + 1 : ℕ) : ℝ) * gridTheta m k) := by
      simpa [j0] using Real.sin_pos_of_pos_of_lt_pi hpos hlt
    exact sq_pos_of_pos hs
  exact lt_of_lt_of_le h0 (show Real.sin (((j0.1 + 1 : ℕ) : ℝ) * gridTheta m k) ^ 2 ≤
      modeNormSq m k from
    Finset.single_le_sum
      (f := fun j : Fin m ↦ Real.sin (((j.1 + 1 : ℕ) : ℝ) * gridTheta m k) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j0))

private lemma star_complex_I : star Complex.I = -Complex.I := by
  simp

private lemma dotProduct_star_mode_self (m : ℕ) (k : Fin m) :
    dotProduct (star (discreteComplexSineMode m k)) (discreteComplexSineMode m k) =
      ((modeNormSq m k : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, discreteComplexSineMode, star_mul', star_pow,
    star_complex_I, Complex.star_def, Complex.conj_ofReal]
  rw [modeNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.ofReal_pow]
  have hI : (-Complex.I) ^ j.1 * Complex.I ^ j.1 = 1 := by
    rw [← mul_pow]
    norm_num
  calc (-Complex.I) ^ j.1 * (Real.sin _ : ℂ) * (Complex.I ^ j.1 * (Real.sin _ : ℂ))
      = ((-Complex.I) ^ j.1 * Complex.I ^ j.1) * ((Real.sin _ : ℂ) ^ 2) := by ring
    _ = (Real.sin _ : ℂ) ^ 2 := by rw [hI, one_mul]

private lemma dotProduct_star_mode_ne {m : ℕ} {k l : Fin m} (hkl : k ≠ l) :
    dotProduct (star (discreteComplexSineMode m k)) (discreteComplexSineMode m l) = 0 := by
  let A : Matrix (Fin m) (Fin m) ℂ := Complex.I • skewPathMatrix m
  have hAH : Aᴴ = A := by
    ext i j
    simp only [A, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
      star_complex_I, skewPathMatrix_apply]
    split_ifs <;> first | (simp; done) | (exfalso; omega)
  have heig : ∀ r : Fin m, A *ᵥ discreteComplexSineMode m r =
      ((-2 * Real.cos (gridTheta m r) : ℝ) : ℂ) • discreteComplexSineMode m r := fun r ↦ by
    dsimp [A]
    rw [Matrix.smul_mulVec, skewPathMatrix_mulVec_mode, smul_smul]
    congr 1
    have hmul : Complex.I * (2 * Complex.I * ((Real.cos (gridTheta m r) : ℝ) : ℂ)) =
        -2 * ((Real.cos (gridTheta m r) : ℝ) : ℂ) := by
      ring_nf
      rw [Complex.I_sq]
      ring
    have halg : ((-2 * Real.cos (gridTheta m r) : ℝ) : ℂ) =
        -2 * ((Real.cos (gridTheta m r) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    exact hmul.trans halg.symm
  have hcomm : dotProduct (star (discreteComplexSineMode m k)) (A *ᵥ discreteComplexSineMode m l) =
      dotProduct (star (A *ᵥ discreteComplexSineMode m k)) (discreteComplexSineMode m l) := by
    rw [Matrix.star_mulVec, hAH, Matrix.dotProduct_mulVec]
  rw [heig l, heig k, dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal] at hcomm
  have hdiff : (((-2 * Real.cos (gridTheta m l) : ℝ) : ℂ) -
      ((-2 * Real.cos (gridTheta m k) : ℝ) : ℂ)) *
      dotProduct (star (discreteComplexSineMode m k)) (discreteComplexSineMode m l) = 0 := by
    linear_combination hcomm
  rcases mul_eq_zero.mp hdiff with hμ | hdot
  · exfalso
    apply hkl
    have hcos : Real.cos (gridTheta m k) = Real.cos (gridTheta m l) := by
      have hre := congrArg Complex.re hμ
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith
    have hmem : ∀ r : Fin m, gridTheta m r ∈ Set.Icc 0 Real.pi := fun r ↦ by
      refine ⟨by dsimp [gridTheta]; positivity, ?_⟩
      dsimp [gridTheta]
      rw [div_le_iff₀ (by positivity)]
      have hr0 : ((r.1 + 1 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
        have hleR : ((r.1 + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : r.1 + 1 ≤ m + 1)
        rw [Nat.cast_add m 1, Nat.cast_one] at hleR
        exact hleR
      nlinarith [Real.pi_pos]
    have hth := Real.injOn_cos (hmem k) (hmem l) hcos
    have hnum := (div_left_inj₀ (by positivity : (m : ℝ) + 1 ≠ 0)).mp hth
    have hk : ((k.1 + 1 : ℕ) : ℝ) = ((l.1 + 1 : ℕ) : ℝ) := mul_right_cancel₀ Real.pi_ne_zero hnum
    have hk' : k.1 + 1 = l.1 + 1 := by exact_mod_cast hk
    ext
    omega
  · exact hdot

private lemma det_eq_prod_of_conjTranspose_mul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M P : Matrix ι ι ℂ} {c lam : ι → ℂ} (hPP : Pᴴ * P = Matrix.diagonal c)
    (hc : ∀ i, c i ≠ 0) (hMP : M * P = P * Matrix.diagonal lam) :
    M.det = ∏ i, lam i := by
  have hPPdet : Pᴴ.det * P.det = ∏ i, c i := by
    rw [← Matrix.det_mul, hPP, Matrix.det_diagonal]
  have hdetP : Pᴴ.det * P.det ≠ 0 := by
    rw [hPPdet]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hc i
  have hmul := congrArg Matrix.det (congrArg (Pᴴ * ·) hMP)
  rw [← Matrix.mul_assoc Pᴴ P, hPP, Matrix.det_mul (Matrix.diagonal c), Matrix.det_diagonal,
    Matrix.det_diagonal, Matrix.det_mul Pᴴ, Matrix.det_mul M, ← hPPdet] at hmul
  exact mul_left_cancel₀ hdetP (by linear_combination hmul)

private lemma det_skewPathMatrix_succ_succ (n : ℕ) :
    (skewPathMatrix (n + 2)).det = (skewPathMatrix n).det := by
  let j1 : Fin (n + 2) := Fin.succ 0
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    (skewPathMatrix (n + 2)).submatrix Fin.succ j1.succAbove
  have hrow0 : (skewPathMatrix (n + 2)).det = (-1 : ℂ) * B.det := by
    rw [Matrix.det_succ_row_zero (skewPathMatrix (n + 2))]
    rw [Finset.sum_eq_single j1
      (fun j _ hj ↦ by
        have hj1 : j.1 ≠ 1 := fun h ↦ hj (Fin.ext (by simp [j1, h]))
        simp [skewPathMatrix_apply, hj1.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [j1, skewPathMatrix_apply, B]
  have hcol0 : B.det = (-1 : ℂ) * (B.submatrix Fin.succ Fin.succ).det := by
    rw [← Matrix.det_transpose B, Matrix.det_succ_row_zero Bᵀ]
    rw [Finset.sum_eq_single 0
      (fun i _ hi ↦ by
        have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
        have h0 : j1.succAbove 0 = 0 :=
          Fin.succAbove_of_castSucc_lt j1 0 (Fin.lt_def.mpr (by simp [j1]))
        simp [B, skewPathMatrix_apply, h0, hi0])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    have hB00 : B 0 0 = -1 := by
      have h0 : j1.succAbove 0 = 0 :=
        Fin.succAbove_of_castSucc_lt j1 0 (Fin.lt_def.mpr (by simp [j1]))
      simp [B, skewPathMatrix_apply, h0]
    have hsub : (Bᵀ.submatrix Fin.succ Fin.succ).det =
        (B.submatrix Fin.succ Fin.succ).det := by
      rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.transpose_transpose]
    simp [hB00, hsub]
  have hsub_eq : B.submatrix Fin.succ Fin.succ = skewPathMatrix n := by
    ext i j
    have hj : j1.succAbove j.succ = j.succ.succ :=
      Fin.succAbove_of_le_castSucc j1 j.succ (Fin.le_def.mpr (by simp [j1]))
    simp only [Matrix.submatrix_apply, B, hj, skewPathMatrix_apply, Fin.val_succ]
    split_ifs with h1 h2 h3 h4 <;> first | rfl | omega
  rw [hrow0, hcol0, hsub_eq]
  ring

private lemma det_skewPathMatrix_even (b : ℕ) : (skewPathMatrix (2 * b)).det = 1 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show 2 * (b + 1) = 2 * b + 2 by omega, det_skewPathMatrix_succ_succ, ih]

private lemma prod_four_cos_sq_fin_even_eq_one (b : ℕ) :
    (∏ k : Fin (2 * b), 4 * Real.cos (gridTheta (2 * b) k) ^ 2) = 1 := by
  let S := skewPathMatrix (2 * b)
  let M := -(S * S)
  let P : Matrix (Fin (2 * b)) (Fin (2 * b)) ℂ :=
    Matrix.of fun i k ↦ discreteComplexSineMode (2 * b) k i
  let c : Fin (2 * b) → ℂ := fun k ↦ ((modeNormSq (2 * b) k : ℝ) : ℂ)
  let lam : Fin (2 * b) → ℂ := fun k ↦ ((4 * Real.cos (gridTheta (2 * b) k) ^ 2 : ℝ) : ℂ)
  have hPP : Pᴴ * P = Matrix.diagonal c := by
    ext k l
    dsimp only [P, c]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.diagonal_apply]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte]
      exact dotProduct_star_mode_self (2 * b) k
    · simp only [hkl, ↓reduceIte]
      exact dotProduct_star_mode_ne hkl
  have hMP : M * P = P * Matrix.diagonal lam := by
    ext i k
    have hMi : (M * P) i k = (M *ᵥ discreteComplexSineMode (2 * b) k) i := by
      simp [Matrix.mul_apply, P, Matrix.mulVec, dotProduct]
    have hPi : (P * Matrix.diagonal lam) i k = P i k * lam k := by
      simp [Matrix.mul_diagonal]
    rw [hMi, hPi]
    change ((-(S * S)) *ᵥ discreteComplexSineMode (2 * b) k) i = _
    rw [Matrix.neg_mulVec, skewPathMatrix_sq_mulVec_mode]
    dsimp only [P, lam]
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
    ring
  have hdetM : M.det = ∏ k : Fin (2 * b), lam k :=
    det_eq_prod_of_conjTranspose_mul_diagonal hPP
      (fun k ↦ Complex.ofReal_ne_zero.mpr (modeNormSq_pos (2 * b) k).ne') hMP
  have hdetM1 : M.det = 1 := by
    have hT : Sᵀ * S = M := by
      dsimp [M]
      rw [skewPathMatrix_transpose, Matrix.neg_mul]
    rw [← hT, Matrix.det_mul, Matrix.det_transpose, det_skewPathMatrix_even b, one_mul]
  have hC : ((∏ k : Fin (2 * b), 4 * Real.cos (gridTheta (2 * b) k) ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_prod]
    change (∏ k : Fin (2 * b), lam k) = 1
    exact hdetM.symm.trans hdetM1
  exact Complex.ofReal_inj.mp hC

end DominoCosineSpectral

/-! ### Kasteleyn Matrix Diagonalization and Exact Domino Tiling Formulas -/

section DominoCosineGrid

private noncomputable def gridComplexKasteleyn (m n : ℕ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  (kasteleynSkewAdjacency (rectGridGraph m n) (gridKasteleynSign m n)).map (Int.cast : ℤ → ℂ)

private lemma gridComplexKasteleyn_transpose (m n : ℕ) :
    (gridComplexKasteleyn m n)ᵀ = -gridComplexKasteleyn m n := by
  ext u v
  simp only [Matrix.transpose_apply, Matrix.neg_apply, gridComplexKasteleyn, Matrix.map_apply,
    kasteleynSkewAdjacency_apply (isSkewOrientation_gridKasteleynSign m n),
    (isSkewOrientation_gridKasteleynSign m n).skew u v, Int.cast_neg]

private lemma gridComplexKasteleyn_sq_apply (m n : ℕ) (u v : Fin m × Fin n) :
    (gridComplexKasteleyn m n * gridComplexKasteleyn m n) u v =
      (skewPathMatrix m * skewPathMatrix m) u.1 v.1 * (if u.2 = v.2 then 1 else 0) +
        (if u.1 = v.1 then 1 else 0) * (skewPathMatrix n * skewPathMatrix n) u.2 v.2 := by
  let V : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
    Matrix.of fun a b ↦ skewPathMatrix m a.1 b.1 * (if a.2 = b.2 then 1 else 0)
  let H : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
    Matrix.of fun a b ↦ (if a.1 = b.1 then (-1 : ℂ) ^ a.1.1 else 0) * skewPathMatrix n a.2 b.2
  have hK : gridComplexKasteleyn m n = V + H := by
    ext ⟨ar, ac⟩ ⟨br, bc⟩
    simp only [gridComplexKasteleyn, Matrix.map_apply, Matrix.add_apply, Matrix.of_apply, V, H,
      kasteleynSkewAdjacency_apply (isSkewOrientation_gridKasteleynSign m n),
      gridKasteleynSign_apply, skewPathMatrix_apply]
    by_cases hc : ac = bc
    · subst hc
      by_cases hr1 : ar.1 + 1 = br.1
      · simp [hr1]
      · by_cases hr2 : br.1 + 1 = ar.1 <;> simp [hr1, hr2]
    · simp only [hc, ↓reduceIte, mul_zero, zero_add]
      by_cases hr : ar = br
      · subst hr
        by_cases hc1 : ac.1 + 1 = bc.1
        · simp [hc1]
        · by_cases hc2 : bc.1 + 1 = ac.1 <;> simp [hc1, hc2]
      · simp [hr]
  have hVV : (V * V) u v =
      (skewPathMatrix m * skewPathMatrix m) u.1 v.1 * (if u.2 = v.2 then 1 else 0) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, V]
    have hc : ∀ r : Fin m, (∑ c : Fin n, skewPathMatrix m u.1 r * (if u.2 = c then 1 else 0) *
        (skewPathMatrix m r v.1 * (if c = v.2 then 1 else 0))) =
        skewPathMatrix m u.1 r * skewPathMatrix m r v.1 * (if u.2 = v.2 then 1 else 0) := fun r ↦ by
      rw [Finset.sum_eq_single u.2 (fun c _ hc ↦ by simp [hc.symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      by_cases huv : u.2 = v.2 <;> simp [huv]
    simp_rw [hc, ← Finset.sum_mul]
  have hHH : (H * H) u v =
      (if u.1 = v.1 then 1 else 0) * (skewPathMatrix n * skewPathMatrix n) u.2 v.2 := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, H]
    rw [Finset.sum_eq_single u.1 (fun r _ hr ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hr.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    by_cases huv : u.1 = v.1
    · simp only [huv, ↓reduceIte, one_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hsq : (-1 : ℂ) ^ v.1.1 * (-1 : ℂ) ^ v.1.1 = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc (-1 : ℂ) ^ v.1.1 * skewPathMatrix n u.2 c *
            ((-1 : ℂ) ^ v.1.1 * skewPathMatrix n c v.2)
          = ((-1 : ℂ) ^ v.1.1 * (-1 : ℂ) ^ v.1.1) *
              (skewPathMatrix n u.2 c * skewPathMatrix n c v.2) := by ring
        _ = skewPathMatrix n u.2 c * skewPathMatrix n c v.2 := by rw [hsq, one_mul]
    · simp [huv]
  have hVH : (V * H + H * V) u v = 0 := by
    simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, V, H]
    have h1 : (∑ r : Fin m, ∑ c : Fin n, skewPathMatrix m u.1 r * (if u.2 = c then 1 else 0) *
        ((if r = v.1 then (-1 : ℂ) ^ r.1 else 0) * skewPathMatrix n c v.2)) =
        skewPathMatrix m u.1 v.1 * (-1 : ℂ) ^ v.1.1 * skewPathMatrix n u.2 v.2 := by
      rw [Finset.sum_eq_single v.1 (fun r _ hr ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hr])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      rw [Finset.sum_eq_single u.2 (fun c _ hc ↦ by simp [hc.symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [↓reduceIte, mul_one]
      ring
    have h2 : (∑ r : Fin m, ∑ c : Fin n,
        (if u.1 = r then (-1 : ℂ) ^ u.1.1 else 0) * skewPathMatrix n u.2 c *
          (skewPathMatrix m r v.1 * (if c = v.2 then 1 else 0))) =
        (-1 : ℂ) ^ u.1.1 * skewPathMatrix m u.1 v.1 * skewPathMatrix n u.2 v.2 := by
      rw [Finset.sum_eq_single u.1 (fun r _ hr ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hr.symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      rw [Finset.sum_eq_single v.2 (fun c _ hc ↦ by simp [hc])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [↓reduceIte, mul_one]
      ring
    rw [h1, h2]
    by_cases hadj : u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1
    · have hp : (-1 : ℂ) ^ v.1.1 + (-1 : ℂ) ^ u.1.1 = 0 := by
        rcases hadj with hm | hm'
        · rw [← hm, pow_succ]
          ring
        · rw [← hm', pow_succ]
          ring
      calc skewPathMatrix m u.1 v.1 * (-1 : ℂ) ^ v.1.1 * skewPathMatrix n u.2 v.2 +
            (-1 : ℂ) ^ u.1.1 * skewPathMatrix m u.1 v.1 * skewPathMatrix n u.2 v.2
          = skewPathMatrix m u.1 v.1 * skewPathMatrix n u.2 v.2 *
              ((-1 : ℂ) ^ v.1.1 + (-1 : ℂ) ^ u.1.1) := by ring
        _ = 0 := by rw [hp, mul_zero]
    · push Not at hadj
      simp [skewPathMatrix_apply, hadj.1, hadj.2]
  rw [hK]
  have hexp : (V + H) * (V + H) = V * V + (V * H + H * V) + H * H := by noncomm_ring
  rw [hexp, Matrix.add_apply, Matrix.add_apply, hVH, add_zero, hVV, hHH]

private noncomputable def rectEigenvalue (m n : ℕ) (kl : Fin m × Fin n) : ℝ :=
  4 * Real.cos (gridTheta m kl.1) ^ 2 + 4 * Real.cos (gridTheta n kl.2) ^ 2

private noncomputable def gridSineModeMatrix (m n : ℕ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  Matrix.of fun rc kl ↦ discreteComplexSineMode m kl.1 rc.1 * discreteComplexSineMode n kl.2 rc.2

private lemma gridSineModeMatrix_conjTranspose_mul (m n : ℕ) :
    (gridSineModeMatrix m n)ᴴ * gridSineModeMatrix m n =
      Matrix.diagonal (fun kl : Fin m × Fin n ↦
        ((modeNormSq m kl.1 * modeNormSq n kl.2 : ℝ) : ℂ)) := by
  ext kl₁ kl₂
  simp only [gridSineModeMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.diagonal_apply, Fintype.sum_prod_type]
  have hfac : (∑ r : Fin m, ∑ s : Fin n,
      star (discreteComplexSineMode m kl₁.1 r * discreteComplexSineMode n kl₁.2 s) *
        (discreteComplexSineMode m kl₂.1 r * discreteComplexSineMode n kl₂.2 s)) =
      dotProduct (star (discreteComplexSineMode m kl₁.1)) (discreteComplexSineMode m kl₂.1) *
        dotProduct (star (discreteComplexSineMode n kl₁.2))
          (discreteComplexSineMode n kl₂.2) := by
    simp only [dotProduct, Pi.star_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [star_mul']
    ring
  rw [hfac]
  by_cases h1 : kl₁.1 = kl₂.1
  · by_cases h2 : kl₁.2 = kl₂.2
    · have heq : kl₁ = kl₂ := Prod.ext h1 h2
      subst heq
      simp only [↓reduceIte]
      rw [dotProduct_star_mode_self, dotProduct_star_mode_self, Complex.ofReal_mul]
    · have hne : kl₁ ≠ kl₂ := fun h ↦ h2 (congrArg Prod.snd h)
      simp only [hne, ↓reduceIte, dotProduct_star_mode_ne h2, mul_zero]
  · have hne : kl₁ ≠ kl₂ := fun h ↦ h1 (congrArg Prod.fst h)
    simp only [hne, ↓reduceIte, dotProduct_star_mode_ne h1, zero_mul]

private lemma gridComplexKasteleyn_transpose_mul_modes (m n : ℕ) :
    ((gridComplexKasteleyn m n)ᵀ * gridComplexKasteleyn m n) * gridSineModeMatrix m n =
      gridSineModeMatrix m n *
        Matrix.diagonal (fun kl : Fin m × Fin n ↦ ((rectEigenvalue m n kl : ℝ) : ℂ)) := by
  ext rc kl
  rw [gridComplexKasteleyn_transpose, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_apply,
    Matrix.mul_apply, Fintype.sum_prod_type]
  have hsum : (∑ u : Fin m × Fin n,
      (gridComplexKasteleyn m n * gridComplexKasteleyn m n) rc u * gridSineModeMatrix m n u kl) =
      ((skewPathMatrix m * skewPathMatrix m) *ᵥ discreteComplexSineMode m kl.1) rc.1 *
        discreteComplexSineMode n kl.2 rc.2 +
      discreteComplexSineMode m kl.1 rc.1 *
        ((skewPathMatrix n * skewPathMatrix n) *ᵥ discreteComplexSineMode n kl.2) rc.2 := by
    simp only [gridSineModeMatrix, Fintype.sum_prod_type, Matrix.mulVec, dotProduct,
      Matrix.of_apply, gridComplexKasteleyn_sq_apply]
    have hexp : ∀ r : Fin m, ∀ s : Fin n,
        ((skewPathMatrix m * skewPathMatrix m) rc.1 r * (if rc.2 = s then 1 else 0) +
          (if rc.1 = r then 1 else 0) * (skewPathMatrix n * skewPathMatrix n) rc.2 s) *
          (discreteComplexSineMode m kl.1 r * discreteComplexSineMode n kl.2 s) =
        ((skewPathMatrix m * skewPathMatrix m) rc.1 r * discreteComplexSineMode m kl.1 r) *
          ((if rc.2 = s then 1 else 0) * discreteComplexSineMode n kl.2 s) +
        ((if rc.1 = r then 1 else 0) * discreteComplexSineMode m kl.1 r) *
          ((skewPathMatrix n * skewPathMatrix n) rc.2 s *
            discreteComplexSineMode n kl.2 s) := fun r s ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      rw [Finset.sum_eq_single rc.2 (fun s _ hs ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [hs.symm]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [↓reduceIte, one_mul, ← Finset.sum_mul]
    · rw [Finset.sum_eq_single rc.1 (fun r _ hr ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [hr.symm]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [↓reduceIte, one_mul, ← Finset.mul_sum]
  rw [← Fintype.sum_prod_type (fun u ↦
    (gridComplexKasteleyn m n * gridComplexKasteleyn m n) rc u * gridSineModeMatrix m n u kl),
    hsum, skewPathMatrix_sq_mulVec_mode, skewPathMatrix_sq_mulVec_mode]
  simp only [gridSineModeMatrix, rectEigenvalue, Matrix.mul_diagonal, Pi.smul_apply, smul_eq_mul,
    Matrix.of_apply]
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
  ring

private lemma prod_fin_gridTheta_eq_prod_Icc (N : ℕ) (f : ℝ → ℝ) :
    (∏ j : Fin N, f (gridTheta N j)) =
      ∏ j ∈ Finset.Icc 1 N, f (Real.pi * (j : ℝ) / ((N : ℝ) + 1)) := by
  refine Finset.prod_bij (fun j _ ↦ j.1 + 1)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun j hj ↦ ⟨⟨j - 1, by have := Finset.mem_Icc.mp hj; omega⟩,
      Finset.mem_univ _, by have := Finset.mem_Icc.mp hj; dsimp only; omega⟩)
    (fun j _ ↦ by rw [gridTheta, mul_comm ((j.1 + 1 : ℕ) : ℝ) Real.pi])

/-- Universal fourth-power spectral formula for the number of perfect matchings on
`Combinatorics.Grid.rectGridGraph m n` for all `m, n : ℕ`. -/
theorem rectangularGrid_perfectMatching_pow_four (m n : ℕ) :
    (Fintype.card {M : (Combinatorics.Grid.rectGridGraph m n).Subgraph // M.IsPerfectMatching}
      : ℝ) ^ 4 =
      ∏ j ∈ Finset.Icc 1 m, ∏ k ∈ Finset.Icc 1 n,
        (4 * Real.cos (Real.pi * (j : ℝ) / ((m : ℝ) + 1)) ^ 2 +
         4 * Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1)) ^ 2) := by
  -- Step 1: Extract the spectral determinant of `Kᵀ * K` via the orthogonal sine mode matrix.
  let K := gridComplexKasteleyn m n
  have hdetM : (Kᵀ * K).det = ∏ kl : Fin m × Fin n, ((rectEigenvalue m n kl : ℝ) : ℂ) :=
    det_eq_prod_of_conjTranspose_mul_diagonal
      (gridSineModeMatrix_conjTranspose_mul m n)
      (fun kl ↦ Complex.ofReal_ne_zero.mpr
        (mul_pos (modeNormSq_pos m kl.1) (modeNormSq_pos n kl.2)).ne')
      (gridComplexKasteleyn_transpose_mul_modes m n)
  -- Step 2: Identify `(Kᵀ * K).det = (det K)² = |M(G_{m,n})|⁴` using Kasteleyn's Pfaffian theorem.
  have hdetK : K.det =
      ((Fintype.card {M : (rectGridGraph m n).Subgraph // M.IsPerfectMatching} : ℕ) : ℂ) ^ 2 := by
    have hz := kasteleynSkewAdjacency_det_eq_matchingSq (rectGridGraph m n)
      (gridKasteleynSign m n) (isPfaffianOrientation_rectGridGraph m n)
    have hmap : K.det =
        (((kasteleynSkewAdjacency (rectGridGraph m n) (gridKasteleynSign m n)).det : ℤ) : ℂ) := by
      dsimp [K, gridComplexKasteleyn]
      exact (RingHom.map_det (Int.castRingHom ℂ) _).symm
    rw [hmap, hz]
    push_cast
    rfl
  have hdetM' : (Kᵀ * K).det =
      (((Fintype.card {M : (rectGridGraph m n).Subgraph // M.IsPerfectMatching} : ℝ) ^ 4 : ℝ) :
        ℂ) := by
    rw [Matrix.det_mul, Matrix.det_transpose, hdetK, Complex.ofReal_pow, Complex.ofReal_natCast]
    ring
  -- Step 3: Pass to `ℝ` and reindex `Fin m × Fin n` onto `Finset.Icc 1 m × Finset.Icc 1 n`.
  have hreal :
      (Fintype.card {M : (rectGridGraph m n).Subgraph // M.IsPerfectMatching} : ℝ) ^ 4 =
      ∏ kl : Fin m × Fin n, rectEigenvalue m n kl := by
    apply Complex.ofReal_inj.mp
    rw [← hdetM', hdetM, Complex.ofReal_prod]
  rw [hreal, Fintype.prod_prod_type]
  dsimp only [rectEigenvalue]
  rw [Finset.prod_congr rfl fun j _ ↦
    prod_fin_gridTheta_eq_prod_Icc n
      (fun θ ↦ 4 * Real.cos (gridTheta m j) ^ 2 + 4 * Real.cos θ ^ 2)]
  rw [Finset.prod_comm]
  rw [Finset.prod_congr rfl fun (k : ℕ) _ ↦
    prod_fin_gridTheta_eq_prod_Icc m
      (fun θ ↦ 4 * Real.cos θ ^ 2 + 4 * Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1)) ^ 2)]
  exact Finset.prod_comm

private lemma pi_mul_succ_div_two_mul_add_two (a : ℕ) :
    Real.pi * ((a + 1 : ℕ) : ℝ) / (((2 * a + 1 : ℕ) : ℝ) + 1) = Real.pi / 2 := by
  push_cast
  have hne : (2 : ℝ) * (a : ℝ) + 1 + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma cos_sq_symm (m : ℕ) (j : ℕ) (hj : j ∈ Finset.Icc 1 m) :
    Real.cos (Real.pi * ((m + 1 - j : ℕ) : ℝ) / ((m : ℝ) + 1)) ^ 2 =
      Real.cos (Real.pi * (j : ℝ) / ((m : ℝ) + 1)) ^ 2 := by
  have hm : j ≤ m := (Finset.mem_Icc.mp hj).2
  have hpi : Real.pi * ((m + 1 - j : ℕ) : ℝ) / ((m : ℝ) + 1) =
      Real.pi - Real.pi * (j : ℝ) / ((m : ℝ) + 1) := by
    have hne : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
  rw [hpi, Real.cos_pi_sub]
  ring

private lemma prod_Icc_even_split (a : ℕ) (f : ℝ → ℝ) :
    (∏ j ∈ Finset.Icc 1 (2 * a), f (4 * Real.cos (Real.pi * (j : ℝ) / ((2 * a : ℝ) + 1)) ^ 2)) =
      (∏ j ∈ Finset.Icc 1 a, f (4 * Real.cos (Real.pi * (j : ℝ) / ((2 * a : ℝ) + 1)) ^ 2)) ^ 2 := by
  have hunion : Finset.Icc 1 (2 * a) = Finset.Icc 1 a ∪ Finset.Icc (a + 1) (2 * a) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) (2 * a)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1 h2
      omega
  have hsym : (∏ j ∈ Finset.Icc (a + 1) (2 * a),
        f (4 * Real.cos (Real.pi * (j : ℝ) / ((2 * a : ℝ) + 1)) ^ 2)) =
      ∏ j ∈ Finset.Icc 1 a, f (4 * Real.cos (Real.pi * (j : ℝ) / ((2 * a : ℝ) + 1)) ^ 2) :=
    Finset.prod_bij (fun j _ ↦ 2 * a + 1 - j)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun j hj ↦ ⟨2 * a + 1 - j, by rw [Finset.mem_Icc] at hj ⊢; omega,
        by rw [Finset.mem_Icc] at hj; omega⟩)
      (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        have h' := cos_sq_symm (2 * a) j (Finset.mem_Icc.mpr ⟨by omega, hj.2⟩)
        push_cast at h' ⊢
        rw [h'])
  rw [hunion, Finset.prod_union hdisj, hsym, sq]

private lemma prod_Icc_odd_split (a : ℕ) (f : ℝ → ℝ) :
    (∏ j ∈ Finset.Icc 1 (2 * a + 1),
        f (4 * Real.cos (Real.pi * (j : ℝ) / ((2 * a + 1 : ℕ) + 1)) ^ 2)) =
      f 0 * (∏ j ∈ Finset.Icc 1 a,
        f (4 * Real.cos (Real.pi * (j : ℝ) / ((2 * a + 1 : ℕ) + 1)) ^ 2)) ^ 2 := by
  have hpart : Finset.Icc 1 (2 * a + 1) =
      insert (a + 1) (Finset.Icc 1 a ∪ Finset.Icc (a + 2) (2 * a + 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]
    omega
  have hnotin : a + 1 ∉ Finset.Icc 1 a ∪ Finset.Icc (a + 2) (2 * a + 1) := by
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 2) (2 * a + 1)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1 h2
      omega
  have hsym : (∏ j ∈ Finset.Icc (a + 2) (2 * a + 1),
        f (4 * Real.cos (Real.pi * (j : ℝ) / (((2 * a + 1 : ℕ) : ℝ) + 1)) ^ 2)) =
      ∏ j ∈ Finset.Icc 1 a,
        f (4 * Real.cos (Real.pi * (j : ℝ) / (((2 * a + 1 : ℕ) : ℝ) + 1)) ^ 2) :=
    Finset.prod_bij (fun j _ ↦ 2 * a + 2 - j)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun j hj ↦ ⟨2 * a + 2 - j, by rw [Finset.mem_Icc] at hj ⊢; omega,
        by rw [Finset.mem_Icc] at hj; omega⟩)
      (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        have h' := cos_sq_symm (2 * a + 1) j (Finset.mem_Icc.mpr ⟨by omega, hj.2⟩)
        have heq : 2 * a + 1 + 1 - j = 2 * a + 2 - j := by omega
        rw [heq] at h'
        push_cast at h' ⊢
        rw [h'])
  rw [hpart, Finset.prod_insert hnotin, Finset.prod_union hdisj, hsym, ← sq,
    pi_mul_succ_div_two_mul_add_two, Real.cos_pi_div_two]
  simp

private lemma prod_Icc_four_cos_sq_even (b : ℕ) :
    (∏ k ∈ Finset.Icc 1 (2 * b),
      4 * Real.cos (Real.pi * (k : ℝ) / ((2 * b : ℝ) + 1)) ^ 2) = 1 := by
  have hcast : ((2 * b : ℕ) : ℝ) = (2 * b : ℝ) := by push_cast; rfl
  rw [← hcast, ← prod_fin_gridTheta_eq_prod_Icc (2 * b) (fun θ ↦ 4 * Real.cos θ ^ 2)]
  exact prod_four_cos_sq_fin_even_eq_one b

private lemma prod_Icc_double_even_even (a b : ℕ) :
    (∏ j ∈ Finset.Icc 1 (2 * a), ∏ k ∈ Finset.Icc 1 (2 * b),
      (4 * Real.cos (Real.pi * (j : ℝ) / (((2 * a : ℕ) : ℝ) + 1)) ^ 2 +
       4 * Real.cos (Real.pi * (k : ℝ) / (((2 * b : ℕ) : ℝ) + 1)) ^ 2)) =
    (∏ j ∈ Finset.Icc 1 a, ∏ k ∈ Finset.Icc 1 b,
      (4 * Real.cos (Real.pi * (j : ℝ) / (((2 * a : ℕ) : ℝ) + 1)) ^ 2 +
       4 * Real.cos (Real.pi * (k : ℝ) / (((2 * b : ℕ) : ℝ) + 1)) ^ 2)) ^ 4 := by
  have ha_ev : ∀ a' : ℕ, ((2 * a' : ℕ) : ℝ) = (2 * a' : ℝ) := fun _ ↦ by push_cast; rfl
  simp_rw [ha_ev a, ha_ev b]
  rw [prod_Icc_even_split a (fun x ↦ ∏ k ∈ Finset.Icc 1 (2 * b),
    (x + 4 * Real.cos (Real.pi * (k : ℝ) / ((2 * b : ℝ) + 1)) ^ 2))]
  simp_rw [prod_Icc_even_split b]
  rw [Finset.prod_pow, ← pow_mul]

private lemma prod_Icc_double_even_odd (a b : ℕ) :
    (∏ j ∈ Finset.Icc 1 (2 * a), ∏ k ∈ Finset.Icc 1 (2 * b + 1),
      (4 * Real.cos (Real.pi * (j : ℝ) / (((2 * a : ℕ) : ℝ) + 1)) ^ 2 +
       4 * Real.cos (Real.pi * (k : ℝ) / (((2 * b + 1 : ℕ) : ℝ) + 1)) ^ 2)) =
    (∏ j ∈ Finset.Icc 1 a, ∏ k ∈ Finset.Icc 1 b,
      (4 * Real.cos (Real.pi * (j : ℝ) / (((2 * a : ℕ) : ℝ) + 1)) ^ 2 +
       4 * Real.cos (Real.pi * (k : ℝ) / (((2 * b + 1 : ℕ) : ℝ) + 1)) ^ 2)) ^ 4 := by
  have ha_ev : ((2 * a : ℕ) : ℝ) = (2 * a : ℝ) := by push_cast; rfl
  simp_rw [ha_ev]
  have hstep : ∀ j ∈ Finset.Icc 1 (2 * a),
      (∏ k ∈ Finset.Icc 1 (2 * b + 1),
        (4 * Real.cos (Real.pi * (j : ℝ) / ((2 * a : ℝ) + 1)) ^ 2 +
         4 * Real.cos (Real.pi * (k : ℝ) / (((2 * b + 1 : ℕ) : ℝ) + 1)) ^ 2)) =
      (4 * Real.cos (Real.pi * (j : ℝ) / ((2 * a : ℝ) + 1)) ^ 2) *
        (∏ k ∈ Finset.Icc 1 b,
          (4 * Real.cos (Real.pi * (j : ℝ) / ((2 * a : ℝ) + 1)) ^ 2 +
           4 * Real.cos (Real.pi * (k : ℝ) / (((2 * b + 1 : ℕ) : ℝ) + 1)) ^ 2)) ^ 2 :=
    fun j _ ↦ by
      have h := prod_Icc_odd_split b
        (fun y ↦ 4 * Real.cos (Real.pi * (j : ℝ) / ((2 * a : ℝ) + 1)) ^ 2 + y)
      simpa only [add_zero] using h
  rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib,
    prod_Icc_four_cos_sq_even a, one_mul, Finset.prod_pow,
    prod_Icc_even_split a (fun x ↦ ∏ k ∈ Finset.Icc 1 b,
      (x + 4 * Real.cos (Real.pi * (k : ℝ) / (((2 * b + 1 : ℕ) : ℝ) + 1)) ^ 2)),
    ← pow_mul]

/-- **Kasteleyn–Temperley–Fisher Exact Domino Tiling Formula**: whenever `m` or `n` is even, the
number of domino tilings (perfect matchings) of `Combinatorics.Grid.rectGridGraph m n` equals
`∏_{j=1}^{m/2} ∏_{k=1}^{n/2} (4 cos²(π j / (m + 1)) + 4 cos²(π k / (n + 1)))`. -/
theorem rectangularGrid_dominoTiling_cosineFormula (m n : ℕ) (hmn : Even m ∨ Even n) :
    (Fintype.card {M : (Combinatorics.Grid.rectGridGraph m n).Subgraph // M.IsPerfectMatching}
      : ℝ) =
      ∏ j ∈ Finset.Icc 1 (m / 2), ∏ k ∈ Finset.Icc 1 (n / 2),
        (4 * Real.cos (Real.pi * (j : ℝ) / ((m : ℝ) + 1)) ^ 2 +
         4 * Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1)) ^ 2) := by
  have hpow := rectangularGrid_perfectMatching_pow_four m n
  have hprod_eq :
      (∏ j ∈ Finset.Icc 1 m, ∏ k ∈ Finset.Icc 1 n,
        (4 * Real.cos (Real.pi * (j : ℝ) / ((m : ℝ) + 1)) ^ 2 +
         4 * Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1)) ^ 2)) =
      (∏ j ∈ Finset.Icc 1 (m / 2), ∏ k ∈ Finset.Icc 1 (n / 2),
        (4 * Real.cos (Real.pi * (j : ℝ) / ((m : ℝ) + 1)) ^ 2 +
         4 * Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1)) ^ 2)) ^ 4 := by
    rcases hmn with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rcases Nat.even_or_odd n with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · have h2a : (a + a) / 2 = a := by omega
        have h2b : (b + b) / 2 = b := by omega
        rw [← two_mul a, ← two_mul b] at *
        rw [h2a, h2b]
        exact prod_Icc_double_even_even a b
      · have h2a : (a + a) / 2 = a := by omega
        have h2b : (2 * b + 1) / 2 = b := by omega
        rw [← two_mul a] at *
        rw [h2a, h2b]
        exact prod_Icc_double_even_odd a b
    · rcases Nat.even_or_odd m with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · have h2a : (a + a) / 2 = a := by omega
        have h2b : (b + b) / 2 = b := by omega
        rw [← two_mul a, ← two_mul b] at *
        rw [h2a, h2b]
        exact prod_Icc_double_even_even a b
      · have h2a : (2 * a + 1) / 2 = a := by omega
        have h2b : (b + b) / 2 = b := by omega
        rw [← two_mul b] at *
        rw [h2a, h2b]
        simp_rw [Finset.prod_comm (s := Finset.Icc 1 (2 * a + 1))]
        simp_rw [add_comm (4 * Real.cos (Real.pi * (_ : ℝ) / (((2 * a + 1 : ℕ) : ℝ) + 1)) ^ 2)]
        rw [prod_Icc_double_even_odd b a]
        simp_rw [Finset.prod_comm (s := Finset.Icc 1 b)]
  rw [hprod_eq] at hpow
  exact (pow_left_inj₀ (Nat.cast_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
    (by decide : 4 ≠ 0)).mp hpow

/-- When both `m` and `n` are odd, `Combinatorics.Grid.rectGridGraph m n` admits zero perfect
matchings. -/
theorem rectangularGrid_perfectMatching_card_of_odd {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    Fintype.card {M : (Combinatorics.Grid.rectGridGraph m n).Subgraph // M.IsPerfectMatching} =
      0 := by
  obtain ⟨a, rfl⟩ := hm
  obtain ⟨b, rfl⟩ := hn
  have hpow := rectangularGrid_perfectMatching_pow_four (2 * a + 1) (2 * b + 1)
  have ha_mem : a + 1 ∈ Finset.Icc 1 (2 * a + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hb_mem : b + 1 ∈ Finset.Icc 1 (2 * b + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hzero : (∏ j ∈ Finset.Icc 1 (2 * a + 1), ∏ k ∈ Finset.Icc 1 (2 * b + 1),
      (4 * Real.cos (Real.pi * (j : ℝ) / (((2 * a + 1 : ℕ) : ℝ) + 1)) ^ 2 +
       4 * Real.cos (Real.pi * (k : ℝ) / (((2 * b + 1 : ℕ) : ℝ) + 1)) ^ 2)) = 0 :=
    Finset.prod_eq_zero ha_mem (Finset.prod_eq_zero hb_mem (by
      rw [pi_mul_succ_div_two_mul_add_two, pi_mul_succ_div_two_mul_add_two, Real.cos_pi_div_two]
      norm_num))
  rw [hzero] at hpow
  exact_mod_cast eq_zero_of_pow_eq_zero hpow

/-- The `2 × 2` rectangular grid has exactly `2` domino tilings (perfect matchings). -/
theorem rectGridGraph_two_two_perfectMatching_card :
    Fintype.card {M : (Combinatorics.Grid.rectGridGraph 2 2).Subgraph // M.IsPerfectMatching} =
      2 := by
  have h := rectangularGrid_dominoTiling_cosineFormula 2 2 (Or.inl ⟨1, rfl⟩)
  have hIcc : Finset.Icc 1 (2 / 2) = {1} := by decide
  rw [hIcc, Finset.prod_singleton, Finset.prod_singleton] at h
  have hpi : Real.pi * ((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 1) = Real.pi / 3 := by push_cast; ring
  rw [hpi, Real.cos_pi_div_three] at h
  norm_num at h
  exact_mod_cast h

/-- The `3 × 2` rectangular grid has exactly `3` domino tilings (perfect matchings), evaluating the
odd-by-even case of the Kasteleyn–Temperley–Fisher formula. -/
theorem rectGridGraph_three_two_perfectMatching_card :
    Fintype.card {M : (Combinatorics.Grid.rectGridGraph 3 2).Subgraph // M.IsPerfectMatching} =
      3 := by
  have h := rectangularGrid_dominoTiling_cosineFormula 3 2 (Or.inr ⟨1, rfl⟩)
  have hIcc : Finset.Icc 1 1 = {1} := by decide
  rw [show (3 / 2 : ℕ) = 1 from rfl, hIcc, Finset.prod_singleton, Finset.prod_singleton] at h
  have hpi3 : Real.pi * ((1 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) + 1) = Real.pi / 4 := by push_cast; ring
  have hpi2 : Real.pi * ((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 1) = Real.pi / 3 := by push_cast; ring
  rw [hpi3, hpi2, Real.cos_pi_div_four, Real.cos_pi_div_three] at h
  rw [div_pow, Real.sq_sqrt (by norm_num)] at h
  norm_num at h
  exact_mod_cast h

end DominoCosineGrid

end PaperLib.Combinatorics.Tiling

end
