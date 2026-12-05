module

public import PaperLib.Analysis.ToeplitzDistribution.BlockMatrix
public import PaperLib.Analysis.Matrix.WeylDistribution.Defs
public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic

import PaperLib.Analysis.Matrix.JordanWielandtSpectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Trigonometric Polynomial Case of the Szegő–Tilli Block Toeplitz Theorem

This module establishes the unitary discrete Fourier transform (DFT) block-diagonalization of
block circulant matrices and the first Szegő–Tilli asymptotic singular-value and eigenvalue
distribution theorems for matrix-valued trigonometric polynomial symbols on `[-π, π]`:

1. **Unitary DFT block-diagonalization (`Matrix.normalizedDftUnitary`, `Matrix.dftBlock`)**: defines
   the normalized `n × n` unitary DFT matrix `F_n ∈ U(n)`, proves
   `(F_n ⊗ I_s)^* blockCirculant(B) (F_n ⊗ I_t) = diag_{j < n} B̂_j`, and derives exact average
   formulas for `PaperLib.Matrix.weylSingularValueAvg` and `PaperLib.Matrix.weylEigenvalueAvg` on
   block circulant matrices.
2. **Trigonometric polynomial case**: defines `Matrix.trigPolyMat` and the matching circular
   block tuple `Matrix.circulantTrigBlocks`, proves `dftBlock (circulantTrigBlocks K C n) j =
   trigPolyMat K C (-2π j / n)` and the uniform rank bound
   `rank(T_n(P) - C_n(P)) ≤ 2 K min(s, t)` for `n > 2 K`, establishes Riemann sum convergence
   `Matrix.tendsto_riemannSum_periodic` for `2π`-periodic continuous functions on `[-π, π]`, and
   deduces both `PaperLib.Matrix.IsWeylSingularValueDist` and `PaperLib.Matrix.IsWeylEigenvalueDist`
   for `T_n(P)`.

## Main declarations

- `Matrix.normalizedDftUnitary`, `Matrix.normalizedDftUnitary_apply`, `Matrix.dftBlock`,
  `Matrix.dftBlock_def`, `Matrix.dftBlock_apply`,
  `Matrix.conjTranspose_normalizedDftUnitary_mul_blockCirculant_mul_normalizedDftUnitary`,
  `Matrix.weylSingularValueAvg_blockCirculant`, `Matrix.weylEigenvalueAvg_blockCirculant`.
- `Matrix.trigPolyMat`, `Matrix.trigPolyMat_def`, `Matrix.trigPolyMat_apply`,
  `Matrix.continuous_trigPolyMat`, `Matrix.periodic_trigPolyMat`, `Matrix.circulantTrigBlocks`,
  `Matrix.circulantTrigBlocks_def`, `Matrix.dftBlock_circulantTrigBlocks`,
  `Matrix.rank_blockToeplitzSymbol_sub_blockCirculant_le`, `Matrix.tendsto_riemannSum_periodic`,
  `Matrix.isWeylSingularValueDist_blockToeplitzSymbol_trigPolyMat`,
  `Matrix.isWeylEigenvalueDist_blockToeplitzSymbol_trigPolyMat`.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Set Topology
open scoped BigOperators Kronecker Matrix Real InnerProductSpace Matrix.Norms.L2Operator

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Unitary DFT Matrix and Block-Circulant Diagonalization -/

section DFTBlockCirculant

private lemma neg_pi_lt_pi : -Real.pi < Real.pi := neg_lt_self Real.pi_pos

private lemma neg_pi_le_pi : -Real.pi ≤ Real.pi := neg_pi_lt_pi.le

private lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos

private lemma two_pi_I_ne_zero : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private lemma nat_min_mul_left (n s t : ℕ) : min (n * s) (n * t) = n * min s t := by
  rcases le_total s t with h | h
  · simp [min_eq_left h, min_eq_left (Nat.mul_le_mul_left n h)]
  · simp [min_eq_right h, min_eq_right (Nat.mul_le_mul_left n h)]

private lemma exp_two_pi_I_mul_int (m : ℤ) :
    Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (m : ℂ)) = 1 := by
  rw [mul_comm _ (m : ℂ), Complex.exp_int_mul, Complex.exp_two_pi_mul_I]; simp

private lemma conj_exp_of_conj_neg {z : ℂ} (hz : starRingEnd ℂ z = -z) :
    starRingEnd ℂ (Complex.exp z) = Complex.exp (-z) := by rw [← Complex.exp_conj, hz]

private lemma dft_prefactor_mul_conj (n : ℕ) [NeZero n] :
    star ((n : ℂ) ^ (-(1 / 2 : ℂ))) * ((n : ℂ) ^ (-(1 / 2 : ℂ))) = (n : ℂ)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hcpow : (n : ℂ) ^ (-(1 / 2 : ℂ)) = (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_natCast, Complex.ofReal_cpow hn_pos.le]
  rw [hcpow, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.rpow_add hn_pos]
  norm_num [Real.rpow_neg_one, Complex.ofReal_inv]

private lemma sum_exp_root_of_unity (n : ℕ) [NeZero n] (m : ℤ) :
    ∑ r : Fin n, Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (m : ℂ) / n) =
      if (n : ℤ) ∣ m then (n : ℂ) else 0 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let ω : ℂ := Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (m : ℂ) / n)
  have hterm (r : Fin n) :
      Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (m : ℂ) / n) = ω ^ (r : ℕ) := by
    dsimp only [ω]; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hω1 : ω = 1 := by
      dsimp only [ω]
      rw [show (2 : ℂ) * Real.pi * Complex.I * ((n : ℤ) * q : ℤ) / n =
        (2 : ℂ) * Real.pi * Complex.I * (q : ℂ) by push_cast; field_simp, exp_two_pi_I_mul_int]
    simp [hω1]
  · have hωn : ω ^ n = 1 := by
      dsimp only [ω]; rw [← Complex.exp_nat_mul,
        show (n : ℂ) * ((2 : ℂ) * Real.pi * Complex.I * (m : ℂ) / n) =
          (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) by field_simp, exp_two_pi_I_mul_int]
    have hω_ne : ω ≠ 1 := fun h1 ↦ by
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
      have hmul : (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) =
          (2 : ℂ) * Real.pi * Complex.I * ((q : ℂ) * (n : ℂ)) := by
        calc (2 : ℂ) * Real.pi * Complex.I * (m : ℂ)
            = ((2 : ℂ) * Real.pi * Complex.I * (m : ℂ) / n) * n := by field_simp
          _ = ((q : ℂ) * ((2 : ℂ) * Real.pi * Complex.I)) * n := by rw [hq]
          _ = (2 : ℂ) * Real.pi * Complex.I * ((q : ℂ) * (n : ℂ)) := by ring
      have hmnC : (m : ℂ) = ((n : ℤ) * q : ℤ) := by
        have h' := mul_left_cancel₀ two_pi_I_ne_zero hmul; push_cast; linear_combination h'
      exact hdvd ⟨q, Int.cast_injective hmnC⟩
    rw [geom_sum_eq hω_ne n, hωn, sub_self, zero_div]

private lemma fin_sub_dvd_iff {n : ℕ} (j k : Fin n) :
    (n : ℤ) ∣ ((k : ℤ) - (j : ℤ)) ↔ j = k := by
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
  have hj := j.isLt; have hk := k.isLt; have hq0 : q = 0 := by nlinarith
  subst hq0; exact Fin.ext (by omega)

/-- The normalized `n × n` unitary discrete Fourier transform matrix `F_n ∈ U(n)` (`n ≥ 1`), with
`(j, r)` entry `n^(-1/2) exp(2π i j r / n)`. -/
@[expose] def normalizedDftUnitary (n : ℕ) [NeZero n] : unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.of fun j r : Fin n ↦
      (n : ℂ) ^ (-(1 / 2 : ℂ)) *
        Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (r : ℂ) / n),
    Matrix.mem_unitaryGroup_iff'.mpr (by
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      change (Matrix.of fun j r : Fin n ↦ (n : ℂ) ^ (-(1 / 2 : ℂ)) * Complex.exp
            ((2 : ℂ) * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / n))ᴴ *
          (Matrix.of fun j r : Fin n ↦ (n : ℂ) ^ (-(1 / 2 : ℂ)) * Complex.exp
            ((2 : ℂ) * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / n)) = 1
      ext j k; rw [Matrix.mul_apply, Matrix.one_apply]
      have hterm (r : Fin n) :
          (Matrix.of fun j r : Fin n ↦ (n : ℂ) ^ (-(1 / 2 : ℂ)) * Complex.exp
            ((2 : ℂ) * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / n))ᴴ j r *
          (Matrix.of fun j r : Fin n ↦ (n : ℂ) ^ (-(1 / 2 : ℂ)) * Complex.exp
            ((2 : ℂ) * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / n)) r k =
          (n : ℂ)⁻¹ * Complex.exp ((2 : ℂ) * Real.pi * Complex.I * (r : ℂ) *
            (((k : ℤ) - (j : ℤ) : ℤ) : ℂ) / n) := by
        simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, map_mul]
        rw [conj_exp_of_conj_neg (by simp [Complex.conj_ofReal, Complex.conj_ofNat]; ring),
          ← RCLike.star_def, mul_mul_mul_comm, dft_prefactor_mul_conj, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [Finset.sum_congr rfl fun r _ ↦ hterm r, ← Finset.mul_sum, sum_exp_root_of_unity]
      by_cases hjk : j = k
      · simp [hjk, inv_mul_cancel₀ hnC]
      · simp [hjk, mt (fin_sub_dvd_iff j k).mp hjk])⟩

/-- Entry formula for `Matrix.normalizedDftUnitary`. -/
@[simp, grind =]
theorem normalizedDftUnitary_apply (n : ℕ) [NeZero n] (j r : Fin n) :
    (normalizedDftUnitary n : Matrix (Fin n) (Fin n) ℂ) j r =
      (n : ℂ) ^ (-(1 / 2 : ℂ)) *
        Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (r : ℂ) / n) := rfl

/-- The `j`-th discrete Fourier transform symbol block `∑_{r < n} exp(-2π i j r / n) • B r` of a
block tuple `B : Fin n → Matrix α β ℂ`. -/
@[expose] def dftBlock {n : ℕ} {α β : Type*} (B : Fin n → Matrix α β ℂ) (j : Fin n) :
    Matrix α β ℂ :=
  ∑ r : Fin n,
    Complex.exp (-(2 : ℂ) * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (r : ℂ) / n) • B r

/-- Definitional expansion of `Matrix.dftBlock`. -/
theorem dftBlock_def {n : ℕ} {α β : Type*} (B : Fin n → Matrix α β ℂ) (j : Fin n) :
    dftBlock B j =
      ∑ r : Fin n,
        Complex.exp (-(2 : ℂ) * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (r : ℂ) / n) • B r := rfl

/-- Entry formula for `Matrix.dftBlock`. -/
@[simp, grind =]
theorem dftBlock_apply {n : ℕ} {α β : Type*} (B : Fin n → Matrix α β ℂ) (j : Fin n)
    (a : α) (b : β) :
    dftBlock B j a b =
      ∑ r : Fin n,
        Complex.exp (-(2 : ℂ) * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (r : ℂ) / n) * B r a b := by
  simp [dftBlock_def, Matrix.sum_apply]

/-- **Unitary DFT block-diagonalization of block circulant matrices.** For `n ≥ 1` and any block
tuple `B : Fin n → Matrix (Fin s) (Fin t) ℂ`, conjugating `blockCirculant B` by `F_n ⊗ I_s` and
`F_n ⊗ I_t` yields the block-diagonal matrix with diagonal blocks `dftBlock B j`. -/
theorem conjTranspose_normalizedDftUnitary_mul_blockCirculant_mul_normalizedDftUnitary
    (n : ℕ) [NeZero n] {s t : ℕ} (B : Fin n → Matrix (Fin s) (Fin t) ℂ) :
    (((normalizedDftUnitary n : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ
          (1 : Matrix (Fin s) (Fin s) ℂ))ᴴ *
        blockCirculant B *
        ((normalizedDftUnitary n : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ
          (1 : Matrix (Fin t) (Fin t) ℂ))) =
      Matrix.of fun p q ↦ if p.1 = q.1 then dftBlock B p.1 p.2 q.2 else 0 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let Fn : Matrix (Fin n) (Fin n) ℂ := normalizedDftUnitary n
  ext ⟨j, a⟩ ⟨k, b⟩; rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
  have hsum1 :
      ∑ q : Fin n × Fin t,
          (∑ p : Fin n × Fin s,
            (Fn ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ))ᴴ (j, a) p * blockCirculant B p q) *
            (Fn ⊗ₖ (1 : Matrix (Fin t) (Fin t) ℂ)) q (k, b) =
        ∑ q : Fin n, ∑ p : Fin n, star (Fn p j) * B (p - q) a b * Fn q k := by
    simp only [Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, RCLike.star_def, apply_ite (starRingEnd ℂ), map_zero, ite_mul, zero_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, blockCirculant_apply,
      Finset.sum_mul, mul_one]
  rw [hsum1, Matrix.of_apply]
  have hshift (q : Fin n) :
      (∑ p : Fin n, star (Fn p j) * B (p - q) a b * Fn q k) =
      ∑ r : Fin n,
        (n : ℂ)⁻¹ * Complex.exp (-(2 : ℂ) * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / n) *
          B r a b * Complex.exp ((2 : ℂ) * Real.pi * Complex.I * (q : ℂ) *
            (((k : ℤ) - (j : ℤ) : ℤ) : ℂ) / n) := by
    refine (Fintype.sum_equiv (Equiv.addLeft q) _ _ fun r ↦ ?_).symm; symm
    change star (Fn (q + r) j) * B ((q + r) - q) a b * Fn q k = _
    rw [add_sub_cancel_left]; simp only [Fn, normalizedDftUnitary_apply, RCLike.star_def, map_mul]
    have hconj :
        starRingEnd ℂ (Complex.exp ((2 : ℂ) * Real.pi * Complex.I *
          ((q + r : Fin n) : ℂ) * (j : ℂ) / n)) =
        Complex.exp (-((2 : ℂ) * Real.pi * Complex.I * ((q : ℂ) + (r : ℂ)) * (j : ℂ) / n)) := by
      rw [conj_exp_of_conj_neg (by simp [Complex.conj_ofReal, Complex.conj_ofNat]; ring)]
      have hdiv : (((q + r : Fin n).val : ℕ) : ℂ) =
          (q : ℂ) + (r : ℂ) - (((q.val + r.val) / n : ℕ) : ℂ) * (n : ℂ) := by
        have h1 : (((q.val + r.val) % n : ℕ) : ℤ) + ((n * ((q.val + r.val) / n) : ℕ) : ℤ) =
            ((q.val + r.val : ℕ) : ℤ) := by exact_mod_cast Nat.mod_add_div (q.val + r.val) n
        rw [Nat.cast_mul, mul_comm (n : ℤ), Nat.cast_add] at h1
        exact_mod_cast (show ((q + r : Fin n).val : ℤ) =
          (q.val : ℤ) + (r.val : ℤ) - (((q.val + r.val) / n : ℕ) : ℤ) * (n : ℤ) by
          rw [Fin.val_add]; omega)
      have hexp_eq :
          -((2 : ℂ) * Real.pi * Complex.I * ((q + r : Fin n) : ℂ) * (j : ℂ) / n) =
            -((2 : ℂ) * Real.pi * Complex.I * ((q : ℂ) + (r : ℂ)) * (j : ℂ) / n) +
              (2 : ℂ) * Real.pi * Complex.I * ((((q.val + r.val) / n : ℕ) : ℤ) * (j : ℤ) : ℤ) := by
        rw [hdiv]; simp only [Int.cast_mul, Int.cast_natCast]; field_simp; ring
      rw [hexp_eq, Complex.exp_add, exp_two_pi_I_mul_int, mul_one]
    rw [hconj, ← RCLike.star_def, mul_right_comm _ (B r a b), mul_mul_mul_comm,
      dft_prefactor_mul_conj, ← Complex.exp_add]
    have harg : -((2 : ℂ) * Real.pi * Complex.I * ((q : ℂ) + (r : ℂ)) * (j : ℂ) / n) +
        (2 : ℂ) * Real.pi * Complex.I * (q : ℂ) * (k : ℂ) / n =
        -(2 : ℂ) * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / n +
          (2 : ℂ) * Real.pi * Complex.I * (q : ℂ) * (((k : ℤ) - (j : ℤ) : ℤ) : ℂ) / n := by
      push_cast; ring
    rw [harg, Complex.exp_add]; ring
  simp_rw [hshift]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_exp_root_of_unity]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, sub_self, dvd_zero, dftBlock_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_right_comm _ _ (n : ℂ), mul_right_comm _ _ (n : ℂ), inv_mul_cancel₀ hnC, one_mul]
  · simp [hjk, mt (fin_sub_dvd_iff j k).mp hjk]

private lemma blockDiag_eq_reindex_blockDiagonal {n s t : ℕ}
    (M : Fin n → Matrix (Fin s) (Fin t) ℂ) :
    (Matrix.of fun (p : Fin n × Fin s) (q : Fin n × Fin t) ↦
        if p.1 = q.1 then M p.1 p.2 q.2 else 0) =
      (Matrix.blockDiagonal M).submatrix (Equiv.prodComm (Fin n) (Fin s))
        (Equiv.prodComm (Fin n) (Fin t)) := by
  ext ⟨j, a⟩ ⟨k, b⟩; simp [Matrix.blockDiagonal_apply]

private lemma weylEigenvalueAvg_blockDiagonal {n s : ℕ} (M : Fin n → Matrix (Fin s) (Fin s) ℂ)
    (F : ℂ → ℝ) :
    weylEigenvalueAvg (Matrix.blockDiagonal M) F =
      (n : ℝ)⁻¹ * ∑ j : Fin n, weylEigenvalueAvg (M j) F := by
  rcases Nat.eq_zero_or_pos n with rfl | _hn; · simp
  rcases Nat.eq_zero_or_pos s with rfl | _hs; · simp
  have hcm : Matrix.charmatrix (Matrix.blockDiagonal M) =
      Matrix.blockDiagonal (fun k ↦ Matrix.charmatrix (M k)) := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    simp only [Matrix.charmatrix_apply, Matrix.blockDiagonal_apply, Matrix.diagonal_apply,
      Prod.mk.injEq]
    by_cases hkk : k = k'
    · subst hkk; simp
    · simp [hkk]
  have hcp : (Matrix.blockDiagonal M).charpoly = ∏ k : Fin n, (M k).charpoly := by
    rw [Matrix.charpoly, hcm, Matrix.det_blockDiagonal]; rfl
  have hroots :
      (Matrix.blockDiagonal M).charpoly.roots = ∑ j : Fin n, (M j).charpoly.roots := by
    rw [hcp, Polynomial.roots_prod _ Finset.univ (Finset.prod_ne_zero_iff.mpr fun j _ ↦
      (M j).charpoly_monic.ne_zero)]
    induction Finset.univ (α := Fin n) using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.insert_val_of_notMem ha, Multiset.cons_bind, Finset.sum_insert ha, ih]
  have hmap : ∀ S : Finset (Fin n),
      (Multiset.map F (∑ j ∈ S, (M j).charpoly.roots)).sum =
        ∑ j ∈ S, (Multiset.map F (M j).charpoly.roots).sum := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => simp [Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih]
  rw [weylEigenvalueAvg_def, hroots, hmap Finset.univ]
  simp only [weylEigenvalueAvg_def, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_inv,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma blockDiagonal_mul_conjTranspose {n s t : ℕ}
    (M : Fin n → Matrix (Fin s) (Fin t) ℂ) :
    Matrix.blockDiagonal M * (Matrix.blockDiagonal M)ᴴ =
      Matrix.blockDiagonal fun j ↦ M j * (M j)ᴴ := by
  ext ⟨a, j⟩ ⟨b, k⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.blockDiagonal_apply,
    Fintype.sum_prod_type]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Finset.sum_eq_single j] <;> simp +contextual [eq_comm]
  · simp only [hjk, ↓reduceIte]
    exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ by
      by_cases hjc : j = c
      · subst hjc; simp [Ne.symm hjk]
      · simp [hjc]

private lemma weylSingularValueAvg_sq_eq_weylEigenvalueAvg_mul_conjTranspose {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hle : Fintype.card α ≤ Fintype.card β) (A : Matrix α β ℂ) (F : ℝ → ℝ) :
    weylSingularValueAvg A F =
      weylEigenvalueAvg (A * Aᴴ) (fun z ↦ F (Real.sqrt z.re)) := by
  have hAA : (A * Aᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self A
  have hsv_adj : (toEuclideanLin Aᴴ).singularValues = (toEuclideanLin A).singularValues := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  have hsq (k : Fin (Fintype.card α)) :
      (toEuclideanLin A).singularValues k = Real.sqrt (hAA.eigenvalues₀ k) := by
    have h1 := (toEuclideanLin Aᴴ).sq_singularValues_fin finrank_euclideanSpace k
    rw [hsv_adj] at h1
    have hadj : (LinearMap.adjoint (toEuclideanLin Aᴴ) ∘ₗ toEuclideanLin Aᴴ) =
        (A * Aᴴ).toEuclideanLin := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_conjTranspose]
      simpa only [toEuclideanLin] using (toLpLin_mul_same (p := 2) A Aᴴ).symm
    have hsymm :
        (toEuclideanLin Aᴴ).isSymmetric_adjoint_comp_self.eigenvalues finrank_euclideanSpace k =
          hAA.eigenvalues₀ k := by
      rw [IsHermitian.eigenvalues₀]
      exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr hadj
        (toEuclideanLin Aᴴ).isSymmetric_adjoint_comp_self
        (isSymmetric_toEuclideanLin_iff.mpr hAA) finrank_euclideanSpace) k
    rw [hsymm] at h1; rw [← h1, Real.sqrt_sq ((toEuclideanLin A).singularValues_nonneg k)]
  rw [weylSingularValueAvg_def, min_eq_left hle, weylEigenvalueAvg_eq_sum_eigenvalues₀ hAA]
  simp_rw [hsq, Complex.ofReal_re]

private lemma weylSingularValueAvg_blockDiagonal {n s t : ℕ}
    (M : Fin n → Matrix (Fin s) (Fin t) ℂ) (F : ℝ → ℝ) :
    weylSingularValueAvg (Matrix.blockDiagonal M) F =
      (n : ℝ)⁻¹ * ∑ j : Fin n, weylSingularValueAvg (M j) F := by
  rcases le_total s t with hst | hts
  · have hnst : Fintype.card (Fin s × Fin n) ≤ Fintype.card (Fin t × Fin n) := by
      simp only [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_le_mul_right n hst
    rw [weylSingularValueAvg_sq_eq_weylEigenvalueAvg_mul_conjTranspose hnst,
      blockDiagonal_mul_conjTranspose, weylEigenvalueAvg_blockDiagonal]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦
      (weylSingularValueAvg_sq_eq_weylEigenvalueAvg_mul_conjTranspose
        (by simpa using hst) (M j) F).symm
  · rw [← weylSingularValueAvg_conjTranspose]
    have hct : (Matrix.blockDiagonal M)ᴴ = Matrix.blockDiagonal fun j ↦ (M j)ᴴ := by
      ext ⟨b, k⟩ ⟨a, j⟩; simp only [Matrix.conjTranspose_apply, Matrix.blockDiagonal_apply]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk, Ne.symm hjk]
    have hnts : Fintype.card (Fin t × Fin n) ≤ Fintype.card (Fin s × Fin n) := by
      simp only [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_le_mul_right n hts
    rw [hct, weylSingularValueAvg_sq_eq_weylEigenvalueAvg_mul_conjTranspose hnts,
      blockDiagonal_mul_conjTranspose, weylEigenvalueAvg_blockDiagonal]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← weylSingularValueAvg_conjTranspose (M j)]
      exact (weylSingularValueAvg_sq_eq_weylEigenvalueAvg_mul_conjTranspose
        (by simpa using hts) (M j)ᴴ F).symm

private def dftKronUnitary (n s : ℕ) [NeZero n] : unitaryGroup (Fin n × Fin s) ℂ :=
  ⟨(normalizedDftUnitary n : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ),
    Matrix.kronecker_mem_unitary (normalizedDftUnitary n).2 (one_mem _)⟩

/-- **Exact Weyl singular-value average of a block circulant matrix.** For `n ≥ 1`,
`weylSingularValueAvg (blockCirculant B) F` equals the average over `j : Fin n` of
`weylSingularValueAvg (dftBlock B j) F`. -/
theorem weylSingularValueAvg_blockCirculant (n : ℕ) [NeZero n] {s t : ℕ}
    (B : Fin n → Matrix (Fin s) (Fin t) ℂ) (F : ℝ → ℝ) :
    weylSingularValueAvg (blockCirculant B) F =
      (n : ℝ)⁻¹ * ∑ j : Fin n, weylSingularValueAvg (dftBlock B j) F := by
  have h1 : weylSingularValueAvg (blockCirculant B) F =
      weylSingularValueAvg
        ((dftKronUnitary n s : Matrix (Fin n × Fin s) (Fin n × Fin s) ℂ)ᴴ *
          blockCirculant B *
          (dftKronUnitary n t : Matrix (Fin n × Fin t) (Fin n × Fin t) ℂ)) F := by
    have hUs : (dftKronUnitary n s : Matrix (Fin n × Fin s) (Fin n × Fin s) ℂ)ᴴ =
        ((star (dftKronUnitary n s) : unitaryGroup _ ℂ) :
          Matrix (Fin n × Fin s) (Fin n × Fin s) ℂ) := rfl
    rw [hUs, weylSingularValueAvg_mul_unitary, weylSingularValueAvg_unitary_mul]
  rw [h1]
  change weylSingularValueAvg (((normalizedDftUnitary n : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ
      (1 : Matrix (Fin s) (Fin s) ℂ))ᴴ * blockCirculant B *
    ((normalizedDftUnitary n : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ
      (1 : Matrix (Fin t) (Fin t) ℂ))) F = _
  rw [conjTranspose_normalizedDftUnitary_mul_blockCirculant_mul_normalizedDftUnitary,
    blockDiag_eq_reindex_blockDiagonal, weylSingularValueAvg_submatrix,
    weylSingularValueAvg_blockDiagonal]

/-- **Exact Weyl eigenvalue average of a square block circulant matrix.** For `n ≥ 1`,
`weylEigenvalueAvg (blockCirculant B) F` equals the average over `j : Fin n` of
`weylEigenvalueAvg (dftBlock B j) F`. -/
theorem weylEigenvalueAvg_blockCirculant (n : ℕ) [NeZero n] {s : ℕ}
    (B : Fin n → Matrix (Fin s) (Fin s) ℂ) (F : ℂ → ℝ) :
    weylEigenvalueAvg (blockCirculant B) F =
      (n : ℝ)⁻¹ * ∑ j : Fin n, weylEigenvalueAvg (dftBlock B j) F := by
  let Mu := Unitary.toUnits (dftKronUnitary n s)
  have h1 : weylEigenvalueAvg (blockCirculant B) F =
      weylEigenvalueAvg ((Mu⁻¹ : (Matrix _ _ ℂ)ˣ).val * blockCirculant B *
        (Mu⁻¹ : (Matrix _ _ ℂ)ˣ).val⁻¹) F :=
    (weylEigenvalueAvg_units_conj Mu⁻¹ (blockCirculant B) F).symm
  have hinv_r : (Mu⁻¹ : (Matrix _ _ ℂ)ˣ).val⁻¹ =
      (normalizedDftUnitary n : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ) :=
    Matrix.inv_eq_right_inv (Units.inv_mul Mu)
  rw [h1, hinv_r]
  change weylEigenvalueAvg
    (((normalizedDftUnitary n : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ 1)ᴴ * blockCirculant B *
      ((normalizedDftUnitary n : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ 1)) F = _
  rw [conjTranspose_normalizedDftUnitary_mul_blockCirculant_mul_normalizedDftUnitary,
    blockDiag_eq_reindex_blockDiagonal, weylEigenvalueAvg_submatrix,
    weylEigenvalueAvg_blockDiagonal]

end DFTBlockCirculant

/-! ### 2. Trigonometric Polynomial Case of Szegő–Tilli -/

section TrigPoly

/-- Matrix-valued trigonometric polynomial `∑_{k = -K}^K exp(i k θ) • C_k` of degree at most `K`.
-/
@[expose] def trigPolyMat {s t : ℕ} (K : ℕ) (C : ℤ → Matrix (Fin s) (Fin t) ℂ) (θ : ℝ) :
    Matrix (Fin s) (Fin t) ℂ :=
  ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), Complex.exp ((k : ℂ) * Complex.I * θ) • C k

/-- Definitional expansion of `Matrix.trigPolyMat`. -/
theorem trigPolyMat_def {s t : ℕ} (K : ℕ) (C : ℤ → Matrix (Fin s) (Fin t) ℂ) (θ : ℝ) :
    trigPolyMat K C θ =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), Complex.exp ((k : ℂ) * Complex.I * θ) • C k := rfl

/-- Entry formula for `Matrix.trigPolyMat`. -/
@[simp, grind =]
theorem trigPolyMat_apply {s t : ℕ} (K : ℕ) (C : ℤ → Matrix (Fin s) (Fin t) ℂ) (θ : ℝ)
    (a : Fin s) (b : Fin t) :
    trigPolyMat K C θ a b =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), Complex.exp ((k : ℂ) * Complex.I * θ) * C k a b := by
  simp [trigPolyMat_def, Matrix.sum_apply]

/-- Every matrix-valued trigonometric polynomial is continuous. -/
@[continuity, fun_prop]
theorem continuous_trigPolyMat {s t : ℕ} (K : ℕ) (C : ℤ → Matrix (Fin s) (Fin t) ℂ) :
    Continuous (trigPolyMat K C) := by
  refine continuous_matrix fun a b ↦ ?_
  simp_rw [trigPolyMat_apply]; exact continuous_finsetSum _ fun k _ ↦ (by fun_prop)

/-- Every matrix-valued trigonometric polynomial is `2π`-periodic. -/
theorem periodic_trigPolyMat {s t : ℕ} (K : ℕ) (C : ℤ → Matrix (Fin s) (Fin t) ℂ) :
    Function.Periodic (trigPolyMat K C) (2 * Real.pi) := by
  intro θ; ext a b; simp only [trigPolyMat_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (k : ℂ) * Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
      (k : ℂ) * Complex.I * (θ : ℂ) + (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (k : ℂ) by
    push_cast; ring, Complex.exp_add, exp_two_pi_I_mul_int, mul_one]

private lemma fourierCoeffMat_trigPolyMat {s t : ℕ} (K : ℕ)
    (C : ℤ → Matrix (Fin s) (Fin t) ℂ) (m : ℤ) :
    fourierCoeffMat (trigPolyMat K C) m =
      if m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then C m else 0 := by
  classical
  have hgen (S : Finset ℤ) :
      fourierCoeffMat (fun θ ↦ ∑ k ∈ S, Complex.exp ((k : ℂ) * Complex.I * θ) • C k) m =
        if m ∈ S then C m else 0 := by
    induction S using Finset.induction_on with
    | empty => exact fourierCoeffMat_zero m
    | insert k S hk ih =>
      have hfun : (fun θ : ℝ ↦ ∑ r ∈ insert k S, Complex.exp ((r : ℂ) * Complex.I * θ) • C r) =
          (fun θ : ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * θ) • C k) +
            (fun θ : ℝ ↦ ∑ r ∈ S, Complex.exp ((r : ℂ) * Complex.I * θ) • C r) := by
        ext θ a b; simp [Finset.sum_insert hk]
      have h1 : ∀ a b, IntervalIntegrable
          (fun θ : ℝ ↦ (Complex.exp ((k : ℂ) * Complex.I * θ) • C k) a b)
          volume (-Real.pi) Real.pi := fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _
      have h2 : ∀ a b, IntervalIntegrable
          (fun θ : ℝ ↦ (∑ r ∈ S, Complex.exp ((r : ℂ) * Complex.I * θ) • C r) a b)
          volume (-Real.pi) Real.pi := fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _
      rw [hfun, fourierCoeffMat_add_of_entry h1 h2, fourierCoeffMat_exp_smul, ih]
      by_cases hmk : m = k
      · subst hmk; simp [hk]
      · by_cases hmS : m ∈ S <;> simp [hmk, hmS]
  exact hgen (Finset.Icc (-(K : ℤ)) (K : ℤ))

/-- Circular block tuple of length `n` matching the trigonometric polynomial `trigPolyMat K C`. -/
@[expose] def circulantTrigBlocks {s t : ℕ} (K : ℕ) (C : ℤ → Matrix (Fin s) (Fin t) ℂ) (n : ℕ)
    (r : Fin n) : Matrix (Fin s) (Fin t) ℂ :=
  if (r : ℕ) ≤ K then C (r : ℤ)
  else if n - K ≤ (r : ℕ) then C ((r : ℤ) - (n : ℤ))
  else 0

/-- Definitional expansion of `Matrix.circulantTrigBlocks`. -/
theorem circulantTrigBlocks_def {s t : ℕ} (K : ℕ) (C : ℤ → Matrix (Fin s) (Fin t) ℂ) (n : ℕ)
    (r : Fin n) :
    circulantTrigBlocks K C n r =
      if (r : ℕ) ≤ K then C (r : ℤ)
      else if n - K ≤ (r : ℕ) then C ((r : ℤ) - (n : ℤ))
      else 0 := rfl

/-- For `2 * K < n`, the `j`-th DFT block of `circulantTrigBlocks K C n` evaluates
`trigPolyMat K C` at `-2π j / n`. -/
theorem dftBlock_circulantTrigBlocks {s t : ℕ} (K : ℕ) (C : ℤ → Matrix (Fin s) (Fin t) ℂ)
    {n : ℕ} (hn : 2 * K < n) (j : Fin n) :
    dftBlock (circulantTrigBlocks K C n) j = trigPolyMat K C (-2 * Real.pi * (j : ℝ) / n) := by
  have hn_pos : 0 < n := by omega
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  let S₁ : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ (r : ℕ) ≤ K
  let S₂ : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ n - K ≤ (r : ℕ)
  have hdisj_S : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2; omega
  ext a b; rw [dftBlock_apply, trigPolyMat_apply]
  have hsplit_univ :
      (∑ r : Fin n,
        Complex.exp (-(2 : ℂ) * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / n) *
          circulantTrigBlocks K C n r a b) =
      (∑ r ∈ S₁,
        Complex.exp (-(2 : ℂ) * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / n) * C (r : ℤ) a b) +
      (∑ r ∈ S₂,
        Complex.exp (-(2 : ℂ) * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / n) *
          C ((r : ℤ) - (n : ℤ)) a b) := by
    rw [← Finset.sum_subset (Finset.subset_univ (S₁ ∪ S₂)) fun r _ hr ↦ ?_,
      Finset.sum_union hdisj_S]
    · congr 1
      · exact Finset.sum_congr rfl fun r hr ↦ by
          simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          simp [circulantTrigBlocks, hr]
      · exact Finset.sum_congr rfl fun r hr ↦ by
          simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          simp [circulantTrigBlocks, hr, show ¬ (r : ℕ) ≤ K by omega]
    · simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or] at hr
      simp [circulantTrigBlocks, hr.1, hr.2]
  rw [hsplit_univ]
  have hIcc_union :
      Finset.Icc (-(K : ℤ)) (K : ℤ) =
        Finset.Icc (0 : ℤ) (K : ℤ) ∪ Finset.Icc (-(K : ℤ)) (-1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hIcc_disj : Disjoint (Finset.Icc (0 : ℤ) (K : ℤ)) (Finset.Icc (-(K : ℤ)) (-1)) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by simp only [Finset.mem_Icc] at hk1 hk2; omega
  rw [hIcc_union, Finset.sum_union hIcc_disj]; congr 1
  · refine Finset.sum_bij (fun (r : Fin n) _ ↦ (r : ℤ)) ?_ ?_ ?_ fun r _ ↦ ?_
    · intro r hr; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [Finset.mem_Icc]; omega
    · intro r₁ _ r₂ _ h; exact Fin.ext (by exact_mod_cast h)
    · intro k hk; simp only [Finset.mem_Icc] at hk; lift k to ℕ using hk.1
      refine ⟨⟨k, by omega⟩, ?_, rfl⟩
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]; exact_mod_cast hk.2
    · congr 2; push_cast; ring
  · refine Finset.sum_bij (fun (r : Fin n) _ ↦ (r : ℤ) - (n : ℤ)) ?_ ?_ ?_ fun r _ ↦ ?_
    · intro r hr; simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have := r.isLt; simp only [Finset.mem_Icc]; omega
    · intro r₁ _ r₂ _ h; exact Fin.ext (by omega)
    · intro k hk; simp only [Finset.mem_Icc] at hk
      lift (k + (n : ℤ)) to ℕ using (by omega : 0 ≤ k + (n : ℤ)) with m hm
      refine ⟨⟨m, by omega⟩, ?_, by dsimp only; omega⟩
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · have harg :
          -(2 : ℂ) * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / n =
            (((r : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I *
              ((-2 * Real.pi * (j : ℝ) / n : ℝ) : ℂ) +
              (2 : ℂ) * Real.pi * Complex.I * (-(j : ℤ) : ℤ) := by
        push_cast; field_simp; ring
      rw [harg, Complex.exp_add, exp_two_pi_I_mul_int, mul_one]

private lemma rank_le_card_of_row_support {α β γ : Type*} [Fintype β] [Fintype γ]
    (M : Matrix α β ℂ) (φ : γ → α) (hφ : Function.Injective φ)
    (hsupp : ∀ i j, M i j ≠ 0 → ∃ u, φ u = i) : M.rank ≤ Fintype.card γ := by
  classical
  let L : Matrix α γ ℂ := Matrix.of fun i u ↦ if i = φ u then 1 else 0
  let R : Matrix γ β ℂ := Matrix.of fun u j ↦ M (φ u) j
  have hfac : M = L * R := by
    ext i j; rw [Matrix.mul_apply]
    by_cases hi : ∃ u, φ u = i
    · obtain ⟨u₀, hu₀⟩ := hi
      rw [Finset.sum_eq_single u₀]
      · simp [L, R, hu₀]
      · intro u _ hu; by_cases hi_eq : i = φ u
        · exact absurd (hφ (hi_eq.symm.trans hu₀.symm)) hu
        · simp [L, hi_eq]
      · intro hm; exact (hm (Finset.mem_univ u₀)).elim
    · have h0 : M i j = 0 := by by_contra hne; exact hi (hsupp i j hne)
      rw [h0]; symm
      exact Finset.sum_eq_zero fun u _ ↦ by simp [L, show i ≠ φ u from fun h ↦ hi ⟨u, h.symm⟩]
  rw [hfac]; exact (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width

/-- For `2 * K < n`, the difference `T_n(P) - C_n(P)` between the block Toeplitz matrix and the
matching block circulant matrix of a degree-`K` trigonometric polynomial has rank at most
`2 * K * min s t`. -/
theorem rank_blockToeplitzSymbol_sub_blockCirculant_le {s t : ℕ} (K : ℕ)
    (C : ℤ → Matrix (Fin s) (Fin t) ℂ) {n : ℕ} (hn : 2 * K < n) :
    (blockToeplitzSymbol n n (trigPolyMat K C) -
        blockCirculant (circulantTrigBlocks K C n)).rank ≤ 2 * K * min s t := by
  let E := blockToeplitzSymbol n n (trigPolyMat K C) -
    blockCirculant (circulantTrigBlocks K C n)
  have hsupport : ∀ (i j : Fin n) (a : Fin s) (b : Fin t),
      E (i, a) (j, b) ≠ 0 →
        ((i : ℕ) < K ∨ n - K ≤ (i : ℕ)) ∧ ((j : ℕ) < K ∨ n - K ≤ (j : ℕ)) := by
    intro i j a b hne
    have hzero : ∀ m : Fin n, m = i ∨ m = j → K ≤ (m : ℕ) → (m : ℕ) < n - K → False := by
      intro m hm_ij hm1 hm2; apply hne
      simp only [E, Matrix.sub_apply, blockToeplitzSymbol_apply, fourierCoeffMat_trigPolyMat,
        blockCirculant_apply, circulantTrigBlocks]
      have hi_lt := i.isLt; have hj_lt := j.isLt
      rcases le_or_gt (j : ℕ) (i : ℕ) with hji | hij
      · have hsub : ((i - j : Fin n) : ℕ) = (i : ℕ) - (j : ℕ) := by
          rw [Fin.val_sub, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        by_cases hK : (i : ℕ) - (j : ℕ) ≤ K
        · have hmem : (i : ℤ) - (j : ℤ) ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
            rw [Finset.mem_Icc]; omega
          simp [hmem, hsub, hK, Nat.cast_sub hji]
        · have hmem : (i : ℤ) - (j : ℤ) ∉ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
            rw [Finset.mem_Icc]; omega
          have hnot : ¬ n - K ≤ (i : ℕ) - (j : ℕ) := by
            rcases hm_ij with rfl | rfl <;> omega
          simp [hmem, hsub, hK, hnot]
      · have hsub : ((i - j : Fin n) : ℕ) = n - (j : ℕ) + (i : ℕ) := by
          rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]
        by_cases hK : (j : ℕ) - (i : ℕ) ≤ K
        · have hmem : (i : ℤ) - (j : ℤ) ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
            rw [Finset.mem_Icc]; omega
          simp only [hmem, ↓reduceIte, hsub, show ¬ n - (j : ℕ) + (i : ℕ) ≤ K by omega,
            show n - K ≤ n - (j : ℕ) + (i : ℕ) by omega]
          rw [show (((n - (j : ℕ) + (i : ℕ) : ℕ) : ℤ) - (n : ℤ)) = (i : ℤ) - (j : ℤ) by omega,
            sub_self]
        · have hmem : (i : ℤ) - (j : ℤ) ∉ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
            rw [Finset.mem_Icc]; omega
          simp [hmem, hsub, show ¬ n - (j : ℕ) + (i : ℕ) ≤ K by omega,
            show ¬ n - K ≤ n - (j : ℕ) + (i : ℕ) by rcases hm_ij with rfl | rfl <;> omega]
    exact ⟨by by_contra h; push Not at h; exact hzero i (Or.inl rfl) h.1 h.2,
      by by_contra h; push Not at h; exact hzero j (Or.inr rfl) h.1 h.2⟩
  let φ : Fin (2 * K) → Fin n := fun u ↦
    if hu : (u : ℕ) < K then ⟨u.1, by omega⟩ else ⟨n - K + (u.1 - K), by omega⟩
  have hφ_inj : Function.Injective φ := fun u v huv ↦ by
    have hv := congrArg Fin.val huv; dsimp only [φ] at hv
    split_ifs at hv with h1 h2 h2 <;> simp only at hv <;> exact Fin.ext (by omega)
  have hexists_φ : ∀ i : Fin n, (i : ℕ) < K ∨ n - K ≤ (i : ℕ) → ∃ u : Fin (2 * K), φ u = i := by
    intro i hi; rcases hi with h1 | h2
    · exact ⟨⟨i.1, by omega⟩, Fin.ext (by dsimp only [φ]; simp [h1])⟩
    · have := i.isLt
      exact ⟨⟨K + (i.1 - (n - K)), by omega⟩,
        Fin.ext (by dsimp only [φ]; split_ifs with h <;> simp only <;> omega)⟩
  have hrow : E.rank ≤ 2 * K * s :=
    (rank_le_card_of_row_support E (fun r : Fin (2 * K) × Fin s ↦ (φ r.1, r.2))
      (fun _ _ h ↦ Prod.ext (hφ_inj (Prod.mk.inj h).1) (Prod.mk.inj h).2)
      fun ⟨i, a⟩ ⟨j, b⟩ hne ↦ by
        obtain ⟨u, hu⟩ := hexists_φ i (hsupport i j a b hne).1
        exact ⟨(u, a), Prod.ext hu rfl⟩).trans_eq (by simp)
  have hcol : E.rank ≤ 2 * K * t := by
    rw [← Matrix.rank_transpose]
    exact (rank_le_card_of_row_support Eᵀ (fun r : Fin (2 * K) × Fin t ↦ (φ r.1, r.2))
      (fun _ _ h ↦ Prod.ext (hφ_inj (Prod.mk.inj h).1) (Prod.mk.inj h).2)
      fun ⟨j, b⟩ ⟨i, a⟩ hne ↦ by
        obtain ⟨u, hu⟩ := hexists_φ j (hsupport i j a b hne).2
        exact ⟨(u, b), Prod.ext hu rfl⟩).trans_eq (by simp)
  rw [← nat_min_mul_left]; exact le_min hrow hcol

private lemma integral_zero_two_pi_eq_neg_pi_pi {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = ∫ θ in -Real.pi..Real.pi, g θ := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) 0 Real.pi)
    (hg.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) (-Real.pi) 0)
    (hg.intervalIntegrable (μ := volume) 0 Real.pi)
  have hcomp := intervalIntegral.integral_comp_add_right (f := g) (a := -Real.pi) (b := 0)
    (2 * Real.pi)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,
    show (0 : ℝ) + 2 * Real.pi = 2 * Real.pi by ring] at hcomp
  have hshift : ∫ θ in Real.pi..(2 * Real.pi), g θ = ∫ θ in -Real.pi..(0 : ℝ), g θ := by
    rw [← hcomp]; exact intervalIntegral.integral_congr fun θ _ ↦ hper θ
  linarith

private lemma sum_periodic_neg_div_eq {g : ℝ → ℝ} (hper : Function.Periodic g (2 * Real.pi))
    (n : ℕ) :
    ∑ j : Fin n, g (-2 * Real.pi * (j : ℝ) / n) = ∑ j : Fin n, g (2 * Real.pi * (j : ℝ) / n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  have : NeZero n := ⟨hn.ne'⟩
  refine Fintype.sum_equiv (Equiv.neg (Fin n)) _ _ fun j ↦ ?_
  by_cases hj0 : j = 0
  · subst hj0; simp
  · have hjpos : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
    have hjlt := j.isLt; have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hneg_val : ((-j : Fin n) : ℕ) = n - (j : ℕ) := by
      rw [Fin.val_neg' j, Nat.mod_eq_of_lt (by omega)]
    have hcast : (((-j : Fin n) : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := by
      rw [hneg_val, Nat.cast_sub hjlt.le]
    have harg : (2 : ℝ) * Real.pi * (((-j : Fin n) : ℕ) : ℝ) / (n : ℝ) =
        -2 * Real.pi * (j : ℝ) / (n : ℝ) + 2 * Real.pi := by rw [hcast]; field_simp; ring
    change g (-2 * Real.pi * (j : ℝ) / (n : ℝ)) =
      g (2 * Real.pi * (((-j : Fin n) : ℕ) : ℝ) / (n : ℝ))
    rw [harg, hper]

/-- **Riemann sum convergence on `[-π, π]`** for any `2π`-periodic continuous function
`g : ℝ → ℝ`. -/
theorem tendsto_riemannSum_periodic {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * Real.pi)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, g (2 * Real.pi * (j : ℝ) / n))
      atTop (𝓝 ((2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, g θ)) := by
  rw [← integral_zero_two_pi_eq_neg_pi_pi hg hper, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi / δ)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep_lt : 2 * Real.pi / (n : ℝ) < δ := by
    rw [div_lt_iff₀ hn_pos]
    calc 2 * Real.pi = (2 * Real.pi / δ) * δ := (div_mul_cancel₀ _ hδ.ne').symm
      _ < δ * (n : ℝ) := by
          rw [mul_comm δ]; exact mul_lt_mul_of_pos_right
            (hN.trans_le (by exact_mod_cast (le_max_left _ _).trans hn)) hδ
  let x (k : ℕ) : ℝ := 2 * Real.pi * (k : ℝ) / (n : ℝ)
  have hx0 : x 0 = 0 := by simp [x]
  have hxn : x n = 2 * Real.pi := by simp [x, mul_div_cancel_right₀ _ hn_pos.ne']
  have hint_sum :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = ∑ j : Fin n, ∫ θ in x j.1..x (j.1 + 1), g θ := by
    rw [← hx0, ← hxn,
      ← intervalIntegral.sum_integral_adjacent_intervals (fun k _ ↦ hg.intervalIntegrable _ _),
      Finset.sum_range]
  have hsum_approx :
      |∑ j : Fin n, ((2 * Real.pi / (n : ℝ)) * g (x j.1) - ∫ θ in x j.1..x (j.1 + 1), g θ)| ≤
        (ε / 2) * (2 * Real.pi) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm (j : Fin n) :
        |(2 * Real.pi / (n : ℝ)) * g (x j.1) - ∫ θ in x j.1..x (j.1 + 1), g θ| ≤
          (ε / 2) * (2 * Real.pi / (n : ℝ)) := by
      have hlen : x (j.1 + 1) - x j.1 = 2 * Real.pi / (n : ℝ) := by dsimp only [x]; push_cast; ring
      have hle : x j.1 ≤ x (j.1 + 1) := by linarith [div_pos two_pi_pos hn_pos]
      have hconst : ∫ _ in x j.1..x (j.1 + 1), g (x j.1) = (2 * Real.pi / (n : ℝ)) * g (x j.1) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
      rw [← hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
        (hg.intervalIntegrable _ _)]
      have hbd : ∀ θ ∈ Set.uIoc (x j.1) (x (j.1 + 1)), ‖g (x j.1) - g θ‖ ≤ ε / 2 := by
        intro θ hθ; rw [Set.uIoc_of_le hle] at hθ; have hjlt := j.isLt
        have hx1_mem : x j.1 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
          refine ⟨by dsimp only [x]; positivity, ?_⟩
          dsimp only [x]; rw [div_le_iff₀ hn_pos]
          nlinarith [two_pi_pos, (show (j.1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hjlt.le)]
        have hθ_mem : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
          refine ⟨hx1_mem.1.trans hθ.1.le, hθ.2.trans ?_⟩
          dsimp only [x]; rw [div_le_iff₀ hn_pos]
          have : ((j.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjlt
          nlinarith [two_pi_pos]
        have hdist : dist (x j.1) θ < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hθ.1), neg_sub]; linarith [hθ.2]
        exact (hunif (x j.1) hx1_mem θ hθ_mem hdist).le
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle), hlen] at hint_le
    exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp)
  have hdiff_eq :
      (n : ℝ)⁻¹ * ∑ j : Fin n, g (x j.1) - (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
        (2 * Real.pi)⁻¹ *
          ∑ j : Fin n, ((2 * Real.pi / (n : ℝ)) * g (x j.1) - ∫ θ in x j.1..x (j.1 + 1), g θ) := by
    rw [hint_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]; congr 1; field_simp
  rw [Real.dist_eq]
  change |(n : ℝ)⁻¹ * ∑ j : Fin n, g (x j.1) -
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ| < ε
  rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr two_pi_pos)]
  calc (2 * Real.pi)⁻¹ *
        |∑ j : Fin n, ((2 * Real.pi / (n : ℝ)) * g (x j.1) - ∫ θ in x j.1..x (j.1 + 1), g θ)|
      ≤ (2 * Real.pi)⁻¹ * ((ε / 2) * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hsum_approx (inv_nonneg.mpr two_pi_pos.le)
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

private lemma exists_monotone_sub_monotone_norm_sub_lt {f : ℝ → ℝ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) (ε : ℝ) (hε : 0 < ε) :
    ∃ G₁ G₂ : ℝ → ℝ, Monotone G₁ ∧ Monotone G₂ ∧
      (∃ M : ℝ, 0 ≤ M ∧ (∀ x, 0 ≤ G₁ x ∧ G₁ x ≤ M) ∧ (∀ x, 0 ≤ G₂ x ∧ G₂ x ≤ M)) ∧
      ∀ x : ℝ, |f x - (G₁ x - G₂ x)| ≤ ε := by
  obtain ⟨R₀, hR₀⟩ := hfs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by positivity
  have hf_supp (x : ℝ) (hx : R ≤ |x|) : f x = 0 := by
    by_contra hne
    have hb := hR₀ (subset_tsupport f (Function.mem_support.mpr hne))
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
    linarith [le_max_left R₀ 0]
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuous_iff.mp
    (hfs.uniformContinuous_of_continuous hfc) ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * R / δ)
  set N : ℕ := max N₀ 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  set h : ℝ := 2 * R / (N : ℝ)
  have hh_pos : 0 < h := div_pos (by positivity) hN_pos
  have hh_lt : h < δ := by
    dsimp [h]; rw [div_lt_iff₀ hN_pos]
    calc 2 * R = (2 * R / δ) * δ := (div_mul_cancel₀ _ hδ.ne').symm
      _ < δ * (N : ℝ) := by
          rw [mul_comm δ]; exact mul_lt_mul_of_pos_right
            (hN₀.trans_le (by exact_mod_cast le_max_left N₀ 1)) hδ
  let pt (m : ℕ) : ℝ := -R + (m : ℝ) * h
  have hpt0 : pt 0 = -R := by simp [pt]
  have hptN : pt N = R := by dsimp [pt, h]; rw [mul_div_cancel₀ _ hN_pos.ne']; ring
  let c (m : ℕ) : ℝ := f (pt (m + 1)) - f (pt m)
  let step (m : ℕ) (x : ℝ) : ℝ := if pt (m + 1) ≤ x then 1 else 0
  have hstep_mono (m : ℕ) : Monotone (step m) := fun _ _ hxy ↦ by
    dsimp [step]; split_ifs <;> linarith
  have hstep_bd (m : ℕ) (x : ℝ) : 0 ≤ step m x ∧ step m x ≤ 1 := by
    dsimp [step]; split_ifs <;> norm_num
  let G₁ : ℝ → ℝ := fun x ↦ ∑ m ∈ Finset.range N, max (c m) 0 * step m x
  let G₂ : ℝ → ℝ := fun x ↦ ∑ m ∈ Finset.range N, max (-c m) 0 * step m x
  have hG_bd (sign : ℝ → ℝ) (hsgn : ∀ y, sign y ≤ |y|) (x : ℝ) :
      0 ≤ (∑ m ∈ Finset.range N, max (sign (c m)) 0 * step m x) ∧
        (∑ m ∈ Finset.range N, max (sign (c m)) 0 * step m x) ≤ ∑ m ∈ Finset.range N, |c m| :=
    ⟨Finset.sum_nonneg fun m _ ↦ mul_nonneg (le_max_right _ 0) (hstep_bd m x).1,
      Finset.sum_le_sum fun m _ ↦ (mul_le_mul_of_nonneg_left (hstep_bd m x).2
        (le_max_right _ 0)).trans (by rw [mul_one]; exact max_le (hsgn (c m)) (abs_nonneg _))⟩
  refine ⟨G₁, G₂,
    fun _ _ hxy ↦ Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_left (hstep_mono m hxy) (le_max_right _ 0),
    fun _ _ hxy ↦ Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_left (hstep_mono m hxy) (le_max_right _ 0),
    ⟨∑ m ∈ Finset.range N, |c m|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
      hG_bd id le_abs_self, hG_bd (- ·) fun y ↦ abs_neg y ▸ le_abs_self (-y)⟩, fun x ↦ ?_⟩
  have hdiff : G₁ x - G₂ x = ∑ m ∈ Finset.range N, c m * step m x := by
    dsimp [G₁, G₂]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← sub_mul]; rcases le_total 0 (c m) with hm | hm
    · simp [max_eq_left hm, max_eq_right (neg_nonpos.mpr hm)]
    · simp [max_eq_right hm, max_eq_left (neg_nonneg.mpr hm)]
  rw [hdiff]
  by_cases hx1 : x < pt 1
  · have hsum0 : ∑ m ∈ Finset.range N, c m * step m x = 0 := Finset.sum_eq_zero fun m _ ↦ by
      have : pt 1 ≤ pt (m + 1) := by dsimp [pt]; push_cast; nlinarith
      simp [step, show ¬ pt (m + 1) ≤ x by linarith]
    rw [hsum0, sub_zero]
    by_cases hxL : x ≤ -R
    · rw [hf_supp x (by rw [abs_of_nonpos (by linarith)]; linarith), abs_zero]; exact hε.le
    · push Not at hxL
      have hdist : dist x (pt 0) < δ := by
        rw [Real.dist_eq, hpt0, abs_of_nonneg (by linarith)]
        dsimp [pt] at hx1; push_cast at hx1; linarith
      simpa [hf_supp (-R) (by rw [abs_neg, abs_of_pos hR_pos]), hpt0] using (hunif hdist).le
  · push Not at hx1
    by_cases hxR : pt N ≤ x
    · have hsum0 : ∑ m ∈ Finset.range N, c m * step m x = 0 := by
        have h1 : ∑ m ∈ Finset.range N, c m * step m x =
            ∑ m ∈ Finset.range N, (f (pt (m + 1)) - f (pt m)) :=
          Finset.sum_congr rfl fun m hm ↦ by
            have : pt (m + 1) ≤ pt N := by dsimp [pt]; gcongr; exact_mod_cast Finset.mem_range.mp hm
            simp [step, this.trans hxR, c]
        rw [h1, Finset.sum_range_sub (fun m ↦ f (pt m)) N, hptN, hpt0,
          hf_supp R (by rw [abs_of_pos hR_pos]),
          hf_supp (-R) (by rw [abs_neg, abs_of_pos hR_pos]), sub_self]
      rw [hsum0, sub_zero, hf_supp x (by rw [abs_of_pos (by linarith [hptN])]; linarith [hptN]),
        abs_zero]; exact hε.le
    · push Not at hxR
      have hx_ge : 0 ≤ x - (-R) := by dsimp [pt] at hx1; push_cast at hx1; linarith
      let m₀ : ℕ := Nat.floor ((x - (-R)) / h)
      have hm₀_lt : m₀ < N := by
        rw [Nat.floor_lt (div_nonneg hx_ge hh_pos.le), div_lt_iff₀ hh_pos]
        dsimp [pt, h] at hxR ⊢; rw [mul_div_cancel₀ _ hN_pos.ne'] at hxR ⊢; linarith
      have hpt_le : pt m₀ ≤ x := by
        dsimp [pt]; have := Nat.floor_le (div_nonneg hx_ge hh_pos.le)
        rw [le_div_iff₀ hh_pos] at this; linarith
      have hx_lt_pt : x < pt (m₀ + 1) := by
        dsimp [pt]; have := Nat.lt_floor_add_one ((x - (-R)) / h)
        rw [div_lt_iff₀ hh_pos] at this; push_cast; linarith
      have hsum_eq : ∑ m ∈ Finset.range N, c m * step m x = f (pt m₀) := by
        rw [← Finset.sum_range_add_sum_Ico _ hm₀_lt.le]
        have hpre : ∑ m ∈ Finset.range m₀, c m * step m x = f (pt m₀) := by
          have h1 : ∑ m ∈ Finset.range m₀, c m * step m x =
              ∑ m ∈ Finset.range m₀, (f (pt (m + 1)) - f (pt m)) :=
            Finset.sum_congr rfl fun m hm ↦ by
              have : pt (m + 1) ≤ pt m₀ := by
                dsimp [pt]; gcongr; exact_mod_cast Finset.mem_range.mp hm
              simp [step, this.trans hpt_le, c]
          rw [h1, Finset.sum_range_sub (fun m ↦ f (pt m)) m₀, hpt0,
            hf_supp (-R) (by rw [abs_neg, abs_of_pos hR_pos]), sub_zero]
        have hpost : ∑ m ∈ Finset.Ico m₀ N, c m * step m x = 0 := Finset.sum_eq_zero fun m hm ↦ by
          have : pt (m₀ + 1) ≤ pt (m + 1) := by
            dsimp [pt]; gcongr; exact_mod_cast (Finset.mem_Ico.mp hm).1
          simp [step, show ¬ pt (m + 1) ≤ x by linarith]
        rw [hpre, hpost, add_zero]
      rw [hsum_eq]
      have hdist : dist x (pt m₀) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hpt_le)]
        dsimp [pt] at hx_lt_pt ⊢; push_cast at hx_lt_pt; linarith
      exact (hunif hdist).le

private lemma abs_avg_sub_avg_le_of_interlace {N : ℕ} {a b : Fin N → ℝ} {r : ℕ}
    (hab : ∀ (i : ℕ) (hi : i + r < N), a ⟨i + r, hi⟩ ≤ b ⟨i, by omega⟩)
    (hba : ∀ (i : ℕ) (hi : i + r < N), b ⟨i + r, hi⟩ ≤ a ⟨i, by omega⟩)
    {G : ℝ → ℝ} (hG : Monotone G) {M : ℝ} (hM : ∀ x, 0 ≤ G x ∧ G x ≤ M) :
    |((N : ℝ)⁻¹ * ∑ j : Fin N, G (a j)) - ((N : ℝ)⁻¹ * ∑ j : Fin N, G (b j))| ≤
      ((r : ℝ) / (N : ℝ)) * M := by
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hM0 : 0 ≤ M := (hM 0).1.trans (hM 0).2
  have havg_bd (c : Fin N → ℝ) :
      0 ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, G (c j) ∧ (N : ℝ)⁻¹ * ∑ j : Fin N, G (c j) ≤ M :=
    ⟨mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun j _ ↦ (hM _).1),
      (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ ↦ (hM _).2).trans_eq
        (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]))
        (inv_nonneg.mpr hN_pos.le)).trans_eq (inv_mul_cancel_left₀ hN_pos.ne' M)⟩
  rcases le_or_gt N r with hNr | hrN
  · have hdiff : |((N : ℝ)⁻¹ * ∑ j : Fin N, G (a j)) - ((N : ℝ)⁻¹ * ∑ j : Fin N, G (b j))| ≤ M :=
      abs_sub_le_iff.mpr ⟨by linarith [(havg_bd a).2, (havg_bd b).1],
        by linarith [(havg_bd b).2, (havg_bd a).1]⟩
    have hratio : 1 ≤ (r : ℝ) / (N : ℝ) := by rw [one_le_div hN_pos]; exact_mod_cast hNr
    nlinarith
  · have hsum_one (c d : Fin N → ℝ)
        (hcd : ∀ (i : ℕ) (hi : i + r < N), c ⟨i + r, hi⟩ ≤ d ⟨i, by omega⟩) :
        ∑ j : Fin N, G (c j) ≤ (r : ℝ) * M + ∑ j : Fin N, G (d j) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ (j : ℕ) < r)]
      refine add_le_add ?_ ?_
      · let S := Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < r
        have hcard : S.card ≤ r := by
          rw [← Fintype.card_coe]
          exact (Fintype.card_le_of_injective
            (fun j : S ↦ (⟨j.1.val, (Finset.mem_filter.mp j.2).2⟩ : Fin r))
            fun _ _ h ↦ Subtype.ext (Fin.ext (congrArg (fun z : Fin r ↦ z.val) h))).trans_eq
            (Fintype.card_fin r)
        exact ((Finset.sum_le_sum fun j _ ↦ (hM _).2).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM0)
      · have htail :
            ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ (j : ℕ) < r), G (c j) =
              ∑ i : Fin (N - r), G (c ⟨(i : ℕ) + r, by omega⟩) :=
          (Finset.sum_bij (fun (i : Fin (N - r)) _ ↦ (⟨(i : ℕ) + r, by omega⟩ : Fin N))
            (fun i _ ↦ by simp [Finset.mem_filter])
            (fun i₁ _ i₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun j hj ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
              exact ⟨⟨(j : ℕ) - r, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
            fun _ _ ↦ rfl).symm
        let emb : Fin (N - r) → Fin N := fun i ↦ ⟨(i : ℕ), by omega⟩
        rw [htail]
        have himg : ∑ j ∈ Finset.univ.image emb, G (d j) = ∑ i : Fin (N - r), G (d (emb i)) :=
          Finset.sum_image fun _ _ _ _ h ↦ Fin.ext (congrArg (fun z : Fin N ↦ z.val) h)
        exact ((Finset.sum_le_sum fun i _ ↦ hG (hcd i.1 (by omega))).trans_eq himg.symm).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ (hM _).1)
    have habs : |∑ j : Fin N, G (a j) - ∑ j : Fin N, G (b j)| ≤ (r : ℝ) * M :=
      abs_sub_le_iff.mpr ⟨by linarith [hsum_one a b hab], by linarith [hsum_one b a hba]⟩
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    exact (mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hN_pos.le)).trans_eq
      (by rw [div_eq_inv_mul]; ring)

private lemma tendsto_avg_sub_of_interlace {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {a b : ∀ n, Fin (N n) → ℝ} {R_bd : ℕ}
    (hab : ∀ᶠ n in atTop, ∀ (i : ℕ) (hi : i + R_bd < N n), a n ⟨i + R_bd, hi⟩ ≤ b n ⟨i, by omega⟩)
    (hba : ∀ᶠ n in atTop, ∀ (i : ℕ) (hi : i + R_bd < N n), b n ⟨i + R_bd, hi⟩ ≤ a n ⟨i, by omega⟩)
    (f : ℝ → ℝ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    Tendsto (fun n ↦
        ((N n : ℝ)⁻¹ * ∑ j : Fin (N n), f (a n j)) - ((N n : ℝ)⁻¹ * ∑ j : Fin (N n), f (b n j)))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨G₁, G₂, hG₁, hG₂, ⟨M, hM0, hMG₁, hMG₂⟩, happrox⟩ :=
    exists_monotone_sub_monotone_norm_sub_lt hfc hfs (ε / 4) (by positivity)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hab.and hba)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (tendsto_atTop.mp hN (Nat.floor ((R_bd : ℝ) * M / (ε / 4)) + 1))
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  obtain ⟨hab_n, hba_n⟩ := hN₁ n ((le_max_left _ _).trans hn)
  have hNn_gt : (R_bd : ℝ) * M / (ε / 4) < (N n : ℝ) := by
    have h1 : (Nat.floor ((R_bd : ℝ) * M / (ε / 4)) + 1 : ℝ) ≤ (N n : ℝ) := by
      exact_mod_cast hN₂ n ((le_max_right _ _).trans hn)
    linarith [Nat.lt_floor_add_one ((R_bd : ℝ) * M / (ε / 4))]
  have hNn_pos : (0 : ℝ) < (N n : ℝ) := lt_of_le_of_lt (by positivity) hNn_gt
  have htail : ((R_bd : ℝ) / (N n : ℝ)) * M < ε / 4 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hNn_pos]
    linarith [(div_lt_iff₀ (by positivity : 0 < ε / 4)).mp hNn_gt]
  have happrox_c (c : Fin (N n) → ℝ) :
      |((N n : ℝ)⁻¹ * ∑ j, f (c j)) -
        (((N n : ℝ)⁻¹ * ∑ j, G₁ (c j)) - ((N n : ℝ)⁻¹ * ∑ j, G₂ (c j)))| ≤ ε / 4 := by
    rw [show ((N n : ℝ)⁻¹ * ∑ j, f (c j)) -
        (((N n : ℝ)⁻¹ * ∑ j, G₁ (c j)) - ((N n : ℝ)⁻¹ * ∑ j, G₂ (c j))) =
        (N n : ℝ)⁻¹ * ∑ j, (f (c j) - (G₁ (c j) - G₂ (c j))) by
      simp only [Finset.sum_sub_distrib]; ring, abs_mul, abs_of_pos (inv_pos.mpr hNn_pos)]
    exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ happrox (c j)).trans_eq
        (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])))
      (inv_nonneg.mpr hNn_pos.le)).trans_eq (inv_mul_cancel_left₀ hNn_pos.ne' (ε / 4))
  rw [Real.dist_eq, sub_zero]
  set da := ((N n : ℝ)⁻¹ * ∑ j, f (a n j)) -
    (((N n : ℝ)⁻¹ * ∑ j, G₁ (a n j)) - ((N n : ℝ)⁻¹ * ∑ j, G₂ (a n j)))
  set db := ((N n : ℝ)⁻¹ * ∑ j, f (b n j)) -
    (((N n : ℝ)⁻¹ * ∑ j, G₁ (b n j)) - ((N n : ℝ)⁻¹ * ∑ j, G₂ (b n j)))
  set d1 := ((N n : ℝ)⁻¹ * ∑ j, G₁ (a n j)) - ((N n : ℝ)⁻¹ * ∑ j, G₁ (b n j))
  set d2 := ((N n : ℝ)⁻¹ * ∑ j, G₂ (a n j)) - ((N n : ℝ)⁻¹ * ∑ j, G₂ (b n j))
  rw [show ((N n : ℝ)⁻¹ * ∑ j, f (a n j)) - ((N n : ℝ)⁻¹ * ∑ j, f (b n j)) =
    (da - db) + (d1 - d2) by dsimp [da, db, d1, d2]; ring]
  have h1 := happrox_c (a n); have h2 := happrox_c (b n)
  have h3 := abs_avg_sub_avg_le_of_interlace hab_n hba_n hG₁ hMG₁
  have h4 := abs_avg_sub_avg_le_of_interlace hab_n hba_n hG₂ hMG₂
  linarith [abs_add_le (da - db) (d1 - d2), abs_sub da db, abs_sub d1 d2]

private lemma tendsto_dim_block_prod {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ min (Fintype.card (Fin n × Fin s)) (Fintype.card (Fin n × Fin t)))
      atTop atTop := by
  simp only [Fintype.card_prod, Fintype.card_fin, nat_min_mul_left]
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]; simp only [Nat.cast_mul]
  exact (tendsto_natCast_atTop_iff.mpr tendsto_id).atTop_mul_const
    (Nat.cast_pos.mpr (lt_min hs ht))

private lemma rank_blockDilation_le {m n : Type*} [Fintype m] [Fintype n] (R : Matrix m n ℂ) :
    (blockDilation R).rank ≤ 2 * R.rank := by
  classical
  let eL : Matrix (m ⊕ n) m ℂ :=
    Matrix.of fun p i ↦ Sum.casesOn p (fun i' ↦ if i' = i then 1 else 0) (fun _ ↦ 0)
  let eR : Matrix n (m ⊕ n) ℂ :=
    Matrix.of fun j q ↦ Sum.casesOn q (fun _ ↦ 0) (fun j' ↦ if j = j' then 1 else 0)
  let fL : Matrix (m ⊕ n) n ℂ :=
    Matrix.of fun p j ↦ Sum.casesOn p (fun _ ↦ 0) (fun j' ↦ if j = j' then 1 else 0)
  let fR : Matrix m (m ⊕ n) ℂ :=
    Matrix.of fun i q ↦ Sum.casesOn q (fun i' ↦ if i = i' then 1 else 0) (fun _ ↦ 0)
  have hsplit : blockDilation R = eL * R * eR + fL * Rᴴ * fR := by
    ext (p | p) (q | q) <;>
      simp [eL, eR, fL, fR, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_eq_single q]
  rw [hsplit]
  refine (Matrix.rank_add_le _ _).trans (by
    have h1 := (Matrix.rank_mul_le_left (eL * R) eR).trans (Matrix.rank_mul_le_right eL R)
    have h2 := (Matrix.rank_mul_le_left (fL * Rᴴ) fR).trans
      ((Matrix.rank_mul_le_right fL Rᴴ).trans_eq (Matrix.rank_conjTranspose_of_field R))
    omega)

private lemma singularValues_add_two_rank_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A R : Matrix m n ℂ) (i : ℕ) :
    (toEuclideanLin (A + R)).singularValues (i + 2 * R.rank) ≤
      (toEuclideanLin A).singularValues i := by
  classical
  by_cases hlt : i + 2 * R.rank < min (Fintype.card m) (Fintype.card n)
  · have hltN : i + 2 * R.rank < Fintype.card (m ⊕ n) :=
      hlt.trans_le (by rw [Fintype.card_sum]; omega)
    let k₂ : Fin (Fintype.card (m ⊕ n)) := ⟨i + 2 * R.rank, hltN⟩
    let k₁ : Fin (Fintype.card (m ⊕ n)) := ⟨i, lt_of_le_of_lt (Nat.le_add_right i _) hltN⟩
    have hbd_sub : blockDilation (A + R) - blockDilation A = blockDilation R := by
      rw [blockDilation_add, add_sub_cancel_left]
    have hle := (isHermitian_blockDilation (A + R)).eigenvalues₀_le_of_rank_sub_le
      (isHermitian_blockDilation A) (i := k₁) (k := k₂) (r := 2 * R.rank)
      (by rw [hbd_sub]; exact rank_blockDilation_le R) (by simp [k₁, k₂])
    rw [← max_eigenvalues₀_blockDilation_zero_eq_singularValues (A + R) k₂,
      ← max_eigenvalues₀_blockDilation_zero_eq_singularValues A k₁]
    exact max_le_max_right 0 hle
  · rw [show (toEuclideanLin (A + R)).singularValues (i + 2 * R.rank) = 0 from by
      by_contra hne; exact hlt (lt_min_card_of_singularValues_ne_zero hne)]
    exact (toEuclideanLin A).singularValues_nonneg i

private lemma tendsto_weylSingularValueAvg_sub_of_rank_le {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    {A B : ∀ n : ℕ, Matrix (Fin n × Fin s) (Fin n × Fin t) ℂ} {R_bd : ℕ}
    (hrank : ∀ᶠ n in atTop, (A n - B n).rank ≤ R_bd)
    (F : ℝ → ℝ) (hFc : Continuous F) (hFs : HasCompactSupport F) :
    Tendsto (fun n ↦ weylSingularValueAvg (A n) F - weylSingularValueAvg (B n) F)
      atTop (𝓝 0) := by
  let N (n : ℕ) : ℕ := min (Fintype.card (Fin n × Fin s)) (Fintype.card (Fin n × Fin t))
  have hinterl (X Y : ∀ n : ℕ, Matrix (Fin n × Fin s) (Fin n × Fin t) ℂ)
      (hXY : ∀ᶠ n in atTop, (X n - Y n).rank ≤ R_bd) :
      ∀ᶠ n in atTop, ∀ (i : ℕ) (_hi : i + 2 * R_bd < N n),
        (toEuclideanLin (X n)).singularValues (i + 2 * R_bd) ≤
          (toEuclideanLin (Y n)).singularValues i := by
    filter_upwards [hXY] with n hrk i _
    have h1 := singularValues_add_two_rank_le (Y n) (X n - Y n) i
    rw [add_sub_cancel] at h1
    exact ((toEuclideanLin (X n)).singularValues_antitone (by omega)).trans h1
  simpa only [weylSingularValueAvg_def] using
    tendsto_avg_sub_of_interlace (tendsto_dim_block_prod hs ht) (hinterl A B hrank)
      (hinterl B A (hrank.mono fun _ h ↦ by rwa [← neg_sub, Matrix.rank_neg])) F hFc hFs

private lemma tendsto_weylEigenvalueAvg_sub_of_isHermitian_rank_le {s : ℕ} (hs : 0 < s)
    {A B : ∀ n : ℕ, Matrix (Fin n × Fin s) (Fin n × Fin s) ℂ}
    (hA : ∀ᶠ n in atTop, (A n).IsHermitian) (hB : ∀ᶠ n in atTop, (B n).IsHermitian)
    {R_bd : ℕ} (hrank : ∀ᶠ n in atTop, (A n - B n).rank ≤ R_bd)
    (F : ℂ → ℝ) (hFc : Continuous F) (hFs : HasCompactSupport F) :
    Tendsto (fun n ↦ weylEigenvalueAvg (A n) F - weylEigenvalueAvg (B n) F)
      atTop (𝓝 0) := by
  let f : ℝ → ℝ := fun x ↦ F (x : ℂ)
  have hfs : HasCompactSupport f := by
    obtain ⟨R, hR⟩ := hFs.isCompact.isBounded.subset_closedBall (0 : ℂ)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R)
      fun x hx ↦ ?_
    by_contra hnot; refine hx (image_eq_zero_of_notMem_tsupport (f := F) fun hmem ↦ ?_)
    have hb := hR hmem
    simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real] at hb hnot; exact hnot hb
  let N (n : ℕ) : ℕ := Fintype.card (Fin n × Fin s)
  let a (n : ℕ) (j : Fin (N n)) : ℝ := if h : (A n).IsHermitian then h.eigenvalues₀ j else 0
  let b (n : ℕ) (j : Fin (N n)) : ℝ := if h : (B n).IsHermitian then h.eigenvalues₀ j else 0
  refine ((tendsto_avg_sub_of_interlace (by simpa [N] using tendsto_dim_block_prod hs hs)
    (a := a) (b := b) (R_bd := R_bd)
    (by filter_upwards [hA, hB, hrank] with n hAn hBn hrk i hk
        simp only [a, b, dite_eq_left hAn, dite_eq_left hBn]
        exact hAn.eigenvalues₀_le_of_rank_sub_le hBn
          (i := ⟨i, by dsimp [N] at hk ⊢; omega⟩) (k := ⟨i + R_bd, hk⟩) (r := R_bd) hrk (by simp))
    (by filter_upwards [hA, hB, hrank] with n hAn hBn hrk i hk
        simp only [a, b, dite_eq_left hAn, dite_eq_left hBn]
        exact hBn.eigenvalues₀_le_of_rank_sub_le hAn
          (i := ⟨i, by dsimp [N] at hk ⊢; omega⟩) (k := ⟨i + R_bd, hk⟩) (r := R_bd)
          (by rw [← neg_sub, Matrix.rank_neg]; exact hrk) (by simp))
    f (hFc.comp Complex.continuous_ofReal) hfs)).congr' ?_
  filter_upwards [hA, hB] with n hAn hBn
  simp [weylEigenvalueAvg_eq_sum_eigenvalues₀ hAn, weylEigenvalueAvg_eq_sum_eigenvalues₀ hBn,
    a, b, dite_eq_left hAn, dite_eq_left hBn, f, N]

private lemma volume_Ioc_neg_pi_pi_pos : (0 : ENNReal) < volume (Set.Ioc (-Real.pi) Real.pi) := by
  rw [Real.volume_Ioc, ENNReal.ofReal_pos]; linarith [Real.pi_pos]

private lemma volume_Ioc_neg_pi_pi_lt_top : volume (Set.Ioc (-Real.pi) Real.pi) < ⊤ :=
  Real.volume_Ioc ▸ ENNReal.ofReal_lt_top

private lemma volume_real_Ioc_neg_pi_pi :
    volume.real (Set.Ioc (-Real.pi) Real.pi) = 2 * Real.pi := by
  rw [Measure.real, Real.volume_Ioc, show Real.pi - -Real.pi = 2 * Real.pi by ring,
    ENNReal.toReal_ofReal two_pi_pos.le]

private lemma tendsto_trigPolyMat_avg_riemannSum {s t : ℕ} (K : ℕ)
    (C : ℤ → Matrix (Fin s) (Fin t) ℂ) {φ : Matrix (Fin s) (Fin t) ℂ → ℝ} (hφ : Continuous φ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, φ (dftBlock (circulantTrigBlocks K C n) j))
      atTop (𝓝 ((2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, φ (trigPolyMat K C θ))) := by
  let g : ℝ → ℝ := fun θ ↦ φ (trigPolyMat K C θ)
  have hgper : Function.Periodic g (2 * Real.pi) := fun θ ↦ by dsimp [g]; rw [periodic_trigPolyMat]
  refine (tendsto_riemannSum_periodic (hφ.comp (continuous_trigPolyMat K C)) hgper).congr' ?_
  filter_upwards [eventually_gt_atTop (2 * K)] with n _
  congr 1; simp_rw [dftBlock_circulantTrigBlocks K C (by assumption)]
  exact (sum_periodic_neg_div_eq hgper n).symm

/-- **Szegő–Tilli singular-value distribution theorem for trigonometric polynomials.** -/
theorem isWeylSingularValueDist_blockToeplitzSymbol_trigPolyMat {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (K : ℕ) (C : ℤ → Matrix (Fin s) (Fin t) ℂ) :
    IsWeylSingularValueDist (fun n ↦ blockToeplitzSymbol n n (trigPolyMat K C))
      volume (Set.Ioc (-Real.pi) Real.pi) (trigPolyMat K C) := by
  refine ⟨volume_Ioc_neg_pi_pi_pos, volume_Ioc_neg_pi_pi_lt_top, hs, ht,
    tendsto_dim_block_prod hs ht, (continuous_trigPolyMat K C).aestronglyMeasurable,
    fun F hFc hFs ↦ ?_⟩
  rw [weylSingularValueSymbolAvg_def, volume_real_Ioc_neg_pi_pi,
    ← intervalIntegral.integral_of_le neg_pi_le_pi]
  have hcirc_lim :=
    (tendsto_trigPolyMat_avg_riemannSum K C (continuous_weylSingularValueAvg hFc)).congr'
      (by filter_upwards [eventually_gt_atTop (2 * K)] with n hn
          have : NeZero n := ⟨by omega⟩; rw [← weylSingularValueAvg_blockCirculant])
  have hdiff_lim := tendsto_weylSingularValueAvg_sub_of_rank_le hs ht
    (A := fun n ↦ blockToeplitzSymbol n n (trigPolyMat K C))
    (B := fun n ↦ blockCirculant (circulantTrigBlocks K C n)) (R_bd := 2 * K * min s t)
    ((eventually_gt_atTop (2 * K)).mono fun n hn ↦
      rank_blockToeplitzSymbol_sub_blockCirculant_le K C hn) F hFc hFs
  simpa using hdiff_lim.add hcirc_lim

/-- **Szegő–Tilli eigenvalue distribution theorem for Hermitian trigonometric polynomials.** -/
theorem isWeylEigenvalueDist_blockToeplitzSymbol_trigPolyMat {s : ℕ} (hs : 0 < s)
    (K : ℕ) (C : ℤ → Matrix (Fin s) (Fin s) ℂ)
    (hherm : ∀ θ : ℝ, (trigPolyMat K C θ).IsHermitian) :
    IsWeylEigenvalueDist (fun n ↦ blockToeplitzSymbol n n (trigPolyMat K C))
      volume (Set.Ioc (-Real.pi) Real.pi) (trigPolyMat K C) := by
  refine ⟨volume_Ioc_neg_pi_pi_pos, volume_Ioc_neg_pi_pi_lt_top, hs,
    by simpa using tendsto_dim_block_prod hs hs, (continuous_trigPolyMat K C).aestronglyMeasurable,
    fun F hFc hFs ↦ ?_⟩
  rw [weylEigenvalueSymbolAvg_def, volume_real_Ioc_neg_pi_pi,
    ← intervalIntegral.integral_of_le neg_pi_le_pi]
  have hC_conj (k : ℤ) (hk : k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ)) : (C k)ᴴ = C (-k) := by
    have hneg : -k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by simp only [Finset.mem_Icc] at hk ⊢; omega
    have h1 := fourierCoeffMat_trigPolyMat K C k
    have h2 := fourierCoeffMat_trigPolyMat K C (-k)
    simp only [hk, hneg, ↓reduceIte] at h1 h2
    rw [← h1, ← h2, fourierCoeffMat_conjTranspose]; congr 1; funext θ; exact (hherm θ).eq
  have hcirc_herm : ∀ᶠ n in atTop,
      (blockCirculant (circulantTrigBlocks K C n)).IsHermitian := by
    filter_upwards [eventually_gt_atTop (2 * K)] with n hn
    have : NeZero n := ⟨by omega⟩
    rw [Matrix.IsHermitian, conjTranspose_blockCirculant]; congr 1; funext r
    by_cases hr0 : r = 0
    · subst hr0; simp [circulantTrigBlocks, show (C 0)ᴴ = C 0 by simpa using hC_conj 0 (by simp)]
    · have hrpos : 0 < (r : ℕ) := Nat.pos_of_ne_zero fun h ↦ hr0 (Fin.ext h)
      have hneg_val : ((-r : Fin n) : ℕ) = n - (r : ℕ) := by
        rw [Fin.val_neg' r, Nat.mod_eq_of_lt (by omega)]
      by_cases hrK : (r : ℕ) ≤ K
      · have hmem : -((r : ℕ) : ℤ) ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
          simp only [Finset.mem_Icc]; omega
        simp only [circulantTrigBlocks, hrK, ↓reduceIte, hneg_val,
          show ¬ n - (r : ℕ) ≤ K by omega, show n - K ≤ n - (r : ℕ) by omega]
        rw [show (((n - (r : ℕ) : ℕ) : ℤ) - (n : ℤ)) = -((r : ℕ) : ℤ) by omega,
          hC_conj _ hmem, neg_neg]
      · by_cases hrnK : n - K ≤ (r : ℕ)
        · have hmem : -(((r : ℕ) : ℤ) - (n : ℤ)) ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
            simp only [Finset.mem_Icc]; omega
          simp only [circulantTrigBlocks, hrK, hrnK, ↓reduceIte, hneg_val,
            show n - (r : ℕ) ≤ K by omega]
          rw [show (((n - (r : ℕ) : ℕ) : ℤ)) = -(((r : ℕ) : ℤ) - (n : ℤ)) by omega,
            hC_conj _ hmem, neg_neg]
        · simp [circulantTrigBlocks, hrK, hrnK, hneg_val, show ¬ n - (r : ℕ) ≤ K by omega,
            show ¬ n - K ≤ n - (r : ℕ) by omega]
  have hcirc_lim :=
    (tendsto_trigPolyMat_avg_riemannSum K C (continuous_weylEigenvalueAvg hFc)).congr'
      (by filter_upwards [eventually_gt_atTop (2 * K)] with n hn
          have : NeZero n := ⟨by omega⟩; rw [← weylEigenvalueAvg_blockCirculant])
  have hdiff_lim := tendsto_weylEigenvalueAvg_sub_of_isHermitian_rank_le hs
    (Eventually.of_forall fun n ↦ isHermitian_blockToeplitzSymbol_of_forall n hherm)
    hcirc_herm ((eventually_gt_atTop (2 * K)).mono fun n hn ↦
      rank_blockToeplitzSymbol_sub_blockCirculant_le K C hn) F hFc hFs
  simpa using hdiff_lim.add hcirc_lim
end TrigPoly
end Matrix
