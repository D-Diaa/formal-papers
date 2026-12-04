/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.EquiangularTightFrame.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Neumann Integrality Theorem and Seidel Matrices of Equiangular Systems

Theory of symmetric Seidel matrices (`Matrix.IsSeidelMatrix`), Seidel matrices associated with real
equiangular line configurations (`Matrix.seidelOfEquiangular`), modulo-2 characteristic polynomial
parity obstruction forcing repeated integer eigenvalues to be odd, the conference-boundary dichotomy
at `card J = 2 * card I`, and Neumann's odd-integer integrality theorem (`b / a` is a positive odd
integer whenever `2 * card I < card J`).

## Main declarations

- `Matrix.IsSeidelMatrix`, `Matrix.isSeidelMatrix_def`, `Matrix.isSeidelMatrix_iff`,
  `Matrix.IsSeidelMatrix.isSymm`, `Matrix.IsSeidelMatrix.diag`, `Matrix.IsSeidelMatrix.off_diag`,
  `Matrix.IsSeidelMatrix.trace_eq_zero`, `Matrix.IsSeidelMatrix.diag_mul_self`,
  `Matrix.IsSeidelMatrix.trace_mul_self`.
- `Matrix.seidelOfEquiangular`, `Matrix.seidelOfEquiangular_def`,
  `Matrix.seidelOfEquiangular_apply`, `Matrix.isSeidelMatrix_seidelOfEquiangular`,
  `Matrix.transpose_mul_eq_smul_add_seidelOfEquiangular`.
- `Matrix.charpoly_allOnes_fin_succ`,
  `Matrix.IsSeidelMatrix.odd_of_sq_dvd_charpoly`,
  `Matrix.IsSeidelMatrix.odd_int_of_pow_dvd_charpoly`,
  `Matrix.IsSeidelMatrix.int_or_sq_eq_of_half_card_pow_dvd_charpoly`.
- `Matrix.IsEquiangular.neumann_integrality`,
  `Matrix.IsEquiangular.div_coherence_int_or_sq_eq_of_card_eq_two_mul`.
- `Matrix.evenWeightCodeEquiangularMatrix`,
  `Matrix.isEquiangular_evenWeightCodeEquiangularMatrix`,
  `Matrix.icosahedronEquiangularMatrix`,
  `Matrix.isEquiangular_icosahedronEquiangularMatrix`.
-/

public section

open scoped InnerProductSpace Matrix Polynomial

namespace Matrix

/-! ### Seidel matrices and equiangular Gram decompositions -/

section SeidelBasic

variable {R J : Type*}

/-- A square matrix `S : Matrix J J R` over a ring `R` is a *Seidel matrix* if it is symmetric,
has zero diagonal entries, and has `±1` off-diagonal entries. -/
@[expose] def IsSeidelMatrix [Ring R] (S : Matrix J J R) : Prop :=
  S.IsSymm ∧ (∀ j, S j j = 0) ∧ ∀ j k, j ≠ k → S j k = 1 ∨ S j k = -1

theorem isSeidelMatrix_def [Ring R] (S : Matrix J J R) :
    IsSeidelMatrix S =
      (S.IsSymm ∧ (∀ j, S j j = 0) ∧ ∀ j k, j ≠ k → S j k = 1 ∨ S j k = -1) := rfl

@[simp, grind =]
theorem isSeidelMatrix_iff [Ring R] {S : Matrix J J R} :
    IsSeidelMatrix S ↔
      S.IsSymm ∧ (∀ j, S j j = 0) ∧ ∀ j k, j ≠ k → S j k = 1 ∨ S j k = -1 := Iff.rfl

theorem IsSeidelMatrix.isSymm [Ring R] {S : Matrix J J R} (hS : S.IsSeidelMatrix) :
    S.IsSymm := hS.1

theorem IsSeidelMatrix.diag [Ring R] {S : Matrix J J R} (hS : S.IsSeidelMatrix) (j : J) :
    S j j = 0 := hS.2.1 j

theorem IsSeidelMatrix.off_diag [Ring R] {S : Matrix J J R} (hS : S.IsSeidelMatrix)
    {j k : J} (hjk : j ≠ k) : S j k = 1 ∨ S j k = -1 := hS.2.2 j k hjk

/-- Every Seidel matrix has zero trace. -/
theorem IsSeidelMatrix.trace_eq_zero [Ring R] [Fintype J] {S : Matrix J J R}
    (hS : S.IsSeidelMatrix) : S.trace = 0 := by
  simp [Matrix.trace, Matrix.diag_apply, hS.diag]

/-- Every diagonal entry of the square of a Seidel matrix equals `Fintype.card J - 1`. -/
theorem IsSeidelMatrix.diag_mul_self [CommRing R] [Fintype J]
    {S : Matrix J J R} (hS : S.IsSeidelMatrix) (j : J) :
    (S * S) j j = ((Fintype.card J - 1 : ℕ) : R) := by
  classical
  rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    hS.diag j, mul_zero, zero_add]
  have hterm (k : J) (hk : k ∈ Finset.univ.erase j) : S j k * S k j = 1 := by
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    rw [hS.isSymm.apply j k]
    rcases hS.off_diag hkj.symm with h1 | h1 <;> rw [h1] <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, nsmul_eq_mul, mul_one]

/-- The trace of `S * S` for a Seidel matrix `S` equals `card J * (card J - 1)`. -/
theorem IsSeidelMatrix.trace_mul_self [CommRing R] [Fintype J]
    {S : Matrix J J R} (hS : S.IsSeidelMatrix) :
    (S * S).trace = (Fintype.card J : R) * ((Fintype.card J - 1 : ℕ) : R) := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · simp [Fintype.card_eq_zero]
  · simp [Matrix.trace, Matrix.diag_apply, hS.diag_mul_self, nsmul_eq_mul]

end SeidelBasic

section EquiangularSeidel

variable {I J : Type*} [Fintype I]

/-- The integer Seidel sign matrix associated with a real matrix `Φ : Matrix I J ℝ`, recording the
signs of off-diagonal column inner products. -/
@[expose] noncomputable def seidelOfEquiangular [DecidableEq J] (Φ : Matrix I J ℝ) :
    Matrix J J ℤ :=
  Matrix.of fun j k ↦ if j = k then 0 else if 0 ≤ ⟪frameCol Φ j, frameCol Φ k⟫_ℝ then 1 else -1

theorem seidelOfEquiangular_def [DecidableEq J] (Φ : Matrix I J ℝ) :
    seidelOfEquiangular Φ = Matrix.of fun j k ↦
      if j = k then 0 else if 0 ≤ ⟪frameCol Φ j, frameCol Φ k⟫_ℝ then 1 else -1 := rfl

@[simp, grind =]
theorem seidelOfEquiangular_apply [DecidableEq J] (Φ : Matrix I J ℝ) (j k : J) :
    seidelOfEquiangular Φ j k =
      if j = k then 0 else if 0 ≤ ⟪frameCol Φ j, frameCol Φ k⟫_ℝ then 1 else -1 := rfl

/-- `Matrix.seidelOfEquiangular Φ` is always a symmetric integer Seidel matrix. -/
theorem isSeidelMatrix_seidelOfEquiangular [DecidableEq J] (Φ : Matrix I J ℝ) :
    (seidelOfEquiangular Φ).IsSeidelMatrix := by
  refine ⟨Matrix.IsSymm.ext fun j k ↦ ?_, fun j ↦ by simp, fun j k hjk ↦ ?_⟩
  · simp only [seidelOfEquiangular_apply, eq_comm (a := k), real_inner_comm]
  · simp only [seidelOfEquiangular_apply, hjk, ↓reduceIte]
    split_ifs <;> simp

/-- For a real `(b, a)`-equiangular matrix `Φ`, the Gram matrix decomposes as
`Φᵀ * Φ = b • 1 + a • S`, where `S` is the real cast of `seidelOfEquiangular Φ`. -/
theorem transpose_mul_eq_smul_add_seidelOfEquiangular [DecidableEq J] {Φ : Matrix I J ℝ}
    {b a : ℝ} (h : Φ.IsEquiangular b a) :
    Φᵀ * Φ = b • (1 : Matrix J J ℝ) +
      a • ((seidelOfEquiangular Φ).map (Int.castRingHom ℝ)) := by
  ext j k
  have hinner : ⟪frameCol Φ j, frameCol Φ k⟫_ℝ = (Φᵀ * Φ) j k := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      inner_frameCol_eq_conjTranspose_mul Φ j k
  rw [← hinner]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
    Int.coe_castRingHom, seidelOfEquiangular_apply, smul_eq_mul]
  by_cases hjk : j = k
  · subst hjk
    simp [h.norm_frameCol_sq j]
  · have habs : |⟪frameCol Φ j, frameCol Φ k⟫_ℝ| = a := by
      simpa [Real.norm_eq_abs] using h.norm_inner_frameCol_of_ne hjk
    simp only [hjk, ↓reduceIte, mul_zero, zero_add]
    split_ifs with hnonneg
    · simp [(abs_of_nonneg hnonneg).symm.trans habs]
    · have hneg : ⟪frameCol Φ j, frameCol Φ k⟫_ℝ < 0 := lt_of_not_ge hnonneg
      have hval : ⟪frameCol Φ j, frameCol Φ k⟫_ℝ = -a := by
        linarith [(abs_of_neg hneg).symm.trans habs]
      simp [hval]

end EquiangularSeidel

/-! ### Characteristic polynomial parity and algebraic-integer eigenvalue constraints -/

section SpectralTheory

private lemma charpoly_allOnes_fin_succ_aux {R : Type*} [CommRing R] (n : ℕ) :
    (Matrix.of (fun _ _ : Fin (n + 1) ↦ (1 : R))).charpoly =
      Polynomial.X ^ n * (Polynomial.X - Polynomial.C ((n + 1 : ℕ) : R)) := by
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun _ _ ↦ 1
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R[X] :=
    Matrix.scalar (Fin (n + 1)) Polynomial.X - A.map Polynomial.C
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) R[X] :=
    Matrix.of fun i j ↦ (if i = j then 1 else 0) - (if i ≠ 0 ∧ j = 0 then 1 else 0)
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) R[X] :=
    Matrix.of fun i j ↦ (if i = j then 1 else 0) + (if i ≠ 0 ∧ j = 0 then 1 else 0)
  have hL_det : L.det = 1 := by
    have htri : L.IsLowerTriangular := fun i j (hij : i < j) ↦ by
      have hne : i ≠ j := ne_of_lt hij
      have hj0 : j ≠ 0 := fun hj ↦ by subst hj; exact Fin.not_lt_zero i hij
      simp [L, hne, hj0]
    rw [Matrix.det_of_isLowerTriangular _ htri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hi : i = 0 <;> simp [L, hi]
  have hU_det : U.det = 1 := by
    have htri : U.IsLowerTriangular := fun i j (hij : i < j) ↦ by
      have hne : i ≠ j := ne_of_lt hij
      have hj0 : j ≠ 0 := fun hj ↦ by subst hj; exact Fin.not_lt_zero i hij
      simp [U, hne, hj0]
    rw [Matrix.det_of_isLowerTriangular _ htri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hi : i = 0 <;> simp [U, hi]
  let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) R[X] :=
    Matrix.of fun i j ↦
      if j = 0 then (if i = 0 then Polynomial.X - Polynomial.C ((n + 1 : ℕ) : R) else 0)
      else (if i = 0 then -1 else if i = j then Polynomial.X else 0)
  have sum_pair_split (f : Fin (n + 1) → R[X])
      {i : Fin (n + 1)} (hi : i ≠ 0) (hf : ∀ r, r ≠ 0 → r ≠ i → f r = 0) :
      ∑ r : Fin (n + 1), f r = f 0 + f i := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0),
      ← Finset.add_sum_erase (Finset.univ.erase 0) f (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)]
    have h0 : ∑ r ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i, f r = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hr
        exact hf r hr.2.1 hr.1
    rw [h0, add_zero]
  have hLM_apply (i k : Fin (n + 1)) :
      (L * M) i k =
        if i = 0 then (if k = 0 then Polynomial.X - 1 else -1)
        else (if k = 0 then -Polynomial.X else if k = i then Polynomial.X else 0) := by
    rw [Matrix.mul_apply]
    by_cases hi : i = 0
    · subst hi
      rw [Finset.sum_eq_single 0]
      · by_cases hk : k = 0
        · subst hk; simp [L, M, A, Matrix.scalar_apply]
        · simp [L, M, A, Matrix.scalar_apply, hk, Ne.symm hk]
      · intro r _ hr; simp [L, hr.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [sum_pair_split (fun r ↦ L i r * M r k) hi (fun r hr0 hri ↦ by
        simp [L, hr0, hri.symm])]
      simp only [L, M, A, Matrix.of_apply, Matrix.sub_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply, Matrix.map_apply, hi, ↓reduceIte, ne_eq, not_false_eq_true,
        and_self]
      by_cases hk0 : k = 0
      · subst hk0; simp [hi]; ring
      · by_cases hki : k = i
        · subst hki; simp [hk0, Ne.symm hk0]
        · simp [hk0, Ne.symm hk0, hki, Ne.symm hki]
  have hLMU : L * M * U = M' := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hj : j = 0
    · subst hj
      have hsum : ∑ k : Fin (n + 1), (L * M) i k * U k 0 = ∑ k : Fin (n + 1), (L * M) i k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k = 0 <;> simp [U, hk]
      rw [hsum]
      by_cases hi : i = 0
      · subst hi
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1)))]
        have hconst : ∑ k ∈ Finset.univ.erase (0 : Fin (n + 1)), (L * M) 0 k =
            ∑ _k ∈ Finset.univ.erase (0 : Fin (n + 1)), (-1 : R[X]) :=
          Finset.sum_congr rfl fun k hk ↦ by simp [hLM_apply 0 k, Finset.ne_of_mem_erase hk]
        rw [hLM_apply 0 0, hconst, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          Nat.add_sub_cancel, nsmul_eq_mul]
        simp only [M', Matrix.of_apply, ↓reduceIte, Nat.cast_add, Nat.cast_one, map_add, map_one,
          map_natCast]
        ring_nf
      · rw [sum_pair_split (fun k ↦ (L * M) i k) hi (fun k hk0 hki ↦ by
          simp [hLM_apply i k, hi, hk0, hki])]
        simp [M', hLM_apply i 0, hLM_apply i i, hi]
    · rw [Finset.sum_eq_single j]
      · simp only [U, Matrix.of_apply, ↓reduceIte, hj, and_false, add_zero, mul_one,
          hLM_apply i j]
        by_cases hi : i = 0 <;> simp [M', hi, hj, eq_comm (a := j)]
      · intro k _ hkj
        simp [U, hj, hkj]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hM'_det : M'.det =
      (Polynomial.X - Polynomial.C ((n + 1 : ℕ) : R)) * Polynomial.X ^ n := by
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single 0]
    · simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_mul, M', Matrix.of_apply,
        ↓reduceIte, Fin.succAbove_zero]
      congr 1
      have hsub : M'.submatrix Fin.succ Fin.succ =
          Matrix.diagonal (fun _ : Fin n ↦ (Polynomial.X : R[X])) := by
        ext a b
        simp only [Matrix.submatrix_apply, M', Matrix.of_apply, Matrix.diagonal_apply,
          Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj]
      rw [hsub, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · intro a _ ha
      simp [M', ha]
    · intro h; exact (h (Finset.mem_univ _)).elim
  change M.det = _
  calc M.det = L.det * M.det * U.det := by rw [hL_det, hU_det, one_mul, mul_one]
    _ = (L * M * U).det := by rw [Matrix.det_mul, Matrix.det_mul]
    _ = M'.det := by rw [hLMU]
    _ = Polynomial.X ^ n * (Polynomial.X - Polynomial.C ((n + 1 : ℕ) : R)) := by
        rw [hM'_det, mul_comm]

/-- Over any commutative ring `R`, the characteristic polynomial of the `(n + 1) × (n + 1)`
all-ones matrix equals `X ^ n * (X - (n + 1))`. -/
theorem charpoly_allOnes_fin_succ (R : Type*) [CommRing R] (n : ℕ) :
    (Matrix.of (fun _ _ : Fin (n + 1) ↦ (1 : R))).charpoly =
      Polynomial.X ^ n * (Polynomial.X - Polynomial.C ((n + 1 : ℕ) : R)) :=
  charpoly_allOnes_fin_succ_aux n

private lemma charpoly_allOnes_zmod2 {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J] :
    (Matrix.of (fun _ _ : J ↦ (1 : ZMod 2))).charpoly =
      Polynomial.X ^ (Fintype.card J - 1) *
        (Polynomial.X - Polynomial.C ((Fintype.card J : ℕ) : ZMod 2)) := by
  have hm : 0 < Fintype.card J := Fintype.card_pos
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let e : J ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hn
  have hsub : Matrix.of (fun _ _ : J ↦ (1 : ZMod 2)) =
      Matrix.reindex e.symm e.symm (Matrix.of fun _ _ : Fin (n + 1) ↦ (1 : ZMod 2)) := by
    ext j k; rfl
  rw [hsub, Matrix.charpoly_reindex, charpoly_allOnes_fin_succ, hn, Nat.succ_sub_one]

private lemma charpoly_sub_one_eq_comp {R J : Type*} [CommRing R] [Fintype J] [DecidableEq J]
    (A : Matrix J J R) :
    A.charpoly = (A + 1).charpoly.comp (Polynomial.X + 1) := by
  let φ : R[X] →+* R[X] := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + 1)
  have hφ (p : R[X]) : φ p = p.comp (Polynomial.X + 1) := rfl
  have hdet := RingHom.map_det φ (Matrix.scalar J Polynomial.X - (A + 1).map Polynomial.C)
  have hmap : φ.mapMatrix (Matrix.scalar J Polynomial.X - (A + 1).map Polynomial.C) =
      Matrix.scalar J Polynomial.X - A.map Polynomial.C := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply, ↓reduceIte, Matrix.add_apply, Matrix.one_apply, φ,
        Polynomial.coe_eval₂RingHom, map_add, map_one, Polynomial.eval₂_sub, Polynomial.eval₂_add,
        Polynomial.eval₂_X, Polynomial.eval₂_one, Polynomial.eval₂_C]
      ring_nf
    · simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.scalar_apply,
        hij, φ]
  have hc : (A + 1).charpoly = (Matrix.scalar J Polynomial.X - (A + 1).map Polynomial.C).det := rfl
  rw [← hc, hφ] at hdet
  exact (congrArg Matrix.det hmap).symm.trans hdet.symm

/-- **Modulo-2 Seidel parity obstruction**: every repeated integer eigenvalue of an integer Seidel
matrix is odd. -/
theorem IsSeidelMatrix.odd_of_sq_dvd_charpoly {J : Type*} [Fintype J] [DecidableEq J]
    {S : Matrix J J ℤ} (hS : S.IsSeidelMatrix) {z : ℤ}
    (hdvd : (Polynomial.X - Polynomial.C z) ^ 2 ∣ S.charpoly) : Odd z := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hnot
  have heven : Even z := Int.not_odd_iff_even.mp hnot
  rcases heven with ⟨t, ht⟩
  have h2z : ((2 : ℤ) : ZMod 2) = 0 := rfl
  have hz_mod : (z : ZMod 2) = 0 := by
    rw [ht, ← two_mul, Int.cast_mul, h2z, zero_mul]
  let f : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let S2 : Matrix J J (ZMod 2) := S.map f
  have hS2_char : S.charpoly.map f = S2.charpoly := (Matrix.charpoly_map S f).symm
  have hdvd2 : Polynomial.X ^ 2 ∣ S2.charpoly := by
    have hm := Polynomial.map_dvd f hdvd
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      show f z = 0 from hz_mod, map_zero, sub_zero, hS2_char] at hm
    exact hm
  rcases isEmpty_or_nonempty J with hJ | hJ
  · have hdeg : S2.charpoly = 1 := by simp [Matrix.charpoly]
    rw [hdeg] at hdvd2
    have hle := Polynomial.natDegree_le_of_dvd hdvd2 one_ne_zero
    norm_num at hle
  · have hS2_add : S2 + 1 = Matrix.of fun _ _ : J ↦ (1 : ZMod 2) := by
      ext j k
      simp only [S2, Matrix.add_apply, Matrix.map_apply, Matrix.one_apply, Matrix.of_apply, f,
        Int.coe_castRingHom]
      by_cases hjk : j = k
      · subst hjk; simp [hS.diag j]
      · simp only [hjk, ↓reduceIte, add_zero]
        rcases hS.off_diag hjk with h1 | h1
        · simp [h1]
        · have hm1 : (-1 : ZMod 2) = 1 := rfl
          rw [h1, Int.cast_neg, Int.cast_one, hm1]
    have hchar2 : S2.charpoly =
        (Polynomial.X + 1) ^ (Fintype.card J - 1) *
          (Polynomial.X + 1 - Polynomial.C ((Fintype.card J : ℕ) : ZMod 2)) := by
      rw [charpoly_sub_one_eq_comp S2, hS2_add, charpoly_allOnes_zmod2]
      simp [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp]
    rw [hchar2] at hdvd2
    have hcop : IsCoprime (Polynomial.X : (ZMod 2)[X]) (Polynomial.X + 1) :=
      ⟨-1, 1, by ring⟩
    have hdvd_lin : Polynomial.X ^ 2 ∣
        (Polynomial.X + 1 - Polynomial.C ((Fintype.card J : ℕ) : ZMod 2)) :=
      (hcop.pow_left (m := 2)).pow_right (n := Fintype.card J - 1) |>.dvd_of_dvd_mul_left hdvd2
    have hlin_deg :
        (Polynomial.X + 1 - Polynomial.C ((Fintype.card J : ℕ) : ZMod 2) : (ZMod 2)[X]).natDegree =
          1 := by
      rw [add_sub_assoc, ← map_one Polynomial.C, ← map_sub]
      exact Polynomial.natDegree_X_add_C _
    have hlin_ne :
        (Polynomial.X + 1 - Polynomial.C ((Fintype.card J : ℕ) : ZMod 2) : (ZMod 2)[X]) ≠ 0 :=
      Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [hlin_deg]; exact Nat.one_pos)
    have hle := Polynomial.natDegree_le_of_dvd hdvd_lin hlin_ne
    rw [Polynomial.natDegree_X_pow, hlin_deg] at hle
    omega

private lemma pow_minpoly_dvd_of_real_pow_dvd {P : Polynomial ℚ} (hP : P ≠ 0) {μ : ℝ}
    (hμ : IsIntegral ℚ μ) {k : ℕ}
    (hdvd : (Polynomial.X - Polynomial.C μ) ^ k ∣ P.map (Rat.castHom ℝ)) :
    (minpoly ℚ μ) ^ k ∣ P := by
  let ι := Rat.castHom ℝ
  let q := minpoly ℚ μ
  have hq_irred : Irreducible q := minpoly.irreducible hμ
  have hq_pos : 0 < q.natDegree := minpoly.natDegree_pos hμ
  have hq_sep : IsCoprime q q.derivative := by
    refine hq_irred.coprime_iff_not_dvd.mpr fun hd ↦ ?_
    have hder : q.derivative ≠ 0 := fun h0 ↦ by
      have := Polynomial.derivative_eq_zero.mp h0; omega
    have hle := Polynomial.natDegree_le_of_dvd hd hder
    have hlt := Polynomial.natDegree_derivative_lt hq_pos.ne'
    omega
  have hqℝ_sep : IsCoprime (q.map ι) (q.map ι).derivative := by
    simpa [Polynomial.derivative_map] using hq_sep.map (Polynomial.mapRingHom ι)
  have hXsub_dvd : Polynomial.X - Polynomial.C μ ∣ q.map ι := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
    have haev := minpoly.aeval ℚ μ
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at haev
  obtain ⟨s, hqℝ_eq⟩ := hXsub_dvd
  have hXsub_not_dvd_s : ¬ (Polynomial.X - Polynomial.C μ) ∣ s := by
    rintro ⟨t, rfl⟩
    have hunit : IsUnit (Polynomial.X - Polynomial.C μ) :=
      Polynomial.isUnit_of_self_mul_dvd_separable ((Polynomial.separable_def _).mpr hqℝ_sep)
        ⟨t, by rw [hqℝ_eq]; ring⟩
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    simp at hdeg0
  have hexists_pow : ∀ n (P' : Polynomial ℚ), P' ≠ 0 → P'.natDegree ≤ n →
      ∃ e r, P' = q ^ e * r ∧ ¬ q ∣ r := by
    intro n
    induction n with
    | zero =>
      intro P' hP'0 hdeg0
      refine ⟨0, P', by simp, fun ⟨t, ht⟩ ↦ ?_⟩
      have ht0 : t ≠ 0 := right_ne_zero_of_mul (ht ▸ hP'0)
      have hle := Polynomial.natDegree_le_of_dvd ⟨t, ht⟩ hP'0
      omega
    | succ n ih =>
      intro P' hP'0 hdegn
      by_cases hd : q ∣ P'
      · obtain ⟨t, ht⟩ := hd
        have ht0 : t ≠ 0 := right_ne_zero_of_mul (ht ▸ hP'0)
        have hdeg_eq : P'.natDegree = q.natDegree + t.natDegree := by
          rw [ht, Polynomial.natDegree_mul hq_irred.ne_zero ht0]
        obtain ⟨e, r, htr, hnr⟩ := ih t ht0 (by omega)
        exact ⟨e + 1, r, by rw [ht, htr, pow_succ', mul_assoc], hnr⟩
      · exact ⟨0, P', by simp, hd⟩
  obtain ⟨e, r, hP_eq, hr_not_dvd⟩ := hexists_pow P.natDegree P hP le_rfl
  have hcop_qr : IsCoprime (q.map ι) (r.map ι) :=
    (hq_irred.coprime_iff_not_dvd.mpr hr_not_dvd).map (Polynomial.mapRingHom ι)
  have hcop_Xr : IsCoprime (Polynomial.X - Polynomial.C μ) (r.map ι) := by
    obtain ⟨u₁, v₁, huv⟩ := hcop_qr
    exact ⟨u₁ * s, v₁, by rw [← huv, hqℝ_eq]; ring⟩
  have hP_map : P.map ι = (q.map ι) ^ e * r.map ι := by
    rw [hP_eq, Polynomial.map_mul, Polynomial.map_pow]
  rw [hP_map] at hdvd
  have hdvd_qe : (Polynomial.X - Polynomial.C μ) ^ k ∣ (q.map ι) ^ e :=
    (hcop_Xr.pow_left (m := k)).dvd_of_dvd_mul_right hdvd
  have hcop_Xs : IsCoprime (Polynomial.X - Polynomial.C μ) s :=
    (Polynomial.irreducible_X_sub_C μ).coprime_iff_not_dvd.mpr hXsub_not_dvd_s
  have hdvd_pow : (Polynomial.X - Polynomial.C μ) ^ k ∣ (Polynomial.X - Polynomial.C μ) ^ e := by
    rw [hqℝ_eq, mul_pow] at hdvd_qe
    exact ((hcop_Xs.pow_left (m := k)).pow_right (n := e)).dvd_of_dvd_mul_right hdvd_qe
  have hk_le_e : k ≤ e := by
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd_pow
      (pow_ne_zero e (Polynomial.X_sub_C_ne_zero μ))
    simpa [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] using hdeg
  exact ⟨q ^ (e - k) * r, by
    rw [hP_eq, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hk_le_e]⟩

private lemma seidel_eigenvalue_algebraic_setup {J : Type*} [Fintype J] [DecidableEq J]
    {S : Matrix J J ℤ} {μ : ℝ} {k : ℕ} (hk : 0 < k)
    (hdvd : (Polynomial.X - Polynomial.C μ) ^ k ∣ (S.map (Int.castRingHom ℝ)).charpoly) :
    IsIntegral ℤ μ ∧ IsIntegral ℚ μ ∧
      (minpoly ℚ μ) ^ k ∣ S.charpoly.map (Int.castRingHom ℚ) := by
  have hpℤ_monic : S.charpoly.Monic := Matrix.charpoly_monic S
  have hpℤ_map_ℝ : S.charpoly.map (Int.castRingHom ℝ) = (S.map (Int.castRingHom ℝ)).charpoly :=
    (Matrix.charpoly_map S (Int.castRingHom ℝ)).symm
  have hroot_ℝ : (S.charpoly.map (Int.castRingHom ℝ)).IsRoot μ := by
    rw [hpℤ_map_ℝ, ← Polynomial.dvd_iff_isRoot]
    exact dvd_trans (dvd_pow_self _ hk.ne') hdvd
  have h_intℤ : IsIntegral ℤ μ :=
    ⟨S.charpoly, hpℤ_monic, by rw [Polynomial.eval₂_eq_eval_map]; exact hroot_ℝ⟩
  let pℚ : Polynomial ℚ := S.charpoly.map (Int.castRingHom ℚ)
  have hpℚ_monic : pℚ.Monic := hpℤ_monic.map _
  have hpℚ_map_ℝ : pℚ.map (Rat.castHom ℝ) = (S.map (Int.castRingHom ℝ)).charpoly := by
    rw [← hpℤ_map_ℝ, Polynomial.map_map]; congr 1
  have h_intℚ : IsIntegral ℚ μ := ⟨pℚ, hpℚ_monic, by
    rw [Polynomial.eval₂_eq_eval_map]
    change (pℚ.map (Rat.castHom ℝ)).eval μ = 0
    rw [hpℚ_map_ℝ, ← hpℤ_map_ℝ]; exact hroot_ℝ⟩
  exact ⟨h_intℤ, h_intℚ, pow_minpoly_dvd_of_real_pow_dvd hpℚ_monic.ne_zero h_intℚ
    (by simpa [hpℚ_map_ℝ] using hdvd)⟩

private lemma int_of_minpoly_natDegree_eq_one {μ : ℝ} (h_intℤ : IsIntegral ℤ μ)
    (h_intℚ : IsIntegral ℚ μ) (hdeg1 : (minpoly ℚ μ).natDegree = 1) :
    ∃ z : ℤ, (z : ℝ) = μ := by
  let q := minpoly ℚ μ
  have hq_monic : q.Monic := minpoly.monic h_intℚ
  have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg1)
  have hc1 : q.coeff 1 = 1 := by
    rw [← hdeg1]
    exact hq_monic.leadingCoeff
  rw [hc1, map_one, one_mul] at hlin
  have haev := minpoly.aeval ℚ μ
  change Polynomial.aeval μ (minpoly ℚ μ) = 0 at haev
  rw [hlin] at haev
  simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast] at haev
  have hrat : μ ∈ Set.range (Rat.cast : ℚ → ℝ) := ⟨-q.coeff 0, by push_cast; linarith⟩
  exact (IsIntegral.mem_range_ratCast_iff h_intℤ).mp hrat

private lemma dvd_charpoly_int_of_real {J : Type*} [Fintype J] [DecidableEq J]
    (S : Matrix J J ℤ) {z : ℤ} {k : ℕ}
    (hdvd : (Polynomial.X - Polynomial.C (z : ℝ)) ^ k ∣ (S.map (Int.castRingHom ℝ)).charpoly) :
    (Polynomial.X - Polynomial.C z) ^ k ∣ S.charpoly := by
  have hmon : ((Polynomial.X - Polynomial.C z) ^ k : ℤ[X]).Monic :=
    (Polynomial.monic_X_sub_C z).pow k
  have hdvdℚ : ((Polynomial.X - Polynomial.C z) ^ k).map (Int.castRingHom ℚ) ∣
      S.charpoly.map (Int.castRingHom ℚ) := by
    have hcomp : (Rat.castHom ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ :=
      RingHom.ext fun m ↦ by simp
    have hqℝ : (S.charpoly.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ) =
        (S.map (Int.castRingHom ℝ)).charpoly := by
      rw [Polynomial.map_map, hcomp, ← Matrix.charpoly_map S (Int.castRingHom ℝ)]
    have hfℝ : (((Polynomial.X - Polynomial.C z) ^ k : ℤ[X]).map (Int.castRingHom ℚ)).map
        (Rat.castHom ℝ) = (Polynomial.X - Polynomial.C (z : ℝ)) ^ k := by
      simp
    let u := ((Polynomial.X - Polynomial.C z) ^ k).map (Int.castRingHom ℚ)
    let v := S.charpoly.map (Int.castRingHom ℚ)
    have hdiv : (v.map (Rat.castHom ℝ)) %ₘ (u.map (Rat.castHom ℝ)) = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd (by
        rw [hfℝ]; exact (Polynomial.monic_X_sub_C _).pow _)).mpr (by rw [hfℝ, hqℝ]; exact hdvd)
    have hmod := Polynomial.map_modByMonic (Rat.castHom ℝ)
      (hmon.map (Int.castRingHom ℚ)) (p := v)
    change (v %ₘ u).map (Rat.castHom ℝ) = v.map (Rat.castHom ℝ) %ₘ u.map (Rat.castHom ℝ) at hmod
    have hmod' : (v %ₘ u).map (Rat.castHom ℝ) = 0 := hmod.trans hdiv
    have h0 : v %ₘ u = 0 :=
      Polynomial.map_injective (Rat.castHom ℝ) Rat.cast_injective
        (hmod'.trans (Polynomial.map_zero _).symm)
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (hmon.map (Int.castRingHom ℚ))).mp h0
  have hmodℤ : (S.charpoly %ₘ ((Polynomial.X - Polynomial.C z) ^ k)).map (Int.castRingHom ℚ) =
      0 := by
    rw [Polynomial.map_modByMonic (Int.castRingHom ℚ) hmon]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (hmon.map (Int.castRingHom ℚ))).mpr hdvdℚ
  have h0ℤ : S.charpoly %ₘ ((Polynomial.X - Polynomial.C z) ^ k) = 0 :=
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hmodℤ)
  exact (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mp h0ℤ

/-- **Neumann's integrality theorem (Seidel spectrum form)**: if a real eigenvalue `μ` of an integer
Seidel matrix `S : Matrix J J ℤ` has algebraic multiplicity `k ≥ 2` with `Fintype.card J < 2 * k`,
then `μ` is an odd integer. -/
theorem IsSeidelMatrix.odd_int_of_pow_dvd_charpoly {J : Type*} [Fintype J] [DecidableEq J]
    {S : Matrix J J ℤ} (hS : S.IsSeidelMatrix) {μ : ℝ} {k : ℕ}
    (hk2 : 2 ≤ k) (hmult : Fintype.card J < 2 * k)
    (hdvd : (Polynomial.X - Polynomial.C μ) ^ k ∣ (S.map (Int.castRingHom ℝ)).charpoly) :
    ∃ z : ℤ, Odd z ∧ (z : ℝ) = μ := by
  have hk_pos : 0 < k := by omega
  obtain ⟨h_intℤ, h_intℚ, hpow⟩ := seidel_eigenvalue_algebraic_setup hk_pos hdvd
  let pℚ : Polynomial ℚ := S.charpoly.map (Int.castRingHom ℚ)
  have hpℚ_ne : pℚ ≠ 0 := (Matrix.charpoly_monic S).map (Int.castRingHom ℚ) |>.ne_zero
  have hpℚ_deg : pℚ.natDegree = Fintype.card J := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      Matrix.charpoly_natDegree_eq_dim]
  have hdeg_le : k * (minpoly ℚ μ).natDegree ≤ Fintype.card J := by
    have hle := Polynomial.natDegree_le_of_dvd hpow hpℚ_ne
    rwa [Polynomial.natDegree_pow, hpℚ_deg] at hle
  have hdeg_pos : 0 < (minpoly ℚ μ).natDegree := minpoly.natDegree_pos h_intℚ
  have hdeg1 : (minpoly ℚ μ).natDegree = 1 := by
    by_contra hne
    have hge2 : 2 ≤ (minpoly ℚ μ).natDegree := by omega
    have h2k : 2 * k ≤ k * (minpoly ℚ μ).natDegree := by nlinarith
    omega
  obtain ⟨z, hz⟩ := int_of_minpoly_natDegree_eq_one h_intℤ h_intℚ hdeg1
  have hdvdℤ : (Polynomial.X - Polynomial.C z) ^ k ∣ S.charpoly :=
    dvd_charpoly_int_of_real S (hz ▸ hdvd)
  have hsqℤ : (Polynomial.X - Polynomial.C z) ^ 2 ∣ S.charpoly :=
    dvd_trans (pow_dvd_pow _ hk2) hdvdℤ
  exact ⟨z, hS.odd_of_sq_dvd_charpoly hsqℤ, hz⟩

/-- **Conference-matrix boundary dichotomy**: if `Fintype.card J = 2 * k` (`k ≥ 1`) and `μ : ℝ`
is an eigenvalue of an integer Seidel matrix `S : Matrix J J ℤ` with multiplicity at least `k`,
then either `μ` is an integer or `μ ^ 2 = (Fintype.card J : ℝ) - 1`. -/
theorem IsSeidelMatrix.int_or_sq_eq_of_half_card_pow_dvd_charpoly {J : Type*} [Fintype J]
    [DecidableEq J] {S : Matrix J J ℤ} (hS : S.IsSeidelMatrix) {μ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card J = 2 * k)
    (hdvd : (Polynomial.X - Polynomial.C μ) ^ k ∣ (S.map (Int.castRingHom ℝ)).charpoly) :
    (∃ z : ℤ, (z : ℝ) = μ) ∨ μ ^ 2 = (Fintype.card J : ℝ) - 1 := by
  obtain ⟨h_intℤ, h_intℚ, hpow⟩ := seidel_eigenvalue_algebraic_setup hk hdvd
  let q : Polynomial ℚ := minpoly ℚ μ
  let pℚ : Polynomial ℚ := S.charpoly.map (Int.castRingHom ℚ)
  have hpℚ_monic : pℚ.Monic := (Matrix.charpoly_monic S).map _
  have hpℚ_ne : pℚ ≠ 0 := hpℚ_monic.ne_zero
  have hpℚ_deg : pℚ.natDegree = 2 * k := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      Matrix.charpoly_natDegree_eq_dim, hcard]
  have hq_monic : q.Monic := minpoly.monic h_intℚ
  have hq_pos : 0 < q.natDegree := minpoly.natDegree_pos h_intℚ
  have hdeg_le : k * q.natDegree ≤ 2 * k := by
    have hle := Polynomial.natDegree_le_of_dvd hpow hpℚ_ne
    rwa [Polynomial.natDegree_pow, hpℚ_deg] at hle
  have hq_le2 : q.natDegree ≤ 2 := by
    by_contra hgt
    have h3 : 3 * k ≤ k * q.natDegree := by nlinarith
    omega
  rcases Nat.lt_or_eq_of_le hq_le2 with hlt2 | hdeg2
  · left
    exact int_of_minpoly_natDegree_eq_one h_intℤ h_intℚ (by change q.natDegree = 1; omega)
  · right
    obtain ⟨r, hpℚ_eq⟩ := hpow
    have hpℚ_eq' : pℚ = q ^ k * r := hpℚ_eq
    have hr_ne : r ≠ 0 := right_ne_zero_of_mul (hpℚ_eq' ▸ hpℚ_ne)
    have hr_deg : r.natDegree = 0 := by
      have h1 : pℚ.natDegree = (q ^ k).natDegree + r.natDegree := by
        rw [hpℚ_eq', Polynomial.natDegree_mul (pow_ne_zero k hq_monic.ne_zero) hr_ne]
      rw [hpℚ_deg, Polynomial.natDegree_pow, hdeg2] at h1
      omega
    have hr_one : r = 1 := by
      have hlc : pℚ.leadingCoeff = (q ^ k).leadingCoeff * r.leadingCoeff := by
        rw [hpℚ_eq', Polynomial.leadingCoeff_mul]
      rw [hpℚ_monic.leadingCoeff, (hq_monic.pow k).leadingCoeff, one_mul] at hlc
      rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg]
      have : r.coeff 0 = 1 := by simpa [Polynomial.leadingCoeff, hr_deg] using hlc.symm
      simp [this]
    let ι := Rat.castHom ℝ
    let Sℝ : Matrix J J ℝ := S.map (Int.castRingHom ℝ)
    let qℝ : Polynomial ℝ := q.map ι
    have hSℝ_char : Sℝ.charpoly = qℝ ^ k := by
      have hcomp : ι.comp (Int.castRingHom ℚ) = Int.castRingHom ℝ :=
        RingHom.ext fun m ↦ by simp [ι]
      have h1 : pℚ.map ι = Sℝ.charpoly := by
        change (S.charpoly.map (Int.castRingHom ℚ)).map ι = _
        rw [Polynomial.map_map, hcomp, ← Matrix.charpoly_map S (Int.castRingHom ℝ)]
      rw [← h1, hpℚ_eq', hr_one, mul_one, Polynomial.map_pow]
    have hXsub_dvd : Polynomial.X - Polynomial.C μ ∣ qℝ := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
      have haev := minpoly.aeval ℚ μ
      rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at haev
    obtain ⟨s, hqℝ_eq⟩ := hXsub_dvd
    have hs_monic : s.Monic := by
      have hlc : qℝ.leadingCoeff = (Polynomial.X - Polynomial.C μ).leadingCoeff * s.leadingCoeff :=
        by rw [hqℝ_eq, Polynomial.leadingCoeff_mul]
      rw [(hq_monic.map ι).leadingCoeff, (Polynomial.monic_X_sub_C μ).leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hs_deg : s.natDegree = 1 := by
      have hqℝ_deg : qℝ.natDegree = 2 := by
        rw [Polynomial.natDegree_map_eq_of_injective Rat.cast_injective, hdeg2]
      have h1 : qℝ.natDegree = (Polynomial.X - Polynomial.C μ).natDegree + s.natDegree := by
        rw [hqℝ_eq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero μ) hs_monic.ne_zero]
      rw [hqℝ_deg, Polynomial.natDegree_X_sub_C] at h1
      omega
    set r₂ : ℝ := -s.coeff 0
    have hs_eq : s = Polynomial.X - Polynomial.C r₂ := by
      have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hs_deg)
      have hc1 : s.coeff 1 = 1 := by
        simpa [Polynomial.leadingCoeff, hs_deg] using hs_monic.leadingCoeff
      rw [hc1, map_one, one_mul] at hlin
      rw [hlin]
      simp [r₂, sub_eq_add_neg]
    have hroots : Sℝ.charpoly.roots = Multiset.replicate k μ + Multiset.replicate k r₂ := by
      rw [hSℝ_char, hqℝ_eq, hs_eq, mul_pow,
        Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
          (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))),
        Polynomial.roots_pow, Polynomial.roots_pow,
        Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
      simp [Multiset.nsmul_singleton]
    have hSℝ_herm : Sℝ.IsHermitian := by
      ext i j; simp [Sℝ, hS.isSymm.apply j i]
    have hsum_roots : (Sℝ.charpoly.roots).sum = 0 := by
      rw [hSℝ_herm.roots_charpoly_eq_eigenvalues]
      have htr := hSℝ_herm.trace_eq_sum_eigenvalues
      rw [show Sℝ.trace = 0 from by simp [Matrix.trace, Sℝ, hS.diag]] at htr
      exact htr.symm
    have hr₂_eq : r₂ = -μ := by
      rw [hroots, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
        nsmul_eq_mul, nsmul_eq_mul] at hsum_roots
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hmul : (k : ℝ) * (μ + r₂) = 0 := by linarith
      linarith [(mul_eq_zero.mp hmul).resolve_left hk_pos.ne']
    have heig_sq : ∀ j : J, hSℝ_herm.eigenvalues j ^ 2 = μ ^ 2 := fun j ↦ by
      have hmem : hSℝ_herm.eigenvalues j ∈ Sℝ.charpoly.roots := by
        rw [hSℝ_herm.roots_charpoly_eq_eigenvalues]
        exact Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
      rw [hroots, hr₂_eq, Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_replicate] at hmem
      rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ <;> [rw [h]; (rw [h]; ring)]
    have htr_sq : (Sℝ * Sℝ).trace = ∑ j : J, hSℝ_herm.eigenvalues j ^ 2 := by
      have hspec := hSℝ_herm.spectral_theorem
      have hsq : Sℝ * Sℝ =
          Unitary.conjStarAlgAut ℝ (Matrix J J ℝ) hSℝ_herm.eigenvectorUnitary
            (Matrix.diagonal fun j ↦ hSℝ_herm.eigenvalues j ^ 2) := by
        conv_lhs => rw [hspec]
        rw [← map_mul, Matrix.diagonal_mul_diagonal]
        congr 1; ext a b; simp [sq]
      rw [hsq, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
        Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
    have htr_eigs : (Sℝ * Sℝ).trace = (Fintype.card J : ℝ) * μ ^ 2 := by
      rw [htr_sq]
      simp [heig_sq]
    have hSℝ_seidel : Sℝ.IsSeidelMatrix := by
      refine ⟨hSℝ_herm, fun j ↦ by simp [Sℝ, hS.diag j], fun j k hjk ↦ ?_⟩
      rcases hS.off_diag hjk with h1 | h1 <;> simp [Sℝ, h1]
    have htr_seidel := hSℝ_seidel.trace_mul_self
    have hJ_pos : (0 : ℝ) < Fintype.card J := by
      rw [hcard]; exact_mod_cast Nat.mul_pos (by decide) hk
    have hcast : ((Fintype.card J - 1 : ℕ) : ℝ) = (Fintype.card J : ℝ) - 1 := by
      have h1 : 1 ≤ Fintype.card J := by omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [htr_eigs, hcast] at htr_seidel
    exact mul_left_cancel₀ hJ_pos.ne' htr_seidel

end SpectralTheory

/-! ### Neumann integrality theorem for real equiangular systems -/

section NeumannTheorem

variable {I J : Type*} [Fintype I] [Fintype J]

private lemma seidel_eig_pow_dvd_of_isEquiangular [DecidableEq J] {Φ : Matrix I J ℝ}
    {b a : ℝ} (h : Φ.IsEquiangular b a) (ha : 0 < a) :
    (Polynomial.X - Polynomial.C (-b / a)) ^ (Fintype.card J - Fintype.card I) ∣
      ((seidelOfEquiangular Φ).map (Int.castRingHom ℝ)).charpoly := by
  classical
  let Sℤ : Matrix J J ℤ := seidelOfEquiangular Φ
  let Sℝ : Matrix J J ℝ := Sℤ.map (Int.castRingHom ℝ)
  have hS_seidel : Sℤ.IsSeidelMatrix := isSeidelMatrix_seidelOfEquiangular Φ
  have hSℝ_herm : Sℝ.IsHermitian := by
    ext j k; simp [Sℝ, hS_seidel.isSymm.apply k j]
  let Ψ : EuclideanSpace ℝ J →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun z i ↦ ∑ j : J, Φ i j * z.ofLp j
      map_add' := fun u v ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Pi.smul_apply]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  let W := LinearMap.ker Ψ
  have hW_dim : Fintype.card J - Fintype.card I ≤ Module.finrank ℝ W := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
    have heuc : Module.finrank ℝ (EuclideanSpace ℝ J) = Fintype.card J := by
      rw [(WithLp.linearEquiv 2 ℝ (J → ℝ)).finrank_eq, Module.finrank_fintype_fun_eq_card ℝ]
    rw [heuc] at hrn
    have hrange_le : Module.finrank ℝ (LinearMap.range Ψ) ≤ Fintype.card I := by
      calc Module.finrank ℝ (LinearMap.range Ψ) ≤ Module.finrank ℝ (I → ℝ) := Submodule.finrank_le _
        _ = Fintype.card I := Module.finrank_fintype_fun_eq_card ℝ
    change _ + Module.finrank ℝ W = Fintype.card J at hrn
    omega
  have hgram := transpose_mul_eq_smul_add_seidelOfEquiangular h
  have hW_eig : ∀ z ∈ W, Matrix.toEuclideanLin Sℝ z = (-b / a) • z := by
    intro z hz
    have hz_ker : ∀ i : I, ∑ j : J, Φ i j * z.ofLp j = 0 := congrFun (LinearMap.mem_ker.mp hz)
    have hGz : (Φᵀ * Φ) *ᵥ z.ofLp = 0 := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [← Finset.mul_sum, hz_ker i, mul_zero]
    rw [hgram, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hGz
    apply PiLp.ext
    intro j
    have hj := congrFun hGz j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    have heq : Sℝ.mulVec z.ofLp j = (-b / a) * z.ofLp j := by
      field_simp [ha.ne']
      linarith
    simpa [Matrix.toLpLin_apply, PiLp.smul_apply] using heq
  set μ := hSℝ_herm.eigenvalues
  set u := hSℝ_herm.eigenvectorBasis
  let lam : ℝ := -b / a
  let Elam : Finset J := Finset.univ.filter fun k ↦ μ k = lam
  have hW_le_Elam : Module.finrank ℝ W ≤ Elam.card := by
    have hW_sub : W ≤ Submodule.span ℝ (u '' (Elam : Set J)) := by
      intro z hz
      have hrepr : ∀ k : J, k ∉ Elam → u.repr z k = 0 := by
        intro k hk
        have hne : μ k ≠ lam := by simpa [Elam] using hk
        have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hSℝ_herm) (u k) z
        have hMu : Matrix.toEuclideanLin Sℝ (u k) = μ k • u k := by
          apply PiLp.ext; intro i
          simpa [Matrix.toLpLin_apply, u] using congrFun (hSℝ_herm.mulVec_eigenvectorBasis k) i
        rw [hMu, hW_eig z hz, inner_smul_left, inner_smul_right, conj_trivial] at hsym
        have hrepr_eq : u.repr z k = ⟪u k, z⟫_ℝ := u.repr_apply_apply z k
        rw [← hrepr_eq] at hsym
        exact (mul_eq_zero.mp (by linarith : (μ k - lam) * u.repr z k = 0)).resolve_left
          (sub_ne_zero.mpr hne)
      rw [← u.sum_repr z]
      have hsum : ∑ k : J, u.repr z k • u k = ∑ k ∈ Elam, u.repr z k • u k := by
        symm
        refine Finset.sum_subset (Finset.subset_univ Elam) fun k _ hk ↦ ?_
        rw [hrepr k hk, zero_smul]
      rw [hsum]
      exact Submodule.sum_mem _ fun k hk ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    have hspan_dim : Module.finrank ℝ (Submodule.span ℝ (u '' (Elam : Set J))) = Elam.card := by
      have hli : LinearIndependent ℝ (fun k : Elam ↦ u k) :=
        u.toBasis.linearIndependent.comp (Subtype.val : Elam → J) Subtype.val_injective
      have hrange : Set.range (fun k : Elam ↦ u k) = u '' (Elam : Set J) := by ext v; simp
      rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe]
    exact (Submodule.finrank_mono hW_sub).trans_eq hspan_dim
  have hpow_dvd : (Polynomial.X - Polynomial.C lam) ^ Elam.card ∣ Sℝ.charpoly := by
    have hchar : Sℝ.charpoly = ∏ k : J, (Polynomial.X - Polynomial.C (μ k)) := by
      simpa [μ] using hSℝ_herm.charpoly_eq
    rw [hchar, ← Finset.prod_mul_prod_compl Elam]
    have hprod_eq : ∏ k ∈ Elam, (Polynomial.X - Polynomial.C (μ k)) =
        (Polynomial.X - Polynomial.C lam) ^ Elam.card := by
      calc ∏ k ∈ Elam, (Polynomial.X - Polynomial.C (μ k))
          = ∏ _k ∈ Elam, (Polynomial.X - Polynomial.C lam) :=
            Finset.prod_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
        _ = (Polynomial.X - Polynomial.C lam) ^ Elam.card := by simp
    rw [hprod_eq]
    exact dvd_mul_right _ _
  exact dvd_trans (pow_dvd_pow _ (hW_dim.trans hW_le_Elam)) hpow_dvd

/-- **Neumann's integrality theorem**: if `Φ : Matrix I J ℝ` is a real `(b, a)`-equiangular
matrix with `0 < a` and `2 * Fintype.card I < Fintype.card J`, then `b / a` is a positive odd
integer. -/
theorem IsEquiangular.neumann_integrality {Φ : Matrix I J ℝ} {b a : ℝ}
    (h : Φ.IsEquiangular b a) (ha : 0 < a) (hcard : 2 * Fintype.card I < Fintype.card J) :
    ∃ z : ℤ, Odd z ∧ 0 < z ∧ b / a = (z : ℝ) := by
  classical
  have hJ_pos : 0 < Fintype.card J := by omega
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hJ_pos
  have hI_pos : 0 < Fintype.card I := by
    by_contra hI0
    have hI_empty : IsEmpty I := Fintype.card_eq_zero_iff.mp (by omega)
    have hnorm := h.norm_frameCol_sq j₀
    have h0 : ‖frameCol Φ j₀‖ ^ 2 = 0 := by simp [EuclideanSpace.norm_sq_eq]
    linarith [h.sq_norm_pos]
  have hk2 : 2 ≤ Fintype.card J - Fintype.card I := by omega
  have hmult : Fintype.card J < 2 * (Fintype.card J - Fintype.card I) := by omega
  obtain ⟨z, hz_odd, hz_eq⟩ := (isSeidelMatrix_seidelOfEquiangular Φ).odd_int_of_pow_dvd_charpoly
    hk2 hmult (seidel_eig_pow_dvd_of_isEquiangular h ha)
  refine ⟨-z, hz_odd.neg, ?_, ?_⟩
  · have hpos : (0 : ℝ) < b / a := div_pos h.sq_norm_pos ha
    have hz_neg : ((-z : ℤ) : ℝ) = b / a := by rw [Int.cast_neg, hz_eq]; ring
    exact_mod_cast (hz_neg.symm ▸ hpos : (0 : ℝ) < ((-z : ℤ) : ℝ))
  · rw [Int.cast_neg, hz_eq]; ring

/-- **Boundary dichotomy at `card J = 2 * card I`**: for a real `(b, a)`-equiangular matrix `Φ`
with `0 < a` and `Fintype.card J = 2 * Fintype.card I` (`1 ≤ Fintype.card I`), either `b / a` is
a positive integer or `(b / a) ^ 2 = (Fintype.card J : ℝ) - 1`. -/
theorem IsEquiangular.div_coherence_int_or_sq_eq_of_card_eq_two_mul {Φ : Matrix I J ℝ}
    {b a : ℝ} (h : Φ.IsEquiangular b a) (ha : 0 < a) (hI : 1 ≤ Fintype.card I)
    (hcard : Fintype.card J = 2 * Fintype.card I) :
    (∃ z : ℤ, 0 < z ∧ b / a = (z : ℝ)) ∨ (b / a) ^ 2 = (Fintype.card J : ℝ) - 1 := by
  classical
  have hk_eq : Fintype.card J - Fintype.card I = Fintype.card I := by omega
  have hdvd := seidel_eig_pow_dvd_of_isEquiangular h ha
  rw [hk_eq] at hdvd
  rcases (isSeidelMatrix_seidelOfEquiangular Φ).int_or_sq_eq_of_half_card_pow_dvd_charpoly
      hI hcard hdvd with ⟨z, hz⟩ | hsq
  · left
    refine ⟨-z, ?_, ?_⟩
    · have hpos : (0 : ℝ) < b / a := div_pos h.sq_norm_pos ha
      have hz_neg : ((-z : ℤ) : ℝ) = b / a := by rw [Int.cast_neg, hz]; ring
      exact_mod_cast (hz_neg.symm ▸ hpos : (0 : ℝ) < ((-z : ℤ) : ℝ))
    · rw [Int.cast_neg, hz]; ring
  · right
    rw [show (b / a) ^ 2 = (-b / a) ^ 2 by ring, hsq]

end NeumannTheorem

/-! ### Concrete witnesses: `d = 6, m = 16` even-weight code and `d = 3, m = 6` icosahedron -/

section Witnesses

private def evenCodeVec (j : Fin 16) : Fin 6 → Bool :=
  let b0 := (j.val % 2 == 1)
  let b1 := ((j.val / 2) % 2 == 1)
  let b2 := ((j.val / 4) % 2 == 1)
  let b3 := ((j.val / 8) % 2 == 1)
  fun i ↦ match i with
    | 0 => b0
    | 1 => b1
    | 2 => b2
    | 3 => b3
    | 4 => xor b0 (xor b1 (xor b2 b3))
    | 5 => false

/-- The `6 × 16` real `{±1}` matrix arising from the even-weight code in `{0, 1}⁵ × {0}`, forming
a `(6, 2)`-equiangular configuration in `ℝ⁶` with `2 * 6 < 16` and odd ratio `6 / 2 = 3`. -/
@[expose] def evenWeightCodeEquiangularMatrix : Matrix (Fin 6) (Fin 16) ℝ :=
  Matrix.of fun i j ↦
    let b0 := (j.val % 2 == 1)
    let b1 := ((j.val / 2) % 2 == 1)
    let b2 := ((j.val / 4) % 2 == 1)
    let b3 := ((j.val / 8) % 2 == 1)
    let bit := match i with
      | 0 => b0
      | 1 => b1
      | 2 => b2
      | 3 => b3
      | 4 => xor b0 (xor b1 (xor b2 b3))
      | 5 => false
    if bit then (-1 : ℝ) else 1

theorem evenWeightCodeEquiangularMatrix_def :
    evenWeightCodeEquiangularMatrix =
      Matrix.of fun (i : Fin 6) (j : Fin 16) ↦
        let b0 := (j.val % 2 == 1)
        let b1 := ((j.val / 2) % 2 == 1)
        let b2 := ((j.val / 4) % 2 == 1)
        let b3 := ((j.val / 8) % 2 == 1)
        let bit := match i with
          | 0 => b0
          | 1 => b1
          | 2 => b2
          | 3 => b3
          | 4 => xor b0 (xor b1 (xor b2 b3))
          | 5 => false
        if bit then (-1 : ℝ) else 1 := rfl

@[simp, grind =]
theorem evenWeightCodeEquiangularMatrix_apply (i : Fin 6) (j : Fin 16) :
    evenWeightCodeEquiangularMatrix i j =
      let b0 := (j.val % 2 == 1)
      let b1 := ((j.val / 2) % 2 == 1)
      let b2 := ((j.val / 4) % 2 == 1)
      let b3 := ((j.val / 8) % 2 == 1)
      let bit := match i with
        | 0 => b0
        | 1 => b1
        | 2 => b2
        | 3 => b3
        | 4 => xor b0 (xor b1 (xor b2 b3))
        | 5 => false
      if bit then (-1 : ℝ) else 1 := rfl

private lemma evenWeightCodeEquiangularMatrix_apply_eq (i : Fin 6) (j : Fin 16) :
    evenWeightCodeEquiangularMatrix i j = if evenCodeVec j i then (-1 : ℝ) else 1 := rfl

private theorem evenCodeVec_diff_card (j k : Fin 16) (hjk : j ≠ k) :
    (Finset.univ.filter fun i : Fin 6 ↦ evenCodeVec j i ≠ evenCodeVec k i).card = 2 ∨
      (Finset.univ.filter fun i : Fin 6 ↦ evenCodeVec j i ≠ evenCodeVec k i).card = 4 := by
  revert j k hjk; decide

/-- Positive witness for `Matrix.IsEquiangular.neumann_integrality`:
`evenWeightCodeEquiangularMatrix` is `(6, 2)`-equiangular in `ℝ^(6 × 16)` with `2 * 6 < 16` and
`6 / 2 = 3` (an odd integer). -/
theorem isEquiangular_evenWeightCodeEquiangularMatrix :
    evenWeightCodeEquiangularMatrix.IsEquiangular 6 2 ∧
      2 * Fintype.card (Fin 6) < Fintype.card (Fin 16) ∧
      ∃ z : ℤ, Odd z ∧ 0 < z ∧ (6 : ℝ) / 2 = (z : ℝ) := by
  have heq : evenWeightCodeEquiangularMatrix.IsEquiangular 6 2 := by
    refine ⟨by norm_num, by norm_num, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
    · simp only [EuclideanSpace.norm_sq_eq, frameCol_apply,
        evenWeightCodeEquiangularMatrix_apply_eq]
      have hsq (i : Fin 6) : ‖if evenCodeVec j i then (-1 : ℝ) else 1‖ ^ 2 = 1 := by
        split_ifs <;> norm_num
      simp_rw [hsq]
      simp
    · have hinner : ⟪frameCol evenWeightCodeEquiangularMatrix j,
          frameCol evenWeightCodeEquiangularMatrix k⟫_ℝ =
          (6 : ℝ) - 2 * ((Finset.univ.filter fun i : Fin 6 ↦
            evenCodeVec j i ≠ evenCodeVec k i).card : ℝ) := by
        let S := Finset.univ.filter fun i : Fin 6 ↦ evenCodeVec j i ≠ evenCodeVec k i
        have hterm (i : Fin 6) :
            evenWeightCodeEquiangularMatrix i j * evenWeightCodeEquiangularMatrix i k =
              1 - (if i ∈ S then (2 : ℝ) else 0) := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
            evenWeightCodeEquiangularMatrix_apply_eq]
          cases evenCodeVec j i <;> cases evenCodeVec k i <;> norm_num
        simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
          frameCol_apply, mul_comm (evenWeightCodeEquiangularMatrix _ k)]
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_filter,
          show Finset.univ.filter (· ∈ S) = S from by ext x; simp, Finset.sum_const, nsmul_eq_mul]
        push_cast; ring
      rw [hinner, Real.norm_eq_abs]
      rcases evenCodeVec_diff_card j k hjk with hc | hc <;> rw [hc] <;> norm_num
  exact ⟨heq, by decide, heq.neumann_integrality (by norm_num) (by decide)⟩

/-- The `3 × 6` regular icosahedron diagonal matrix in `ℝ³` using `φ = (1 + √5) / 2`. -/
@[expose] noncomputable def icosahedronEquiangularMatrix : Matrix (Fin 3) (Fin 6) ℝ :=
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0  | 0, 1 => 0  | 0, 2 => 1  | 0, 3 => 1  | 0, 4 => φ  | 0, 5 => -φ
    | 1, 0 => 1  | 1, 1 => 1  | 1, 2 => φ  | 1, 3 => -φ | 1, 4 => 0  | 1, 5 => 0
    | 2, 0 => φ  | 2, 1 => -φ | 2, 2 => 0  | 2, 3 => 0  | 2, 4 => 1  | 2, 5 => 1

theorem icosahedronEquiangularMatrix_def :
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    icosahedronEquiangularMatrix = Matrix.of fun (i : Fin 3) (j : Fin 6) ↦
      match i, j with
      | 0, 0 => 0  | 0, 1 => 0  | 0, 2 => 1  | 0, 3 => 1  | 0, 4 => φ  | 0, 5 => -φ
      | 1, 0 => 1  | 1, 1 => 1  | 1, 2 => φ  | 1, 3 => -φ | 1, 4 => 0  | 1, 5 => 0
      | 2, 0 => φ  | 2, 1 => -φ | 2, 2 => 0  | 2, 3 => 0  | 2, 4 => 1  | 2, 5 => 1 := rfl

@[simp, grind =]
theorem icosahedronEquiangularMatrix_apply (i : Fin 3) (j : Fin 6) :
    icosahedronEquiangularMatrix i j =
      let φ : ℝ := (1 + Real.sqrt 5) / 2
      match i, j with
      | 0, 0 => 0  | 0, 1 => 0  | 0, 2 => 1  | 0, 3 => 1  | 0, 4 => φ  | 0, 5 => -φ
      | 1, 0 => 1  | 1, 1 => 1  | 1, 2 => φ  | 1, 3 => -φ | 1, 4 => 0  | 1, 5 => 0
      | 2, 0 => φ  | 2, 1 => -φ | 2, 2 => 0  | 2, 3 => 0  | 2, 4 => 1  | 2, 5 => 1 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Sharpness witness for `2 * Fintype.card I < Fintype.card J` in
`Matrix.IsEquiangular.neumann_integrality`: the `6` icosahedron diagonals in `ℝ³` (`m = 2d`) form
a `(φ + 2, φ)`-equiangular configuration with `((φ + 2) / φ) ^ 2 = 5`, so `(φ + 2) / φ = √5` is
irrational (not an integer). -/
theorem isEquiangular_icosahedronEquiangularMatrix :
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    icosahedronEquiangularMatrix.IsEquiangular (φ + 2) φ ∧
      Fintype.card (Fin 6) = 2 * Fintype.card (Fin 3) ∧
      ((φ + 2) / φ) ^ 2 = 5 ∧
      ¬ ∃ z : ℤ, (φ + 2) / φ = (z : ℝ) := by
  dsimp only
  set φ : ℝ := (1 + Real.sqrt 5) / 2
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ_pos : 0 < φ := by positivity
  have hφ_def : (1 + Real.sqrt 5) / 2 = φ := rfl
  have hφ_sq : φ ^ 2 = φ + 1 := by
    rw [← hφ_def]; linear_combination (1 / 4 : ℝ) * h5
  have hφ_sq' : φ * φ = φ + 1 := by rw [← sq, hφ_sq]
  have hico : icosahedronEquiangularMatrix.IsEquiangular (φ + 2) φ := by
    refine ⟨by positivity, hφ_pos.le, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
    · fin_cases j <;>
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, frameCol_apply,
          icosahedronEquiangularMatrix_apply, Real.norm_eq_abs, sq_abs, hφ_def] <;>
        linarith [hφ_sq, hφ_sq']
    · have hinner : ∀ a b : Fin 6, a ≠ b →
          ⟪frameCol icosahedronEquiangularMatrix a,
            frameCol icosahedronEquiangularMatrix b⟫_ℝ = φ ∨
          ⟪frameCol icosahedronEquiangularMatrix a,
            frameCol icosahedronEquiangularMatrix b⟫_ℝ = -φ := by
        intro a b hab
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        fin_cases a <;> fin_cases b <;> first | exact False.elim (hab rfl) |
          (simp only [frameCol_apply, icosahedronEquiangularMatrix_apply, RCLike.inner_apply,
            starRingEnd_apply, star_trivial, hφ_def];
           ring_nf; first | (left; exact trivial) | (right; exact trivial) |
             (right; linarith [hφ_sq]))
      rw [Real.norm_eq_abs]
      rcases hinner j k hjk with h | h <;> rw [h]
      · exact abs_of_pos hφ_pos
      · rw [abs_neg, abs_of_pos hφ_pos]
  have hsq5 : ((φ + 2) / φ) ^ 2 = 5 := by
    have hmul : (φ + 2) / φ = Real.sqrt 5 := by
      rw [div_eq_iff hφ_pos.ne']
      dsimp only [φ]
      linear_combination -(1 / 2 : ℝ) * h5
    rw [hmul, h5]
  have hnot_int : ¬ ∃ z : ℤ, (φ + 2) / φ = (z : ℝ) := by
    rintro ⟨z, hz⟩
    have hz5 : z ^ 2 = 5 := by
      have : ((z : ℝ) ^ 2) = (5 : ℝ) := by rw [← hz, hsq5]
      exact_mod_cast this
    have hlt3 : z < 3 := by nlinarith
    have hgt3 : -3 < z := by nlinarith
    interval_cases z <;> norm_num at hz5
  exact ⟨hico, by decide, hsq5, hnot_int⟩

end Witnesses

end Matrix
