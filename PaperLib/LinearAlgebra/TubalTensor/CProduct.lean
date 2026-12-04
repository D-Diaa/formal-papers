module

public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT
public import PaperLib.LinearAlgebra.TubalTensor.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Third-Order Tensor C-Product, DCT-II Block-Diagonalization, and Block Algebra

Third-order tubal C-product algebra on `TubalTensor.Tensor3` via the Type-II Discrete Cosine
Transform (DCT-II) and Toeplitz-plus-Hankel unfolding matrices:

1. **DCT-II and C-transform matrices** (`\label{subsec:la-tubal-cprod-dct2}`).
2. **Face-wise product, `cMat`/`cTen`, and C-transform** (`\label{subsec:la-tubal-cprod-cmat}`).
3. **Kronecker DCT-II block-diagonalization** (`\label{subsec:la-tubal-cprod-diag}`).
4. **C-product algebra and block tensors** (`\label{subsec:la-tubal-cprod-alg}`).
-/

public section

open scoped BigOperators Kronecker Matrix

namespace TubalTensor

/-! ### 1. DCT-II and C-Transform Matrices -/

section DCT2

/-- The `n × n` orthonormal Discrete Cosine Transform Type II (DCT-II) matrix `C_n`, with entries
`√((2 - δ_{k, 0}) / n) * cos(π * k * (2j + 1) / (2n))`. -/
noncomputable def dct2Matrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (k j : Fin n) ↦
    Real.sqrt ((2 - if (k : ℕ) = 0 then (1 : ℝ) else 0) / (n : ℝ)) *
      Real.cos (Real.pi * ((k : ℕ) : ℝ) * (2 * ((j : ℕ) : ℝ) + 1) / (2 * (n : ℝ)))

theorem dct2Matrix_def (n : ℕ) :
    dct2Matrix n = Matrix.of fun (k j : Fin n) ↦
      Real.sqrt ((2 - if (k : ℕ) = 0 then (1 : ℝ) else 0) / (n : ℝ)) *
        Real.cos (Real.pi * ((k : ℕ) : ℝ) * (2 * ((j : ℕ) : ℝ) + 1) / (2 * (n : ℝ))) := by rfl

@[simp, grind =]
theorem dct2Matrix_apply (n : ℕ) (k j : Fin n) :
    dct2Matrix n k j =
      Real.sqrt ((2 - if (k : ℕ) = 0 then (1 : ℝ) else 0) / (n : ℝ)) *
        Real.cos (Real.pi * ((k : ℕ) : ℝ) * (2 * ((j : ℕ) : ℝ) + 1) / (2 * (n : ℝ))) := by rfl

/-- Diagonal weight matrix `W_n = diag(C_n(:, 0))` normalizing the DCT-II first column. -/
noncomputable def dct2Weight (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun k ↦ dct2Matrix n k ⟨0, Fin.pos k⟩

theorem dct2Weight_def (n : ℕ) :
    dct2Weight n = Matrix.diagonal fun k ↦ dct2Matrix n k ⟨0, Fin.pos k⟩ := by rfl

@[simp, grind =]
theorem dct2Weight_apply (n : ℕ) (i j : Fin n) :
    dct2Weight n i j = if i = j then dct2Matrix n i ⟨0, Fin.pos i⟩ else 0 := by
  rw [dct2Weight_def, Matrix.diagonal_apply]

/-- Upper shift matrix `Z_n` with ones on the first superdiagonal and zeros elsewhere. -/
def upperShiftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦ if (j : ℕ) = (i : ℕ) + 1 then 1 else 0

theorem upperShiftMatrix_def (n : ℕ) :
    upperShiftMatrix n =
      Matrix.of fun (i j : Fin n) ↦ if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 := by rfl

@[simp, grind =]
theorem upperShiftMatrix_apply (n : ℕ) (i j : Fin n) :
    upperShiftMatrix n i j = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 := by rfl

theorem upperShiftMatrix_eq_superdiagonalShift (n : ℕ) :
    upperShiftMatrix n = TauCeti.superdiagonalShift n := by
  ext i j; rw [upperShiftMatrix_apply, TauCeti.superdiagonalShift_apply]

/-- The C-transform matrix `M_n = W_n⁻¹ * C_n * (I + Z_n)`. -/
noncomputable def cTransformMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (dct2Weight n)⁻¹ * dct2Matrix n * (1 + upperShiftMatrix n)

theorem cTransformMatrix_def (n : ℕ) :
    cTransformMatrix n = (dct2Weight n)⁻¹ * dct2Matrix n * (1 + upperShiftMatrix n) := by rfl

private lemma sum_cos_two_mul_add_one {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < 2 * n) :
    ∑ j ∈ Finset.range n,
      Real.cos ((2 * (j : ℝ) + 1) * ((m : ℝ) * Real.pi / (2 * (n : ℝ)))) = 0 := by
  have hn_pos : 0 < n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn_pos.ne'
  set θ : ℝ := (m : ℝ) * Real.pi / (2 * (n : ℝ))
  have hθ_lt : θ < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    have : (m : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hm2
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by positivity) hθ_lt
  have hstep (j : ℕ) : 2 * Real.sin θ * Real.cos ((2 * (j : ℝ) + 1) * θ) =
      Real.sin (2 * ((j + 1 : ℕ) : ℝ) * θ) - Real.sin (2 * (j : ℝ) * θ) := by
    rw [show 2 * ((j + 1 : ℕ) : ℝ) * θ = (2 * (j : ℝ) + 1) * θ + θ by push_cast; ring,
      show 2 * (j : ℝ) * θ = (2 * (j : ℝ) + 1) * θ - θ by ring, Real.sin_add, Real.sin_sub]; ring
  have hmul : 2 * Real.sin θ * ∑ j ∈ Finset.range n, Real.cos ((2 * (j : ℝ) + 1) * θ) = 0 := by
    rw [Finset.mul_sum]
    simp_rw [hstep, Finset.sum_range_sub (fun j ↦ Real.sin (2 * (j : ℝ) * θ))]
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.sin_zero, sub_zero]
    rw [show 2 * (n : ℝ) * θ = (m : ℝ) * Real.pi by dsimp [θ]; field_simp [hn_ne],
      Real.sin_nat_mul_pi]
  exact mul_left_cancel₀ (by positivity : 2 * Real.sin θ ≠ 0) (by simpa using hmul)

private lemma dct2_row_dotProduct {n : ℕ} (k l : Fin n) :
    ∑ j : Fin n, dct2Matrix n k j * dct2Matrix n l j = if k = l then 1 else 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos k).ne'
  set ck : ℝ := Real.sqrt ((2 - if (k : ℕ) = 0 then (1 : ℝ) else 0) / (n : ℝ))
  set cl : ℝ := Real.sqrt ((2 - if (l : ℕ) = 0 then (1 : ℝ) else 0) / (n : ℝ))
  let s1 (j : ℕ) := Real.cos ((2 * (j : ℝ) + 1) *
    ((((k : ℕ) + (l : ℕ) : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ))))
  let s2 (j : ℕ) := Real.cos ((2 * (j : ℝ) + 1) *
    ((((k : ℤ) - (l : ℤ)).natAbs : ℝ) * Real.pi / (2 * (n : ℝ))))
  have hcos_prod (j : ℕ) :
      Real.cos (Real.pi * ((k : ℕ) : ℝ) * (2 * (j : ℝ) + 1) / (2 * (n : ℝ))) *
        Real.cos (Real.pi * ((l : ℕ) : ℝ) * (2 * (j : ℝ) + 1) / (2 * (n : ℝ))) =
        (s1 j + s2 j) / 2 := by
    let α := Real.pi * ((k : ℕ) : ℝ) * (2 * (j : ℝ) + 1) / (2 * (n : ℝ))
    let β := Real.pi * ((l : ℕ) : ℝ) * (2 * (j : ℝ) + 1) / (2 * (n : ℝ))
    have hdiff : Real.cos (α - β) = s2 j := by
      rcases le_or_gt (l : ℕ) (k : ℕ) with hlk | hkl
      · dsimp [s2]; rw [show (((k : ℤ) - (l : ℤ)).natAbs : ℝ) = (k : ℕ) - (l : ℕ) by
          rw [show ((k : ℤ) - (l : ℤ)).natAbs = (k : ℕ) - (l : ℕ) by omega, Nat.cast_sub hlk]]
        congr 1; dsimp [α, β]; ring
      · dsimp [s2]; rw [show (((k : ℤ) - (l : ℤ)).natAbs : ℝ) = (l : ℕ) - (k : ℕ) by
          rw [show ((k : ℤ) - (l : ℤ)).natAbs = (l : ℕ) - (k : ℕ) by omega, Nat.cast_sub hkl.le],
          ← Real.cos_neg]; congr 1; dsimp [α, β]; ring
    rw [show s1 j = Real.cos (α + β) from by
      dsimp [s1, α, β]; congr 1; push_cast; ring, ← hdiff, Real.cos_add, Real.cos_sub]; ring
  have hsum_eq : ∑ j : Fin n, dct2Matrix n k j * dct2Matrix n l j =
      (ck * cl / 2) * (∑ j ∈ Finset.range n, s1 j + ∑ j ∈ Finset.range n, s2 j) := by
    have hterm (j : Fin n) :
        dct2Matrix n k j * dct2Matrix n l j = (ck * cl / 2) * (s1 j + s2 j) := by
      simp only [dct2Matrix_apply]; dsimp [ck, cl]; rw [mul_mul_mul_comm, hcos_prod (j : ℕ)]; ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range]
  rw [hsum_eq]; have hk_lt := k.isLt; have hl_lt := l.isLt
  by_cases hkl : k = l
  · subst hkl; rw [ite_eq_left_iff.2 fun h ↦ absurd rfl h]
    have hsum2 : ∑ j ∈ Finset.range n, s2 j = (n : ℝ) := by simp [s2]
    by_cases hk0 : (k : ℕ) = 0
    · rw [show ∑ j ∈ Finset.range n, s1 j = (n : ℝ) by simp [s1, hk0], hsum2,
        show ck * cl / 2 * ((n : ℝ) + (n : ℝ)) = (ck * ck) * (n : ℝ) by ring,
        show ck * ck = 1 / (n : ℝ) from by
          dsimp [ck]; simp only [hk0, ↓reduceIte]
          rw [Real.mul_self_sqrt (by positivity)]; norm_num,
        one_div_mul_cancel hn_ne]
    · rw [show ∑ j ∈ Finset.range n, s1 j = 0 from
          sum_cos_two_mul_add_one (n := n) (m := (k : ℕ) + (k : ℕ)) (by omega) (by omega),
        hsum2, zero_add, show ck * cl / 2 * (n : ℝ) = (ck * ck) / 2 * (n : ℝ) by ring,
        show ck * ck = 2 / (n : ℝ) from by
          dsimp [ck]; simp only [hk0, ↓reduceIte, sub_zero]
          rw [Real.mul_self_sqrt (by positivity)]]
      field_simp [hn_ne]
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hkl]
    have hne_val : (k : ℕ) ≠ (l : ℕ) := fun h ↦ hkl (Fin.ext h)
    dsimp [s1, s2]
    rw [sum_cos_two_mul_add_one (n := n) (m := (k : ℕ) + (l : ℕ)) (by omega) (by omega),
      sum_cos_two_mul_add_one (n := n) (m := ((k : ℤ) - (l : ℤ)).natAbs) (by omega) (by omega),
      add_zero, mul_zero]

/-- Row orthonormality of the DCT-II matrix: `C_n * C_nᵀ = 1`. -/
@[simp]
theorem dct2Matrix_mul_transpose_self (n : ℕ) : dct2Matrix n * (dct2Matrix n)ᵀ = 1 := by
  ext k l; rw [Matrix.mul_apply, Matrix.one_apply]
  simpa [Matrix.transpose_apply] using dct2_row_dotProduct k l

/-- Column orthonormality of the DCT-II matrix: `C_nᵀ * C_n = 1`. -/
@[simp]
theorem dct2Matrix_transpose_mul_self (n : ℕ) : (dct2Matrix n)ᵀ * dct2Matrix n = 1 := by
  rw [mul_eq_one_comm]; exact dct2Matrix_mul_transpose_self n

/-- `dct2Matrix n` belongs to the real orthogonal group `O(n)`. -/
theorem dct2Matrix_mem_orthogonalGroup (n : ℕ) :
    dct2Matrix n ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; exact dct2Matrix_mul_transpose_self n

theorem isUnit_dct2Matrix (n : ℕ) : IsUnit (dct2Matrix n) :=
  ⟨⟨dct2Matrix n, (dct2Matrix n)ᵀ,
    dct2Matrix_mul_transpose_self n, dct2Matrix_transpose_mul_self n⟩, rfl⟩

@[simp]
theorem dct2Matrix_inv (n : ℕ) : (dct2Matrix n)⁻¹ = (dct2Matrix n)ᵀ :=
  Matrix.inv_eq_right_inv (dct2Matrix_mul_transpose_self n)

/-- Every entry in column `0` of `dct2Matrix n` is strictly positive. -/
theorem dct2Matrix_colZero_pos {n : ℕ} (k : Fin n) : 0 < dct2Matrix n k ⟨0, Fin.pos k⟩ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Fin.pos k)
  rw [dct2Matrix_apply]
  refine mul_pos (Real.sqrt_pos.2 (by split_ifs <;> positivity))
    (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · exact lt_of_lt_of_le (by linarith [Real.pi_pos] : -(Real.pi / 2) < 0) (by positivity)
  · simp only [Nat.cast_zero, mul_zero, zero_add, mul_one]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    have hk_lt : ((k : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast k.isLt
    nlinarith [Real.pi_pos]

theorem isUnit_dct2Weight (n : ℕ) : IsUnit (dct2Weight n) := by
  rw [Matrix.isUnit_iff_isUnit_det, dct2Weight_def, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.2 fun k _ ↦ (dct2Matrix_colZero_pos k).ne'

theorem inv_dct2Weight (n : ℕ) :
    (dct2Weight n)⁻¹ = Matrix.diagonal fun k ↦ (dct2Matrix n k ⟨0, Fin.pos k⟩)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_; rw [dct2Weight_def, Matrix.diagonal_mul_diagonal]
  ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs
  · exact mul_inv_cancel₀ (dct2Matrix_colZero_pos i).ne'
  · rfl

theorem isUnit_one_add_upperShiftMatrix (n : ℕ) : IsUnit (1 + upperShiftMatrix n) := by
  rw [upperShiftMatrix_eq_superdiagonalShift]
  simpa [neg_one_smul, sub_neg_eq_add] using
    TauCeti.isUnit_one_sub_smul_superdiagonalShift (A := ℝ) n (-1)

theorem isUnit_cTransformMatrix (n : ℕ) : IsUnit (cTransformMatrix n) := by
  rw [cTransformMatrix_def]
  have hw := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_dct2Weight n)
  exact ((IsUnit.mul ⟨⟨(dct2Weight n)⁻¹, dct2Weight n, Matrix.nonsing_inv_mul _ hw,
      Matrix.mul_nonsing_inv _ hw⟩, rfl⟩ (isUnit_dct2Matrix n)).mul
    (isUnit_one_add_upperShiftMatrix n))

/-- Entrywise cosine eigenvalue formula for `cTransformMatrix n`:
`1` in column `0`, and `2 * cos(π * l * r / n)` in column `r > 0`. -/
theorem cTransformMatrix_apply {n : ℕ} (l r : Fin n) :
    cTransformMatrix n l r =
      if (r : ℕ) = 0 then 1
      else 2 * Real.cos (Real.pi * ((l : ℕ) : ℝ) * ((r : ℕ) : ℝ) / (n : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos l).ne'
  rw [cTransformMatrix_def, inv_dct2Weight, Matrix.mul_assoc, Matrix.diagonal_mul,
    Matrix.mul_apply]
  have hcol0 : dct2Matrix n l ⟨0, Fin.pos l⟩ ≠ 0 := (dct2Matrix_colZero_pos l).ne'
  by_cases hr : (r : ℕ) = 0
  · rw [ite_eq_left_iff.2 fun h ↦ absurd hr h, Finset.sum_eq_single ⟨0, Fin.pos l⟩]
    · simp only [Matrix.add_apply, Matrix.one_apply, upperShiftMatrix_apply, Fin.ext_iff, hr,
        ↓reduceIte, show ¬ (0 : ℕ) = 0 + 1 by omega, add_zero, mul_one]
      exact inv_mul_cancel₀ hcol0
    · intro j _ hj; have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [Matrix.add_apply, upperShiftMatrix_apply, Fin.ext_iff, hr, hj0]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hr]
    have hr1 : 1 ≤ (r : ℕ) := Nat.pos_of_ne_zero hr
    let r' : Fin n := ⟨(r : ℕ) - 1, by omega⟩
    have hsum : ∑ j : Fin n, dct2Matrix n l j * (1 + upperShiftMatrix n) j r =
        dct2Matrix n l r + dct2Matrix n l r' := by
      have hterm (j : Fin n) : dct2Matrix n l j * (1 + upperShiftMatrix n) j r =
          (if j = r then dct2Matrix n l j else 0) + (if j = r' then dct2Matrix n l j else 0) := by
        have hj : ((r : ℕ) = (j : ℕ) + 1) ↔ j = r' := by rw [Fin.ext_iff]; dsimp [r']; omega
        simp only [Matrix.add_apply, Matrix.one_apply, upperShiftMatrix_apply, hj]
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]; simp
    set s : ℝ := Real.sqrt ((2 - if (l : ℕ) = 0 then (1 : ℝ) else 0) / (n : ℝ))
    have hs_pos : 0 < s := by dsimp [s]; split_ifs <;> exact Real.sqrt_pos.2 (by positivity)
    have hcos0_ne : Real.cos (Real.pi * ((l : ℕ) : ℝ) / (2 * (n : ℝ))) ≠ 0 := by
      have h0 := dct2Matrix_colZero_pos l; rw [dct2Matrix_apply] at h0
      simpa using (pos_of_mul_pos_right h0 hs_pos.le).ne'
    have hadd_cos :
        Real.cos (Real.pi * ((l : ℕ) : ℝ) * (2 * ((r : ℕ) : ℝ) + 1) / (2 * (n : ℝ))) +
          Real.cos (Real.pi * ((l : ℕ) : ℝ) * (2 * ((r' : ℕ) : ℝ) + 1) / (2 * (n : ℝ))) =
          2 * Real.cos (Real.pi * ((l : ℕ) : ℝ) * ((r : ℕ) : ℝ) / (n : ℝ)) *
            Real.cos (Real.pi * ((l : ℕ) : ℝ) / (2 * (n : ℝ))) := by
      have hr'_cast : ((r' : ℕ) : ℝ) = ((r : ℕ) : ℝ) - 1 := by simp [r', Nat.cast_sub hr1]
      rw [show Real.pi * ((l : ℕ) : ℝ) * (2 * ((r : ℕ) : ℝ) + 1) / (2 * (n : ℝ)) =
            Real.pi * ((l : ℕ) : ℝ) * ((r : ℕ) : ℝ) / (n : ℝ) +
              Real.pi * ((l : ℕ) : ℝ) / (2 * (n : ℝ)) by field_simp [hn_ne],
        show Real.pi * ((l : ℕ) : ℝ) * (2 * ((r' : ℕ) : ℝ) + 1) / (2 * (n : ℝ)) =
            Real.pi * ((l : ℕ) : ℝ) * ((r : ℕ) : ℝ) / (n : ℝ) -
              Real.pi * ((l : ℕ) : ℝ) / (2 * (n : ℝ)) by rw [hr'_cast]; field_simp [hn_ne]; ring,
        Real.cos_add, Real.cos_sub]; ring
    rw [hsum]; simp only [dct2Matrix_apply, Nat.cast_zero, mul_zero, zero_add, mul_one]
    rw [show Real.sqrt ((2 - if (l : ℕ) = 0 then (1 : ℝ) else 0) / (n : ℝ)) = s from rfl,
      ← mul_add, hadd_cos]; field_simp [hs_pos.ne', hcos0_ne]

/-- Every entry in column `0` of `cTransformMatrix n` equals `1`. -/
theorem cTransformMatrix_colZero {n : ℕ} [NeZero n] (k : Fin n) :
    cTransformMatrix n k 0 = 1 := by rw [cTransformMatrix_apply]; simp

/-- `cTransformMatrix n` maps `Pi.single 0 1` to the all-ones vector `1`. -/
theorem cTransformMatrix_mulVec_single_zero (n : ℕ) [NeZero n] :
    cTransformMatrix n *ᵥ Pi.single (0 : Fin n) 1 = 1 := by
  ext k; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
  · simp [cTransformMatrix_colZero]
  · intro r _ hr; simp [hr]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Explicit `3 × 3` C-transform matrix. -/
theorem cTransformMatrix_three :
    cTransformMatrix 3 = Matrix.of ![![1, 2, 2], ![1, 1, -1], ![1, -1, -1]] := by
  have hpi23 : Real.cos (Real.pi * 2 / 3) = -(1 / 2 : ℝ) := by
    rw [show Real.pi * 2 / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hpi43 : Real.cos (Real.pi * 2 * 2 / 3) = -(1 / 2 : ℝ) := by
    rw [show Real.pi * 2 * 2 / 3 = Real.pi / 3 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_three]
  ext l r; fin_cases l <;> fin_cases r <;>
    simp [cTransformMatrix_apply, Real.cos_pi_div_three, hpi23, hpi43]

/-- Explicit inverse of the `3 × 3` C-transform matrix. -/
theorem inv_cTransformMatrix_three :
    (cTransformMatrix 3)⁻¹ = (6 : ℝ)⁻¹ • Matrix.of ![![2, 0, 4], ![0, 3, -3], ![2, -3, 1]] := by
  refine Matrix.inv_eq_right_inv ?_; rw [cTransformMatrix_three]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

end DCT2

/-! ### 2. Face-Wise Product, `cMat`, `cTen`, and `cTransform` -/

section CMatAndTransform

/-- Face-wise matrix product `(faceProd A B)(:, :, k) = A(:, :, k) * B(:, :, k)`. -/
def faceProd {R : Type*} [NonUnitalNonAssocSemiring R] {n₁ n₂ l n₃ : ℕ}
    (A : Tensor3 R n₁ n₂ n₃) (B : Tensor3 R n₂ l n₃) : Tensor3 R n₁ l n₃ :=
  fun i j k ↦ (frontalSlice A k * frontalSlice B k) i j

theorem faceProd_def {R : Type*} [NonUnitalNonAssocSemiring R] {n₁ n₂ l n₃ : ℕ}
    (A : Tensor3 R n₁ n₂ n₃) (B : Tensor3 R n₂ l n₃) :
    faceProd A B = fun i j k ↦ (frontalSlice A k * frontalSlice B k) i j := by rfl

@[simp, grind =]
theorem faceProd_apply {R : Type*} [NonUnitalNonAssocSemiring R] {n₁ n₂ l n₃ : ℕ}
    (A : Tensor3 R n₁ n₂ n₃) (B : Tensor3 R n₂ l n₃) (i : Fin n₁) (j : Fin l) (k : Fin n₃) :
    faceProd A B i j k = ∑ m : Fin n₂, A i m k * B m j k := by
  change (frontalSlice A k * frontalSlice B k) i j = _
  simp [Matrix.mul_apply, frontalSlice_apply]

@[simp, grind =]
theorem frontalSlice_faceProd {R : Type*} [NonUnitalNonAssocSemiring R] {n₁ n₂ l n₃ : ℕ}
    (A : Tensor3 R n₁ n₂ n₃) (B : Tensor3 R n₂ l n₃) (k : Fin n₃) :
    frontalSlice (faceProd A B) k = frontalSlice A k * frontalSlice B k := by
  ext i j; simp [frontalSlice_apply, faceProd_apply, Matrix.mul_apply]

/-- Block Toeplitz-plus-Hankel unfolding matrix `cMat A` of size `(n₃ * n₁) × (n₃ * n₂)`. -/
def cMat {R : Type*} [AddCommMonoid R] {n₁ n₂ n₃ : ℕ} (A : Tensor3 R n₁ n₂ n₃) :
    Matrix (Fin n₃ × Fin n₁) (Fin n₃ × Fin n₂) R :=
  Matrix.of fun ⟨p, i⟩ ⟨q, j⟩ ↦
    A i j ⟨Int.natAbs ((p : ℤ) - (q : ℤ)), by omega⟩ +
      if h1 : (p : ℕ) + (q : ℕ) + 1 < n₃ then A i j ⟨(p : ℕ) + (q : ℕ) + 1, h1⟩
      else if _h2 : (p : ℕ) + (q : ℕ) + 1 = n₃ then 0
      else A i j ⟨2 * n₃ - (p : ℕ) - (q : ℕ) - 1, by omega⟩

theorem cMat_def {R : Type*} [AddCommMonoid R] {n₁ n₂ n₃ : ℕ} (A : Tensor3 R n₁ n₂ n₃) :
    cMat A = Matrix.of fun ⟨p, i⟩ ⟨q, j⟩ ↦
      A i j ⟨Int.natAbs ((p : ℤ) - (q : ℤ)), by omega⟩ +
        if h1 : (p : ℕ) + (q : ℕ) + 1 < n₃ then A i j ⟨(p : ℕ) + (q : ℕ) + 1, h1⟩
        else if _h2 : (p : ℕ) + (q : ℕ) + 1 = n₃ then 0
        else A i j ⟨2 * n₃ - (p : ℕ) - (q : ℕ) - 1, by omega⟩ := by rfl

@[simp, grind =]
theorem cMat_apply {R : Type*} [AddCommMonoid R] {n₁ n₂ n₃ : ℕ} (A : Tensor3 R n₁ n₂ n₃)
    (p : Fin n₃) (i : Fin n₁) (q : Fin n₃) (j : Fin n₂) :
    cMat A (p, i) (q, j) =
      A i j ⟨Int.natAbs ((p : ℤ) - (q : ℤ)), by omega⟩ +
        if h1 : (p : ℕ) + (q : ℕ) + 1 < n₃ then A i j ⟨(p : ℕ) + (q : ℕ) + 1, h1⟩
        else if _h2 : (p : ℕ) + (q : ℕ) + 1 = n₃ then 0
        else A i j ⟨2 * n₃ - (p : ℕ) - (q : ℕ) - 1, by omega⟩ := by rfl

@[simp]
theorem cMat_zero {R : Type*} [AddCommMonoid R] (n₁ n₂ n₃ : ℕ) :
    cMat (0 : Tensor3 R n₁ n₂ n₃) = 0 := by
  ext ⟨p, i⟩ ⟨q, j⟩; simp only [cMat_apply, Matrix.zero_apply, Pi.zero_apply]; split_ifs <;> simp

theorem cMat_add {R : Type*} [AddCommMonoid R] {n₁ n₂ n₃ : ℕ} (A B : Tensor3 R n₁ n₂ n₃) :
    cMat (A + B) = cMat A + cMat B := by
  ext ⟨p, i⟩ ⟨q, j⟩; simp only [cMat_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> abel

theorem cMat_smul {R S : Type*} [AddCommMonoid R] [DistribSMul S R] {n₁ n₂ n₃ : ℕ} (s : S)
    (A : Tensor3 R n₁ n₂ n₃) : cMat (s • A) = s • cMat A := by
  ext ⟨p, i⟩ ⟨q, j⟩; simp only [cMat_apply, Matrix.smul_apply, Pi.smul_apply]
  split_ifs <;> simp [smul_add]

/-- Alternating-sum left inverse `cTen` of `cMat`, extracting the third-order tensor from the
`0`-th block row of a matrix. -/
def cTen {R : Type*} [AddCommGroup R] {n₁ n₂ n₃ : ℕ}
    (B : Matrix (Fin n₃ × Fin n₁) (Fin n₃ × Fin n₂) R) : Tensor3 R n₁ n₂ n₃ :=
  fun (i : Fin n₁) (j : Fin n₂) (r : Fin n₃) ↦ ∑ k ∈ Finset.Ico (r : ℕ) n₃,
    if hk : k < n₃ then
      if (k - (r : ℕ)) % 2 = 0 then B (⟨0, Fin.pos r⟩, i) (⟨k, hk⟩, j)
      else -B (⟨0, Fin.pos r⟩, i) (⟨k, hk⟩, j)
    else 0

theorem cTen_def {R : Type*} [AddCommGroup R] {n₁ n₂ n₃ : ℕ}
    (B : Matrix (Fin n₃ × Fin n₁) (Fin n₃ × Fin n₂) R) :
    cTen B = fun (i : Fin n₁) (j : Fin n₂) (r : Fin n₃) ↦ ∑ k ∈ Finset.Ico (r : ℕ) n₃,
      if hk : k < n₃ then
        if (k - (r : ℕ)) % 2 = 0 then B (⟨0, Fin.pos r⟩, i) (⟨k, hk⟩, j)
        else -B (⟨0, Fin.pos r⟩, i) (⟨k, hk⟩, j)
      else 0 := by rfl

@[simp, grind =]
theorem cTen_apply {R : Type*} [AddCommGroup R] {n₁ n₂ n₃ : ℕ}
    (B : Matrix (Fin n₃ × Fin n₁) (Fin n₃ × Fin n₂) R) (i : Fin n₁) (j : Fin n₂) (r : Fin n₃) :
    cTen B i j r = ∑ k ∈ Finset.Ico (r : ℕ) n₃,
      if hk : k < n₃ then
        if (k - (r : ℕ)) % 2 = 0 then B (⟨0, Fin.pos r⟩, i) (⟨k, hk⟩, j)
        else -B (⟨0, Fin.pos r⟩, i) (⟨k, hk⟩, j)
      else 0 := by rfl

/-- Exact telescoping inversion `cTen (cMat A) = A` over any `AddCommGroup`. -/
@[simp] theorem cTen_cMat {R : Type*} [AddCommGroup R] {n₁ n₂ n₃ : ℕ} (A : Tensor3 R n₁ n₂ n₃) :
    cTen (cMat A) = A := by
  ext i j r; rw [cTen_apply]
  let f : ℕ → R := fun k ↦ if hk : k < n₃ then A i j ⟨k, hk⟩ else 0
  have hrow (k : ℕ) (hk : k < n₃) :
      cMat A (⟨0, Fin.pos r⟩, i) (⟨k, hk⟩, j) = f k + f (k + 1) := by
    simp only [cMat_apply, Nat.zero_add]
    rw [show (⟨Int.natAbs (((0 : ℕ) : ℤ) - (k : ℤ)), by omega⟩ : Fin n₃) = ⟨k, hk⟩ from
        Fin.ext (by dsimp; omega), show f k = A i j ⟨k, hk⟩ from by dsimp [f]; simp [hk]]
    congr 1; dsimp [f]
    by_cases hk1 : k + 1 < n₃
    · simp [hk1]
    · simp [show k + 1 = n₃ by omega]
  have hrec : ∀ d ≤ n₃, ∑ k ∈ Finset.Ico (n₃ - d) n₃,
      (if (k - (n₃ - d)) % 2 = 0 then f k + f (k + 1) else -(f k + f (k + 1))) = f (n₃ - d) := by
    intro d; induction d with
    | zero => intro _; simp [f]
    | succ d ih =>
      intro hd; have hsucc : n₃ - (d + 1) + 1 = n₃ - d := by omega
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : n₃ - (d + 1) < n₃)]
      simp only [Nat.sub_self, Nat.zero_mod, ↓reduceIte]
      have htail : ∑ k ∈ Finset.Ico (n₃ - (d + 1) + 1) n₃,
          (if (k - (n₃ - (d + 1))) % 2 = 0 then f k + f (k + 1) else -(f k + f (k + 1))) =
          -∑ k ∈ Finset.Ico (n₃ - d) n₃,
            (if (k - (n₃ - d)) % 2 = 0 then f k + f (k + 1) else -(f k + f (k + 1))) := by
        rw [hsucc, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_ge : n₃ - d ≤ k := (Finset.mem_Ico.1 hk).1
        have : (k - (n₃ - (d + 1))) % 2 = 0 ↔ (k - (n₃ - d)) % 2 ≠ 0 := by omega
        split_ifs <;> simp_all
      rw [htail, ih (by omega), hsucc]; abel
  have hfin := hrec (n₃ - (r : ℕ)) (Nat.sub_le _ _); rw [Nat.sub_sub_self r.isLt.le] at hfin
  trans f (r : ℕ)
  · rw [← hfin]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n₃ := (Finset.mem_Ico.1 hk).2; simp only [hk_lt, ↓reduceDIte, hrow k hk_lt]
  · dsimp [f]; simp [r.isLt]

/-- Mode-3 C-transform `cTransform A = mode3Prod A ((cTransformMatrix n₃).map RCLike.ofReal)`. -/
noncomputable def cTransform {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    (A : Tensor3 𝕜 n₁ n₂ n₃) : Tensor3 𝕜 n₁ n₂ n₃ :=
  mode3Prod A ((cTransformMatrix n₃).map RCLike.ofReal)

theorem cTransform_def {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ} (A : Tensor3 𝕜 n₁ n₂ n₃) :
    cTransform A = mode3Prod A ((cTransformMatrix n₃).map RCLike.ofReal) := by rfl

@[simp, grind =]
theorem cTransform_apply {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ} (A : Tensor3 𝕜 n₁ n₂ n₃)
    (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    cTransform A i j k = ∑ r : Fin n₃, RCLike.ofReal (cTransformMatrix n₃ k r) * A i j r := by
  rw [cTransform_def, mode3Prod_apply]; simp only [Matrix.map_apply]

/-- Inverse mode-3 C-transform
`cInvTransform A = mode3Prod A ((cTransformMatrix n₃)⁻¹.map RCLike.ofReal)`. -/
noncomputable def cInvTransform {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    (A : Tensor3 𝕜 n₁ n₂ n₃) : Tensor3 𝕜 n₁ n₂ n₃ :=
  mode3Prod A (((cTransformMatrix n₃)⁻¹).map RCLike.ofReal)

theorem cInvTransform_def {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ} (A : Tensor3 𝕜 n₁ n₂ n₃) :
    cInvTransform A = mode3Prod A (((cTransformMatrix n₃)⁻¹).map RCLike.ofReal) := by rfl

@[simp, grind =]
theorem cInvTransform_apply {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ} (A : Tensor3 𝕜 n₁ n₂ n₃)
    (i : Fin n₁) (j : Fin n₂) (r : Fin n₃) :
    cInvTransform A i j r =
      ∑ k : Fin n₃, RCLike.ofReal ((cTransformMatrix n₃)⁻¹ r k) * A i j k := by
  rw [cInvTransform_def, mode3Prod_apply]; simp only [Matrix.map_apply]

private lemma ofReal_map_mul {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin p) ℝ) :
    M.map (RCLike.ofReal (K := 𝕜)) * N.map (RCLike.ofReal (K := 𝕜)) =
      (M * N).map (RCLike.ofReal (K := 𝕜)) := by simp [Matrix.map_mul]

private lemma ofReal_map_one {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) ℝ).map (RCLike.ofReal (K := 𝕜)) = 1 := by
  ext i j; simp [Matrix.one_apply]

@[simp] theorem cInvTransform_cTransform {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    (A : Tensor3 𝕜 n₁ n₂ n₃) : cInvTransform (cTransform A) = A := by
  rw [cInvTransform_def, cTransform_def, mode3Prod_mode3Prod, ofReal_map_mul,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_cTransformMatrix n₃)),
    ofReal_map_one, mode3Prod_one]

@[simp] theorem cTransform_cInvTransform {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    (A : Tensor3 𝕜 n₁ n₂ n₃) : cTransform (cInvTransform A) = A := by
  rw [cTransform_def, cInvTransform_def, mode3Prod_mode3Prod, ofReal_map_mul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_cTransformMatrix n₃)),
    ofReal_map_one, mode3Prod_one]

theorem cTransform_injective {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ} :
    Function.Injective (cTransform (𝕜 := 𝕜) (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) :=
  Function.LeftInverse.injective cInvTransform_cTransform

@[simp] theorem cTransform_zero {𝕜 : Type*} [RCLike 𝕜] (n₁ n₂ n₃ : ℕ) :
    cTransform (0 : Tensor3 𝕜 n₁ n₂ n₃) = 0 := by ext i j k; simp [cTransform_apply]

theorem cTransform_add {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ} (A B : Tensor3 𝕜 n₁ n₂ n₃) :
    cTransform (A + B) = cTransform A + cTransform B :=
  by ext i j k; simp [cTransform_apply, mul_add, Finset.sum_add_distrib]

theorem cTransform_neg {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ} (A : Tensor3 𝕜 n₁ n₂ n₃) :
    cTransform (-A) = -cTransform A :=
  by ext i j k; simp [cTransform_apply, Finset.sum_neg_distrib]

theorem cTransform_sub {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ} (A B : Tensor3 𝕜 n₁ n₂ n₃) :
    cTransform (A - B) = cTransform A - cTransform B :=
  by ext i j k; simp [cTransform_apply, mul_sub, Finset.sum_sub_distrib]

theorem cTransform_smul {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ} (c : 𝕜) (A : Tensor3 𝕜 n₁ n₂ n₃) :
    cTransform (c • A) = c • cTransform A :=
  by ext i j k; simp [cTransform_apply, Finset.mul_sum, mul_left_comm]

@[simp] theorem cInvTransform_zero {𝕜 : Type*} [RCLike 𝕜] (n₁ n₂ n₃ : ℕ) :
    cInvTransform (0 : Tensor3 𝕜 n₁ n₂ n₃) = 0 := by ext i j r; simp [cInvTransform_apply]

theorem cInvTransform_add {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ} (A B : Tensor3 𝕜 n₁ n₂ n₃) :
    cInvTransform (A + B) = cInvTransform A + cInvTransform B :=
  by ext i j r; simp [cInvTransform_apply, mul_add, Finset.sum_add_distrib]

theorem cInvTransform_neg {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ} (A : Tensor3 𝕜 n₁ n₂ n₃) :
    cInvTransform (-A) = -cInvTransform A :=
  by ext i j r; simp [cInvTransform_apply, Finset.sum_neg_distrib]

theorem cInvTransform_sub {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ} (A B : Tensor3 𝕜 n₁ n₂ n₃) :
    cInvTransform (A - B) = cInvTransform A - cInvTransform B :=
  by ext i j r; simp [cInvTransform_apply, mul_sub, Finset.sum_sub_distrib]

theorem cInvTransform_smul {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ} (c : 𝕜)
    (A : Tensor3 𝕜 n₁ n₂ n₃) : cInvTransform (c • A) = c • cInvTransform A :=
  by ext i j r; simp [cInvTransform_apply, Finset.mul_sum, mul_left_comm]

/-- The mode-3 C-transform as a `𝕜`-linear automorphism of `Tensor3 𝕜 n₁ n₂ n₃`. -/
noncomputable def cTransformLinearEquiv (𝕜 : Type*) [RCLike 𝕜] (n₁ n₂ n₃ : ℕ) :
    Tensor3 𝕜 n₁ n₂ n₃ ≃ₗ[𝕜] Tensor3 𝕜 n₁ n₂ n₃ where
  toFun := cTransform; invFun := cInvTransform
  left_inv := cInvTransform_cTransform; right_inv := cTransform_cInvTransform
  map_add' := cTransform_add; map_smul' := cTransform_smul

@[simp] theorem cTransformLinearEquiv_apply {𝕜 : Type*} [RCLike 𝕜] (n₁ n₂ n₃ : ℕ)
    (A : Tensor3 𝕜 n₁ n₂ n₃) : cTransformLinearEquiv 𝕜 n₁ n₂ n₃ A = cTransform A := by rfl

@[simp] theorem cTransformLinearEquiv_symm_apply {𝕜 : Type*} [RCLike 𝕜] (n₁ n₂ n₃ : ℕ)
    (A : Tensor3 𝕜 n₁ n₂ n₃) :
    (cTransformLinearEquiv 𝕜 n₁ n₂ n₃).symm A = cInvTransform A := by rfl

end CMatAndTransform

/-! ### 3. Kronecker DCT-II Block-Diagonalization of `cMat` -/

section KroneckerBlockDiag

private def cKernelMatrix (n : ℕ) (r : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun p q ↦
    (if Int.natAbs ((p : ℤ) - (q : ℤ)) = (r : ℕ) then 1 else 0) +
      if (p : ℕ) + (q : ℕ) + 1 < n then (if (p : ℕ) + (q : ℕ) + 1 = (r : ℕ) then 1 else 0)
      else if (p : ℕ) + (q : ℕ) + 1 = n then 0
      else if 2 * n - (p : ℕ) - (q : ℕ) - 1 = (r : ℕ) then 1 else 0

private lemma sum_ite_val_eq {M : Type*} [AddCommMonoid M] {n m : ℕ} (hm : m < n)
    (f : Fin n → M) : ∑ r : Fin n, (if m = (r : ℕ) then f r else 0) = f ⟨m, hm⟩ := by
  rw [Finset.sum_eq_single ⟨m, hm⟩]
  · simp
  · intro r _ hr; simp [show m ≠ (r : ℕ) from fun h ↦ hr (Fin.ext h.symm)]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma sum_fin_ite_eq {n : ℕ} (P : ℕ → Prop) [DecidablePred P] (m : ℕ)
    (hm : m < n) (hiff : ∀ q : Fin n, P (q : ℕ) ↔ (q : ℕ) = m) (v : ℕ → ℝ) :
    ∑ q : Fin n, (if P (q : ℕ) then (1 : ℝ) else 0) * v (q : ℕ) = v m := by
  rw [Finset.sum_eq_single ⟨m, hm⟩]
  · simp [(hiff ⟨m, hm⟩).2 rfl]
  · intro q _ hq; simp [show ¬ P (q : ℕ) from fun hp ↦ hq (Fin.ext ((hiff q).1 hp))]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma sum_two_ite_eq {n : ℕ} (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (v : ℕ → ℝ) (m : ℕ) (hm : m < n) (hp : ∀ q : Fin n, P (q : ℕ) ↔ (q : ℕ) = m)
    (hq : ∀ q : Fin n, ¬ Q (q : ℕ)) :
    ∑ q : Fin n, ((if P (q : ℕ) then (1 : ℝ) else 0) +
      (if Q (q : ℕ) then 1 else 0)) * v (q : ℕ) = v m := by
  simp_rw [add_mul, Finset.sum_add_distrib, sum_fin_ite_eq P m hm hp v]
  rw [Finset.sum_eq_zero fun q _ ↦ by simp [hq q], add_zero]

private lemma cMat_apply_eq_sum_cKernelMatrix {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    (A : Tensor3 𝕜 n₁ n₂ n₃) (p : Fin n₃) (i : Fin n₁) (q : Fin n₃) (j : Fin n₂) :
    cMat A (p, i) (q, j) =
      ∑ r : Fin n₃, RCLike.ofReal (cKernelMatrix n₃ r p q) * A i j r := by
  rw [cMat_apply]
  have hterm (r : Fin n₃) : RCLike.ofReal (K := 𝕜) (cKernelMatrix n₃ r p q) * A i j r =
      (if Int.natAbs ((p : ℤ) - (q : ℤ)) = (r : ℕ) then A i j r else 0) +
        if (p : ℕ) + (q : ℕ) + 1 < n₃ then
          (if (p : ℕ) + (q : ℕ) + 1 = (r : ℕ) then A i j r else 0)
        else if (p : ℕ) + (q : ℕ) + 1 = n₃ then 0
        else if 2 * n₃ - (p : ℕ) - (q : ℕ) - 1 = (r : ℕ) then A i j r else 0 := by
    dsimp [cKernelMatrix]; simp only [map_add]; split_ifs <;> simp [add_mul]
  simp_rw [hterm, Finset.sum_add_distrib]; congr 1
  · exact (sum_ite_val_eq (m := Int.natAbs ((p : ℤ) - (q : ℤ))) (by omega) (A i j)).symm
  · split_ifs with h1 _h2
    · exact (sum_ite_val_eq (m := (p : ℕ) + (q : ℕ) + 1) h1 (A i j)).symm
    · simp
    · exact (sum_ite_val_eq (m := 2 * n₃ - (p : ℕ) - (q : ℕ) - 1) (by omega) (A i j)).symm

private lemma cKernelMatrix_mulVec_dct2 {n : ℕ} (l r p : Fin n) :
    ∑ q : Fin n, cKernelMatrix n r p q * dct2Matrix n l q =
      cTransformMatrix n l r * dct2Matrix n l p := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos l).ne'
  by_cases hr0 : (r : ℕ) = 0
  · rw [cTransformMatrix_apply, ite_eq_left_iff.2 fun h ↦ absurd hr0 h, one_mul,
      Finset.sum_eq_single p]
    · rw [show cKernelMatrix n r p p = 1 from by
        dsimp [cKernelMatrix]; split_ifs <;> first | omega | simp, one_mul]
    · intro q _ hqp; have := p.isLt; have := q.isLt
      rw [show cKernelMatrix n r p q = 0 from by
        dsimp [cKernelMatrix]
        rw [ite_eq_right_iff.2 fun h ↦ absurd h fun h' ↦ hqp (Fin.ext (by omega)), zero_add]
        split_ifs <;> first | omega | rfl, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [cTransformMatrix_apply, ite_eq_right_iff.2 fun h ↦ absurd h hr0]
    have hr1 : 1 ≤ (r : ℕ) := Nat.pos_of_ne_zero hr0
    have hrn : (r : ℕ) < n := r.isLt; have hp := p.isLt
    set s : ℝ := Real.sqrt ((2 - if (l : ℕ) = 0 then (1 : ℝ) else 0) / (n : ℝ))
    let vext (m : ℤ) := Real.cos (Real.pi * ((l : ℕ) : ℝ) * (2 * (m : ℝ) + 1) / (2 * (n : ℝ)))
    have hv_neg (m : ℤ) : vext (-1 - m) = vext m := by
      dsimp [vext]; rw [← Real.cos_neg]; congr 1; push_cast; ring
    have hv_refl (m : ℤ) : vext (2 * (n : ℤ) - 1 - m) = vext m := by
      dsimp [vext]; rw [show Real.pi * ((l : ℕ) : ℝ) * (2 * ((2 * (n : ℤ) - 1 - m : ℤ) : ℝ) + 1) /
          (2 * (n : ℝ)) = ((2 * (l : ℕ) : ℕ) : ℝ) * Real.pi -
            Real.pi * ((l : ℕ) : ℝ) * (2 * (m : ℝ) + 1) / (2 * (n : ℝ)) by
          push_cast; field_simp [hn_ne]; ring, Real.cos_nat_mul_pi_sub]; simp [pow_mul]
    have hsplit (q : Fin n) : cKernelMatrix n r p q =
        ((if (q : ℕ) = (p : ℕ) + (r : ℕ) then (1 : ℝ) else 0) +
          (if (p : ℕ) + (q : ℕ) + 1 = 2 * n - (r : ℕ) then 1 else 0)) +
        ((if (q : ℕ) + (r : ℕ) = (p : ℕ) then (1 : ℝ) else 0) +
          (if (p : ℕ) + (q : ℕ) + 1 = (r : ℕ) then 1 else 0)) := by
      dsimp [cKernelMatrix]; have hq := q.isLt; split_ifs <;> first | omega | norm_num
    have hplus : ∑ q : Fin n, ((if (q : ℕ) = (p : ℕ) + (r : ℕ) then (1 : ℝ) else 0) +
          (if (p : ℕ) + (q : ℕ) + 1 = 2 * n - (r : ℕ) then 1 else 0)) * vext (q : ℕ) =
        vext ((p : ℤ) + (r : ℤ)) := by
      by_cases hpr : (p : ℕ) + (r : ℕ) < n
      · rw [sum_two_ite_eq (fun m ↦ m = (p : ℕ) + (r : ℕ))
            (fun m ↦ (p : ℕ) + m + 1 = 2 * n - (r : ℕ)) (fun m ↦ vext m) ((p : ℕ) + (r : ℕ))
            hpr (fun _ ↦ Iff.rfl) (fun q ↦ by have := q.isLt; omega)]; push_cast; rfl
      · conv_lhs => enter [2, q, 1]; rw [add_comm]
        rw [sum_two_ite_eq (fun m ↦ (p : ℕ) + m + 1 = 2 * n - (r : ℕ))
            (fun m ↦ m = (p : ℕ) + (r : ℕ)) (fun m ↦ vext m) (2 * n - (p : ℕ) - (r : ℕ) - 1)
            (by omega) (fun _ ↦ by omega) (fun q ↦ by have := q.isLt; omega),
          show ((2 * n - (p : ℕ) - (r : ℕ) - 1 : ℕ) : ℤ) =
            2 * (n : ℤ) - 1 - ((p : ℤ) + (r : ℤ)) by omega, hv_refl]
    have hminus : ∑ q : Fin n, ((if (q : ℕ) + (r : ℕ) = (p : ℕ) then (1 : ℝ) else 0) +
          (if (p : ℕ) + (q : ℕ) + 1 = (r : ℕ) then 1 else 0)) * vext (q : ℕ) =
        vext ((p : ℤ) - (r : ℤ)) := by
      by_cases hrp : (r : ℕ) ≤ (p : ℕ)
      · rw [sum_two_ite_eq (fun m ↦ m + (r : ℕ) = (p : ℕ)) (fun m ↦ (p : ℕ) + m + 1 = (r : ℕ))
            (fun m ↦ vext m) ((p : ℕ) - (r : ℕ)) (by omega) (fun _ ↦ by omega) (fun _ ↦ by omega),
          show (((p : ℕ) - (r : ℕ) : ℕ) : ℤ) = (p : ℤ) - (r : ℤ) by omega]
      · conv_lhs => enter [2, q, 1]; rw [add_comm]
        rw [sum_two_ite_eq (fun m ↦ (p : ℕ) + m + 1 = (r : ℕ)) (fun m ↦ m + (r : ℕ) = (p : ℕ))
            (fun m ↦ vext m) ((r : ℕ) - (p : ℕ) - 1) (by omega) (fun _ ↦ by omega)
            (fun _ ↦ by omega),
          show (((r : ℕ) - (p : ℕ) - 1 : ℕ) : ℤ) = -1 - ((p : ℤ) - (r : ℤ)) by omega, hv_neg]
    have hsum_v : ∑ q : Fin n, cKernelMatrix n r p q * vext (q : ℕ) =
        2 * Real.cos (Real.pi * ((l : ℕ) : ℝ) * ((r : ℕ) : ℝ) / (n : ℝ)) * vext (p : ℕ) := by
      rw [show ∑ q : Fin n, cKernelMatrix n r p q * vext (q : ℕ) =
          vext ((p : ℤ) + (r : ℤ)) + vext ((p : ℤ) - (r : ℤ)) by
        rw [← hplus, ← hminus, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [hsplit, add_mul]]; dsimp [vext]
      rw [show Real.pi * ((l : ℕ) : ℝ) * (2 * (((p : ℤ) + (r : ℤ) : ℤ) : ℝ) + 1) / (2 * (n : ℝ)) =
            Real.pi * ((l : ℕ) : ℝ) * (2 * ((p : ℕ) : ℝ) + 1) / (2 * (n : ℝ)) +
              Real.pi * ((l : ℕ) : ℝ) * ((r : ℕ) : ℝ) / (n : ℝ) by
            push_cast; field_simp [hn_ne]; ring,
        show Real.pi * ((l : ℕ) : ℝ) * (2 * (((p : ℤ) - (r : ℤ) : ℤ) : ℝ) + 1) / (2 * (n : ℝ)) =
            Real.pi * ((l : ℕ) : ℝ) * (2 * ((p : ℕ) : ℝ) + 1) / (2 * (n : ℝ)) -
              Real.pi * ((l : ℕ) : ℝ) * ((r : ℕ) : ℝ) / (n : ℝ) by
            push_cast; field_simp [hn_ne]; ring, Real.cos_add, Real.cos_sub]; push_cast; ring
    calc ∑ q : Fin n, cKernelMatrix n r p q * dct2Matrix n l q
        = s * ∑ q : Fin n, cKernelMatrix n r p q * vext (q : ℕ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [dct2Matrix_apply]; dsimp [s, vext]; push_cast; ring
      _ = 2 * Real.cos (Real.pi * ((l : ℕ) : ℝ) * ((r : ℕ) : ℝ) / (n : ℝ)) *
            dct2Matrix n l p := by
          rw [hsum_v, dct2Matrix_apply]; dsimp [s, vext]; push_cast; ring

/-- **Kronecker DCT-II block-diagonalization of `cMat A`**:
`(C_{n₃} ⊗ I_{n₁}) * cMat A * (C_{n₃}ᵀ ⊗ I_{n₂}) =
blockDiagRect (fun k ↦ frontalSlice (cTransform A) k)`. -/
theorem dct2Matrix_kronecker_one_mul_cMat_mul_transpose {𝕜 : Type*} [RCLike 𝕜]
    {n₁ n₂ n₃ : ℕ} (A : Tensor3 𝕜 n₁ n₂ n₃) :
    ((dct2Matrix n₃).map (RCLike.ofReal (K := 𝕜)) ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) 𝕜)) *
        cMat A *
        (((dct2Matrix n₃)ᵀ).map (RCLike.ofReal (K := 𝕜)) ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) 𝕜)) =
      Matrix.blockDiagRect (fun k ↦ frontalSlice (cTransform A) k) := by
  ext ⟨l, i⟩ ⟨m, j⟩; rw [Matrix.mul_kronecker_one_apply, Matrix.blockDiagRect_apply]
  simp_rw [Matrix.kronecker_one_mul_apply, cMat_apply_eq_sum_cKernelMatrix]
  have hrearr :
      ∑ q : Fin n₃, (∑ p : Fin n₃, (dct2Matrix n₃).map (RCLike.ofReal (K := 𝕜)) l p *
            ∑ r : Fin n₃, RCLike.ofReal (cKernelMatrix n₃ r p q) * A i j r) *
          ((dct2Matrix n₃)ᵀ).map (RCLike.ofReal (K := 𝕜)) q m =
        ∑ r : Fin n₃, A i j r * ∑ p : Fin n₃, RCLike.ofReal (K := 𝕜) (dct2Matrix n₃ l p) *
            RCLike.ofReal (∑ q : Fin n₃, cKernelMatrix n₃ r p q * dct2Matrix n₃ m q) := by
    simp only [Matrix.map_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => enter [2, q]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [map_sum, map_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hinner (r : Fin n₃) :
      ∑ p : Fin n₃, RCLike.ofReal (K := 𝕜) (dct2Matrix n₃ l p) *
          RCLike.ofReal (∑ q : Fin n₃, cKernelMatrix n₃ r p q * dct2Matrix n₃ m q) =
        RCLike.ofReal (cTransformMatrix n₃ m r) * if l = m then 1 else 0 := by
    have hdiag : ∑ p : Fin n₃, dct2Matrix n₃ l p * (cTransformMatrix n₃ m r * dct2Matrix n₃ m p) =
        cTransformMatrix n₃ m r * if l = m then 1 else 0 := by
      rw [← show (dct2Matrix n₃ * (dct2Matrix n₃)ᵀ) l m = if l = m then 1 else 0 from by
          rw [dct2Matrix_mul_transpose_self, Matrix.one_apply], Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [Matrix.transpose_apply]; ring
    simp_rw [cKernelMatrix_mulVec_dct2]
    rw [show (∑ p : Fin n₃, RCLike.ofReal (K := 𝕜) (dct2Matrix n₃ l p) *
          RCLike.ofReal (cTransformMatrix n₃ m r * dct2Matrix n₃ m p)) =
        RCLike.ofReal (K := 𝕜) (∑ p : Fin n₃,
          dct2Matrix n₃ l p * (cTransformMatrix n₃ m r * dct2Matrix n₃ m p)) by
        simp [map_sum, map_mul], hdiag]; split_ifs <;> simp
  rw [hrearr]; simp_rw [hinner]
  by_cases hlm : l = m
  · subst hlm; simp only [↓reduceIte, mul_one, frontalSlice_apply, cTransform_apply]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  · simp [hlm]

private lemma kronecker_transpose_dct2_mul_dct2 {𝕜 : Type*} [RCLike 𝕜] (n₃ m : ℕ) :
    (((dct2Matrix n₃)ᵀ).map (RCLike.ofReal (K := 𝕜)) ⊗ₖ (1 : Matrix (Fin m) (Fin m) 𝕜)) *
      ((dct2Matrix n₃).map (RCLike.ofReal (K := 𝕜)) ⊗ₖ (1 : Matrix (Fin m) (Fin m) 𝕜)) = 1 := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ofReal_map_mul,
    dct2Matrix_transpose_mul_self, ofReal_map_one, Matrix.one_kronecker_one]

private lemma kronecker_dct2_mul_transpose_dct2 {𝕜 : Type*} [RCLike 𝕜] (n₃ m : ℕ) :
    ((dct2Matrix n₃).map (RCLike.ofReal (K := 𝕜)) ⊗ₖ (1 : Matrix (Fin m) (Fin m) 𝕜)) *
      (((dct2Matrix n₃)ᵀ).map (RCLike.ofReal (K := 𝕜)) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) 𝕜)) = 1 := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ofReal_map_mul,
    dct2Matrix_mul_transpose_self, ofReal_map_one, Matrix.one_kronecker_one]

/-- Inverse Kronecker DCT-II factorization of `cMat A`. -/
theorem cMat_eq_transpose_dct2Matrix_kronecker_mul_blockDiagRect {𝕜 : Type*} [RCLike 𝕜]
    {n₁ n₂ n₃ : ℕ} (A : Tensor3 𝕜 n₁ n₂ n₃) :
    cMat A =
      (((dct2Matrix n₃)ᵀ).map (RCLike.ofReal (K := 𝕜)) ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) 𝕜)) *
        Matrix.blockDiagRect (fun k ↦ frontalSlice (cTransform A) k) *
        ((dct2Matrix n₃).map (RCLike.ofReal (K := 𝕜)) ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) 𝕜)) := by
  rw [← dct2Matrix_kronecker_one_mul_cMat_mul_transpose A]; simp only [Matrix.mul_assoc]
  rw [kronecker_transpose_dct2_mul_dct2 n₃ n₂, Matrix.mul_one, ← Matrix.mul_assoc,
    kronecker_transpose_dct2_mul_dct2 n₃ n₁, Matrix.one_mul]

end KroneckerBlockDiag

/-! ### 4. C-Product Algebra, Invertibility, Unitarity, and Block Tensors -/

section CProductAlgebra

/-- Third-order C-product `A *ᶜ B = cTen (cMat A * cMat B)` over `[RCLike 𝕜]`. -/
noncomputable def cProd {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ l n₃ : ℕ}
    (A : Tensor3 𝕜 n₁ n₂ n₃) (B : Tensor3 𝕜 n₂ l n₃) : Tensor3 𝕜 n₁ l n₃ :=
  cTen (cMat A * cMat B)

theorem cProd_def {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ l n₃ : ℕ}
    (A : Tensor3 𝕜 n₁ n₂ n₃) (B : Tensor3 𝕜 n₂ l n₃) :
    cProd A B = cTen (cMat A * cMat B) := by rfl

private lemma cMat_mul_cMat_eq_cMat_cInvTransform {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ l n₃ : ℕ}
    (A : Tensor3 𝕜 n₁ n₂ n₃) (B : Tensor3 𝕜 n₂ l n₃) :
    cMat A * cMat B = cMat (cInvTransform (faceProd (cTransform A) (cTransform B))) := by
  rw [cMat_eq_transpose_dct2Matrix_kronecker_mul_blockDiagRect A,
    cMat_eq_transpose_dct2Matrix_kronecker_mul_blockDiagRect B]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((dct2Matrix n₃).map _ ⊗ₖ _), kronecker_dct2_mul_transpose_dct2 n₃ n₂,
    Matrix.one_mul, ← Matrix.mul_assoc (Matrix.blockDiagRect _), Matrix.blockDiagRect_mul,
    show (fun k ↦ frontalSlice (cTransform A) k * frontalSlice (cTransform B) k) =
        fun k ↦ frontalSlice (cTransform (cInvTransform
          (faceProd (cTransform A) (cTransform B)))) k by
      funext k; rw [cTransform_cInvTransform, frontalSlice_faceProd],
    ← Matrix.mul_assoc, ← cMat_eq_transpose_dct2Matrix_kronecker_mul_blockDiagRect]

/-- `cProd A B` equals the inverse C-transform of the face-wise product of `cTransform A` and
`cTransform B`. -/
theorem cProd_eq_cInvTransform_faceProd {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ l n₃ : ℕ}
    (A : Tensor3 𝕜 n₁ n₂ n₃) (B : Tensor3 𝕜 n₂ l n₃) :
    cProd A B = cInvTransform (faceProd (cTransform A) (cTransform B)) :=
  by rw [cProd_def, cMat_mul_cMat_eq_cMat_cInvTransform, cTen_cMat]

/-- `cMat` is multiplicative with respect to `cProd`. -/
theorem cMat_cProd {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ l n₃ : ℕ}
    (A : Tensor3 𝕜 n₁ n₂ n₃) (B : Tensor3 𝕜 n₂ l n₃) :
    cMat (cProd A B) = cMat A * cMat B :=
  by rw [cProd_eq_cInvTransform_faceProd, cMat_mul_cMat_eq_cMat_cInvTransform]

/-- The C-transform maps the C-product to slicewise matrix multiplication. -/
@[simp] theorem frontalSlice_cTransform_cProd {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ l n₃ : ℕ}
    (A : Tensor3 𝕜 n₁ n₂ n₃) (B : Tensor3 𝕜 n₂ l n₃) (k : Fin n₃) :
    frontalSlice (cTransform (cProd A B)) k =
      frontalSlice (cTransform A) k * frontalSlice (cTransform B) k := by
  rw [cProd_eq_cInvTransform_faceProd, cTransform_cInvTransform, frontalSlice_faceProd]

private lemma eq_of_forall_frontalSlice_cTransform_eq {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    {A B : Tensor3 𝕜 n₁ n₂ n₃}
    (h : ∀ k : Fin n₃, frontalSlice (cTransform A) k = frontalSlice (cTransform B) k) :
    A = B := by
  apply cTransform_injective; ext i j k
  simpa [frontalSlice_apply] using congrFun (congrFun (h k) i) j

private lemma frontalSlice_cTransform_add {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    (A B : Tensor3 𝕜 n₁ n₂ n₃) (k : Fin n₃) :
    frontalSlice (cTransform (A + B)) k =
      frontalSlice (cTransform A) k + frontalSlice (cTransform B) k :=
  by ext i j; rw [frontalSlice_apply, cTransform_add]; rfl

private lemma frontalSlice_cTransform_smul {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    (c : 𝕜) (A : Tensor3 𝕜 n₁ n₂ n₃) (k : Fin n₃) :
    frontalSlice (cTransform (c • A)) k = c • frontalSlice (cTransform A) k :=
  by ext i j; rw [frontalSlice_apply, cTransform_smul]; rfl

private lemma frontalSlice_zero_eq {R : Type*} [Zero R] {n₁ n₂ n₃ : ℕ} (k : Fin n₃) :
    frontalSlice (0 : Tensor3 R n₁ n₂ n₃) k = 0 := by ext i j; rfl

private lemma tEye_val {R : Type*} [Zero R] [One R] {m n₃ : ℕ} (i j : Fin m) (k : Fin n₃) :
    (tEye R m : Tensor3 R m m n₃) i j k = if i = j ∧ (k : ℕ) = 0 then 1 else 0 := rfl

theorem cProd_assoc {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃' m n₃ : ℕ}
    (A : Tensor3 𝕜 n₁ n₂ n₃) (B : Tensor3 𝕜 n₂ n₃' n₃) (C : Tensor3 𝕜 n₃' m n₃) :
    cProd (cProd A B) C = cProd A (cProd B C) :=
  eq_of_forall_frontalSlice_cTransform_eq fun k ↦ by simp [Matrix.mul_assoc]

theorem cProd_add {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ l n₃ : ℕ}
    (A : Tensor3 𝕜 n₁ n₂ n₃) (B C : Tensor3 𝕜 n₂ l n₃) :
    cProd A (B + C) = cProd A B + cProd A C :=
  eq_of_forall_frontalSlice_cTransform_eq fun k ↦ by
    simp [frontalSlice_cTransform_add, Matrix.mul_add]

theorem add_cProd {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ l n₃ : ℕ}
    (A B : Tensor3 𝕜 n₁ n₂ n₃) (C : Tensor3 𝕜 n₂ l n₃) :
    cProd (A + B) C = cProd A C + cProd B C :=
  eq_of_forall_frontalSlice_cTransform_eq fun k ↦ by
    simp [frontalSlice_cTransform_add, Matrix.add_mul]

theorem smul_cProd {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ l n₃ : ℕ}
    (c : 𝕜) (A : Tensor3 𝕜 n₁ n₂ n₃) (B : Tensor3 𝕜 n₂ l n₃) :
    cProd (c • A) B = c • cProd A B :=
  eq_of_forall_frontalSlice_cTransform_eq fun k ↦ by
    simp [frontalSlice_cTransform_smul, Matrix.smul_mul]

theorem cProd_smul {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ l n₃ : ℕ}
    (c : 𝕜) (A : Tensor3 𝕜 n₁ n₂ n₃) (B : Tensor3 𝕜 n₂ l n₃) :
    cProd A (c • B) = c • cProd A B :=
  eq_of_forall_frontalSlice_cTransform_eq fun k ↦ by
    simp [frontalSlice_cTransform_smul, Matrix.mul_smul]

@[simp] theorem cProd_zero {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ l n₃ : ℕ} (A : Tensor3 𝕜 n₁ n₂ n₃) :
    cProd A (0 : Tensor3 𝕜 n₂ l n₃) = 0 :=
  eq_of_forall_frontalSlice_cTransform_eq fun k ↦ by simp [frontalSlice_zero_eq]

@[simp] theorem zero_cProd {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ l n₃ : ℕ} (B : Tensor3 𝕜 n₂ l n₃) :
    cProd (0 : Tensor3 𝕜 n₁ n₂ n₃) B = 0 :=
  eq_of_forall_frontalSlice_cTransform_eq fun k ↦ by simp [frontalSlice_zero_eq]

theorem cTransform_tEye (𝕜 : Type*) [RCLike 𝕜] (n n₃ : ℕ) :
    cTransform (tEye 𝕜 n : Tensor3 𝕜 n n n₃) = fun i j _ ↦ if i = j then 1 else 0 := by
  ext i j k; have : NeZero n₃ := ⟨(Fin.pos k).ne'⟩
  rw [cTransform_apply, Finset.sum_eq_single 0]
  · simp [cTransformMatrix_colZero, tEye_val]
  · intro r _ hr; simp [tEye_val, show (r : ℕ) ≠ 0 from fun h ↦ hr (Fin.ext h)]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

@[simp]
theorem frontalSlice_cTransform_tEye (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) {n₃ : ℕ} (k : Fin n₃) :
    frontalSlice (cTransform (tEye 𝕜 n : Tensor3 𝕜 n n n₃)) k = 1 :=
  by ext i j; rw [frontalSlice_apply, cTransform_tEye, Matrix.one_apply]

private lemma frontalSlice_cTransform_cProd_eq_one {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    {A : Tensor3 𝕜 n₁ n₂ n₃} {B : Tensor3 𝕜 n₂ n₁ n₃} (h : cProd A B = tEye 𝕜 n₁) (k : Fin n₃) :
    frontalSlice (cTransform A) k * frontalSlice (cTransform B) k = 1 := by
  simpa [frontalSlice_cTransform_cProd] using congrArg (fun X ↦ frontalSlice (cTransform X) k) h

theorem cInvTransform_const_one_eq_tEye (𝕜 : Type*) [RCLike 𝕜] (n n₃ : ℕ) :
    cInvTransform (fun (i j : Fin n) (_ : Fin n₃) ↦ if i = j then (1 : 𝕜) else 0) = tEye 𝕜 n :=
  by rw [← cTransform_tEye 𝕜 n n₃, cInvTransform_cTransform]

@[simp] theorem tEye_cProd {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ} (A : Tensor3 𝕜 n₁ n₂ n₃) :
    cProd (tEye 𝕜 n₁) A = A := eq_of_forall_frontalSlice_cTransform_eq fun k ↦ by simp

@[simp] theorem cProd_tEye {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ} (A : Tensor3 𝕜 n₁ n₂ n₃) :
    cProd A (tEye 𝕜 n₂) = A := eq_of_forall_frontalSlice_cTransform_eq fun k ↦ by simp

theorem cMat_tEye {R : Type*} [AddCommMonoid R] [One R] (n n₃ : ℕ) :
    cMat (tEye R n : Tensor3 R n n n₃) = 1 := by
  ext ⟨p, i⟩ ⟨q, j⟩; simp only [cMat_apply, Matrix.one_apply, Prod.mk.injEq]
  have hp := p.isLt; have hq := q.isLt
  rw [show (if hlt : (p : ℕ) + (q : ℕ) + 1 < n₃ then (tEye R n : Tensor3 R n n n₃) i j ⟨_, hlt⟩
      else if _h2 : (p : ℕ) + (q : ℕ) + 1 = n₃ then 0
      else (tEye R n : Tensor3 R n n n₃) i j ⟨2 * n₃ - (p : ℕ) - (q : ℕ) - 1, by omega⟩) = 0
      from by split_ifs <;> simp [tEye_val, show 2 * n₃ - (p : ℕ) - (q : ℕ) - 1 ≠ 0 by omega],
    add_zero]
  simp [tEye_val, show Int.natAbs ((p : ℤ) - (q : ℤ)) = 0 ↔ p = q by rw [Fin.ext_iff]; omega,
    and_comm]

/-- Nonnegative integer powers under `cProd`: `cPow A 0 = tEye 𝕜 n`,
`cPow A (k + 1) = cProd (cPow A k) A`. -/
noncomputable def cPow {𝕜 : Type*} [RCLike 𝕜] {n n₃ : ℕ}
    (A : Tensor3 𝕜 n n n₃) : ℕ → Tensor3 𝕜 n n n₃
  | 0 => tEye 𝕜 n
  | k + 1 => cProd (cPow A k) A

@[simp] theorem cPow_zero {𝕜 : Type*} [RCLike 𝕜] {n n₃ : ℕ} (A : Tensor3 𝕜 n n n₃) :
    cPow A 0 = tEye 𝕜 n := by rfl

@[simp] theorem cPow_succ {𝕜 : Type*} [RCLike 𝕜] {n n₃ : ℕ} (A : Tensor3 𝕜 n n n₃) (m : ℕ) :
    cPow A (m + 1) = cProd (cPow A m) A := by rfl

@[simp] theorem frontalSlice_cTransform_cPow {𝕜 : Type*} [RCLike 𝕜] {n n₃ : ℕ}
    (A : Tensor3 𝕜 n n n₃) (m : ℕ) (k : Fin n₃) :
    frontalSlice (cTransform (cPow A m)) k = (frontalSlice (cTransform A) k) ^ m := by
  induction m <;> simp [pow_succ, *]

theorem cMat_cPow {𝕜 : Type*} [RCLike 𝕜] {n n₃ : ℕ} (A : Tensor3 𝕜 n n n₃) (m : ℕ) :
    cMat (cPow A m) = (cMat A) ^ m := by
  induction m <;> simp [cMat_tEye, cMat_cProd, pow_succ, *]

/-- Conjugate transpose of a third-order tensor `(cConjTranspose A)(j, i, k) = star (A i j k)`. -/
def cConjTranspose {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    (A : Tensor3 𝕜 n₁ n₂ n₃) : Tensor3 𝕜 n₂ n₁ n₃ :=
  fun j i k ↦ star (A i j k)

theorem cConjTranspose_def {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    (A : Tensor3 𝕜 n₁ n₂ n₃) : cConjTranspose A = fun j i k ↦ star (A i j k) := by rfl

@[simp, grind =]
theorem cConjTranspose_apply {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    (A : Tensor3 𝕜 n₁ n₂ n₃) (j : Fin n₂) (i : Fin n₁) (k : Fin n₃) :
    cConjTranspose A j i k = star (A i j k) := by rfl

@[simp] theorem frontalSlice_cConjTranspose {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    (A : Tensor3 𝕜 n₁ n₂ n₃) (k : Fin n₃) :
    frontalSlice (cConjTranspose A) k = (frontalSlice A k)ᴴ :=
  by ext j i; simp [frontalSlice_apply, Matrix.conjTranspose_apply]

@[simp] theorem frontalSlice_cTransform_cConjTranspose {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    (A : Tensor3 𝕜 n₁ n₂ n₃) (k : Fin n₃) :
    frontalSlice (cTransform (cConjTranspose A)) k = (frontalSlice (cTransform A) k)ᴴ := by
  ext j i
  simp only [frontalSlice_apply, cTransform_apply, Matrix.conjTranspose_apply,
    cConjTranspose_apply, RCLike.star_def, map_sum, map_mul, RCLike.conj_ofReal]

theorem cMat_cConjTranspose {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    (A : Tensor3 𝕜 n₁ n₂ n₃) : cMat (cConjTranspose A) = (cMat A)ᴴ := by
  ext ⟨q, j⟩ ⟨p, i⟩; have hp := p.isLt; have hq := q.isLt
  simp only [cMat_apply, Matrix.conjTranspose_apply, cConjTranspose_apply, RCLike.star_def,
    map_add]
  rw [show (⟨Int.natAbs ((q : ℤ) - (p : ℤ)), by omega⟩ : Fin n₃) =
      ⟨Int.natAbs ((p : ℤ) - (q : ℤ)), by omega⟩ from Fin.ext (by dsimp; omega)]
  congr 1; split_ifs <;> first | omega | (congr 2; exact Fin.ext (by dsimp; omega)) | simp

@[simp] theorem cConjTranspose_cConjTranspose {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    (A : Tensor3 𝕜 n₁ n₂ n₃) : cConjTranspose (cConjTranspose A) = A := by ext i j k; simp

theorem cConjTranspose_cProd {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ l n₃ : ℕ}
    (A : Tensor3 𝕜 n₁ n₂ n₃) (B : Tensor3 𝕜 n₂ l n₃) :
    cConjTranspose (cProd A B) = cProd (cConjTranspose B) (cConjTranspose A) :=
  eq_of_forall_frontalSlice_cTransform_eq fun k ↦ by simp [Matrix.conjTranspose_mul]

@[simp] theorem cConjTranspose_tEye {𝕜 : Type*} [RCLike 𝕜] (n n₃ : ℕ) :
    cConjTranspose (tEye 𝕜 n : Tensor3 𝕜 n n n₃) = tEye 𝕜 n := by
  ext i j k; by_cases hij : i = j <;> by_cases hk : (k : ℕ) = 0 <;>
    simp [cConjTranspose_apply, tEye_val, hij, hk, eq_comm]

/-- A third-order tensor `A : Tensor3 𝕜 n₁ n₂ n₃` is C-invertible if it admits a two-sided
inverse under `cProd`. -/
def IsCInvertible {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ} (A : Tensor3 𝕜 n₁ n₂ n₃) : Prop :=
  ∃ B : Tensor3 𝕜 n₂ n₁ n₃, cProd A B = tEye 𝕜 n₁ ∧ cProd B A = tEye 𝕜 n₂

theorem isCInvertible_def {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ} (A : Tensor3 𝕜 n₁ n₂ n₃) :
    IsCInvertible A ↔ ∃ B : Tensor3 𝕜 n₂ n₁ n₃, cProd A B = tEye 𝕜 n₁ ∧ cProd B A = tEye 𝕜 n₂ :=
  Iff.rfl

/-- Slicewise spectral inverse `cInv A` of a square tensor `A : Tensor3 𝕜 n n n₃`. -/
noncomputable def cInv {𝕜 : Type*} [RCLike 𝕜] {n n₃ : ℕ} (A : Tensor3 𝕜 n n n₃) :
    Tensor3 𝕜 n n n₃ :=
  cInvTransform fun i j k ↦ (frontalSlice (cTransform A) k)⁻¹ i j

theorem cInv_def {𝕜 : Type*} [RCLike 𝕜] {n n₃ : ℕ} (A : Tensor3 𝕜 n n n₃) :
    cInv A = cInvTransform fun i j k ↦ (frontalSlice (cTransform A) k)⁻¹ i j := by rfl

@[simp] theorem frontalSlice_cTransform_cInv {𝕜 : Type*} [RCLike 𝕜] {n n₃ : ℕ}
    (A : Tensor3 𝕜 n n n₃) (k : Fin n₃) :
    frontalSlice (cTransform (cInv A)) k = (frontalSlice (cTransform A) k)⁻¹ :=
  by ext i j; rw [cInv_def, cTransform_cInvTransform, frontalSlice_apply]

/-- Uniqueness of two-sided C-product inverses. -/
theorem IsCInvertible.eq {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    {A : Tensor3 𝕜 n₁ n₂ n₃} {B₁ B₂ : Tensor3 𝕜 n₂ n₁ n₃}
    (h₁ : cProd A B₁ = tEye 𝕜 n₁) (h₂ : cProd B₂ A = tEye 𝕜 n₂) : B₁ = B₂ := by
  rw [← tEye_cProd B₁, ← h₂, cProd_assoc, h₁, cProd_tEye]

/-- A square tensor `A : Tensor3 𝕜 n n n₃` is C-invertible iff every transformed frontal slice
`frontalSlice (cTransform A) k` is a unit matrix. -/
theorem isCInvertible_iff_forall_isUnit {𝕜 : Type*} [RCLike 𝕜] {n n₃ : ℕ}
    {A : Tensor3 𝕜 n n n₃} :
    IsCInvertible A ↔ ∀ k : Fin n₃, IsUnit (frontalSlice (cTransform A) k) := by
  refine ⟨fun ⟨B, hAB, hBA⟩ k ↦ ⟨⟨frontalSlice (cTransform A) k, frontalSlice (cTransform B) k,
      frontalSlice_cTransform_cProd_eq_one hAB k,
      frontalSlice_cTransform_cProd_eq_one hBA k⟩, rfl⟩,
    fun hu ↦ ⟨cInv A, ?_, ?_⟩⟩ <;>
    apply eq_of_forall_frontalSlice_cTransform_eq <;> intro k <;>
    have hk := (Matrix.isUnit_iff_isUnit_det _).1 (hu k)
  · simp [Matrix.mul_nonsing_inv _ hk]
  · simp [Matrix.nonsing_inv_mul _ hk]

/-- When `0 < n₃`, any C-invertible tensor `Tensor3 𝕜 n₁ n₂ n₃` must be frontally square
(`n₁ = n₂`). -/
theorem IsCInvertible.card_eq_of_neZero {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    {A : Tensor3 𝕜 n₁ n₂ n₃} (hA : IsCInvertible A) (hn₃ : 0 < n₃) : n₁ = n₂ := by
  rcases hA with ⟨B, hAB, hBA⟩; let k : Fin n₃ := ⟨0, hn₃⟩
  let e : (Fin n₂ → 𝕜) ≃ₗ[𝕜] (Fin n₁ → 𝕜) :=
    { toLinearMap := (frontalSlice (cTransform A) k).mulVecLin
      invFun := (frontalSlice (cTransform B) k).mulVecLin
      left_inv := fun v ↦ by
        simp [Matrix.mulVec_mulVec, frontalSlice_cTransform_cProd_eq_one hBA k]
      right_inv := fun v ↦ by
        simp [Matrix.mulVec_mulVec, frontalSlice_cTransform_cProd_eq_one hAB k] }
  simpa [Module.finrank_fin_fun] using e.finrank_eq.symm

theorem cProd_cInv {𝕜 : Type*} [RCLike 𝕜] {n n₃ : ℕ} {A : Tensor3 𝕜 n n n₃}
    (hA : IsCInvertible A) : cProd A (cInv A) = tEye 𝕜 n :=
  eq_of_forall_frontalSlice_cTransform_eq fun k ↦ by
    simp [Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).1 (isCInvertible_iff_forall_isUnit.1 hA k))]

theorem cInv_cProd {𝕜 : Type*} [RCLike 𝕜] {n n₃ : ℕ} {A : Tensor3 𝕜 n n n₃}
    (hA : IsCInvertible A) : cProd (cInv A) A = tEye 𝕜 n :=
  eq_of_forall_frontalSlice_cTransform_eq fun k ↦ by
    simp [Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).1 (isCInvertible_iff_forall_isUnit.1 hA k))]

/-- A square tensor `A : Tensor3 𝕜 n n n₃` is C-symmetric (self-adjoint) if
`cConjTranspose A = A`. -/
def IsCSymmetric {𝕜 : Type*} [RCLike 𝕜] {n n₃ : ℕ} (A : Tensor3 𝕜 n n n₃) : Prop :=
  cConjTranspose A = A

theorem isCSymmetric_iff {𝕜 : Type*} [RCLike 𝕜] {n n₃ : ℕ} {A : Tensor3 𝕜 n n n₃} :
    IsCSymmetric A ↔ cConjTranspose A = A := Iff.rfl

theorem isCSymmetric_iff_forall_isHermitian {𝕜 : Type*} [RCLike 𝕜] {n n₃ : ℕ}
    {A : Tensor3 𝕜 n n n₃} :
    IsCSymmetric A ↔ ∀ k : Fin n₃, (frontalSlice (cTransform A) k).IsHermitian :=
  ⟨fun h k ↦ by rw [Matrix.IsHermitian, ← frontalSlice_cTransform_cConjTranspose, h],
    fun h ↦ eq_of_forall_frontalSlice_cTransform_eq fun k ↦ by
      rw [frontalSlice_cTransform_cConjTranspose]; exact h k⟩

/-- A square tensor `Q : Tensor3 𝕜 n n n₃` is C-unitary if `Qᴴ *ᶜ Q = I` and `Q *ᶜ Qᴴ = I`. -/
def IsCUnitary {𝕜 : Type*} [RCLike 𝕜] {n n₃ : ℕ} (Q : Tensor3 𝕜 n n n₃) : Prop :=
  cProd (cConjTranspose Q) Q = tEye 𝕜 n ∧ cProd Q (cConjTranspose Q) = tEye 𝕜 n

theorem isCUnitary_iff {𝕜 : Type*} [RCLike 𝕜] {n n₃ : ℕ} {Q : Tensor3 𝕜 n n n₃} :
    IsCUnitary Q ↔
      cProd (cConjTranspose Q) Q = tEye 𝕜 n ∧ cProd Q (cConjTranspose Q) = tEye 𝕜 n :=
  Iff.rfl

/-- A tensor `Q : Tensor3 𝕜 n n n₃` is C-unitary iff every C-transformed frontal slice belongs to
the unitary group `U(n, 𝕜)`. -/
theorem isCUnitary_iff_forall_mem_unitaryGroup {𝕜 : Type*} [RCLike 𝕜] {n n₃ : ℕ}
    {Q : Tensor3 𝕜 n n n₃} :
    IsCUnitary Q ↔
      ∀ k : Fin n₃, frontalSlice (cTransform Q) k ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
  constructor
  · rintro ⟨h1, _⟩ k; rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    simpa using frontalSlice_cTransform_cProd_eq_one h1 k
  · intro h; constructor <;> apply eq_of_forall_frontalSlice_cTransform_eq <;> intro k
    · have hk := (Matrix.mem_unitaryGroup_iff').1 (h k)
      rw [Matrix.star_eq_conjTranspose] at hk; simpa using hk
    · have hk := (Matrix.mem_unitaryGroup_iff).1 (h k)
      rw [Matrix.star_eq_conjTranspose] at hk; simpa using hk

/-- A tensor `A : Tensor3 R n₁ n₂ n₃` is f-upper if every frontal slice vanishes strictly below
the diagonal (`(j : ℕ) < (i : ℕ)`). -/
def IsFUpper {R : Type*} [Zero R] {n₁ n₂ n₃ : ℕ} (A : Tensor3 R n₁ n₂ n₃) : Prop :=
  ∀ (i : Fin n₁) (j : Fin n₂) (k : Fin n₃), (j : ℕ) < (i : ℕ) → A i j k = 0

/-- A tensor `A : Tensor3 R n₁ n₂ n₃` is f-lower if every frontal slice vanishes strictly above
the diagonal (`(i : ℕ) < (j : ℕ)`). -/
def IsFLower {R : Type*} [Zero R] {n₁ n₂ n₃ : ℕ} (A : Tensor3 R n₁ n₂ n₃) : Prop :=
  ∀ (i : Fin n₁) (j : Fin n₂) (k : Fin n₃), (i : ℕ) < (j : ℕ) → A i j k = 0

theorem isFUpper_iff {R : Type*} [Zero R] {n₁ n₂ n₃ : ℕ} {A : Tensor3 R n₁ n₂ n₃} :
    IsFUpper A ↔ ∀ (i : Fin n₁) (j : Fin n₂) (k : Fin n₃), (j : ℕ) < (i : ℕ) → A i j k = 0 :=
  Iff.rfl

theorem isFLower_iff {R : Type*} [Zero R] {n₁ n₂ n₃ : ℕ} {A : Tensor3 R n₁ n₂ n₃} :
    IsFLower A ↔ ∀ (i : Fin n₁) (j : Fin n₂) (k : Fin n₃), (i : ℕ) < (j : ℕ) → A i j k = 0 :=
  Iff.rfl

theorem isFDiagonal_iff_forall_frontalSlice_isDiag {R : Type*} [Zero R] {n n₃ : ℕ}
    {S : Tensor3 R n n n₃} :
    IsFDiagonal S ↔ ∀ k : Fin n₃, (frontalSlice S k).IsDiag :=
  ⟨fun hS k i j hij ↦ hS i j k (fun h ↦ hij (Fin.ext h)),
    fun hS _ _ k hij ↦ hS k (fun h ↦ hij (congrArg Fin.val h))⟩

private lemma cTransform_zero_locus_iff {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    (P : Fin n₁ → Fin n₂ → Prop) (A : Tensor3 𝕜 n₁ n₂ n₃) :
    (∀ i j k, P i j → cTransform A i j k = 0) ↔ ∀ i j k, P i j → A i j k = 0 :=
  ⟨fun h i j _ hp ↦ by
      rw [← cInvTransform_cTransform A, cInvTransform_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [h i j k hp, mul_zero],
    fun h i j _ hp ↦ by
      rw [cTransform_apply]; exact Finset.sum_eq_zero fun r _ ↦ by rw [h i j r hp, mul_zero]⟩

theorem isFUpper_cTransform_iff {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    {A : Tensor3 𝕜 n₁ n₂ n₃} : IsFUpper (cTransform A) ↔ IsFUpper A :=
  cTransform_zero_locus_iff (fun i j ↦ (j : ℕ) < (i : ℕ)) A

theorem isFLower_cTransform_iff {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    {A : Tensor3 𝕜 n₁ n₂ n₃} : IsFLower (cTransform A) ↔ IsFLower A :=
  cTransform_zero_locus_iff (fun i j ↦ (i : ℕ) < (j : ℕ)) A

theorem isFDiagonal_cTransform_iff {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    {S : Tensor3 𝕜 n₁ n₂ n₃} : IsFDiagonal (cTransform S) ↔ IsFDiagonal S :=
  cTransform_zero_locus_iff (fun i j ↦ (i : ℕ) ≠ (j : ℕ)) S

/-- `2 × 2` frontal block concatenation of third-order tensors via `Fin.addCases`. -/
def tensorBlock3 {R : Type*} {a b c d n₃ : ℕ}
    (A₁₁ : Tensor3 R a c n₃) (A₁₂ : Tensor3 R a d n₃)
    (A₂₁ : Tensor3 R b c n₃) (A₂₂ : Tensor3 R b d n₃) : Tensor3 R (a + b) (c + d) n₃ :=
  Fin.addCases (fun i ↦ Fin.addCases (A₁₁ i) (A₁₂ i)) (fun i ↦ Fin.addCases (A₂₁ i) (A₂₂ i))

theorem tensorBlock3_def {R : Type*} {a b c d n₃ : ℕ}
    (A₁₁ : Tensor3 R a c n₃) (A₁₂ : Tensor3 R a d n₃)
    (A₂₁ : Tensor3 R b c n₃) (A₂₂ : Tensor3 R b d n₃) :
    tensorBlock3 A₁₁ A₁₂ A₂₁ A₂₂ = Fin.addCases
      (fun i ↦ Fin.addCases (A₁₁ i) (A₁₂ i)) (fun i ↦ Fin.addCases (A₂₁ i) (A₂₂ i)) := by rfl

@[simp]
theorem frontalSlice_tensorBlock3 {R : Type*} {a b c d n₃ : ℕ}
    (A₁₁ : Tensor3 R a c n₃) (A₁₂ : Tensor3 R a d n₃)
    (A₂₁ : Tensor3 R b c n₃) (A₂₂ : Tensor3 R b d n₃) (k : Fin n₃) :
    frontalSlice (tensorBlock3 A₁₁ A₁₂ A₂₁ A₂₂) k =
      (Matrix.fromBlocks (frontalSlice A₁₁ k) (frontalSlice A₁₂ k)
        (frontalSlice A₂₁ k) (frontalSlice A₂₂ k)).reindex finSumFinEquiv finSumFinEquiv := by
  ext i j; rcases finSumFinEquiv.surjective i with ⟨p | p, rfl⟩ <;>
    rcases finSumFinEquiv.surjective j with ⟨q | q, rfl⟩ <;>
    simp [tensorBlock3_def, frontalSlice_apply, Matrix.reindex_apply]

theorem cTransform_tensorBlock3 {𝕜 : Type*} [RCLike 𝕜] {a b c d n₃ : ℕ}
    (A₁₁ : Tensor3 𝕜 a c n₃) (A₁₂ : Tensor3 𝕜 a d n₃)
    (A₂₁ : Tensor3 𝕜 b c n₃) (A₂₂ : Tensor3 𝕜 b d n₃) :
    cTransform (tensorBlock3 A₁₁ A₁₂ A₂₁ A₂₂) =
      tensorBlock3 (cTransform A₁₁) (cTransform A₁₂) (cTransform A₂₁) (cTransform A₂₂) := by
  ext i j k; rcases finSumFinEquiv.surjective i with ⟨p | p, rfl⟩ <;>
    rcases finSumFinEquiv.surjective j with ⟨q | q, rfl⟩ <;>
    simp [cTransform_apply, tensorBlock3_def]

theorem cProd_tensorBlock3 {𝕜 : Type*} [RCLike 𝕜] {a b c d e f n₃ : ℕ}
    (A₁₁ : Tensor3 𝕜 a c n₃) (A₁₂ : Tensor3 𝕜 a d n₃)
    (A₂₁ : Tensor3 𝕜 b c n₃) (A₂₂ : Tensor3 𝕜 b d n₃)
    (B₁₁ : Tensor3 𝕜 c e n₃) (B₁₂ : Tensor3 𝕜 c f n₃)
    (B₂₁ : Tensor3 𝕜 d e n₃) (B₂₂ : Tensor3 𝕜 d f n₃) :
    cProd (tensorBlock3 A₁₁ A₁₂ A₂₁ A₂₂) (tensorBlock3 B₁₁ B₁₂ B₂₁ B₂₂) =
      tensorBlock3 (cProd A₁₁ B₁₁ + cProd A₁₂ B₂₁) (cProd A₁₁ B₁₂ + cProd A₁₂ B₂₂)
        (cProd A₂₁ B₁₁ + cProd A₂₂ B₂₁) (cProd A₂₁ B₁₂ + cProd A₂₂ B₂₂) :=
  eq_of_forall_frontalSlice_cTransform_eq fun k ↦ by
    simp only [frontalSlice_cTransform_cProd, cTransform_tensorBlock3, frontalSlice_tensorBlock3,
      Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv _ _ finSumFinEquiv.symm finSumFinEquiv.symm finSumFinEquiv.symm,
      Matrix.fromBlocks_multiply, frontalSlice_cTransform_add]

theorem cConjTranspose_tensorBlock3 {𝕜 : Type*} [RCLike 𝕜] {a b c d n₃ : ℕ}
    (A₁₁ : Tensor3 𝕜 a c n₃) (A₁₂ : Tensor3 𝕜 a d n₃)
    (A₂₁ : Tensor3 𝕜 b c n₃) (A₂₂ : Tensor3 𝕜 b d n₃) :
    cConjTranspose (tensorBlock3 A₁₁ A₁₂ A₂₁ A₂₂) =
      tensorBlock3 (cConjTranspose A₁₁) (cConjTranspose A₂₁)
        (cConjTranspose A₁₂) (cConjTranspose A₂₂) := by
  ext j i k; rcases finSumFinEquiv.surjective j with ⟨q | q, rfl⟩ <;>
    rcases finSumFinEquiv.surjective i with ⟨p | p, rfl⟩ <;>
    simp [cConjTranspose_apply, tensorBlock3_def]

theorem tensorBlock3_tEye (R : Type*) [Zero R] [One R] (a b n₃ : ℕ) :
    tensorBlock3 (tEye R a : Tensor3 R a a n₃) (0 : Tensor3 R a b n₃)
      (0 : Tensor3 R b a n₃) (tEye R b : Tensor3 R b b n₃) = tEye R (a + b) := by
  ext i j k; rcases finSumFinEquiv.surjective i with ⟨p | p, rfl⟩ <;>
    rcases finSumFinEquiv.surjective j with ⟨q | q, rfl⟩ <;>
    simp [tensorBlock3_def, tEye_val, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.ext_iff] <;> omega

end CProductAlgebra

end TubalTensor

end
