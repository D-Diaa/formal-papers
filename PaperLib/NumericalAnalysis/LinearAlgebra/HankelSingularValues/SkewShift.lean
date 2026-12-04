module

public import PaperLib.NumericalAnalysis.LinearAlgebra.HankelSingularValues.Quadrature
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Skew-Circulant Sylvester Displacement, Unitary Diagonalization, and ADI Spectral Separation

This module establishes the skew-circulant Sylvester displacement, complex unitary
eigendecomposition, quadratic rational spectral separation, and geometric Alternating Direction
Implicit (ADI) contraction bounds underlying unit-interval weighted Vandermonde singular-value
decay:

1. **Real skew-circulant shift and rank-one Sylvester displacement** (`Matrix.skewShift`,
   `Matrix.diagonal_mul_weightedVandermonde_sub_mul_skewShift`,
   `Matrix.rank_diagonal_mul_weightedVandermonde_sub_mul_skewShift_le`): for `1 ≤ n` and
   `V = Matrix.weightedVandermonde n u t : Matrix (Fin m) (Fin n) ℝ`,
   `diagonal t * V - V * skewShift n` is a rank-`≤ 1` outer product.
2. **Complex unitary eigendecomposition of `skewShift n`** (`Matrix.skewShiftRoot`,
   `Matrix.skewShiftUnitary`, `Matrix.skewShiftUnitary_mem_unitaryGroup`,
   `Matrix.map_skewShift_mul_skewShiftUnitary`): `(skewShift n).map Complex.ofRealHom` is unitarily
   diagonalized by `U_{j, r} = (√n)⁻¹ * (star (ζ n r)) ^ j` at `ζ n r = exp(I * (2 r + 1) π / n)`.
3. **Quadratic rational spectral separation and ADI geometric shifts** (`Matrix.vandermondeQuadP₀`,
   `Matrix.vandermondeQuadQ₀`, `Matrix.vandermondeAdiSteps`, `Matrix.vandermondeAdiShift`,
   `Matrix.prod_abs_sub_div_add_vandermondeAdiShift_le`): `(P₀, Q₀)` with `δ = 1 / n ^ 2` maps
   `[0, 1]` into `[1 / (16 n ^ 2), 2]` and maps every `ζ n r` to `-μ_r` with
   `μ_r ∈ [1 / (16 n ^ 2), 2]`, while `p = ⌈log(32 n ^ 2)⌉₊ ≤ 9 log n` geometric shifts contract
   `[1 / (16 n ^ 2), 2]` by at most `1 / 3`.

## Main declarations

- `Matrix.skewShift`, `Matrix.diagonal_mul_weightedVandermonde_sub_mul_skewShift`,
  `Matrix.rank_diagonal_mul_weightedVandermonde_sub_mul_skewShift_le`.
- `Matrix.skewShiftRoot`, `Matrix.skewShiftUnitary`, `Matrix.skewShiftUnitary_mem_unitaryGroup`,
  `Matrix.map_skewShift_mul_skewShiftUnitary`.
- `Matrix.vandermondeQuadP₀`, `Matrix.vandermondeQuadQ₀`,
  `Matrix.eval_vandermondeQuadP₀_div_mem_Icc`,
  `Matrix.aeval_skewShiftRoot_vandermondeQuadQ₀_ne_zero`,
  `Matrix.exists_skewShiftRoot_quad_ratio_mem_Icc`.
- `Matrix.vandermondeAdiSteps`, `Matrix.one_le_vandermondeAdiSteps`,
  `Matrix.vandermondeAdiSteps_le_nine_mul_log`, `Matrix.vandermondeAdiShift`,
  `Matrix.vandermondeAdiShift_pos`, `Matrix.prod_abs_sub_div_add_vandermondeAdiShift_le`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Matrix

/-! ### 1. Real skew-circulant shift and rank-one Sylvester displacement -/

section SkewShift

/-- The real `n × n` skew-circulant shift matrix with subdiagonal entries `1` (`j = k + 1`) and
top-right wraparound entry `-1` at `(0, n - 1)`. -/
def skewShift (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦
    if k.val + 1 < n ∧ j.val = k.val + 1 then 1
    else if ¬(k.val + 1 < n) ∧ j.val = 0 then -1
    else 0

/-- Definitional formula for `Matrix.skewShift`. -/
theorem skewShift_def (n : ℕ) :
    skewShift n = Matrix.of fun j k ↦
      if k.val + 1 < n ∧ j.val = k.val + 1 then 1
      else if ¬(k.val + 1 < n) ∧ j.val = 0 then -1
      else 0 := rfl

@[simp, grind =]
theorem skewShift_apply (n : ℕ) (j k : Fin n) :
    skewShift n j k =
      if k.val + 1 < n ∧ j.val = k.val + 1 then 1
      else if ¬(k.val + 1 < n) ∧ j.val = 0 then -1
      else 0 := rfl

/-- **Rank-One Real Sylvester Displacement for Weighted Vandermonde Matrices.** For `1 ≤ n` and any
weights `u` and nodes `t`, `diagonal t * V - V * skewShift n` is the outer product of
`fun l ↦ √(u l) * ((t l) ^ n + 1)` with the last standard basis vector `e_{n - 1}`. -/
theorem diagonal_mul_weightedVandermonde_sub_mul_skewShift {m n : ℕ} (hn : 1 ≤ n)
    (u t : Fin m → ℝ) :
    diagonal t * weightedVandermonde n u t - weightedVandermonde n u t * skewShift n =
      vecMulVec (fun l ↦ Real.sqrt (u l) * ((t l) ^ n + 1))
        (Pi.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 1) := by
  ext l k
  rw [Matrix.sub_apply, diagonal_mul, Matrix.mul_apply, vecMulVec_apply]
  by_cases hk : k.val + 1 < n
  · have hk_ne : k ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
    rw [Pi.single_eq_of_ne hk_ne, mul_zero]
    rw [Fintype.sum_eq_single ⟨k.val + 1, hk⟩]
    · simp only [weightedVandermonde_apply, skewShift_apply, hk, true_and, ↓reduceIte, mul_one,
        pow_succ']
      ring
    · intro j hj
      have hjv : j.val ≠ k.val + 1 := fun h ↦ hj (Fin.ext h)
      have hzero : skewShift n j k = 0 := by
        rw [skewShift_apply, ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ absurd h hjv,
          ite_eq_right_iff.mpr fun ⟨h, _⟩ ↦ absurd hk h]
      rw [hzero, mul_zero]
  · have hk_val : k.val = n - 1 := by omega
    have hk_eq : k = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext hk_val
    subst hk_eq
    rw [Pi.single_eq_same, mul_one]
    rw [Fintype.sum_eq_single ⟨0, hn⟩]
    · simp only [weightedVandermonde_apply, skewShift_apply, hk, false_and, ↓reduceIte,
        not_false_eq_true, and_true, pow_zero]
      have hpow : t l * t l ^ (n - 1) = t l ^ n := by
        rw [← pow_succ', show n - 1 + 1 = n by omega]
      linear_combination Real.sqrt (u l) * hpow
    · intro j hj
      have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      have hzero : skewShift n j ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 := by
        rw [skewShift_apply, ite_eq_right_iff.mpr fun ⟨h, _⟩ ↦ absurd h hk,
          ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ absurd h hj0]
      rw [hzero, mul_zero]

/-- The Sylvester displacement `diagonal t * weightedVandermonde n u t -
weightedVandermonde n u t * skewShift n` (`1 ≤ n`) has matrix rank at most `1`. -/
theorem rank_diagonal_mul_weightedVandermonde_sub_mul_skewShift_le {m n : ℕ} (hn : 1 ≤ n)
    (u t : Fin m → ℝ) :
    (diagonal t * weightedVandermonde n u t -
      weightedVandermonde n u t * skewShift n).rank ≤ 1 := by
  rw [diagonal_mul_weightedVandermonde_sub_mul_skewShift hn u t]
  exact rank_vecMulVec_le _ _

end SkewShift

/-! ### 2. Complex unitary diagonalization of `skewShift n` -/

section SkewShiftUnitary

/-- The `r`-th complex eigenvalue `ζ_{n, r} = exp(I * (2 r + 1) π / n)` of `skewShift n`. -/
noncomputable def skewShiftRoot (n : ℕ) (r : Fin n) : ℂ :=
  Complex.exp (Complex.I * (((2 * (r.val : ℝ) + 1) * Real.pi / (n : ℝ) : ℝ) : ℂ))

/-- Definitional formula for `Matrix.skewShiftRoot`. -/
theorem skewShiftRoot_def (n : ℕ) (r : Fin n) :
    skewShiftRoot n r =
      Complex.exp (Complex.I * (((2 * (r.val : ℝ) + 1) * Real.pi / (n : ℝ) : ℝ) : ℂ)) := rfl

/-- The complex unitary eigenvector matrix `U_{j, r} = (√n)⁻¹ * (star (skewShiftRoot n r)) ^ j`
diagonalizing `(skewShift n).map Complex.ofRealHom`. -/
noncomputable def skewShiftUnitary (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j r ↦ ((Real.sqrt (n : ℝ) : ℂ))⁻¹ * (star (skewShiftRoot n r)) ^ j.val

/-- Definitional formula for `Matrix.skewShiftUnitary`. -/
theorem skewShiftUnitary_def (n : ℕ) :
    skewShiftUnitary n =
      Matrix.of fun j r ↦ ((Real.sqrt (n : ℝ) : ℂ))⁻¹ * (star (skewShiftRoot n r)) ^ j.val := rfl

@[simp, grind =]
theorem skewShiftUnitary_apply (n : ℕ) (j r : Fin n) :
    skewShiftUnitary n j r =
      ((Real.sqrt (n : ℝ) : ℂ))⁻¹ * (star (skewShiftRoot n r)) ^ j.val := rfl

private lemma star_skewShiftRoot (n : ℕ) (r : Fin n) :
    star (skewShiftRoot n r) =
      Complex.exp (-(Complex.I * (((2 * (r.val : ℝ) + 1) * Real.pi / (n : ℝ) : ℝ) : ℂ))) := by
  rw [skewShiftRoot_def, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

private lemma star_skewShiftRoot_mul_self (n : ℕ) (r : Fin n) :
    star (skewShiftRoot n r) * skewShiftRoot n r = 1 := by
  rw [star_skewShiftRoot, skewShiftRoot_def, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private lemma skewShiftRoot_pow_eq_neg_one {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    (skewShiftRoot n r) ^ n = -1 := by
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [skewShiftRoot_def, ← Complex.exp_nat_mul]
  have harg : (n : ℂ) * (Complex.I * (((2 * (r.val : ℝ) + 1) * Real.pi / (n : ℝ) : ℝ) : ℂ)) =
      (r.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I := by
    push_cast
    field_simp [hn_c]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul,
    Complex.exp_pi_mul_I]

private lemma conjTranspose_skewShiftUnitary_mul_self (n : ℕ) :
    (skewShiftUnitary n)ᴴ * skewShiftUnitary n = 1 := by
  by_cases hn : n = 0
  · subst hn; ext r; exact r.elim0
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hsqrt_sq : (Real.sqrt (n : ℝ) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) = (n : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hn_pos.le
  ext r s
  rw [Matrix.one_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, skewShiftUnitary_apply]
  let ω : ℂ := skewShiftRoot n r * star (skewShiftRoot n s)
  have hterm : ∀ j : Fin n,
      star (((Real.sqrt (n : ℝ) : ℂ))⁻¹ * (star (skewShiftRoot n r)) ^ j.val) *
        (((Real.sqrt (n : ℝ) : ℂ))⁻¹ * (star (skewShiftRoot n s)) ^ j.val) =
        (n : ℂ)⁻¹ * ω ^ j.val := by
    intro j
    have hsc : star (((Real.sqrt (n : ℝ) : ℂ))⁻¹) = ((Real.sqrt (n : ℝ) : ℂ))⁻¹ := by simp
    rw [star_mul', star_pow, star_star, hsc]
    have hc_prod : ((Real.sqrt (n : ℝ) : ℂ))⁻¹ * ((Real.sqrt (n : ℝ) : ℂ))⁻¹ = (n : ℂ)⁻¹ := by
      rw [← mul_inv, hsqrt_sq]
    calc
      ((Real.sqrt (n : ℝ) : ℂ))⁻¹ * (skewShiftRoot n r) ^ j.val *
          (((Real.sqrt (n : ℝ) : ℂ))⁻¹ * (star (skewShiftRoot n s)) ^ j.val) =
        (((Real.sqrt (n : ℝ) : ℂ))⁻¹ * ((Real.sqrt (n : ℝ) : ℂ))⁻¹) *
          ((skewShiftRoot n r) ^ j.val * (star (skewShiftRoot n s)) ^ j.val) := by ring
      _ = (n : ℂ)⁻¹ * ω ^ j.val := by rw [hc_prod, ← mul_pow]
  simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  have hω_exp : ω =
      Complex.exp (Complex.I * 2 * (Real.pi : ℂ) * ((r.val : ℂ) - (s.val : ℂ)) / (n : ℂ)) := by
    dsimp only [ω]
    rw [skewShiftRoot_def, star_skewShiftRoot, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hn_c]
    ring
  by_cases hrs : r = s
  · subst hrs
    have hω1 : ω = 1 := by simp [hω_exp]
    simp [hω1, hn_c]
  · simp only [hrs, ↓reduceIte]
    have hω_pow : ω ^ n = 1 := by
      rw [hω_exp, ← Complex.exp_nat_mul]
      have harg : (n : ℂ) *
          (Complex.I * 2 * (Real.pi : ℂ) * ((r.val : ℂ) - (s.val : ℂ)) / (n : ℂ)) =
          (((r.val : ℤ) - (s.val : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        field_simp [hn_c]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((r.val : ℤ) - (s.val : ℤ))
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [hω_exp] at h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have h2pi_ne : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hdiv : ((r.val : ℂ) - (s.val : ℂ)) / (n : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2pi_ne
        linear_combination hk
      have heq_c : (r.val : ℂ) - (s.val : ℂ) = (k : ℂ) * (n : ℂ) :=
        (div_eq_iff hn_c).mp hdiv
      have heq_z : (r.val : ℤ) - (s.val : ℤ) = k * (n : ℤ) := by exact_mod_cast heq_c
      have hr_lt : (r.val : ℤ) < (n : ℤ) := by exact_mod_cast r.isLt
      have hs_lt : (s.val : ℤ) < (n : ℤ) := by exact_mod_cast s.isLt
      have hdiff_ne : (r.val : ℤ) - (s.val : ℤ) ≠ 0 := by
        intro hz
        apply hrs
        ext
        omega
      rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
      · have hkn : k * (n : ℤ) ≤ -(n : ℤ) := by nlinarith
        omega
      · simp at heq_z; omega
      · have hkn : (n : ℤ) ≤ k * (n : ℤ) := by nlinarith
        omega
    rw [geom_sum_eq hω_ne, hω_pow, sub_self, zero_div, mul_zero]

/-- `Matrix.skewShiftUnitary n` belongs to `unitaryGroup (Fin n) ℂ` for every `n : ℕ`. -/
theorem skewShiftUnitary_mem_unitaryGroup (n : ℕ) :
    skewShiftUnitary n ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff]
  simpa only [star_eq_conjTranspose] using
    mul_eq_one_comm.mpr (conjTranspose_skewShiftUnitary_mul_self n)

/-- **Unitary Diagonalization of `skewShift n`.** Over `ℂ`, `skewShiftUnitary n` conjugates
`(skewShift n).map Complex.ofRealHom` into `diagonal (skewShiftRoot n)`. -/
theorem map_skewShift_mul_skewShiftUnitary (n : ℕ) :
    ((skewShift n).map Complex.ofRealHom) * skewShiftUnitary n =
      skewShiftUnitary n * diagonal (skewShiftRoot n) := by
  by_cases hn : n = 0
  · subst hn; ext j; exact j.elim0
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
  ext j r
  rw [mul_diagonal, Matrix.mul_apply]
  by_cases hj0 : j.val = 0
  · rw [Fintype.sum_eq_single ⟨n - 1, Nat.sub_lt hn1 zero_lt_one⟩]
    · have hk_not : ¬((n - 1) + 1 < n) := by omega
      simp only [map_apply, skewShift_apply, hk_not, false_and, ↓reduceIte, not_false_eq_true, hj0,
        and_self, map_neg, map_one, skewShiftUnitary_apply, pow_zero, mul_one]
      have hpow_n : (star (skewShiftRoot n r)) ^ n = -1 := by
        rw [← star_pow, skewShiftRoot_pow_eq_neg_one hn1 r, star_neg, star_one]
      have hstep : (star (skewShiftRoot n r)) ^ (n - 1) = -skewShiftRoot n r := by
        calc
          (star (skewShiftRoot n r)) ^ (n - 1) =
              (star (skewShiftRoot n r)) ^ (n - 1) *
                (star (skewShiftRoot n r) * skewShiftRoot n r) := by
            rw [star_skewShiftRoot_mul_self, mul_one]
          _ = (star (skewShiftRoot n r)) ^ n * skewShiftRoot n r := by
            rw [← mul_assoc, ← pow_succ, show n - 1 + 1 = n by omega]
          _ = -skewShiftRoot n r := by rw [hpow_n, neg_one_mul]
      rw [hstep]
      ring
    · intro k hk
      have h1 : ¬(k.val + 1 < n ∧ j.val = k.val + 1) := by omega
      have h2 : ¬(¬(k.val + 1 < n) ∧ j.val = 0) := by
        intro ⟨hkn, _⟩
        apply hk
        ext
        dsimp only
        omega
      have hzero : skewShift n j k = 0 := by
        rw [skewShift_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      rw [map_apply, hzero, map_zero, zero_mul]
  · rw [Fintype.sum_eq_single ⟨j.val - 1, by omega⟩]
    · have hk_lt : j.val - 1 + 1 < n := by omega
      have hj_eq : j.val = j.val - 1 + 1 := by omega
      have hone : skewShift n j ⟨j.val - 1, by omega⟩ = 1 := by
        rw [skewShift_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hk_lt, hj_eq⟩ h]
      rw [map_apply, hone, map_one, one_mul, skewShiftUnitary_apply, skewShiftUnitary_apply]
      dsimp only
      calc
        ((Real.sqrt (n : ℝ) : ℂ))⁻¹ * (star (skewShiftRoot n r)) ^ (j.val - 1) =
            ((Real.sqrt (n : ℝ) : ℂ))⁻¹ *
              ((star (skewShiftRoot n r)) ^ (j.val - 1) *
                (star (skewShiftRoot n r) * skewShiftRoot n r)) := by
          rw [star_skewShiftRoot_mul_self, mul_one]
        _ = ((Real.sqrt (n : ℝ) : ℂ))⁻¹ *
              (star (skewShiftRoot n r)) ^ j.val * skewShiftRoot n r := by
          rw [← mul_assoc (star (skewShiftRoot n r) ^ _), ← pow_succ, ← hj_eq]
          ring
    · intro k hk
      have h1 : ¬(k.val + 1 < n ∧ j.val = k.val + 1) := by
        intro ⟨_, hjk⟩
        apply hk
        ext
        dsimp only
        omega
      have h2 : ¬(¬(k.val + 1 < n) ∧ j.val = 0) := fun ⟨_, hz⟩ ↦ hj0 hz
      have hzero : skewShift n j k = 0 := by
        rw [skewShift_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      rw [map_apply, hzero, map_zero, zero_mul]

end SkewShiftUnitary

/-! ### 3. Quadratic rational spectral separation and ADI geometric shifts -/

section QuadRationalAndADI

/-- Numerator polynomial `P₀(X) = (1 - X) ^ 2 + (1 / (2 n ^ 2)) (1 + X) ^ 2` of the quadratic
spectral-separation map at dimension `n`. -/
noncomputable def vandermondeQuadP₀ (n : ℕ) : ℝ[X] :=
  (1 - Polynomial.X) ^ 2 + Polynomial.C (1 / (2 * (n : ℝ) ^ 2)) * (1 + Polynomial.X) ^ 2

/-- Definitional formula for `Matrix.vandermondeQuadP₀`. -/
theorem vandermondeQuadP₀_def (n : ℕ) :
    vandermondeQuadP₀ n =
      (1 - Polynomial.X) ^ 2 + Polynomial.C (1 / (2 * (n : ℝ) ^ 2)) * (1 + Polynomial.X) ^ 2 := rfl

/-- Denominator polynomial `Q₀(X) = 2 (1 + X) ^ 2 - (1 - X) ^ 2 = 1 + 6 X + X ^ 2` of the quadratic
spectral-separation map. -/
noncomputable def vandermondeQuadQ₀ : ℝ[X] :=
  Polynomial.C 2 * (1 + Polynomial.X) ^ 2 - (1 - Polynomial.X) ^ 2

/-- Definitional formula for `Matrix.vandermondeQuadQ₀`. -/
theorem vandermondeQuadQ₀_def :
    vandermondeQuadQ₀ = Polynomial.C 2 * (1 + Polynomial.X) ^ 2 - (1 - Polynomial.X) ^ 2 := rfl

/-- For `0 ≤ x`, `1 ≤ vandermondeQuadQ₀.eval x`. -/
theorem one_le_eval_vandermondeQuadQ₀ {x : ℝ} (hx0 : 0 ≤ x) :
    1 ≤ Polynomial.eval x vandermondeQuadQ₀ := by
  rw [vandermondeQuadQ₀_def]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
  nlinarith

/-- For `x ∈ [0, 1]`, `vandermondeQuadQ₀.eval x ≤ 8`. -/
theorem eval_vandermondeQuadQ₀_le_eight {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Polynomial.eval x vandermondeQuadQ₀ ≤ 8 := by
  rw [vandermondeQuadQ₀_def]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
  nlinarith

/-- For `2 ≤ n` and `x ∈ [0, 1]`, `(vandermondeQuadP₀ n).eval x / vandermondeQuadQ₀.eval x` lies in
`[1 / (16 * n ^ 2), 2]`. -/
theorem eval_vandermondeQuadP₀_div_mem_Icc {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    Polynomial.eval x (vandermondeQuadP₀ n) / Polynomial.eval x vandermondeQuadQ₀ ∈
      Set.Icc (1 / (16 * (n : ℝ) ^ 2)) 2 := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hq_lo := one_le_eval_vandermondeQuadQ₀ hx0
  have hq_hi := eval_vandermondeQuadQ₀_le_eight hx0 hx1
  have hq_pos : 0 < Polynomial.eval x vandermondeQuadQ₀ := by linarith
  have hp_val : Polynomial.eval x (vandermondeQuadP₀ n) =
      (1 - x) ^ 2 + (1 / (2 * (n : ℝ) ^ 2)) * (1 + x) ^ 2 := by
    rw [vandermondeQuadP₀_def]
    simp
  have hδ_pos : 0 < 1 / (2 * (n : ℝ) ^ 2) := by positivity
  have hδ_le : 1 / (2 * (n : ℝ) ^ 2) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hq_pos, hp_val]
    have h1x : 1 ≤ (1 + x) ^ 2 := by nlinarith
    have hlo_p : 1 / (2 * (n : ℝ) ^ 2) ≤ (1 - x) ^ 2 + (1 / (2 * (n : ℝ) ^ 2)) * (1 + x) ^ 2 := by
      nlinarith [sq_nonneg (1 - x)]
    have hmul : 1 / (16 * (n : ℝ) ^ 2) * Polynomial.eval x vandermondeQuadQ₀ ≤
        1 / (2 * (n : ℝ) ^ 2) := by
      have hrew : (1 : ℝ) / (2 * (n : ℝ) ^ 2) = 8 * (1 / (16 * (n : ℝ) ^ 2)) := by ring
      rw [hrew]
      nlinarith [show 0 ≤ 1 / (16 * (n : ℝ) ^ 2) by positivity]
    exact hmul.trans hlo_p
  · rw [div_le_iff₀ hq_pos, hp_val]
    nlinarith

private lemma inv_le_sin_half_skewShiftAngle {n : ℕ} (hn : 2 ≤ n) (r : Fin n) :
    1 / (n : ℝ) ≤ Real.sin (((2 * (r.val : ℝ) + 1) * Real.pi / (n : ℝ)) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let α : ℝ := ((2 * (r.val : ℝ) + 1) * Real.pi / (n : ℝ)) / 2
  let φ : ℝ := min α (Real.pi - α)
  have hα_lo : Real.pi / (2 * (n : ℝ)) ≤ α := by
    dsimp only [α]
    have hr0 : (1 : ℝ) ≤ 2 * (r.val : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) r.val]
    calc
      Real.pi / (2 * (n : ℝ)) = (1 * Real.pi / (n : ℝ)) / 2 := by ring
      _ ≤ ((2 * (r.val : ℝ) + 1) * Real.pi / (n : ℝ)) / 2 := by gcongr
  have hpi_sub_lo : Real.pi / (2 * (n : ℝ)) ≤ Real.pi - α := by
    dsimp only [α]
    have hr_le : 2 * (r.val : ℝ) + 1 ≤ 2 * (n : ℝ) - 1 := by
      have hrn : r.val + 1 ≤ n := r.isLt
      have hrc : (r.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hrn
      linarith
    have hrew : Real.pi - ((2 * (n : ℝ) - 1) * Real.pi / (n : ℝ)) / 2 =
        Real.pi / (2 * (n : ℝ)) := by
      field_simp [hn_pos.ne']
      ring
    rw [← hrew]
    have hle_div : ((2 * (r.val : ℝ) + 1) * Real.pi / (n : ℝ)) / 2 ≤
        ((2 * (n : ℝ) - 1) * Real.pi / (n : ℝ)) / 2 := by gcongr
    linarith
  have hφ_lo : Real.pi / (2 * (n : ℝ)) ≤ φ := le_min hα_lo hpi_sub_lo
  have hφ_hi : φ ≤ Real.pi / 2 := by
    dsimp only [φ]
    by_cases h : α ≤ Real.pi / 2
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have hsin_eq : Real.sin α = Real.sin φ := by
    dsimp only [φ]
    rcases le_total α (Real.pi - α) with hle | hle
    · rw [min_eq_left hle]
    · rw [min_eq_right hle, Real.sin_pi_sub]
  have hx0_nonneg : 0 ≤ Real.pi / (2 * (n : ℝ)) := by positivity
  have hx0_hi : Real.pi / (2 * (n : ℝ)) ≤ Real.pi / 2 := hφ_lo.trans hφ_hi
  have hjordan := Real.mul_le_sin hx0_nonneg hx0_hi
  have hcancel : 2 / Real.pi * (Real.pi / (2 * (n : ℝ))) = 1 / (n : ℝ) := by
    field_simp [Real.pi_ne_zero, hn_pos.ne']
  rw [hcancel] at hjordan
  rw [hsin_eq]
  exact hjordan.trans
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hφ_hi hφ_lo)

private lemma skewShiftRoot_one_sub_and_add_sq (n : ℕ) (r : Fin n) :
    let θ : ℝ := (2 * (r.val : ℝ) + 1) * Real.pi / (n : ℝ)
    (1 - skewShiftRoot n r) ^ 2 = ((-2 * (1 - Real.cos θ) : ℝ) : ℂ) * skewShiftRoot n r ∧
      (1 + skewShiftRoot n r) ^ 2 = ((2 * (1 + Real.cos θ) : ℝ) : ℂ) * skewShiftRoot n r := by
  intro θ
  let c : ℂ := (Real.cos θ : ℂ)
  let s : ℂ := (Real.sin θ : ℂ)
  have hz : skewShiftRoot n r = c + s * Complex.I := by
    rw [skewShiftRoot_def, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hc1 : ((-2 * (1 - Real.cos θ) : ℝ) : ℂ) = -2 * (1 - c) := by
    dsimp only [c]; push_cast [-Complex.ofReal_cos]; ring
  have hc2 : ((2 * (1 + Real.cos θ) : ℝ) : ℂ) = 2 * (1 + c) := by
    dsimp only [c]; push_cast [-Complex.ofReal_cos]; ring
  rw [hz, hc1, hc2]
  constructor
  · linear_combination -hcs + s ^ 2 * hI2
  · linear_combination -hcs + s ^ 2 * hI2

/-- At every skew-circulant eigenvalue `skewShiftRoot n r`, `vandermondeQuadQ₀` is nonvanishing. -/
theorem aeval_skewShiftRoot_vandermondeQuadQ₀_ne_zero (n : ℕ) (r : Fin n) :
    Polynomial.aeval (skewShiftRoot n r) vandermondeQuadQ₀ ≠ 0 := by
  let θ : ℝ := (2 * (r.val : ℝ) + 1) * Real.pi / (n : ℝ)
  obtain ⟨hsub, hadd⟩ := skewShiftRoot_one_sub_and_add_sq n r
  change (1 - skewShiftRoot n r) ^ 2 =
    ((-2 * (1 - Real.cos θ) : ℝ) : ℂ) * skewShiftRoot n r at hsub
  change (1 + skewShiftRoot n r) ^ 2 =
    ((2 * (1 + Real.cos θ) : ℝ) : ℂ) * skewShiftRoot n r at hadd
  have hval : Polynomial.aeval (skewShiftRoot n r) vandermondeQuadQ₀ =
      ((6 + 2 * Real.cos θ : ℝ) : ℂ) * skewShiftRoot n r := by
    rw [vandermondeQuadQ₀_def]
    simp only [map_sub, map_mul, Polynomial.aeval_C, map_pow, map_add, map_one, Polynomial.aeval_X,
      RCLike.algebraMap_eq_ofReal, hsub, hadd]
    push_cast [-Complex.ofReal_cos]
    ring
  rw [hval]
  have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have h6 : (6 + 2 * Real.cos θ : ℝ) ≠ 0 := by linarith
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr h6) (Complex.exp_ne_zero _)

/-- **Unit-Circle Spectral Separation.** For `2 ≤ n` and every `r : Fin n`, there exists a real
`μ ∈ [1 / (16 * n ^ 2), 2]` such that `aeval (skewShiftRoot n r) (vandermondeQuadP₀ n) =
(-μ : ℂ) * aeval (skewShiftRoot n r) vandermondeQuadQ₀`. -/
theorem exists_skewShiftRoot_quad_ratio_mem_Icc {n : ℕ} (hn : 2 ≤ n) (r : Fin n) :
    ∃ μ : ℝ, μ ∈ Set.Icc (1 / (16 * (n : ℝ) ^ 2)) 2 ∧
      Polynomial.aeval (skewShiftRoot n r) (vandermondeQuadP₀ n) =
        ((-μ : ℝ) : ℂ) * Polynomial.aeval (skewShiftRoot n r) vandermondeQuadQ₀ := by
  let θ : ℝ := (2 * (r.val : ℝ) + 1) * Real.pi / (n : ℝ)
  let δ : ℝ := 1 / (n : ℝ) ^ 2
  let μ : ℝ := (2 * (1 - Real.cos θ) - δ * (1 + Real.cos θ)) / (6 + 2 * Real.cos θ)
  have hcos_lo : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hcos_hi : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hden_pos : 0 < 6 + 2 * Real.cos θ := by linarith
  have hden_hi : 6 + 2 * Real.cos θ ≤ 8 := by linarith
  have hsin_half := inv_le_sin_half_skewShiftAngle hn r
  have hone_sub_cos : 2 * δ ≤ 1 - Real.cos θ := by
    have hcos_two : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
      rw [Real.cos_two_mul', ← sub_eq_iff_eq_add'.mpr (Real.cos_sq_add_sin_sq (θ / 2)).symm]
      ring
    have hsin_sq : δ ≤ Real.sin (θ / 2) ^ 2 := by
      have h0 : 0 ≤ 1 / (n : ℝ) := by positivity
      simpa only [δ, one_div, inv_pow] using pow_le_pow_left₀ h0 hsin_half 2
    linarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨μ, ⟨?_, ?_⟩, ?_⟩
  · dsimp only [μ]
    rw [le_div_iff₀ hden_pos]
    have ha_eq : 1 / (16 * (n : ℝ) ^ 2) = δ / 16 := by dsimp only [δ]; ring
    rw [ha_eq]
    nlinarith
  · dsimp only [μ]
    rw [div_le_iff₀ hden_pos]
    have hδ1 : 0 ≤ δ * (1 + Real.cos θ) := mul_nonneg hδ_pos.le (by linarith)
    linarith
  · obtain ⟨hsub, hadd⟩ := skewShiftRoot_one_sub_and_add_sq n r
    change (1 - skewShiftRoot n r) ^ 2 =
      ((-2 * (1 - Real.cos θ) : ℝ) : ℂ) * skewShiftRoot n r at hsub
    change (1 + skewShiftRoot n r) ^ 2 =
      ((2 * (1 + Real.cos θ) : ℝ) : ℂ) * skewShiftRoot n r at hadd
    have hQ : Polynomial.aeval (skewShiftRoot n r) vandermondeQuadQ₀ =
        ((6 + 2 * Real.cos θ : ℝ) : ℂ) * skewShiftRoot n r := by
      rw [vandermondeQuadQ₀_def]
      simp only [map_sub, map_mul, Polynomial.aeval_C, map_pow, map_add, map_one,
        Polynomial.aeval_X, RCLike.algebraMap_eq_ofReal, hsub, hadd]
      push_cast [-Complex.ofReal_cos]
      ring
    have hP : Polynomial.aeval (skewShiftRoot n r) (vandermondeQuadP₀ n) =
        ((-(2 * (1 - Real.cos θ) - δ * (1 + Real.cos θ)) : ℝ) : ℂ) * skewShiftRoot n r := by
      rw [vandermondeQuadP₀_def]
      simp only [map_add, map_mul, Polynomial.aeval_C, map_pow, map_sub, map_one,
        Polynomial.aeval_X, RCLike.algebraMap_eq_ofReal, hsub, hadd]
      have hδ2 : (1 / (2 * (n : ℝ) ^ 2) : ℝ) = δ / 2 := by dsimp only [δ]; ring
      rw [hδ2]
      dsimp only [θ, δ]
      push_cast [-Complex.ofReal_cos]
      ring
    rw [hP, hQ]
    have hμ_cancel : (-μ) * (6 + 2 * Real.cos θ) =
        -(2 * (1 - Real.cos θ) - δ * (1 + Real.cos θ)) := by
      dsimp only [μ]
      field_simp [hden_pos.ne']
    rw [← mul_assoc]
    congr 1
    exact_mod_cast hμ_cancel.symm

/-- Number of geometric ADI shifts `p = ⌈log(32 * n ^ 2)⌉₊` per cycle at dimension `n`. -/
noncomputable def vandermondeAdiSteps (n : ℕ) : ℕ :=
  ⌈Real.log (32 * (n : ℝ) ^ 2)⌉₊

/-- Definitional formula for `Matrix.vandermondeAdiSteps`. -/
theorem vandermondeAdiSteps_def (n : ℕ) :
    vandermondeAdiSteps n = ⌈Real.log (32 * (n : ℝ) ^ 2)⌉₊ := rfl

/-- For `2 ≤ n`, `1 ≤ vandermondeAdiSteps n`. -/
theorem one_le_vandermondeAdiSteps {n : ℕ} (hn : 2 ≤ n) : 1 ≤ vandermondeAdiSteps n := by
  rw [vandermondeAdiSteps_def]
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hgt1 : (1 : ℝ) < 32 * (n : ℝ) ^ 2 := by nlinarith
  exact Nat.ceil_pos.mpr (Real.log_pos hgt1)

/-- For `2 ≤ n`, `(vandermondeAdiSteps n : ℝ) ≤ 9 * Real.log n`. -/
theorem vandermondeAdiSteps_le_nine_mul_log {n : ℕ} (hn : 2 ≤ n) :
    (vandermondeAdiSteps n : ℝ) ≤ 9 * Real.log (n : ℝ) := by
  rw [vandermondeAdiSteps_def]
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans_le' (by norm_num)
  have hlogn : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_real
  have hpow5 : (32 : ℝ) ≤ (n : ℝ) ^ 5 := by
    calc
      (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
      _ ≤ (n : ℝ) ^ 5 := pow_le_pow_left₀ zero_le_two hn_real 5
  have h32_le : 32 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 7 := by
    calc
      32 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 5 * (n : ℝ) ^ 2 := by gcongr
      _ = (n : ℝ) ^ 7 := by ring
  have hlog_le : Real.log (32 * (n : ℝ) ^ 2) ≤ 7 * Real.log (n : ℝ) := by
    calc
      Real.log (32 * (n : ℝ) ^ 2) ≤ Real.log ((n : ℝ) ^ 7) :=
        Real.log_le_log (by positivity) h32_le
      _ = 7 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hgt1 : (1 : ℝ) < 32 * (n : ℝ) ^ 2 := by nlinarith
  have hceil : (⌈Real.log (32 * (n : ℝ) ^ 2)⌉₊ : ℝ) < Real.log (32 * (n : ℝ) ^ 2) + 1 :=
    Nat.ceil_lt_add_one (Real.log_pos hgt1).le
  linarith

/-- The `r`-th geometric ADI shift `β_r = (1 / (16 * n ^ 2)) * exp(r + 1 / 2)`. -/
noncomputable def vandermondeAdiShift (n : ℕ) (r : Fin (vandermondeAdiSteps n)) : ℝ :=
  (1 / (16 * (n : ℝ) ^ 2)) * Real.exp ((r.val : ℝ) + 1 / 2)

/-- Definitional formula for `Matrix.vandermondeAdiShift`. -/
theorem vandermondeAdiShift_def (n : ℕ) (r : Fin (vandermondeAdiSteps n)) :
    vandermondeAdiShift n r = (1 / (16 * (n : ℝ) ^ 2)) * Real.exp ((r.val : ℝ) + 1 / 2) := rfl

/-- For `2 ≤ n`, every ADI shift `vandermondeAdiShift n r` is strictly positive. -/
theorem vandermondeAdiShift_pos {n : ℕ} (hn : 2 ≤ n) (r : Fin (vandermondeAdiSteps n)) :
    0 < vandermondeAdiShift n r := by
  rw [vandermondeAdiShift_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  positivity

private lemma exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
    rw [sq, ← Real.exp_add]
    norm_num
    exact Real.exp_one_lt_d9.trans (by norm_num)
  nlinarith [(Real.exp_pos (1 / 2 : ℝ)).le]

/-- **Uniform Rational ADI Contraction on `[1 / (16 * n ^ 2), 2]`.** For `2 ≤ n` and every
`lam ∈ [1 / (16 * n ^ 2), 2]`, the product of `|lam - β_r| / (lam + β_r)` over all `p` shifts is
at most `1 / 3`. -/
theorem prod_abs_sub_div_add_vandermondeAdiShift_le {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (1 / (16 * (n : ℝ) ^ 2)) 2) :
    ∏ r : Fin (vandermondeAdiSteps n),
        |lam - vandermondeAdiShift n r| / (lam + vandermondeAdiShift n r) ≤ 1 / 3 := by
  let a : ℝ := 1 / (16 * (n : ℝ) ^ 2)
  let p : ℕ := vandermondeAdiSteps n
  have hp1 : 1 ≤ p := one_le_vandermondeAdiSteps hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  obtain ⟨hlo, hhi⟩ := hlam
  change a ≤ lam at hlo
  have hlam_pos : 0 < lam := ha_pos.trans_le hlo
  let u : ℝ := Real.log (lam / a)
  have hu0 : 0 ≤ u := Real.log_nonneg ((one_le_div ha_pos).mpr hlo)
  have hu_le_p : u ≤ (p : ℝ) := by
    have hdiv : lam / a ≤ 32 * (n : ℝ) ^ 2 := by
      dsimp only [a]
      rw [div_le_iff₀ ha_pos]
      have hrew : 32 * (n : ℝ) ^ 2 * (1 / (16 * (n : ℝ) ^ 2)) = 2 := by
        field_simp [hn_pos.ne']
        ring
      linarith
    calc
      u ≤ Real.log (32 * (n : ℝ) ^ 2) := Real.log_le_log (div_pos hlam_pos ha_pos) hdiv
      _ ≤ (p : ℝ) := Nat.le_ceil _
  let k_nat : ℕ := min (p - 1) ⌊u⌋₊
  let r₀ : Fin p := ⟨k_nat, by omega⟩
  have hdist : |u - ((k_nat : ℝ) + 1 / 2)| ≤ 1 / 2 := by
    by_cases hk : ⌊u⌋₊ ≤ p - 1
    · rw [show k_nat = ⌊u⌋₊ from min_eq_right hk, abs_le]
      have h1 := Nat.floor_le hu0
      have h2 := Nat.lt_floor_add_one u
      constructor <;> linarith
    · have hk_eq : k_nat = p - 1 := min_eq_left (by omega)
      have hp_le_fl : p ≤ ⌊u⌋₊ := by omega
      have hp_le_u : (p : ℝ) ≤ u :=
        (show (p : ℝ) ≤ (⌊u⌋₊ : ℝ) by exact_mod_cast hp_le_fl).trans (Nat.floor_le hu0)
      have hu_eq : u = (p : ℝ) := le_antisymm hu_le_p hp_le_u
      have hk_cast : (k_nat : ℝ) = (p : ℝ) - 1 := by
        rw [hk_eq, Nat.cast_sub hp1, Nat.cast_one]
      rw [hu_eq, hk_cast, abs_le]
      constructor <;> linarith
  have hr₀_le : |lam - vandermondeAdiShift n r₀| / (lam + vandermondeAdiShift n r₀) ≤ 1 / 3 := by
    have hβ_pos := vandermondeAdiShift_pos hn r₀
    have hlog_eq : Real.log (lam / vandermondeAdiShift n r₀) = u - ((k_nat : ℝ) + 1 / 2) := by
      have hdiv_eq : lam / vandermondeAdiShift n r₀ =
          (lam / a) / Real.exp ((k_nat : ℝ) + 1 / 2) := by
        rw [vandermondeAdiShift_def]
        dsimp only [a, r₀]
        ring
      rw [hdiv_eq, Real.log_div (div_pos hlam_pos ha_pos).ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [← hlog_eq] at hdist
    obtain ⟨hlog_lo, hlog_hi⟩ := abs_le.mp hdist
    have hrat1 : lam / vandermondeAdiShift n r₀ ≤ 2 := by
      calc
        lam / vandermondeAdiShift n r₀ =
            Real.exp (Real.log (lam / vandermondeAdiShift n r₀)) :=
          (Real.exp_log (div_pos hlam_pos hβ_pos)).symm
        _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hlog_hi
        _ ≤ 2 := exp_half_lt_two.le
    have hrat2 : vandermondeAdiShift n r₀ / lam ≤ 2 := by
      have hlog_inv : Real.log (vandermondeAdiShift n r₀ / lam) ≤ 1 / 2 := by
        rw [Real.log_div hβ_pos.ne' hlam_pos.ne']
        rw [Real.log_div hlam_pos.ne' hβ_pos.ne'] at hlog_lo
        linarith
      calc
        vandermondeAdiShift n r₀ / lam =
            Real.exp (Real.log (vandermondeAdiShift n r₀ / lam)) :=
          (Real.exp_log (div_pos hβ_pos hlam_pos)).symm
        _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hlog_inv
        _ ≤ 2 := exp_half_lt_two.le
    have hb1 : lam ≤ 2 * vandermondeAdiShift n r₀ := (div_le_iff₀ hβ_pos).mp hrat1
    have hb2 : vandermondeAdiShift n r₀ ≤ 2 * lam := (div_le_iff₀ hlam_pos).mp hrat2
    have hsum : 0 < lam + vandermondeAdiShift n r₀ := by linarith
    rw [div_le_iff₀ hsum, abs_le]
    constructor <;> linarith
  have hunit : ∀ r : Fin p,
      |lam - vandermondeAdiShift n r| / (lam + vandermondeAdiShift n r) ≤ 1 := fun r ↦ by
    have hβ := vandermondeAdiShift_pos hn r
    have hsum : 0 < lam + vandermondeAdiShift n r := by linarith
    rw [div_le_one hsum, abs_le]
    constructor <;> linarith
  have hnonneg : ∀ r : Fin p,
      0 ≤ |lam - vandermondeAdiShift n r| / (lam + vandermondeAdiShift n r) := fun r ↦
    div_nonneg (abs_nonneg _) (add_pos hlam_pos (vandermondeAdiShift_pos hn r)).le
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
  have herase : ∏ r ∈ Finset.univ.erase r₀,
      |lam - vandermondeAdiShift n r| / (lam + vandermondeAdiShift n r) ≤ 1 :=
    Finset.prod_le_one₀ (fun r _ ↦ hnonneg r) (fun r _ ↦ hunit r)
  calc
    (|lam - vandermondeAdiShift n r₀| / (lam + vandermondeAdiShift n r₀)) *
        ∏ r ∈ Finset.univ.erase r₀,
          |lam - vandermondeAdiShift n r| / (lam + vandermondeAdiShift n r) ≤ (1 / 3) * 1 :=
      mul_le_mul hr₀_le herase (Finset.prod_nonneg fun r _ ↦ hnonneg r) (by norm_num)
    _ = 1 / 3 := mul_one _

end QuadRationalAndADI

end Matrix
