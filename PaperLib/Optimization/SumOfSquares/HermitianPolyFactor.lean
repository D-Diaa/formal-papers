module

public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Order

/-!
# Hermitian Complex Univariate Polynomial Matrix Factorization

This module develops the complex Hermitian univariate polynomial matrix factorization engine
underlying the Djoković (1976) and Choi–Lam–Reznick (1980, Section 7) univariate symmetric
polynomial matrix sum-of-squares theorem:

1. **Coefficient-conjugation involution (`polyStar`) and matrix adjoint (`matPolyStar`)**:
   - `polyStar : ℂ[X] →+* ℂ[X]` conjugates coefficients entrywise (`∑ a_k X^k ↦ ∑ conj(a_k) X^k`),
     satisfying `(polyStar p).eval (t : ℂ) = star (p.eval (t : ℂ))` for all `t : ℝ`.
   - `matPolyStar (M : Matrix m n ℂ[X]) := (M.map polyStar)ᵀ` is the Hermitian adjoint on complex
     polynomial matrices, satisfying `(matPolyStar M).map (eval (t : ℂ)) = (M.map (eval (t : ℂ)))ᴴ`.
2. **Hermitian Polynomial Matrix Factorization (`exists_matPolyStar_mul_self_of_posDef_eval`)**:
   - Every Hermitian polynomial matrix `M : Matrix (Fin n) (Fin n) ℂ[X]` (`matPolyStar M = M`)
     whose evaluations `(M.map (Polynomial.eval (t : ℂ))).PosDef` are strictly positive definite at
     all real points `t : ℝ` factors as `M = matPolyStar W * W` for some
     `W : Matrix (Fin n) (Fin n) ℂ[X]`.
   - Proved by well-founded induction on the lexicographic pair
     `(M.det.natDegree, ∑ i, (M i i).natDegree)` via unimodular degree-reduction when the weighted
     leading matrix is singular and conjugate-root extraction when `M.det` has nonreal roots.

## Main declarations

- `Optimization.SumOfSquares.polyStar`,
  `Optimization.SumOfSquares.eval_polyStar`,
  `Optimization.SumOfSquares.eval_ofReal_polyStar`.
- `Optimization.SumOfSquares.matPolyStar`,
  `Optimization.SumOfSquares.map_eval_ofReal_matPolyStar`,
  `Optimization.SumOfSquares.det_matPolyStar`.
- `Optimization.SumOfSquares.exists_matPolyStar_mul_self_of_posDef_eval`.
-/

@[expose] public section

open Polynomial
open scoped Matrix ComplexOrder

namespace Optimization.SumOfSquares

/-! ### Coefficient conjugation and Hermitian adjoint for complex polynomial matrices -/

section ComplexPolyAdjoint

/-- Coefficient-wise complex conjugation `∑ a_k X^k ↦ ∑ conj(a_k) X^k` as a ring endomorphism of
`ℂ[X]`. On the real line, `(polyStar p).eval (t : ℂ) = star (p.eval (t : ℂ))`. -/
noncomputable def polyStar : ℂ[X] →+* ℂ[X] :=
  Polynomial.mapRingHom (starRingEnd ℂ)

/-- Definitional formula for `Optimization.SumOfSquares.polyStar`. -/
theorem polyStar_def : polyStar = Polynomial.mapRingHom (starRingEnd ℂ) := rfl

@[simp] lemma coeff_polyStar (p : ℂ[X]) (k : ℕ) :
    (polyStar p).coeff k = star (p.coeff k) := by
  simp [polyStar]

@[simp] lemma polyStar_polyStar (p : ℂ[X]) : polyStar (polyStar p) = p := by
  ext k
  simp

@[simp] lemma polyStar_C (z : ℂ) : polyStar (C z) = C (star z) := by
  ext k
  simp only [coeff_polyStar, coeff_C]
  split_ifs <;> simp

@[simp] lemma polyStar_X : polyStar X = X := by
  ext k
  simp [coeff_X]

@[simp] lemma polyStar_monomial (k : ℕ) (z : ℂ) :
    polyStar (monomial k z) = monomial k (star z) := by
  ext m
  by_cases h : k = m <;> simp [coeff_polyStar, coeff_monomial, h]

@[simp] lemma natDegree_polyStar (p : ℂ[X]) : (polyStar p).natDegree = p.natDegree := by
  exact natDegree_map_eq_of_injective (RingHom.injective (starRingEnd ℂ)) p

/-- Evaluating `polyStar p` at `z : ℂ` conjugates `p.eval (star z)`. -/
theorem eval_polyStar (p : ℂ[X]) (z : ℂ) :
    (polyStar p).eval z = star (p.eval (star z)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, eval_add, hp, hq, star_add]
  | monomial k a =>
    simp only [polyStar_monomial, eval_monomial, star_mul, star_pow, star_star, mul_comm]

/-- Evaluating `polyStar p` at a real point `(t : ℂ)` equals `star (p.eval (t : ℂ))`. -/
theorem eval_ofReal_polyStar (p : ℂ[X]) (t : ℝ) :
    (polyStar p).eval (t : ℂ) = star (p.eval (t : ℂ)) := by
  rw [eval_polyStar, Complex.star_def, Complex.conj_ofReal]

/-- Hermitian conjugate transpose `M† := (M.map polyStar)ᵀ` for complex polynomial matrices. -/
noncomputable def matPolyStar {m n : Type*} (M : Matrix m n ℂ[X]) : Matrix n m ℂ[X] :=
  (M.map polyStar)ᵀ

/-- Definitional formula for `Optimization.SumOfSquares.matPolyStar`. -/
theorem matPolyStar_def {m n : Type*} (M : Matrix m n ℂ[X]) :
    matPolyStar M = (M.map polyStar)ᵀ := rfl

@[simp] lemma matPolyStar_apply {m n : Type*} (M : Matrix m n ℂ[X]) (i : n) (j : m) :
    matPolyStar M i j = polyStar (M j i) := rfl

@[simp] lemma matPolyStar_matPolyStar {m n : Type*} (M : Matrix m n ℂ[X]) :
    matPolyStar (matPolyStar M) = M := by
  ext i j
  simp

@[simp] lemma matPolyStar_add {m n : Type*} (A B : Matrix m n ℂ[X]) :
    matPolyStar (A + B) = matPolyStar A + matPolyStar B := by
  ext i j
  simp

@[simp] lemma matPolyStar_mul {l m n : Type*} [Fintype m]
    (A : Matrix l m ℂ[X]) (B : Matrix m n ℂ[X]) :
    matPolyStar (A * B) = matPolyStar B * matPolyStar A := by
  ext i j
  simp only [matPolyStar_apply, Matrix.mul_apply, map_sum, map_mul, mul_comm]

@[simp] lemma matPolyStar_one {n : Type*} [DecidableEq n] :
    matPolyStar (1 : Matrix n n ℂ[X]) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

@[simp] lemma matPolyStar_map_C {m n : Type*} (P : Matrix m n ℂ) :
    matPolyStar (P.map C) = Pᴴ.map C := by
  ext i j
  simp

/-- At every real point `t : ℝ`, evaluating `matPolyStar M` gives the conjugate transpose of
evaluating `M`. -/
theorem map_eval_ofReal_matPolyStar {m n : Type*} (M : Matrix m n ℂ[X]) (t : ℝ) :
    (matPolyStar M).map (eval (t : ℂ)) = (M.map (eval (t : ℂ)))ᴴ := by
  ext i j
  simp [eval_ofReal_polyStar]

/-- The determinant of `matPolyStar M` is `polyStar M.det`. -/
theorem det_matPolyStar {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ[X]) :
    (matPolyStar M).det = polyStar M.det := by
  rw [matPolyStar_def, Matrix.det_transpose]
  exact (polyStar.map_det M).symm

end ComplexPolyAdjoint

/-! ### Hermitian complex polynomial matrix factorization engine -/

section ComplexHermitianEngine

open Filter Topology

private lemma tendsto_sum_finset {ι α M : Type*} [TopologicalSpace M] [AddCommMonoid M]
    [ContinuousAdd M] {l : Filter α} {s : Finset ι} {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma norm_eval_le_of_natDegree_le (p : ℂ[X]) (m : ℕ) (hm : p.natDegree ≤ m) :
    ∃ B : ℝ, ∀ t : ℝ, 1 ≤ t → ‖p.eval (t : ℂ)‖ ≤ B * t ^ m := by
  refine ⟨∑ i ∈ Finset.range (m + 1), ‖p.coeff i‖, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hev : p.eval (t : ℂ) = ∑ i ∈ Finset.range (m + 1), p.coeff i * (t : ℂ) ^ i := by
    change (evalRingHom (t : ℂ)) p = _
    conv_lhs => rw [p.as_sum_range' (m + 1) (Nat.lt_succ_of_le hm)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ eval_monomial
  rw [hev, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [Finset.mem_range_succ_iff] at hi
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hi) (norm_nonneg _)

private lemma natDegree_le_of_norm_eval_le (p : ℂ[X]) (m : ℕ)
    (h : ∃ B : ℝ, ∀ t : ℝ, 1 ≤ t → ‖p.eval (t : ℂ)‖ ≤ B * t ^ m) :
    p.natDegree ≤ m := by
  by_contra! hlt
  have hp0 : p ≠ 0 := by rintro rfl; simp at hlt
  have hc0 : 0 < ‖p.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp0)
  let d := p.natDegree
  let q : ℂ[X] := p.eraseLead
  have hqp : p = q + monomial d p.leadingCoeff :=
    (eraseLead_add_monomial_natDegree_leadingCoeff p).symm
  have hqd : q.natDegree ≤ d - 1 := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hlt' := (eraseLead_natDegree_lt_or_eraseLead_eq_zero p).resolve_right hq0
      change q.natDegree < d at hlt'
      omega
  obtain ⟨Bq, hBq⟩ := norm_eval_le_of_natDegree_le q (d - 1) hqd
  obtain ⟨B, hB⟩ := h
  let t : ℝ := max 1 ((max 0 B + max 0 Bq + 1) / ‖p.leadingCoeff‖)
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have htev : p.eval (t : ℂ) = q.eval (t : ℂ) + p.leadingCoeff * (t : ℂ) ^ d := by
    conv_lhs => rw [hqp]
    rw [eval_add, eval_monomial]
  have htri : ‖p.leadingCoeff‖ * t ^ d ≤ ‖p.eval (t : ℂ)‖ + ‖q.eval (t : ℂ)‖ := by
    have hsub : p.leadingCoeff * (t : ℂ) ^ d = p.eval (t : ℂ) - q.eval (t : ℂ) := by
      linear_combination -htev
    have hn : ‖p.leadingCoeff * (t : ℂ) ^ d‖ = ‖p.leadingCoeff‖ * t ^ d := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    rw [← hn, hsub]
    exact norm_sub_le _ _
  have hpow_m : t ^ m ≤ t ^ (d - 1) := pow_le_pow_right₀ ht1 (by change m < d at hlt; omega)
  have hbound1 : ‖p.eval (t : ℂ)‖ ≤ max 0 B * t ^ (d - 1) :=
    (hB t ht1).trans <|
      mul_le_mul (le_max_right 0 B) hpow_m (pow_nonneg ht0.le m) (le_max_left 0 B)
  have hbound2 : ‖q.eval (t : ℂ)‖ ≤ max 0 Bq * t ^ (d - 1) :=
    (hBq t ht1).trans <| mul_le_mul_of_nonneg_right (le_max_right 0 Bq) (pow_nonneg ht0.le _)
  have hsum_le : ‖p.leadingCoeff‖ * (t * t ^ (d - 1)) ≤ (max 0 B + max 0 Bq) * t ^ (d - 1) := by
    have hd_pow : t ^ d = t * t ^ (d - 1) := by
      conv_lhs => rw [show d = 1 + (d - 1) by change m < d at hlt; omega, pow_add, pow_one]
    rw [← hd_pow]
    linarith [htri, hbound1, hbound2]
  have htd1_pos : 0 < t ^ (d - 1) := pow_pos ht0 (d - 1)
  have htge : max 0 B + max 0 Bq + 1 ≤ ‖p.leadingCoeff‖ * t :=
    (div_le_iff₀' hc0).mp (le_max_right _ _)
  nlinarith

private lemma even_natDegree_of_polyStar_eq_of_eval_pos (p : ℂ[X]) (hstar : polyStar p = p)
    (hpos : ∀ t : ℝ, 0 < (p.eval (t : ℂ)).re) :
    Even p.natDegree := by
  by_contra hodd
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hk
    omega
  have hc_star : star p.leadingCoeff = p.leadingCoeff := by
    have := congrArg (fun f : ℂ[X] ↦ f.coeff p.natDegree) hstar
    simpa only [coeff_polyStar, coeff_natDegree] using this
  have hc_im : p.leadingCoeff.im = 0 := Complex.conj_eq_iff_im.mp hc_star
  have hc_re_ne : p.leadingCoeff.re ≠ 0 := by
    intro hre
    exact leadingCoeff_ne_zero.mpr hp0 (Complex.ext hre hc_im)
  let q : ℂ[X] := p.eraseLead
  have hqp : p = q + monomial p.natDegree p.leadingCoeff :=
    (eraseLead_add_monomial_natDegree_leadingCoeff p).symm
  have hqd : q.natDegree ≤ 2 * k := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hlt := (eraseLead_natDegree_lt_or_eraseLead_eq_zero p).resolve_right hq0
      change q.natDegree < p.natDegree at hlt
      omega
  let B : ℝ := ∑ i ∈ Finset.range (2 * k + 1), ‖q.coeff i‖
  have hq_bound : ∀ x : ℝ, 1 ≤ |x| → ‖q.eval (x : ℂ)‖ ≤ B * |x| ^ (2 * k) := by
    intro x hx
    have hev : q.eval (x : ℂ) = ∑ i ∈ Finset.range (2 * k + 1), q.coeff i * (x : ℂ) ^ i := by
      change (evalRingHom (x : ℂ)) q = _
      conv_lhs => rw [q.as_sum_range' (2 * k + 1) (Nat.lt_succ_of_le hqd)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ eval_monomial
    rw [hev, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [Finset.mem_range_succ_iff] at hi
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hi) (norm_nonneg _)
  let M : ℝ := max 1 ((B + 1) / |p.leadingCoeff.re|)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hMB : B + 1 ≤ |p.leadingCoeff.re| * M :=
    (div_le_iff₀' (abs_pos.mpr hc_re_ne)).mp (le_max_right _ _)
  have hpow_pos : 0 < M ^ (2 * k) := pow_pos hM0 _
  rcases lt_or_gt_of_ne hc_re_ne with hneg | hpos_lc
  · have hev : (p.eval (M : ℂ)).re =
        (q.eval (M : ℂ)).re + p.leadingCoeff.re * M * M ^ (2 * k) := by
      have hpM : p.eval (M : ℂ) =
          q.eval (M : ℂ) + p.leadingCoeff * ((M ^ (2 * k + 1) : ℝ) : ℂ) := by
        conv_lhs => rw [hqp]
        rw [eval_add, eval_monomial, hk, Complex.ofReal_pow]
      rw [hpM, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, pow_succ]
      ring
    have hqb : (q.eval (M : ℂ)).re ≤ B * M ^ (2 * k) := by
      have hb := hq_bound M (by rwa [abs_of_pos hM0])
      rw [abs_of_pos hM0] at hb
      exact (Complex.re_le_norm _).trans hb
    have hlc : |p.leadingCoeff.re| = -p.leadingCoeff.re := abs_of_neg hneg
    have hp_pos := hpos M
    have hMB' : B + 1 ≤ -p.leadingCoeff.re * M := by rwa [hlc] at hMB
    have hmul_le : (B + 1) * M ^ (2 * k) ≤ (-p.leadingCoeff.re * M) * M ^ (2 * k) :=
      mul_le_mul_of_nonneg_right hMB' hpow_pos.le
    linarith
  · have hev : (p.eval ((-M : ℝ) : ℂ)).re =
        (q.eval ((-M : ℝ) : ℂ)).re - p.leadingCoeff.re * M * M ^ (2 * k) := by
      have hpM : p.eval ((-M : ℝ) : ℂ) =
          q.eval ((-M : ℝ) : ℂ) + p.leadingCoeff * (((-M) ^ (2 * k + 1) : ℝ) : ℂ) := by
        conv_lhs => rw [hqp]
        rw [eval_add, eval_monomial, hk, Complex.ofReal_pow]
      have hpow_neg : (-M) ^ (2 * k + 1) = -(M * M ^ (2 * k)) := by
        rw [pow_succ, Even.neg_pow ⟨k, two_mul k⟩]
        ring
      rw [hpM, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, hpow_neg]
      ring
    have hqb : (q.eval ((-M : ℝ) : ℂ)).re ≤ B * M ^ (2 * k) := by
      have habs : |-M| = M := by rw [abs_neg, abs_of_pos hM0]
      have hb := hq_bound (-M) (by rwa [habs])
      rw [habs] at hb
      exact (Complex.re_le_norm _).trans hb
    have hlc : |p.leadingCoeff.re| = p.leadingCoeff.re := abs_of_pos hpos_lc
    have hp_pos := hpos (-M)
    have hMB' : B + 1 ≤ p.leadingCoeff.re * M := by rwa [hlc] at hMB
    have hmul_le : (B + 1) * M ^ (2 * k) ≤ (p.leadingCoeff.re * M) * M ^ (2 * k) :=
      mul_le_mul_of_nonneg_right hMB' hpow_pos.le
    linarith

private lemma norm_entry_sq_le_diag_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (i j : Fin n) :
    ‖A i j‖ ^ 2 ≤ (A i i).re * (A j j).re := by
  by_cases hij : i = j
  · subst hij
    have hdiag : 0 ≤ A i i := hA.diag_nonneg
    rw [Complex.le_def] at hdiag
    have him : (A i i).im = 0 := hdiag.2.symm
    have hre : 0 ≤ (A i i).re := hdiag.1
    have hnorm : ‖A i i‖ = (A i i).re := by
      have heq : A i i = ((A i i).re : ℂ) := by
        conv_lhs => rw [← Complex.re_add_im (A i i)]
        rw [him, Complex.ofReal_zero, zero_mul, add_zero]
      conv_lhs => rw [heq]
      rw [Complex.norm_real, Real.norm_of_nonneg hre]
    rw [hnorm, sq]
  · by_cases haij : A i j = 0
    · rw [haij, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (Complex.le_def.mp hA.diag_nonneg).1 (Complex.le_def.mp hA.diag_nonneg).1
    · have hji : A j i = star (A i j) := by
        have := congrFun (congrFun hA.isHermitian j) i
        simpa [Matrix.conjTranspose_apply] using this.symm
      have hquad : ∀ (u w : ℂ),
          0 ≤ (star u * (A i i * u + A i j * w) + star w * (A j i * u + A j j * w)).re := by
        intro u w
        let x : Fin n → ℂ := fun k ↦ if k = i then u else if k = j then w else 0
        have hnn := hA.re_dotProduct_nonneg x
        have hpair : ∀ f : Fin n → ℂ, (∀ k, k ≠ i → k ≠ j → f k = 0) →
            ∑ k : Fin n, f k = f i + f j := by
          intro f hf
          rw [← Finset.sum_pair hij]
          refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          exact hf k hk.1 hk.2
        have hexp : star x ⬝ᵥ A.mulVec x =
            star u * (A i i * u + A i j * w) + star w * (A j i * u + A j j * w) := by
          rw [dotProduct, hpair _ (fun k hki hkj ↦ by simp [x, hki, hkj])]
          simp only [Pi.star_apply, x, ↓reduceIte, Ne.symm hij, Matrix.mulVec, dotProduct]
          congr 1
          · congr 1
            rw [hpair _ (fun k hki hkj ↦ by simp [hki, hkj])]
            simp [Ne.symm hij]
          · congr 1
            rw [hpair _ (fun k hki hkj ↦ by simp [hki, hkj])]
            simp [Ne.symm hij]
        rwa [hexp] at hnn
      have hquad_real : ∀ t : ℝ,
          0 ≤ t ^ 2 * (A i i).re + 2 * t * ‖A i j‖ ^ 2 + (A j j).re * ‖A i j‖ ^ 2 := by
        intro t
        have h := hquad (t : ℂ) (star (A i j))
        have hrew : star (t : ℂ) * (A i i * (t : ℂ) + A i j * star (A i j)) +
            star (star (A i j)) * (A j i * (t : ℂ) + A j j * star (A i j)) =
            A i i * ((t ^ 2 : ℝ) : ℂ) + (((2 * t * ‖A i j‖ ^ 2 : ℝ) : ℂ)) +
              A j j * ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
          rw [hji, star_star]
          have hmul_star : A i j * star (A i j) = ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have hstar_t : star (t : ℂ) = (t : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal]
          rw [hstar_t]
          calc (t : ℂ) * (A i i * (t : ℂ) + A i j * star (A i j)) +
                A i j * (star (A i j) * (t : ℂ) + A j j * star (A i j))
              = A i i * (t : ℂ) ^ 2 + 2 * (t : ℂ) * (A i j * star (A i j)) +
                  A j j * (A i j * star (A i j)) := by ring
            _ = A i i * (t : ℂ) ^ 2 + 2 * (t : ℂ) * ((‖A i j‖ ^ 2 : ℝ) : ℂ) +
                  A j j * ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by rw [hmul_star]
            _ = _ := by push_cast; ring
        rw [hrew] at h
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero] at h
        linarith
      have hb_pos : 0 < ‖A i j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr haij)
      by_cases haii : (A i i).re = 0
      · have ht := hquad_real (-((A j j).re + 1))
        rw [haii, mul_zero, zero_add] at ht
        have hneg_prod : 2 * -((A j j).re + 1) * ‖A i j‖ ^ 2 + (A j j).re * ‖A i j‖ ^ 2 =
            -((A j j).re + 2) * ‖A i j‖ ^ 2 := by ring
        rw [hneg_prod] at ht
        have hj_nn : 0 ≤ (A j j).re := (Complex.le_def.mp hA.diag_nonneg).1
        have hpos_prod : 0 < ((A j j).re + 2) * ‖A i j‖ ^ 2 := mul_pos (by linarith) hb_pos
        linarith
      · have haii_pos : 0 < (A i i).re :=
          lt_of_le_of_ne (Complex.le_def.mp hA.diag_nonneg).1 (Ne.symm haii)
        have ht := hquad_real (-‖A i j‖ ^ 2 / (A i i).re)
        have hmul : 0 ≤ ((-‖A i j‖ ^ 2 / (A i i).re) ^ 2 * (A i i).re +
            2 * (-‖A i j‖ ^ 2 / (A i i).re) * ‖A i j‖ ^ 2 +
            (A j j).re * ‖A i j‖ ^ 2) * (A i i).re :=
          mul_nonneg ht haii_pos.le
        have hsimp : ((-‖A i j‖ ^ 2 / (A i i).re) ^ 2 * (A i i).re +
            2 * (-‖A i j‖ ^ 2 / (A i i).re) * ‖A i j‖ ^ 2 +
            (A j j).re * ‖A i j‖ ^ 2) * (A i i).re =
            ‖A i j‖ ^ 2 * ((A i i).re * (A j j).re - ‖A i j‖ ^ 2) := by
          field_simp [haii_pos.ne']
          ring
        rw [hsimp] at hmul
        nlinarith

private lemma tendsto_eval_div_pow_atTop (p : ℂ[X]) (m : ℕ) (hm : p.natDegree ≤ m) :
    Tendsto (fun t : ℝ ↦ p.eval (t : ℂ) / (t : ℂ) ^ m) atTop (𝓝 (p.coeff m)) := by
  have heq : (fun t : ℝ ↦ p.eval (t : ℂ) / (t : ℂ) ^ m) =
      fun t : ℝ ↦ ∑ i ∈ Finset.range (m + 1), p.coeff i * (t : ℂ) ^ i / (t : ℂ) ^ m := by
    ext t
    have hev : p.eval (t : ℂ) = (evalRingHom (t : ℂ)) p := rfl
    rw [hev]
    conv_lhs => rw [p.as_sum_range' (m + 1) (Nat.lt_succ_of_le hm)]
    rw [map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change eval (t : ℂ) (monomial i (p.coeff i)) / (t : ℂ) ^ m = _
    rw [eval_monomial]
  rw [heq]
  have h0 : p.coeff m = ∑ i ∈ Finset.range (m + 1), if i = m then p.coeff m else 0 := by
    rw [Finset.sum_ite_eq' (Finset.range (m + 1)) m]
    simp
  rw [h0]
  refine tendsto_sum_finset fun i hi ↦ ?_
  rw [Finset.mem_range_succ_iff] at hi
  by_cases him : i = m
  · subst him
    simp only [↓reduceIte]
    refine (tendsto_const_nhds (x := p.coeff i)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have ht0 : (t : ℂ) ^ i ≠ 0 := pow_ne_zero i (Complex.ofReal_ne_zero.mpr ht.ne')
    exact (mul_div_cancel_right₀ (p.coeff i) ht0).symm
  · simp only [him, ↓reduceIte]
    have hlt : i < m := lt_of_le_of_ne hi him
    have hsub : m - i ≠ 0 := Nat.sub_ne_zero_of_lt hlt
    have hinv : Tendsto (fun t : ℝ ↦ ((t : ℂ) ^ (m - i))⁻¹) atTop (𝓝 0) := by
      have hreal : Tendsto (fun t : ℝ ↦ (t ^ (m - i))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hsub)
      have hc : Tendsto (Complex.ofReal ∘ fun t : ℝ ↦ (t ^ (m - i))⁻¹)
          atTop (𝓝 (Complex.ofReal 0)) :=
        (Complex.continuous_ofReal.tendsto 0).comp hreal
      rw [Complex.ofReal_zero] at hc
      refine hc.congr fun t ↦ ?_
      simp [Function.comp_apply]
    have hm_mul : Tendsto (fun t : ℝ ↦ p.coeff i * ((t : ℂ) ^ (m - i))⁻¹) atTop (𝓝 0) := by
      simpa using hinv.const_mul (p.coeff i)
    refine hm_mul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hpow : (t : ℂ) ^ m = (t : ℂ) ^ i * (t : ℂ) ^ (m - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi]
    rw [hpow, div_eq_mul_inv, mul_inv, mul_assoc, ← mul_assoc ((t : ℂ) ^ i),
      mul_inv_cancel₀ (pow_ne_zero i ht0), one_mul]

private lemma prod_natDegree_le_coeff_eq {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (w : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ w i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, w i ∧
      (∏ i ∈ s, f i).coeff (∑ i ∈ s, w i) = ∏ i ∈ s, (f i).coeff (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hdeg_s, hcoeff_s⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hdeg_a : (f a).natDegree ≤ w a := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    refine ⟨natDegree_mul_le.trans (Nat.add_le_add hdeg_a hdeg_s), ?_⟩
    rw [coeff_mul]
    have hsingle : ∑ x ∈ Finset.antidiagonal (w a + ∑ i ∈ s, w i),
          (f a).coeff x.1 * (∏ i ∈ s, f i).coeff x.2 =
        (f a).coeff (w a) * (∏ i ∈ s, f i).coeff (∑ i ∈ s, w i) := by
      refine Finset.sum_eq_single (w a, ∑ i ∈ s, w i) (fun x hx hne ↦ ?_) (fun hmem ↦ ?_)
      · rw [Finset.mem_antidiagonal] at hx
        rcases lt_or_gt_of_ne (fun h1 ↦ hne (Prod.ext h1 (by omega))) with hlt | hgt
        · have hgt2 : ∑ i ∈ s, w i < x.2 := by omega
          rw [coeff_eq_zero_of_natDegree_lt (hdeg_s.trans_lt hgt2), mul_zero]
        · rw [coeff_eq_zero_of_natDegree_lt (hdeg_a.trans_lt hgt), zero_mul]
      · exact False.elim (hmem (Finset.mem_antidiagonal.mpr rfl))
    rw [hsingle, hcoeff_s]

private lemma coeff_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

private lemma map_eval_ofReal_conj {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℂ[X]) (t : ℝ) :
    (matPolyStar A * M * A).map (eval (t : ℂ)) =
      (A.map (eval (t : ℂ)))ᴴ * M.map (eval (t : ℂ)) * A.map (eval (t : ℂ)) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, matPolyStar_apply, Matrix.conjTranspose_apply]
  change (evalRingHom (t : ℂ)) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_sum]
  change _ = (∑ l, star ((A l i).eval (t : ℂ)) * (M l k).eval (t : ℂ)) * (A k j).eval (t : ℂ)
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_mul]
  change (polyStar (A l i)).eval (t : ℂ) * (M l k).eval (t : ℂ) = _
  rw [eval_ofReal_polyStar]

private lemma det_natDegree_le_and_coeff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ[X])
    (d : Fin n → ℕ) (hd : ∀ i j, (M i j).natDegree ≤ d i + d j) :
    M.det.natDegree ≤ 2 * ∑ i, d i ∧
      M.det.coeff (2 * ∑ i, d i) =
        (Matrix.of fun i j ↦ (M i j).coeff (d i + d j)).det := by
  have hsum_perm : ∀ σ : Equiv.Perm (Fin n), ∑ i : Fin n, (d (σ i) + d i) = 2 * ∑ i, d i := by
    intro σ
    rw [Finset.sum_add_distrib, Equiv.Perm.sum_comp σ Finset.univ _ (by simp), two_mul]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (∏ i : Fin n, M (σ i) i).natDegree ≤ 2 * ∑ i, d i ∧
        (∏ i : Fin n, M (σ i) i).coeff (2 * ∑ i, d i) =
          ∏ i : Fin n, (M (σ i) i).coeff (d (σ i) + d i) := by
    intro σ
    have h := prod_natDegree_le_coeff_eq Finset.univ (fun i ↦ M (σ i) i)
      (fun i ↦ d (σ i) + d i) (fun i _ ↦ hd (σ i) i)
    rwa [hsum_perm σ] at h
  rw [Matrix.det_apply']
  refine ⟨(natDegree_sum_le _ _).trans ?_, ?_⟩
  · rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun σ _ ↦ ?_⟩
    have hc : (((Equiv.Perm.sign σ : ℤ) : ℂ[X])).natDegree = 0 := natDegree_intCast _
    exact natDegree_mul_le.trans (by rw [hc, zero_add]; exact (hterm σ).1)
  · rw [coeff_sum_finset, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hc_eq : ((Equiv.Perm.sign σ : ℤ) : ℂ[X]) = C ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
      simp
    rw [hc_eq, coeff_C_mul, (hterm σ).2]
    rfl

private noncomputable def colReduceMat {n : ℕ} (d : Fin n → ℕ) (v : Fin n → ℂ) (i₀ : Fin n)
    (sign : ℂ) : Matrix (Fin n) (Fin n) ℂ[X] :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if j = i₀ then C (sign * (v i / v i₀)) * X ^ (d i₀ - d i)
    else 0

private lemma colReduceMat_mul {n : ℕ} (d : Fin n → ℕ) (v : Fin n → ℂ) (i₀ : Fin n)
    (s₁ s₂ : ℂ) (hs : s₁ + s₂ = 0) :
    colReduceMat d v i₀ s₁ * colReduceMat d v i₀ s₂ = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.mul_apply, colReduceMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hj : j = i₀
  · subst j
    simp only [↓reduceIte]
    have hsum : (∑ k : Fin n,
          (if i = k then (1 : ℂ[X])
           else if k = i₀ then C (s₁ * (v i / v i₀)) * X ^ (d i₀ - d i) else 0) *
          (if k = i₀ then 1 else C (s₂ * (v k / v i₀)) * X ^ (d i₀ - d k))) =
        ∑ k ∈ ({i, i₀} : Finset (Fin n)),
          (if i = k then (1 : ℂ[X])
           else if k = i₀ then C (s₁ * (v i / v i₀)) * X ^ (d i₀ - d i) else 0) *
          (if k = i₀ then 1 else C (s₂ * (v k / v i₀)) * X ^ (d i₀ - d k)) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [Ne.symm hk.1, hk.2]
    rw [hsum]
    by_cases hi : i = i₀
    · subst i; simp
    · rw [Finset.sum_pair hi]
      simp only [↓reduceIte, hi, one_mul, mul_one, ← add_mul, ← map_add]
      rw [add_comm s₂ s₁, hs, zero_mul, map_zero, zero_mul]
  · rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro k _ hkj
      simp [hj, hkj]
    · intro h
      exact False.elim (h (Finset.mem_univ j))

private lemma colReduceMat_det {n : ℕ} (d : Fin n → ℕ) (v : Fin n → ℂ) (i₀ : Fin n) (s : ℂ) :
    (colReduceMat d v i₀ s).det = 1 := by
  classical
  rw [Matrix.det_apply']
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp [colReduceMat]
  · intro σ _ hσ
    have hex : ∃ j : Fin n, σ j ≠ j ∧ j ≠ i₀ := by
      by_contra! hall
      apply hσ
      ext j
      suffices σ j = j by rw [this, Equiv.Perm.one_apply]
      by_cases hj : j = i₀
      · subst j
        by_contra hne
        have hne2 : σ (σ i₀) ≠ σ i₀ := fun h2 ↦ hne (σ.injective h2)
        exact absurd (hall (σ i₀) hne2) hne
      · by_contra hne
        exact hj (hall j hne)
    obtain ⟨j, hσj, hji₀⟩ := hex
    have hzero : ∏ i : Fin n, colReduceMat d v i₀ s (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [colReduceMat, hσj, hji₀])
    rw [hzero, mul_zero]
  · intro h
    exact False.elim (h (Finset.mem_univ 1))

private def colBasisMat {n : ℕ} (v : Fin n → ℂ) (i₀ : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if j = i₀ then v i else if i = j then 1 else 0

private noncomputable def colBasisMatInv {n : ℕ} (v : Fin n → ℂ) (i₀ : Fin n) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if j = i₀ then (if i = i₀ then (v i₀)⁻¹ else -(v i / v i₀))
    else if i = j then 1 else 0

private lemma colBasisMat_mul_inv {n : ℕ} (v : Fin n → ℂ) (i₀ : Fin n) (hi₀ : v i₀ ≠ 0) :
    colBasisMat v i₀ * colBasisMatInv v i₀ = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.mul_apply, colBasisMat, colBasisMatInv, Matrix.of_apply, Matrix.one_apply]
  by_cases hj : j = i₀
  · subst j
    simp only [↓reduceIte]
    have hsum : (∑ k : Fin n, (if k = i₀ then v i else if i = k then 1 else 0) *
          (if k = i₀ then (v i₀)⁻¹ else -(v k / v i₀))) =
        ∑ k ∈ ({i₀, i} : Finset (Fin n)), (if k = i₀ then v i else if i = k then 1 else 0) *
          (if k = i₀ then (v i₀)⁻¹ else -(v k / v i₀)) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, Ne.symm hk.2]
    rw [hsum]
    by_cases hi : i = i₀
    · subst i; simp [mul_inv_cancel₀ hi₀]
    · rw [Finset.sum_pair (Ne.symm hi)]
      simp only [↓reduceIte, hi, one_mul]
      field_simp [hi₀]
      ring
  · rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro k _ hkj; simp [hj, hkj]
    · intro h; exact False.elim (h (Finset.mem_univ j))

private lemma colBasisMatInv_mul {n : ℕ} (v : Fin n → ℂ) (i₀ : Fin n) (hi₀ : v i₀ ≠ 0) :
    colBasisMatInv v i₀ * colBasisMat v i₀ = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.mul_apply, colBasisMat, colBasisMatInv, Matrix.of_apply, Matrix.one_apply]
  by_cases hj : j = i₀
  · subst j
    simp only [↓reduceIte]
    have hsum : (∑ k : Fin n,
          (if k = i₀ then (if i = i₀ then (v i₀)⁻¹ else -(v i / v i₀))
           else if i = k then 1 else 0) * v k) =
        ∑ k ∈ ({i₀, i} : Finset (Fin n)),
          (if k = i₀ then (if i = i₀ then (v i₀)⁻¹ else -(v i / v i₀))
           else if i = k then 1 else 0) * v k := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, Ne.symm hk.2]
    rw [hsum]
    by_cases hi : i = i₀
    · subst i; simp [inv_mul_cancel₀ hi₀]
    · rw [Finset.sum_pair (Ne.symm hi)]
      simp only [↓reduceIte, hi, one_mul]
      field_simp [hi₀]
      ring
  · rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro k _ hkj; simp [hj, hkj]
    · intro h; exact False.elim (h (Finset.mem_univ j))

private lemma leadingMatrix_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ[X]}
    (hstar : matPolyStar M = M)
    (hpd : ∀ t : ℝ, (M.map (eval (t : ℂ))).PosDef)
    (d : Fin n → ℕ) (hd : ∀ i j, (M i j).natDegree ≤ d i + d j) :
    (Matrix.of fun i j ↦ (M i j).coeff (d i + d j)).PosSemidef := by
  let L : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ (M i j).coeff (d i + d j)
  have hLherm : L.IsHermitian := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [L, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hij := congrArg (fun p ↦ p.coeff (d i + d j)) (congrFun (congrFun hstar i) j)
    simpa only [matPolyStar_apply, coeff_polyStar, add_comm (d j) (d i)] using hij
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hLherm fun x ↦ ?_
  rw [Complex.le_def]
  have hLim : (star x ⬝ᵥ L.mulVec x).im = 0 := by
    have hconj : star (star x ⬝ᵥ L.mulVec x) = star x ⬝ᵥ L.mulVec x := by
      have hsd : star (star x ⬝ᵥ L.mulVec x) = star (L.mulVec x) ⬝ᵥ star (star x) := by
        simp only [dotProduct, star_sum, Pi.star_apply, star_mul', mul_comm]
      calc star (star x ⬝ᵥ L.mulVec x)
          = star (L.mulVec x) ⬝ᵥ star (star x) := hsd
        _ = star x ⬝ᵥ Lᴴ.mulVec x := by
            rw [star_star, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
              Matrix.vecMul_conjTranspose, star_star]
        _ = star x ⬝ᵥ L.mulVec x := by rw [hLherm.eq]
    exact Complex.conj_eq_iff_im.mp hconj
  refine ⟨?_, hLim.symm⟩
  have htend : Tendsto (fun t : ℝ ↦
        (∑ i : Fin n, ∑ j : Fin n,
          star (x i) * ((M i j).eval (t : ℂ) / (t : ℂ) ^ (d i + d j)) * x j).re)
      atTop (𝓝 (star x ⬝ᵥ L.mulVec x).re) := by
    have hsum_eq : star x ⬝ᵥ L.mulVec x =
        ∑ i : Fin n, ∑ j : Fin n, star (x i) * L i j * x j := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
    rw [hsum_eq]
    refine (Complex.continuous_re.tendsto _).comp ?_
    refine tendsto_sum_finset fun i _ ↦ tendsto_sum_finset fun j _ ↦ ?_
    exact ((tendsto_eval_div_pow_atTop (M i j) (d i + d j) (hd i j)).const_mul
      (star (x i))).mul_const (x j)
  refine ge_of_tendsto htend ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  let y : Fin n → ℂ := fun i ↦ x i / (t : ℂ) ^ d i
  have hnn := (hpd t).posSemidef.re_dotProduct_nonneg y
  have heq : star y ⬝ᵥ (M.map (eval (t : ℂ))).mulVec y =
      ∑ i : Fin n, ∑ j : Fin n,
        star (x i) * ((M i j).eval (t : ℂ) / (t : ℂ) ^ (d i + d j)) * x j := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum, Pi.star_apply, y]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hstar_t : star ((t : ℂ) ^ d i) = (t : ℂ) ^ d i := by
      rw [star_pow, Complex.star_def, Complex.conj_ofReal]
    rw [div_eq_mul_inv (x i), star_mul, star_inv₀, hstar_t, pow_add]
    field_simp [pow_ne_zero (d i) ht0, pow_ne_zero (d j) ht0]
  rwa [heq] at hnn

private lemma step_det_leading_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ[X]}
    (hstar : matPolyStar M = M)
    (hpd : ∀ t : ℝ, (M.map (eval (t : ℂ))).PosDef)
    (d : Fin n → ℕ) (hd_diag : ∀ i, (M i i).natDegree = 2 * d i)
    (hd : ∀ i j, (M i j).natDegree ≤ d i + d j)
    (hdetL : (Matrix.of fun i j ↦ (M i j).coeff (d i + d j)).det = 0) :
    ∃ (N Uinv : Matrix (Fin n) (Fin n) ℂ[X]),
      matPolyStar N = N ∧
      (∀ t : ℝ, (N.map (eval (t : ℂ))).PosDef) ∧
      N.det.natDegree = M.det.natDegree ∧
      ∑ i, (N i i).natDegree < ∑ i, (M i i).natDegree ∧
      M = matPolyStar Uinv * N * Uinv := by
  let L : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ (M i j).coeff (d i + d j)
  obtain ⟨v, hv_ne, hvL⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetL
  have hsupp_ne : (Finset.univ.filter fun i : Fin n ↦ v i ≠ 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hv_ne
    ext i
    by_contra hvi
    have : i ∈ (∅ : Finset (Fin n)) := hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩
    exact Finset.notMem_empty i this
  obtain ⟨i₀, hi₀_mem, hi₀_max⟩ :=
    Finset.exists_max_image (Finset.univ.filter fun i : Fin n ↦ v i ≠ 0) d hsupp_ne
  have hvi₀ : v i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hdi₀ : ∀ i, v i ≠ 0 → d i ≤ d i₀ :=
    fun i hvi ↦ hi₀_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩)
  let U := colReduceMat d v i₀ 1
  let Uinv := colReduceMat d v i₀ (-1)
  have hUUinv : U * Uinv = 1 := colReduceMat_mul d v i₀ 1 (-1) (by ring)
  let N := matPolyStar U * M * U
  refine ⟨N, Uinv, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [N, matPolyStar_mul, matPolyStar_matPolyStar, hstar, mul_assoc]
  · intro t
    rw [map_eval_ofReal_conj U M t]
    have hunit : IsUnit (U.map (eval (t : ℂ))) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      have hd1 := congrArg (eval (t : ℂ)) (colReduceMat_det d v i₀ 1)
      have hmap_det : (U.map (eval (t : ℂ))).det = U.det.eval (t : ℂ) :=
        ((evalRingHom (t : ℂ)).map_det U).symm
      rw [hmap_det, hd1, eval_one]
      exact isUnit_one
    exact (hpd t).conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hunit)
  · have hdetU : U.det = 1 := colReduceMat_det d v i₀ 1
    have hdetN : N.det = M.det := by
      simp only [N, Matrix.det_mul, det_matPolyStar, hdetU, map_one, one_mul, mul_one]
    rw [hdetN]
  · have hU_off : ∀ k j, j ≠ i₀ → U k j = if k = j then 1 else 0 := by
      intro k j hj
      simp [U, colReduceMat, hj]
    have hN_off : ∀ j, j ≠ i₀ → N j j = M j j := by
      intro j hj
      simp only [N, Matrix.mul_apply, matPolyStar_apply]
      rw [Finset.sum_eq_single j]
      · simp only [hU_off j j hj, ↓reduceIte, mul_one]
        rw [Finset.sum_eq_single j]
        · simp [hU_off j j hj]
        · intro l _ hlj
          simp [hU_off l j hj, hlj]
        · intro h; exact False.elim (h (Finset.mem_univ j))
      · intro k _ hkj
        simp [hU_off k j hj, hkj]
      · intro h; exact False.elim (h (Finset.mem_univ j))
    have hU_col : ∀ k, U k i₀ = C (v k / v i₀) * X ^ (d i₀ - d k) := by
      intro k
      simp only [U, colReduceMat, Matrix.of_apply, one_mul]
      by_cases hk : k = i₀
      · subst k; simp [div_self hvi₀]
      · simp [hk]
    have hN_i₀ : N i₀ i₀ =
        ∑ k : Fin n, ∑ l : Fin n, polyStar (U l i₀) * M l k * U k i₀ := by
      simp only [N, Matrix.mul_apply, matPolyStar_apply, Finset.sum_mul]
    have hterm_deg : ∀ k l : Fin n,
        (polyStar (U l i₀) * M l k * U k i₀).natDegree ≤ 2 * d i₀ ∧
          (polyStar (U l i₀) * M l k * U k i₀).coeff (2 * d i₀) =
            star (v l / v i₀) * L l k * (v k / v i₀) := by
      intro k l
      rw [hU_col k, hU_col l]
      by_cases hvk : v k = 0
      · simp [hvk]
      · by_cases hvl : v l = 0
        · simp [hvl]
        · have hdk := hdi₀ k hvk
          have hdl := hdi₀ l hvl
          have hexp : (d i₀ - d l) + (d i₀ - d k) = 2 * d i₀ - (d l + d k) := by omega
          have hrew : polyStar (C (v l / v i₀) * X ^ (d i₀ - d l)) * M l k *
                (C (v k / v i₀) * X ^ (d i₀ - d k)) =
              C (star (v l / v i₀) * (v k / v i₀)) * M l k *
                X ^ (2 * d i₀ - (d l + d k)) := by
            simp only [map_mul, polyStar_C, map_pow, polyStar_X, ← hexp, pow_add]
            ring
          rw [hrew]
          have hdeg_cm : (C (star (v l / v i₀) * (v k / v i₀)) * M l k).natDegree ≤ d l + d k :=
            (natDegree_C_mul_le _ _).trans (hd l k)
          have hdeg_tot : (C (star (v l / v i₀) * (v k / v i₀)) * M l k *
              X ^ (2 * d i₀ - (d l + d k))).natDegree ≤ 2 * d i₀ := by
            calc _ ≤ (C (star (v l / v i₀) * (v k / v i₀)) * M l k).natDegree +
                  (X ^ (2 * d i₀ - (d l + d k)) : ℂ[X]).natDegree := natDegree_mul_le
              _ ≤ (d l + d k) + (2 * d i₀ - (d l + d k)) :=
                  Nat.add_le_add hdeg_cm (natDegree_X_pow_le _)
              _ = 2 * d i₀ := by omega
          refine ⟨hdeg_tot, ?_⟩
          set s_exp := 2 * d i₀ - (d l + d k)
          have hsum_d : 2 * d i₀ = (d l + d k) + s_exp := by omega
          rw [hsum_d, coeff_mul_X_pow, coeff_C_mul]
          simp only [L, Matrix.of_apply]
          ring
    have hNi₀_le : (N i₀ i₀).natDegree ≤ 2 * d i₀ := by
      rw [hN_i₀]
      refine (natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun k _ ↦ (natDegree_sum_le _ _).trans ?_⟩
      rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le _, fun l _ ↦ (hterm_deg k l).1⟩
    have hNi₀_coeff : (N i₀ i₀).coeff (2 * d i₀) = 0 := by
      rw [hN_i₀, coeff_sum_finset]
      have h1 : ∑ k : Fin n, (∑ l : Fin n, polyStar (U l i₀) * M l k * U k i₀).coeff (2 * d i₀) =
          ∑ k : Fin n, ∑ l : Fin n, star (v l / v i₀) * L l k * (v k / v i₀) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [coeff_sum_finset]
        exact Finset.sum_congr rfl fun l _ ↦ (hterm_deg k l).2
      rw [h1, Finset.sum_comm]
      have hquad0 : ∑ l : Fin n, ∑ k : Fin n, star (v l / v i₀) * L l k * (v k / v i₀) =
          (star v ⬝ᵥ L.mulVec v) / (star (v i₀) * v i₀) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [star_div₀]
        field_simp [hvi₀, star_ne_zero.mpr hvi₀]
      rw [hquad0, hvL, dotProduct_zero, zero_div]
    have hMi₀_pos : 0 < (M i₀ i₀).natDegree := by
      by_contra hle0
      have hd0 : d i₀ = 0 := by have := hd_diag i₀; omega
      have hN0 : N i₀ i₀ = 0 := by
        ext m
        rcases eq_or_ne m 0 with rfl | hm
        · simpa [hd0] using hNi₀_coeff
        · rw [coeff_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
      have hN_pos_0 : (N.map (eval ((0 : ℝ) : ℂ))).PosDef := by
        rw [map_eval_ofReal_conj U M 0]
        have hunit : IsUnit (U.map (eval ((0 : ℝ) : ℂ))) := by
          rw [Matrix.isUnit_iff_isUnit_det]
          have hd1 := congrArg (eval ((0 : ℝ) : ℂ)) (colReduceMat_det d v i₀ 1)
          have hmap_det : (U.map (eval ((0 : ℝ) : ℂ))).det = U.det.eval ((0 : ℝ) : ℂ) :=
            ((evalRingHom ((0 : ℝ) : ℂ)).map_det U).symm
          rw [hmap_det, hd1, eval_one]
          exact isUnit_one
        exact (hpd 0).conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hunit)
      have hdiag_pos := (Complex.lt_def.mp (hN_pos_0.diag_pos (i := i₀))).1
      simp [Matrix.map_apply, hN0] at hdiag_pos
    have hNi₀_lt : (N i₀ i₀).natDegree < (M i₀ i₀).natDegree := by
      rw [hd_diag i₀]
      refine lt_of_le_of_ne hNi₀_le ?_
      intro heq_deg
      have hN_ne0 : N i₀ i₀ ≠ 0 := by
        intro h0
        rw [h0, natDegree_zero] at heq_deg
        have := hd_diag i₀
        omega
      exact leadingCoeff_ne_zero.mpr hN_ne0 (by rw [← coeff_natDegree, heq_deg, hNi₀_coeff])
    exact Finset.sum_lt_sum
      (fun j _ ↦ by
        by_cases hj : j = i₀
        · subst j; exact hNi₀_lt.le
        · rw [hN_off j hj])
      ⟨i₀, Finset.mem_univ i₀, hNi₀_lt⟩
  · calc M = 1 * M * 1 := by simp
      _ = matPolyStar (U * Uinv) * M * (U * Uinv) := by rw [hUUinv, matPolyStar_one]
      _ = matPolyStar Uinv * (matPolyStar U * M * U) * Uinv := by
          simp only [matPolyStar_mul, mul_assoc]

private lemma step_det_natDegree_ge_two {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ[X]}
    (hstar : matPolyStar M = M)
    (hpd : ∀ t : ℝ, (M.map (eval (t : ℂ))).PosDef)
    (hdeg : 2 ≤ M.det.natDegree) :
    ∃ (N B : Matrix (Fin n) (Fin n) ℂ[X]),
      matPolyStar N = N ∧
      (∀ t : ℝ, (N.map (eval (t : ℂ))).PosDef) ∧
      N.det.natDegree < M.det.natDegree ∧
      M = matPolyStar B * N * B := by
  have hdeg_pos : 0 < M.det.degree :=
    natDegree_pos_iff_degree_pos.mp (by omega)
  obtain ⟨z₀, hz₀_root⟩ := Complex.exists_root hdeg_pos
  have hz₀_eval : (M.map (eval z₀)).det = 0 := by
    have hmap_det : (M.map (eval z₀)).det = M.det.eval z₀ :=
      ((evalRingHom z₀).map_det M).symm
    rwa [hmap_det]
  have hz₀_im : z₀.im ≠ 0 := by
    intro him0
    have hz_real : z₀ = (z₀.re : ℂ) := by
      conv_lhs => rw [← Complex.re_add_im z₀]
      rw [him0, Complex.ofReal_zero, zero_mul, add_zero]
    rw [hz_real] at hz₀_eval
    have hpos := (hpd z₀.re).det_pos
    rw [hz₀_eval] at hpos
    exact lt_irrefl 0 hpos
  have hz₀_ne_star : z₀ ≠ star z₀ := by
    intro heq
    exact hz₀_im (Complex.conj_eq_iff_im.mp heq.symm)
  obtain ⟨v, hv_ne, hvM⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz₀_eval
  have hex_i₀ : ∃ i₀ : Fin n, v i₀ ≠ 0 := by
    by_contra! hall
    exact hv_ne (funext hall)
  obtain ⟨i₀, hvi₀⟩ := hex_i₀
  let P := colBasisMat v i₀
  let Pinv := colBasisMatInv v i₀
  have hPPinv : P * Pinv = 1 := colBasisMat_mul_inv v i₀ hvi₀
  have hP_unit : IsUnit P := isUnit_iff_exists_inv.mpr ⟨Pinv, hPPinv⟩
  let PC := P.map C
  let PinvC := Pinv.map C
  have hPCPinvC : PC * PinvC = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [PC, PinvC, Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, ← C.map_mul,
      ← map_sum]
    have hij := congrFun (congrFun hPPinv i) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at hij
    rw [hij]
    split_ifs <;> simp
  let M₁ := matPolyStar PC * M * PC
  have hM₁_star : matPolyStar M₁ = M₁ := by
    simp only [M₁, matPolyStar_mul, matPolyStar_matPolyStar, hstar, mul_assoc]
  have hM₁_pd : ∀ t : ℝ, (M₁.map (eval (t : ℂ))).PosDef := by
    intro t
    rw [map_eval_ofReal_conj PC M t]
    have hPC_ev : PC.map (eval (t : ℂ)) = P := by
      refine Matrix.ext fun i j ↦ ?_
      simp [PC]
    rw [hPC_ev]
    exact (hpd t).conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hP_unit)
  have hM₁_det : M₁.det = C (star P.det * P.det) * M.det := by
    have hdetPC : PC.det = C P.det := (C.map_det P).symm
    have hC : C (star P.det) * C P.det = C (star P.det * P.det) := (C.map_mul _ _).symm
    simp only [M₁, Matrix.det_mul, det_matPolyStar, hdetPC, polyStar_C]
    calc C (star P.det) * M.det * C P.det
        = (C (star P.det) * C P.det) * M.det := by ring
      _ = C (star P.det * P.det) * M.det := by rw [hC]
  have hP_det_ne : P.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit |>.ne_zero
  have hM₁_det_deg : M₁.det.natDegree = M.det.natDegree := by
    rw [hM₁_det, natDegree_C_mul (mul_ne_zero (star_ne_zero.mpr hP_det_ne) hP_det_ne)]
  -- Column i₀ of M₁ vanishes at z₀!
  have hPC_z₀ : PC.map (eval z₀) = P := by
    refine Matrix.ext fun i j ↦ ?_
    simp [PC]
  have hP_col : ∀ k, P k i₀ = v k := fun k ↦ by simp [P, colBasisMat]
  have hcol_root : ∀ i : Fin n, (M₁ i i₀).IsRoot z₀ := by
    intro i
    rw [IsRoot.def]
    have hev : (M₁ i i₀).eval z₀ =
        ((matPolyStar PC).map (eval z₀) * M.map (eval z₀) * P) i i₀ := by
      simp only [M₁, Matrix.mul_apply, Matrix.map_apply]
      change (evalRingHom z₀) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_sum]
      change _ = (∑ l, ((matPolyStar PC) i l).eval z₀ * (M l k).eval z₀) * P k i₀
      have hPk : (evalRingHom z₀) (PC k i₀) = P k i₀ := by simp [PC]
      rw [hPk]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul]
      rfl
    rw [hev, Matrix.mul_assoc]
    simp only [Matrix.mul_apply]
    have hmulP : ∀ l, ∑ k, (M l k).eval z₀ * P k i₀ = 0 := by
      intro l
      simp_rw [hP_col]
      exact congrFun hvM l
    simp only [Matrix.map_apply, hmulP, mul_zero, Finset.sum_const_zero]
  have hcol_dvd : ∀ i : Fin n, X - C z₀ ∣ M₁ i i₀ :=
    fun i ↦ dvd_iff_isRoot.mpr (hcol_root i)
  have hrow_root : ∀ j : Fin n, (M₁ i₀ j).IsRoot (star z₀) := by
    intro j
    rw [IsRoot.def]
    have hij : M₁ i₀ j = polyStar (M₁ j i₀) := by
      have := congrFun (congrFun hM₁_star i₀) j
      simpa only [matPolyStar_apply] using this.symm
    rw [hij, eval_polyStar, star_star, (hcol_root j).eq_zero, star_zero]
  have hrow_dvd : ∀ j : Fin n, X - C (star z₀) ∣ M₁ i₀ j :=
    fun j ↦ dvd_iff_isRoot.mpr (hrow_root j)
  have hdiag_dvd : (X - C (star z₀)) * (X - C z₀) ∣ M₁ i₀ i₀ := by
    obtain ⟨q, hq⟩ := hcol_dvd i₀
    have hroot_q : q.IsRoot (star z₀) := by
      have hr := hrow_root i₀
      rw [IsRoot.def, hq, eval_mul, eval_sub, eval_X, eval_C] at hr
      exact (mul_eq_zero.mp hr).resolve_left (sub_ne_zero.mpr hz₀_ne_star.symm)
    obtain ⟨r, rfl⟩ := dvd_iff_isRoot.mpr hroot_q
    exact ⟨r, by rw [hq]; ring⟩
  -- Construct N explicitly!
  have hmon_z₀ : (X - C z₀).Monic := monic_X_sub_C z₀
  have hmon_sz₀ : (X - C (star z₀)).Monic := monic_X_sub_C (star z₀)
  have hmon_prod : ((X - C (star z₀)) * (X - C z₀)).Monic := hmon_sz₀.mul hmon_z₀
  let D : Matrix (Fin n) (Fin n) ℂ[X] :=
    Matrix.diagonal fun i ↦ if i = i₀ then X - C z₀ else 1
  have hD_star : ∀ i j, matPolyStar D i j =
      if i = j then (if i = i₀ then X - C (star z₀) else 1) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = i₀
      · subst hi; simp [D]
      · simp [D, hi]
    · simp [D, hij, Ne.symm hij]
  have hd_entry : ∀ (A : Matrix (Fin n) (Fin n) ℂ[X]) (i j : Fin n),
      (matPolyStar D * A * D) i j =
        (if i = i₀ then X - C (star z₀) else 1) * A i j *
          (if j = i₀ then X - C z₀ else 1) := by
    intro A i j
    simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single j]
    · simp only [D, Matrix.diagonal_apply_eq]
      congr 1
      rw [Finset.sum_eq_single i]
      · rw [hD_star i i]
        simp only [↓reduceIte]
      · intro k _ hki
        rw [hD_star i k]
        simp only [Ne.symm hki, ↓reduceIte, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ i))
    · intro k _ hkj
      simp only [D, Matrix.diagonal_apply_ne _ hkj, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ j))
  have hN : ∃ N : Matrix (Fin n) (Fin n) ℂ[X],
      matPolyStar N = N ∧ M₁ = matPolyStar D * N * D := by
    classical
    have hdiag_ex : ∃ r : ℂ[X], M₁ i₀ i₀ = (X - C (star z₀)) * r * (X - C z₀) := by
      obtain ⟨r, hr⟩ := hdiag_dvd
      exact ⟨r, by rw [hr]; ring⟩
    let r₀ : ℂ[X] := Classical.choose hdiag_ex
    have hr₀ : M₁ i₀ i₀ = (X - C (star z₀)) * r₀ * (X - C z₀) := Classical.choose_spec hdiag_ex
    let qrow : Fin n → ℂ[X] := fun j ↦ Classical.choose (hrow_dvd j)
    have hqrow : ∀ j, M₁ i₀ j = (X - C (star z₀)) * qrow j :=
      fun j ↦ Classical.choose_spec (hrow_dvd j)
    let N : Matrix (Fin n) (Fin n) ℂ[X] := Matrix.of fun i j ↦
      if i = i₀ then
        if j = i₀ then r₀ else qrow j
      else
        if j = i₀ then polyStar (qrow i) else M₁ i j
    have hM₁_eq : M₁ = matPolyStar D * N * D := by
      refine Matrix.ext fun i j ↦ ?_
      rw [hd_entry N i j]
      simp only [N, Matrix.of_apply]
      by_cases hi : i = i₀
      · subst i
        simp only [↓reduceIte]
        by_cases hj : j = i₀
        · subst j; simp only [↓reduceIte, ← hr₀]
        · simp only [hj, ↓reduceIte, mul_one, ← hqrow j]
      · simp only [hi, ↓reduceIte, one_mul]
        by_cases hj : j = i₀
        · subst j
          simp only [↓reduceIte]
          have hsymm : M₁ i i₀ = polyStar (M₁ i₀ i) := by
            have := congrFun (congrFun hM₁_star i) i₀
            simpa only [matPolyStar_apply] using this.symm
          rw [hsymm, hqrow i, map_mul, map_sub, polyStar_X, polyStar_C, star_star]
          ring
        · simp [hj]
    have hr₀_star : polyStar r₀ = r₀ := by
      have h1 := congrArg polyStar hr₀
      have hM₁_self : polyStar (M₁ i₀ i₀) = M₁ i₀ i₀ := by
        have := congrFun (congrFun hM₁_star i₀) i₀
        simpa only [matPolyStar_apply] using this
      rw [hM₁_self, hr₀] at h1
      simp only [map_mul, map_sub, polyStar_X, polyStar_C, star_star] at h1
      have heq : (X - C (star z₀)) * polyStar r₀ * (X - C z₀) =
          (X - C (star z₀)) * r₀ * (X - C z₀) := by
        calc (X - C (star z₀)) * polyStar r₀ * (X - C z₀)
            = (X - C z₀) * polyStar r₀ * (X - C (star z₀)) := by ring
          _ = (X - C (star z₀)) * r₀ * (X - C z₀) := h1.symm
      exact mul_left_cancel₀ hmon_sz₀.ne_zero (mul_right_cancel₀ hmon_z₀.ne_zero heq)
    refine ⟨N, ?_, hM₁_eq⟩
    refine Matrix.ext fun i j ↦ ?_
    simp only [N, matPolyStar_apply, Matrix.of_apply]
    by_cases hi : i = i₀
    · subst i
      by_cases hj : j = i₀
      · subst j; simp [hr₀_star]
      · simp [hj]
    · by_cases hj : j = i₀
      · subst j; simp [hi]
      · simp only [hi, hj, ↓reduceIte]
        have := congrFun (congrFun hM₁_star i) j
        simpa only [matPolyStar_apply] using this
  obtain ⟨N, hN_star, hM₁_eq⟩ := hN
  have hN_pd : ∀ t : ℝ, (N.map (eval (t : ℂ))).PosDef := by
    intro t
    have htz₀ : (t : ℂ) - z₀ ≠ 0 := by
      intro hsub
      have ht_eq : (t : ℂ) = z₀ := sub_eq_zero.mp hsub
      have him := congrArg Complex.im ht_eq
      simp only [Complex.ofReal_im] at him
      exact hz₀_im him.symm
    let Dtinv : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.diagonal fun i ↦ if i = i₀ then ((t : ℂ) - z₀)⁻¹ else 1
    have hDt_mul : D.map (eval (t : ℂ)) * Dtinv = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single j]
      · by_cases hij : i = j
        · subst i
          by_cases hj : j = i₀
          · subst j; simp [D, Dtinv, mul_inv_cancel₀ htz₀]
          · simp [D, Dtinv, hj]
        · simp [D, Dtinv, hij]
      · intro k _ hkj
        simp [Dtinv, Matrix.diagonal_apply_ne _ hkj]
      · intro h; exact False.elim (h (Finset.mem_univ j))
    have hDtinv_mul : Dtinv * D.map (eval (t : ℂ)) = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst i
          by_cases hj : j = i₀
          · subst j; simp [D, Dtinv, inv_mul_cancel₀ htz₀]
          · simp [D, Dtinv, hj]
        · simp [D, Dtinv, hij]
      · intro k _ hki
        simp [Dtinv, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
      · intro h; exact False.elim (h (Finset.mem_univ i))
    have hDtinv_unit : IsUnit Dtinv := isUnit_iff_exists_inv.mpr ⟨D.map (eval (t : ℂ)), hDtinv_mul⟩
    have hN_ev : N.map (eval (t : ℂ)) = Dtinvᴴ * M₁.map (eval (t : ℂ)) * Dtinv := by
      have hM₁_ev : M₁.map (eval (t : ℂ)) =
          (D.map (eval (t : ℂ)))ᴴ * N.map (eval (t : ℂ)) * D.map (eval (t : ℂ)) := by
        rw [hM₁_eq, map_eval_ofReal_conj D N t]
      rw [hM₁_ev]
      have hconj_mul : Dtinvᴴ * (D.map (eval (t : ℂ)))ᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, hDt_mul, Matrix.conjTranspose_one]
      calc N.map (eval (t : ℂ))
          = 1 * N.map (eval (t : ℂ)) * 1 := by simp
        _ = (Dtinvᴴ * (D.map (eval (t : ℂ)))ᴴ) * N.map (eval (t : ℂ)) *
              (D.map (eval (t : ℂ)) * Dtinv) := by rw [hconj_mul, hDt_mul]
        _ = Dtinvᴴ * ((D.map (eval (t : ℂ)))ᴴ * N.map (eval (t : ℂ)) *
              D.map (eval (t : ℂ))) * Dtinv := by simp only [Matrix.mul_assoc]
    rw [hN_ev]
    exact (hM₁_pd t).conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hDtinv_unit)
  have hD_det : D.det = X - C z₀ := by
    simp only [D, Matrix.det_diagonal]
    rw [Finset.prod_eq_single i₀]
    · simp
    · intro k _ hki; simp [hki]
    · intro h; exact False.elim (h (Finset.mem_univ i₀))
  have hM₁_det_N : M₁.det = (X - C (star z₀)) * N.det * (X - C z₀) := by
    rw [hM₁_eq, Matrix.det_mul, Matrix.det_mul, det_matPolyStar, hD_det]
    simp
  have hN_det_ne : N.det ≠ 0 := by
    intro hN0
    have h0 := congrArg (eval ((0 : ℝ) : ℂ)) hN0
    have hmap0 : (N.map (eval ((0 : ℝ) : ℂ))).det = N.det.eval ((0 : ℝ) : ℂ) :=
      ((evalRingHom ((0 : ℝ) : ℂ)).map_det N).symm
    have hpos := (hN_pd 0).det_pos
    rw [hmap0, h0, eval_zero] at hpos
    exact lt_irrefl 0 hpos
  have hN_det_deg : N.det.natDegree < M.det.natDegree := by
    have hdeg_eq : M₁.det.natDegree = N.det.natDegree + 2 := by
      rw [hM₁_det_N, natDegree_mul (mul_ne_zero hmon_sz₀.ne_zero hN_det_ne) hmon_z₀.ne_zero,
        natDegree_mul hmon_sz₀.ne_zero hN_det_ne, natDegree_X_sub_C, natDegree_X_sub_C]
      omega
    omega
  refine ⟨N, D * PinvC, hN_star, hN_pd, hN_det_deg, ?_⟩
  calc M = 1 * M * 1 := by simp
    _ = matPolyStar (PC * PinvC) * M * (PC * PinvC) := by rw [hPCPinvC, matPolyStar_one]
    _ = matPolyStar PinvC * M₁ * PinvC := by
        simp only [M₁, matPolyStar_mul, mul_assoc]
    _ = matPolyStar PinvC * (matPolyStar D * N * D) * PinvC := by rw [hM₁_eq]
    _ = matPolyStar (D * PinvC) * N * (D * PinvC) := by
        simp only [matPolyStar_mul, mul_assoc]

/-- **Hermitian Complex Polynomial Matrix Factorization Engine**: if
`M : Matrix (Fin n) (Fin n) ℂ[X]` is Hermitian under coefficient conjugation (`matPolyStar M = M`)
and strictly positive definite at every real point (`∀ t : ℝ, (M.map (eval (t : ℂ))).PosDef`), then
there exists a polynomial matrix `W : Matrix (Fin n) (Fin n) ℂ[X]` such that
`M = matPolyStar W * W`. -/
theorem exists_matPolyStar_mul_self_of_posDef_eval {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ[X]}
    (hstar : matPolyStar M = M)
    (hpd : ∀ t : ℝ, (M.map (eval (t : ℂ))).PosDef) :
    ∃ W : Matrix (Fin n) (Fin n) ℂ[X], M = matPolyStar W * W := by
  let P_prop : ℕ × ℕ → Prop := fun p ↦
    ∀ (M : Matrix (Fin n) (Fin n) ℂ[X]),
      matPolyStar M = M →
      (∀ t : ℝ, (M.map (eval (t : ℂ))).PosDef) →
      M.det.natDegree = p.1 →
      (∑ i, (M i i).natDegree) = p.2 →
      ∃ W : Matrix (Fin n) (Fin n) ℂ[X], M = matPolyStar W * W
  have hwf : WellFounded (Prod.Lex (· < ·) (· < ·) : ℕ × ℕ → ℕ × ℕ → Prop) :=
    WellFounded.prod_lex wellFounded_lt wellFounded_lt
  refine WellFounded.induction hwf (M.det.natDegree, ∑ i, (M i i).natDegree)
    (C := P_prop) ?_ M hstar hpd rfl rfl
  rintro ⟨p₁, p₂⟩ ih M hM_star hM_pd hp₁ hp₂
  have hdiag_even : ∀ i : Fin n, Even (M i i).natDegree := by
    intro i
    have hdiag_star : polyStar (M i i) = M i i := by
      have := congrFun (congrFun hM_star i) i
      simpa only [matPolyStar_apply] using this
    refine even_natDegree_of_polyStar_eq_of_eval_pos (M i i) hdiag_star fun t ↦ ?_
    exact (Complex.lt_def.mp ((hM_pd t).diag_pos (i := i))).1
  let d : Fin n → ℕ := fun i ↦ (M i i).natDegree / 2
  have hd_diag : ∀ i : Fin n, (M i i).natDegree = 2 * d i := by
    intro i
    obtain ⟨k, hk⟩ := hdiag_even i
    dsimp [d]
    omega
  have hd_entry : ∀ i j : Fin n, (M i j).natDegree ≤ d i + d j := by
    intro i j
    obtain ⟨Bi, hBi⟩ := norm_eval_le_of_natDegree_le (M i i) (2 * d i) (hd_diag i).le
    obtain ⟨Bj, hBj⟩ := norm_eval_le_of_natDegree_le (M j j) (2 * d j) (hd_diag j).le
    refine natDegree_le_of_norm_eval_le (M i j) (d i + d j) ⟨max 0 Bi + max 0 Bj + 1, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    have hsq := norm_entry_sq_le_diag_mul (hM_pd t).posSemidef i j
    simp only [Matrix.map_apply] at hsq
    have hre_i : ((M i i).eval (t : ℂ)).re ≤ max 0 Bi * t ^ (2 * d i) := by
      exact (Complex.re_le_norm _).trans ((hBi t ht).trans
        (mul_le_mul_of_nonneg_right (le_max_right 0 Bi) (pow_nonneg ht0 _)))
    have hre_j : ((M j j).eval (t : ℂ)).re ≤ max 0 Bj * t ^ (2 * d j) := by
      exact (Complex.re_le_norm _).trans ((hBj t ht).trans
        (mul_le_mul_of_nonneg_right (le_max_right 0 Bj) (pow_nonneg ht0 _)))
    have hre_i_nn : 0 ≤ ((M i i).eval (t : ℂ)).re :=
      (Complex.lt_def.mp ((hM_pd t).diag_pos (i := i))).1.le
    have hprod_le : ((M i i).eval (t : ℂ)).re * ((M j j).eval (t : ℂ)).re ≤
        (max 0 Bi * max 0 Bj) * (t ^ (d i + d j)) ^ 2 := by
      have hpow_eq : t ^ (2 * d i) * t ^ (2 * d j) = (t ^ (d i + d j)) ^ 2 := by
        rw [← pow_add, ← pow_mul]
        congr 1
        omega
      calc ((M i i).eval (t : ℂ)).re * ((M j j).eval (t : ℂ)).re
          ≤ (max 0 Bi * t ^ (2 * d i)) * (max 0 Bj * t ^ (2 * d j)) :=
            mul_le_mul hre_i hre_j
              (Complex.lt_def.mp ((hM_pd t).diag_pos (i := j))).1.le
              (mul_nonneg (le_max_left 0 Bi) (pow_nonneg ht0 _))
        _ = (max 0 Bi * max 0 Bj) * (t ^ (2 * d i) * t ^ (2 * d j)) := by ring
        _ = (max 0 Bi * max 0 Bj) * (t ^ (d i + d j)) ^ 2 := by rw [hpow_eq]
    have hsq2 : ‖(M i j).eval (t : ℂ)‖ ^ 2 ≤
        ((max 0 Bi + max 0 Bj + 1) * t ^ (d i + d j)) ^ 2 := by
      have hcoef : max 0 Bi * max 0 Bj ≤ (max 0 Bi + max 0 Bj + 1) ^ 2 := by
        nlinarith [le_max_left 0 Bi, le_max_left 0 Bj]
      calc ‖(M i j).eval (t : ℂ)‖ ^ 2
          ≤ (max 0 Bi * max 0 Bj) * (t ^ (d i + d j)) ^ 2 := hsq.trans hprod_le
        _ ≤ (max 0 Bi + max 0 Bj + 1) ^ 2 * (t ^ (d i + d j)) ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
        _ = ((max 0 Bi + max 0 Bj + 1) * t ^ (d i + d j)) ^ 2 := (mul_pow _ _ 2).symm
    have hrhs_nn : 0 ≤ (max 0 Bi + max 0 Bj + 1) * t ^ (d i + d j) :=
      mul_nonneg (by linarith [le_max_left 0 Bi, le_max_left 0 Bj]) (pow_nonneg ht0 _)
    nlinarith [norm_nonneg ((M i j).eval (t : ℂ))]
  let L : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ (M i j).coeff (d i + d j)
  by_cases hdetL : L.det = 0
  · obtain ⟨N, Uinv, hN_star, hN_pd, hN_det_deg, hN_sum_lt, hM_eq⟩ :=
      step_det_leading_eq_zero hM_star hM_pd d hd_diag hd_entry hdetL
    have hp₁' : M.det.natDegree = p₁ := hp₁
    have hp₂' : ∑ i, (M i i).natDegree = p₂ := hp₂
    have hlex : Prod.Lex (· < ·) (· < ·)
        (N.det.natDegree, ∑ i, (N i i).natDegree) (p₁, p₂) := by
      rw [hN_det_deg, hp₁', ← hp₂']
      exact Prod.Lex.right _ hN_sum_lt
    obtain ⟨W, hW⟩ := ih _ hlex N hN_star hN_pd rfl rfl
    refine ⟨W * Uinv, ?_⟩
    rw [hM_eq, hW]
    simp only [matPolyStar_mul, mul_assoc]
  · obtain ⟨hdet_le, hdet_coeff⟩ := det_natDegree_le_and_coeff M d hd_entry
    have hdet_deg_eq : M.det.natDegree = 2 * ∑ i, d i :=
      le_antisymm hdet_le (le_natDegree_of_ne_zero (by rwa [hdet_coeff]))
    by_cases hsum0 : ∑ i, d i = 0
    · have hd0 : ∀ i, d i = 0 :=
        fun i ↦ Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)).trans hsum0.le)
      have hM_const : M = (M.map (eval ((0 : ℝ) : ℂ))).map C := by
        refine Matrix.ext fun i j ↦ ?_
        simp only [Matrix.map_apply, Complex.ofReal_zero]
        have hdeg0 : (M i j).natDegree = 0 :=
          Nat.eq_zero_of_le_zero ((hd_entry i j).trans (by simp [hd0]))
        conv_lhs => rw [eq_C_of_natDegree_eq_zero hdeg0]
        rw [coeff_zero_eq_eval_zero]
      let A := M.map (eval ((0 : ℝ) : ℂ))
      have hA_psd : A.PosSemidef := (hM_pd 0).posSemidef
      let R := open scoped MatrixOrder in CFC.sqrt A
      have hR_psd : R.PosSemidef :=
        open scoped MatrixOrder in Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)
      have hRR : R * R = A :=
        open scoped MatrixOrder in CFC.sqrt_mul_sqrt_self A hA_psd.nonneg
      refine ⟨R.map C, ?_⟩
      rw [hM_const, matPolyStar_map_C, hR_psd.isHermitian.eq]
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.map_apply, Matrix.mul_apply, ← C.map_mul, ← map_sum]
      have hij := congrFun (congrFun hRR i) j
      simp only [Matrix.mul_apply, A, Matrix.map_apply] at hij
      rw [hij]
    · have hdet_ge2 : 2 ≤ M.det.natDegree := by omega
      obtain ⟨N, B, hN_star, hN_pd, hN_det_lt, hM_eq⟩ :=
        step_det_natDegree_ge_two hM_star hM_pd hdet_ge2
      have hp₁' : M.det.natDegree = p₁ := hp₁
      have hlex : Prod.Lex (· < ·) (· < ·)
          (N.det.natDegree, ∑ i, (N i i).natDegree) (p₁, p₂) := by
        rw [← hp₁']
        exact Prod.Lex.left _ _ hN_det_lt
      obtain ⟨W, hW⟩ := ih _ hlex N hN_star hN_pd rfl rfl
      refine ⟨W * B, ?_⟩
      rw [hM_eq, hW]
      simp only [matPolyStar_mul, mul_assoc]

end ComplexHermitianEngine

end Optimization.SumOfSquares
