/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor

import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsRealClosed.Real

/-!
# Cubic Routh–Hurwitz Stability Criterion and `3 × 3` Characteristic Polynomials

This module develops explicit `3 × 3` characteristic polynomials over arbitrary commutative rings,
the exact cubic Routh–Hurwitz criterion over `ℝ`, general algebraic and invertibility consequences
of `Matrix.IsHurwitzStable` (reused directly from `PaperLib.Analysis.ODE.Observability`), the
`2 × 2` and `3 × 3` matrix Hurwitz criteria, and positive/sharpness witnesses isolating every
inequality:

1. **Order-`k` principal minor sums**: scaling, negation, and `Fin 3` order-`2` expansion for
   canonical `Matrix.principalMinorSum` (`PaperLib.LinearAlgebra.Charpoly.PrincipalMinor`).
2. **Explicit `3 × 3` characteristic polynomial**: over any commutative ring `R` (without
   `[Nontrivial R]`), `M.charpoly = X ^ 3 - C M.trace * X ^ 2 + C (M.principalMinorSum 2) * X -
   C M.det`, together with `eval` and `aeval` forms.
3. **Cubic Routh–Hurwitz criterion**: real-root existence, ring factorization modulo a root, full
   bidirectional equivalence (`0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ a₃ < a₁ * a₂`), minimal 3-inequality
   form, `aeval`/`eval` forms, and the Hopf-boundary purely imaginary root lemma.
4. **Matrix Hurwitz stability consequences and low-dimensional criteria**: general `ι` determinant
   sign `0 < (-1) ^ card ι * M.det`, nonvanishing determinant, `IsUnit`, `mulVec` bijectivity,
   parity sign rules, `M.trace < 0` on `[Nonempty ι]`, transpose/reindex/positive-scaling
   invariance, diagonal and scalar characterizations, the `2 × 2` criterion linking to
   `ODE.forall_re_neg_of_charpoly_finTwo_iff`, and the `3 × 3` matrix Routh–Hurwitz criteria.
5. **Non-vacuity and sharpness witnesses**: positive witnesses (`-1` and a coupled non-diagonal,
   non-triangular `3 × 3` matrix) and negative sharpness witnesses isolating every inequality
   (`a₃ = a₁ * a₂` Hopf boundary with `a₁ = a₂ = a₃ = 1` and roots `-1, ±i`, strict Hopf violation
   `a₃ > a₁ * a₂`, `a₃ = 0`, `a₂ = 0`, `a₂ < 0`, `a₁ = 0`, and `a₁ < 0`).

## Main declarations

* `Matrix.principalMinorSum_smul`, `Matrix.principalMinorSum_neg`,
  `Matrix.principalMinorSum_two_fin_three`.
* `Matrix.charpoly_fin_three_eq`, `Matrix.charpoly_fin_three`, `Matrix.eval_charpoly_fin_three`,
  `Matrix.aeval_charpoly_fin_three`.
* `Polynomial.exists_real_root_of_cubic`, `Polynomial.cubic_factor_of_root`,
  `Polynomial.forall_re_neg_of_cubic_iff`, `Polynomial.forall_re_neg_of_cubic_iff_minimal`,
  `Polynomial.forall_re_neg_of_aeval_cubic_iff`, `Polynomial.forall_re_neg_of_eval_cubic_iff`,
  `Polynomial.exists_purelyImaginary_root_of_cubic_hopf`.
* `Matrix.IsHurwitzStable.neg_one_pow_mul_det_pos`, `Matrix.IsHurwitzStable.det_ne_zero`,
  `Matrix.IsHurwitzStable.isUnit_det`, `Matrix.IsHurwitzStable.isUnit`,
  `Matrix.IsHurwitzStable.mulVec_bijective`, `Matrix.IsHurwitzStable.mulVecLin_bijective`,
  `Matrix.IsHurwitzStable.det_neg_of_odd`, `Matrix.IsHurwitzStable.det_pos_of_even`,
  `Matrix.IsHurwitzStable.trace_neg`, `Matrix.isHurwitzStable_transpose_iff`,
  `Matrix.isHurwitzStable_reindex_iff`, `Matrix.isHurwitzStable_smul_iff`,
  `Matrix.isHurwitzStable_diagonal_iff`, `Matrix.isHurwitzStable_smul_one_iff`,
  `Matrix.isHurwitzStable_neg_one`, `Matrix.not_isHurwitzStable_zero`,
  `Matrix.not_isHurwitzStable_one`, `Matrix.isHurwitzStable_fin_two_iff`,
  `Matrix.isHurwitzStable_fin_three_iff_of_charpoly`,
  `Matrix.isHurwitzStable_fin_three_of_routhHurwitz`,
  `Matrix.isHurwitzStable_fin_three_iff_charpoly`, `Matrix.isHurwitzStable_fin_three_iff`,
  `Matrix.isHurwitzStable_fin_three_iff_minimal`, `Matrix.isHurwitzStable_fin_three_iff_entries`.
* `Matrix.exists_isHurwitzStable_fin_three_witnesses`,
  `Matrix.exists_not_isHurwitzStable_fin_three_sharpness`.
-/

@[expose] public section

open Matrix Polynomial

/-! ### 1. Principal Minor Sum Scaling and Explicit `3 × 3` Characteristic Polynomial -/

namespace Matrix

section PrincipalMinorScaling

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Scaling a square matrix `A` by `c : R` scales its order-`k` principal minor sum by `c ^ k`. -/
@[simp, grind =]
theorem principalMinorSum_smul (c : R) (A : Matrix ι ι R) (k : ℕ) :
    (c • A).principalMinorSum k = c ^ k * A.principalMinorSum k := by
  rw [principalMinorSum_def, principalMinorSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs ↦ by
    rw [principalMinor_smul, (Finset.mem_powersetCard.mp hs).2]

/-- Negating a square matrix `A` multiplies its order-`k` principal minor sum by `(-1) ^ k`. -/
@[simp, grind =]
theorem principalMinorSum_neg (A : Matrix ι ι R) (k : ℕ) :
    (-A).principalMinorSum k = (-1 : R) ^ k * A.principalMinorSum k := by
  rw [← neg_one_smul R A, principalMinorSum_smul]

end PrincipalMinorScaling

section CharpolyFinThree

variable {R : Type*} [CommRing R]

/-- Explicit entrywise characteristic polynomial of a `3 × 3` matrix over an arbitrary commutative
ring `R` (without requiring `[Nontrivial R]`). -/
theorem charpoly_fin_three_eq (M : Matrix (Fin 3) (Fin 3) R) :
    M.charpoly =
      X ^ 3 - C M.trace * X ^ 2 +
        C ((M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
          (M 1 1 * M 2 2 - M 1 2 * M 2 1)) * X - C M.det := by
  rw [Matrix.charpoly, Matrix.det_fin_three, Matrix.trace_fin_three, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1),
    map_add, map_sub, map_mul]
  ring

/-- The order-`2` principal minor sum `M.principalMinorSum 2` of a `3 × 3` matrix `M` equals the
sum of the three `2 × 2` principal minors `(0, 1)`, `(0, 2)`, and `(1, 2)`. -/
theorem principalMinorSum_two_fin_three (M : Matrix (Fin 3) (Fin 3) R) :
    M.principalMinorSum 2 =
      (M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
        (M 1 1 * M 2 2 - M 1 2 * M 2 1) := by
  have hcoeff :=
    M.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum (k := 2) (by simp)
  rw [Fintype.card_fin] at hcoeff
  have h1 : M.charpoly.coeff 1 = M.principalMinorSum 2 := by
    simpa only [Nat.reduceSub, neg_one_sq, one_mul] using hcoeff
  rw [← h1, charpoly_fin_three_eq]
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
  norm_num

/-- **Explicit cubic characteristic polynomial (`Fin 3`)**: for any commutative ring `R` and any
`3 × 3` matrix `M`, `M.charpoly = X ^ 3 - C M.trace * X ^ 2 + C (M.principalMinorSum 2) * X -
C M.det`. -/
theorem charpoly_fin_three (M : Matrix (Fin 3) (Fin 3) R) :
    M.charpoly = X ^ 3 - C M.trace * X ^ 2 + C (M.principalMinorSum 2) * X - C M.det := by
  rw [principalMinorSum_two_fin_three]
  exact charpoly_fin_three_eq M

/-- Evaluation of the characteristic polynomial of a `3 × 3` matrix at `r : R`. -/
theorem eval_charpoly_fin_three (M : Matrix (Fin 3) (Fin 3) R) (r : R) :
    M.charpoly.eval r =
      r ^ 3 - M.trace * r ^ 2 + M.principalMinorSum 2 * r - M.det := by
  rw [charpoly_fin_three]
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]

/-- Algebra evaluation `aeval z M.charpoly` for a `3 × 3` matrix over an `R`-algebra `S`. -/
theorem aeval_charpoly_fin_three {S : Type*} [CommRing S] [Algebra R S]
    (M : Matrix (Fin 3) (Fin 3) R) (z : S) :
    aeval z M.charpoly =
      z ^ 3 - algebraMap R S M.trace * z ^ 2 +
        algebraMap R S (M.principalMinorSum 2) * z - algebraMap R S M.det := by
  rw [charpoly_fin_three]
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]

end CharpolyFinThree

end Matrix

/-! ### 2. Cubic Routh–Hurwitz Criterion (`Polynomial`) -/

namespace Polynomial

section CubicRouthHurwitz

/-- Every monic real cubic `r ^ 3 + a₁ * r ^ 2 + a₂ * r + a₃` has at least one real root. -/
theorem exists_real_root_of_cubic (a₁ a₂ a₃ : ℝ) :
    ∃ r : ℝ, r ^ 3 + a₁ * r ^ 2 + a₂ * r + a₃ = 0 := by
  let p : ℝ[X] := X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃
  have hdeg : p.natDegree = 3 := by
    have hlow :
        (C a₁ * X ^ 2 + C a₂ * X + C a₃ : ℝ[X]).natDegree < (X ^ 3 : ℝ[X]).natDegree := by
      rw [natDegree_X_pow]; compute_degree!
    have hp : p = X ^ 3 + (C a₁ * X ^ 2 + C a₂ * X + C a₃) := by dsimp [p]; ring
    rw [hp, natDegree_add_eq_left_of_natDegree_lt hlow, natDegree_X_pow]
  obtain ⟨r, hr⟩ :=
    IsRealClosed.exists_isRoot_of_odd_natDegree (f := p) (by rw [hdeg]; exact ⟨1, rfl⟩)
  exact ⟨r, by simpa only [p, IsRoot.def, eval_add, eval_mul, eval_pow, eval_X, eval_C] using hr⟩

/-- Over any commutative ring `R`, if `r` is a root of `z ^ 3 + a₁ * z ^ 2 + a₂ * z + a₃`, then
the cubic factors as `(z - r) * (z ^ 2 + (a₁ + r) * z + (a₂ + r * (a₁ + r)))`. -/
theorem cubic_factor_of_root {R : Type*} [CommRing R] {a₁ a₂ a₃ r : R}
    (hr : r ^ 3 + a₁ * r ^ 2 + a₂ * r + a₃ = 0) (z : R) :
    z ^ 3 + a₁ * z ^ 2 + a₂ * z + a₃ =
      (z - r) * (z ^ 2 + (a₁ + r) * z + (a₂ + r * (a₁ + r))) := by
  linear_combination hr

/-- **Cubic Routh–Hurwitz criterion**: every complex root `z` of the real monic cubic
`z ^ 3 + a₁ * z ^ 2 + a₂ * z + a₃ = 0` has strictly negative real part if and only if
`0 < a₁`, `0 < a₂`, `0 < a₃`, and `a₃ < a₁ * a₂`. -/
theorem forall_re_neg_of_cubic_iff (a₁ a₂ a₃ : ℝ) :
    (∀ z : ℂ, z ^ 3 + (a₁ : ℂ) * z ^ 2 + (a₂ : ℂ) * z + (a₃ : ℂ) = 0 → z.re < 0) ↔
      0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ a₃ < a₁ * a₂ := by
  obtain ⟨r, hr⟩ := exists_real_root_of_cubic a₁ a₂ a₃
  set s : ℝ := -r
  set p : ℝ := a₁ + r
  set q : ℝ := a₂ + r * (a₁ + r)
  have hrC : (r : ℂ) ^ 3 + (a₁ : ℂ) * (r : ℂ) ^ 2 + (a₂ : ℂ) * (r : ℂ) + (a₃ : ℂ) = 0 := by
    exact_mod_cast hr
  have hfac (z : ℂ) :
      z ^ 3 + (a₁ : ℂ) * z ^ 2 + (a₂ : ℂ) * z + (a₃ : ℂ) =
        (z - (r : ℂ)) * (z ^ 2 + (p : ℂ) * z + (q : ℂ)) := by
    simpa only [p, q, Complex.ofReal_add, Complex.ofReal_mul] using cubic_factor_of_root hrC z
  have ha₁_eq : a₁ = s + p := by dsimp [s, p]; ring
  have ha₂_eq : a₂ = q + s * p := by dsimp [s, p, q]; ring
  have ha₃_eq : a₃ = s * q := by dsimp [s, q]; linear_combination hr
  have hrouth_eq : a₁ * a₂ - a₃ = p * (s ^ 2 + a₂) := by
    rw [ha₁_eq, ha₂_eq, ha₃_eq]; ring
  constructor
  · intro hall
    have hr_neg : r < 0 := by simpa only [Complex.ofReal_re] using hall (r : ℂ) hrC
    have hs_pos : 0 < s := neg_pos.mpr hr_neg
    have hquad : ∀ μ : ℂ, μ ^ 2 + (p : ℂ) * μ + (q : ℂ) = 0 → μ.re < 0 := fun μ hμ ↦
      hall μ (by rw [hfac μ, hμ, mul_zero])
    obtain ⟨hp_pos, hq_pos⟩ := (ODE.forall_re_neg_of_quadratic_iff p q).mp hquad
    have ha₂_pos : 0 < a₂ := by rw [ha₂_eq]; nlinarith
    exact ⟨by linarith [ha₁_eq], ha₂_pos, by rw [ha₃_eq]; exact mul_pos hs_pos hq_pos, by
      have : 0 < a₁ * a₂ - a₃ := by rw [hrouth_eq]; nlinarith [sq_nonneg s]
      linarith⟩
  · rintro ⟨ha₁, ha₂, ha₃, hprod⟩ z hz
    have hr_neg : r < 0 := by
      by_contra h
      push Not at h
      have hge : 0 ≤ r ^ 3 + a₁ * r ^ 2 + a₂ * r := by positivity
      linarith [hr]
    have hs_pos : 0 < s := neg_pos.mpr hr_neg
    have hq_pos : 0 < q := by nlinarith [ha₃_eq]
    have hp_pos : 0 < p := by
      have hs2_pos : 0 < s ^ 2 + a₂ := by nlinarith [sq_nonneg s]
      nlinarith [hrouth_eq]
    rw [hfac z, mul_eq_zero] at hz
    rcases hz with hlin | hquad
    · have hzr : z = (r : ℂ) := sub_eq_zero.mp hlin
      simpa only [hzr, Complex.ofReal_re] using hr_neg
    · exact (ODE.forall_re_neg_of_quadratic_iff p q).mpr ⟨hp_pos, hq_pos⟩ z hquad

/-- Minimal three-inequality form of the cubic Routh–Hurwitz criterion (`0 < a₁`, `0 < a₃`, and
`a₃ < a₁ * a₂` already imply `0 < a₂`). -/
theorem forall_re_neg_of_cubic_iff_minimal (a₁ a₂ a₃ : ℝ) :
    (∀ z : ℂ, z ^ 3 + (a₁ : ℂ) * z ^ 2 + (a₂ : ℂ) * z + (a₃ : ℂ) = 0 → z.re < 0) ↔
      0 < a₁ ∧ 0 < a₃ ∧ a₃ < a₁ * a₂ := by
  rw [forall_re_neg_of_cubic_iff]
  exact ⟨fun ⟨h₁, _, h₃, hp⟩ ↦ ⟨h₁, h₃, hp⟩, fun ⟨h₁, h₃, hp⟩ ↦ ⟨h₁, by nlinarith, h₃, hp⟩⟩

/-- Cubic Routh–Hurwitz criterion stated via `Polynomial.aeval` on a real cubic polynomial. -/
theorem forall_re_neg_of_aeval_cubic_iff (a₁ a₂ a₃ : ℝ) :
    (∀ z : ℂ, aeval z (X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃) = 0 → z.re < 0) ↔
      0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ a₃ < a₁ * a₂ := by
  have heq : ∀ z : ℂ,
      aeval z (X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃) =
        z ^ 3 + (a₁ : ℂ) * z ^ 2 + (a₂ : ℂ) * z + (a₃ : ℂ) := fun z ↦ by
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]; rfl
  simpa only [heq] using forall_re_neg_of_cubic_iff a₁ a₂ a₃

/-- Cubic Routh–Hurwitz criterion stated via `Polynomial.eval` over `ℂ`. -/
theorem forall_re_neg_of_eval_cubic_iff (a₁ a₂ a₃ : ℝ) :
    (∀ z : ℂ, (X ^ 3 + C (a₁ : ℂ) * X ^ 2 + C (a₂ : ℂ) * X + C (a₃ : ℂ)).eval z = 0 → z.re < 0) ↔
      0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ a₃ < a₁ * a₂ := by
  have heq : ∀ z : ℂ,
      (X ^ 3 + C (a₁ : ℂ) * X ^ 2 + C (a₂ : ℂ) * X + C (a₃ : ℂ)).eval z =
        z ^ 3 + (a₁ : ℂ) * z ^ 2 + (a₂ : ℂ) * z + (a₃ : ℂ) := fun z ↦ by
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  simpa only [heq] using forall_re_neg_of_cubic_iff a₁ a₂ a₃

/-- **Hopf boundary purely imaginary root**: when `0 < a₂` and `a₃ = a₁ * a₂`, the cubic
`z ^ 3 + a₁ * z ^ 2 + a₂ * z + a₃` factors as `(z + a₁) * (z ^ 2 + a₂)` and has the purely
imaginary root `z = i * √a₂` with `z.re = 0` and `0 < z.im`. -/
theorem exists_purelyImaginary_root_of_cubic_hopf {a₁ a₂ a₃ : ℝ} (ha₂ : 0 < a₂)
    (hhopf : a₃ = a₁ * a₂) :
    ∃ z : ℂ, z.re = 0 ∧ 0 < z.im ∧
      z ^ 3 + (a₁ : ℂ) * z ^ 2 + (a₂ : ℂ) * z + (a₃ : ℂ) = 0 := by
  let z : ℂ := ⟨0, Real.sqrt a₂⟩
  refine ⟨z, rfl, Real.sqrt_pos.mpr ha₂, ?_⟩
  have hz_sq : z ^ 2 = -(a₂ : ℂ) := by
    apply Complex.ext
    · simp only [z, sq, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, mul_zero, zero_sub]
      rw [Real.mul_self_sqrt ha₂.le]
    · simp only [z, sq, Complex.mul_im, Complex.neg_im, Complex.ofReal_im, mul_zero, zero_mul,
        add_zero, neg_zero]
  have hz3 : z ^ 3 = -(a₂ : ℂ) * z := by rw [pow_succ, hz_sq]
  rw [hz3, hz_sq, hhopf, Complex.ofReal_mul]
  ring

end CubicRouthHurwitz

end Polynomial

/-! ### 3. General Consequences and Low-Dimensional Criteria for `Matrix.IsHurwitzStable` -/

namespace Matrix

section GeneralHurwitz

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Sign of the determinant of a Hurwitz-stable matrix**: for every finite index type `ι` and
every Hurwitz-stable real matrix `M : Matrix ι ι ℝ`, `(-1) ^ Fintype.card ι * M.det > 0`. -/
theorem IsHurwitzStable.neg_one_pow_mul_det_pos {M : Matrix ι ι ℝ} (hM : M.IsHurwitzStable) :
    0 < (-1 : ℝ) ^ Fintype.card ι * M.det := by
  have hroots : ∀ y : ℝ, M.charpoly.IsRoot y → y < 0 := fun y hy ↦ by
    have hC : aeval (y : ℂ) M.charpoly = 0 := by
      have hcast : aeval (algebraMap ℝ ℂ y) M.charpoly = algebraMap ℝ ℂ (M.charpoly.eval y) := by
        rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
          Polynomial.eval₂_id]
      change aeval (algebraMap ℝ ℂ y) M.charpoly = 0
      rw [hcast, hy.eq_zero, map_zero]
    simpa only [Complex.ofReal_re] using isHurwitzStable_iff.mp hM (y : ℂ) hC
  have hlc : 0 ≤ M.charpoly.leadingCoeff := by
    rw [M.charpoly_monic.leadingCoeff]; exact zero_le_one
  have heval : 0 < M.charpoly.eval 0 :=
    Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg hroots hlc
  have h0 : M.charpoly.eval 0 = (-1 : ℝ) ^ Fintype.card ι * M.det := by
    rw [Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg]
  rwa [h0] at heval

/-- Every Hurwitz-stable real matrix has nonzero determinant. -/
theorem IsHurwitzStable.det_ne_zero {M : Matrix ι ι ℝ} (hM : M.IsHurwitzStable) :
    M.det ≠ 0 := by
  intro hdet
  have hpos := hM.neg_one_pow_mul_det_pos
  rw [hdet, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- The determinant of a Hurwitz-stable real matrix is a unit in `ℝ`. -/
theorem IsHurwitzStable.isUnit_det {M : Matrix ι ι ℝ} (hM : M.IsHurwitzStable) :
    IsUnit M.det :=
  isUnit_iff_ne_zero.mpr hM.det_ne_zero

/-- Every Hurwitz-stable real matrix is invertible (`IsUnit M`). -/
theorem IsHurwitzStable.isUnit {M : Matrix ι ι ℝ} (hM : M.IsHurwitzStable) :
    IsUnit M :=
  (Matrix.isUnit_iff_isUnit_det M).mpr hM.isUnit_det

/-- Multiplication `M.mulVec` by a Hurwitz-stable real matrix is bijective. -/
theorem IsHurwitzStable.mulVec_bijective {M : Matrix ι ι ℝ} (hM : M.IsHurwitzStable) :
    Function.Bijective M.mulVec := by
  have hleft : Function.LeftInverse M⁻¹.mulVec M.mulVec := fun v ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM.isUnit_det, Matrix.one_mulVec]
  have hright : Function.RightInverse M⁻¹.mulVec M.mulVec := fun v ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM.isUnit_det, Matrix.one_mulVec]
  exact ⟨hleft.injective, hright.surjective⟩

/-- The linear map `M.mulVecLin` of a Hurwitz-stable real matrix is bijective. -/
theorem IsHurwitzStable.mulVecLin_bijective {M : Matrix ι ι ℝ} (hM : M.IsHurwitzStable) :
    Function.Bijective M.mulVecLin :=
  hM.mulVec_bijective

/-- In odd dimension, every Hurwitz-stable real matrix has strictly negative determinant. -/
theorem IsHurwitzStable.det_neg_of_odd {M : Matrix ι ι ℝ} (hM : M.IsHurwitzStable)
    (hodd : Odd (Fintype.card ι)) : M.det < 0 := by
  have hpos := hM.neg_one_pow_mul_det_pos
  rw [Odd.neg_one_pow hodd, neg_one_mul] at hpos
  linarith

/-- In even dimension, every Hurwitz-stable real matrix has strictly positive determinant. -/
theorem IsHurwitzStable.det_pos_of_even {M : Matrix ι ι ℝ} (hM : M.IsHurwitzStable)
    (heven : Even (Fintype.card ι)) : 0 < M.det := by
  have hpos := hM.neg_one_pow_mul_det_pos
  rwa [Even.neg_one_pow heven, one_mul] at hpos

private lemma multiset_sum_neg_of_forall_neg {s : Multiset ℝ} (hne : s ≠ 0)
    (hneg : ∀ x ∈ s, x < 0) : s.sum < 0 := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | cons a t ih =>
    rw [Multiset.sum_cons]
    have ha : a < 0 := hneg a (Multiset.mem_cons_self a t)
    by_cases ht : t = 0
    · simp only [ht, Multiset.sum_zero, add_zero]; exact ha
    · have := ih ht fun x hx ↦ hneg x (Multiset.mem_cons_of_mem hx)
      linarith

/-- On any nonempty finite index type `ι`, every Hurwitz-stable real matrix has strictly negative
trace (being the sum of the real parts of its complex eigenvalues). -/
theorem IsHurwitzStable.trace_neg [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHurwitzStable) :
    M.trace < 0 := by
  let P : ℂ[X] := (M.map (algebraMap ℝ ℂ)).charpoly
  have hsplits : P.Splits := IsAlgClosed.splits P
  have hmonic : P.Monic := Matrix.charpoly_monic _
  have hdeg : P.natDegree = Fintype.card ι := Matrix.charpoly_natDegree_eq_dim _
  have hcard : P.roots.card = Fintype.card ι := by
    rw [← hdeg, hsplits.natDegree_eq_card_roots]
  have hne : P.roots ≠ 0 := fun h0 ↦ by
    rw [h0, Multiset.card_zero] at hcard; exact Fintype.card_ne_zero hcard.symm
  have hnext : P.nextCoeff = -(M.trace : ℂ) := by
    have hdeg_pos : P.natDegree ≠ 0 := by rw [hdeg]; exact Fintype.card_ne_zero
    rw [Polynomial.nextCoeff_of_natDegree_pos (Nat.pos_of_ne_zero hdeg_pos), hdeg]
    have htr : (M.trace : ℂ) = -P.coeff (Fintype.card ι - 1) := by
      have hmap : (M.map (algebraMap ℝ ℂ)).trace = (M.trace : ℂ) := by
        change (M.map (algebraMap ℝ ℂ)).trace = algebraMap ℝ ℂ M.trace
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum]
      simpa only [hmap] using Matrix.trace_eq_neg_charpoly_coeff (M.map (algebraMap ℝ ℂ))
    linear_combination htr
  have hsumC : P.roots.sum = (M.trace : ℂ) := by
    have hns := hsplits.nextCoeff_eq_neg_sum_roots_of_monic hmonic
    rw [hnext] at hns
    exact neg_inj.mp hns.symm
  have hsumR : (P.roots.map Complex.re).sum = M.trace := by
    have hre : (P.roots.sum).re = (P.roots.map Complex.re).sum := by
      exact (map_multiset_sum Complex.reAddGroupHom P.roots)
    rw [← hre, hsumC, Complex.ofReal_re]
  rw [← hsumR]
  refine multiset_sum_neg_of_forall_neg (by simpa using hne) fun x hx ↦ ?_
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
  have hroot : P.eval z = 0 := Polynomial.isRoot_of_mem_roots hz
  have haeval : aeval z M.charpoly = 0 := by
    rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map]
    exact hroot
  exact isHurwitzStable_iff.mp hM z haeval

/-- Transposition preserves Hurwitz stability. -/
@[simp, grind =]
theorem isHurwitzStable_transpose_iff (M : Matrix ι ι ℝ) :
    Mᵀ.IsHurwitzStable ↔ M.IsHurwitzStable := by
  simp only [isHurwitzStable_iff, Matrix.charpoly_transpose]

/-- Simultaneous row and column reindexing preserves Hurwitz stability. -/
theorem isHurwitzStable_reindex_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (M : Matrix ι ι ℝ) :
    (Matrix.reindex e e M).IsHurwitzStable ↔ M.IsHurwitzStable := by
  simp only [isHurwitzStable_iff, Matrix.charpoly_reindex]

/-- Positive scalar rescaling preserves Hurwitz stability. -/
theorem isHurwitzStable_smul_iff {c : ℝ} (hc : 0 < c) (M : Matrix ι ι ℝ) :
    (c • M).IsHurwitzStable ↔ M.IsHurwitzStable := by
  simp only [isHurwitzStable_iff_forall_eigenvector]
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hmap : (c • M).map (algebraMap ℝ ℂ) = (c : ℂ) • M.map (algebraMap ℝ ℂ) := by
    ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]; rfl
  constructor
  · intro h z v hv hmv
    have hmul : (c • M).map (algebraMap ℝ ℂ) *ᵥ v = ((c : ℂ) * z) • v := by
      rw [hmap, Matrix.smul_mulVec, hmv, smul_smul]
    have hre : ((c : ℂ) * z).re < 0 := h ((c : ℂ) * z) v hv hmul
    rw [Complex.re_ofReal_mul] at hre
    exact neg_of_mul_neg_right hre hc.le
  · intro h z v hv hmv
    rw [hmap, Matrix.smul_mulVec] at hmv
    have hmv' : M.map (algebraMap ℝ ℂ) *ᵥ v = ((c : ℂ)⁻¹ * z) • v := by
      simpa only [smul_smul, inv_mul_cancel₀ hc0, one_smul] using congrArg ((c : ℂ)⁻¹ • ·) hmv
    have hre : ((c : ℂ)⁻¹ * z).re < 0 := h ((c : ℂ)⁻¹ * z) v hv hmv'
    have hcast : ((c : ℂ)⁻¹ * z).re = c⁻¹ * z.re := by
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
    rw [hcast] at hre
    exact neg_of_mul_neg_right hre (inv_pos.mpr hc).le

/-- A real diagonal matrix is Hurwitz stable if and only if every diagonal entry is negative. -/
theorem isHurwitzStable_diagonal_iff (d : ι → ℝ) :
    (Matrix.diagonal d).IsHurwitzStable ↔ ∀ i, d i < 0 := by
  rw [isHurwitzStable_iff_forall_eigenvector]
  constructor
  · intro h i
    let e : ι → ℂ := Pi.single i (1 : ℂ)
    have he : e ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [e] using congrFun h0 i)
    have hmv : (Matrix.diagonal d).map (algebraMap ℝ ℂ) *ᵥ e = (d i : ℂ) • e := by
      ext j
      by_cases hji : j = i
      · subst hji
        simp only [e, Matrix.map_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, Pi.smul_apply, smul_eq_mul]; rfl
      · simp only [e, Matrix.map_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, hji, Pi.smul_apply, smul_eq_mul, map_zero]
    simpa only [Complex.ofReal_re] using h (d i : ℂ) e he hmv
  · intro hd z v hv hmv
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
    have hcoord := congrFun hmv i
    have hdiag : ((Matrix.diagonal d).map (algebraMap ℝ ℂ) *ᵥ v) i = (d i : ℂ) * v i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]; rfl
      · intro j _ hji; simp [hji.symm]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    rw [hdiag, Pi.smul_apply, smul_eq_mul] at hcoord
    have hz : z = (d i : ℂ) := (mul_left_inj' hi).mp hcoord.symm
    simpa only [hz, Complex.ofReal_re] using hd i

/-- On a nonempty finite index type `ι`, the scalar matrix `c • 1` is Hurwitz stable iff `c < 0`. -/
theorem isHurwitzStable_smul_one_iff [Nonempty ι] (c : ℝ) :
    (c • (1 : Matrix ι ι ℝ)).IsHurwitzStable ↔ c < 0 := by
  have hdiag : c • (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun _ : ι ↦ c) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hdiag, isHurwitzStable_diagonal_iff]
  exact ⟨fun h ↦ h (Classical.arbitrary ι), fun hc _ ↦ hc⟩

/-- The negative identity matrix `-1 : Matrix ι ι ℝ` is always Hurwitz stable. -/
theorem isHurwitzStable_neg_one : (-1 : Matrix ι ι ℝ).IsHurwitzStable := by
  have hdiag : (-1 : Matrix ι ι ℝ) = Matrix.diagonal (fun _ : ι ↦ (-1 : ℝ)) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hdiag, isHurwitzStable_diagonal_iff]
  intro _; norm_num

/-- On a nonempty finite index type `ι`, the zero matrix is not Hurwitz stable. -/
theorem not_isHurwitzStable_zero [Nonempty ι] : ¬ (0 : Matrix ι ι ℝ).IsHurwitzStable := by
  intro h
  have h0 : (0 : Matrix ι ι ℝ) = (0 : ℝ) • (1 : Matrix ι ι ℝ) := by simp
  rw [h0, isHurwitzStable_smul_one_iff] at h
  exact lt_irrefl 0 h

/-- On a nonempty finite index type `ι`, the identity matrix is not Hurwitz stable. -/
theorem not_isHurwitzStable_one [Nonempty ι] : ¬ (1 : Matrix ι ι ℝ).IsHurwitzStable := by
  intro h
  have h1 : (1 : Matrix ι ι ℝ) = (1 : ℝ) • (1 : Matrix ι ι ℝ) := by simp
  rw [h1, isHurwitzStable_smul_one_iff] at h
  exact not_lt.mpr zero_le_one h

end GeneralHurwitz

/-! ### 4. `2 × 2` and `3 × 3` Matrix Routh–Hurwitz Criteria -/

section LowDimHurwitz

/-- **`2 × 2` matrix Routh–Hurwitz criterion**: `M : Matrix (Fin 2) (Fin 2) ℝ` is Hurwitz stable
if and only if `M.trace < 0` and `0 < M.det`. -/
theorem isHurwitzStable_fin_two_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.IsHurwitzStable ↔ M.trace < 0 ∧ 0 < M.det := by
  rw [isHurwitzStable_iff, ← ODE.forall_re_neg_of_charpoly_finTwo_iff]
  refine forall_congr' fun z ↦ ?_
  have heq : aeval z M.charpoly = (M.map Complex.ofReal).charpoly.eval z := by
    have hmap : M.map Complex.ofReal = M.map (algebraMap ℝ ℂ) := rfl
    rw [hmap, Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [heq]

/-- **`3 × 3` matrix Routh–Hurwitz criterion from an explicit cubic charpoly**: if
`M.charpoly = X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃`, then `M` is Hurwitz stable if and only if
`0 < a₁`, `0 < a₂`, `0 < a₃`, and `a₃ < a₁ * a₂`. -/
theorem isHurwitzStable_fin_three_iff_of_charpoly {M : Matrix (Fin 3) (Fin 3) ℝ} {a₁ a₂ a₃ : ℝ}
    (hchar : M.charpoly = X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃) :
    M.IsHurwitzStable ↔ 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ a₃ < a₁ * a₂ := by
  rw [isHurwitzStable_iff, hchar, Polynomial.forall_re_neg_of_aeval_cubic_iff]

/-- Implication form of the `3 × 3` Routh–Hurwitz criterion given an explicit monic cubic
characteristic polynomial `M.charpoly = X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃`. -/
theorem isHurwitzStable_fin_three_of_routhHurwitz {M : Matrix (Fin 3) (Fin 3) ℝ} {a₁ a₂ a₃ : ℝ}
    (hchar : M.charpoly = X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hprod : a₃ < a₁ * a₂) :
    M.IsHurwitzStable :=
  (isHurwitzStable_fin_three_iff_of_charpoly hchar).mpr ⟨ha₁, ha₂, ha₃, hprod⟩

/-- **`3 × 3` matrix Routh–Hurwitz criterion (charpoly-coefficient form)**: `M` is Hurwitz stable
if and only if `a₁ = -M.trace > 0`, `a₂ = M.principalMinorSum 2 > 0`, `a₃ = -M.det > 0`, and
`a₃ < a₁ * a₂`. -/
theorem isHurwitzStable_fin_three_iff_charpoly (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.IsHurwitzStable ↔
      0 < -M.trace ∧ 0 < M.principalMinorSum 2 ∧ 0 < -M.det ∧
        -M.det < -M.trace * M.principalMinorSum 2 := by
  have hchar :
      M.charpoly =
        X ^ 3 + C (-M.trace) * X ^ 2 + C (M.principalMinorSum 2) * X + C (-M.det) := by
    rw [charpoly_fin_three, map_neg, map_neg]; ring
  exact isHurwitzStable_fin_three_iff_of_charpoly hchar

/-- **`3 × 3` matrix Routh–Hurwitz criterion (invariant form)**: `M` is Hurwitz stable if and
only if `M.trace < 0`, `0 < M.principalMinorSum 2`, `M.det < 0`, and
`M.trace * M.principalMinorSum 2 < M.det`. -/
theorem isHurwitzStable_fin_three_iff (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.IsHurwitzStable ↔
      M.trace < 0 ∧ 0 < M.principalMinorSum 2 ∧ M.det < 0 ∧
        M.trace * M.principalMinorSum 2 < M.det := by
  rw [isHurwitzStable_fin_three_iff_charpoly]
  exact ⟨fun ⟨h₁, h₂, h₃, hp⟩ ↦ ⟨by linarith, h₂, by linarith, by linarith⟩,
    fun ⟨h₁, h₂, h₃, hp⟩ ↦ ⟨by linarith, h₂, by linarith, by linarith⟩⟩

/-- Minimal three-inequality form of the `3 × 3` matrix Routh–Hurwitz criterion
(`M.trace < 0`, `M.det < 0`, and `M.trace * M.principalMinorSum 2 < M.det` already force
`0 < M.principalMinorSum 2`). -/
theorem isHurwitzStable_fin_three_iff_minimal (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.IsHurwitzStable ↔
      M.trace < 0 ∧ M.det < 0 ∧ M.trace * M.principalMinorSum 2 < M.det := by
  rw [isHurwitzStable_fin_three_iff]
  exact ⟨fun ⟨h₁, _, h₃, hp⟩ ↦ ⟨h₁, h₃, hp⟩, fun ⟨h₁, h₃, hp⟩ ↦ ⟨h₁, by nlinarith, h₃, hp⟩⟩

/-- Entrywise `3 × 3` matrix Routh–Hurwitz criterion with `M.principalMinorSum 2` expanded into
the three explicit `2 × 2` principal minors. -/
theorem isHurwitzStable_fin_three_iff_entries (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.IsHurwitzStable ↔
      M.trace < 0 ∧
      0 < (M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
        (M 1 1 * M 2 2 - M 1 2 * M 2 1) ∧
      M.det < 0 ∧
      M.trace * ((M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
        (M 1 1 * M 2 2 - M 1 2 * M 2 1)) < M.det := by
  rw [isHurwitzStable_fin_three_iff, principalMinorSum_two_fin_three]

end LowDimHurwitz

/-! ### 5. Non-Vacuity Positive Witnesses and Sharpness Counterexamples -/

section Witnesses

private def companionCubic (a₁ a₂ a₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1 | 1, 2 => 1
    | 2, 0 => -a₃ | 2, 1 => -a₂ | 2, 2 => -a₁
    | _, _ => 0

private lemma companionCubic_invariants (a₁ a₂ a₃ : ℝ) :
    -(companionCubic a₁ a₂ a₃).trace = a₁ ∧
    (companionCubic a₁ a₂ a₃).principalMinorSum 2 = a₂ ∧
    -(companionCubic a₁ a₂ a₃).det = a₃ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.trace_fin_three]; simp [companionCubic]
  · rw [principalMinorSum_two_fin_three]; simp [companionCubic]
  · rw [Matrix.det_fin_three]; simp [companionCubic]

private lemma companionCubic_not_isHurwitzStable {a₁ a₂ a₃ : ℝ}
    (hfail : ¬ (0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ a₃ < a₁ * a₂)) :
    ¬ (companionCubic a₁ a₂ a₃).IsHurwitzStable := by
  obtain ⟨htr, hm2, hdet⟩ := companionCubic_invariants a₁ a₂ a₃
  rw [isHurwitzStable_fin_three_iff_charpoly, htr, hm2, hdet]
  exact hfail

/-- Positive `[Nontrivial]` witnesses for `Matrix.IsHurwitzStable` on `Matrix (Fin 3) (Fin 3) ℝ`:
1. The negative identity matrix `-1 : Matrix (Fin 3) (Fin 3) ℝ` (`a₁ = 3`, `a₂ = 3`, `a₃ = 1`).
2. A genuinely coupled (non-diagonal, non-triangular) Hurwitz-stable matrix with entries
   `[[-2, 1, 0], [-1, -2, 1], [1, 0, -1]]` (`trace = -5`, `principalMinorSum 2 = 9`, `det = -4`),
   together with bijectivity of its `mulVec` action. -/
theorem exists_isHurwitzStable_fin_three_witnesses :
    ((-1 : Matrix (Fin 3) (Fin 3) ℝ).IsHurwitzStable ∧
      (-1 : Matrix (Fin 3) (Fin 3) ℝ).trace = -3 ∧
      (-1 : Matrix (Fin 3) (Fin 3) ℝ).principalMinorSum 2 = 3 ∧
      (-1 : Matrix (Fin 3) (Fin 3) ℝ).det = -1) ∧
    (∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      M 0 1 ≠ 0 ∧ M 1 0 ≠ 0 ∧ M 1 2 ≠ 0 ∧ M 2 0 ≠ 0 ∧
      M.trace = -5 ∧ M.principalMinorSum 2 = 9 ∧ M.det = -4 ∧
      M.IsHurwitzStable ∧ Function.Bijective M.mulVec) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => -2 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => -2 | 1, 2 => 1
      | 2, 0 => 1 | 2, 2 => -1 | _, _ => 0
  have hM_tr : M.trace = -5 := by rw [Matrix.trace_fin_three]; norm_num [M]
  have hM_m2 : M.principalMinorSum 2 = 9 := by rw [principalMinorSum_two_fin_three]; norm_num [M]
  have hM_det : M.det = -4 := by rw [Matrix.det_fin_three]; norm_num [M]
  have hM_stab : M.IsHurwitzStable := by
    rw [isHurwitzStable_fin_three_iff, hM_tr, hM_m2, hM_det]; norm_num
  refine ⟨⟨isHurwitzStable_neg_one, ?_, ?_, ?_⟩,
    ⟨M, by norm_num [M], by norm_num [M], by norm_num [M], by norm_num [M],
      hM_tr, hM_m2, hM_det, hM_stab, hM_stab.mulVec_bijective⟩⟩
  · rw [Matrix.trace_fin_three]; norm_num
  · rw [principalMinorSum_two_fin_three]; norm_num
  · rw [Matrix.det_fin_three]; norm_num

/-- Sharpness negative witnesses isolating each of the four cubic Routh–Hurwitz inequalities
individually on `Matrix (Fin 3) (Fin 3) ℝ`:
1. **Exact Hopf boundary** (`a₁ = 1`, `a₂ = 1`, `a₃ = 1`, `a₁ * a₂ = a₃`): block matrix with
   eigenvalues `-1, ±i`, verifying `aeval Complex.I M.charpoly = 0` and `¬M.IsHurwitzStable`.
2. **Strict Hopf violation** (`a₁ = 1`, `a₂ = 1`, `a₃ = 2 > a₁ * a₂`): all three coefficient signs
   are strictly positive yet `¬M.IsHurwitzStable`.
3. **Zero determinant boundary** (`a₁ = 2 > 0`, `a₂ = 1 > 0`, `a₃ = 0`, `a₃ < a₁ * a₂`):
   singular diagonal matrix with root `0`, isolating `0 < a₃`.
4. **Zero and negative second invariant** (`a₁ = 1 > 0`, `a₃ = 1 > 0` with `a₂ = 0` and with
   `a₂ = -1`), isolating `0 < a₂`.
5. **Zero and negative trace invariant** (`a₂ = 1 > 0`, `a₃ = 1 > 0` with `a₁ = 0` and with
   `a₁ = -1`), isolating `0 < a₁`. -/
theorem exists_not_isHurwitzStable_fin_three_sharpness :
    (∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      -M.trace = 1 ∧ M.principalMinorSum 2 = 1 ∧ -M.det = 1 ∧
      aeval (-1 : ℂ) M.charpoly = 0 ∧ aeval Complex.I M.charpoly = 0 ∧
      aeval (-Complex.I) M.charpoly = 0 ∧ ¬ M.IsHurwitzStable) ∧
    (∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      0 < -M.trace ∧ 0 < M.principalMinorSum 2 ∧ 0 < -M.det ∧
      -M.trace * M.principalMinorSum 2 < -M.det ∧ ¬ M.IsHurwitzStable) ∧
    (∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      0 < -M.trace ∧ 0 < M.principalMinorSum 2 ∧ -M.det = 0 ∧
      -M.det < -M.trace * M.principalMinorSum 2 ∧ aeval (0 : ℂ) M.charpoly = 0 ∧
      ¬ M.IsHurwitzStable) ∧
    (∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      0 < -M.trace ∧ M.principalMinorSum 2 = 0 ∧ 0 < -M.det ∧ ¬ M.IsHurwitzStable) ∧
    (∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      0 < -M.trace ∧ M.principalMinorSum 2 < 0 ∧ 0 < -M.det ∧ ¬ M.IsHurwitzStable) ∧
    (∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      -M.trace = 0 ∧ 0 < M.principalMinorSum 2 ∧ 0 < -M.det ∧ ¬ M.IsHurwitzStable) ∧
    (∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      -M.trace < 0 ∧ 0 < M.principalMinorSum 2 ∧ 0 < -M.det ∧ ¬ M.IsHurwitzStable) := by
  let Mhopf : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => -1 | 1, 2 => 1 | 2, 1 => -1 | _, _ => 0
  have hHopf_tr : -Mhopf.trace = 1 := by rw [Matrix.trace_fin_three]; norm_num [Mhopf]
  have hHopf_m2 : Mhopf.principalMinorSum 2 = 1 := by
    rw [principalMinorSum_two_fin_three]; norm_num [Mhopf]
  have hHopf_det : -Mhopf.det = 1 := by rw [Matrix.det_fin_three]; norm_num [Mhopf]
  have hHopf_eval (z : ℂ) : aeval z Mhopf.charpoly = z ^ 3 + z ^ 2 + z + 1 := by
    rw [aeval_charpoly_fin_three, show Mhopf.trace = -1 by linarith, hHopf_m2,
      show Mhopf.det = -1 by linarith]
    simp only [map_neg, map_one]; ring
  let Mdet0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun i ↦ if i = 2 then 0 else -1
  have hdet0_tr : -Mdet0.trace = 2 := by rw [Matrix.trace_fin_three]; norm_num [Mdet0]
  have hdet0_m2 : Mdet0.principalMinorSum 2 = 1 := by
    rw [principalMinorSum_two_fin_three]; norm_num [Mdet0]
  have hdet0_det : -Mdet0.det = 0 := by rw [Matrix.det_fin_three]; norm_num [Mdet0]
  have h1 := companionCubic_invariants 1 1 2
  have h2 := companionCubic_invariants 1 0 1
  have h3 := companionCubic_invariants 1 (-1) 1
  have h4 := companionCubic_invariants 0 1 1
  have h5 := companionCubic_invariants (-1) 1 1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Mhopf, hHopf_tr, hHopf_m2, hHopf_det, ?_, ?_, ?_, ?_⟩
    · rw [hHopf_eval]; ring
    · rw [hHopf_eval, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring,
        Complex.I_sq]; ring
    · rw [hHopf_eval,
        show (-Complex.I) ^ 3 = -(Complex.I ^ 2 * Complex.I) by ring,
        show (-Complex.I) ^ 2 = Complex.I ^ 2 by ring, Complex.I_sq]; ring
    · rw [isHurwitzStable_fin_three_iff_charpoly, hHopf_tr, hHopf_m2, hHopf_det]; norm_num
  · exact ⟨companionCubic 1 1 2, by linarith, by linarith, by linarith,
      by rw [h1.1, h1.2.1, h1.2.2]; norm_num, companionCubic_not_isHurwitzStable (by norm_num)⟩
  · refine ⟨Mdet0, by linarith, by linarith, hdet0_det,
      by rw [hdet0_det, hdet0_tr, hdet0_m2]; norm_num, ?_, ?_⟩
    · rw [aeval_charpoly_fin_three, show Mdet0.det = 0 by linarith]; simp
    · rw [isHurwitzStable_fin_three_iff_charpoly, hdet0_det]; norm_num
  · exact ⟨companionCubic 1 0 1, by linarith, h2.2.1, by linarith,
      companionCubic_not_isHurwitzStable (by norm_num)⟩
  · exact ⟨companionCubic 1 (-1) 1, by linarith, by linarith, by linarith,
      companionCubic_not_isHurwitzStable (by norm_num)⟩
  · exact ⟨companionCubic 0 1 1, h4.1, by linarith, by linarith,
      companionCubic_not_isHurwitzStable (by norm_num)⟩
  · exact ⟨companionCubic (-1) 1 1, by linarith, by linarith, by linarith,
      companionCubic_not_isHurwitzStable (by norm_num)⟩

end Witnesses

end Matrix

end
