module

public import PaperLib.NumberTheory.DiophantineApproximation.NumberWall.Diagonal
public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment
public import PaperLib.RingTheory.PowerSeries.ContinuedFraction

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Hankel Determinant Invariances, Continued Fractions, and Heilermann's Theorem

This module develops algebraic invariance laws for Hankel determinants over commutative rings,
the Hankel invariance of the formal power-series $\mathrm{INVERT}(s)$ transform, even contraction
from Stieltjes to Jacobi formal continued fractions in `R⟦X⟧`, Heilermann's determinant
formulas expressing the Hankel determinants of Jacobi and Stieltjes formal continued fractions
over an arbitrary commutative ring `R`, and uniqueness of formal power series over an integral
domain determined by nonvanishing leading and shifted Hankel determinants.

## Main declarations

* `NumberWall.hankelMatrix_eq_polynomial_hankelMatrix`,
  `NumberWall.hankelDet_eq_det_seriesFunctional`: bridge between sequence-indexed Hankel matrices
  and formal power-series moment functionals.
* `NumberWall.hankelDet_const_smul`, `NumberWall.hankelDet_geom_mul`,
  `NumberWall.hankelDet_alternating`, `NumberWall.hankelDet_alternating_zero`: scaling, geometric
  weighting, and alternating-sign Hankel determinant invariances over any commutative ring.
* `PowerSeries.invertTransform`, `PowerSeries.invertTransform_def`,
  `PowerSeries.invertTransform_mul_one_sub`, `PowerSeries.invertTransform_eq_add_mul`,
  `PowerSeries.constantCoeff_invertTransform`, `PowerSeries.coeff_zero_invertTransform`,
  `NumberWall.hankelDet_invertTransform`: the formal $\mathrm{INVERT}(s)$ transform
  $g(X) / (1 - s X g(X))$ and its preservation of all leading Hankel determinants.
* `PowerSeries.stieltjesCf`, `PowerSeries.stieltjesCf_def`, `PowerSeries.jacobiCf`,
  `PowerSeries.jacobiCf_def`, `PowerSeries.constantCoeff_stieltjesCf`,
  `PowerSeries.constantCoeff_jacobiCf`, `PowerSeries.stieltjesCf_one_mul_eq`,
  `PowerSeries.jacobiCf_one_mul_eq`, `PowerSeries.stieltjesCf_eq_jacobiCf`: Stieltjes and Jacobi
  formal continued fractions in `R⟦X⟧` and Euler's even contraction formula.
* `NumberWall.hankelDet_jacobiCf`, `NumberWall.hankelDet_stieltjesCf`,
  `NumberWall.eq_of_hankelDet_eq`: Heilermann's Hankel determinant formulas for Jacobi and
  Stieltjes continued fractions over arbitrary commutative rings, and uniqueness of power series
  over an integral domain from nonvanishing leading and shifted Hankel determinants.
-/

open PaperLib.Polynomial

open scoped Matrix PowerSeries

/-! ### 1. Moment-Functional Bridge and Elementary Hankel Invariances -/

namespace NumberWall

section Invariances

open PaperLib.NumberWall

variable {R : Type*} [CommRing R]

/-- At offset `0`, `PaperLib.NumberWall.hankelMatrix (fun k ↦ g.coeff k) n 0` coincides with
`PaperLib.Polynomial.hankelMatrix (PaperLib.Polynomial.seriesFunctional g) n`. -/
public theorem hankelMatrix_eq_polynomial_hankelMatrix (g : R⟦X⟧) (n : ℕ) :
    hankelMatrix (fun k ↦ g.coeff k) n 0 =
      PaperLib.Polynomial.hankelMatrix (PaperLib.Polynomial.seriesFunctional g) n := by
  ext i j
  simp

/-- At offset `0`, `PaperLib.NumberWall.hankelDet (fun k ↦ g.coeff k) n 0` equals the determinant
of `PaperLib.Polynomial.hankelMatrix (PaperLib.Polynomial.seriesFunctional g) n`. -/
public theorem hankelDet_eq_det_seriesFunctional (g : R⟦X⟧) (n : ℕ) :
    hankelDet (fun k ↦ g.coeff k) n 0 =
      (PaperLib.Polynomial.hankelMatrix (PaperLib.Polynomial.seriesFunctional g) n).det := by
  rw [hankelDet_def, hankelMatrix_eq_polynomial_hankelMatrix]

/-- Constant scalar multiplication scales the `n × n` Hankel determinant by `c ^ n`. -/
public theorem hankelDet_const_smul (c : R) (a : ℕ → R) (n s : ℕ) :
    hankelDet (fun k ↦ c * a k) n s = c ^ n * hankelDet a n s := by
  rw [hankelDet_def, hankelDet_def]
  have hmat : hankelMatrix (fun k ↦ c * a k) n s = c • hankelMatrix a n s := by
    ext i j
    simp
  rw [hmat, Matrix.det_smul, Fintype.card_fin]

private lemma sum_fin_val (n : ℕ) : ∑ i : Fin n, (i : ℕ) = n * (n - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i), Finset.sum_range_id]

private lemma two_mul_sum_fin_val (n : ℕ) : 2 * ∑ i : Fin n, (i : ℕ) = n * (n - 1) := by
  rw [sum_fin_val]
  induction n with
  | zero => simp
  | succ m _ =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have h1 : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by
        rw [Nat.add_sub_cancel]; ring
      rw [h1, Nat.mul_div_cancel_left _ (by omega)]
    · have h1 : (2 * k + 1 + 1) * (2 * k + 1 + 1 - 1) = 2 * ((k + 1) * (2 * k + 1)) := by
        rw [Nat.add_sub_cancel]; ring
      rw [h1, Nat.mul_div_cancel_left _ (by omega)]

/-- Geometric weighting `k ↦ q ^ k * a k` multiplies `hankelDet a n s` by
`q ^ (n * s + n * (n - 1))`. -/
public theorem hankelDet_geom_mul (q : R) (a : ℕ → R) (n s : ℕ) :
    hankelDet (fun k ↦ q ^ k * a k) n s = q ^ (n * s + n * (n - 1)) * hankelDet a n s := by
  rw [hankelDet_def, hankelDet_def]
  let D₁ : Matrix (Fin n) (Fin n) R := Matrix.diagonal fun i : Fin n ↦ q ^ (s + (i : ℕ))
  let D₂ : Matrix (Fin n) (Fin n) R := Matrix.diagonal fun j : Fin n ↦ q ^ (j : ℕ)
  have hmat : hankelMatrix (fun k ↦ q ^ k * a k) n s = D₁ * hankelMatrix a n s * D₂ := by
    ext i j
    simp only [D₁, D₂, hankelMatrix_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [show s + (i : ℕ) + (j : ℕ) = (s + (i : ℕ)) + (j : ℕ) by omega, pow_add]
    ring
  have hp1 : (∏ i : Fin n, q ^ (s + (i : ℕ))) = q ^ ∑ i : Fin n, (s + (i : ℕ)) :=
    Finset.prod_pow_eq_pow_sum Finset.univ (fun i : Fin n ↦ s + (i : ℕ)) q
  have hp2 : (∏ j : Fin n, q ^ (j : ℕ)) = q ^ ∑ j : Fin n, (j : ℕ) :=
    Finset.prod_pow_eq_pow_sum Finset.univ (fun j : Fin n ↦ (j : ℕ)) q
  have hexp :
      (∑ i : Fin n, (s + (i : ℕ))) + ∑ j : Fin n, (j : ℕ) = n * s + n * (n - 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, add_assoc,
      ← two_mul, two_mul_sum_fin_val]
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, hp1, hp2]
  calc
    q ^ (∑ i : Fin n, (s + (i : ℕ))) * (hankelMatrix a n s).det * q ^ (∑ j : Fin n, (j : ℕ))
      = (q ^ (∑ i : Fin n, (s + (i : ℕ))) * q ^ (∑ j : Fin n, (j : ℕ))) *
          (hankelMatrix a n s).det := by ring
    _ = q ^ ((∑ i : Fin n, (s + (i : ℕ))) + ∑ j : Fin n, (j : ℕ)) *
          (hankelMatrix a n s).det := by rw [pow_add]
    _ = q ^ (n * s + n * (n - 1)) * (hankelMatrix a n s).det := by rw [hexp]

/-- Alternating signs `k ↦ (-1) ^ k * a k` multiply `hankelDet a n s` by `(-1) ^ (n * s)`. -/
public theorem hankelDet_alternating (a : ℕ → R) (n s : ℕ) :
    hankelDet (fun k ↦ (-1 : R) ^ k * a k) n s = (-1 : R) ^ (n * s) * hankelDet a n s := by
  simp [hankelDet_geom_mul, ← two_mul_sum_fin_val, pow_add, pow_mul]

/-- At offset `0`, alternating signs `k ↦ (-1) ^ k * a k` leave `hankelDet a n 0` unchanged. -/
@[simp]
public theorem hankelDet_alternating_zero (a : ℕ → R) (n : ℕ) :
    hankelDet (fun k ↦ (-1 : R) ^ k * a k) n 0 = hankelDet a n 0 := by
  rw [hankelDet_alternating]
  simp

end Invariances

end NumberWall

/-! ### 2. The $\mathrm{INVERT}(s)$ Transform and Hankel Determinant Preservation -/

namespace PowerSeries

section InvertTransform

variable {R : Type*} [CommRing R]

/-- The formal $\mathrm{INVERT}(s)$ transform `g(X) / (1 - s X g(X))` of a formal power series
`g : R⟦X⟧` over an arbitrary commutative ring `R`. -/
@[expose]
public noncomputable def invertTransform (s : R) (g : R⟦X⟧) : R⟦X⟧ :=
  g * Ring.inverse (1 - C s * X * g)

/-- Definitional expansion of `PowerSeries.invertTransform`. -/
public theorem invertTransform_def (s : R) (g : R⟦X⟧) :
    invertTransform s g = g * Ring.inverse (1 - C s * X * g) :=
  rfl

private lemma isUnit_one_sub_C_mul_X_mul (s : R) (g : R⟦X⟧) :
    IsUnit (1 - C s * X * g) := by
  rw [isUnit_iff_constantCoeff]
  simp [isUnit_one]

/-- Clearing the denominator in `PowerSeries.invertTransform`:
`invertTransform s g * (1 - C s * X * g) = g`. -/
public theorem invertTransform_mul_one_sub (s : R) (g : R⟦X⟧) :
    invertTransform s g * (1 - C s * X * g) = g := by
  rw [invertTransform_def, mul_assoc, Ring.inverse_mul_cancel _ (isUnit_one_sub_C_mul_X_mul s g),
    mul_one]

/-- Recursive equation `invertTransform s g = g + C s * X * g * invertTransform s g`. -/
public theorem invertTransform_eq_add_mul (s : R) (g : R⟦X⟧) :
    invertTransform s g = g + C s * X * g * invertTransform s g := by
  have h := invertTransform_mul_one_sub s g
  linear_combination h

/-- The constant coefficient of `invertTransform s g` equals `constantCoeff g`. -/
@[simp, grind =]
public theorem constantCoeff_invertTransform (s : R) (g : R⟦X⟧) :
    constantCoeff (invertTransform s g) = constantCoeff g := by
  have h := congrArg constantCoeff (invertTransform_eq_add_mul s g)
  simpa using h

/-- The degree-`0` coefficient of `invertTransform s g` equals `coeff 0 g`. -/
@[simp, grind =]
public theorem coeff_zero_invertTransform (s : R) (g : R⟦X⟧) :
    coeff 0 (invertTransform s g) = coeff 0 g := by
  rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_invertTransform]

end InvertTransform

end PowerSeries

namespace NumberWall

section InvertHankel

open PaperLib.NumberWall

variable {R : Type*} [CommRing R]

private lemma invertTransform_coeff_relation (s : R) (g : R⟦X⟧) (m : ℕ) :
    (PowerSeries.invertTransform s g).coeff m -
        ∑ k ∈ Finset.range m,
          (s * g.coeff (m - 1 - k)) * (PowerSeries.invertTransform s g).coeff k =
      g.coeff m := by
  set h := PowerSeries.invertTransform s g
  have hrel := congrArg (PowerSeries.coeff m) (PowerSeries.invertTransform_eq_add_mul s g)
  cases m with
  | zero =>
    simp [h]
  | succ m =>
    rw [map_add, show PowerSeries.C s * PowerSeries.X * g * h =
        PowerSeries.X * (PowerSeries.C s * (g * h)) by ring,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ g.coeff i * h.coeff j) m,
      Nat.succ_eq_add_one] at hrel
    have hsum :
        ∑ k ∈ Finset.range (m + 1), s * g.coeff (m + 1 - 1 - k) * h.coeff k =
          s * ∑ k ∈ Finset.range (m + 1), g.coeff k * h.coeff (m - k) := by
      rw [Finset.mul_sum]
      refine Eq.trans ?_
        (Finset.sum_range_reflect (fun k ↦ s * (g.coeff k * h.coeff (m - k))) (m + 1))
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Nat.add_sub_cancel, show m - (m - k) = k by omega]
      ring
    rw [← hsum] at hrel
    dsimp only [h]
    linear_combination hrel

/-- The formal $\mathrm{INVERT}(s)$ transform preserves all leading Hankel determinants
`hankelDet · n 0` over any commutative ring `R`. -/
public theorem hankelDet_invertTransform (s : R) (g : R⟦X⟧) (n : ℕ) :
    hankelDet (fun k ↦ (PowerSeries.invertTransform s g).coeff k) n 0 =
      hankelDet (fun k ↦ g.coeff k) n 0 := by
  set h := PowerSeries.invertTransform s g
  let L : Matrix (Fin n) (Fin n) R := fun i k : Fin n ↦
    if (k : ℕ) = (i : ℕ) then 1
    else if (k : ℕ) < (i : ℕ) then -(s * g.coeff ((i : ℕ) - 1 - (k : ℕ)))
    else 0
  let U : Matrix (Fin n) (Fin n) R := fun m j : Fin n ↦
    if (m : ℕ) = (j : ℕ) then 1
    else if (m : ℕ) < (j : ℕ) then s * h.coeff ((j : ℕ) - 1 - (m : ℕ))
    else 0
  have hL_tri : L.IsLowerTriangular := by
    intro i k hik
    have hlt : (i : ℕ) < (k : ℕ) := OrderDual.toDual_lt_toDual.mp hik
    dsimp only [L]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    exact Finset.prod_eq_one fun i _ ↦ by simp [L]
  have hU_tri : U.IsUpperTriangular := by
    intro m j hmj
    have hlt : (j : ℕ) < (m : ℕ) := hmj
    dsimp only [U]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    exact Finset.prod_eq_one fun j _ ↦ by simp [U]
  have hmat : L * hankelMatrix (fun k ↦ h.coeff k) n 0 =
      hankelMatrix (fun k ↦ g.coeff k) n 0 * U := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range]
    have h_lhs :
        ∑ k ∈ Finset.range n,
            (if hk : k < n then L i ⟨k, hk⟩ * hankelMatrix (fun r ↦ h.coeff r) n 0 ⟨k, hk⟩ j
              else 0) =
          h.coeff ((i : ℕ) + (j : ℕ)) -
            ∑ k ∈ Finset.range (i : ℕ),
              (s * g.coeff ((i : ℕ) - 1 - k)) * h.coeff (k + (j : ℕ)) := by
      have hsub : Finset.range ((i : ℕ) + 1) ⊆ Finset.range n :=
        Finset.range_mono (Nat.succ_le_of_lt i.isLt)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_range_succ, dite_eq_left i.isLt]
        have hdiag : L i i * hankelMatrix (fun r ↦ h.coeff r) n 0 i j =
            h.coeff ((i : ℕ) + (j : ℕ)) := by
          simp [L]
        rw [hdiag, add_comm, sub_eq_add_neg, add_right_inj, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hki : k < (i : ℕ) := Finset.mem_range.mp hk
        have hkn : k < n := hki.trans i.isLt
        rw [dite_eq_left hkn]
        dsimp only [L]
        rw [ite_eq_right (by omega), ite_eq_left hki, hankelMatrix_apply, zero_add]
        ring
      · intro k _ hk_not
        by_cases hkn : k < n
        · rw [dite_eq_left hkn]
          simp only [Finset.mem_range, not_lt] at hk_not
          dsimp only [L]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
        · rw [dite_eq_right hkn]
    have h_rhs :
        ∑ m ∈ Finset.range n,
            (if hm : m < n then hankelMatrix (fun r ↦ g.coeff r) n 0 i ⟨m, hm⟩ * U ⟨m, hm⟩ j
              else 0) =
          g.coeff ((i : ℕ) + (j : ℕ)) +
            ∑ m ∈ Finset.range (j : ℕ),
              g.coeff ((i : ℕ) + m) * (s * h.coeff ((j : ℕ) - 1 - m)) := by
      have hsub : Finset.range ((j : ℕ) + 1) ⊆ Finset.range n :=
        Finset.range_mono (Nat.succ_le_of_lt j.isLt)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_range_succ, dite_eq_left j.isLt]
        have hdiag : hankelMatrix (fun r ↦ g.coeff r) n 0 i j * U j j =
            g.coeff ((i : ℕ) + (j : ℕ)) := by
          simp [U]
        rw [hdiag, add_comm, add_right_inj]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmj : m < (j : ℕ) := Finset.mem_range.mp hm
        have hmn : m < n := hmj.trans j.isLt
        rw [dite_eq_left hmn]
        dsimp only [U]
        rw [ite_eq_right (by omega), ite_eq_left hmj, hankelMatrix_apply, zero_add]
      · intro m _ hm_not
        by_cases hmn : m < n
        · rw [dite_eq_left hmn]
          simp only [Finset.mem_range, not_lt] at hm_not
          dsimp only [U]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
        · rw [dite_eq_right hmn]
    rw [h_lhs, h_rhs]
    have hrel := invertTransform_coeff_relation s g ((i : ℕ) + (j : ℕ))
    have hrefl :
        ∑ k ∈ Finset.range ((i : ℕ) + (j : ℕ)),
            (s * g.coeff ((i : ℕ) + (j : ℕ) - 1 - k)) * h.coeff k =
          ∑ r ∈ Finset.range ((i : ℕ) + (j : ℕ)),
            (s * g.coeff r) * h.coeff ((i : ℕ) + (j : ℕ) - 1 - r) := by
      rw [← Finset.sum_range_reflect
        (fun r ↦ (s * g.coeff r) * h.coeff ((i : ℕ) + (j : ℕ) - 1 - r)) ((i : ℕ) + (j : ℕ))]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkl : k < (i : ℕ) + (j : ℕ) := Finset.mem_range.mp hk
      rw [show (i : ℕ) + (j : ℕ) - 1 - ((i : ℕ) + (j : ℕ) - 1 - k) = k by omega]
    rw [hrefl, Finset.sum_range_add] at hrel
    have hfirst :
        ∑ k ∈ Finset.range (i : ℕ),
            (s * g.coeff k) * h.coeff ((i : ℕ) + (j : ℕ) - 1 - k) =
          ∑ k ∈ Finset.range (i : ℕ),
            (s * g.coeff ((i : ℕ) - 1 - k)) * h.coeff (k + (j : ℕ)) := by
      rw [← Finset.sum_range_reflect
        (fun k ↦ (s * g.coeff ((i : ℕ) - 1 - k)) * h.coeff (k + (j : ℕ))) (i : ℕ)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hki : k < (i : ℕ) := Finset.mem_range.mp hk
      rw [show (i : ℕ) - 1 - ((i : ℕ) - 1 - k) = k by omega,
        show (i : ℕ) - 1 - k + (j : ℕ) = (i : ℕ) + (j : ℕ) - 1 - k by omega]
    have hsecond :
        ∑ k ∈ Finset.range (j : ℕ),
            (s * g.coeff ((i : ℕ) + k)) * h.coeff ((i : ℕ) + (j : ℕ) - 1 - ((i : ℕ) + k)) =
          ∑ m ∈ Finset.range (j : ℕ),
            g.coeff ((i : ℕ) + m) * (s * h.coeff ((j : ℕ) - 1 - m)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (i : ℕ) + (j : ℕ) - 1 - ((i : ℕ) + k) = (j : ℕ) - 1 - k by omega]
      ring
    rw [hfirst, hsecond] at hrel
    linear_combination hrel
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul, hL_det, hU_det, one_mul, mul_one] at hdet
  exact hdet

end InvertHankel

end NumberWall

/-! ### 3. Stieltjes and Jacobi Formal Continued Fractions and Contraction -/

namespace PowerSeries

section StieltjesJacobi

variable {R : Type*} [CommRing R]

private lemma constantCoeff_stieltjesDen (α : ℕ → R) :
    constantCoeff (cfLimit (fun _ ↦ (1 : R⟦X⟧)) (fun k ↦ -C (α k) * X)) = 1 := by
  rw [constantCoeff_cfLimit (by simp), constantCoeff_one]

private lemma constantCoeff_jacobiDen (α β : ℕ → R) :
    constantCoeff (cfLimit (fun k ↦ 1 - C (α k) * X) (fun k ↦ -C (β (k + 1)) * X ^ 2)) = 1 := by
  rw [constantCoeff_cfLimit (by simp), map_sub, constantCoeff_one, map_mul,
    constantCoeff_X, mul_zero, sub_zero]

private lemma isUnit_stieltjesDen (α : ℕ → R) :
    IsUnit (cfLimit (fun _ ↦ (1 : R⟦X⟧)) (fun k ↦ -C (α k) * X)) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_stieltjesDen]
  exact isUnit_one

private lemma isUnit_jacobiDen (α β : ℕ → R) :
    IsUnit (cfLimit (fun k ↦ 1 - C (α k) * X) (fun k ↦ -C (β (k + 1)) * X ^ 2)) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_jacobiDen]
  exact isUnit_one

/-- The formal Stieltjes continued fraction
`a₀ / (1 - α₀ X / (1 - α₁ X / (1 - ...)))` in `R⟦X⟧`. -/
@[expose]
public noncomputable def stieltjesCf (a₀ : R) (α : ℕ → R) : R⟦X⟧ :=
  C a₀ * Ring.inverse (cfLimit (fun _ ↦ 1) (fun k ↦ -C (α k) * X))

/-- Definitional expansion of `PowerSeries.stieltjesCf`. -/
public theorem stieltjesCf_def (a₀ : R) (α : ℕ → R) :
    stieltjesCf a₀ α =
      C a₀ * Ring.inverse (cfLimit (fun _ ↦ 1) (fun k ↦ -C (α k) * X)) :=
  rfl

/-- The formal Jacobi continued fraction
`a₀ / (1 - α₀ X - β₁ X² / (1 - α₁ X - β₂ X² / (1 - ...)))` in `R⟦X⟧`, indexed so that
`β 1` is the first numerator coefficient. -/
@[expose]
public noncomputable def jacobiCf (a₀ : R) (α β : ℕ → R) : R⟦X⟧ :=
  C a₀ * Ring.inverse (cfLimit (fun k ↦ 1 - C (α k) * X) (fun k ↦ -C (β (k + 1)) * X ^ 2))

/-- Definitional expansion of `PowerSeries.jacobiCf`. -/
public theorem jacobiCf_def (a₀ : R) (α β : ℕ → R) :
    jacobiCf a₀ α β =
      C a₀ * Ring.inverse (cfLimit (fun k ↦ 1 - C (α k) * X) (fun k ↦ -C (β (k + 1)) * X ^ 2)) :=
  rfl

/-- Constant coefficient of `stieltjesCf a₀ α` is `a₀`. -/
@[simp, grind =]
public theorem constantCoeff_stieltjesCf (a₀ : R) (α : ℕ → R) :
    constantCoeff (stieltjesCf a₀ α) = a₀ := by
  rw [stieltjesCf, map_mul, constantCoeff_C,
    (isUnit_stieltjesDen α).map_ringInverse constantCoeff, constantCoeff_stieltjesDen,
    Ring.inverse_one, mul_one]

/-- Constant coefficient of `jacobiCf a₀ α β` is `a₀`. -/
@[simp, grind =]
public theorem constantCoeff_jacobiCf (a₀ : R) (α β : ℕ → R) :
    constantCoeff (jacobiCf a₀ α β) = a₀ := by
  rw [jacobiCf, map_mul, constantCoeff_C,
    (isUnit_jacobiDen α β).map_ringInverse constantCoeff, constantCoeff_jacobiDen,
    Ring.inverse_one, mul_one]

/-- Fundamental functional equation for `stieltjesCf 1 α`:
`stieltjesCf 1 α * (1 - C (α 0) * X * stieltjesCf 1 (fun k ↦ α (k + 1))) = 1`. -/
public theorem stieltjesCf_one_mul_eq (α : ℕ → R) :
    stieltjesCf 1 α * (1 - C (α 0) * X * stieltjesCf 1 (fun k ↦ α (k + 1))) = 1 := by
  set d₀ := cfLimit (fun _ ↦ (1 : R⟦X⟧)) (fun k ↦ -C (α k) * X)
  set d₁ := cfLimit (fun _ ↦ (1 : R⟦X⟧)) (fun k ↦ -C (α (k + 1)) * X)
  have ha : ∀ _ : ℕ, IsUnit (constantCoeff (1 : R⟦X⟧)) := fun _ ↦ by
    rw [constantCoeff_one]; exact isUnit_one
  have hb : ∀ k : ℕ, constantCoeff (-C (α k) * X) = 0 := fun _ ↦ by simp
  have hshift : d₀ = 1 - C (α 0) * X * Ring.inverse d₁ := by
    simpa [d₀, d₁, sub_eq_add_neg, neg_mul] using cfLimit_eq_add_mul_inv ha hb
  have h1 : stieltjesCf 1 α = Ring.inverse d₀ := by simp [stieltjesCf, d₀]
  have h2 : stieltjesCf 1 (fun k ↦ α (k + 1)) = Ring.inverse d₁ := by simp [stieltjesCf, d₁]
  rw [h1, h2, ← hshift]
  exact Ring.inverse_mul_cancel _ (isUnit_stieltjesDen α)

/-- Fundamental functional equation for `jacobiCf 1 α β`:
`jacobiCf 1 α β * (1 - C (α 0) * X - C (β 1) * X ^ 2 * jacobiCf 1 (α ∘ succ) (β ∘ succ)) = 1`. -/
public theorem jacobiCf_one_mul_eq (α β : ℕ → R) :
    jacobiCf 1 α β *
      (1 - C (α 0) * X - C (β 1) * X ^ 2 * jacobiCf 1 (fun k ↦ α (k + 1)) (fun k ↦ β (k + 1))) =
      1 := by
  set d₀ := cfLimit (fun k ↦ 1 - C (α k) * X) (fun k ↦ -C (β (k + 1)) * X ^ 2)
  set d₁ := cfLimit (fun k ↦ 1 - C (α (k + 1)) * X) (fun k ↦ -C (β (k + 2)) * X ^ 2)
  have ha : ∀ k : ℕ, IsUnit (constantCoeff (1 - C (α k) * X)) := fun _ ↦ by
    simp [isUnit_one]
  have hb : ∀ k : ℕ, constantCoeff (-C (β (k + 1)) * X ^ 2) = 0 := fun _ ↦ by simp
  have hshift : d₀ = 1 - C (α 0) * X - C (β 1) * X ^ 2 * Ring.inverse d₁ := by
    simpa [d₀, d₁, sub_eq_add_neg, neg_mul, add_assoc] using cfLimit_eq_add_mul_inv ha hb
  have h1 : jacobiCf 1 α β = Ring.inverse d₀ := by simp [jacobiCf, d₀]
  have h2 : jacobiCf 1 (fun k ↦ α (k + 1)) (fun k ↦ β (k + 1)) = Ring.inverse d₁ := by
    simp [jacobiCf, d₁]
  rw [h1, h2, ← hshift]
  exact Ring.inverse_mul_cancel _ (isUnit_jacobiDen α β)

private lemma stieltjes_contraction_step (α : ℕ → R) (g h : ℕ → R⟦X⟧)
    (hg_unit : ∀ m, IsUnit (g m))
    (hg_shift : ∀ m, g m = 1 - C (α m) * X * Ring.inverse (g (m + 1)))
    (hh_def : ∀ k, h k = if k = 0 then g 0 else g (2 * k) - C (α (2 * k - 1)) * X)
    (hh_unit : ∀ k : ℕ, 1 ≤ k → IsUnit (h k)) (k : ℕ) :
    h k =
      (1 - C (if k = 0 then α 0 else α (2 * k - 1) + α (2 * k)) * X) +
        (-C (α (2 * (k + 1) - 2) * α (2 * (k + 1) - 1)) * X ^ 2) * Ring.inverse (h (k + 1)) := by
  have h_odd_inv : ∀ j : ℕ, 1 ≤ j →
      Ring.inverse (g (2 * j - 1)) = 1 + C (α (2 * j - 1)) * X * Ring.inverse (h j) := by
    intro j hj
    have hj0 : j ≠ 0 := by omega
    have hg_step := hg_shift (2 * j - 1)
    rw [show 2 * j - 1 + 1 = 2 * j by omega] at hg_step
    have hhj : h j = g (2 * j) - C (α (2 * j - 1)) * X := by
      rw [hh_def]; exact ite_eq_right hj0
    set u0 := g (2 * j - 1)
    set u1 := g (2 * j)
    set hj_val := h j
    set x := C (α (2 * j - 1)) * X
    have hden_eq : hj_val = u0 * u1 := by
      have hu1_inv : Ring.inverse u1 * u1 = 1 := Ring.inverse_mul_cancel u1 (hg_unit (2 * j))
      calc
        hj_val = u1 - x := hhj
        _ = u1 - x * (Ring.inverse u1 * u1) := by rw [hu1_inv, mul_one]
        _ = (1 - x * Ring.inverse u1) * u1 := by ring
        _ = u0 * u1 := by rw [← hg_step]
    have hdiff : u0 * Ring.inverse hj_val - Ring.inverse u1 = 0 := by
      apply (hh_unit j hj).mul_left_cancel
      have hden_eq' : h j = u0 * u1 := hden_eq
      rw [mul_zero, mul_sub, ← mul_assoc (h j) u0, mul_comm (h j) u0, mul_assoc u0,
        Ring.mul_inverse_cancel (h j) (hh_unit j hj), mul_one, hden_eq',
        mul_assoc u0, Ring.mul_inverse_cancel u1 (hg_unit (2 * j)), mul_one, sub_self]
    have hmul : u0 * (1 + x * Ring.inverse hj_val) = 1 := by
      calc
        u0 * (1 + x * Ring.inverse hj_val)
          = u0 + x * (u0 * Ring.inverse hj_val) := by ring
        _ = (1 - x * Ring.inverse u1) + x * (u0 * Ring.inverse hj_val) := by rw [hg_step]
        _ = 1 + x * (u0 * Ring.inverse hj_val - Ring.inverse u1) := by ring
        _ = 1 := by rw [hdiff, mul_zero, add_zero]
    exact (hg_unit (2 * j - 1)).mul_left_cancel
      ((Ring.mul_inverse_cancel u0 (hg_unit (2 * j - 1))).trans hmul.symm)
  cases k with
  | zero =>
    have h1 := h_odd_inv 1 le_rfl
    simp only [Nat.mul_one] at h1
    have hh0 : h 0 = g 0 := by rw [hh_def]; simp
    simp only [↓reduceIte, map_mul]
    rw [hh0, hg_shift 0, zero_add, h1, show 2 - 1 = 1 by omega, show 2 * 1 - 2 = 0 by omega]
    generalize C (α 0) = a0, C (α 1) = a1, (X : R⟦X⟧) = x, Ring.inverse (h 1) = H1
    ring
  | succ k =>
    have hk2 : 1 ≤ k + 2 := Nat.succ_pos (k + 1)
    have hodd := h_odd_inv (k + 2) hk2
    have hidx : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
    rw [hidx] at hodd
    have hhk : h (k + 1) = g (2 * (k + 1)) - C (α (2 * (k + 1) - 1)) * X := by
      rw [hh_def]; exact ite_eq_right (Nat.succ_ne_zero k)
    simp only [ite_eq_right (Nat.succ_ne_zero k),
      show 2 * (k + 1) = 2 * k + 2 by omega,
      show 2 * (k + 2) - 2 = 2 * k + 2 by omega,
      show 2 * (k + 2) - 1 = 2 * k + 3 by omega,
      map_add, map_mul]
    rw [hhk, show 2 * (k + 1) = 2 * k + 2 by omega,
      hg_shift (2 * k + 2), show 2 * k + 2 + 1 = 2 * k + 3 by omega, hodd,
      show 2 * k + 2 - 1 = 2 * k + 1 by omega]
    generalize C (α (2 * k + 1)) = a1, C (α (2 * k + 2)) = a2, C (α (2 * k + 3)) = a3,
      (X : R⟦X⟧) = x, Ring.inverse (h (k + 2)) = H2
    ring

/-- **Even contraction of Stieltjes to Jacobi continued fractions**:
`stieltjesCf a₀ α` equals `jacobiCf a₀ α' β'` where `α' 0 = α 0`,
`α' (k + 1) = α (2 * k + 1) + α (2 * k + 2)`, and `β' (k + 1) = α (2 * k) * α (2 * k + 1)`. -/
public theorem stieltjesCf_eq_jacobiCf (a₀ : R) (α : ℕ → R) :
    stieltjesCf a₀ α =
      jacobiCf a₀
        (fun k ↦ if k = 0 then α 0 else α (2 * k - 1) + α (2 * k))
        (fun k ↦ α (2 * k - 2) * α (2 * k - 1)) := by
  obtain ⟨g, hg_def⟩ :
      ∃ g : ℕ → R⟦X⟧,
        g = fun m ↦ cfLimit (fun _ ↦ (1 : R⟦X⟧)) (fun j ↦ -C (α (m + j)) * X) :=
    ⟨_, rfl⟩
  obtain ⟨h, hh_def⟩ :
      ∃ h : ℕ → R⟦X⟧,
        h = fun k ↦ if k = 0 then g 0 else g (2 * k) - C (α (2 * k - 1)) * X :=
    ⟨_, rfl⟩
  have hg_unit : ∀ m, IsUnit (g m) := fun m ↦ by
    rw [hg_def]; exact isUnit_stieltjesDen _
  have hg_shift : ∀ m, g m = 1 - C (α m) * X * Ring.inverse (g (m + 1)) := fun m ↦ by
    have ha : ∀ _ : ℕ, IsUnit (constantCoeff (1 : R⟦X⟧)) := fun _ ↦ by
      rw [constantCoeff_one]; exact isUnit_one
    have hb : ∀ j : ℕ, constantCoeff (-C (α (m + j)) * X) = 0 := fun _ ↦ by simp
    have hs := cfLimit_eq_add_mul_inv ha hb
    rw [Nat.add_zero] at hs
    have hs' : g m = 1 + (-C (α m) * X) * Ring.inverse (g (m + 1)) := by
      rw [hg_def]
      dsimp only
      refine hs.trans ?_
      refine congrArg (fun f ↦ 1 + -C (α m) * X * Ring.inverse f) ?_
      refine congrArg (cfLimit (fun _ ↦ 1)) (funext fun j ↦ ?_)
      exact congrArg (fun x ↦ -C x * X) (congrArg α (by omega))
    linear_combination hs'
  have hh_unit : ∀ k : ℕ, 1 ≤ k → IsUnit (h k) := fun k hk ↦ by
    have h0 : constantCoeff (g (2 * k)) = 1 := by
      rw [hg_def]; exact constantCoeff_stieltjesDen _
    rw [hh_def]
    simp only [ite_eq_right (by omega : k ≠ 0), isUnit_iff_constantCoeff, map_sub, h0]
    simp [isUnit_one]
  have ha : ∀ k : ℕ,
      IsUnit (constantCoeff (1 - C (if k = 0 then α 0 else α (2 * k - 1) + α (2 * k)) * X)) :=
    fun _ ↦ by simp [isUnit_one]
  have hb : ∀ k : ℕ,
      constantCoeff (-C (α (2 * (k + 1) - 2) * α (2 * (k + 1) - 1)) * X ^ 2) = 0 :=
    fun _ ↦ by simp
  have heq := eq_cfLimit_of_shift ha hb
    (stieltjes_contraction_step α g h hg_unit hg_shift (fun k ↦ congrFun hh_def k) hh_unit)
  have hh0 : h 0 = cfLimit (fun _ ↦ (1 : R⟦X⟧)) (fun k ↦ -C (α k) * X) := by
    rw [hh_def, hg_def]
    dsimp only
    rw [ite_eq_left rfl]
    congr 1
    funext k
    rw [Nat.zero_add]
  rw [stieltjesCf, jacobiCf]
  exact congrArg (fun d ↦ C a₀ * Ring.inverse d) (hh0.symm.trans heq)

end StieltjesJacobi

end PowerSeries

/-! ### 4. Heilermann's Theorem and Uniqueness from Hankel Determinants -/

namespace NumberWall

section Heilermann

open PaperLib.NumberWall

variable {R : Type*} [CommRing R]

private lemma jacobiCf_one_step_hankelDet (α β : ℕ → R) (n : ℕ) :
    hankelDet (fun k ↦ (PowerSeries.jacobiCf 1 α β).coeff k) (n + 1) 0 =
      β 1 ^ n *
        hankelDet
          (fun k ↦ (PowerSeries.jacobiCf 1 (fun j ↦ α (j + 1)) (fun j ↦ β (j + 1))).coeff k)
          n 0 := by
  set g := PowerSeries.jacobiCf 1 α β
  set g' := PowerSeries.jacobiCf 1 (fun j ↦ α (j + 1)) (fun j ↦ β (j + 1))
  let u : R⟦X⟧ := 1 - PowerSeries.C (α 0) * PowerSeries.X -
    PowerSeries.C (β 1) * PowerSeries.X ^ 2 * g'
  have hg_mul_u : g * u = 1 := PowerSeries.jacobiCf_one_mul_eq α β
  have hu_coeff : ∀ r : ℕ, 2 ≤ r → u.coeff r = -β 1 * g'.coeff (r - 2) := by
    intro r hr
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
    have hu_eq : u = 1 - PowerSeries.C (α 0) * PowerSeries.X -
        PowerSeries.X ^ 2 * (PowerSeries.C (β 1) * g') := by
      dsimp [u]; ring
    rw [hu_eq, map_sub, map_sub, PowerSeries.coeff_one,
      ite_eq_right (by omega), PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      ite_eq_right (by omega), mul_zero, sub_zero, zero_sub,
      show 2 + m = m + 2 by omega, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_C_mul,
      Nat.add_sub_cancel]
    ring
  let Rmat : Matrix (Fin (n + 1)) (Fin (n + 1)) R := fun k j : Fin (n + 1) ↦
    if (k : ℕ) ≤ (j : ℕ) then u.coeff ((j : ℕ) - (k : ℕ)) else 0
  let Lsub : Matrix (Fin n) (Fin n) R := fun i m : Fin n ↦
    if (m : ℕ) ≤ (i : ℕ) then g.coeff ((i : ℕ) - (m : ℕ)) else 0
  have hR_tri : Rmat.IsUpperTriangular := by
    intro k j hkj
    have hlt : (j : ℕ) < (k : ℕ) := hkj
    dsimp only [Rmat]
    exact ite_eq_right (by omega)
  have hR_det : Rmat.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hR_tri]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    simp [Rmat, u, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hLsub_tri : Lsub.IsLowerTriangular := by
    intro i m him
    have hlt : (i : ℕ) < (m : ℕ) := OrderDual.toDual_lt_toDual.mp him
    dsimp only [Lsub]
    exact ite_eq_right (by omega)
  have hLsub_det : Lsub.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular Lsub hLsub_tri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [Lsub, g, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    hankelMatrix (fun k ↦ g.coeff k) (n + 1) 0 * Rmat
  have hM_row0 : ∀ j : Fin (n + 1), M 0 j = if j = 0 then 1 else 0 := by
    intro j
    dsimp only [M]
    rw [Matrix.mul_apply, Finset.sum_fin_eq_sum_range]
    have hsub : Finset.range ((j : ℕ) + 1) ⊆ Finset.range (n + 1) :=
      Finset.range_mono (Nat.succ_le_of_lt j.isLt)
    rw [← Finset.sum_subset hsub]
    · have hgu := congrArg (PowerSeries.coeff (j : ℕ)) hg_mul_u
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ g.coeff a * u.coeff b)] at hgu
      have hsum :
          ∑ k ∈ Finset.range ((j : ℕ) + 1),
              (if hk : k < n + 1 then
                hankelMatrix (fun r ↦ g.coeff r) (n + 1) 0 0 ⟨k, hk⟩ * Rmat ⟨k, hk⟩ j
              else 0) =
            ∑ k ∈ Finset.range ((j : ℕ) + 1), g.coeff k * u.coeff ((j : ℕ) - k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkj : k ≤ (j : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hkn : k < n + 1 := Nat.lt_of_le_of_lt hkj j.isLt
        rw [dite_eq_left hkn]
        dsimp only [Rmat]
        rw [ite_eq_left hkj, hankelMatrix_apply, Fin.val_zero, zero_add, zero_add]
      rw [hsum]
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, PowerSeries.coeff_one, ↓reduceIte] at hgu
        simpa using hgu
      | succ j =>
        simp only [Fin.val_succ, PowerSeries.coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte] at hgu
        exact hgu
    · intro k _ hk_not
      by_cases hkn : k < n + 1
      · rw [dite_eq_left hkn]
        simp only [Finset.mem_range, not_lt] at hk_not
        dsimp only [Rmat]
        rw [ite_eq_right (by omega), mul_zero]
      · rw [dite_eq_right hkn]
  have hM_sub : M.submatrix Fin.succ Fin.succ =
      β 1 • (Lsub * hankelMatrix (fun k ↦ g'.coeff k) n 0) := by
    ext i j
    rw [Matrix.submatrix_apply]
    dsimp only [M]
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
      Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range]
    have hsub : Finset.range ((j : ℕ) + 2) ⊆ Finset.range (n + 1) :=
      Finset.range_mono (Nat.succ_le_of_lt j.succ.isLt)
    rw [← Finset.sum_subset hsub]
    · have hgu := congrArg (PowerSeries.coeff ((i : ℕ) + (j : ℕ) + 2)) hg_mul_u
      rw [PowerSeries.coeff_one, ite_eq_right (by omega), PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ g.coeff a * u.coeff b),
        Nat.succ_eq_add_one,
        show (i : ℕ) + (j : ℕ) + 2 + 1 = ((i : ℕ) + 1) + ((j : ℕ) + 2) by omega,
        Finset.sum_range_add] at hgu
      have hfirst :
          ∑ k ∈ Finset.range ((i : ℕ) + 1),
              g.coeff k * u.coeff ((i : ℕ) + (j : ℕ) + 2 - k) =
            -β 1 *
              ∑ m ∈ Finset.range n,
                (if hm : m < n then Lsub i ⟨m, hm⟩ * hankelMatrix (fun r ↦ g'.coeff r) n 0 ⟨m, hm⟩ j
                  else 0) := by
        have hsub_i : Finset.range ((i : ℕ) + 1) ⊆ Finset.range n :=
          Finset.range_mono (Nat.succ_le_of_lt i.isLt)
        rw [← Finset.sum_subset hsub_i,
          ← Finset.sum_range_reflect
            (fun k ↦ g.coeff k * u.coeff ((i : ℕ) + (j : ℕ) + 2 - k)) ((i : ℕ) + 1)]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hki : k ≤ (i : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hkn : k < n := Nat.lt_of_le_of_lt hki i.isLt
          rw [dite_eq_left hkn, hu_coeff _ (by omega)]
          dsimp only [Lsub]
          rw [ite_eq_left hki, hankelMatrix_apply, zero_add, Nat.add_sub_cancel]
          have hidx : (i : ℕ) + (j : ℕ) + 2 - ((i : ℕ) - k) - 2 = k + (j : ℕ) := by omega
          rw [hidx]
          ring
        · intro m _ hm_not
          by_cases hmn : m < n
          · rw [dite_eq_left hmn]
            simp only [Finset.mem_range, not_lt] at hm_not
            dsimp only [Lsub]
            rw [ite_eq_right (by omega), zero_mul]
          · rw [dite_eq_right hmn]
      have hsecond :
          ∑ k ∈ Finset.range ((j : ℕ) + 2),
              g.coeff ((i : ℕ) + 1 + k) * u.coeff ((i : ℕ) + (j : ℕ) + 2 - ((i : ℕ) + 1 + k)) =
            ∑ k ∈ Finset.range ((j : ℕ) + 2),
              (if hk : k < n + 1 then
                hankelMatrix (fun r ↦ g.coeff r) (n + 1) 0 i.succ ⟨k, hk⟩ * Rmat ⟨k, hk⟩ j.succ
              else 0) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkj : k ≤ (j : ℕ) + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hkn : k < n + 1 := Nat.lt_of_le_of_lt hkj j.succ.isLt
        rw [dite_eq_left hkn]
        dsimp only [Rmat]
        rw [Fin.val_succ, ite_eq_left hkj, hankelMatrix_apply, Fin.val_succ, zero_add]
        have hidx2 : (i : ℕ) + (j : ℕ) + 2 - ((i : ℕ) + 1 + k) = (j : ℕ) + 1 - k := by omega
        rw [hidx2]
      rw [hfirst, hsecond] at hgu
      linear_combination hgu
    · intro k _ hk_not
      by_cases hkn : k < n + 1
      · rw [dite_eq_left hkn]
        simp only [Finset.mem_range, not_lt] at hk_not
        dsimp only [Rmat]
        rw [Fin.val_succ, ite_eq_right (by omega), mul_zero]
      · rw [dite_eq_right hkn]
  have hdet_M : M.det = β 1 ^ n * hankelDet (fun k ↦ g'.coeff k) n 0 := by
    rw [Matrix.det_succ_row M 0, Finset.sum_eq_single 0]
    · simp only [Fin.val_zero, add_zero, pow_zero, one_mul, hM_row0 0, ↓reduceIte,
        Fin.succAbove_zero, hM_sub, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul,
        hLsub_det, hankelDet_def]
    · intro j _ hj
      simp [hM_row0 j, hj]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  have hdet_prod : M.det = hankelDet (fun k ↦ g.coeff k) (n + 1) 0 := by
    dsimp [M]
    rw [Matrix.det_mul, hR_det, mul_one, hankelDet_def]
  exact hdet_prod.symm.trans hdet_M

private lemma hankelDet_jacobiCf_one (α β : ℕ → R) (n : ℕ) :
    hankelDet (fun k ↦ (PowerSeries.jacobiCf 1 α β).coeff k) n 0 =
      ∏ k ∈ Finset.Icc 1 (n - 1), β k ^ (n - k) := by
  induction n generalizing α β with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero =>
      simp [hankelDet_def, Matrix.det_unique, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ n =>
      rw [jacobiCf_one_step_hankelDet, ih]
      have hsplit : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 (n + 1) := by simp
      rw [show n + 1 + 1 - 1 = n + 1 by omega, hsplit, Finset.prod_insert hnotmem,
        show n + 1 + 1 - 1 = n + 1 by omega]
      congr 1
      have hbij :
          ∏ k ∈ Finset.Icc 1 n, β (k + 1) ^ (n + 1 - k) =
            ∏ k ∈ Finset.Icc 2 (n + 1), β k ^ (n + 2 - k) := by
        refine Finset.prod_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_Icc] at hk ⊢
          omega
        · intro k₁ _ k₂ _ h
          omega
        · intro m hm
          simp only [Finset.mem_Icc] at hm
          exact ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k _
          rw [show n + 2 - (k + 1) = n + 1 - k by omega]
      simpa using hbij

/-- **Heilermann's determinant theorem for Jacobi continued fractions**: over any commutative
ring `R`, the `n × n` leading Hankel determinant of `PowerSeries.jacobiCf a₀ α β` equals
`a₀ ^ n * ∏ k ∈ Finset.Icc 1 (n - 1), β k ^ (n - k)`. -/
public theorem hankelDet_jacobiCf (a₀ : R) (α β : ℕ → R) (n : ℕ) :
    hankelDet (fun k ↦ (PowerSeries.jacobiCf a₀ α β).coeff k) n 0 =
      a₀ ^ n * ∏ k ∈ Finset.Icc 1 (n - 1), β k ^ (n - k) := by
  have hcoeff : (fun k ↦ (PowerSeries.jacobiCf a₀ α β).coeff k) =
      fun k ↦ a₀ * (PowerSeries.jacobiCf 1 α β).coeff k := by
    funext k
    rw [PowerSeries.jacobiCf_def, PowerSeries.jacobiCf_def, map_one, one_mul,
      PowerSeries.coeff_C_mul]
  rw [hcoeff, hankelDet_const_smul, hankelDet_jacobiCf_one]

/-- **Heilermann's determinant theorem for Stieltjes continued fractions**: over any commutative
ring `R`, the `n × n` leading Hankel determinant of `PowerSeries.stieltjesCf a₀ α` equals
`a₀ ^ n * ∏ k ∈ Finset.Icc 1 (n - 1), (α (2 * k - 2) * α (2 * k - 1)) ^ (n - k)`. -/
public theorem hankelDet_stieltjesCf (a₀ : R) (α : ℕ → R) (n : ℕ) :
    hankelDet (fun k ↦ (PowerSeries.stieltjesCf a₀ α).coeff k) n 0 =
      a₀ ^ n * ∏ k ∈ Finset.Icc 1 (n - 1), (α (2 * k - 2) * α (2 * k - 1)) ^ (n - k) := by
  rw [PowerSeries.stieltjesCf_eq_jacobiCf, hankelDet_jacobiCf]

private lemma hankelDet_eq_add_mul_last {K : Type*} [CommRing K] (a : ℕ → K) (m s : ℕ) :
    hankelDet a (m + 1) s =
      a (s + 2 * m) * hankelDet a m s +
        (hankelMatrix (fun k ↦ if k = s + 2 * m then 0 else a k) (m + 1) s).det := by
  let M := hankelMatrix a (m + 1) s
  let M₀ := hankelMatrix (fun k ↦ if k = s + 2 * m then 0 else a k) (m + 1) s
  have hupdate : M = M₀.updateRow (Fin.last m)
      (M₀ (Fin.last m) + Pi.single (Fin.last m) (a (s + 2 * m))) := by
    ext i j
    rw [Matrix.updateRow_apply]
    by_cases hi : i = Fin.last m
    · subst hi
      rw [ite_eq_left rfl, Pi.add_apply]
      by_cases hj : j = Fin.last m
      · subst hj
        simp only [M, M₀, hankelMatrix_apply, Fin.val_last, Pi.single_eq_same]
        rw [ite_eq_left (by omega), zero_add]
        congr 1; omega
      · have hjv : (j : ℕ) ≠ m := fun h ↦ hj (Fin.ext h)
        simp only [M, M₀, hankelMatrix_apply, Fin.val_last, Pi.single_eq_of_ne hj]
        rw [ite_eq_right (by omega), add_zero]
    · have hiv : (i : ℕ) ≠ m := fun h ↦ hi (Fin.ext h)
      rw [ite_eq_right hi]
      simp only [M, M₀, hankelMatrix_apply]
      have hi_le : (i : ℕ) ≤ m := Nat.lt_succ_iff.mp i.isLt
      have hj_le : (j : ℕ) ≤ m := Nat.lt_succ_iff.mp j.isLt
      rw [ite_eq_right (by omega)]
  rw [hankelDet_def, show hankelMatrix a (m + 1) s = M from rfl, hupdate,
    Matrix.det_updateRow_add, Matrix.updateRow_eq_self]
  have hsingle :
      (M₀.updateRow (Fin.last m) (Pi.single (Fin.last m) (a (s + 2 * m)))).det =
        a (s + 2 * m) * hankelDet a m s := by
    rw [Matrix.det_succ_row _ (Fin.last m), Finset.sum_eq_single (Fin.last m)]
    · simp only [Fin.val_last, Matrix.updateRow_self, Pi.single_eq_same,
        show m + m = 2 * m by omega,
        pow_mul, sq, neg_one_mul, neg_neg, one_pow, one_mul, mul_comm (a (s + 2 * m))]
      congr 1
      rw [hankelDet_def]
      congr 1
      ext i j
      simp [M₀, Fin.succAbove_last, show s + (i : ℕ) + (j : ℕ) ≠ s + 2 * m by omega]
    · intro j _ hj
      simp [hj]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  rw [hsingle, add_comm]

/-- **Uniqueness from Hankel determinants**: over an integral domain `K`, two formal power series
with identical nonvanishing leading (`s = 0`) and shifted (`s = 1`) Hankel determinants must be
equal. -/
public theorem eq_of_hankelDet_eq {K : Type*} [CommRing K] [IsDomain K] {f g : K⟦X⟧}
    (h0 : ∀ n : ℕ, hankelDet (fun k ↦ f.coeff k) n 0 = hankelDet (fun k ↦ g.coeff k) n 0)
    (h1 : ∀ n : ℕ, hankelDet (fun k ↦ f.coeff k) n 1 = hankelDet (fun k ↦ g.coeff k) n 1)
    (hne0 : ∀ n : ℕ, hankelDet (fun k ↦ f.coeff k) n 0 ≠ 0)
    (hne1 : ∀ n : ℕ, hankelDet (fun k ↦ f.coeff k) n 1 ≠ 0) :
    f = g := by
  ext d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases Nat.even_or_odd' d with ⟨m, rfl | rfl⟩
    · have hd := h0 (m + 1)
      rw [hankelDet_eq_add_mul_last _ m 0, hankelDet_eq_add_mul_last _ m 0, h0 m] at hd
      have hmat_eq :
          hankelMatrix (fun k ↦ if k = 0 + 2 * m then 0 else f.coeff k) (m + 1) 0 =
            hankelMatrix (fun k ↦ if k = 0 + 2 * m then 0 else g.coeff k) (m + 1) 0 := by
        ext i j
        simp only [hankelMatrix_apply]
        split_ifs with hk
        · rfl
        · exact ih _ (by
            have hi : (i : ℕ) ≤ m := Nat.lt_succ_iff.mp i.isLt
            have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.mp j.isLt
            omega)
      rw [hmat_eq, zero_add] at hd
      exact mul_right_cancel₀ (h0 m ▸ hne0 m) (add_right_cancel hd)
    · have hd := h1 (m + 1)
      rw [hankelDet_eq_add_mul_last _ m 1, hankelDet_eq_add_mul_last _ m 1, h1 m] at hd
      have hmat_eq :
          hankelMatrix (fun k ↦ if k = 1 + 2 * m then 0 else f.coeff k) (m + 1) 1 =
            hankelMatrix (fun k ↦ if k = 1 + 2 * m then 0 else g.coeff k) (m + 1) 1 := by
        ext i j
        simp only [hankelMatrix_apply]
        split_ifs with hk
        · rfl
        · exact ih _ (by
            have hi : (i : ℕ) ≤ m := Nat.lt_succ_iff.mp i.isLt
            have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.mp j.isLt
            omega)
      rw [hmat_eq, show 1 + 2 * m = 2 * m + 1 by omega] at hd
      exact mul_right_cancel₀ (h1 m ▸ hne1 m) (add_right_cancel hd)

end Heilermann

end NumberWall
