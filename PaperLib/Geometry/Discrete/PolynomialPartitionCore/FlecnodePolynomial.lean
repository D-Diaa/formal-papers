module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Directional Derivatives, Tangential Forms, and the Sylvester Flecnode Polynomial

Develops directional derivatives and line Taylor expansions on `MvPolynomial (Fin 3) R`,
tangential quadratic and cubic forms, the Sylvester flecnode polynomial `flecnodePoly`,
the forward flecnode line-vanishing theorem, and the flat-point theorem
`isFlatPoint_of_three_lines_mem` for three pairwise distinct affine lines through a nonsingular
point.

The tangential forms `tangentQuadForm` and `tangentCubicForm` are expressed in the polynomial
tangent frame `tanVecOne P = (P_z, 0, -P_x)` and `tanVecTwo P = (0, P_z, -P_y)` on the affine
chart `P_z ≠ 0`; this chart frame introduces powers of `P_z` that vanish along `P_z = 0`, and
accordingly the degree bounds proved here use the simple upper bounds `3 * d`, `4 * d`, and
`17 * d` (where `d = P.totalDegree`) rather than the chart-reduced Salmon bound `11 * d - 24`.
-/

public section

namespace PaperLib.PlanarIncidence.PolynomialPartitionCore

open Finset

/-! ### 1. Directional Derivatives and Line Taylor Expansion -/

section DirectionalDerivative

/-- Directional derivative of a trivariate polynomial `P` along vector `v : Fin 3 → R`. -/
noncomputable def dirDeriv {R : Type*} [CommRing R] (v : Fin 3 → R)
    (P : MvPolynomial (Fin 3) R) : MvPolynomial (Fin 3) R :=
  ∑ i : Fin 3, MvPolynomial.C (v i) * MvPolynomial.pderiv i P

/-- Definitional expansion of `dirDeriv`. -/
theorem dirDeriv_def {R : Type*} [CommRing R] (v : Fin 3 → R) (P : MvPolynomial (Fin 3) R) :
    dirDeriv v P = ∑ i : Fin 3, MvPolynomial.C (v i) * MvPolynomial.pderiv i P := by
  unfold dirDeriv; rfl

/-- Directional derivative of `0`. -/
@[simp] theorem dirDeriv_zero {R : Type*} [CommRing R] (v : Fin 3 → R) :
    dirDeriv v (0 : MvPolynomial (Fin 3) R) = 0 := by simp [dirDeriv_def]

/-- Additivity of `dirDeriv`. -/
@[simp] theorem dirDeriv_add {R : Type*} [CommRing R] (v : Fin 3 → R)
    (P Q : MvPolynomial (Fin 3) R) : dirDeriv v (P + Q) = dirDeriv v P + dirDeriv v Q := by
  simp [dirDeriv_def, map_add, mul_add, Finset.sum_add_distrib]

/-- Negation property of `dirDeriv`. -/
@[simp] theorem dirDeriv_neg {R : Type*} [CommRing R] (v : Fin 3 → R)
    (P : MvPolynomial (Fin 3) R) : dirDeriv v (-P) = -dirDeriv v P := by
  simp [dirDeriv_def, map_neg, Finset.sum_neg_distrib]

/-- Subtraction property of `dirDeriv`. -/
@[simp] theorem dirDeriv_sub {R : Type*} [CommRing R] (v : Fin 3 → R)
    (P Q : MvPolynomial (Fin 3) R) : dirDeriv v (P - Q) = dirDeriv v P - dirDeriv v Q := by
  simp [sub_eq_add_neg]

/-- Leibniz product rule for `dirDeriv`. -/
theorem dirDeriv_mul {R : Type*} [CommRing R] (v : Fin 3 → R) (P Q : MvPolynomial (Fin 3) R) :
    dirDeriv v (P * Q) = dirDeriv v P * Q + P * dirDeriv v Q := by
  simp only [dirDeriv_def, MvPolynomial.pderiv_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Directional derivative of a constant polynomial vanishes. -/
@[simp] theorem dirDeriv_C {R : Type*} [CommRing R] (v : Fin 3 → R) (r : R) :
    dirDeriv v (MvPolynomial.C r) = 0 := by simp [dirDeriv_def]

/-- Directional derivative of a coordinate monomial `X i`. -/
@[simp] theorem dirDeriv_X {R : Type*} [CommRing R] (v : Fin 3 → R) (i : Fin 3) :
    dirDeriv v (MvPolynomial.X i) = MvPolynomial.C (v i) := by
  simp only [dirDeriv_def, MvPolynomial.pderiv_X]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Scalar-polynomial linearity of `dirDeriv`. -/
theorem dirDeriv_C_mul {R : Type*} [CommRing R] (v : Fin 3 → R) (r : R)
    (P : MvPolynomial (Fin 3) R) :
    dirDeriv v (MvPolynomial.C r * P) = MvPolynomial.C r * dirDeriv v P := by
  simp [dirDeriv_mul]

/-- Scaling the direction vector scales `dirDeriv`. -/
theorem dirDeriv_smul_dir {R : Type*} [CommRing R] (c : R) (v : Fin 3 → R)
    (P : MvPolynomial (Fin 3) R) : dirDeriv (c • v) P = MvPolynomial.C c * dirDeriv v P := by
  simp only [dirDeriv_def, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma totalDegree_sum_le {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 3) R) (d : ℕ) (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  refine Finset.sum_induction f (fun p ↦ p.totalDegree ≤ d)
    (fun _ _ ha hb ↦ le_trans (MvPolynomial.totalDegree_add _ _) (max_le ha hb)) (by simp) hf

private lemma totalDegree_prod_le {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 3) R) (g : ι → ℕ) (hf : ∀ i ∈ s, (f i).totalDegree ≤ g i) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (add_le_add
      (hf a (Finset.mem_insert_self a t)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_pderiv_le {R : Type*} [CommRing R] (i : Fin 3)
    (P : MvPolynomial (Fin 3) R) : (MvPolynomial.pderiv i P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine totalDegree_sum_le P.support _ P.totalDegree fun s hs ↦ ?_
  rw [MvPolynomial.pderiv_monomial]
  by_cases hc : P.coeff s * (s i : R) = 0
  · simp [hc]
  · rw [MvPolynomial.totalDegree_monomial _ hc]
    have hsum : (s - Finsupp.single i 1).sum (fun _ e ↦ e) ≤ s.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      exact Finset.sum_le_sum fun j _ ↦ Nat.sub_le (s j) _
    exact le_trans hsum (Finset.le_sup (f := fun t : Fin 3 →₀ ℕ ↦ t.sum fun _ e ↦ e) hs)

/-- Taking a directional derivative does not increase `totalDegree`. -/
theorem totalDegree_dirDeriv_le {R : Type*} [CommRing R] (v : Fin 3 → R)
    (P : MvPolynomial (Fin 3) R) : (dirDeriv v P).totalDegree ≤ P.totalDegree := by
  refine totalDegree_sum_le (Finset.univ : Finset (Fin 3)) _ P.totalDegree fun i _ ↦ ?_
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact totalDegree_pderiv_le i P

private lemma dirDeriv_two_eq {R : Type*} [CommRing R] (v : Fin 3 → R)
    (P : MvPolynomial (Fin 3) R) :
    dirDeriv v (dirDeriv v P) = ∑ i : Fin 3, ∑ j : Fin 3,
      MvPolynomial.C (v i * v j) * MvPolynomial.pderiv i (MvPolynomial.pderiv j P) := by
  rw [dirDeriv_def]
  simp only [dirDeriv_def, map_sum, Finset.mul_sum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
    zero_mul, zero_add, map_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dirDeriv_three_eq {R : Type*} [CommRing R] (v : Fin 3 → R)
    (P : MvPolynomial (Fin 3) R) :
    dirDeriv v (dirDeriv v (dirDeriv v P)) = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      MvPolynomial.C (v i * v j * v k) *
        MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.pderiv k P)) := by
  have h2 := dirDeriv_two_eq v P
  rw [h2, dirDeriv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_sum, Finset.mul_sum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul,
    zero_add, map_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Univariate polynomial obtained by restricting `P` to the line `t ↦ x + t • v`. -/
noncomputable def lineEvalPoly {R : Type*} [CommRing R] (x v : Fin 3 → R)
    (P : MvPolynomial (Fin 3) R) : Polynomial R :=
  MvPolynomial.eval₂ Polynomial.C (fun i ↦ Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) P

/-- Definitional expansion of `lineEvalPoly`. -/
theorem lineEvalPoly_def {R : Type*} [CommRing R] (x v : Fin 3 → R) (P : MvPolynomial (Fin 3) R) :
    lineEvalPoly x v P = MvPolynomial.eval₂ Polynomial.C
      (fun i ↦ Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) P := by
  unfold lineEvalPoly; rfl

/-- Value of `lineEvalPoly` on `0`. -/
@[simp] theorem lineEvalPoly_zero {R : Type*} [CommRing R] (x v : Fin 3 → R) :
    lineEvalPoly x v (0 : MvPolynomial (Fin 3) R) = 0 := by simp [lineEvalPoly_def]

/-- Additivity of `lineEvalPoly`. -/
@[simp] theorem lineEvalPoly_add {R : Type*} [CommRing R] (x v : Fin 3 → R)
    (P Q : MvPolynomial (Fin 3) R) :
    lineEvalPoly x v (P + Q) = lineEvalPoly x v P + lineEvalPoly x v Q := by
  simp [lineEvalPoly_def, MvPolynomial.eval₂_add]

/-- Multiplicativity of `lineEvalPoly`. -/
@[simp] theorem lineEvalPoly_mul {R : Type*} [CommRing R] (x v : Fin 3 → R)
    (P Q : MvPolynomial (Fin 3) R) :
    lineEvalPoly x v (P * Q) = lineEvalPoly x v P * lineEvalPoly x v Q := by
  simp [lineEvalPoly_def, MvPolynomial.eval₂_mul]

/-- Value of `lineEvalPoly` on constants. -/
@[simp] theorem lineEvalPoly_C {R : Type*} [CommRing R] (x v : Fin 3 → R) (r : R) :
    lineEvalPoly x v (MvPolynomial.C r) = Polynomial.C r := by
  simp [lineEvalPoly_def, MvPolynomial.eval₂_C]

/-- Value of `lineEvalPoly` on coordinate monomials `X i`. -/
@[simp] theorem lineEvalPoly_X {R : Type*} [CommRing R] (x v : Fin 3 → R) (i : Fin 3) :
    lineEvalPoly x v (MvPolynomial.X i) =
      Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X := by
  simp [lineEvalPoly_def, MvPolynomial.eval₂_X]

/-- Evaluating `lineEvalPoly x v P` at `t` equals evaluating `P` at `x + t • v`. -/
theorem eval_lineEvalPoly {R : Type*} [CommRing R] (t : R) (x v : Fin 3 → R)
    (P : MvPolynomial (Fin 3) R) :
    Polynomial.eval t (lineEvalPoly x v P) = MvPolynomial.eval (fun i ↦ x i + t * v i) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, mul_comm (v i) t]

/-- Derivative of the line restriction equals the line restriction of the directional derivative. -/
theorem derivative_lineEvalPoly {R : Type*} [CommRing R] (x v : Fin 3 → R)
    (P : MvPolynomial (Fin 3) R) :
    Polynomial.derivative (lineEvalPoly x v P) = lineEvalPoly x v (dirDeriv v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [lineEvalPoly_mul, lineEvalPoly_X, Polynomial.derivative_mul,
      Polynomial.derivative_add, Polynomial.derivative_C, zero_add, Polynomial.derivative_X,
      mul_one, dirDeriv_mul, dirDeriv_X, lineEvalPoly_add, lineEvalPoly_C, hp]
    ring

/-- Zeroth Taylor coefficient of `lineEvalPoly x v P`. -/
theorem lineEvalPoly_coeff_zero {R : Type*} [CommRing R] (x v : Fin 3 → R)
    (P : MvPolynomial (Fin 3) R) : (lineEvalPoly x v P).coeff 0 = MvPolynomial.eval x P := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_lineEvalPoly]; simp

/-- First Taylor coefficient of `lineEvalPoly x v P`. -/
theorem lineEvalPoly_coeff_one {R : Type*} [CommRing R] (x v : Fin 3 → R)
    (P : MvPolynomial (Fin 3) R) :
    (lineEvalPoly x v P).coeff 1 = MvPolynomial.eval x (dirDeriv v P) := by
  have h := congrArg (fun q : Polynomial R ↦ q.coeff 0) (derivative_lineEvalPoly x v P)
  rw [Polynomial.coeff_derivative] at h
  simp only [Nat.cast_zero, zero_add, mul_one] at h
  exact h.trans (lineEvalPoly_coeff_zero x v (dirDeriv v P))

/-- Twice the second Taylor coefficient of `lineEvalPoly x v P`. -/
theorem two_mul_lineEvalPoly_coeff_two {R : Type*} [CommRing R] (x v : Fin 3 → R)
    (P : MvPolynomial (Fin 3) R) :
    (2 : R) * (lineEvalPoly x v P).coeff 2 = MvPolynomial.eval x (dirDeriv v (dirDeriv v P)) := by
  have h1 := lineEvalPoly_coeff_one x v (dirDeriv v P)
  rw [← derivative_lineEvalPoly, Polynomial.coeff_derivative] at h1
  norm_num at h1; rw [mul_comm] at h1; exact h1

/-- Six times the third Taylor coefficient of `lineEvalPoly x v P`. -/
theorem six_mul_lineEvalPoly_coeff_three {R : Type*} [CommRing R] (x v : Fin 3 → R)
    (P : MvPolynomial (Fin 3) R) :
    (6 : R) * (lineEvalPoly x v P).coeff 3 =
      MvPolynomial.eval x (dirDeriv v (dirDeriv v (dirDeriv v P))) := by
  have h2 := two_mul_lineEvalPoly_coeff_two x v (dirDeriv v P)
  rw [← derivative_lineEvalPoly, Polynomial.coeff_derivative] at h2
  norm_num at h2
  calc (6 : R) * (lineEvalPoly x v P).coeff 3 = (2 : R) * ((lineEvalPoly x v P).coeff 3 * 3) := by
        ring
    _ = MvPolynomial.eval x (dirDeriv v (dirDeriv v (dirDeriv v P))) := h2

/-- If `P` vanishes on the entire real line `t ↦ x + t • v`, then `lineEvalPoly x v P = 0`. -/
theorem lineEvalPoly_eq_zero_of_line_subset {x v : Fin 3 → ℝ} {P : MvPolynomial (Fin 3) ℝ}
    (h : ∀ t : ℝ, MvPolynomial.eval (fun i ↦ x i + t * v i) P = 0) :
    lineEvalPoly x v P = 0 := by
  refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
  have huniv : {t : ℝ | (lineEvalPoly x v P).IsRoot t} = Set.univ := by
    ext t; simp [Polynomial.IsRoot, eval_lineEvalPoly, h t]
  rw [huniv]; exact Set.infinite_univ

/-- Vanishing of `P` along `t ↦ x + t • v` kills `P` and its first three directional derivatives
at `x`. -/
theorem dirDeriv_eq_zero_of_line_subset {x v : Fin 3 → ℝ} {P : MvPolynomial (Fin 3) ℝ}
    (h : ∀ t : ℝ, MvPolynomial.eval (fun i ↦ x i + t * v i) P = 0) :
    MvPolynomial.eval x P = 0 ∧ MvPolynomial.eval x (dirDeriv v P) = 0 ∧
      MvPolynomial.eval x (dirDeriv v (dirDeriv v P)) = 0 ∧
      MvPolynomial.eval x (dirDeriv v (dirDeriv v (dirDeriv v P))) = 0 := by
  have h0 := lineEvalPoly_eq_zero_of_line_subset h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← lineEvalPoly_coeff_zero x v P, h0, Polynomial.coeff_zero]
  · rw [← lineEvalPoly_coeff_one x v P, h0, Polynomial.coeff_zero]
  · rw [← two_mul_lineEvalPoly_coeff_two x v P, h0, Polynomial.coeff_zero, mul_zero]
  · rw [← six_mul_lineEvalPoly_coeff_three x v P, h0, Polynomial.coeff_zero, mul_zero]

end DirectionalDerivative

/-! ### 2. Tangential Forms and the Sylvester Flecnode Polynomial -/

section FlecnodeDefinition

/-- First polynomial tangent vector field `(P_z, 0, -P_x)` along the level surface of `P`. -/
noncomputable def tanVecOne {R : Type*} [CommRing R] (P : MvPolynomial (Fin 3) R) :
    Fin 3 → MvPolynomial (Fin 3) R := ![MvPolynomial.pderiv 2 P, 0, -MvPolynomial.pderiv 0 P]

/-- Second polynomial tangent vector field `(0, P_z, -P_y)` along the level surface of `P`. -/
noncomputable def tanVecTwo {R : Type*} [CommRing R] (P : MvPolynomial (Fin 3) R) :
    Fin 3 → MvPolynomial (Fin 3) R := ![0, MvPolynomial.pderiv 2 P, -MvPolynomial.pderiv 1 P]

/-- Definitional expansion of `tanVecOne`. -/
theorem tanVecOne_def {R : Type*} [CommRing R] (P : MvPolynomial (Fin 3) R) :
    tanVecOne P = ![MvPolynomial.pderiv 2 P, 0, -MvPolynomial.pderiv 0 P] := by
  unfold tanVecOne; rfl

/-- Definitional expansion of `tanVecTwo`. -/
theorem tanVecTwo_def {R : Type*} [CommRing R] (P : MvPolynomial (Fin 3) R) :
    tanVecTwo P = ![0, MvPolynomial.pderiv 2 P, -MvPolynomial.pderiv 1 P] := by
  unfold tanVecTwo; rfl

private lemma totalDegree_tanVecOne_le {R : Type*} [CommRing R] (P : MvPolynomial (Fin 3) R)
    (i : Fin 3) : (tanVecOne P i).totalDegree ≤ P.totalDegree := by
  rw [tanVecOne_def]; fin_cases i <;> simp [totalDegree_pderiv_le]

private lemma totalDegree_tanVecTwo_le {R : Type*} [CommRing R] (P : MvPolynomial (Fin 3) R)
    (i : Fin 3) : (tanVecTwo P i).totalDegree ≤ P.totalDegree := by
  rw [tanVecTwo_def]; fin_cases i <;> simp [totalDegree_pderiv_le]

/-- Coefficients `(A₂, B₂, C₂)` of the second-order tangential quadratic form of `P` in the
basis `(tanVecOne P, tanVecTwo P)`. -/
noncomputable def tangentQuadForm {R : Type*} [CommRing R] (P : MvPolynomial (Fin 3) R) :
    Fin 3 → MvPolynomial (Fin 3) R :=
  ![∑ i : Fin 3, ∑ j : Fin 3,
      tanVecOne P i * tanVecOne P j * MvPolynomial.pderiv i (MvPolynomial.pderiv j P),
    ∑ i : Fin 3, ∑ j : Fin 3,
      (tanVecOne P i * tanVecTwo P j + tanVecTwo P i * tanVecOne P j) *
        MvPolynomial.pderiv i (MvPolynomial.pderiv j P),
    ∑ i : Fin 3, ∑ j : Fin 3,
      tanVecTwo P i * tanVecTwo P j * MvPolynomial.pderiv i (MvPolynomial.pderiv j P)]

/-- Definitional expansion of `tangentQuadForm`. -/
theorem tangentQuadForm_def {R : Type*} [CommRing R] (P : MvPolynomial (Fin 3) R) :
    tangentQuadForm P =
      ![∑ i : Fin 3, ∑ j : Fin 3,
          tanVecOne P i * tanVecOne P j * MvPolynomial.pderiv i (MvPolynomial.pderiv j P),
        ∑ i : Fin 3, ∑ j : Fin 3,
          (tanVecOne P i * tanVecTwo P j + tanVecTwo P i * tanVecOne P j) *
            MvPolynomial.pderiv i (MvPolynomial.pderiv j P),
        ∑ i : Fin 3, ∑ j : Fin 3,
          tanVecTwo P i * tanVecTwo P j * MvPolynomial.pderiv i (MvPolynomial.pderiv j P)] := by
  unfold tangentQuadForm; rfl

private lemma totalDegree_quadSum_le {R : Type*} [CommRing R] (P : MvPolynomial (Fin 3) R)
    (c : Fin 3 → Fin 3 → MvPolynomial (Fin 3) R)
    (hc : ∀ i j, (c i j).totalDegree ≤ 2 * P.totalDegree) :
    (∑ i : Fin 3, ∑ j : Fin 3,
      c i j * MvPolynomial.pderiv i (MvPolynomial.pderiv j P)).totalDegree ≤ 3 * P.totalDegree := by
  refine totalDegree_sum_le (Finset.univ : Finset (Fin 3)) _ _ fun i _ ↦
    totalDegree_sum_le (Finset.univ : Finset (Fin 3)) _ _ fun j _ ↦ ?_
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  have h1 := hc i j
  have h2 := le_trans (totalDegree_pderiv_le i _) (totalDegree_pderiv_le j P)
  omega

/-- Each coefficient of `tangentQuadForm P` has `totalDegree ≤ 3 * P.totalDegree`. -/
theorem totalDegree_tangentQuadForm_le {R : Type*} [CommRing R] (P : MvPolynomial (Fin 3) R)
    (k : Fin 3) : (tangentQuadForm P k).totalDegree ≤ 3 * P.totalDegree := by
  have hmul2 : ∀ (a b : Fin 3 → MvPolynomial (Fin 3) R),
      (∀ i, (a i).totalDegree ≤ P.totalDegree) → (∀ j, (b j).totalDegree ≤ P.totalDegree) →
      ∀ i j, (a i * b j).totalDegree ≤ 2 * P.totalDegree := fun a b ha hb i j ↦
    le_trans (MvPolynomial.totalDegree_mul _ _) (by have := ha i; have := hb j; omega)
  rw [tangentQuadForm_def]; fin_cases k <;> dsimp
  · exact totalDegree_quadSum_le P _
      (hmul2 _ _ (totalDegree_tanVecOne_le P) (totalDegree_tanVecOne_le P))
  · refine totalDegree_quadSum_le P _ fun i j ↦
      le_trans (MvPolynomial.totalDegree_add _ _) (max_le
        (hmul2 _ _ (totalDegree_tanVecOne_le P) (totalDegree_tanVecTwo_le P) i j)
        (hmul2 _ _ (totalDegree_tanVecTwo_le P) (totalDegree_tanVecOne_le P) i j))
  · exact totalDegree_quadSum_le P _
      (hmul2 _ _ (totalDegree_tanVecTwo_le P) (totalDegree_tanVecTwo_le P))

/-- Coefficients `(A₃, B₃, C₃, D₃)` of the third-order tangential cubic form of `P` in the
basis `(tanVecOne P, tanVecTwo P)`. -/
noncomputable def tangentCubicForm {R : Type*} [CommRing R] (P : MvPolynomial (Fin 3) R) :
    Fin 4 → MvPolynomial (Fin 3) R :=
  ![∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      tanVecOne P i * tanVecOne P j * tanVecOne P k *
        MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.pderiv k P)),
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      (tanVecOne P i * tanVecOne P j * tanVecTwo P k +
        tanVecOne P i * tanVecTwo P j * tanVecOne P k +
        tanVecTwo P i * tanVecOne P j * tanVecOne P k) *
        MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.pderiv k P)),
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      (tanVecOne P i * tanVecTwo P j * tanVecTwo P k +
        tanVecTwo P i * tanVecOne P j * tanVecTwo P k +
        tanVecTwo P i * tanVecTwo P j * tanVecOne P k) *
        MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.pderiv k P)),
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      tanVecTwo P i * tanVecTwo P j * tanVecTwo P k *
        MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.pderiv k P))]

/-- Definitional expansion of `tangentCubicForm`. -/
theorem tangentCubicForm_def {R : Type*} [CommRing R] (P : MvPolynomial (Fin 3) R) :
    tangentCubicForm P =
      ![∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          tanVecOne P i * tanVecOne P j * tanVecOne P k *
            MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.pderiv k P)),
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          (tanVecOne P i * tanVecOne P j * tanVecTwo P k +
            tanVecOne P i * tanVecTwo P j * tanVecOne P k +
            tanVecTwo P i * tanVecOne P j * tanVecOne P k) *
            MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.pderiv k P)),
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          (tanVecOne P i * tanVecTwo P j * tanVecTwo P k +
            tanVecTwo P i * tanVecOne P j * tanVecTwo P k +
            tanVecTwo P i * tanVecTwo P j * tanVecOne P k) *
            MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.pderiv k P)),
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          tanVecTwo P i * tanVecTwo P j * tanVecTwo P k *
            MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.pderiv k P))] := by
  unfold tangentCubicForm; rfl

private lemma totalDegree_cubicSum_le {R : Type*} [CommRing R] (P : MvPolynomial (Fin 3) R)
    (c : Fin 3 → Fin 3 → Fin 3 → MvPolynomial (Fin 3) R)
    (hc : ∀ i j k, (c i j k).totalDegree ≤ 3 * P.totalDegree) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      c i j k * MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.pderiv k P))).totalDegree
      ≤ 4 * P.totalDegree := by
  refine totalDegree_sum_le (Finset.univ : Finset (Fin 3)) _ _ fun i _ ↦
    totalDegree_sum_le (Finset.univ : Finset (Fin 3)) _ _ fun j _ ↦
      totalDegree_sum_le (Finset.univ : Finset (Fin 3)) _ _ fun k _ ↦ ?_
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  have h1 := hc i j k
  have h2 := le_trans (totalDegree_pderiv_le i _)
    (le_trans (totalDegree_pderiv_le j _) (totalDegree_pderiv_le k P))
  omega

/-- Each coefficient of `tangentCubicForm P` has `totalDegree ≤ 4 * P.totalDegree`. -/
theorem totalDegree_tangentCubicForm_le {R : Type*} [CommRing R] (P : MvPolynomial (Fin 3) R)
    (m : Fin 4) : (tangentCubicForm P m).totalDegree ≤ 4 * P.totalDegree := by
  have hmul3 : ∀ (a b c : Fin 3 → MvPolynomial (Fin 3) R),
      (∀ i, (a i).totalDegree ≤ P.totalDegree) → (∀ j, (b j).totalDegree ≤ P.totalDegree) →
      (∀ k, (c k).totalDegree ≤ P.totalDegree) →
      ∀ i j k, (a i * b j * c k).totalDegree ≤ 3 * P.totalDegree := fun a b c ha hb hc i j k ↦
    le_trans (MvPolynomial.totalDegree_mul _ _) (le_trans (add_le_add
      (MvPolynomial.totalDegree_mul _ _) (hc k)) (by have := ha i; have := hb j; omega))
  rw [tangentCubicForm_def]; fin_cases m <;> dsimp
  · exact totalDegree_cubicSum_le P _ (hmul3 _ _ _ (totalDegree_tanVecOne_le P)
      (totalDegree_tanVecOne_le P) (totalDegree_tanVecOne_le P))
  · refine totalDegree_cubicSum_le P _ fun i j k ↦ le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (le_trans (MvPolynomial.totalDegree_add _ _) (max_le
        (hmul3 _ _ _ (totalDegree_tanVecOne_le P) (totalDegree_tanVecOne_le P)
          (totalDegree_tanVecTwo_le P) i j k)
        (hmul3 _ _ _ (totalDegree_tanVecOne_le P) (totalDegree_tanVecTwo_le P)
          (totalDegree_tanVecOne_le P) i j k)))
      (hmul3 _ _ _ (totalDegree_tanVecTwo_le P) (totalDegree_tanVecOne_le P)
        (totalDegree_tanVecOne_le P) i j k))
  · refine totalDegree_cubicSum_le P _ fun i j k ↦ le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (le_trans (MvPolynomial.totalDegree_add _ _) (max_le
        (hmul3 _ _ _ (totalDegree_tanVecOne_le P) (totalDegree_tanVecTwo_le P)
          (totalDegree_tanVecTwo_le P) i j k)
        (hmul3 _ _ _ (totalDegree_tanVecTwo_le P) (totalDegree_tanVecOne_le P)
          (totalDegree_tanVecTwo_le P) i j k)))
      (hmul3 _ _ _ (totalDegree_tanVecTwo_le P) (totalDegree_tanVecTwo_le P)
        (totalDegree_tanVecOne_le P) i j k))
  · exact totalDegree_cubicSum_le P _ (hmul3 _ _ _ (totalDegree_tanVecTwo_le P)
      (totalDegree_tanVecTwo_le P) (totalDegree_tanVecTwo_le P))

/-- Evaluating `tangentQuadForm P` at `x` and pairing with `(w₁^2, w₁ * w₂, w₂^2)` equals
the second directional derivative of `P` at `x` along
`w₁ • (eval x ∘ tanVecOne P) + w₂ • (eval x ∘ tanVecTwo P)`. -/
theorem eval_tangentQuadForm {R : Type*} [CommRing R] (x : Fin 3 → R)
    (P : MvPolynomial (Fin 3) R) (w₁ w₂ : R) :
    MvPolynomial.eval x (tangentQuadForm P 0) * w₁ ^ 2 +
      MvPolynomial.eval x (tangentQuadForm P 1) * w₁ * w₂ +
      MvPolynomial.eval x (tangentQuadForm P 2) * w₂ ^ 2 =
        MvPolynomial.eval x
          (dirDeriv (w₁ • (fun i ↦ MvPolynomial.eval x (tanVecOne P i)) +
              w₂ • (fun i ↦ MvPolynomial.eval x (tanVecTwo P i)))
            (dirDeriv (w₁ • (fun i ↦ MvPolynomial.eval x (tanVecOne P i)) +
              w₂ • (fun i ↦ MvPolynomial.eval x (tanVecTwo P i))) P)) := by
  rw [dirDeriv_two_eq, map_sum]
  simp only [tangentQuadForm_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_sum, map_mul, map_add, MvPolynomial.eval_C, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Evaluating `tangentCubicForm P` at `x` and pairing with `(w₁^3, w₁^2 * w₂, w₁ * w₂^2, w₂^3)`
equals the third directional derivative of `P` at `x` along
`w₁ • (eval x ∘ tanVecOne P) + w₂ • (eval x ∘ tanVecTwo P)`. -/
theorem eval_tangentCubicForm {R : Type*} [CommRing R] (x : Fin 3 → R)
    (P : MvPolynomial (Fin 3) R) (w₁ w₂ : R) :
    MvPolynomial.eval x (tangentCubicForm P 0) * w₁ ^ 3 +
      MvPolynomial.eval x (tangentCubicForm P 1) * w₁ ^ 2 * w₂ +
      MvPolynomial.eval x (tangentCubicForm P 2) * w₁ * w₂ ^ 2 +
      MvPolynomial.eval x (tangentCubicForm P 3) * w₂ ^ 3 =
        MvPolynomial.eval x
          (dirDeriv (w₁ • (fun i ↦ MvPolynomial.eval x (tanVecOne P i)) +
              w₂ • (fun i ↦ MvPolynomial.eval x (tanVecTwo P i)))
            (dirDeriv (w₁ • (fun i ↦ MvPolynomial.eval x (tanVecOne P i)) +
                w₂ • (fun i ↦ MvPolynomial.eval x (tanVecTwo P i)))
              (dirDeriv (w₁ • (fun i ↦ MvPolynomial.eval x (tanVecOne P i)) +
                w₂ • (fun i ↦ MvPolynomial.eval x (tanVecTwo P i))) P))) := by
  rw [dirDeriv_three_eq, map_sum]
  simp only [tangentCubicForm_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_sum, map_mul, map_add, MvPolynomial.eval_C, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- The `5 × 5` Sylvester resultant matrix of a binary quadratic form `q` and a binary cubic
form `c`. -/
def sylvesterQuadCubicMatrix {R : Type*} [Zero R] (q : Fin 3 → R) (c : Fin 4 → R) :
    Matrix (Fin 5) (Fin 5) R :=
  ![![q 0, q 1, q 2, 0, 0], ![0, q 0, q 1, q 2, 0], ![0, 0, q 0, q 1, q 2],
    ![c 0, c 1, c 2, c 3, 0], ![0, c 0, c 1, c 2, c 3]]

/-- Definitional expansion of `sylvesterQuadCubicMatrix`. -/
theorem sylvesterQuadCubicMatrix_def {R : Type*} [Zero R] (q : Fin 3 → R) (c : Fin 4 → R) :
    sylvesterQuadCubicMatrix q c =
      ![![q 0, q 1, q 2, 0, 0], ![0, q 0, q 1, q 2, 0], ![0, 0, q 0, q 1, q 2],
        ![c 0, c 1, c 2, c 3, 0], ![0, c 0, c 1, c 2, c 3]] := by
  unfold sylvesterQuadCubicMatrix; rfl

/-- The Sylvester resultant determinant of a binary quadratic form `q` and a binary cubic
form `c`. -/
def sylvesterQuadCubicDet {R : Type*} [CommRing R] (q : Fin 3 → R) (c : Fin 4 → R) : R :=
  (sylvesterQuadCubicMatrix q c).det

/-- Definitional expansion of `sylvesterQuadCubicDet`. -/
theorem sylvesterQuadCubicDet_def {R : Type*} [CommRing R] (q : Fin 3 → R) (c : Fin 4 → R) :
    sylvesterQuadCubicDet q c = (sylvesterQuadCubicMatrix q c).det := by
  unfold sylvesterQuadCubicDet; rfl

/-- Over an integral domain, if a binary quadratic form `q` and binary cubic form `c` share a
nontrivial zero `(w₁, w₂) ≠ (0, 0)`, then their Sylvester resultant `sylvesterQuadCubicDet q c`
vanishes. -/
theorem sylvesterQuadCubicDet_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    {q : Fin 3 → R} {c : Fin 4 → R} {w₁ w₂ : R} (hw : (w₁, w₂) ≠ (0, 0))
    (hq : q 0 * w₁ ^ 2 + q 1 * w₁ * w₂ + q 2 * w₂ ^ 2 = 0)
    (hc : c 0 * w₁ ^ 3 + c 1 * w₁ ^ 2 * w₂ + c 2 * w₁ * w₂ ^ 2 + c 3 * w₂ ^ 3 = 0) :
    sylvesterQuadCubicDet q c = 0 := by
  let M := sylvesterQuadCubicMatrix q c
  let u : Fin 5 → R := ![w₁ ^ 4, w₁ ^ 3 * w₂, w₁ ^ 2 * w₂ ^ 2, w₁ * w₂ ^ 3, w₂ ^ 4]
  have hmul : M.mulVec u = 0 := by
    ext i
    fin_cases i
    · trans w₁ ^ 2 * (q 0 * w₁ ^ 2 + q 1 * w₁ * w₂ + q 2 * w₂ ^ 2)
      · simp [M, sylvesterQuadCubicMatrix_def, u, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
        ring
      · rw [hq, mul_zero]; rfl
    · trans w₁ * w₂ * (q 0 * w₁ ^ 2 + q 1 * w₁ * w₂ + q 2 * w₂ ^ 2)
      · simp [M, sylvesterQuadCubicMatrix_def, u, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
        ring
      · rw [hq, mul_zero]; rfl
    · trans w₂ ^ 2 * (q 0 * w₁ ^ 2 + q 1 * w₁ * w₂ + q 2 * w₂ ^ 2)
      · simp [M, sylvesterQuadCubicMatrix_def, u, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
        ring
      · rw [hq, mul_zero]; rfl
    · trans w₁ * (c 0 * w₁ ^ 3 + c 1 * w₁ ^ 2 * w₂ + c 2 * w₁ * w₂ ^ 2 + c 3 * w₂ ^ 3)
      · simp [M, sylvesterQuadCubicMatrix_def, u, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
        ring
      · rw [hc, mul_zero]; rfl
    · trans w₂ * (c 0 * w₁ ^ 3 + c 1 * w₁ ^ 2 * w₂ + c 2 * w₁ * w₂ ^ 2 + c 3 * w₂ ^ 3)
      · simp [M, sylvesterQuadCubicMatrix_def, u, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
        ring
      · rw [hc, mul_zero]; rfl
  have hdetu : M.det • u = 0 := by
    calc M.det • u = (M.det • (1 : Matrix (Fin 5) (Fin 5) R)).mulVec u := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (M.adjugate * M).mulVec u := by rw [Matrix.adjugate_mul]
      _ = M.adjugate.mulVec (M.mulVec u) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  have hw_cases : w₁ ≠ 0 ∨ w₂ ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hw (Prod.ext hcon.1 hcon.2)
  rcases hw_cases with hw1 | hw2
  · have hu0 := congrFun hdetu 0
    simp only [Pi.smul_apply, smul_eq_mul, u, Matrix.cons_val_zero, Pi.zero_apply] at hu0
    exact (mul_eq_zero.mp hu0).resolve_right (pow_ne_zero 4 hw1)
  · have hu4 := congrFun hdetu 4
    simp only [Pi.smul_apply, smul_eq_mul, u, Matrix.cons_val_four, Pi.zero_apply] at hu4
    exact (mul_eq_zero.mp hu4).resolve_right (pow_ne_zero 4 hw2)

/-- The Sylvester flecnode polynomial of `P : MvPolynomial (Fin 3) R` in the chart frame
`(tanVecOne P, tanVecTwo P)`. -/
noncomputable def flecnodePoly {R : Type*} [CommRing R] (P : MvPolynomial (Fin 3) R) :
    MvPolynomial (Fin 3) R := sylvesterQuadCubicDet (tangentQuadForm P) (tangentCubicForm P)

/-- Definitional expansion of `flecnodePoly`. -/
theorem flecnodePoly_def {R : Type*} [CommRing R] (P : MvPolynomial (Fin 3) R) :
    flecnodePoly P = sylvesterQuadCubicDet (tangentQuadForm P) (tangentCubicForm P) := by
  unfold flecnodePoly; rfl

private lemma totalDegree_sylvester_det_le {R : Type*} [CommRing R] {d : ℕ}
    {q : Fin 3 → MvPolynomial (Fin 3) R} {c : Fin 4 → MvPolynomial (Fin 3) R}
    (hq : ∀ k, (q k).totalDegree ≤ 3 * d) (hc : ∀ m, (c m).totalDegree ≤ 4 * d) :
    (sylvesterQuadCubicDet q c).totalDegree ≤ 17 * d := by
  have hentry : ∀ i j : Fin 5,
      (sylvesterQuadCubicMatrix q c i j).totalDegree ≤
        if (i : ℕ) < 3 then 3 * d else 4 * d := by
    intro i j; rw [sylvesterQuadCubicMatrix_def]; fin_cases i <;> fin_cases j <;> simp [hq, hc]
  rw [sylvesterQuadCubicDet_def, ← Matrix.det_transpose, Matrix.det_apply]
  refine totalDegree_sum_le (Finset.univ : Finset (Equiv.Perm (Fin 5))) _ (17 * d) fun σ _ ↦ ?_
  refine le_trans (MvPolynomial.totalDegree_smul_le _ _) ?_
  let g : Fin 5 → ℕ := fun i ↦ if (i : ℕ) < 3 then 3 * d else 4 * d
  have hprod : (∏ i : Fin 5, (sylvesterQuadCubicMatrix q c).transpose (σ i) i).totalDegree ≤
      ∑ i : Fin 5, g i :=
    totalDegree_prod_le (Finset.univ : Finset (Fin 5)) _ g fun i _ ↦ hentry i (σ i)
  have hsum : ∑ i : Fin 5, g i = 17 * d := by
    simp only [g, Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.reduceLT, ↓reduceIte]
    norm_num; ring
  exact hsum ▸ hprod

/-- The flecnode polynomial of `P` has `totalDegree ≤ 17 * P.totalDegree`. -/
theorem totalDegree_flecnodePoly_le {R : Type*} [CommRing R] (P : MvPolynomial (Fin 3) R) :
    (flecnodePoly P).totalDegree ≤ 17 * P.totalDegree := by
  rw [flecnodePoly_def]
  exact totalDegree_sylvester_det_le
    (totalDegree_tangentQuadForm_le P) (totalDegree_tangentCubicForm_le P)

/-- Evaluating `flecnodePoly P` at `x` computes the Sylvester determinant of the evaluated
tangential forms at `x`. -/
theorem eval_flecnodePoly {R : Type*} [CommRing R] (x : Fin 3 → R)
    (P : MvPolynomial (Fin 3) R) :
    MvPolynomial.eval x (flecnodePoly P) =
      sylvesterQuadCubicDet (fun k ↦ MvPolynomial.eval x (tangentQuadForm P k))
        (fun k ↦ MvPolynomial.eval x (tangentCubicForm P k)) := by
  rw [flecnodePoly_def, sylvesterQuadCubicDet_def, sylvesterQuadCubicDet_def,
    RingHom.map_det (MvPolynomial.eval x)]
  rw [RingHom.mapMatrix_apply]
  congr 1; ext i j
  dsimp [Matrix.map]
  simp only [sylvesterQuadCubicMatrix_def]
  fin_cases i <;> fin_cases j <;> simp

end FlecnodeDefinition

/-! ### 3. Forward Flecnode Theorem and Flat-Point Theorem -/

section ForwardFlecnode

private lemma eval_dirDeriv_two_smul {R : Type*} [CommRing R] (x : Fin 3 → R) (c : R)
    (v : Fin 3 → R) (P : MvPolynomial (Fin 3) R) :
    MvPolynomial.eval x (dirDeriv (c • v) (dirDeriv (c • v) P)) =
      c ^ 2 * MvPolynomial.eval x (dirDeriv v (dirDeriv v P)) := by
  rw [dirDeriv_smul_dir, dirDeriv_smul_dir, dirDeriv_C_mul, map_mul, map_mul, MvPolynomial.eval_C]
  ring

private lemma eval_dirDeriv_three_smul {R : Type*} [CommRing R] (x : Fin 3 → R) (c : R)
    (v : Fin 3 → R) (P : MvPolynomial (Fin 3) R) :
    MvPolynomial.eval x (dirDeriv (c • v) (dirDeriv (c • v) (dirDeriv (c • v) P))) =
      c ^ 3 * MvPolynomial.eval x (dirDeriv v (dirDeriv v (dirDeriv v P))) := by
  rw [dirDeriv_smul_dir, dirDeriv_smul_dir, dirDeriv_smul_dir, dirDeriv_C_mul, dirDeriv_C_mul,
    dirDeriv_C_mul, map_mul, map_mul, map_mul, MvPolynomial.eval_C]
  ring

/-- **Forward flecnode theorem**: if a nonzero line `t ↦ x + t • v` lies inside the zero locus
of `P : MvPolynomial (Fin 3) ℝ`, then `flecnodePoly P` vanishes at `x`. -/
theorem eval_flecnodePoly_eq_zero_of_line_subset {x v : Fin 3 → ℝ} {P : MvPolynomial (Fin 3) ℝ}
    (hv : v ≠ 0) (h : ∀ t : ℝ, MvPolynomial.eval (fun i ↦ x i + t * v i) P = 0) :
    MvPolynomial.eval x (flecnodePoly P) = 0 := by
  obtain ⟨_, h1, h2, h3⟩ := dirDeriv_eq_zero_of_line_subset h
  rw [eval_flecnodePoly]
  let g : Fin 3 → ℝ := fun i ↦ MvPolynomial.eval x (MvPolynomial.pderiv i P)
  have hg_dot : v 0 * g 0 + v 1 * g 1 + v 2 * g 2 = 0 := by
    simpa [g, dirDeriv_def, Fin.sum_univ_three] using h1
  by_cases hg2 : g 2 ≠ 0
  · have hw : (v 0, v 1) ≠ (0, 0) := fun hpair ↦ by
      have hv0 : v 0 = 0 := congrArg Prod.fst hpair
      have hv1 : v 1 = 0 := congrArg Prod.snd hpair
      rw [hv0, hv1, zero_mul, zero_mul, zero_add, zero_add] at hg_dot
      have hv2 : v 2 = 0 := (mul_eq_zero.mp hg_dot).resolve_right hg2
      exact hv (funext fun i ↦ by fin_cases i <;> assumption)
    have hdir : v 0 • (fun i ↦ MvPolynomial.eval x (tanVecOne P i)) +
        v 1 • (fun i ↦ MvPolynomial.eval x (tanVecTwo P i)) = g 2 • v := by
      ext i; fin_cases i
      · simp [tanVecOne_def, tanVecTwo_def, g]; ring
      · simp [tanVecOne_def, tanVecTwo_def, g]; ring
      · simp [tanVecOne_def, tanVecTwo_def, g]; linarith
    refine sylvesterQuadCubicDet_eq_zero hw ?_ ?_
    · rw [eval_tangentQuadForm, hdir, eval_dirDeriv_two_smul, h2, mul_zero]
    · rw [eval_tangentCubicForm, hdir, eval_dirDeriv_three_smul, h3, mul_zero]
  · have hg2_zero : g 2 = 0 := not_ne_iff.mp hg2
    by_cases h01 : (g 1, -g 0) = (0, 0)
    · have hdir : (1 : ℝ) • (fun i ↦ MvPolynomial.eval x (tanVecOne P i)) +
          (0 : ℝ) • (fun i ↦ MvPolynomial.eval x (tanVecTwo P i)) = 0 := by
        have hg0 : g 0 = 0 := neg_eq_zero.mp (congrArg Prod.snd h01)
        ext i; fin_cases i <;> simp [tanVecOne_def, tanVecTwo_def, g, hg0, hg2_zero]
      have hw0 : ((1 : ℝ), (0 : ℝ)) ≠ (0, 0) := by simp
      refine sylvesterQuadCubicDet_eq_zero hw0 ?_ ?_
      · rw [eval_tangentQuadForm, hdir]; simp [dirDeriv_def]
      · rw [eval_tangentCubicForm, hdir]; simp [dirDeriv_def]
    · have hdir : g 1 • (fun i ↦ MvPolynomial.eval x (tanVecOne P i)) +
          (-g 0) • (fun i ↦ MvPolynomial.eval x (tanVecTwo P i)) = 0 := by
        ext i; fin_cases i <;> simp [tanVecOne_def, tanVecTwo_def, g, hg2_zero]; ring
      refine sylvesterQuadCubicDet_eq_zero h01 ?_ ?_
      · rw [eval_tangentQuadForm, hdir]; simp [dirDeriv_def]
      · rw [eval_tangentCubicForm, hdir]; simp [dirDeriv_def]

/-- A point `x : Fin 3 → ℝ` is a *flat point* of `P` if the second directional derivative of `P`
at `x` vanishes along every vector orthogonal to `∇P(x)`. -/
def IsFlatPoint (P : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ) : Prop :=
  ∀ v : Fin 3 → ℝ,
    (∑ i : Fin 3, v i * MvPolynomial.eval x (MvPolynomial.pderiv i P)) = 0 →
      MvPolynomial.eval x (dirDeriv v (dirDeriv v P)) = 0

/-- Definitional expansion of `IsFlatPoint`. -/
theorem isFlatPoint_def (P : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    IsFlatPoint P x = (∀ v : Fin 3 → ℝ,
      (∑ i : Fin 3, v i * MvPolynomial.eval x (MvPolynomial.pderiv i P)) = 0 →
        MvPolynomial.eval x (dirDeriv v (dirDeriv v P)) = 0) := by
  unfold IsFlatPoint; rfl

/-- Characterization of `IsFlatPoint P x`. -/
theorem isFlatPoint_iff (P : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    IsFlatPoint P x ↔ ∀ v : Fin 3 → ℝ,
      (∑ i : Fin 3, v i * MvPolynomial.eval x (MvPolynomial.pderiv i P)) = 0 →
        MvPolynomial.eval x (dirDeriv v (dirDeriv v P)) = 0 := by
  unfold IsFlatPoint; exact Iff.rfl

private lemma exists_two_basis_of_ne_zero {g : Fin 3 → ℝ} (hg : ∃ i, g i ≠ 0) :
    ∃ e₁ e₂ : Fin 3 → ℝ,
      ∀ w : Fin 3 → ℝ, (∑ i : Fin 3, w i * g i = 0) → ∃ s t : ℝ, w = s • e₁ + t • e₂ := by
  rcases hg with ⟨i₀, hi₀⟩
  fin_cases i₀ <;> dsimp at hi₀
  · refine ⟨![-g 1 / g 0, 1, 0], ![-g 2 / g 0, 0, 1], fun w hw ↦ ⟨w 1, w 2, ?_⟩⟩
    simp only [Fin.sum_univ_three] at hw
    ext j; fin_cases j <;> simp; field_simp; linarith
  · refine ⟨![1, -g 0 / g 1, 0], ![0, -g 2 / g 1, 1], fun w hw ↦ ⟨w 0, w 2, ?_⟩⟩
    simp only [Fin.sum_univ_three] at hw
    ext j; fin_cases j <;> simp; field_simp; linarith
  · refine ⟨![1, 0, -g 0 / g 2], ![0, 1, -g 1 / g 2], fun w hw ↦ ⟨w 0, w 1, ?_⟩⟩
    simp only [Fin.sum_univ_three] at hw
    ext j; fin_cases j <;> simp; field_simp; linarith

private lemma exists_nonzero_dir_of_finrank_one {P : MvPolynomial (Fin 3) ℝ} {x : Fin 3 → ℝ}
    {ℓ : AffineSubspace ℝ (Fin 3 → ℝ)} (hd : Module.finrank ℝ ℓ.direction = 1) (hx : x ∈ ℓ)
    (hsub : (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | MvPolynomial.eval y P = 0}) :
    ∃ v : Fin 3 → ℝ, v ∈ ℓ.direction ∧ v ≠ 0 ∧
      ∀ t : ℝ, MvPolynomial.eval (fun i ↦ x i + t * v i) P = 0 := by
  have hpos : 0 < Module.finrank ℝ ℓ.direction := by omega
  obtain ⟨v, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  refine ⟨v.1, v.2, Subtype.coe_ne_coe.mpr hv0, fun t ↦ ?_⟩
  have hmem : t • v.1 +ᵥ x ∈ ℓ :=
    AffineSubspace.vadd_mem_of_mem_direction (ℓ.direction.smul_mem t v.2) hx
  have heq : (fun i ↦ x i + t * v.1 i) = t • v.1 +ᵥ x := by ext i; simp [vadd_eq_add, add_comm]
  exact heq ▸ hsub hmem

private lemma not_proportional_of_ne_line {x : Fin 3 → ℝ} {ℓ₁ ℓ₂ : AffineSubspace ℝ (Fin 3 → ℝ)}
    (hd₁ : Module.finrank ℝ ℓ₁.direction = 1) (hd₂ : Module.finrank ℝ ℓ₂.direction = 1)
    (hx₁ : x ∈ ℓ₁) (hx₂ : x ∈ ℓ₂) (hne : ℓ₁ ≠ ℓ₂) {v₁ v₂ : Fin 3 → ℝ}
    (hv₁ : v₁ ∈ ℓ₁.direction) (hv₁0 : v₁ ≠ 0) (hv₂ : v₂ ∈ ℓ₂.direction) :
    ∀ c : ℝ, v₁ ≠ c • v₂ := by
  intro c hvc
  have hs₁ : ℝ ∙ v₁ = ℓ₁.direction := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₁))
    ((finrank_span_singleton hv₁0).trans hd₁.symm)
  have hs₂ : ℝ ∙ v₁ = ℓ₂.direction := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hvc ▸ ℓ₂.direction.smul_mem c hv₂)))
    ((finrank_span_singleton hv₁0).trans hd₂.symm)
  apply hne
  refine AffineSubspace.ext fun y ↦ ?_
  rw [← AffineSubspace.vsub_left_mem_direction_iff_mem hx₁,
    ← AffineSubspace.vsub_left_mem_direction_iff_mem hx₂, hs₁.symm.trans hs₂]

private lemma det_ne_zero_of_pair_nonprop {α₁ β₁ α₂ β₂ : ℝ} {e₁ e₂ v₁ v₂ : Fin 3 → ℝ}
    (h1 : v₁ = α₁ • e₁ + β₁ • e₂) (h2 : v₂ = α₂ • e₁ + β₂ • e₂)
    (hv₂0 : v₂ ≠ 0) (hnp : ∀ c : ℝ, v₁ ≠ c • v₂) : α₁ * β₂ - α₂ * β₁ ≠ 0 := by
  intro hd
  by_cases hα₂ : α₂ ≠ 0
  · apply hnp (α₁ / α₂)
    rw [h1, h2, smul_add, smul_smul, smul_smul]
    congr 1
    · rw [div_mul_cancel₀ _ hα₂]
    · congr 1; rw [div_mul_eq_mul_div, eq_comm, div_eq_iff hα₂]; linarith
  · have hα₂0 : α₂ = 0 := not_ne_iff.mp hα₂
    have hβ₂ : β₂ ≠ 0 := fun hβ₂0 ↦
      hv₂0 (by rw [h2, hα₂0, hβ₂0, zero_smul, zero_smul, add_zero])
    rw [hα₂0, zero_mul, sub_zero] at hd
    have hα₁0 : α₁ = 0 := (mul_eq_zero.mp hd).resolve_right hβ₂
    apply hnp (β₁ / β₂)
    rw [h1, h2, hα₁0, hα₂0, zero_smul, zero_add, zero_add, smul_smul, div_mul_cancel₀ _ hβ₂]

private lemma quad_form_vanish_of_three_nonprop {A B C α₁ β₁ α₂ β₂ α₃ β₃ : ℝ}
    (d₁₂ : α₁ * β₂ - α₂ * β₁ ≠ 0) (d₁₃ : α₁ * β₃ - α₃ * β₁ ≠ 0)
    (d₂₃ : α₂ * β₃ - α₃ * β₂ ≠ 0)
    (h1 : A * α₁ ^ 2 + B * α₁ * β₁ + C * β₁ ^ 2 = 0)
    (h2 : A * α₂ ^ 2 + B * α₂ * β₂ + C * β₂ ^ 2 = 0)
    (h3 : A * α₃ ^ 2 + B * α₃ * β₃ + C * β₃ ^ 2 = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![α₁ ^ 2, α₁ * β₁, β₁ ^ 2], ![α₂ ^ 2, α₂ * β₂, β₂ ^ 2], ![α₃ ^ 2, α₃ * β₃, β₃ ^ 2]]
  let u : Fin 3 → ℝ := ![A, B, C]
  have hmul : M.mulVec u = 0 := by
    ext i; fin_cases i <;> simp [M, u, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith
  have hdet : M.det = (α₁ * β₂ - α₂ * β₁) * (α₁ * β₃ - α₃ * β₁) * (α₂ * β₃ - α₃ * β₂) := by
    rw [Matrix.det_fin_three]; simp [M]; ring
  have hdet_ne : M.det ≠ 0 := by rw [hdet]; exact mul_ne_zero (mul_ne_zero d₁₂ d₁₃) d₂₃
  have hdetu : M.det • u = 0 := by
    calc M.det • u = (M.det • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVec u := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (M.adjugate * M).mulVec u := by rw [Matrix.adjugate_mul]
      _ = M.adjugate.mulVec (M.mulVec u) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  exact ⟨(mul_eq_zero.mp (congrFun hdetu 0)).resolve_left hdet_ne,
    (mul_eq_zero.mp (congrFun hdetu 1)).resolve_left hdet_ne,
    (mul_eq_zero.mp (congrFun hdetu 2)).resolve_left hdet_ne⟩

/-- **Three-line flat-point theorem**: if `x : Fin 3 → ℝ` is a nonsingular point of `P`
(`∃ i, eval x (pderiv i P) ≠ 0`) lying on three pairwise distinct affine lines contained in
`{y | MvPolynomial.eval y P = 0}`, then `x` is a flat point of `P`. -/
theorem isFlatPoint_of_three_lines_mem {P : MvPolynomial (Fin 3) ℝ} {x : Fin 3 → ℝ}
    (hgrad : ∃ i : Fin 3, MvPolynomial.eval x (MvPolynomial.pderiv i P) ≠ 0)
    {ℓ₁ ℓ₂ ℓ₃ : AffineSubspace ℝ (Fin 3 → ℝ)}
    (hd₁ : Module.finrank ℝ ℓ₁.direction = 1) (hd₂ : Module.finrank ℝ ℓ₂.direction = 1)
    (hd₃ : Module.finrank ℝ ℓ₃.direction = 1)
    (hx₁ : x ∈ ℓ₁) (hx₂ : x ∈ ℓ₂) (hx₃ : x ∈ ℓ₃)
    (hne₁₂ : ℓ₁ ≠ ℓ₂) (hne₁₃ : ℓ₁ ≠ ℓ₃) (hne₂₃ : ℓ₂ ≠ ℓ₃)
    (hsub₁ : (ℓ₁ : Set (Fin 3 → ℝ)) ⊆ {y | MvPolynomial.eval y P = 0})
    (hsub₂ : (ℓ₂ : Set (Fin 3 → ℝ)) ⊆ {y | MvPolynomial.eval y P = 0})
    (hsub₃ : (ℓ₃ : Set (Fin 3 → ℝ)) ⊆ {y | MvPolynomial.eval y P = 0}) :
    IsFlatPoint P x := by
  let g : Fin 3 → ℝ := fun i ↦ MvPolynomial.eval x (MvPolynomial.pderiv i P)
  obtain ⟨e₁, e₂, hspan⟩ := exists_two_basis_of_ne_zero (g := g) hgrad
  obtain ⟨v₁, hv₁_mem, hv₁_ne, hv₁_line⟩ := exists_nonzero_dir_of_finrank_one hd₁ hx₁ hsub₁
  obtain ⟨v₂, hv₂_mem, hv₂_ne, hv₂_line⟩ := exists_nonzero_dir_of_finrank_one hd₂ hx₂ hsub₂
  obtain ⟨v₃, hv₃_mem, hv₃_ne, hv₃_line⟩ := exists_nonzero_dir_of_finrank_one hd₃ hx₃ hsub₃
  obtain ⟨_, h1_dot, h1_dd, _⟩ := dirDeriv_eq_zero_of_line_subset hv₁_line
  obtain ⟨_, h2_dot, h2_dd, _⟩ := dirDeriv_eq_zero_of_line_subset hv₂_line
  obtain ⟨_, h3_dot, h3_dd, _⟩ := dirDeriv_eq_zero_of_line_subset hv₃_line
  simp only [dirDeriv_def, map_sum, map_mul, MvPolynomial.eval_C] at h1_dot h2_dot h3_dot
  obtain ⟨α₁, β₁, hv₁_eq⟩ := hspan v₁ h1_dot
  obtain ⟨α₂, β₂, hv₂_eq⟩ := hspan v₂ h2_dot
  obtain ⟨α₃, β₃, hv₃_eq⟩ := hspan v₃ h3_dot
  have hd₁₂ : α₁ * β₂ - α₂ * β₁ ≠ 0 := det_ne_zero_of_pair_nonprop hv₁_eq hv₂_eq hv₂_ne
    (not_proportional_of_ne_line hd₁ hd₂ hx₁ hx₂ hne₁₂ hv₁_mem hv₁_ne hv₂_mem)
  have hd₁₃ : α₁ * β₃ - α₃ * β₁ ≠ 0 := det_ne_zero_of_pair_nonprop hv₁_eq hv₃_eq hv₃_ne
    (not_proportional_of_ne_line hd₁ hd₃ hx₁ hx₃ hne₁₃ hv₁_mem hv₁_ne hv₃_mem)
  have hd₂₃ : α₂ * β₃ - α₃ * β₂ ≠ 0 := det_ne_zero_of_pair_nonprop hv₂_eq hv₃_eq hv₃_ne
    (not_proportional_of_ne_line hd₂ hd₃ hx₂ hx₃ hne₂₃ hv₂_mem hv₂_ne hv₃_mem)
  let A : ℝ := ∑ i : Fin 3, ∑ j : Fin 3,
    e₁ i * e₁ j * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv j P))
  let B : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, (e₁ i * e₂ j + e₂ i * e₁ j) *
    MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv j P))
  let C : ℝ := ∑ i : Fin 3, ∑ j : Fin 3,
    e₂ i * e₂ j * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv j P))
  have hquad : ∀ s t : ℝ,
      MvPolynomial.eval x (dirDeriv (s • e₁ + t • e₂) (dirDeriv (s • e₁ + t • e₂) P)) =
        A * s ^ 2 + B * s * t + C * t ^ 2 := by
    intro s t; rw [dirDeriv_two_eq, map_sum]
    simp only [A, B, C, map_sum, map_mul, MvPolynomial.eval_C, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  obtain ⟨hA, hB, hC⟩ := quad_form_vanish_of_three_nonprop hd₁₂ hd₁₃ hd₂₃
    (by rw [← hquad α₁ β₁, ← hv₁_eq]; exact h1_dd)
    (by rw [← hquad α₂ β₂, ← hv₂_eq]; exact h2_dd)
    (by rw [← hquad α₃ β₃, ← hv₃_eq]; exact h3_dd)
  intro w hw; obtain ⟨s, t, hw_eq⟩ := hspan w hw
  rw [hw_eq, hquad s t, hA, hB, hC]; ring

end ForwardFlecnode

/-! ### 4. Low-Degree Vanishing and Examples -/

section Witnesses

/-- Every polynomial of total degree at most `2` has identically vanishing flecnode polynomial. -/
theorem flecnodePoly_eq_zero_of_totalDegree_le_two {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin 3) R} (hdeg : P.totalDegree ≤ 2) : flecnodePoly P = 0 := by
  have hd3 : ∀ i j k : Fin 3,
      MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.pderiv k P)) = 0 := by
    intro i j k; conv_lhs => rw [P.as_sum]
    simp only [map_sum]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hsum : ∑ m : Fin 3, s m ≤ 2 := by
      have hs' := Finset.le_sup (f := fun t : Fin 3 →₀ ℕ ↦ t.sum fun _ e ↦ e) hs
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hs'
      exact le_trans hs' hdeg
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial]
    by_cases hk : s k = 0
    · simp [hk]
    · set s₁ := s - Finsupp.single k (1 : ℕ)
      have h1 : Finsupp.single k (1 : ℕ) ≤ s :=
        Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hk)
      have hsum1 : ∑ m : Fin 3, s₁ m + 1 = ∑ m : Fin 3, s m := by
        have hadd : s₁ + Finsupp.single k (1 : ℕ) = s := tsub_add_cancel_of_le h1
        calc ∑ m : Fin 3, s₁ m + 1
            = ∑ m : Fin 3, (s₁ m + Finsupp.single k (1 : ℕ) m) := by
                simp [Finset.sum_add_distrib, Finsupp.single_apply]
          _ = ∑ m : Fin 3, s m := Finset.sum_congr rfl fun m _ ↦ congrArg (fun f ↦ f m) hadd
      by_cases hj : s₁ j = 0
      · simp [s₁, hj]
      · set s₂ := s₁ - Finsupp.single j (1 : ℕ)
        have h2 : Finsupp.single j (1 : ℕ) ≤ s₁ :=
          Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hj)
        have hsum2 : ∑ m : Fin 3, s₂ m + 1 = ∑ m : Fin 3, s₁ m := by
          have hadd : s₂ + Finsupp.single j (1 : ℕ) = s₁ := tsub_add_cancel_of_le h2
          calc ∑ m : Fin 3, s₂ m + 1
              = ∑ m : Fin 3, (s₂ m + Finsupp.single j (1 : ℕ) m) := by
                  simp [Finset.sum_add_distrib, Finsupp.single_apply]
            _ = ∑ m : Fin 3, s₁ m := Finset.sum_congr rfl fun m _ ↦ congrArg (fun f ↦ f m) hadd
        have hi0 : s₂ i = 0 := by
          have hle : s₂ i ≤ ∑ m : Fin 3, s₂ m :=
            Finset.single_le_sum (fun m _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega
        simp [s₂, s₁, hi0]
  rw [flecnodePoly_def, sylvesterQuadCubicDet_def]
  refine Matrix.det_eq_zero_of_row_eq_zero 3 fun j ↦ ?_
  fin_cases j <;> simp [sylvesterQuadCubicMatrix_def, tangentCubicForm_def, hd3]

example :
    ∃ P : MvPolynomial (Fin 3) ℝ, P.totalDegree = 2 ∧ P ≠ 0 ∧ flecnodePoly P = 0 := by
  let P : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1
  have hdeg : P.totalDegree ≤ 2 := by
    refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le
      (by rw [MvPolynomial.totalDegree_X]; decide)
      (le_trans (MvPolynomial.totalDegree_mul _ _)
        (by rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X])))
  have heval1 : MvPolynomial.eval ![1, 1, 0] P = -1 := by norm_num [P]
  have hdeg_eq : P.totalDegree = 2 := by
    refine le_antisymm hdeg ?_
    let m : Fin 3 →₀ ℕ := Finsupp.single 0 (1 : ℕ) + Finsupp.single 1 (1 : ℕ)
    have hm_ne : Finsupp.single 2 (1 : ℕ) ≠ m := fun h ↦ by
      have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp [m] at h0
    have hm_supp : m ∈ P.support := MvPolynomial.mem_support_iff.mpr (by
      simp [P, m, MvPolynomial.coeff_X, hm_ne])
    have hm_sum : m.sum (fun _ e ↦ e) = 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]; simp [m]
    exact hm_sum ▸ Finset.le_sup (f := fun t : Fin 3 →₀ ℕ ↦ t.sum fun _ e ↦ e) hm_supp
  exact ⟨P, hdeg_eq, fun h ↦ by simp [h] at heval1, flecnodePoly_eq_zero_of_totalDegree_le_two hdeg⟩

example :
    ∃ P : MvPolynomial (Fin 3) ℝ, P.totalDegree = 3 ∧
      MvPolynomial.eval ![0, 0, 0] P = 0 ∧
      MvPolynomial.eval ![0, 0, 0] (flecnodePoly P) ≠ 0 := by
  let P : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.X 2 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3
  have hdeg : P.totalDegree = 3 := by
    refine le_antisymm ?_ ?_
    · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (le_trans
        (MvPolynomial.totalDegree_sub _ _) (max_le (le_trans (MvPolynomial.totalDegree_sub _ _)
        (max_le (by rw [MvPolynomial.totalDegree_X]; decide)
          (le_trans (MvPolynomial.totalDegree_pow _ _)
            (by rw [MvPolynomial.totalDegree_X]; omega))))
        (le_trans (MvPolynomial.totalDegree_pow _ _) (by rw [MvPolynomial.totalDegree_X]; omega))))
        (le_trans (MvPolynomial.totalDegree_pow _ _) (by rw [MvPolynomial.totalDegree_X])))
    · let m : Fin 3 →₀ ℕ := Finsupp.single 0 (3 : ℕ)
      have hne2 : Finsupp.single 2 (1 : ℕ) ≠ m := fun h ↦ by
        have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp [m] at h0
      have hne02 : Finsupp.single 0 (2 : ℕ) ≠ m := fun h ↦ by
        have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp [m] at h0
      have hne12 : Finsupp.single 1 (2 : ℕ) ≠ m := fun h ↦ by
        have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp [m] at h0
      have hm_supp : m ∈ P.support := MvPolynomial.mem_support_iff.mpr (by
        simp [P, m, MvPolynomial.coeff_X, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.coeff_monomial, hne2, hne02, hne12])
      have hm_sum : m.sum (fun _ e ↦ e) = 3 := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]; simp [m]
      have hle : m.sum (fun _ e ↦ e) ≤ P.totalDegree :=
        Finset.le_sup (f := fun t : Fin 3 →₀ ℕ ↦ t.sum fun _ e ↦ e) hm_supp
      omega
  let x₀ : Fin 3 → ℝ := ![0, 0, 0]
  have hp0 : MvPolynomial.pderiv 0 P =
      -(MvPolynomial.C 2 * MvPolynomial.X 0) - MvPolynomial.C 3 * MvPolynomial.X 0 ^ 2 := by
    have h : MvPolynomial.pderiv 0 P = -(2 * MvPolynomial.X 0) - 3 * MvPolynomial.X 0 ^ 2 := by
      simp [P, MvPolynomial.pderiv_X]
    simpa [← map_ofNat MvPolynomial.C] using h
  have hp1 : MvPolynomial.pderiv 1 P = -(MvPolynomial.C 2 * MvPolynomial.X 1) := by
    have h : MvPolynomial.pderiv 1 P = -(2 * MvPolynomial.X 1) := by
      simp [P, MvPolynomial.pderiv_X]
    simpa [← map_ofNat MvPolynomial.C] using h
  have hp2 : MvPolynomial.pderiv 2 P = 1 := by simp [P, MvPolynomial.pderiv_X]
  have hx0 : ∀ i : Fin 3, MvPolynomial.eval x₀ (MvPolynomial.X i) = 0 := fun i ↦ by
    fin_cases i <;> simp [x₀]
  let q₀ : Fin 3 → ℝ := ![-2, 0, -2]
  let c₀ : Fin 4 → ℝ := ![-6, 0, 0, 0]
  have hquad_eval : (fun k ↦ MvPolynomial.eval x₀ (tangentQuadForm P k)) = q₀ := by
    ext k; fin_cases k <;> simp [q₀, tangentQuadForm_def, tanVecOne_def, tanVecTwo_def,
      Fin.sum_univ_three, hp0, hp1, hp2, MvPolynomial.pderiv_X, hx0]
  have hcubic_eval : (fun m ↦ MvPolynomial.eval x₀ (tangentCubicForm P m)) = c₀ := by
    ext m; fin_cases m <;> simp [c₀, tangentCubicForm_def, tanVecOne_def, tanVecTwo_def,
      Fin.sum_univ_three, hp0, hp1, hp2, MvPolynomial.pderiv_X, hx0]
    norm_num
  have hdet_ne : sylvesterQuadCubicDet q₀ c₀ ≠ 0 := by
    rw [sylvesterQuadCubicDet_def]
    let M : Matrix (Fin 5) (Fin 5) ℝ := sylvesterQuadCubicMatrix q₀ c₀
    let N : Matrix (Fin 5) (Fin 5) ℝ := ![![0, 0, 0, -1, 0], ![0, 0, 0, 0, -1],
      ![-3, 0, 0, 1, 0], ![0, -3, 0, 0, 1], ![3, 0, -3, -1, 0]]
    have hNM : N * M = (6 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_five]
      fin_cases i <;> fin_cases j <;> simp [N, M, q₀, c₀, sylvesterQuadCubicMatrix_def] <;>
        norm_num
    intro h0
    have hdet : (N * M).det = (6 : ℝ) ^ 5 := by rw [hNM, Matrix.det_smul, Matrix.det_one]; norm_num
    change M.det = 0 at h0
    rw [Matrix.det_mul, h0, mul_zero] at hdet
    norm_num at hdet
  have hflec : MvPolynomial.eval x₀ (flecnodePoly P) ≠ 0 := by
    rw [eval_flecnodePoly, hquad_eval, hcubic_eval]
    exact hdet_ne
  exact ⟨P, hdeg, by simp [P], hflec⟩

private noncomputable def lineThroughOrigin (v : Fin 3 → ℝ) : AffineSubspace ℝ (Fin 3 → ℝ) :=
  AffineSubspace.mk' 0 (ℝ ∙ v)

private lemma mem_lineThroughOrigin_iff (v y : Fin 3 → ℝ) :
    y ∈ lineThroughOrigin v ↔ ∃ c : ℝ, c • v = y := by
  simp [lineThroughOrigin, AffineSubspace.mem_mk', Submodule.mem_span_singleton]

private lemma finrank_lineThroughOrigin {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    Module.finrank ℝ (lineThroughOrigin v).direction = 1 := by
  rw [lineThroughOrigin, AffineSubspace.direction_mk']
  exact finrank_span_singleton hv

example :
    ∃ (P : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ) (ℓ₁ ℓ₂ ℓ₃ : AffineSubspace ℝ (Fin 3 → ℝ)),
      (∃ i, MvPolynomial.eval x (MvPolynomial.pderiv i P) ≠ 0) ∧
      Module.finrank ℝ ℓ₁.direction = 1 ∧ Module.finrank ℝ ℓ₂.direction = 1 ∧
      Module.finrank ℝ ℓ₃.direction = 1 ∧ x ∈ ℓ₁ ∧ x ∈ ℓ₂ ∧ x ∈ ℓ₃ ∧
      ℓ₁ ≠ ℓ₂ ∧ ℓ₁ ≠ ℓ₃ ∧ ℓ₂ ≠ ℓ₃ ∧
      (ℓ₁ : Set (Fin 3 → ℝ)) ⊆ {y | MvPolynomial.eval y P = 0} ∧
      (ℓ₂ : Set (Fin 3 → ℝ)) ⊆ {y | MvPolynomial.eval y P = 0} ∧
      (ℓ₃ : Set (Fin 3 → ℝ)) ⊆ {y | MvPolynomial.eval y P = 0} ∧ IsFlatPoint P x := by
  let P : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2
  let x : Fin 3 → ℝ := 0
  let ℓ₁ := lineThroughOrigin ![1, 0, 0]
  let ℓ₂ := lineThroughOrigin ![0, 1, 0]
  let ℓ₃ := lineThroughOrigin ![1, 1, 0]
  have hd₁ := finrank_lineThroughOrigin (v := ![1, 0, 0]) fun h ↦ by simpa using congrFun h 0
  have hd₂ := finrank_lineThroughOrigin (v := ![0, 1, 0]) fun h ↦ by simpa using congrFun h 1
  have hd₃ := finrank_lineThroughOrigin (v := ![1, 1, 0]) fun h ↦ by simpa using congrFun h 0
  have hx₁ : x ∈ ℓ₁ := (mem_lineThroughOrigin_iff _ _).mpr ⟨0, zero_smul ℝ _⟩
  have hx₂ : x ∈ ℓ₂ := (mem_lineThroughOrigin_iff _ _).mpr ⟨0, zero_smul ℝ _⟩
  have hx₃ : x ∈ ℓ₃ := (mem_lineThroughOrigin_iff _ _).mpr ⟨0, zero_smul ℝ _⟩
  have hne₁₂ : ℓ₁ ≠ ℓ₂ := fun h ↦ by
    have hmem : (![1, 0, 0] : Fin 3 → ℝ) ∈ ℓ₂ := by
      rw [← h]; exact (mem_lineThroughOrigin_iff _ _).mpr ⟨1, one_smul ℝ _⟩
    obtain ⟨c, hc⟩ := (mem_lineThroughOrigin_iff _ _).mp hmem
    have h0 := congrFun hc 0; simp at h0
  have hne₁₃ : ℓ₁ ≠ ℓ₃ := fun h ↦ by
    have hmem : (![1, 0, 0] : Fin 3 → ℝ) ∈ ℓ₃ := by
      rw [← h]; exact (mem_lineThroughOrigin_iff _ _).mpr ⟨1, one_smul ℝ _⟩
    obtain ⟨c, hc⟩ := (mem_lineThroughOrigin_iff _ _).mp hmem
    have h0 := congrFun hc 0; have h1 := congrFun hc 1; simp at h0 h1; linarith
  have hne₂₃ : ℓ₂ ≠ ℓ₃ := fun h ↦ by
    have hmem : (![0, 1, 0] : Fin 3 → ℝ) ∈ ℓ₃ := by
      rw [← h]; exact (mem_lineThroughOrigin_iff _ _).mpr ⟨1, one_smul ℝ _⟩
    obtain ⟨c, hc⟩ := (mem_lineThroughOrigin_iff _ _).mp hmem
    have h0 := congrFun hc 0; have h1 := congrFun hc 1; simp at h0 h1; linarith
  have hsub₁ : (ℓ₁ : Set (Fin 3 → ℝ)) ⊆ {y | MvPolynomial.eval y P = 0} := fun y hy ↦ by
    obtain ⟨c, rfl⟩ := (mem_lineThroughOrigin_iff _ _).mp hy; simp [P]
  have hsub₂ : (ℓ₂ : Set (Fin 3 → ℝ)) ⊆ {y | MvPolynomial.eval y P = 0} := fun y hy ↦ by
    obtain ⟨c, rfl⟩ := (mem_lineThroughOrigin_iff _ _).mp hy; simp [P]
  have hsub₃ : (ℓ₃ : Set (Fin 3 → ℝ)) ⊆ {y | MvPolynomial.eval y P = 0} := fun y hy ↦ by
    obtain ⟨c, rfl⟩ := (mem_lineThroughOrigin_iff _ _).mp hy; simp [P]
  have hgrad : ∃ i, MvPolynomial.eval x (MvPolynomial.pderiv i P) ≠ 0 := ⟨2, by simp [P]⟩
  exact ⟨P, x, ℓ₁, ℓ₂, ℓ₃, hgrad, hd₁, hd₂, hd₃, hx₁, hx₂, hx₃, hne₁₂, hne₁₃, hne₂₃,
    hsub₁, hsub₂, hsub₃, isFlatPoint_of_three_lines_mem hgrad hd₁ hd₂ hd₃ hx₁ hx₂ hx₃
      hne₁₂ hne₁₃ hne₂₃ hsub₁ hsub₂ hsub₃⟩

end Witnesses

end PaperLib.PlanarIncidence.PolynomialPartitionCore
