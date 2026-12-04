/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Tactic

/-!
# Two-by-Two Cayley-Hamilton Cofactor Operators and Cyclic Kernel Torsion

This module develops the two-by-two Cayley-Hamilton cofactor operator and bounded-exponent
cyclic kernel torsion theory over commutative rings and discrete valuation rings, following
V. A. Kolyvagin, *Grothendieck Festschrift*, Vol. II (1990), and K. Kato, *Astérisque* 295
(2004), §13.6.

For a $2 \times 2$ matrix $A \in M_2(R)$ over a commutative ring $R$, the polynomial cofactor
operator
$$Q(A) = A - (\mathrm{tr}(A) - 1) I_2$$
equals the negative adjugate of $A - I_2$, yielding the two-sided factorization
$$(A - I_2) Q(A) = Q(A) (A - I_2) = -\det(A - I_2) I_2.$$
Given a vector $v_0 \in R^2$ with cyclic determinant $\Delta(A, v_0) = \det(v_0, A v_0)$, two
applications of Cramer's rule in the pair $(v_0, Q(A) v_0)$ show that any approximate kernel
vector $x \in R^2$ satisfying $\det(A - I_2) \in I$ and $(A - I_2) x \in I^2$ for an ideal
$I \subseteq R$ satisfies $\Delta(A, v_0)^2 x \equiv Q(A) y \pmod{I}$ along an explicit scalar
multiple $y$ of $v_0$. Over a discrete valuation ring $(O, \varpi)$ with
$\Delta(A, v_0) = u \varpi^k \neq 0$, cancelling $u^2 \in O^\times$ yields uniform
bounded-exponent torsion control with exponent $2k$ across all powers $\varpi^M$.

## Main declarations

* `kolyvaginCofactorOp`: the $2 \times 2$ cofactor operator $Q(A) = A - (\mathrm{tr}(A) - 1) I_2$.
* `cyclicDet`: the cyclic determinant $\Delta(A, v_0) = \det(v_0, A v_0)$.
* `cofactorOp_eq_neg_adjugate`: identification $Q(A) = -\mathrm{adj}(A - I_2)$.
* `mul_cofactorOp_sub_one`: two-sided Cayley-Hamilton factorization of $(A - I_2) Q(A)$.
* `cyclicDet_cofactorOp_eq`: invariance of $\Delta(A, v_0)$ under $Q(A)$ and $A - I_2$.
* `cramer_sq_cyclic_ker_congr`: universal ideal congruence for $\Delta(A, v_0)^2 x$.
* `cofactor_mul_and_cyclic_torsion_lift`: bounded-exponent DVR cyclic kernel torsion theorem.
* `cofactorOp_ground_int`: closed evaluation over $\mathbb{Z}$ on a rank-one shift.
* `cofactorOp_shear_sharp`: sharpness of positive valuation exponents on unipotent shears.
* `cofactorOp_scalar_one_sharp`: necessity of the non-vanishing cyclic determinant.
-/

public section

open Ideal Matrix
open scoped Matrix

namespace PaperLib.NumberTheory.EulerSystems.Kato.CayleyHamiltonTorsion

/-! ### Cofactor Operator and Cyclic Determinant over Commutative Rings -/

/-- The Kolyvagin-Kato polynomial cofactor operator $Q(A) = A - (\mathrm{tr}(A) - 1) I_2$
attached to a $2 \times 2$ matrix $A$ over a commutative ring $R$
(`\label{esk-ch:def-cofactor}`). -/
@[expose] def kolyvaginCofactorOp {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  A - (Matrix.trace A - 1) • (1 : Matrix (Fin 2) (Fin 2) R)

/-- The cyclic Wronskian determinant $\Delta(A, v_0) = \det(v_0, A v_0)$ of a vector
$v_0 \in R^2$ under a $2 \times 2$ matrix $A$ (`\label{esk-ch:def-cyclic-det}`). -/
@[expose] def cyclicDet {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (v₀ : Fin 2 → R) : R :=
  Matrix.det (Matrix.of ![v₀, Matrix.mulVec A v₀])

/-- For every $A \in M_2(R)$, the cofactor operator $Q(A)$ coincides with the negative
adjugate of $A - I_2$ (`\label{esk-ch:prop-neg-adjugate}`). -/
theorem cofactorOp_eq_neg_adjugate {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) :
    kolyvaginCofactorOp A = -(A - 1).adjugate := by
  ext i j
  fin_cases i
  · fin_cases j
    · simp [kolyvaginCofactorOp, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
      ring
    · simp [kolyvaginCofactorOp, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  · fin_cases j
    · simp [kolyvaginCofactorOp, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
    · simp [kolyvaginCofactorOp, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
      ring

private theorem kolyvaginCofactorOp_of {R : Type*} [CommRing R] (a b c d : R) :
    kolyvaginCofactorOp (Matrix.of ![![a, b], ![c, d]]) =
      Matrix.of ![![1 - d, b], ![c, 1 - a]] := by
  rw [cofactorOp_eq_neg_adjugate, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i
  · fin_cases j
    · simp
    · simp
  · fin_cases j
    · simp
    · simp

/-- Two-sided Cayley-Hamilton cofactor factorization
$(A - I_2) Q(A) = Q(A) (A - I_2) = -\det(A - I_2) I_2$ over any commutative ring $R$
(`\label{esk-ch:prop-cayley-hamilton}`). -/
theorem mul_cofactorOp_sub_one {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) :
    (A - 1) * kolyvaginCofactorOp A =
      (-Matrix.det (A - 1)) • (1 : Matrix (Fin 2) (Fin 2) R) ∧
    kolyvaginCofactorOp A * (A - 1) =
      (-Matrix.det (A - 1)) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [cofactorOp_eq_neg_adjugate]
  refine ⟨?_, ?_⟩
  · rw [mul_neg, Matrix.mul_adjugate, neg_smul]
  · rw [neg_mul, Matrix.adjugate_mul, neg_smul]

private theorem det_pair_apply {R : Type*} [CommRing R] (u w : Fin 2 → R) :
    Matrix.det (Matrix.of ![u, w]) = u 0 * w 1 - u 1 * w 0 := by
  simp [Matrix.det_fin_two]

private theorem mulVec_fin_two_zero {R : Type*} [CommRing R]
    (B : Matrix (Fin 2) (Fin 2) R) (u : Fin 2 → R) :
    Matrix.mulVec B u 0 = B 0 0 * u 0 + B 0 1 * u 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem mulVec_fin_two_one {R : Type*} [CommRing R]
    (B : Matrix (Fin 2) (Fin 2) R) (u : Fin 2 → R) :
    Matrix.mulVec B u 1 = B 1 0 * u 0 + B 1 1 * u 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem cyclicDet_apply {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (v₀ : Fin 2 → R) :
    cyclicDet A v₀ =
      v₀ 0 * (A 1 0 * v₀ 0 + A 1 1 * v₀ 1) -
        v₀ 1 * (A 0 0 * v₀ 0 + A 0 1 * v₀ 1) := by
  rw [cyclicDet, det_pair_apply, mulVec_fin_two_zero, mulVec_fin_two_one]

/-- Subtracting scalar multiples of $v_0$ from the second row preserves the $2 \times 2$
cyclic determinant, so $\Delta(A, v_0) = \det(v_0, Q(A) v_0) = \det(v_0, (A - I_2) v_0)$
(`\label{esk-ch:prop-cyclic-invariance}`). -/
theorem cyclicDet_cofactorOp_eq {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (v₀ : Fin 2 → R) :
    cyclicDet A v₀ =
      Matrix.det (Matrix.of ![v₀, Matrix.mulVec (kolyvaginCofactorOp A) v₀]) ∧
    cyclicDet A v₀ =
      Matrix.det (Matrix.of ![v₀, Matrix.mulVec (A - 1) v₀]) := by
  rw [cyclicDet_apply, det_pair_apply, det_pair_apply, mulVec_fin_two_zero,
    mulVec_fin_two_one, mulVec_fin_two_zero, mulVec_fin_two_one]
  refine ⟨?_, ?_⟩
  · simp [kolyvaginCofactorOp, Matrix.trace_fin_two]
    ring
  · simp
    ring

/-! ### Universal Cramer Square Congruence for Approximate Kernels -/

private theorem cramer_vec_decomp {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (v₀ x : Fin 2 → R) :
    let q : Fin 2 → R := Matrix.mulVec (kolyvaginCofactorOp A) v₀
    let α₀ : R := x 0 * q 1 - x 1 * q 0
    let α₁ : R := v₀ 0 * x 1 - v₀ 1 * x 0
    cyclicDet A v₀ • x = α₀ • v₀ + α₁ • q := by
  intro q α₀ α₁
  have hΔ : cyclicDet A v₀ = v₀ 0 * q 1 - v₀ 1 * q 0 := by
    rw [(cyclicDet_cofactorOp_eq A v₀).1, det_pair_apply]
  ext i
  fin_cases i
  · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Fin.zero_eta]
    rw [hΔ]
    ring
  · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Fin.mk_one]
    rw [hΔ]
    ring

private theorem smul_one_mulVec_fin_two {R : Type*} [CommRing R]
    (c : R) (v₀ : Fin 2 → R) :
    Matrix.mulVec (c • (1 : Matrix (Fin 2) (Fin 2) R)) v₀ = c • v₀ := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem sub_one_mulVec_cofactorOp {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (v₀ : Fin 2 → R) :
    Matrix.mulVec (A - 1) (Matrix.mulVec (kolyvaginCofactorOp A) v₀) =
      (-Matrix.det (A - 1)) • v₀ := by
  rw [Matrix.mulVec_mulVec, (mul_cofactorOp_sub_one A).1,
    smul_one_mulVec_fin_two]

private theorem cramer_first_coord_mul_cyclicDet_mem {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (v₀ x : Fin 2 → R) (I : Ideal R)
    (hdet : Matrix.det (A - 1) ∈ I)
    (hx : ∀ i : Fin 2, Matrix.mulVec (A - 1) x i ∈ I) :
    (x 0 * Matrix.mulVec (kolyvaginCofactorOp A) v₀ 1 -
      x 1 * Matrix.mulVec (kolyvaginCofactorOp A) v₀ 0) * cyclicDet A v₀ ∈ I := by
  set q : Fin 2 → R := Matrix.mulVec (kolyvaginCofactorOp A) v₀
  set z : Fin 2 → R := Matrix.mulVec (A - 1) v₀
  set α₀ : R := x 0 * q 1 - x 1 * q 0
  set α₁ : R := v₀ 0 * x 1 - v₀ 1 * x 0
  have hvec : Matrix.mulVec (A - 1) (cyclicDet A v₀ • x) =
      Matrix.mulVec (A - 1) (α₀ • v₀ + α₁ • q) :=
    congrArg (Matrix.mulVec (A - 1)) (cramer_vec_decomp A v₀ x)
  rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    sub_one_mulVec_cofactorOp] at hvec
  have hz_mem : ∀ j : Fin 2, α₀ * z j ∈ I := fun j ↦ by
    have hj := congrFun hvec j
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hj
    have hlin : α₀ * z j =
        cyclicDet A v₀ * Matrix.mulVec (A - 1) x j +
          (α₁ * v₀ j) * Matrix.det (A - 1) := by
      linear_combination -hj
    rw [hlin]
    exact I.add_mem (I.mul_mem_left (cyclicDet A v₀) (hx j))
      (I.mul_mem_left (α₁ * v₀ j) hdet)
  have hΔz : cyclicDet A v₀ = v₀ 0 * z 1 - v₀ 1 * z 0 := by
    rw [(cyclicDet_cofactorOp_eq A v₀).2, det_pair_apply]
  have hcomb : α₀ * cyclicDet A v₀ =
      v₀ 0 * (α₀ * z 1) - v₀ 1 * (α₀ * z 0) := by
    rw [hΔz]
    ring
  rw [hcomb]
  exact I.sub_mem (I.mul_mem_left (v₀ 0) (hz_mem 1))
    (I.mul_mem_left (v₀ 1) (hz_mem 0))

/-- Universal Cramer square congruence: over any commutative ring $R$ and ideal $I \subseteq R$,
if $\det(A - I_2) \in I$ and $(A - I_2) x \in I^2$, then $\Delta(A, v_0)^2 x$ is congruent
modulo $I$ to $Q(A)\bigl((\Delta(A, v_0)(v_0(0) x(1) - v_0(1) x(0))) v_0\bigr)$
(`\label{esk-ch:thm-cramer-square}`). -/
theorem cramer_sq_cyclic_ker_congr {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (v₀ x : Fin 2 → R) (I : Ideal R)
    (hdet : Matrix.det (A - 1) ∈ I)
    (hx : ∀ i : Fin 2, Matrix.mulVec (A - 1) x i ∈ I) (i : Fin 2) :
    (cyclicDet A v₀) ^ 2 * x i -
      Matrix.mulVec (kolyvaginCofactorOp A)
        ((cyclicDet A v₀ * (v₀ 0 * x 1 - v₀ 1 * x 0)) • v₀) i ∈ I := by
  set q : Fin 2 → R := Matrix.mulVec (kolyvaginCofactorOp A) v₀
  set α₀ : R := x 0 * q 1 - x 1 * q 0
  set α₁ : R := v₀ 0 * x 1 - v₀ 1 * x 0
  have hdecomp : cyclicDet A v₀ * x i = α₀ * v₀ i + α₁ * q i := by
    have hi := congrFun (cramer_vec_decomp A v₀ x) i
    simpa only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] using hi
  have hα₀Δ : α₀ * cyclicDet A v₀ ∈ I :=
    cramer_first_coord_mul_cyclicDet_mem A v₀ x I hdet hx
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have halg : (cyclicDet A v₀) ^ 2 * x i - cyclicDet A v₀ * α₁ * q i =
      v₀ i * (α₀ * cyclicDet A v₀) := by
    linear_combination cyclicDet A v₀ * hdecomp
  rw [halg]
  exact I.mul_mem_left (v₀ i) hα₀Δ

/-! ### Bounded-Exponent Cyclic Kernel Containment over Discrete Valuation Rings -/

/-- Over a discrete valuation ring $(O, \varpi)$, if $\det(v_0, A v_0) \neq 0$, then the
cofactor operator $Q(A) = A - (\mathrm{tr}(A) - 1) I_2$ satisfies the two-sided Cayley-Hamilton
identity and admits a uniform exponent $e$ independent of $M$ such that every modulo-$\varpi^M$
kernel vector $x$ of $A - I_2$ (when $\det(A - I_2) \in (\varpi^M)$) satisfies
$\varpi^e x \equiv Q(A) y \pmod{\varpi^M}$ (`\label{esk-ch:thm-dvr-torsion}`). -/
theorem cofactor_mul_and_cyclic_torsion_lift {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O]
    (A : Matrix (Fin 2) (Fin 2) O) {ϖ : O} (hϖ : Irreducible ϖ)
    (v₀ : Fin 2 → O)
    (hcyc : Matrix.det (Matrix.of ![v₀, Matrix.mulVec A v₀]) ≠ 0) :
    let Q_A : Matrix (Fin 2) (Fin 2) O := A - (Matrix.trace A - 1) • (1 : Matrix (Fin 2) (Fin 2) O)
    (A - 1) * Q_A = (-Matrix.det (A - 1)) • (1 : Matrix (Fin 2) (Fin 2) O) ∧
    Q_A * (A - 1) = (-Matrix.det (A - 1)) • (1 : Matrix (Fin 2) (Fin 2) O) ∧
    ∃ e_op : ℕ, ∀ (M : ℕ) (x : Fin 2 → O),
      Matrix.det (A - 1) ∈ Ideal.span {ϖ ^ M} →
      (∀ i : Fin 2, Matrix.mulVec (A - 1) x i ∈ Ideal.span {ϖ ^ M}) →
      ∃ y : Fin 2 → O, ∀ i : Fin 2,
        ϖ ^ e_op * x i - Matrix.mulVec Q_A y i ∈ Ideal.span {ϖ ^ M} := by
  intro Q_A
  have hQ : Q_A = kolyvaginCofactorOp A := rfl
  have hCH := mul_cofactorOp_sub_one A
  refine ⟨hCH.1, hCH.2, ?_⟩
  have hcyc' : cyclicDet A v₀ ≠ 0 := hcyc
  obtain ⟨e, u, hΔ⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hcyc' hϖ
  refine ⟨2 * e, fun M x hdet hx ↦ ?_⟩
  let α₁ : O := v₀ 0 * x 1 - v₀ 1 * x 0
  let v : O := ((u⁻¹ : Oˣ) : O)
  have hvu : v * (u : O) = 1 := Units.inv_mul u
  refine ⟨(v * ϖ ^ e * α₁) • v₀, fun i ↦ ?_⟩
  have hsq := cramer_sq_cyclic_ker_congr A v₀ x (Ideal.span {ϖ ^ M}) hdet hx i
  have hmul := (Ideal.span {ϖ ^ M}).mul_mem_left (v ^ 2) hsq
  rw [hQ]
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hmul ⊢
  have hcancel : v ^ 2 * ((cyclicDet A v₀) ^ 2 * x i -
      cyclicDet A v₀ * α₁ * Matrix.mulVec (kolyvaginCofactorOp A) v₀ i) =
      ϖ ^ (2 * e) * x i -
        v * ϖ ^ e * α₁ * Matrix.mulVec (kolyvaginCofactorOp A) v₀ i := by
    rw [hΔ, pow_mul']
    linear_combination
      ((v * (u : O) + 1) * ((ϖ ^ e) ^ 2 * x i) -
        v * ϖ ^ e * α₁ * Matrix.mulVec (kolyvaginCofactorOp A) v₀ i) * hvu
  rwa [hcancel] at hmul

/-! ### Ground Evaluation and Sharpness of Valuation and Cyclicity Hypotheses -/

/-- Closed ground evaluation over $\mathbb{Z}$ for the non-scalar matrix
$A = \begin{pmatrix} 3 & 2 \\ 4 & 5 \end{pmatrix}$ and cyclic vector $v_0 = (1, 0)$, verifying
$\det(A - I_2) = 0$, $\Delta(A, v_0) = 4$, and $\Delta(A, v_0)^2 x = Q(A)(-4 v_0)$ on the exact
kernel generator $x = (1, -1)$ (`\label{esk-ch:ex-ground-int}`). -/
theorem cofactorOp_ground_int :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![3, 2], ![4, 5]]
    let v₀ : Fin 2 → ℤ := ![1, 0]
    let x : Fin 2 → ℤ := ![1, -1]
    kolyvaginCofactorOp A = Matrix.of ![![-4, 2], ![4, -2]] ∧
    Matrix.det (A - 1) = 0 ∧
    cyclicDet A v₀ = 4 ∧
    (∀ i : Fin 2, Matrix.mulVec (A - 1) x i = 0) ∧
    (∀ i : Fin 2,
      (4 : ℤ) ^ 2 * x i =
        Matrix.mulVec (kolyvaginCofactorOp A) (![-4, 0]) i) := by
  intro A v₀ x
  have hQ : kolyvaginCofactorOp A = Matrix.of ![![-4, 2], ![4, -2]] := by
    change kolyvaginCofactorOp (Matrix.of ![![3, 2], ![4, 5]]) = _
    rw [kolyvaginCofactorOp_of]
    norm_num
  refine ⟨hQ, ?_, ?_, ?_, ?_⟩
  · simp [A, Matrix.det_fin_two]
  · simp [A, v₀, cyclicDet_apply]
  · intro i
    fin_cases i
    · simp [A, x, mulVec_fin_two_zero]
    · simp [A, x, mulVec_fin_two_one]
  · intro i
    rw [hQ]
    fin_cases i
    · simp [x, mulVec_fin_two_zero]
    · simp [x, mulVec_fin_two_one]

/-- Sharpness of positive torsion exponents: for the unipotent shear
$A = \begin{pmatrix} 1 & 0 \\ \varpi & 1 \end{pmatrix}$, cyclic vector $v_0 = (1, 0)$, and
kernel vector $x = (0, 1)$ over a commutative ring $R$ with irreducible element $\varpi$, one
has $\Delta(A, v_0) = \varpi$, $\det(A - I_2) = 0$, and $(A - I_2) x = 0$, yet $x$ never lies
in $Q(A)(R^2) \bmod \varpi^M$ for $M \ge 1$, so exponent $0$ fails whenever
$\varpi \mid \Delta(A, v_0)$ (`\label{esk-ch:prop-shear-sharp}`). -/
theorem cofactorOp_shear_sharp
    {R : Type*} [CommRing R] {ϖ : R} (hϖ : Irreducible ϖ) :
    let A : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, 0], ![ϖ, 1]]
    let v₀ : Fin 2 → R := ![1, 0]
    let x : Fin 2 → R := ![0, 1]
    cyclicDet A v₀ = ϖ ∧
    kolyvaginCofactorOp A = Matrix.of ![![0, 0], ![ϖ, 0]] ∧
    Matrix.det (A - 1) = 0 ∧
    (∀ i : Fin 2, Matrix.mulVec (A - 1) x i = 0) ∧
    (∀ (M : ℕ), 1 ≤ M → ∀ y : Fin 2 → R,
      x 1 - Matrix.mulVec (kolyvaginCofactorOp A) y 1 ∉ Ideal.span {ϖ ^ M}) := by
  intro A v₀ x
  have hQ : kolyvaginCofactorOp A = Matrix.of ![![0, 0], ![ϖ, 0]] := by
    simpa [A] using kolyvaginCofactorOp_of (1 : R) 0 ϖ 1
  refine ⟨?_, hQ, ?_, ?_, ?_⟩
  · simp [A, v₀, cyclicDet_apply]
  · simp [A, Matrix.det_fin_two]
  · intro i
    fin_cases i
    · simp [A, x, mulVec_fin_two_zero]
    · simp [A, x, mulVec_fin_two_one]
  · intro M hM y hmem
    have hval : x 1 - Matrix.mulVec (Matrix.of ![![0, 0], ![ϖ, 0]]) y 1 =
        1 - ϖ * y 0 := by
      simp [x, mulVec_fin_two_one]
    rw [hQ, hval, Ideal.mem_span_singleton] at hmem
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hM
    have hdvd : ϖ ∣ 1 - ϖ * y 0 := by
      refine dvd_trans ?_ hmem
      rw [hk, pow_add, pow_one]
      exact dvd_mul_right ϖ (ϖ ^ k)
    obtain ⟨c, hc⟩ := hdvd
    have hone : ϖ * (y 0 + c) = 1 := by
      linear_combination -hc
    have hunit : IsUnit ϖ :=
      ⟨⟨ϖ, y 0 + c, hone, by rw [mul_comm, hone]⟩, rfl⟩
    exact hϖ.not_isUnit hunit

/-- Sharpness of the cyclic determinant hypothesis: for $A = I_2$ and $v_0 = (1, 0)$ over an
integral domain $R$ with irreducible element $\varpi$, one has $\Delta(A, v_0) = 0$,
$Q(A) = 0$, $\det(A - I_2) = 0$, and $(A - I_2) v_0 = 0$, yet for every exponent
$e \in \mathbb{N}$ the congruence $\varpi^e v_0 \equiv Q(A) y \pmod{\varpi^{e+1}}$ admits no
solution $y \in R^2$ (`\label{esk-ch:prop-scalar-sharp}`). -/
theorem cofactorOp_scalar_one_sharp
    {R : Type*} [CommRing R] [IsDomain R] {ϖ : R} (hϖ : Irreducible ϖ) :
    let A : Matrix (Fin 2) (Fin 2) R := 1
    let v₀ : Fin 2 → R := ![1, 0]
    cyclicDet A v₀ = 0 ∧
    kolyvaginCofactorOp A = 0 ∧
    Matrix.det (A - 1) = 0 ∧
    (∀ i : Fin 2, Matrix.mulVec (A - 1) v₀ i = 0) ∧
    (∀ (e : ℕ) (y : Fin 2 → R),
      ϖ ^ e * v₀ 0 - Matrix.mulVec (kolyvaginCofactorOp A) y 0 ∉
        Ideal.span {ϖ ^ (e + 1)}) := by
  intro A v₀
  have hQ : kolyvaginCofactorOp A = 0 := by
    rw [cofactorOp_eq_neg_adjugate]
    have hsub : A - 1 = 0 := sub_self (1 : Matrix (Fin 2) (Fin 2) R)
    rw [hsub, Matrix.adjugate_fin_two]
    ext i j
    fin_cases i
    · fin_cases j
      · simp
      · simp
    · fin_cases j
      · simp
      · simp
  refine ⟨?_, hQ, ?_, ?_, ?_⟩
  · simp [A, v₀, cyclicDet_apply]
  · simp [A]
  · intro i
    simp [A]
  · intro e y hmem
    have hval : ϖ ^ e * v₀ 0 - Matrix.mulVec (kolyvaginCofactorOp A) y 0 =
        ϖ ^ e := by
      simp [hQ, v₀]
    rw [hval, Ideal.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hpow_ne : ϖ ^ e ≠ 0 := pow_ne_zero e hϖ.ne_zero
    have heq : ϖ ^ e * (ϖ * c) = ϖ ^ e * 1 := by
      rw [mul_one, ← mul_assoc, ← pow_succ, ← hc]
    have hone : ϖ * c = 1 := mul_left_cancel₀ hpow_ne heq
    have hunit : IsUnit ϖ := ⟨⟨ϖ, c, hone, by rw [mul_comm, hone]⟩, rfl⟩
    exact hϖ.not_isUnit hunit

end PaperLib.NumberTheory.EulerSystems.Kato.CayleyHamiltonTorsion

end
