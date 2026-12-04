/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-$4$ Spinor Euler Factors for Unramified $\mathrm{GSp}_4$ Representations

Textbook foundations of local degree-$4$ spinor Euler factors
$L_p(s, \pi, \mathrm{spin}) = \det(I_4 - p^{-s} A_p)^{-1}$ attached to unramified
$\mathrm{GSp}_4$ Satake quadruples $(\alpha_0, \alpha_1, \alpha_2, \alpha_3)$ satisfying
$\alpha_0 \alpha_3 = \alpha_1 \alpha_2 = \mu$: symplectic matrix realization and $W(C_2)$
Weyl-group action, matrix and polynomial spinor Euler factors with reciprocal quadratic
factorization, explicit relations to the spherical Hecke eigenvalues $\lambda_p = T(p)$,
$\lambda_{1,p^2} = T_1(p^2)$, and $\lambda_{p^2} = T(p^2)$ in both unitary and classical
Andrianov weight-$k$ normalizations, universal and weight-shifted palindromic symmetry
$P_p(X) = q^{2k-6} X^4 P_p(q^{3-k} X^{-1})$, exact real-Hecke Ramanujan root-modulus
criteria, and exact Euler-factor factorizations for Saito--Kurokawa, Yoshida, and Siegel
Eisenstein lifts, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `GSp4Satake`: unramified $\mathrm{GSp}_4$ Satake quadruple $(\alpha_0, \alpha_1, \alpha_2,
  \alpha_3)$ of units satisfying $\alpha_0 \alpha_3 = \alpha_1 \alpha_2$, with similitude
  `GSp4Satake.similitude`, diagonal matrix `GSp4Satake.diagMat`, $W(C_2)$ reflections
  `GSp4Satake.weylS1` and `GSp4Satake.weylS2`, contragredient `GSp4Satake.dual`, twist
  `GSp4Satake.twist`, and Adams power `GSp4Satake.pow`.
* `spinorEulerPolynomial`, `spinorEulerEval`, `spinorLocalEuler`: degree-$4$ spinor Euler
  polynomial $\prod_{i=0}^3 (1 - \alpha_i X)$, matrix determinant $\det(I_4 - X A_p)$, and
  local spinor Euler factor $L_q(s, A, \mathrm{spin}) = \det(I_4 - q^{-s} A)^{-1}$.
* `spinorHeckeTpUnitary`, `spinorHeckeT1p2Unitary`, `spinorHeckeTp`, `spinorHeckeT1p2`,
  `spinorHeckeTp2`: spherical Hecke eigenvalues for $T(p)$, $T_1(p^2)$, and $T(p^2)$.
* `IsRamanujanSatake`: temperedness predicate $|\alpha_i| = r$ ($i \in \{0, 1, 2, 3\}$).
* `spinorSaitoKurokawaUnitary`, `spinorSaitoKurokawaWeight`, `spinorYoshida`,
  `spinorEisensteinWeight`: canonical endoscopic and Eisenstein Satake families.

## Main results

* `GSp4Satake.diagMat_symplectic`, `GSp4Satake.det_diagMat`,
  `GSp4Satake.weyl_coxeter_relations`.
* `spinorEulerEval_eq_prod`, `spinorEulerEval_eq_eval_polynomial`, `spinorEulerEval_expand`,
  `spinorEulerEval_quad_factor`, `spinorLocalEuler_differentiableAt`.
* `spinorEulerEval_eq_of_unitaryHecke`, `spinorEulerEval_eq_of_classicalHecke`,
  `classical_unitary_hecke_bridge`.
* `spinorEulerEval_palindromic`, `spinorEulerEval_palindromic_weight_shift`,
  `spinorEulerEval_palindromic_classical_weight`, `spinorLocalEuler_functional_reflect`.
* `isRamanujanSatake_iff_poly_root_norm`, `isRamanujanSatake_iff_real_hecke_criteria`.
* `spinorLocalEuler_saitoKurokawaUnitary`, `spinorLocalEuler_saitoKurokawaWeight`,
  `not_isRamanujanSatake_saitoKurokawaUnitary`, `spinorLocalEuler_yoshida`,
  `isRamanujanSatake_yoshida_iff`, `spinorLocalEuler_eisensteinWeight`.

## References

* A. N. Andrianov, *Euler products corresponding to Siegel modular forms of genus $2$*,
  Russian Math. Surveys **29** (1974), 45--116, doi:10.1070/rm1974v029n03abeh001285.
* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren Math. Wiss. **286**,
  Springer, Berlin, 1987, doi:10.1007/978-3-642-70341-6.
* B. Roberts and R. Schmidt, *Local Newforms for $\mathrm{GSp}(4)$*, Lecture Notes in Math.
  **1918**, Springer, Berlin, 2007, doi:10.1007/978-3-540-73324-9.
* R. Weissauer, *Endoscopy for $\mathrm{GSp}(4)$ and the Cohomology of Siegel Modular
  Threefolds*, Lecture Notes in Math. **1968**, Springer, Berlin, 2009,
  doi:10.1007/978-3-540-89306-6.
* J. H. Bruinier, G. van der Geer, G. Harder, and D. Zagier, *The 1-2-3 of Modular Forms*,
  Universitext, Springer, Berlin, 2008, doi:10.1007/978-3-540-74119-0.
* I. I. Piatetski-Shapiro, *On the Saito--Kurokawa lifting*, Invent. Math. **71** (1983),
  309--338, doi:10.1007/bf01389101.
* B. Roberts, *Global $L$-packets for $\mathrm{GSp}(2)$ and theta lifts*, Doc. Math. **6**
  (2001), 247--314, doi:10.4171/dm/104.
-/

public section

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

open scoped Matrix

/-! ### 1. Unramified $\mathrm{GSp}_4$ Satake Quadruples and Symplectic Matrix Realization -/

section GSp4SatakeSection

/-- An unramified Satake quadruple $(\alpha_0, \alpha_1, \alpha_2, \alpha_3)$ for $\mathrm{GSp}_4$
over a commutative ring $R$, consisting of four units satisfying $\alpha_0 \alpha_3 =
\alpha_1 \alpha_2$. -/
@[ext]
structure GSp4Satake (R : Type*) [CommRing R] where
  /-- First spinor Satake parameter $\alpha_0$. -/
  a0 : Rˣ
  /-- Second spinor Satake parameter $\alpha_1$. -/
  a1 : Rˣ
  /-- Third spinor Satake parameter $\alpha_2$. -/
  a2 : Rˣ
  /-- Fourth spinor Satake parameter $\alpha_3$. -/
  a3 : Rˣ
  /-- Symplectic pairing relation $\alpha_0 \alpha_3 = \alpha_1 \alpha_2$. -/
  symp_pair : a0 * a3 = a1 * a2

namespace GSp4Satake

/-- Anti-diagonal symplectic form $J_{\mathrm{spin}}$ on $R^4$ pairing $0 \leftrightarrow 3$ and
$1 \leftrightarrow 2$. -/
def sympForm (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 3 then 1
    else if i = 1 ∧ j = 2 then 1
    else if i = 2 ∧ j = 1 then -1
    else if i = 3 ∧ j = 0 then -1
    else 0

variable {R : Type*} [CommRing R]

/-- Canonical trivial Satake quadruple $(1, 1, 1, 1)$ over any commutative ring. -/
instance instInhabited : Inhabited (GSp4Satake R) :=
  ⟨⟨1, 1, 1, 1, by simp⟩⟩

/-- The symplectic similitude (central character eigenvalue) $\mu = \alpha_0 \alpha_3$. -/
def similitude (A : GSp4Satake R) : Rˣ :=
  A.a0 * A.a3

/-- Outer and inner symplectic pairings: $\alpha_0 \alpha_3 = \mu$ and $\alpha_1 \alpha_2 = \mu$.
-/
theorem symp_pair_similitude (A : GSp4Satake R) :
    A.a0 * A.a3 = A.similitude ∧ A.a1 * A.a2 = A.similitude :=
  ⟨by rfl, A.symp_pair.symm⟩

/-- Coerced symplectic pairings in $R$: $\alpha_0 \alpha_3 = \mu$ and $\alpha_1 \alpha_2 = \mu$. -/
theorem symp_pair_val (A : GSp4Satake R) :
    (A.a0 : R) * (A.a3 : R) = (A.similitude : R) ∧
      (A.a1 : R) * (A.a2 : R) = (A.similitude : R) :=
  ⟨congrArg Units.val A.symp_pair_similitude.1, congrArg Units.val A.symp_pair_similitude.2⟩

/-- The $i$-th unit spinor parameter indexed by `Fin 4`. -/
def unitRoot (A : GSp4Satake R) : Fin 4 → Rˣ
  | 0 => A.a0
  | 1 => A.a1
  | 2 => A.a2
  | 3 => A.a3

/-- The $i$-th spinor Satake eigenvalue $\alpha_i \in R$ indexed by `Fin 4`. -/
def root (A : GSp4Satake R) (i : Fin 4) : R :=
  (A.unitRoot i : R)

/-- Value of `root` at `0`. -/
@[simp] theorem root_zero (A : GSp4Satake R) : A.root 0 = (A.a0 : R) := by rfl

/-- Value of `root` at `1`. -/
@[simp] theorem root_one (A : GSp4Satake R) : A.root 1 = (A.a1 : R) := by rfl

/-- Value of `root` at `2`. -/
@[simp] theorem root_two (A : GSp4Satake R) : A.root 2 = (A.a2 : R) := by rfl

/-- Value of `root` at `3`. -/
@[simp] theorem root_three (A : GSp4Satake R) : A.root 3 = (A.a3 : R) := by rfl

/-- Every spinor Satake parameter is nonzero in a nontrivial ring. -/
theorem root_ne_zero [Nontrivial R] (A : GSp4Satake R) (i : Fin 4) : A.root i ≠ 0 :=
  (A.unitRoot i).ne_zero

/-- Opposite spinor roots multiply to the similitude: $\alpha_i \alpha_{3 - i} = \mu$. -/
theorem root_mul_rev (A : GSp4Satake R) (i : Fin 4) :
    A.root i * A.root i.rev = (A.similitude : R) := by
  fin_cases i
  · exact A.symp_pair_val.1
  · exact A.symp_pair_val.2
  · rw [mul_comm]; exact A.symp_pair_val.2
  · rw [mul_comm]; exact A.symp_pair_val.1

/-- The product of all four spinor parameters equals $\mu^2$. -/
theorem prod_roots (A : GSp4Satake R) :
    ∏ i : Fin 4, A.root i = (A.similitude : R) ^ 2 := by
  rw [Fin.prod_univ_four, root_zero, root_one, root_two, root_three]
  calc
    (A.a0 : R) * (A.a1 : R) * (A.a2 : R) * (A.a3 : R)
        = ((A.a0 : R) * (A.a3 : R)) * ((A.a1 : R) * (A.a2 : R)) := by ring
    _ = (A.similitude : R) ^ 2 := by rw [A.symp_pair_val.1, A.symp_pair_val.2, sq]

/-- Construct a Satake quadruple from an Andrianov--Satake triple $(c_0, c_1, c_2)$ via
$(c_0, c_0 c_1, c_0 c_2, c_0 c_1 c_2)$. -/
def ofTriple (c0 c1 c2 : Rˣ) : GSp4Satake R where
  a0 := c0
  a1 := c0 * c1
  a2 := c0 * c2
  a3 := c0 * c1 * c2
  symp_pair := by apply Units.ext; simp only [Units.val_mul]; ring

/-- First standard ratio $\gamma_1 = \alpha_1 \alpha_0^{-1} \in R^\times$. -/
def ratio1 (A : GSp4Satake R) : Rˣ :=
  A.a1 * A.a0⁻¹

/-- Second standard ratio $\gamma_2 = \alpha_2 \alpha_0^{-1} \in R^\times$. -/
def ratio2 (A : GSp4Satake R) : Rˣ :=
  A.a2 * A.a0⁻¹

/-- Recovery of $\alpha_1, \alpha_2, \alpha_3$ from $\alpha_0$ and the standard ratios
$\gamma_1 = \alpha_1 \alpha_0^{-1}$, $\gamma_2 = \alpha_2 \alpha_0^{-1}$. -/
theorem ratio_laws (A : GSp4Satake R) :
    A.ratio1 = A.a1 * A.a0⁻¹ ∧ A.ratio2 = A.a2 * A.a0⁻¹ ∧
      (A.a0 : R) * (A.ratio1 : R) = (A.a1 : R) ∧
      (A.a0 : R) * (A.ratio2 : R) = (A.a2 : R) ∧
      A.a3 = A.a0 * A.ratio1 * A.ratio2 := by
  have h1 : A.a0 * A.ratio1 = A.a1 := by
    rw [ratio1, mul_comm A.a1, ← mul_assoc, mul_inv_cancel, one_mul]
  have h2 : A.a0 * A.ratio2 = A.a2 := by
    rw [ratio2, mul_comm A.a2, ← mul_assoc, mul_inv_cancel, one_mul]
  have h3 : A.a3 = A.a0 * A.ratio1 * A.ratio2 := by
    have h : A.a0 * (A.a0 * A.ratio1 * A.ratio2) = A.a0 * A.a3 := by
      rw [ratio1, ratio2, A.symp_pair]
      calc
        A.a0 * (A.a0 * (A.a1 * A.a0⁻¹) * (A.a2 * A.a0⁻¹))
            = (A.a0 * A.a0⁻¹) * (A.a0 * A.a0⁻¹) * (A.a1 * A.a2) := by ac_rfl
        _ = A.a1 * A.a2 := by simp
    exact (mul_left_cancel h).symm
  exact ⟨by rfl, by rfl, congrArg Units.val h1, congrArg Units.val h2, h3⟩

/-- Bijection between $\mathrm{GSp}_4$ Satake quadruples and triples $(c_0, c_1, c_2) \in
(R^\times)^3$. -/
def equivTriple : GSp4Satake R ≃ Rˣ × Rˣ × Rˣ where
  toFun A := (A.a0, A.ratio1, A.ratio2)
  invFun t := ofTriple t.1 t.2.1 t.2.2
  left_inv A := by
    ext : 1
    · rfl
    · simp [ofTriple, ratio1]
    · simp [ofTriple, ratio2]
    · exact A.ratio_laws.2.2.2.2.symm
  right_inv t := by
    rcases t with ⟨c0, c1, c2⟩
    refine Prod.ext rfl (Prod.ext (by simp [ofTriple, ratio1]) (by simp [ofTriple, ratio2]))

/-- Contragredient Satake quadruple $A^\vee = (\alpha_0^{-1}, \alpha_1^{-1}, \alpha_2^{-1},
\alpha_3^{-1})$. -/
def dual (A : GSp4Satake R) : GSp4Satake R where
  a0 := A.a0⁻¹
  a1 := A.a1⁻¹
  a2 := A.a2⁻¹
  a3 := A.a3⁻¹
  symp_pair := by rw [← mul_inv, ← mul_inv, A.symp_pair]

/-- Contragredient involution, similitude inversion, ratio inversion, and root-duality laws. -/
theorem dual_laws (A : GSp4Satake R) :
    A.dual.dual = A ∧ A.dual.similitude = A.similitude⁻¹ ∧
      A.dual.ratio1 = A.ratio1⁻¹ ∧ A.dual.ratio2 = A.ratio2⁻¹ ∧
      ∀ i : Fin 4, A.root i * A.dual.root i = 1 := by
  refine ⟨by ext <;> simp [dual], ?_, ?_, ?_, fun i ↦ ?_⟩
  · rw [similitude, similitude, dual, ← mul_inv]
  · simp only [dual, ratio1, mul_inv, inv_inv]
  · simp only [dual, ratio2, mul_inv, inv_inv]
  · fin_cases i <;> simp [root, unitRoot, dual]

/-- Character twist scaling every spinor parameter by $c \in R^\times$. -/
def twist (A : GSp4Satake R) (c : Rˣ) : GSp4Satake R where
  a0 := c * A.a0
  a1 := c * A.a1
  a2 := c * A.a2
  a3 := c * A.a3
  symp_pair := by
    calc
      c * A.a0 * (c * A.a3) = c * c * (A.a0 * A.a3) := by ac_rfl
      _ = c * c * (A.a1 * A.a2) := by rw [A.symp_pair]
      _ = c * A.a1 * (c * A.a2) := by ac_rfl

/-- Spinor roots of a character twist scale by $c$. -/
@[simp]
theorem twist_root (A : GSp4Satake R) (c : Rˣ) (i : Fin 4) :
    (A.twist c).root i = (c : R) * A.root i := by
  fin_cases i <;> rfl

/-- Twisting by $c$ scales the similitude by $c^2$ and preserves the standard ratios
$\gamma_1, \gamma_2$. -/
theorem twist_similitude_and_ratios (A : GSp4Satake R) (c : Rˣ) :
    (A.twist c).similitude = c ^ 2 * A.similitude ∧
      (A.twist c).ratio1 = A.ratio1 ∧ (A.twist c).ratio2 = A.ratio2 := by
  refine ⟨?_, ?_, ?_⟩
  · apply Units.ext
    simp only [similitude, twist, Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  · simp only [twist, ratio1, mul_inv]
    rw [mul_mul_mul_comm, mul_inv_cancel, one_mul]
  · simp only [twist, ratio2, mul_inv]
    rw [mul_mul_mul_comm, mul_inv_cancel, one_mul]

/-- Adams $m$-th power $A^m = (\alpha_0^m, \alpha_1^m, \alpha_2^m, \alpha_3^m)$. -/
def pow (A : GSp4Satake R) (m : ℕ) : GSp4Satake R where
  a0 := A.a0 ^ m
  a1 := A.a1 ^ m
  a2 := A.a2 ^ m
  a3 := A.a3 ^ m
  symp_pair := by rw [← mul_pow, ← mul_pow, A.symp_pair]

/-- Roots and similitude of the $m$-th Adams power are $\alpha_i^m$ and $\mu^m$. -/
theorem pow_root_and_similitude (A : GSp4Satake R) (m : ℕ) :
    (∀ i : Fin 4, (A.pow m).root i = (A.root i) ^ m) ∧
      (A.pow m).similitude = A.similitude ^ m := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [root, unitRoot, pow]
  · rw [similitude, similitude, pow, mul_pow]

/-- Diagonal spinor matrix $A_{\mathrm{spin}} = \mathrm{diag}(\alpha_0, \alpha_1, \alpha_2,
\alpha_3) \in M_4(R)$. -/
def diagMat (A : GSp4Satake R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.diagonal A.root

/-- Skew-symmetry $J_{\mathrm{spin}}^T = -J_{\mathrm{spin}}$ and square identity
$J_{\mathrm{spin}}^2 = -I_4$. -/
theorem sympForm_transpose_and_sq :
    (sympForm R)ᵀ = -sympForm R ∧
      sympForm R * sympForm R = -(1 : Matrix (Fin 4) (Fin 4) R) := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [sympForm]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [sympForm, Matrix.mul_apply]

/-- Symplectic similitude matrix identity $A_{\mathrm{spin}}^T J_{\mathrm{spin}} A_{\mathrm{spin}}
= \mu J_{\mathrm{spin}}$. -/
theorem diagMat_symplectic (A : GSp4Satake R) :
    A.diagMatᵀ * sympForm R * A.diagMat = (A.similitude : R) • sympForm R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [diagMat, sympForm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, Matrix.of_apply, Fin.sum_univ_four, smul_eq_mul] <;>
    simp [A.symp_pair_val.1, A.symp_pair_val.2, mul_comm]

/-- Determinant of the diagonal spinor matrix equals $\mu^2$. -/
theorem det_diagMat (A : GSp4Satake R) :
    Matrix.det A.diagMat = (A.similitude : R) ^ 2 := by
  rw [diagMat, Matrix.det_diagonal, A.prod_roots]

/-- First elementary symmetric invariant $e_1(A) = \alpha_0 + \alpha_1 + \alpha_2 + \alpha_3$. -/
def elemSym1 (A : GSp4Satake R) : R :=
  (A.a0 : R) + (A.a1 : R) + (A.a2 : R) + (A.a3 : R)

/-- Second elementary symmetric invariant $e_2(A) = \sum_{i < j} \alpha_i \alpha_j$. -/
def elemSym2 (A : GSp4Satake R) : R :=
  (A.a0 : R) * (A.a1 : R) + (A.a0 : R) * (A.a2 : R) + (A.a0 : R) * (A.a3 : R) +
    (A.a1 : R) * (A.a2 : R) + (A.a1 : R) * (A.a3 : R) + (A.a2 : R) * (A.a3 : R)

/-- Explicit formulas for $e_1(A)$ and $e_2(A)$ in terms of the four spinor roots. -/
theorem elemSym1_and_elemSym2_eq (A : GSp4Satake R) :
    A.elemSym1 = (A.a0 : R) + (A.a1 : R) + (A.a2 : R) + (A.a3 : R) ∧
      A.elemSym2 = (A.a0 : R) * (A.a1 : R) + (A.a0 : R) * (A.a2 : R) +
        (A.a0 : R) * (A.a3 : R) + (A.a1 : R) * (A.a2 : R) +
        (A.a1 : R) * (A.a3 : R) + (A.a2 : R) * (A.a3 : R) :=
  ⟨by rfl, by rfl⟩

/-- Trace of the diagonal spinor matrix equals $e_1(A)$. -/
theorem trace_diagMat (A : GSp4Satake R) :
    Matrix.trace A.diagMat = A.elemSym1 := by
  rw [diagMat, Matrix.trace_diagonal, Fin.sum_univ_four]; rfl

/-- Symplectic pairing identity $e_2(A) = 2\mu + (\alpha_0 + \alpha_3)(\alpha_1 + \alpha_2)$. -/
theorem elemSym2_eq_two_sim_add_prod (A : GSp4Satake R) :
    A.elemSym2 = 2 * (A.similitude : R) +
      ((A.a0 : R) + (A.a3 : R)) * ((A.a1 : R) + (A.a2 : R)) := by
  rw [elemSym2]
  linear_combination A.symp_pair_val.1 + A.symp_pair_val.2

/-- Scaling of $e_1$ and $e_2$ under a character twist by $c$. -/
theorem twist_elemSym (A : GSp4Satake R) (c : Rˣ) :
    (A.twist c).elemSym1 = (c : R) * A.elemSym1 ∧
      (A.twist c).elemSym2 = (c : R) ^ 2 * A.elemSym2 := by
  constructor <;> (simp only [twist, elemSym1, elemSym2, Units.val_mul]; ring)

/-- Short-root Weyl reflection $s_1 \in W(C_2)$ swapping $\alpha_1 \leftrightarrow \alpha_2$. -/
def weylS1 (A : GSp4Satake R) : GSp4Satake R where
  a0 := A.a0
  a1 := A.a2
  a2 := A.a1
  a3 := A.a3
  symp_pair := by rw [mul_comm A.a2, A.symp_pair]

/-- Long-root Weyl reflection $s_2 \in W(C_2)$ acting by
$(\alpha_0, \alpha_1, \alpha_2, \alpha_3) \mapsto (\alpha_2, \alpha_3, \alpha_0, \alpha_1)$. -/
def weylS2 (A : GSp4Satake R) : GSp4Satake R where
  a0 := A.a2
  a1 := A.a3
  a2 := A.a0
  a3 := A.a1
  symp_pair := by rw [mul_comm A.a2, mul_comm A.a3, A.symp_pair]

/-- Coxeter relations $s_1^2 = 1$, $s_2^2 = 1$, and $(s_1 s_2)^4 = 1$ in $W(C_2) \cong D_4$. -/
theorem weyl_coxeter_relations (A : GSp4Satake R) :
    A.weylS1.weylS1 = A ∧ A.weylS2.weylS2 = A ∧
      ((((A.weylS2.weylS1).weylS2.weylS1).weylS2.weylS1).weylS2.weylS1) = A :=
  ⟨by ext <;> rfl, by ext <;> rfl, by ext <;> rfl⟩

/-- $W(C_2)$-invariance of the similitude and elementary symmetric invariants $e_1, e_2$. -/
theorem weyl_invariants (A : GSp4Satake R) :
    (A.weylS1.similitude = A.similitude ∧ A.weylS1.elemSym1 = A.elemSym1 ∧
        A.weylS1.elemSym2 = A.elemSym2) ∧
      (A.weylS2.similitude = A.similitude ∧ A.weylS2.elemSym1 = A.elemSym1 ∧
        A.weylS2.elemSym2 = A.elemSym2) := by
  refine ⟨⟨by rfl, by simp only [weylS1, elemSym1]; ring, by simp only [weylS1, elemSym2]; ring⟩,
    ⟨?_, by simp only [weylS2, elemSym1]; ring, by simp only [weylS2, elemSym2]; ring⟩⟩
  rw [similitude, weylS2, mul_comm, A.symp_pair_similitude.2]

/-- Effect of $s_1$ and $s_2$ on the standard ratios:
$s_1(\gamma_1, \gamma_2) = (\gamma_2, \gamma_1)$ and
$s_2(\gamma_1, \gamma_2) = (\gamma_1, \gamma_2^{-1})$. -/
theorem weyl_ratios (A : GSp4Satake R) :
    (A.weylS1.ratio1 = A.ratio2 ∧ A.weylS1.ratio2 = A.ratio1) ∧
      (A.weylS2.ratio1 = A.ratio1 ∧ A.weylS2.ratio2 = A.ratio2⁻¹) := by
  refine ⟨⟨by rfl, by rfl⟩, ⟨?_, ?_⟩⟩
  · have h : A.a0 * A.a2 * A.weylS2.ratio1 = A.a0 * A.a2 * A.ratio1 := by
      simp only [weylS2, ratio1]
      calc
        A.a0 * A.a2 * (A.a3 * A.a2⁻¹) = (A.a2 * A.a2⁻¹) * (A.a0 * A.a3) := by ac_rfl
        _ = A.a1 * A.a2 := by rw [mul_inv_cancel, one_mul, A.symp_pair]
        _ = (A.a0 * A.a0⁻¹) * (A.a1 * A.a2) := by rw [mul_inv_cancel, one_mul]
        _ = A.a0 * A.a2 * (A.a1 * A.a0⁻¹) := by ac_rfl
    exact mul_left_cancel h
  · simp only [weylS2, ratio2, mul_inv, inv_inv, mul_comm]

end GSp4Satake

end GSp4SatakeSection

/-! ### 2. Degree-$4$ Spinor Euler Polynomial and Local Spinor $L$-Factor -/

section SpinorEulerPolySection

variable {R : Type*} [CommRing R]

/-- Degree-$4$ spinor Euler polynomial $\prod_{i=0}^3 (1 - \alpha_i X) \in R[X]$. -/
noncomputable def spinorEulerPolynomial (A : GSp4Satake R) : Polynomial R :=
  ∏ i : Fin 4, (1 - Polynomial.C (A.root i) * Polynomial.X)

/-- Matrix determinant evaluation $\det(I_4 - X A_{\mathrm{spin}}) \in R$. -/
def spinorEulerEval (A : GSp4Satake R) (X : R) : R :=
  Matrix.det ((1 : Matrix (Fin 4) (Fin 4) R) - X • A.diagMat)

/-- Factorization $\det(I_4 - X A_{\mathrm{spin}}) = \prod_{i=0}^3 (1 - \alpha_i X)$. -/
theorem spinorEulerEval_eq_prod (A : GSp4Satake R) (X : R) :
    spinorEulerEval A X = ∏ i : Fin 4, (1 - A.root i * X) := by
  have hdiag : (1 : Matrix (Fin 4) (Fin 4) R) - X • A.diagMat =
      Matrix.diagonal (fun i : Fin 4 ↦ 1 - A.root i * X) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [GSp4Satake.diagMat, mul_comm]
    · simp [GSp4Satake.diagMat, hij]
  rw [spinorEulerEval, hdiag, Matrix.det_diagonal]

/-- Agreement between the matrix determinant evaluation and polynomial evaluation. -/
theorem spinorEulerEval_eq_eval_polynomial (A : GSp4Satake R) (X : R) :
    spinorEulerEval A X = (spinorEulerPolynomial A).eval X := by
  rw [spinorEulerEval_eq_prod, spinorEulerPolynomial, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- Constant normalization $\det(I_4 - 0 \cdot A_{\mathrm{spin}}) = 1$. -/
@[simp]
theorem spinorEulerEval_zero (A : GSp4Satake R) :
    spinorEulerEval A 0 = 1 := by
  simp [spinorEulerEval_eq_prod]

/-- Explicit symplectic expansion of the spinor Euler polynomial in $R[X]$:
$P_A(X) = 1 - e_1 X + e_2 X^2 - \mu e_1 X^3 + \mu^2 X^4$. -/
theorem spinorEulerPolynomial_expand (A : GSp4Satake R) :
    spinorEulerPolynomial A =
      1 - Polynomial.C A.elemSym1 * Polynomial.X +
        Polynomial.C A.elemSym2 * Polynomial.X ^ 2 -
        Polynomial.C ((A.similitude : R) * A.elemSym1) * Polynomial.X ^ 3 +
        Polynomial.C ((A.similitude : R) ^ 2) * Polynomial.X ^ 4 := by
  obtain ⟨h03, h12⟩ := A.symp_pair_val
  have h3 : (A.similitude : R) * A.elemSym1 =
      (A.a0 : R) * (A.a1 : R) * (A.a2 : R) + (A.a0 : R) * (A.a1 : R) * (A.a3 : R) +
        (A.a0 : R) * (A.a2 : R) * (A.a3 : R) + (A.a1 : R) * (A.a2 : R) * (A.a3 : R) := by
    rw [GSp4Satake.elemSym1]
    linear_combination -(((A.a0 : R) + (A.a3 : R)) * h12 + ((A.a1 : R) + (A.a2 : R)) * h03)
  have h4 : (A.similitude : R) ^ 2 = (A.a0 : R) * (A.a1 : R) * (A.a2 : R) * (A.a3 : R) := by
    linear_combination -(((A.a1 : R) * (A.a2 : R)) * h03 + (A.similitude : R) * h12)
  rw [spinorEulerPolynomial, Fin.prod_univ_four, A.root_zero, A.root_one, A.root_two,
    A.root_three, h3, h4]
  simp only [GSp4Satake.elemSym1, GSp4Satake.elemSym2, map_add, map_mul]
  ring

/-- Explicit symplectic expansion of $\det(I_4 - X A_{\mathrm{spin}})$ at any scalar $X \in R$. -/
theorem spinorEulerEval_expand (A : GSp4Satake R) (X : R) :
    spinorEulerEval A X =
      1 - A.elemSym1 * X + A.elemSym2 * X ^ 2 -
        (A.similitude : R) * A.elemSym1 * X ^ 3 + (A.similitude : R) ^ 2 * X ^ 4 := by
  rw [spinorEulerEval_eq_eval_polynomial, spinorEulerPolynomial_expand]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]

/-- Reciprocal quadratic factorization of the degree-$4$ spinor Euler polynomial:
$P_A(X) = (1 - (\alpha_0 + \alpha_3) X + \mu X^2)(1 - (\alpha_1 + \alpha_2) X + \mu X^2)$. -/
theorem spinorEulerEval_quad_factor (A : GSp4Satake R) (X : R) :
    spinorEulerEval A X =
      (1 - ((A.a0 : R) + (A.a3 : R)) * X + (A.similitude : R) * X ^ 2) *
        (1 - ((A.a1 : R) + (A.a2 : R)) * X + (A.similitude : R) * X ^ 2) := by
  rw [spinorEulerEval_eq_prod, Fin.prod_univ_four, A.root_zero, A.root_one, A.root_two,
    A.root_three]
  calc
    (1 - (A.a0 : R) * X) * (1 - (A.a1 : R) * X) *
        (1 - (A.a2 : R) * X) * (1 - (A.a3 : R) * X)
        = (1 - ((A.a0 : R) + (A.a3 : R)) * X + (A.a0 : R) * (A.a3 : R) * X ^ 2) *
            (1 - ((A.a1 : R) + (A.a2 : R)) * X + (A.a1 : R) * (A.a2 : R) * X ^ 2) := by ring
    _ = (1 - ((A.a0 : R) + (A.a3 : R)) * X + (A.similitude : R) * X ^ 2) *
          (1 - ((A.a1 : R) + (A.a2 : R)) * X + (A.similitude : R) * X ^ 2) := by
        rw [A.symp_pair_val.1, A.symp_pair_val.2]

/-- Coefficients of `spinorEulerPolynomial A` at degrees $0, 1, 2, 3, 4$ and vanishing above $4$. -/
theorem coeff_spinorEulerPolynomial (A : GSp4Satake R) :
    (spinorEulerPolynomial A).coeff 0 = 1 ∧
      (spinorEulerPolynomial A).coeff 1 = -A.elemSym1 ∧
      (spinorEulerPolynomial A).coeff 2 = A.elemSym2 ∧
      (spinorEulerPolynomial A).coeff 3 = -(A.similitude : R) * A.elemSym1 ∧
      (spinorEulerPolynomial A).coeff 4 = (A.similitude : R) ^ 2 ∧
      ∀ n, 4 < n → (spinorEulerPolynomial A).coeff n = 0 := by
  have hcoeff : ∀ n : ℕ, (spinorEulerPolynomial A).coeff n =
      (if n = 0 then 1 else 0) - A.elemSym1 * (if 1 = n then 1 else 0) +
        A.elemSym2 * (if n = 2 then 1 else 0) -
        (A.similitude : R) * A.elemSym1 * (if n = 3 then 1 else 0) +
        (A.similitude : R) ^ 2 * (if n = 4 then 1 else 0) := fun n ↦ by
    rw [spinorEulerPolynomial_expand]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  refine ⟨by simp [hcoeff 0], by simp [hcoeff 1], by simp [hcoeff 2],
    by simp [hcoeff 3], by simp [hcoeff 4], fun n hn ↦ ?_⟩
  have h0 : n ≠ 0 := by omega
  have h1 : (1 : ℕ) ≠ n := by omega
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  have h4 : n ≠ 4 := by omega
  simp [hcoeff n, h0, h1, h2, h3, h4]

/-- Over any nontrivial commutative ring, `spinorEulerPolynomial A` has degree $4$ and leading
coefficient $\mu^2$. -/
theorem natDegree_and_leadingCoeff_spinorEulerPolynomial [Nontrivial R] (A : GSp4Satake R) :
    (spinorEulerPolynomial A).natDegree = 4 ∧
      (spinorEulerPolynomial A).leadingCoeff = (A.similitude : R) ^ 2 := by
  have hc := coeff_spinorEulerPolynomial A
  have hne : (spinorEulerPolynomial A).coeff 4 ≠ 0 := by
    rw [hc.2.2.2.2.1]; exact (A.similitude ^ 2).ne_zero
  have hdeg : (spinorEulerPolynomial A).natDegree = 4 :=
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hc.2.2.2.2.2)
      (Polynomial.le_natDegree_of_ne_zero hne)
  exact ⟨hdeg, by rw [Polynomial.leadingCoeff, hdeg, hc.2.2.2.2.1]⟩

/-- $W(C_2)$-invariance of the spinor Euler polynomial under $s_1$ and $s_2$. -/
theorem spinorEulerPolynomial_weyl_invariant (A : GSp4Satake R) :
    spinorEulerPolynomial A.weylS1 = spinorEulerPolynomial A ∧
      spinorEulerPolynomial A.weylS2 = spinorEulerPolynomial A := by
  obtain ⟨⟨hs1, he11, he21⟩, ⟨hs2, he12, he22⟩⟩ := A.weyl_invariants
  constructor
  · rw [spinorEulerPolynomial_expand, spinorEulerPolynomial_expand, hs1, he11, he21]
  · rw [spinorEulerPolynomial_expand, spinorEulerPolynomial_expand, hs2, he12, he22]

/-- Character twisting shifts the variable by $c$: $P_{c A}(X) = P_A(c X)$. -/
theorem spinorEulerEval_twist (A : GSp4Satake R) (c : Rˣ) (X : R) :
    spinorEulerEval (A.twist c) X = spinorEulerEval A ((c : R) * X) := by
  rw [spinorEulerEval_eq_prod, spinorEulerEval_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [A.twist_root c i]; ring

/-- Local degree-$4$ spinor Euler factor $L_q(s, A, \mathrm{spin}) = \det(I_4 - q^{-s} A)^{-1}$. -/
noncomputable def spinorLocalEuler (A : GSp4Satake ℂ) (q : ℝ) (s : ℂ) : ℂ :=
  (spinorEulerEval A ((q : ℂ) ^ (-s)))⁻¹

/-- Product formula $L_q(s, A, \mathrm{spin}) = \prod_{i=0}^3 (1 - \alpha_i q^{-s})^{-1}$. -/
theorem spinorLocalEuler_eq_prod (A : GSp4Satake ℂ) (q : ℝ) (s : ℂ) :
    spinorLocalEuler A q s = ∏ i : Fin 4, (1 - A.root i * (q : ℂ) ^ (-s))⁻¹ := by
  rw [spinorLocalEuler, spinorEulerEval_eq_prod, Finset.prod_inv_distrib]

/-- $W(C_2)$-invariance of the local spinor Euler factor under $s_1$ and $s_2$. -/
theorem spinorLocalEuler_weyl_invariant (A : GSp4Satake ℂ) (q : ℝ) (s : ℂ) :
    spinorLocalEuler A.weylS1 q s = spinorLocalEuler A q s ∧
      spinorLocalEuler A.weylS2 q s = spinorLocalEuler A q s := by
  obtain ⟨h1, h2⟩ := spinorEulerPolynomial_weyl_invariant A
  constructor <;>
    (rw [spinorLocalEuler, spinorLocalEuler, spinorEulerEval_eq_eval_polynomial,
      spinorEulerEval_eq_eval_polynomial]; simp [h1, h2])

/-- Nonvanishing of the spinor Euler polynomial whenever every $|\alpha_i X| < 1$. -/
theorem spinorEulerEval_ne_zero_of_norm_lt_one (A : GSp4Satake ℂ) {X : ℂ}
    (hX : ∀ i : Fin 4, ‖A.root i * X‖ < 1) :
    spinorEulerEval A X ≠ 0 := by
  rw [spinorEulerEval_eq_prod]
  refine Finset.prod_ne_zero_iff.mpr fun i _ hzero ↦ ?_
  have h1 : A.root i * X = 1 := (sub_eq_zero.mp hzero).symm
  have hnorm : ‖A.root i * X‖ = 1 := by rw [h1, norm_one]
  linarith [hX i]

/-- Norm bound $|\alpha_i q^{-s}| < 1$ in $\mathrm{Re}(s) > \theta$ when $q > 1$ and
$|\alpha_i| \le q^\theta$. -/
theorem norm_root_mul_cpow_lt_one (A : GSp4Satake ℂ) {q θ : ℝ} (hq : 1 < q)
    (hbound : ∀ i : Fin 4, ‖A.root i‖ ≤ q ^ θ) {s : ℂ} (hs : θ < s.re) (i : Fin 4) :
    ‖A.root i * (q : ℂ) ^ (-s)‖ < 1 := by
  have hqpos : 0 < q := by linarith
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hqpos, Complex.neg_re]
  calc
    ‖A.root i‖ * q ^ (-s.re) ≤ q ^ θ * q ^ (-s.re) := by gcongr; exact hbound i
    _ = q ^ (θ - s.re) := by rw [← Real.rpow_add hqpos, sub_eq_add_neg]
    _ < q ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hq (by linarith)
    _ = 1 := Real.rpow_zero q

/-- Nonvanishing of the local spinor Euler factor in $\mathrm{Re}(s) > \theta$. -/
theorem spinorLocalEuler_ne_zero_of_bound (A : GSp4Satake ℂ) {q θ : ℝ} (hq : 1 < q)
    (hbound : ∀ i : Fin 4, ‖A.root i‖ ≤ q ^ θ) {s : ℂ} (hs : θ < s.re) :
    spinorLocalEuler A q s ≠ 0 :=
  inv_ne_zero (spinorEulerEval_ne_zero_of_norm_lt_one A
    (norm_root_mul_cpow_lt_one A hq hbound hs))

/-- Complex differentiability of $s \mapsto L_q(s, A, \mathrm{spin})$ on $\mathrm{Re}(s) > \theta$.
-/
theorem spinorLocalEuler_differentiableAt (A : GSp4Satake ℂ) {q θ : ℝ} (hq : 1 < q)
    (hbound : ∀ i : Fin 4, ‖A.root i‖ ≤ q ^ θ) {s : ℂ} (hs : θ < s.re) :
    DifferentiableAt ℂ (spinorLocalEuler A q) s := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hcpow : DifferentiableAt ℂ (fun z : ℂ ↦ (q : ℂ) ^ (-z)) s :=
    (differentiableAt_id.neg).const_cpow (Or.inl hq0)
  have hfac : ∀ i : Fin 4, DifferentiableAt ℂ (fun z : ℂ ↦ 1 - A.root i * (q : ℂ) ^ (-z)) s :=
    fun i ↦ (differentiableAt_const _).sub ((differentiableAt_const _).mul hcpow)
  have hden : DifferentiableAt ℂ (fun z : ℂ ↦ spinorEulerEval A ((q : ℂ) ^ (-z))) s := by
    have heq : (fun z : ℂ ↦ spinorEulerEval A ((q : ℂ) ^ (-z))) =
        fun z : ℂ ↦ (1 - A.root 0 * (q : ℂ) ^ (-z)) * (1 - A.root 1 * (q : ℂ) ^ (-z)) *
          (1 - A.root 2 * (q : ℂ) ^ (-z)) * (1 - A.root 3 * (q : ℂ) ^ (-z)) := by
      funext z; rw [spinorEulerEval_eq_prod, Fin.prod_univ_four]
    rw [heq]
    exact (((hfac 0).mul (hfac 1)).mul (hfac 2)).mul (hfac 3)
  have hne : spinorEulerEval A ((q : ℂ) ^ (-s)) ≠ 0 :=
    spinorEulerEval_ne_zero_of_norm_lt_one A (norm_root_mul_cpow_lt_one A hq hbound hs)
  exact hden.inv hne

/-- Twisting $A$ by $q^{-t}$ shifts the local spinor Euler factor to $s + t$. -/
theorem spinorLocalEuler_twist_cpow (A : GSp4Satake ℂ) {q : ℝ} (hq : 0 < q) (t s : ℂ) :
    spinorLocalEuler (A.twist (Units.mk0 ((q : ℂ) ^ (-t))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hq.ne'))))) q s =
      spinorLocalEuler A q (s + t) := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  simp only [spinorLocalEuler, spinorEulerEval_twist, Units.val_mk0]
  rw [← Complex.cpow_add _ _ hq0]
  ring_nf

end SpinorEulerPolySection

/-! ### 3. Explicit Relation to Spherical Hecke Eigenvalues $T(p)$ and $T_1(p^2)$ -/

section HeckeEigenvaluesSection

variable {R : Type*} [CommRing R]

/-- Unitary (representation-theoretic) spherical Hecke eigenvalue $\lambda_p^{\mathrm{unit}} =
r^3 e_1(A)$ for $T(p) = K\,\mathrm{diag}(1, 1, q, q)\,K$ where $r^2 = q$. -/
def spinorHeckeTpUnitary (A : GSp4Satake R) (r : R) : R :=
  r ^ 3 * A.elemSym1

/-- Unitary (representation-theoretic) spherical Hecke eigenvalue
$\lambda_{1,p^2}^{\mathrm{unit}} = r^4 e_2(A) - \mu (r^4 + 1)$ for
$T_1(p^2) = K\,\mathrm{diag}(1, q, q^2, q)\,K$ where $r^2 = q$. -/
def spinorHeckeT1p2Unitary (A : GSp4Satake R) (r : R) : R :=
  r ^ 4 * A.elemSym2 - (A.similitude : R) * (r ^ 4 + 1)

/-- **Roberts--Schmidt Spherical Hecke Formula**: expressing $\det(I_4 - X A)$ in terms of the
unitary Hecke eigenvalues $\lambda_p = T(p)$ and $\lambda_{1,p^2} = T_1(p^2)$ with $r^2 = q \ne 0$:
$\det(I_4 - X A) = 1 - r^{-3} \lambda_p X + (r^{-4} \lambda_{1,p^2} + \mu (1 + r^{-4})) X^2
  - \mu r^{-3} \lambda_p X^3 + \mu^2 X^4$. -/
theorem spinorEulerEval_eq_of_unitaryHecke {K : Type*} [Field K] (A : GSp4Satake K) {r : K}
    (hr : r ≠ 0) (X : K) :
    spinorEulerEval A X =
      1 - r⁻¹ ^ 3 * spinorHeckeTpUnitary A r * X +
        (r⁻¹ ^ 4 * spinorHeckeT1p2Unitary A r + (A.similitude : K) * (1 + r⁻¹ ^ 4)) * X ^ 2 -
        (A.similitude : K) * r⁻¹ ^ 3 * spinorHeckeTpUnitary A r * X ^ 3 +
        (A.similitude : K) ^ 2 * X ^ 4 := by
  rw [spinorEulerEval_expand, spinorHeckeTpUnitary, spinorHeckeT1p2Unitary]
  field_simp [hr]
  ring

/-- Unramified Satake quadruple $(r^{-3}, r^{-1}, r, r^3)$ of the trivial representation of
$\mathrm{GSp}_4(\mathbb{Q}_p)$ (with $r^2 = q$). -/
def trivialGSp4Satake (r : Rˣ) : GSp4Satake R where
  a0 := r⁻¹ ^ 3
  a1 := r⁻¹
  a2 := r
  a3 := r ^ 3
  symp_pair := by simp

/-- Degrees of $T(p)$ and $T_1(p^2)$ on the trivial representation ($q = r^2$):
$\lambda_p^{\mathrm{unit}}(\mathbf{1}) = (1 + q)(1 + q^2)$ and
$\lambda_{1,p^2}^{\mathrm{unit}}(\mathbf{1}) = q (1 + q)(1 + q^2)$. -/
theorem spinorHeckeUnitary_trivial (r : Rˣ) :
    spinorHeckeTpUnitary (trivialGSp4Satake r) (r : R) =
        (1 + (r : R) ^ 2) * (1 + (r : R) ^ 4) ∧
      spinorHeckeT1p2Unitary (trivialGSp4Satake r) (r : R) =
        (r : R) ^ 2 * (1 + (r : R) ^ 2) * (1 + (r : R) ^ 4) := by
  have hri : (r : R) * (r⁻¹ : Rˣ) = 1 := Units.mul_inv r
  have hsim : (trivialGSp4Satake r).similitude = 1 := by
    rw [GSp4Satake.similitude, trivialGSp4Satake]; simp
  constructor
  · simp only [spinorHeckeTpUnitary, trivialGSp4Satake, GSp4Satake.elemSym1,
      Units.val_pow_eq_pow_val]
    calc
      (r : R) ^ 3 * ((r⁻¹ : Rˣ) ^ 3 + (r⁻¹ : Rˣ) + (r : R) + (r : R) ^ 3)
          = ((r : R) * (r⁻¹ : Rˣ)) ^ 3 + (r : R) ^ 2 * ((r : R) * (r⁻¹ : Rˣ)) +
              (r : R) ^ 4 + (r : R) ^ 6 := by ring
      _ = (1 + (r : R) ^ 2) * (1 + (r : R) ^ 4) := by rw [hri]; ring
  · rw [spinorHeckeT1p2Unitary, hsim, Units.val_one, one_mul]
    simp only [trivialGSp4Satake, GSp4Satake.elemSym2, Units.val_pow_eq_pow_val]
    calc
      (r : R) ^ 4 *
          ((r⁻¹ : Rˣ) ^ 3 * (r⁻¹ : Rˣ) + (r⁻¹ : Rˣ) ^ 3 * (r : R) +
            (r⁻¹ : Rˣ) ^ 3 * (r : R) ^ 3 + (r⁻¹ : Rˣ) * (r : R) +
            (r⁻¹ : Rˣ) * (r : R) ^ 3 + (r : R) * (r : R) ^ 3) -
          ((r : R) ^ 4 + 1)
          = ((r : R) * (r⁻¹ : Rˣ)) ^ 4 + (r : R) ^ 2 * ((r : R) * (r⁻¹ : Rˣ)) ^ 3 +
              (r : R) ^ 4 * ((r : R) * (r⁻¹ : Rˣ)) ^ 3 + (r : R) ^ 4 * ((r : R) * (r⁻¹ : Rˣ)) +
              (r : R) ^ 6 * ((r : R) * (r⁻¹ : Rˣ)) + (r : R) ^ 8 - ((r : R) ^ 4 + 1) := by ring
      _ = (r : R) ^ 2 * (1 + (r : R) ^ 2) * (1 + (r : R) ^ 4) := by rw [hri]; ring

/-- Classical Andrianov Hecke eigenvalue $\lambda_p = e_1(A)$ for $T(p)$. -/
def spinorHeckeTp (A : GSp4Satake R) : R :=
  A.elemSym1

/-- Classical Andrianov Hecke eigenvalue $\lambda_{1,p^2} = q^{-1} (e_2(A) - \mu(1 + q^{-2}))$
for $T_1(p^2)$. -/
def spinorHeckeT1p2 {K : Type*} [Field K] (A : GSp4Satake K) (q : K) : K :=
  q⁻¹ * (A.elemSym2 - (A.similitude : K) * (1 + q⁻¹ ^ 2))

/-- Classical Andrianov Hecke eigenvalue $\lambda_{p^2} = e_1(A)^2 - e_2(A) - \mu q^{-1}$
for $T(p^2)$. -/
def spinorHeckeTp2 {K : Type*} [Field K] (A : GSp4Satake K) (q : K) : K :=
  A.elemSym1 ^ 2 - A.elemSym2 - (A.similitude : K) * q⁻¹

/-- **Andrianov Spinor Factor from Classical Hecke Eigenvalues**:
expressing $\det(I_4 - X A)$ in terms of $(\lambda_p, \lambda_{1,p^2})$ and
$(\lambda_p, \lambda_{p^2})$, together with the Hecke relation
$\lambda_p^2 - \lambda_{p^2} = q \lambda_{1,p^2} + (1 + q^{-1} + q^{-2}) \mu$. -/
theorem spinorEulerEval_eq_of_classicalHecke {K : Type*} [Field K] (A : GSp4Satake K) {q : K}
    (hq : q ≠ 0) (X : K) :
    spinorEulerEval A X =
        1 - spinorHeckeTp A * X +
          (q * spinorHeckeT1p2 A q + (A.similitude : K) * (1 + q⁻¹ ^ 2)) * X ^ 2 -
          (A.similitude : K) * spinorHeckeTp A * X ^ 3 + (A.similitude : K) ^ 2 * X ^ 4 ∧
      spinorEulerEval A X =
        1 - spinorHeckeTp A * X +
          (spinorHeckeTp A ^ 2 - spinorHeckeTp2 A q - (A.similitude : K) * q⁻¹) * X ^ 2 -
          (A.similitude : K) * spinorHeckeTp A * X ^ 3 + (A.similitude : K) ^ 2 * X ^ 4 ∧
      spinorHeckeTp A ^ 2 - spinorHeckeTp2 A q =
        q * spinorHeckeT1p2 A q + (1 + q⁻¹ + q⁻¹ ^ 2) * (A.similitude : K) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [spinorEulerEval_expand, spinorHeckeTp, spinorHeckeT1p2]; field_simp [hq]; ring
  · rw [spinorEulerEval_expand, spinorHeckeTp, spinorHeckeTp2]; ring
  · rw [spinorHeckeTp, spinorHeckeTp2, spinorHeckeT1p2]; field_simp [hq]; ring

/-- Exact conversion between unitary Satake parameters $A$ and classical weight-$k$ twisted
Satake parameters $A_{\mathrm{cl}} = r^{2k - 3} A$ (with $q = r^2$):
$\lambda_p^{\mathrm{cl}} = r^{2k - 6} \lambda_p^{\mathrm{unit}}$ and
$\lambda_{1,p^2}^{\mathrm{cl}} = r^{4k - 12} \lambda_{1,p^2}^{\mathrm{unit}}$. -/
theorem classical_unitary_hecke_bridge {K : Type*} [Field K] (A : GSp4Satake K) (r : Kˣ)
    (k : ℤ) :
    let Acl := A.twist (r ^ (2 * k - 3))
    spinorHeckeTp Acl = (r : K) ^ (2 * k - 6) * spinorHeckeTpUnitary A (r : K) ∧
      spinorHeckeT1p2 Acl ((r : K) ^ 2) =
        (r : K) ^ (4 * k - 12) * spinorHeckeT1p2Unitary A (r : K) := by
  intro Acl
  have hr : (r : K) ≠ 0 := r.ne_zero
  have hr2 : (r : K) ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have htw := A.twist_elemSym (r ^ (2 * k - 3))
  have hsim := (A.twist_similitude_and_ratios (r ^ (2 * k - 3))).1
  constructor
  · rw [spinorHeckeTp, spinorHeckeTpUnitary, htw.1]
    simp only [Units.val_zpow_eq_zpow_val]
    rw [← zpow_natCast (r : K) 3, ← mul_assoc, ← zpow_add₀ hr]
    congr 2; omega
  · rw [spinorHeckeT1p2, spinorHeckeT1p2Unitary, htw.2, hsim]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val]
    have hpow2 : ((r : K) ^ (2 * k - 3)) ^ 2 = (r : K) ^ (4 * k - 6) := by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
    have h4 : (r : K) ^ (4 * k - 6) = (r : K) ^ (4 * k - 12) * (r : K) ^ 6 := by
      rw [← zpow_natCast (r : K) 6, ← zpow_add₀ hr]; congr 1; omega
    rw [hpow2, h4]
    field_simp [hr, hr2]

/-- Reciprocal quadratic identity for recovering the symplectic pair sums
$u_0 = \alpha_0 + \alpha_3$ and $u_1 = \alpha_1 + \alpha_2$ from $(e_1, e_2, \mu)$:
$(y - (\alpha_0 + \alpha_3))(y - (\alpha_1 + \alpha_2)) = y^2 - e_1 y + (e_2 - 2\mu)$, with
discriminant $((\alpha_0 + \alpha_3) - (\alpha_1 + \alpha_2))^2$. -/
theorem reciprocal_quadratic_and_discriminant (A : GSp4Satake R) (y : R) :
    (y - ((A.a0 : R) + (A.a3 : R))) * (y - ((A.a1 : R) + (A.a2 : R))) =
        y ^ 2 - A.elemSym1 * y + (A.elemSym2 - 2 * (A.similitude : R)) ∧
      A.elemSym1 ^ 2 - 4 * (A.elemSym2 - 2 * (A.similitude : R)) =
        (((A.a0 : R) + (A.a3 : R)) - ((A.a1 : R) + (A.a2 : R))) ^ 2 := by
  constructor <;> (rw [A.elemSym2_eq_two_sim_add_prod, GSp4Satake.elemSym1]; ring)

end HeckeEigenvaluesSection

/-! ### 4. Palindromic Symmetry and Local Functional Reflection -/

section PalindromicSection

/-- **Universal Palindromic Symmetry of the Spinor Euler Polynomial**: over any field $K$ and
$X \ne 0$, $P_A(X) = \mu^2 X^4 P_A(\mu^{-1} X^{-1})$. -/
theorem spinorEulerEval_palindromic {K : Type*} [Field K] (A : GSp4Satake K) {X : K}
    (hX : X ≠ 0) :
    spinorEulerEval A X =
      (A.similitude : K) ^ 2 * X ^ 4 *
        spinorEulerEval A ((A.similitude : K)⁻¹ * X⁻¹) := by
  have hμ : (A.similitude : K) ≠ 0 := A.similitude.ne_zero
  rw [spinorEulerEval_expand, spinorEulerEval_expand]
  field_simp [hX, hμ]
  ring

private lemma zpow_sq_and_inv {K : Type*} [Field K] (q : K) (n : ℤ) :
    (q ^ n) ^ 2 = q ^ (2 * n) ∧ (q ^ n)⁻¹ = q ^ (-n) :=
  ⟨by rw [← zpow_natCast, ← zpow_mul, mul_comm]; rfl, (zpow_neg q n).symm⟩

/-- **Weight-$k$ Palindromic Symmetry**: when $\mu = q^{k - 3}$ ($k \in \mathbb{Z}$),
$P_A(X) = q^{2k - 6} X^4 P_A(q^{3 - k} X^{-1})$. -/
theorem spinorEulerEval_palindromic_weight_shift {K : Type*} [Field K] (A : GSp4Satake K)
    (q : K) (k : ℤ) (hμ : (A.similitude : K) = q ^ (k - 3)) {X : K} (hX : X ≠ 0) :
    spinorEulerEval A X =
      q ^ (2 * k - 6) * X ^ 4 * spinorEulerEval A (q ^ (3 - k) * X⁻¹) := by
  rw [spinorEulerEval_palindromic A hX, hμ, (zpow_sq_and_inv q (k - 3)).1,
    (zpow_sq_and_inv q (k - 3)).2]
  have h1 : 2 * (k - 3) = 2 * k - 6 := by omega
  have h2 : -(k - 3) = 3 - k := by omega
  rw [h1, h2]

/-- **Classical Andrianov Weight-$k$ Palindromic Symmetry**: when $\mu = q^{2k - 3}$
($k \in \mathbb{Z}$), $P_A(X) = q^{4k - 6} X^4 P_A(q^{3 - 2k} X^{-1})$. -/
theorem spinorEulerEval_palindromic_classical_weight {K : Type*} [Field K] (A : GSp4Satake K)
    (q : K) (k : ℤ) (hμ : (A.similitude : K) = q ^ (2 * k - 3)) {X : K} (hX : X ≠ 0) :
    spinorEulerEval A X =
      q ^ (4 * k - 6) * X ^ 4 * spinorEulerEval A (q ^ (3 - 2 * k) * X⁻¹) := by
  rw [spinorEulerEval_palindromic A hX, hμ, (zpow_sq_and_inv q (2 * k - 3)).1,
    (zpow_sq_and_inv q (2 * k - 3)).2]
  have h1 : 2 * (2 * k - 3) = 4 * k - 6 := by omega
  have h2 : -(2 * k - 3) = 3 - 2 * k := by omega
  rw [h1, h2]

/-- **Unitary Palindromic Symmetry**: when $\mu = 1$, $P_A(X) = X^4 P_A(X^{-1})$. -/
theorem spinorEulerEval_palindromic_unitary {K : Type*} [Field K] (A : GSp4Satake K)
    (hμ : A.similitude = 1) {X : K} (hX : X ≠ 0) :
    spinorEulerEval A X = X ^ 4 * spinorEulerEval A X⁻¹ := by
  have hval : (A.similitude : K) = 1 := congrArg Units.val hμ
  rw [spinorEulerEval_palindromic A hX, hval]; simp

/-- **Local Spinor Euler-Factor Functional Reflection**: if $\mu = q^w$ ($q > 0$,
$w \in \mathbb{C}$), then $L_q(s, A, \mathrm{spin}) = q^{2(2s - w)} L_q(w - s, A, \mathrm{spin})$.
-/
theorem spinorLocalEuler_functional_reflect (A : GSp4Satake ℂ) {q : ℝ} (hq : 0 < q) (w s : ℂ)
    (hμ : (A.similitude : ℂ) = (q : ℂ) ^ w) :
    spinorLocalEuler A q s =
      (q : ℂ) ^ (2 * (2 * s - w)) * spinorLocalEuler A q (w - s) := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hX : (q : ℂ) ^ (-s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  have hpal := spinorEulerEval_palindromic A hX
  rw [hμ] at hpal
  have harg : ((q : ℂ) ^ w)⁻¹ * ((q : ℂ) ^ (-s))⁻¹ = (q : ℂ) ^ (-(w - s)) := by
    rw [← Complex.cpow_neg, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hq0]
    congr 1; ring
  have hpref : ((q : ℂ) ^ w) ^ 2 * ((q : ℂ) ^ (-s)) ^ 4 =
      (q : ℂ) ^ (-(2 * (2 * s - w))) := by
    rw [← Complex.cpow_nat_mul, ← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ hq0]
    congr 1; push_cast; ring
  rw [harg, hpref] at hpal
  rw [spinorLocalEuler, spinorLocalEuler, hpal, mul_inv, ← Complex.cpow_neg, neg_neg]

end PalindromicSection

/-! ### 5. Ramanujan Root-Modulus Criteria -/

section RamanujanSection

/-- Temperedness (Ramanujan) predicate at modulus $r \in \mathbb{R}$: all four spinor Satake
parameters satisfy $|\alpha_i| = r$. -/
def IsRamanujanSatake (A : GSp4Satake ℂ) (r : ℝ) : Prop :=
  ∀ i : Fin 4, ‖A.root i‖ = r

/-- Under Ramanujan at radius $r$, every spinor root satisfies $|\alpha_i| = r$, $0 < r$,
and $|\mu| = r^2$. -/
theorem IsRamanujanSatake.root_norm_and_similitude {A : GSp4Satake ℂ} {r : ℝ}
    (hA : IsRamanujanSatake A r) :
    (∀ i : Fin 4, ‖A.root i‖ = r) ∧ 0 < r ∧ ‖(A.similitude : ℂ)‖ = r ^ 2 := by
  refine ⟨hA, by rw [← hA 0]; exact norm_pos_iff.mpr (A.root_ne_zero 0), ?_⟩
  rw [← A.symp_pair_val.1, norm_mul, ← A.root_zero, ← A.root_three, hA 0, hA 3, sq]

/-- $W(C_2)$-invariance of the Ramanujan predicate under $s_1$ and $s_2$. -/
theorem isRamanujanSatake_weyl_iff (A : GSp4Satake ℂ) (r : ℝ) :
    (IsRamanujanSatake A.weylS1 r ↔ IsRamanujanSatake A r) ∧
      (IsRamanujanSatake A.weylS2 r ↔ IsRamanujanSatake A r) := by
  constructor
  · constructor <;> (intro h i; fin_cases i; exact h 0; exact h 2; exact h 1; exact h 3)
  · constructor <;> (intro h i; fin_cases i; exact h 2; exact h 3; exact h 0; exact h 1)

/-- Contragredient transforms the Ramanujan modulus by $r \mapsto r^{-1}$, and twisting by $c$
scales it by $|c|$. -/
theorem isRamanujanSatake_dual_and_twist_iff (A : GSp4Satake ℂ) (c : ℂˣ) (r : ℝ) :
    (IsRamanujanSatake A.dual r⁻¹ ↔ IsRamanujanSatake A r) ∧
      (IsRamanujanSatake (A.twist c) (‖(c : ℂ)‖ * r) ↔ IsRamanujanSatake A r) := by
  have hc : ‖(c : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr c.ne_zero
  constructor
  · constructor
    · intro h i
      have hmul : ‖A.root i‖ * ‖A.dual.root i‖ = 1 := by
        rw [← norm_mul, A.dual_laws.2.2.2.2 i, norm_one]
      rw [h i] at hmul
      have hr0 : r ≠ 0 := fun hr ↦ by rw [hr, inv_zero, mul_zero] at hmul; norm_num at hmul
      calc
        ‖A.root i‖ = ‖A.root i‖ * r⁻¹ * r := by field_simp [hr0]
        _ = r := by rw [hmul, one_mul]
    · intro h i
      have hmul : ‖A.root i‖ * ‖A.dual.root i‖ = 1 := by
        rw [← norm_mul, A.dual_laws.2.2.2.2 i, norm_one]
      rw [h i] at hmul
      have hr0 : r ≠ 0 := h.root_norm_and_similitude.2.1.ne'
      calc
        ‖A.dual.root i‖ = r⁻¹ * (r * ‖A.dual.root i‖) := by field_simp [hr0]
        _ = r⁻¹ := by rw [hmul, mul_one]
  · constructor
    · intro h i; have hi := h i; rw [A.twist_root c i, norm_mul] at hi
      exact mul_left_cancel₀ hc hi
    · intro h i; rw [A.twist_root c i, norm_mul, h i]

/-- **Polynomial Root-Modulus Ramanujan Criterion**: $A$ is Ramanujan at modulus $r > 0$ if and
only if every root $z \in \mathbb{C}$ of the spinor Euler polynomial $P_A(X)$ lies on the circle
$|z| = r^{-1}$. -/
theorem isRamanujanSatake_iff_poly_root_norm (A : GSp4Satake ℂ) {r : ℝ} (hr : 0 < r) :
    IsRamanujanSatake A r ↔
      ∀ z : ℂ, (spinorEulerPolynomial A).IsRoot z → ‖z‖ = r⁻¹ := by
  constructor
  · intro hA z hz
    have hprod : ∏ i : Fin 4, (1 - A.root i * z) = 0 := by
      rw [← spinorEulerEval_eq_prod, spinorEulerEval_eq_eval_polynomial]; exact hz
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
    have h1 : A.root i * z = 1 := (sub_eq_zero.mp hi).symm
    have hnorm : ‖A.root i‖ * ‖z‖ = 1 := by rw [← norm_mul, h1, norm_one]
    rw [hA i] at hnorm
    calc
      ‖z‖ = r⁻¹ * (r * ‖z‖) := by field_simp [hr.ne']
      _ = r⁻¹ := by rw [hnorm, mul_one]
  · intro hroots i
    have hai : A.root i ≠ 0 := A.root_ne_zero i
    have hroot : (spinorEulerPolynomial A).IsRoot (A.root i)⁻¹ := by
      rw [Polynomial.IsRoot, ← spinorEulerEval_eq_eval_polynomial, spinorEulerEval_eq_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [mul_inv_cancel₀ hai, sub_self])
    have hinv : ‖(A.root i)⁻¹‖ = r⁻¹ := hroots (A.root i)⁻¹ hroot
    rw [norm_inv] at hinv
    exact inv_injective hinv

/-- Under Ramanujan at $r > 0$ with real positive similitude $\mu = r^2$, symplectic partners are
complex conjugates: $\overline{\alpha_0} = \alpha_3$ and $\overline{\alpha_1} = \alpha_2$. -/
theorem IsRamanujanSatake.conj_symp_partners {A : GSp4Satake ℂ} {r : ℝ}
    (hμ : (A.similitude : ℂ) = ((r ^ 2 : ℝ) : ℂ)) (hA : IsRamanujanSatake A r) :
    starRingEnd ℂ (A.a0 : ℂ) = (A.a3 : ℂ) ∧ starRingEnd ℂ (A.a1 : ℂ) = (A.a2 : ℂ) := by
  have hpair : ∀ (x y : ℂ), x * y = ((r ^ 2 : ℝ) : ℂ) → ‖x‖ = r → x ≠ 0 →
      starRingEnd ℂ x = y := by
    intro x y hxy hnx hx0
    have hmul : x * starRingEnd ℂ x = ((r ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj', hnx, Complex.ofReal_pow]
    exact mul_left_cancel₀ hx0 (hmul.trans hxy.symm)
  exact ⟨hpair (A.a0 : ℂ) (A.a3 : ℂ) (A.symp_pair_val.1.trans hμ) (hA 0) A.a0.ne_zero,
    hpair (A.a1 : ℂ) (A.a2 : ℂ) (A.symp_pair_val.2.trans hμ) (hA 1) A.a1.ne_zero⟩

/-- Under Ramanujan at $r > 0$ with real positive similitude $\mu = r^2$, the Hecke invariants
$e_1(A)$ and $e_2(A)$ are real. -/
theorem IsRamanujanSatake.hecke_invariants_real {A : GSp4Satake ℂ} {r : ℝ}
    (hμ : (A.similitude : ℂ) = ((r ^ 2 : ℝ) : ℂ)) (hA : IsRamanujanSatake A r) :
    A.elemSym1.im = 0 ∧ A.elemSym2.im = 0 := by
  obtain ⟨h03, h12⟩ := hA.conj_symp_partners hμ
  have hs0 : ((A.a0 : ℂ) + (A.a3 : ℂ)).im = 0 := by
    rw [← h03, Complex.add_im, Complex.conj_im]; ring
  have hs1 : ((A.a1 : ℂ) + (A.a2 : ℂ)).im = 0 := by
    rw [← h12, Complex.add_im, Complex.conj_im]; ring
  constructor
  · have h1 : A.elemSym1 = ((A.a0 : ℂ) + (A.a3 : ℂ)) + ((A.a1 : ℂ) + (A.a2 : ℂ)) := by
      rw [GSp4Satake.elemSym1]; ring
    rw [h1, Complex.add_im, hs0, hs1, add_zero]
  · rw [A.elemSym2_eq_two_sim_add_prod, hμ, Complex.add_im, Complex.mul_im,
      Complex.mul_im, hs0, hs1, Complex.ofReal_im]
    simp

/-- Sharp Ramanujan bounds on $e_1(A)$ and $e_2(A)$: $|e_1(A)| \le 4 r$ and
$|e_2(A)| \le 6 r^2$. -/
theorem IsRamanujanSatake.hecke_norm_bounds {A : GSp4Satake ℂ} {r : ℝ}
    (hA : IsRamanujanSatake A r) :
    ‖A.elemSym1‖ ≤ 4 * r ∧ ‖A.elemSym2‖ ≤ 6 * r ^ 2 := by
  have h0 : ‖(A.a0 : ℂ)‖ = r := hA 0
  have h1 : ‖(A.a1 : ℂ)‖ = r := hA 1
  have h2 : ‖(A.a2 : ℂ)‖ = r := hA 2
  have h3 : ‖(A.a3 : ℂ)‖ = r := hA 3
  constructor
  · rw [GSp4Satake.elemSym1]
    calc
      ‖(A.a0 : ℂ) + (A.a1 : ℂ) + (A.a2 : ℂ) + (A.a3 : ℂ)‖
          ≤ ‖(A.a0 : ℂ) + (A.a1 : ℂ) + (A.a2 : ℂ)‖ + ‖(A.a3 : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖(A.a0 : ℂ) + (A.a1 : ℂ)‖ + ‖(A.a2 : ℂ)‖ + ‖(A.a3 : ℂ)‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖(A.a0 : ℂ)‖ + ‖(A.a1 : ℂ)‖ + ‖(A.a2 : ℂ)‖ + ‖(A.a3 : ℂ)‖ := by
          gcongr; exact norm_add_le _ _
      _ = 4 * r := by rw [h0, h1, h2, h3]; ring
  · rw [GSp4Satake.elemSym2]
    calc
      ‖(A.a0 : ℂ) * (A.a1 : ℂ) + (A.a0 : ℂ) * (A.a2 : ℂ) + (A.a0 : ℂ) * (A.a3 : ℂ) +
          (A.a1 : ℂ) * (A.a2 : ℂ) + (A.a1 : ℂ) * (A.a3 : ℂ) + (A.a2 : ℂ) * (A.a3 : ℂ)‖
          ≤ ‖(A.a0 : ℂ) * (A.a1 : ℂ)‖ + ‖(A.a0 : ℂ) * (A.a2 : ℂ)‖ +
            ‖(A.a0 : ℂ) * (A.a3 : ℂ)‖ + ‖(A.a1 : ℂ) * (A.a2 : ℂ)‖ +
            ‖(A.a1 : ℂ) * (A.a3 : ℂ)‖ + ‖(A.a2 : ℂ) * (A.a3 : ℂ)‖ := by
          refine le_trans (norm_add_le _ _) ?_; gcongr
          refine le_trans (norm_add_le _ _) ?_; gcongr
          refine le_trans (norm_add_le _ _) ?_; gcongr
          refine le_trans (norm_add_le _ _) ?_; gcongr
          exact norm_add_le _ _
      _ = 6 * r ^ 2 := by simp only [norm_mul, h0, h1, h2, h3]; ring

private lemma norm_of_real_add_mul_I {x y r : ℝ} (hr : 0 < r) (hsq : x ^ 2 + y ^ 2 = r ^ 2) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = r := by
  have hns : Complex.normSq ((x : ℂ) + (y : ℂ) * Complex.I) = r ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      zero_add]
    nlinarith [hsq]
  rw [Complex.norm_def, hns, Real.sqrt_sq hr.le]

private lemma norm_eq_of_quadratic_real_coeff {z w : ℂ} {u r : ℝ} (hr : 0 < r)
    (hsum : z + w = (u : ℂ)) (hprod : z * w = ((r ^ 2 : ℝ) : ℂ)) (hu : |u| ≤ 2 * r) :
    ‖z‖ = r ∧ ‖w‖ = r := by
  have hdiscr : u ^ 2 ≤ 4 * r ^ 2 := by have h1 := abs_le.mp hu; nlinarith
  have hsq : (z - (u / 2 : ℝ)) ^ 2 = -((r ^ 2 - u ^ 2 / 4 : ℝ) : ℂ) := by
    have hw : w = (u : ℂ) - z := eq_sub_of_add_eq' hsum
    rw [hw] at hprod
    have hrC : ((r ^ 2 : ℝ) : ℂ) = (r : ℂ) ^ 2 := by push_cast; rfl
    rw [hrC] at hprod; push_cast; linear_combination -hprod
  set t : ℝ := Real.sqrt (r ^ 2 - u ^ 2 / 4)
  have ht : t ^ 2 = r ^ 2 - u ^ 2 / 4 := Real.sq_sqrt (by linarith)
  have hfact : (z - (u / 2 : ℝ) - (t : ℂ) * Complex.I) *
      (z - (u / 2 : ℝ) + (t : ℂ) * Complex.I) = 0 := by
    have htC : (t : ℂ) ^ 2 = ((r ^ 2 - u ^ 2 / 4 : ℝ) : ℂ) := by exact_mod_cast ht
    calc
      (z - (u / 2 : ℝ) - (t : ℂ) * Complex.I) * (z - (u / 2 : ℝ) + (t : ℂ) * Complex.I)
          = (z - (u / 2 : ℝ)) ^ 2 - (t : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = 0 := by rw [hsq, htC, Complex.I_sq]; ring
  have hnorm_z : ‖z‖ = r := by
    rcases mul_eq_zero.mp hfact with hm | hp
    · have hz : z = ((u / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by linear_combination hm
      rw [hz]; exact norm_of_real_add_mul_I hr (by nlinarith [ht])
    · have hz : z = ((u / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
        rw [Complex.ofReal_neg]; linear_combination hp
      rw [hz]; exact norm_of_real_add_mul_I hr (by nlinarith [ht])
  have hnorm_w : ‖w‖ = r := by
    have hmul : ‖z‖ * ‖w‖ = r ^ 2 := by
      rw [← norm_mul, hprod, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r)]
    rw [hnorm_z] at hmul; nlinarith
  exact ⟨hnorm_z, hnorm_w⟩

/-- **Real-Coefficient Ramanujan Criterion for $\mathrm{GSp}_4$**: for a Satake quadruple $A$ with
real positive similitude $\mu = r^2$ ($r > 0$) and real Hecke invariants $e_1, e_2 \in \mathbb{R}$,
$A$ satisfies the Ramanujan bound $|\alpha_i| = r$ if and only if:
1. $e_1^2 - 4(e_2 - 2 r^2) \ge 0$ (nonnegative reciprocal discriminant),
2. $2 r^2 + e_2 - 2 r |e_1| \ge 0$ (boundary positivity $g(\pm 2r) \ge 0$),
3. $|e_1| \le 4 r$ (vertex confinement). -/
theorem isRamanujanSatake_iff_real_hecke_criteria (A : GSp4Satake ℂ) {r : ℝ} (hr : 0 < r)
    (hμ : (A.similitude : ℂ) = ((r ^ 2 : ℝ) : ℂ))
    (he1 : A.elemSym1.im = 0) (he2 : A.elemSym2.im = 0) :
    IsRamanujanSatake A r ↔
      0 ≤ A.elemSym1.re ^ 2 - 4 * (A.elemSym2.re - 2 * r ^ 2) ∧
        0 ≤ 2 * r ^ 2 + A.elemSym2.re - 2 * r * |A.elemSym1.re| ∧
        |A.elemSym1.re| ≤ 4 * r := by
  have he1C : A.elemSym1 = (A.elemSym1.re : ℂ) := Complex.ext rfl (by simp [he1])
  have he2C : A.elemSym2 = (A.elemSym2.re : ℂ) := Complex.ext rfl (by simp [he2])
  have hpair_abs : ∀ (x y : ℂ), starRingEnd ℂ x = y → ‖x‖ = r → ‖y‖ = r →
      (x + y = ((x + y).re : ℂ)) ∧ |(x + y).re| ≤ 2 * r := by
    intro x y hxy hnx hny
    have hre : x + y = ((x + y).re : ℂ) :=
      Complex.ext rfl (by rw [← hxy, Complex.add_im, Complex.conj_im, Complex.ofReal_im]; ring)
    have hle : ‖x + y‖ ≤ 2 * r :=
      (norm_add_le x y).trans (by rw [hnx, hny]; linarith)
    exact ⟨hre, by rwa [hre, Complex.norm_real, Real.norm_eq_abs] at hle⟩
  constructor
  · intro hA
    obtain ⟨h03, h12⟩ := hA.conj_symp_partners hμ
    obtain ⟨hu0C, hu0_abs⟩ := hpair_abs (A.a0 : ℂ) (A.a3 : ℂ) h03 (hA 0) (hA 3)
    obtain ⟨hu1C, hu1_abs⟩ := hpair_abs (A.a1 : ℂ) (A.a2 : ℂ) h12 (hA 1) (hA 2)
    set u0 : ℝ := ((A.a0 : ℂ) + (A.a3 : ℂ)).re
    set u1 : ℝ := ((A.a1 : ℂ) + (A.a2 : ℂ)).re
    have hsum_re : A.elemSym1.re = u0 + u1 := by
      have h : A.elemSym1 = ((u0 + u1 : ℝ) : ℂ) := by
        rw [Complex.ofReal_add, ← hu0C, ← hu1C, GSp4Satake.elemSym1]; ring
      exact_mod_cast congrArg Complex.re h
    have hprod_re : A.elemSym2.re = 2 * r ^ 2 + u0 * u1 := by
      have h : A.elemSym2 = ((2 * r ^ 2 + u0 * u1 : ℝ) : ℂ) := by
        rw [A.elemSym2_eq_two_sim_add_prod, hμ, hu0C, hu1C]; push_cast; ring
      exact_mod_cast congrArg Complex.re h
    have hu0_b := abs_le.mp hu0_abs
    have hu1_b := abs_le.mp hu1_abs
    refine ⟨?_, ?_, ?_⟩
    · rw [hsum_re, hprod_re]
      have hsq : (u0 + u1) ^ 2 - 4 * (2 * r ^ 2 + u0 * u1 - 2 * r ^ 2) = (u0 - u1) ^ 2 := by ring
      rw [hsq]; exact sq_nonneg _
    · rw [hsum_re, hprod_re]
      rcases le_total 0 (u0 + u1) with hpos | hneg
      · rw [abs_of_nonneg hpos]; nlinarith
      · rw [abs_of_nonpos hneg]; nlinarith
    · rw [hsum_re]; exact (abs_add_le u0 u1).trans (by linarith)
  · rintro ⟨hdisc, hbd, hvert⟩
    set e1r : ℝ := A.elemSym1.re
    set e2r : ℝ := A.elemSym2.re
    set d : ℝ := Real.sqrt (e1r ^ 2 - 4 * (e2r - 2 * r ^ 2))
    have hd2 : d ^ 2 = e1r ^ 2 - 4 * (e2r - 2 * r ^ 2) := Real.sq_sqrt hdisc
    set v0 : ℝ := (e1r + d) / 2
    set v1 : ℝ := (e1r - d) / 2
    have hv_sum : v0 + v1 = e1r := by simp [v0, v1]; ring
    have hv_prod : v0 * v1 = e2r - 2 * r ^ 2 := by simp only [v0, v1]; nlinarith [hd2]
    have hg_pos : 0 ≤ (2 * r - v0) * (2 * r - v1) := by
      have hge : 2 * r * e1r ≤ 2 * r * |e1r| := by gcongr; exact le_abs_self e1r
      nlinarith [hv_sum, hv_prod, hbd, hge]
    have hg_neg : 0 ≤ (-2 * r - v0) * (-2 * r - v1) := by
      have hge : 2 * r * (-e1r) ≤ 2 * r * |e1r| := by gcongr; exact neg_le_abs e1r
      nlinarith [hv_sum, hv_prod, hbd, hge]
    have hv_le : v1 ≤ v0 := by have hdnn : 0 ≤ d := Real.sqrt_nonneg _; simp only [v0, v1]; linarith
    have hv0_le : v0 ≤ 2 * r := by
      by_contra hgt; push Not at hgt
      have hv1_ge : 2 * r ≤ v1 := by nlinarith
      linarith [(abs_le.mp hvert).2]
    have hv1_ge : -(2 * r) ≤ v1 := by
      by_contra hlt; push Not at hlt
      have hv0_le' : v0 ≤ -(2 * r) := by nlinarith
      linarith [(abs_le.mp hvert).1]
    have hv0_abs : |v0| ≤ 2 * r := abs_le.mpr ⟨by linarith, hv0_le⟩
    have hv1_abs : |v1| ≤ 2 * r := abs_le.mpr ⟨hv1_ge, by linarith⟩
    have hrec_zero : (((v0 : ℂ) - ((A.a0 : ℂ) + (A.a3 : ℂ))) *
        ((v0 : ℂ) - ((A.a1 : ℂ) + (A.a2 : ℂ)))) = 0 := by
      rw [(reciprocal_quadratic_and_discriminant A (v0 : ℂ)).1, he1C, he2C, hμ]
      have hreal : v0 ^ 2 - e1r * v0 + (e2r - 2 * r ^ 2) = 0 := by nlinarith [hv_sum, hv_prod]
      exact_mod_cast hreal
    have htot : ((A.a0 : ℂ) + (A.a3 : ℂ)) + ((A.a1 : ℂ) + (A.a2 : ℂ)) = (v0 : ℂ) + (v1 : ℂ) := by
      have hvC : (v0 : ℂ) + (v1 : ℂ) = (e1r : ℂ) := by exact_mod_cast hv_sum
      rw [hvC, ← he1C, GSp4Satake.elemSym1]; ring
    rcases mul_eq_zero.mp hrec_zero with hleft | hright
    · have h0 : (A.a0 : ℂ) + (A.a3 : ℂ) = (v0 : ℂ) := (sub_eq_zero.mp hleft).symm
      have h1 : (A.a1 : ℂ) + (A.a2 : ℂ) = (v1 : ℂ) := by linear_combination htot - h0
      obtain ⟨hn0, hn3⟩ :=
        norm_eq_of_quadratic_real_coeff hr h0 (A.symp_pair_val.1.trans hμ) hv0_abs
      obtain ⟨hn1, hn2⟩ :=
        norm_eq_of_quadratic_real_coeff hr h1 (A.symp_pair_val.2.trans hμ) hv1_abs
      intro i; fin_cases i <;> simp [hn0, hn1, hn2, hn3]
    · have h1 : (A.a1 : ℂ) + (A.a2 : ℂ) = (v0 : ℂ) := (sub_eq_zero.mp hright).symm
      have h0 : (A.a0 : ℂ) + (A.a3 : ℂ) = (v1 : ℂ) := by linear_combination htot - h1
      obtain ⟨hn0, hn3⟩ :=
        norm_eq_of_quadratic_real_coeff hr h0 (A.symp_pair_val.1.trans hμ) hv1_abs
      obtain ⟨hn1, hn2⟩ :=
        norm_eq_of_quadratic_real_coeff hr h1 (A.symp_pair_val.2.trans hμ) hv0_abs
      intro i; fin_cases i <;> simp [hn0, hn1, hn2, hn3]

end RamanujanSection

/-! ### 6. Exact Euler-Factor Factorizations for Saito--Kurokawa, Yoshida, and Eisenstein Lifts -/

section EndoscopicLiftsSection

variable {R : Type*} [CommRing R]

/-- Degree-$2$ $\mathrm{GL}_2$ Euler polynomial $(1 - \gamma X)(1 - \delta X)$. -/
def gl2EulerEval (γ δ X : R) : R :=
  (1 - γ * X) * (1 - δ * X)

/-- Local Riemann zeta Euler factor $\zeta_q(s) = (1 - q^{-s})^{-1}$. -/
noncomputable def riemannLocalZeta (q : ℝ) (s : ℂ) : ℂ :=
  (1 - (q : ℂ) ^ (-s))⁻¹

/-- Local degree-$2$ $\mathrm{GL}_2$ Euler factor $L_q(s; \gamma, \delta) =
((1 - \gamma q^{-s})(1 - \delta q^{-s}))^{-1}$. -/
noncomputable def gl2LocalEuler (γ δ : ℂ) (q : ℝ) (s : ℂ) : ℂ :=
  (gl2EulerEval γ δ ((q : ℂ) ^ (-s)))⁻¹

/-- Explicit formulas for `riemannLocalZeta` and `gl2LocalEuler`. -/
theorem localEuler_formulas (γ δ : ℂ) (q : ℝ) (s : ℂ) :
    riemannLocalZeta q s = (1 - (q : ℂ) ^ (-s))⁻¹ ∧
      gl2LocalEuler γ δ q s =
        ((1 - γ * (q : ℂ) ^ (-s)) * (1 - δ * (q : ℂ) ^ (-s)))⁻¹ :=
  ⟨by rfl, by rfl⟩

/-- Unitary Saito--Kurokawa Satake quadruple $(r, \gamma, \gamma^{-1}, r^{-1})$ of similitude $1$,
where $r^2 = q$ and $(\gamma, \gamma^{-1})$ is a unitary $\mathrm{GL}_2$ Satake pair. -/
def spinorSaitoKurokawaUnitary (r γ : Rˣ) : GSp4Satake R where
  a0 := r
  a1 := γ
  a2 := γ⁻¹
  a3 := r⁻¹
  symp_pair := by simp

/-- Standard ratios of a unitary Saito--Kurokawa Satake quadruple. -/
theorem spinorSaitoKurokawaUnitary_ratios (r γ : Rˣ) :
    (spinorSaitoKurokawaUnitary r γ).ratio1 = γ * r⁻¹ ∧
      (spinorSaitoKurokawaUnitary r γ).ratio2 = γ⁻¹ * r⁻¹ :=
  ⟨by rfl, by rfl⟩

/-- Classical weight-$k$ Saito--Kurokawa Satake quadruple $(q^{k-1}, \gamma, q^{2k-3}\gamma^{-1},
q^{k-2})$ of similitude $q^{2k-3}$. -/
def spinorSaitoKurokawaWeight (q γ : Rˣ) (k : ℤ) : GSp4Satake R where
  a0 := q ^ (k - 1)
  a1 := γ
  a2 := q ^ (2 * k - 3) * γ⁻¹
  a3 := q ^ (k - 2)
  symp_pair := by rw [← zpow_add, mul_left_comm, mul_inv_cancel, mul_one]; congr 1; omega

/-- Exact polynomial factorization for unitary Saito--Kurokawa lifts:
$P_{\mathrm{SK}}(X) = (1 - r X)(1 - r^{-1} X) \cdot P_{\mathrm{GL}_2}(\gamma, \gamma^{-1}; X)$. -/
theorem spinorEulerEval_saitoKurokawaUnitary (r γ : Rˣ) (X : R) :
    spinorEulerEval (spinorSaitoKurokawaUnitary r γ) X =
      (1 - (r : R) * X) * (1 - (r⁻¹ : Rˣ) * X) * gl2EulerEval (γ : R) (γ⁻¹ : Rˣ) X := by
  rw [spinorEulerEval_eq_prod, Fin.prod_univ_four, gl2EulerEval]
  simp only [spinorSaitoKurokawaUnitary, GSp4Satake.root_zero, GSp4Satake.root_one,
    GSp4Satake.root_two, GSp4Satake.root_three]
  ring

/-- Exact polynomial factorization and $T(p)$ eigenvalue for classical weight-$k$
Saito--Kurokawa lifts. -/
theorem spinorEulerEval_and_hecke_saitoKurokawaWeight (q γ : Rˣ) (k : ℤ) (X : R) :
    spinorEulerEval (spinorSaitoKurokawaWeight q γ k) X =
        (1 - (q ^ (k - 1) : Rˣ) * X) * (1 - (q ^ (k - 2) : Rˣ) * X) *
          gl2EulerEval (γ : R) ((q ^ (2 * k - 3) * γ⁻¹ : Rˣ) : R) X ∧
      spinorHeckeTp (spinorSaitoKurokawaWeight q γ k) =
        ((q ^ (k - 1) : Rˣ) : R) + ((q ^ (k - 2) : Rˣ) : R) +
          ((γ : R) + ((q ^ (2 * k - 3) * γ⁻¹ : Rˣ) : R)) := by
  constructor
  · rw [spinorEulerEval_eq_prod, Fin.prod_univ_four, gl2EulerEval]
    simp only [spinorSaitoKurokawaWeight, GSp4Satake.root_zero, GSp4Satake.root_one,
      GSp4Satake.root_two, GSp4Satake.root_three]
    ring
  · simp only [spinorHeckeTp, spinorSaitoKurokawaWeight, GSp4Satake.elemSym1]; ring

/-- **Exact Local Spinor Euler Factorization for Unitary Saito--Kurokawa Lifts**:
$L_q(s, \mathrm{SK}(\sigma), \mathrm{spin}) =
  \zeta_q(s - 1/2) \, \zeta_q(s + 1/2) \, L_q(s; \gamma, \gamma^{-1})$. -/
theorem spinorLocalEuler_saitoKurokawaUnitary {q : ℝ} (hq : 0 < q) (γ : ℂˣ) (s : ℂ) :
    let r : ℂˣ := Units.mk0 ((q : ℂ) ^ ((1 : ℂ) / 2))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hq.ne')))
    spinorLocalEuler (spinorSaitoKurokawaUnitary r γ) q s =
      riemannLocalZeta q (s - 1 / 2) * riemannLocalZeta q (s + 1 / 2) *
        gl2LocalEuler (γ : ℂ) ((γ⁻¹ : ℂˣ) : ℂ) q s := by
  intro r
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  rw [spinorLocalEuler, spinorEulerEval_saitoKurokawaUnitary, mul_inv, mul_inv,
    riemannLocalZeta, riemannLocalZeta, gl2LocalEuler]
  have hr1 : (r : ℂ) * (q : ℂ) ^ (-s) = (q : ℂ) ^ (-(s - 1 / 2)) := by
    simp only [r, Units.val_mk0]; rw [← Complex.cpow_add _ _ hq0]; congr 1; ring
  have hr2 : ((r⁻¹ : ℂˣ) : ℂ) * (q : ℂ) ^ (-s) = (q : ℂ) ^ (-(s + 1 / 2)) := by
    have hrinv : ((r⁻¹ : ℂˣ) : ℂ) = (q : ℂ) ^ (-((1 : ℂ) / 2)) := by
      simp only [r, Units.val_inv_eq_inv_val, Units.val_mk0, Complex.cpow_neg]
    rw [hrinv, ← Complex.cpow_add _ _ hq0]; congr 1; ring
  rw [hr1, hr2]

private lemma units_zpow_mul_cpow_neg {q : ℝ} (hq : 0 < q) (m : ℤ) (s : ℂ) :
    let qu : ℂˣ := Units.mk0 (q : ℂ) (Complex.ofReal_ne_zero.mpr hq.ne')
    ((qu ^ m : ℂˣ) : ℂ) * (q : ℂ) ^ (-s) = (q : ℂ) ^ (-(s - (m : ℂ))) := by
  intro qu
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  simp only [qu, Units.val_zpow_eq_zpow_val, Units.val_mk0, ← Complex.cpow_intCast]
  rw [← Complex.cpow_add _ _ hq0]
  congr 1; ring

/-- **Exact Local Spinor Euler Factorization for Classical Weight-$k$ Saito--Kurokawa Lifts**:
$L_q(s, \mathrm{SK}(f), \mathrm{spin}) =
  \zeta_q(s - k + 1) \, \zeta_q(s - k + 2) \, L_q(s; \gamma, q^{2k-3}\gamma^{-1})$. -/
theorem spinorLocalEuler_saitoKurokawaWeight {q : ℝ} (hq : 0 < q) (γ : ℂˣ) (k : ℤ) (s : ℂ) :
    let qu : ℂˣ := Units.mk0 (q : ℂ) (Complex.ofReal_ne_zero.mpr hq.ne')
    spinorLocalEuler (spinorSaitoKurokawaWeight qu γ k) q s =
      riemannLocalZeta q (s - (k : ℂ) + 1) * riemannLocalZeta q (s - (k : ℂ) + 2) *
        gl2LocalEuler (γ : ℂ) (((qu ^ (2 * k - 3) * γ⁻¹ : ℂˣ) : ℂ)) q s := by
  intro qu
  rw [spinorLocalEuler, (spinorEulerEval_and_hecke_saitoKurokawaWeight qu γ k _).1,
    mul_inv, mul_inv, riemannLocalZeta, riemannLocalZeta, gl2LocalEuler,
    units_zpow_mul_cpow_neg hq (k - 1) s, units_zpow_mul_cpow_neg hq (k - 2) s]
  push_cast; ring_nf

/-- **CAP Failure of Ramanujan for Saito--Kurokawa Lifts**: for $q > 1$, the unitary
Saito--Kurokawa Satake quadruple never satisfies $|\alpha_i| = 1$. -/
theorem not_isRamanujanSatake_saitoKurokawaUnitary {q : ℝ} (hq : 1 < q) (γ : ℂˣ) :
    let r : ℂˣ := Units.mk0 ((q : ℂ) ^ ((1 : ℂ) / 2))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (by linarith))))
    ¬ IsRamanujanSatake (spinorSaitoKurokawaUnitary r γ) 1 := by
  intro r hR
  have h0 := hR 0
  have hqpos : 0 < q := by linarith
  have hr_norm : ‖(r : ℂ)‖ = q ^ ((1 : ℝ) / 2) := by
    simp only [r, Units.val_mk0]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hqpos]
    norm_num
  simp only [spinorSaitoKurokawaUnitary, GSp4Satake.root_zero] at h0
  rw [hr_norm] at h0
  have hgt : (1 : ℝ) < q ^ ((1 : ℝ) / 2) := by
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt hq hhalf
  linarith

/-- Yoshida lift Satake quadruple $(\gamma_1, \gamma_2, \delta_2, \delta_1)$ attached to two
$\mathrm{GL}_2$ Satake pairs $(\gamma_1, \delta_1)$ and $(\gamma_2, \delta_2)$ of common
similitude $\gamma_1 \delta_1 = \gamma_2 \delta_2$. -/
def spinorYoshida (γ₁ δ₁ γ₂ δ₂ : Rˣ) (hsim : γ₁ * δ₁ = γ₂ * δ₂) : GSp4Satake R where
  a0 := γ₁
  a1 := γ₂
  a2 := δ₂
  a3 := δ₁
  symp_pair := hsim

/-- Standard ratios of a Yoshida lift Satake quadruple. -/
theorem spinorYoshida_ratios (γ₁ δ₁ γ₂ δ₂ : Rˣ) (hsim : γ₁ * δ₁ = γ₂ * δ₂) :
    (spinorYoshida γ₁ δ₁ γ₂ δ₂ hsim).ratio1 = γ₂ * γ₁⁻¹ ∧
      (spinorYoshida γ₁ δ₁ γ₂ δ₂ hsim).ratio2 = δ₂ * γ₁⁻¹ :=
  ⟨by rfl, by rfl⟩

/-- Exact polynomial factorization and Hecke invariants for Yoshida lifts:
$P_{\mathrm{Yosh}}(X) = P_{\mathrm{GL}_2}(\gamma_1, \delta_1; X) \cdot
  P_{\mathrm{GL}_2}(\gamma_2, \delta_2; X)$. -/
theorem spinorEulerEval_and_hecke_yoshida (γ₁ δ₁ γ₂ δ₂ : Rˣ) (hsim : γ₁ * δ₁ = γ₂ * δ₂)
    (X : R) :
    spinorEulerEval (spinorYoshida γ₁ δ₁ γ₂ δ₂ hsim) X =
        gl2EulerEval (γ₁ : R) (δ₁ : R) X * gl2EulerEval (γ₂ : R) (δ₂ : R) X ∧
      (spinorYoshida γ₁ δ₁ γ₂ δ₂ hsim).elemSym1 =
        ((γ₁ : R) + (δ₁ : R)) + ((γ₂ : R) + (δ₂ : R)) ∧
      (spinorYoshida γ₁ δ₁ γ₂ δ₂ hsim).elemSym2 =
        2 * ((γ₁ * δ₁ : Rˣ) : R) + ((γ₁ : R) + (δ₁ : R)) * ((γ₂ : R) + (δ₂ : R)) := by
  refine ⟨?_, by simp only [spinorYoshida, GSp4Satake.elemSym1]; ring, ?_⟩
  · rw [spinorEulerEval_eq_prod, Fin.prod_univ_four, gl2EulerEval, gl2EulerEval]
    simp only [spinorYoshida, GSp4Satake.root_zero, GSp4Satake.root_one, GSp4Satake.root_two,
      GSp4Satake.root_three]
    ring
  · rw [(spinorYoshida γ₁ δ₁ γ₂ δ₂ hsim).elemSym2_eq_two_sim_add_prod]; rfl

/-- **Exact Local Spinor Euler Factorization for Yoshida Lifts**:
$L_q(s, \mathrm{Yosh}(f_1, f_2), \mathrm{spin}) =
  L_q(s; \gamma_1, \delta_1) \, L_q(s; \gamma_2, \delta_2)$. -/
theorem spinorLocalEuler_yoshida (γ₁ δ₁ γ₂ δ₂ : ℂˣ) (hsim : γ₁ * δ₁ = γ₂ * δ₂) (q : ℝ)
    (s : ℂ) :
    spinorLocalEuler (spinorYoshida γ₁ δ₁ γ₂ δ₂ hsim) q s =
      gl2LocalEuler (γ₁ : ℂ) (δ₁ : ℂ) q s * gl2LocalEuler (γ₂ : ℂ) (δ₂ : ℂ) q s := by
  rw [spinorLocalEuler, (spinorEulerEval_and_hecke_yoshida γ₁ δ₁ γ₂ δ₂ hsim _).1,
    mul_inv, gl2LocalEuler, gl2LocalEuler]

/-- **Ramanujan Preservation for Yoshida Lifts**: a Yoshida lift is tempered at modulus $r$ if
and only if both constituent $\mathrm{GL}_2$ Satake pairs are tempered at modulus $r$. -/
theorem isRamanujanSatake_yoshida_iff (γ₁ δ₁ γ₂ δ₂ : ℂˣ) (hsim : γ₁ * δ₁ = γ₂ * δ₂) (r : ℝ) :
    IsRamanujanSatake (spinorYoshida γ₁ δ₁ γ₂ δ₂ hsim) r ↔
      ‖(γ₁ : ℂ)‖ = r ∧ ‖(δ₁ : ℂ)‖ = r ∧ ‖(γ₂ : ℂ)‖ = r ∧ ‖(δ₂ : ℂ)‖ = r := by
  constructor
  · intro h; exact ⟨h 0, h 3, h 1, h 2⟩
  · rintro ⟨h1, h2, h3, h4⟩ i
    fin_cases i
    · exact h1
    · exact h3
    · exact h4
    · exact h2

/-- Siegel Eisenstein series Satake quadruple $(1, q^{k-2}, q^{k-1}, q^{2k-3})$ of weight $k$. -/
def spinorEisensteinWeight (q : Rˣ) (k : ℤ) : GSp4Satake R where
  a0 := 1
  a1 := q ^ (k - 2)
  a2 := q ^ (k - 1)
  a3 := q ^ (2 * k - 3)
  symp_pair := by rw [one_mul, ← zpow_add]; congr 1; omega

/-- Classical Hecke eigenvalue $T(p)$ of the genus-$2$ Siegel Eisenstein series:
$\lambda_p(E_k^{(2)}) = (1 + q^{k-2})(1 + q^{k-1})$. -/
theorem spinorHeckeTp_eisensteinWeight (q : Rˣ) (k : ℤ) :
    spinorHeckeTp (spinorEisensteinWeight q k) =
      (1 + ((q ^ (k - 2) : Rˣ) : R)) * (1 + ((q ^ (k - 1) : Rˣ) : R)) := by
  have hmul : ((q ^ (k - 2) : Rˣ) : R) * ((q ^ (k - 1) : Rˣ) : R) =
      ((q ^ (2 * k - 3) : Rˣ) : R) := by
    rw [← Units.val_mul, ← zpow_add]; congr 2; omega
  simp only [spinorHeckeTp, spinorEisensteinWeight, GSp4Satake.elemSym1, Units.val_one]
  linear_combination -hmul

/-- **Exact Local Spinor Euler Factorization for Siegel Eisenstein Series**:
$L_q(s, E_k^{(2)}, \mathrm{spin}) =
  \zeta_q(s)\, \zeta_q(s - k + 2)\, \zeta_q(s - k + 1)\, \zeta_q(s - 2k + 3)$. -/
theorem spinorLocalEuler_eisensteinWeight {q : ℝ} (hq : 0 < q) (k : ℤ) (s : ℂ) :
    let qu : ℂˣ := Units.mk0 (q : ℂ) (Complex.ofReal_ne_zero.mpr hq.ne')
    spinorLocalEuler (spinorEisensteinWeight qu k) q s =
      riemannLocalZeta q s * riemannLocalZeta q (s - (k : ℂ) + 2) *
        riemannLocalZeta q (s - (k : ℂ) + 1) * riemannLocalZeta q (s - 2 * (k : ℂ) + 3) := by
  intro qu
  rw [spinorLocalEuler_eq_prod, Fin.prod_univ_four]
  simp only [spinorEisensteinWeight, GSp4Satake.root_zero, GSp4Satake.root_one,
    GSp4Satake.root_two, GSp4Satake.root_three, Units.val_one, one_mul, riemannLocalZeta]
  rw [units_zpow_mul_cpow_neg hq (k - 2) s, units_zpow_mul_cpow_neg hq (k - 1) s,
    units_zpow_mul_cpow_neg hq (2 * k - 3) s]
  push_cast; ring_nf

end EndoscopicLiftsSection

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
